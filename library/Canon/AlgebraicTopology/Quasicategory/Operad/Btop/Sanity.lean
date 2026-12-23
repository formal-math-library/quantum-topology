import Canon.AlgebraicTopology.Quasicategory.Operad.Btop
import Canon.AlgebraicTopology.Quasicategory.Model.RelativeCategory
import Canon.AlgebraicTopology.LoopSpace.Recognition
import Canon.AlgebraicTopology.ModelCategory.Transferred
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

universe u

open CategoryTheory Simplicial Topology Operad Opposite

noncomputable section

/-- Euclidean `k`-space `ℝᵏ`. -/
local notation "𝔼" k:max => EuclideanSpace ℝ (Fin k)

namespace Topology.BTop.Sanity

/-- For `k = 0` no morphism `⟨2⟩ → ⟨1⟩` of `BTop(0)^⊗` is active: two disjoint open
subsets of `ℝ⁰ = ∗` cannot both be nonempty. -/
theorem tensor_dim_zero_no_binary (f : BTop.obj 0 2 ⟶ BTop.obj 0 1) :
    f.hom 0 = none ∨ f.hom 1 = none := by
  rcases h0 : f.hom 0 with _ | ⟨j, e⟩
  · exact Or.inl rfl
  rcases h1 : f.hom 1 with _ | ⟨j', e'⟩
  · exact Or.inr rfl
  obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
  obtain rfl : j' = 0 := Subsingleton.elim (α := Fin 1) _ _
  exact absurd (Set.mem_range.2 ⟨(0 : 𝔼 0), Subsingleton.elim (α := 𝔼 0) _ _⟩)
    (Set.disjoint_left.1 (f.2.2 0 1 0 e e' (by decide) h0 h1) (Set.mem_range_self (0 : 𝔼 0)))

/-- The unit ball of `ℝᵏ` moved to the ball of radius `1` about `s • e₀`
(`x ↦ x / √(1 + ‖x‖²) + s • e₀`), an open embedding; `k ≥ 1` for `e₀`. -/
def ballEmb {k : ℕ} (hk : 0 < k) (s : ℝ) : EmbeddingSpace (𝔼 k) (𝔼 k) :=
  ⟨⟨fun x => (Homeomorph.unitBall x : 𝔼 k) + s • EuclideanSpace.single ⟨0, hk⟩ 1,
      (continuous_subtype_val.comp Homeomorph.unitBall.continuous).add continuous_const⟩,
    (Homeomorph.addRight _).isOpenEmbedding.comp
      (Metric.isOpen_ball.isOpenEmbedding_subtypeVal.comp Homeomorph.unitBall.isOpenEmbedding)⟩

/-- The embeddings about `e₀` and `-e₀` have disjoint images (the unit balls about them). -/
theorem ballEmb_disjoint {k : ℕ} (hk : 0 < k) :
    Disjoint (Set.range (ballEmb hk 1).1) (Set.range (ballEmb hk (-1)).1) := by
  have sub : ∀ s : ℝ, Set.range (ballEmb hk s).1 ⊆
      Metric.ball (s • EuclideanSpace.single (⟨0, hk⟩ : Fin k) (1 : ℝ)) 1 := by
    rintro s _ ⟨x, rfl⟩
    rw [Metric.mem_ball, dist_eq_norm]
    change ‖(Homeomorph.unitBall x : 𝔼 k) + _ - _‖ < 1
    rw [add_sub_cancel_right]
    exact mem_ball_zero_iff.1 (Homeomorph.unitBall x).2
  refine (Metric.ball_disjoint_ball (le_of_eq ?_)).mono (sub 1) (sub (-1))
  have hv : ‖EuclideanSpace.single (⟨0, hk⟩ : Fin k) (1 : ℝ)‖ = 1 := by
    rw [PiLp.norm_single, norm_one]
  rw [dist_eq_norm, one_smul, neg_one_smul, sub_neg_eq_add,
    ← two_smul ℝ (EuclideanSpace.single (⟨0, hk⟩ : Fin k) (1 : ℝ)), norm_smul, hv,
    Real.norm_two]
  norm_num

/-- The images of `ballEmb` at `1` and `-1` are disjoint, as a family over `Fin 2`. -/
theorem ballEmb_pairwise {k : ℕ} (hk : 0 < k) {a b : Fin 2} (hab : a ≠ b) :
    Disjoint (Set.range (![ballEmb hk 1, ballEmb hk (-1)] a).1)
      (Set.range (![ballEmb hk 1, ballEmb hk (-1)] b).1) := by
  fin_cases a <;> fin_cases b
  · exact absurd rfl hab
  · exact ballEmb_disjoint hk
  · exact (ballEmb_disjoint hk).symm
  · exact absurd rfl hab

/-- The active binary operation `⟨2⟩ → ⟨1⟩` of `BTop(k)^⊗`, `k ≥ 1`: the embeddings about `e₀`
and `-e₀`. -/
def binaryOp {k : ℕ} (hk : 0 < k) : BTop.obj k 2 ⟶ BTop.obj k 1 :=
  ⟨fun a => some ⟨0, ![ballEmb hk 1, ballEmb hk (-1)] a⟩,
    fun a _ _ h => by
      cases Option.some.inj h
      exact (![ballEmb hk 1, ballEmb hk (-1)] a).2.injective,
    fun a b _ _ _ hab ha hb => by
      cases Option.some.inj ha
      cases Option.some.inj hb
      exact ballEmb_pairwise hk hab⟩

/-- For `k ≥ 1`, `BTop(k)^⊗` has an active binary operation `⟨2⟩ → ⟨1⟩`: two open
embeddings `ℝᵏ → ℝᵏ` with disjoint images (contrast `tensor_dim_zero_no_binary`). -/
theorem tensor_binary {k : ℕ} (hk : 0 < k) :
    ∃ f : BTop.obj k 2 ⟶ BTop.obj k 1, f.hom 0 ≠ none ∧ f.hom 1 ≠ none :=
  ⟨binaryOp hk, Option.some_ne_none _, Option.some_ne_none _⟩

/-- The underlying ordinary category of `Sing(BTop(k)^⊗)`, whose simplicial nerve is
`BTop.tensorNerve k`. -/
abbrev SingTensor (k : ℕ) : Type :=
  ForgetEnrichment SSet.{0} (TransportEnrichment TopCat.toSSet.{0} (BTop.Tensor k))

/-- An object of `BTop(k)^⊗` as an object of `Sing(BTop(k)^⊗)`. -/
abbrev singObj {k : ℕ} (X : BTop.Tensor k) : SingTensor k :=
  ForgetEnrichment.of SSet.{0} (C := TransportEnrichment TopCat.toSSet.{0} (BTop.Tensor k)) X

/-- A morphism `f` of `BTop(k)^⊗` as a morphism of `Sing(BTop(k)^⊗)`: the vertex of
`Sing Hom(X, Y)` at `f`. -/
def singHom {k : ℕ} {X Y : BTop.Tensor k} (f : X ⟶ Y) : singObj X ⟶ singObj Y :=
  ForgetEnrichment.homOf SSet.{0}
    ((SSet.unitHomEquiv _).symm (TopCat.toSSetObj₀Equiv.symm (show TopCat.of (X ⟶ Y) from f)))

/-- The vertex of the coherent nerve `BTop(k)^⊗` at an object `X`. -/
def tensorVertex {k : ℕ} (X : BTop.Tensor k) : (BTop.tensorNerve k) _⦋0⦌ :=
  (𝟭 (SingTensor k)).thickeningMap (n := op ⦋0⦌) (ComposableArrows.mk₀ (singObj X))

/-- The edge (1-simplex) of the coherent nerve `BTop(k)^⊗` at a morphism `f`. -/
def tensorEdge {k : ℕ} {X Y : BTop.Tensor k} (f : X ⟶ Y) : (BTop.tensorNerve k) _⦋1⦌ :=
  (𝟭 (SingTensor k)).thickeningMap (n := op ⦋1⦌) (ComposableArrows.mk₁ (singHom f))

/-- `BTop(k)^⊗ → N(Fin∗)` sends the vertex at `X = (∗, …, ∗)` to `⟨n⟩`, `n` its length. -/
theorem btopTensorProj_vertex (k : ℕ) (X : BTop.Tensor k) :
    (BTop.tensorProj k).app (op ⦋0⦌) (tensorVertex X) = SSet.finStarVertex X.obj.len :=
  ULift.ext _ _ (ComposableArrows.ext₀ rfl)

/-- `BTop(k)^⊗ → N(Fin∗)` sends the edge of a morphism `f` to the based map underlying `f`. -/
theorem btopTensorProj_edge (k : ℕ) {X Y : BTop.Tensor k} (f : X ⟶ Y) :
    (BTop.tensorProj k).app (op ⦋1⦌) (tensorEdge f) =
      SSet.finStarEdge ((Amalg.proj (BTop k)).map f.hom) :=
  ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl rfl)

/-- For `k ≥ 1` the edge of the active binary operation `binaryOp` goes to the active based map
`⟨2⟩ → ⟨1⟩` sending both inputs to the output. -/
theorem btopTensorProj_edge_binary {k : ℕ} (hk : 0 < k) :
    (BTop.tensorProj k).app (op ⦋1⦌) (tensorEdge (binaryOp hk)) =
      SSet.finStarEdge (m := 2) (n := 1) (FinPointed.ofPartial fun _ => some 0) :=
  btopTensorProj_edge k (binaryOp hk)

/-- A little cube is determined by its open embedding `h⁻¹ ∘ c ∘ h`. -/
theorem toEmbedding_injective {k : ℕ} (h : 𝔼 k ≃ₜ LittleCube.unitBox k) :
    Function.Injective (LittleCube.toEmbedding h) := by
  intro c d hcd
  have key : ∀ t (ht : t ∈ LittleCube.unitBox k), c.affine t = d.affine t := fun t ht => by
    have := DFunLike.congr_fun (congrArg Subtype.val hcd) (h.symm ⟨t, ht⟩)
    change h.symm (Set.MapsTo.restrict _ _ _ _ (h (h.symm ⟨t, ht⟩))) =
      h.symm (Set.MapsTo.restrict _ _ _ _ (h (h.symm ⟨t, ht⟩))) at this
    rw [Homeomorph.apply_symm_apply] at this
    exact congrArg Subtype.val (h.symm.injective this)
  have mem : ∀ s : ℝ, 0 < s → s < 1 →
      (fun _ => s : Fin k → ℝ) ∈ LittleCube.unitBox k :=
    fun s h0 h1 => Set.mem_univ_pi.2 fun _ => ⟨h0, h1⟩
  have e1 := fun i => congrFun (key _ (mem (1 / 2) (by norm_num) (by norm_num))) i
  have e2 := fun i => congrFun (key _ (mem (1 / 4) (by norm_num) (by norm_num))) i
  change ∀ i, (c.hi i - c.lo i) * (1 / 2) + c.lo i = (d.hi i - d.lo i) * (1 / 2) + d.lo i at e1
  change ∀ i, (c.hi i - c.lo i) * (1 / 4) + c.lo i = (d.hi i - d.lo i) * (1 / 4) + d.lo i at e2
  exact LittleCube.ext (funext fun i => by linarith [e1 i, e2 i])
    (funext fun i => by linarith [e1 i, e2 i])

/-- `tE⊗_k → BTop(k)^⊗` is faithful: distinct families of little cubes give distinct
families of open embeddings. -/
theorem toBTop_faithful {k : ℕ} (h : 𝔼 k ≃ₜ LittleCube.unitBox k) :
    (LittleCubesTensor.toBTop h).Faithful where
  map_injective {m n} f g hfg := Subtype.ext (funext fun a => by
    refine Option.map_injective ?_ (congrFun (congrArg InducedWideCategory.Hom.hom hfg) a)
    rintro ⟨j, c⟩ ⟨j', d⟩ hcd
    obtain ⟨rfl, hcd⟩ := Sigma.mk.inj_iff.1 hcd
    exact Prod.ext rfl (toEmbedding_injective h (eq_of_heq hcd)))

/-- `E_k(n) → Mul_{BTop(k)^⊗}(⟨n⟩, ⟨1⟩)` is injective. -/
theorem littleCubesToBTop_injective {k n : ℕ} (h : 𝔼 k ≃ₜ LittleCube.unitBox k) :
    Function.Injective (littleCubesToBTop h (n := n)) := fun _ _ hcd =>
  Subtype.ext (funext fun a => toEmbedding_injective h (eq_of_heq
    (Sigma.mk.inj_iff.1 (Option.some.inj
      (congrFun (congrArg InducedWideCategory.Hom.hom hcd) a))).2))

/-- The unit cube goes to the identity of `⟨1⟩`. -/
theorem littleCubesToBTop_one {k : ℕ} (h : 𝔼 k ≃ₜ LittleCube.unitBox k) :
    littleCubesToBTop h (littleCubes k).one = 𝟙 (BTop.obj k 1) := by
  have hid : LittleCube.toEmbedding h Operad.LittleCube.unit = 𝟙 (show BTop k from ()) :=
    Subtype.ext (ContinuousMap.ext fun x => by
      change h.symm _ = x
      rw [Homeomorph.symm_apply_eq]
      exact Subtype.ext (funext fun i => by
        show (Operad.LittleCube.unit.hi i - Operad.LittleCube.unit.lo i) * (h x).1 i +
          Operad.LittleCube.unit.lo i = (h x).1 i
        simp only [Operad.LittleCube.unit, Pi.one_apply, Pi.zero_apply, sub_zero, one_mul,
          add_zero]))
  refine WideSubcategory.hom_ext _ (funext fun a => ?_)
  obtain rfl : a = 0 := Subsingleton.elim (α := Fin 1) _ _
  exact congrArg some (Sigma.ext rfl (heq_of_eq hid))

/-- `BTop(0)^⊗ → BTop(0)^⨿` is not full: the fold map with both components the identity is in
`BTop(0)^⨿` but not in `BTop(0)^⊗`. -/
theorem tensorToCoprod_not_full : ¬ (BTop.tensorToCoprod 0).Full := by
  intro hF
  let fold : (BTop.tensorToCoprod 0).obj (BTop.obj 0 2) ⟶
      (BTop.tensorToCoprod 0).obj (BTop.obj 0 1) :=
    fun _ => some ⟨(0 : Fin 1), 𝟙 (show BTop 0 from ())⟩
  obtain ⟨g, hg⟩ := hF.map_surjective fold
  have := tensor_dim_zero_no_binary g
  rw [show g.hom = fold from hg] at this
  simp only [Fin.isValue, reduceCtorEq, or_self, fold] at this

/-- `BTop(k)^⨿` has the fold map `⟨2⟩ → ⟨1⟩` with equal, non-disjoint components. -/
theorem coprod_fold (k : ℕ) : ∃ f : (BTop.tensorToCoprod k).obj (BTop.obj k 2) ⟶
    (BTop.tensorToCoprod k).obj (BTop.obj k 1),
      f (0 : Fin 2) = f (1 : Fin 2) ∧ f (0 : Fin 2) ≠ none :=
  ⟨fun _ => some ⟨(0 : Fin 1), 𝟙 (show BTop k from ())⟩, rfl, Option.some_ne_none _⟩

/-- `BTop(k) → BTop(k)^⊗` is faithful. -/
theorem toTensor_faithful (k : ℕ) : (BTop.toTensor k).Faithful where
  map_injective {X Y} e e' h := by
    have := congrFun (congrArg InducedWideCategory.Hom.hom h) (0 : Fin 1)
    exact eq_of_heq (Sigma.mk.inj_iff.1 (Option.some.inj this)).2

/-- Every morphism of `BTop(k)^⊗` between objects over `⟨1⟩` lying over `id_⟨1⟩` comes
from `BTop(k)`. -/
theorem toTensor_surj_over_id (k : ℕ) (X Y : BTop k)
    (φ : (BTop.toTensor k).obj X ⟶ (BTop.toTensor k).obj Y) (hφ : φ.hom (0 : Fin 1) ≠ none) :
    ∃ e, (BTop.toTensor k).map e = φ := by
  rcases h : φ.hom (0 : Fin 1) with _ | ⟨j, e⟩
  · exact absurd h hφ
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact ⟨e, WideSubcategory.hom_ext _ (funext fun i => by
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact h.symm)⟩

/-- `π : ∗ → BTop(k)`, the inclusion of a point. -/
abbrev pointπ (k : ℕ) : Discrete Unit ⥤ BTop k :=
  Discrete.functor fun _ => (show BTop k from ())

/-- The degenerate point case of `E_B`: for `π : ∗ → BTop(k)` (not a Kan fibration)
`E_B` has no active binary operation `⟨2⟩ → ⟨1⟩`, for every `k`, whereas `E_k(2) ≠ ∅`
for `k ≥ 1`. -/
theorem assembly_point_no_binary (k : ℕ)
    (f : (⟨⟨2, fun _ => ⟨()⟩⟩⟩ : BTop.Assembly (pointπ k)) ⟶
      ⟨⟨1, fun _ => ⟨()⟩⟩⟩) :
    f.hom 0 = none ∨ f.hom 1 = none := by
  rcases h0 : f.hom 0 with _ | ⟨j, e⟩
  · exact Or.inl rfl
  rcases h1 : f.hom 1 with _ | ⟨j', e'⟩
  · exact Or.inr rfl
  obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
  obtain rfl : j' = 0 := Subsingleton.elim (α := Fin 1) _ _
  have hd := f.2.2 0 1 0 e e' (show (0 : Fin 2) ≠ 1 by decide) h0 h1
  obtain rfl : e = 𝟙 _ := Subsingleton.elim _ _
  obtain rfl : e' = 𝟙 _ := Subsingleton.elim _ _
  simp only [CategoryTheory.Functor.map_id] at hd
  exact absurd hd
    (Set.not_disjoint_iff.2 ⟨(0 : 𝔼 k), ⟨(0 : 𝔼 k), rfl⟩, ⟨(0 : 𝔼 k), rfl⟩⟩)

/-- The colours of `E_B` are the objects of `B`: two distinct colours over the one colour of
`BTop(k)`, for `B` two points. -/
theorem assembly_remembers_base (k : ℕ) :
    ∃ X Y : BTop.Assembly (Discrete.functor fun _ : Bool => (show BTop k from ())),
      X ≠ Y ∧ (BTop.Assembly.proj _).obj X = (BTop.Assembly.proj _).obj Y :=
  ⟨⟨⟨1, fun _ => ⟨true⟩⟩⟩, ⟨⟨1, fun _ => ⟨false⟩⟩⟩,
    fun h => by
      simp only [WideSubcategory.mk.injEq, Amalg.mk.injEq, heq_eq_eq, funext_iff,
        Discrete.mk.injEq, Bool.true_eq_false, forall_const, and_false] at h, rfl⟩

/-- `B_M` records isotopies: the identity chart of `ℝᵏ` has two distinct endomorphisms over the
identity of `BTop(k)` (constant isotopies of lengths `0` and `1`). -/
theorem isotopyCharts_not_rigid (k : ℕ) :
    ∃ (j : IsotopyCharts k (𝔼 k)) (p q : j ⟶ j), p ≠ q ∧
      (IsotopyCharts.toBTop k _).map p = (IsotopyCharts.toBTop k _).map q := by
  let j : IsotopyCharts k (𝔼 k) := ⟨.id _, .id⟩
  let q : j ⟶ j := ⟨⟨.id _, .id⟩, 1, .const _ j, zero_le_one, fun _ _ => rfl,
    fun _ _ => rfl, rfl, rfl⟩
  refine ⟨j, 𝟙 j, q, fun h => ?_, rfl⟩
  exact zero_ne_one (α := ℝ) (congrArg IsotopyCharts.Hom.len h)

/-- The empty manifold has no charts. -/
theorem isotopyCharts_empty (k : ℕ) : IsEmpty (IsotopyCharts k PEmpty.{u + 1}) :=
  ⟨fun j => (j.1 0).elim⟩

/-- The chart `id : ℝᵏ ↪ ℝᵏ` of `M = ℝᵏ`. -/
def idChart (k : ℕ) : IsotopyCharts k (𝔼 k) := ⟨ContinuousMap.id _, IsOpenEmbedding.id⟩

/-- For `k ≥ 1`, `E_{ℝᵏ}` has an active binary operation `⟨2⟩ → ⟨1⟩`: the charts
about `e₀` and `-e₀` into the identity chart, with constant isotopies (the stateable proxy for
`E_{ℝᵏ} ≃ E_k`; the point case `assembly_point_no_binary` has none). -/
theorem manifoldLittleCubes_binary {k : ℕ} (hk : 0 < k) :
    ∃ (X Y : ManifoldLittleCubes k (𝔼 k)) (f : X ⟶ Y),
      X.obj.len = 2 ∧ Y.obj.len = 1 ∧ ∀ a, f.hom a ≠ none := by
  let c : Fin 2 → IsotopyCharts k (𝔼 k) := ![ballEmb hk 1, ballEmb hk (-1)]
  let toId : ∀ a, c a ⟶ idChart k := fun a =>
    (OpenChart.toIsotopyCharts k (𝔼 k)).map (X := c a) (Y := idChart k) ⟨c a, rfl⟩
  exact ⟨⟨⟨2, c⟩⟩, ⟨⟨1, fun _ => idChart k⟩⟩,
    ⟨fun a => some ⟨0, toId a⟩,
      fun a _ _ h => by
        cases Option.some.inj h
        exact (![ballEmb hk 1, ballEmb hk (-1)] a).2.injective,
      fun a b _ _ _ hab ha hb => by
        cases Option.some.inj ha
        cases Option.some.inj hb
        exact ballEmb_pairwise hk hab⟩,
    rfl, rfl, fun _ => Option.some_ne_none _⟩

/-- A functor of categories with topologised hom-sets is a Dwyer–Kan equivalence: every hom-map
is continuous and a weak homotopy equivalence, and every object of the target is isomorphic in the
homotopy category (morphisms up to paths in the hom-space) to one in the image. -/
def IsHomDwyerKanEquiv {C D : Type} [Category.{0} C] [Category.{0} D]
    [∀ X Y : C, TopologicalSpace (X ⟶ Y)] [∀ X Y : D, TopologicalSpace (X ⟶ Y)] (F : C ⥤ D) :
    Prop :=
  (∀ X Y : C, ∃ hc : Continuous (F.map (X := X) (Y := Y)),
      (⟨_, hc⟩ : C(X ⟶ Y, F.obj X ⟶ F.obj Y)).IsWeakHomotopyEquiv) ∧
    ∀ Y : D, ∃ (X : C) (f : F.obj X ⟶ Y) (g : Y ⟶ F.obj X),
      Joined (f ≫ g) (𝟙 _) ∧ Joined (g ≫ f) (𝟙 Y)

/-- The `E_M` comparison (`E_{ℝᵏ}^⊗ ≃ E_k^⊗`) at the level of topological categories: a zig-zag
`tE⊗_k ← C → E_{ℝᵏ}^⊗` of Dwyer–Kan equivalences over `Fin∗`, on objects (lengths) and on
morphisms (the underlying based maps of `Q.map g` and `P.map g` agree). The coherent nerve of a
Dwyer–Kan
equivalence is a categorical equivalence (HTT 2.2.5.1), so this is the source's claim; a zig-zag,
since a strict functor `tE⊗_k ⥤ E_{ℝᵏ}^⊗` would have to choose strictly composable isotopies.
Stated, not proved (Kister–Mazur and HA 5.4.2.15).
See more: Lurie, Higher Algebra, Example 5.4.5.3.
Catalogue: ht-def-the-infinity-operad-e-m-of-little-k-cubes-in-a-k-manifold-m. -/
def ManifoldLittleCubesTest (k : ℕ) : Prop :=
  ∃ (C : Type) (_ : Category.{0} C) (_ : ∀ X Y : C, TopologicalSpace (X ⟶ Y))
    (P : C ⥤ LittleCubesTensor k) (Q : C ⥤ ManifoldLittleCubes k (𝔼 k)),
    IsHomDwyerKanEquiv P ∧ IsHomDwyerKanEquiv Q ∧
      ∃ hlen : ∀ X : C, (Q.obj X).obj.len = (P.obj X : ℕ),
        ∀ (X Y : C) (g : X ⟶ Y) (a : Fin (Q.obj X).obj.len),
          ((Q.map g).hom a).map (fun p => p.1.val) =
            ((show LittleCubesTensor.Hom k (P.obj X) (P.obj Y) from P.map g).1
              (Fin.cast (hlen X) a)).map (fun p => p.1.val)

/-- The statement (`B` contractible with a Kan fibration `B → BTop(k)` gives
`E_B^⊗ ≃ E_k^⊗`) at the level of topological categories: for `π` a Dwyer–Kan fibration (each
hom-map continuous and a Serre fibration; homotopy equivalences lift) and `B` contractible (`B`
nonempty, every hom-space nonempty and weakly contractible), a zig-zag of Dwyer–Kan equivalences
between `tE⊗_k` and `E_B^⊗` over `Fin∗` on objects and on morphisms (underlying based maps).
Stated, not proved.
See more: Lurie, Higher Algebra, Example 5.4.2.15.
Catalogue: ht-def-the-operad-e-b-associated-to-a-classifying-map-b-btop-k. -/
def AssemblyTest (k : ℕ) : Prop :=
  ∀ (B : Type) [Category.{0} B] [∀ X Y : B, TopologicalSpace (X ⟶ Y)] (π : B ⥤ BTop k),
    (∀ X Y : B, ∃ hc : Continuous (π.map (X := X) (Y := Y)),
      TopCat.IsSerreFibration (TopCat.ofHom (⟨_, hc⟩ : C(X ⟶ Y, π.obj X ⟶ π.obj Y)))) →
    (∀ (X : B) (Y : BTop k) (e : π.obj X ⟶ Y) (e' : Y ⟶ π.obj X),
      Joined (e ≫ e') (𝟙 _) → Joined (e' ≫ e) (𝟙 _) →
        ∃ (X' : B) (f : X ⟶ X'), π.obj X' = Y ∧ HEq (π.map f) e) →
    Nonempty B → (∀ X Y : B, Nonempty (X ⟶ Y) ∧
      (ContinuousMap.const (X ⟶ Y) PUnit.unit.{1}).IsWeakHomotopyEquiv) →
    ∃ (C : Type) (_ : Category.{0} C) (_ : ∀ X Y : C, TopologicalSpace (X ⟶ Y))
      (P : C ⥤ LittleCubesTensor k) (Q : C ⥤ BTop.Assembly π),
    IsHomDwyerKanEquiv P ∧ IsHomDwyerKanEquiv Q ∧
        ∃ hlen : ∀ X : C, (Q.obj X).obj.len = (P.obj X : ℕ),
          ∀ (X Y : C) (g : X ⟶ Y) (a : Fin (Q.obj X).obj.len),
            ((Q.map g).hom a).map (fun p => p.1.val) =
              ((show LittleCubesTensor.Hom k (P.obj X) (P.obj Y) from P.map g).1
                (Fin.cast (hlen X) a)).map (fun p => p.1.val)

/-- A morphism `(U₁, …, Uₘ) → (V₁, …, Vₙ)` of `Disk(M)^⊗` sends only pairwise
disjoint disks to the same `V`. -/
theorem openDisk_tensor_disjoint {k : ℕ} {M : Type u} [TopologicalSpace M]
    {X Y : OpenDisk.Tensor k M} (f : X ⟶ Y) {a b : Fin X.obj.len} (hab : a ≠ b)
    {j : Fin Y.obj.len} {e : X.obj.obj a ⟶ Y.obj.obj j} {e' : X.obj.obj b ⟶ Y.obj.obj j}
    (ha : f.hom a = some ⟨j, e⟩) (hb : f.hom b = some ⟨j, e'⟩) :
    Disjoint (X.obj.obj a).1 (X.obj.obj b).1 :=
  Set.disjoint_left.2 fun p hpa hpb => Set.disjoint_left.1 (f.2.2 a b j e e' hab ha hb)
    (Set.mem_range_self (⟨p, hpa⟩ : (X.obj.obj a).1)) (Set.mem_range.2 ⟨⟨p, hpb⟩, rfl⟩)

/-- The empty space has no open disks (`ℝᵏ` is nonempty). -/
theorem openDisk_empty (k : ℕ) : IsEmpty (OpenDisk k PEmpty.{u + 1}) :=
  ⟨fun U => (U.2.2.some.symm 0).1.elim⟩

/-- `N(Disk(M))^⊗ → N(Fin∗)` sends the vertex `(U₁, …, Uₙ)` to `⟨n⟩`. -/
theorem tensorProj_vertex {k : ℕ} {M : Type u} [TopologicalSpace M] (X : OpenDisk.Tensor k M) :
    ((OpenDisk.tensorProj k M).app (Opposite.op ⦋0⦌) (ComposableArrows.mk₀ X)).down.obj 0 =
      FinPointed.of X.obj.len := rfl

open SSet in
/-- The nerve of a preorder with a strict inequality `a < b` is not a Kan complex: the horn
`Λ²₀` with edges `a ≤ b` and `a ≤ a` has no filler, which would need `b ≤ a`. -/
theorem nerve_not_kanComplex_of_lt {α : Type} [Preorder α] {a b : α} (hab : a < b) :
    ¬ (nerve α).KanComplex := by
  intro hK
  let e₁ : (nerve α) _⦋1⦌ := ComposableArrows.mk₁ (𝟙 a)
  let e₂ : (nerve α) _⦋1⦌ := ComposableArrows.mk₁ (homOfLE hab.le)
  let f : ∀ j : Fin 3, j ≠ 0 → (Δ[1] ⟶ nerve α) := fun j _ =>
    if j = 1 then yonedaEquiv.symm e₁ else yonedaEquiv.symm e₂
  have hf : horn.IsCompatible f := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    obtain ⟨rfl, rfl⟩ : j = 1 ∧ k = 2 :=
      (by decide : ∀ j k : Fin 3, j ≠ 0 → k ≠ 0 → j < k → j = 1 ∧ k = 2) j k hj hk hjk
    simp only [f, ↓reduceIte, Fin.reduceEq]
    rw [stdSimplex.δ_comp_yonedaEquiv_symm (X := nerve α),
      stdSimplex.δ_comp_yonedaEquiv_symm (X := nerve α)]
    exact congrArg _ (ComposableArrows.ext₀ rfl)
  obtain ⟨φ, hφ⟩ := SSet.KanComplex.iff.1 hK f hf
  have h1 := congrArg (fun g : Δ[1] ⟶ nerve α => (yonedaEquiv g : ComposableArrows α 1).obj 1)
    (hφ 1 (by decide))
  have h2 := congrArg (fun g : Δ[1] ⟶ nerve α => (yonedaEquiv g : ComposableArrows α 1).obj 1)
    (hφ 2 (by decide))
  simp only [f, e₁, e₂, stdSimplex.yonedaEquiv_δ_comp, if_pos rfl] at h1 h2
  change (yonedaEquiv φ).obj 2 = a at h1
  change (yonedaEquiv φ).obj 1 = b at h2
  refine hab.not_ge ?_
  rw [← h1, ← h2]
  exact leOfHom ((yonedaEquiv φ).map' 1 2)

/-- The unit ball of `ℝᵏ`, an open disk of `ℝᵏ`. -/
def ballDisk (k : ℕ) : OpenDisk k (𝔼 k) :=
  ⟨Metric.ball 0 1, Metric.isOpen_ball, ⟨Homeomorph.unitBall.symm⟩⟩

/-- `ℝᵏ` itself, an open disk of `ℝᵏ`. -/
def univDisk (k : ℕ) : OpenDisk k (𝔼 k) :=
  ⟨Set.univ, isOpen_univ, ⟨Homeomorph.Set.univ _⟩⟩

/-- For `k ≥ 1` the unit ball is a proper subdisk of `ℝᵏ`. -/
theorem ballDisk_lt_univDisk {k : ℕ} (hk : 0 < k) : ballDisk k < univDisk k := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  refine lt_of_le_of_ne (Set.subset_univ _) fun h => NormedSpace.unbounded_univ ℝ (𝔼 k) ?_
  have h' : Metric.ball (0 : 𝔼 k) 1 = Set.univ := congrArg Subtype.val h
  rw [← h']
  exact Metric.isBounded_ball

/-- For `k ≥ 1` and `M = ℝᵏ` nonempty: `N(Disk(ℝᵏ))` is not a Kan
complex, unlike `B_M`, so `N(Disk(M))^⊗` is not equivalent to `E_M^⊗` (for `M = ∅` both sides
are trivial; see `openDisk_empty`, `isotopyCharts_empty`).
See more: Lurie, Higher Algebra, Definition 5.4.5.6.
Catalogue: ht-def-the-poset-disk-m-of-open-disks-and-the-rigid-infinity-operad. -/
theorem openDisk_not_kanComplex {k : ℕ} (hk : 0 < k) :
    ¬ (nerve (OpenDisk k (𝔼 k))).KanComplex :=
  nerve_not_kanComplex_of_lt (ballDisk_lt_univDisk hk)

/-- `Disk(M)'` is rigid: between two charts there is at most one morphism. -/
theorem openChart_rigid {k : ℕ} {M : Type u} [TopologicalSpace M] (j j' : OpenChart k M) :
    Subsingleton (j ⟶ j') :=
  ⟨fun f g => Subtype.ext (Subtype.ext (ContinuousMap.ext fun x => j'.2.injective
    ((DFunLike.congr_fun f.2 x).trans (DFunLike.congr_fun g.2 x).symm)))⟩

/-- Every open disk is the image of a chart (`φ : Disk(M)' → Disk(M)` is surjective on
objects). -/
theorem toOpenDisk_surj {k : ℕ} {M : Type u} [TopologicalSpace M] (U : OpenDisk k M) :
    ∃ j, (OpenChart.toOpenDisk k M).obj j = U := by
  obtain ⟨e⟩ := U.2.2
  refine ⟨⟨⟨Subtype.val ∘ e.symm, continuous_subtype_val.comp e.symm.continuous⟩,
    U.2.1.isOpenEmbedding_subtypeVal.comp e.symm.isOpenEmbedding⟩, Subtype.ext ?_⟩
  show Set.range (Subtype.val ∘ e.symm) = U.1
  rw [Set.range_comp, e.symm.range_coe, Set.image_univ, Subtype.range_coe]

/-- `χ : Disk(M)'^⊗ → E_M^⊗` is faithful: a chart morphism is recovered from the embedding
`f : ℝᵏ → ℝᵏ` of its constant isotopy. -/
theorem tensorToManifoldLittleCubes_faithful (k : ℕ) (M : Type u) [TopologicalSpace M] :
    (OpenChart.tensorToManifoldLittleCubes k M).Faithful where
  map_injective {X Y} f g hfg := WideSubcategory.hom_ext _ (funext fun a => by
    refine Option.map_injective ?_ (congrFun (congrArg InducedWideCategory.Hom.hom hfg) a)
    rintro ⟨j, e⟩ ⟨j', e'⟩ hee
    obtain ⟨rfl, hee⟩ := Sigma.mk.inj_iff.1 hee
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext (congrArg IsotopyCharts.Hom.emb (eq_of_heq hee)))))

/-- `ψ = χ ∘ (φ^⊗)⁻¹ : Disk(M)^⊗ → E_M^⊗` is faithful. -/
theorem openDisk_tensorToManifoldLittleCubes_faithful (k : ℕ) (M : Type u)
    [TopologicalSpace M] : (OpenDisk.tensorToManifoldLittleCubes k M).Faithful :=
  haveI := tensorToManifoldLittleCubes_faithful k M
  Functor.Faithful.comp _ _

/-- The translation `x ↦ x + s • v` of `ℝᵏ`, an open embedding. -/
def translEmb {k : ℕ} (v : 𝔼 k) (s : ℝ) : EmbeddingSpace (𝔼 k) (𝔼 k) :=
  ⟨⟨fun x => x + s • v, continuous_id.add continuous_const⟩,
    (Homeomorph.addRight (s • v)).isOpenEmbedding⟩

/-- The translation isotopy `t ↦ (x ↦ x + clamp(t) • v)`, `clamp(t) = max 0 (min t 1)`. -/
def translPath {k : ℕ} (v : 𝔼 k) : C(ℝ, EmbeddingSpace (𝔼 k) (𝔼 k)) :=
  ⟨fun t => translEmb v (max 0 (min t 1)),
    (ContinuousMap.curry ⟨fun p : ℝ × 𝔼 k => p.2 + (max 0 (min p.1 1)) • v,
      continuous_snd.add (((continuous_const.max (continuous_fst.min continuous_const))).smul
        continuous_const)⟩).continuous.subtype_mk _⟩

/-- A morphism of `B_{ℝᵏ}` from the identity chart to itself: the embedding `f = (x ↦ x + v)`
with the straight-line isotopy of length `1` from `id` to `id ∘ f` (the charts of `M = ℝᵏ`, HA
Example 5.4.5.3). -/
def translHom {k : ℕ} (v : 𝔼 k) : IsotopyCharts.Hom (idChart k) (idChart k) where
  emb := translEmb v 1
  len := 1
  path := translPath v
  len_nonneg := zero_le_one
  path_le t ht := by
    show translEmb v (max 0 (min t 1)) = translEmb v (max 0 (min 0 1))
    rw [max_eq_left (min_le_of_left_le ht), max_eq_left (min_le_left _ _)]
  path_ge t ht := by
    show translEmb v (max 0 (min t 1)) = translEmb v (max 0 (min 1 1))
    rw [min_eq_right ht, min_self]
  path_zero := Subtype.ext (ContinuousMap.ext fun x => by
    show x + (max 0 (min 0 1) : ℝ) • v = x
    simp only [zero_le_one, inf_of_le_left, max_self, zero_smul, add_zero])
  path_len := Subtype.ext (ContinuousMap.ext fun x => by
    show x + (max 0 (min 1 1) : ℝ) • v = x + (1 : ℝ) • v
    simp only [min_self, zero_le_one, sup_of_le_right, one_smul])

/-- The translation of `ℝ¹` by `1`, with its straight-line isotopy from the identity chart: a
genuine morphism of `B_M` for `M = ℝ¹` (HA Definition 5.4.5.1, Example 5.4.5.3). -/
def isotopyChartsHom_model : IsotopyCharts.Hom (idChart 1) (idChart 1) :=
  translHom (EuclideanSpace.single 0 1)

/-- The model is not an identity: its isotopy has length `1`. -/
theorem isotopyChartsHom_model_ne_id : isotopyChartsHom_model ≠ 𝟙 (idChart 1) := fun h => by
  have := congrArg (fun p : idChart 1 ⟶ idChart 1 => p.len) h
  exact one_ne_zero this

/-- `BTop(0)` is the trivial category: `Emb(ℝ⁰, ℝ⁰)` is a point. -/
theorem btop_zero_subsingleton (X Y : BTop 0) : Subsingleton (X ⟶ Y) :=
  ⟨fun _ _ => Subtype.ext (ContinuousMap.ext fun _ => Subsingleton.elim (α := 𝔼 0) _ _)⟩

/-- The identity chart of `ℝᵏ`, as an object of `Disk(ℝᵏ)'`. -/
def idOpenChart (k : ℕ) : OpenChart k (𝔼 k) := ⟨ContinuousMap.id _, IsOpenEmbedding.id⟩

/-- The trivial case `M = ℝᵏ` of `Disk(M)'`: the identity chart is terminal. -/
def idOpenChart_terminal (k : ℕ) (j : OpenChart k (𝔼 k)) : Unique (j ⟶ idOpenChart k) where
  default := ⟨j, rfl⟩
  uniq f := Subtype.ext (Subtype.ext (ContinuousMap.ext fun x => DFunLike.congr_fun f.2 x))

/-- The chosen chart of an open disk `U` has image `U`. -/
theorem range_openDisk_chart {k : ℕ} {M : Type u} [TopologicalSpace M] (U : OpenDisk k M) :
    Set.range (OpenDisk.chart U).1 = U.1 := by
  change Set.range (Subtype.val ∘ (Classical.choice U.2.2).symm) = U.1
  rw [Set.range_comp, (Classical.choice U.2.2).symm.range_coe, Set.image_univ, Subtype.range_coe]

/-- The chart section is a strict section of `φ : Disk(M)' → Disk(M)` on objects. -/
theorem chartSection_toOpenDisk_obj {k : ℕ} {M : Type u} [TopologicalSpace M]
    (U : OpenDisk k M) :
    (OpenChart.toOpenDisk k M).obj ((OpenDisk.chartSection k M).obj U) = U :=
  Subtype.ext (range_openDisk_chart U)

/-- The morphism `j → j'` of `Disk(M)'` for `j(ℝᵏ) ⊆ j'(ℝᵏ)` is `j'⁻¹ ∘ j`: `j' ∘ f = j`. -/
theorem openChart_homOfRangeSubset_comp {k : ℕ} {M : Type u} [TopologicalSpace M]
    (j j' : OpenChart k M) (hs : Set.range j.1 ⊆ Set.range j'.1) (x : 𝔼 k) :
    j'.1 ((OpenChart.homOfRangeSubset j j' hs).1.1 x) = j.1 x :=
  DFunLike.congr_fun (OpenChart.homOfRangeSubset j j' hs).2 x

/-- `c^⊗` keeps the length and the order: the `i`-th chart of `c^⊗(U₁, …, Uₙ)` has image
`Uᵢ`. -/
theorem tensorChartSection_obj_range {k : ℕ} {M : Type u} [TopologicalSpace M]
    (X : OpenDisk.Tensor k M) (i : Fin X.obj.len) :
    Set.range (((OpenDisk.tensorChartSection k M).obj X).obj.obj i).1 = (X.obj.obj i).1 :=
  range_openDisk_chart _

/-- `ψ` keeps the length and the order of the disks: the `i`-th colour of `ψ(U₁, …, Uₙ)` is a
chart with image `Uᵢ`. -/
theorem tensorToManifoldLittleCubesOperad_obj_range {k : ℕ} {M : Type u} [TopologicalSpace M]
    (X : OpenDisk.Tensor k M) (i : Fin X.obj.len) :
    Set.range (((OpenDisk.tensorToManifoldLittleCubesOperad k M).obj X).obj.obj i).1 =
      (X.obj.obj i).1 :=
  range_openDisk_chart _

/-- `ψ` commutes strictly with the projections to `Fin∗`: it keeps the underlying partial map
`a ↦ α(a)` of every morphism of `Disk(M)^⊗`. -/
theorem tensorToManifoldLittleCubesOperad_map_fst (k : ℕ) (M : Type u) [TopologicalSpace M]
    (X Y : OpenDisk.Tensor k M) (f : X ⟶ Y) (a : Fin X.obj.len) :
    (((OpenDisk.tensorToManifoldLittleCubesOperad k M).map f).hom a).map Sigma.fst =
      (f.hom a).map Sigma.fst := by
  change Option.map _ (Option.map _ (Option.map _ (f.hom a))) = Option.map _ (f.hom a)
  rcases f.hom a with _ | ⟨j, p⟩ <;> rfl

/-- `ψ^⊗` is a map over `N(Fin∗)`, strictly: followed by the projection of `E_M^⊗` it is the
comparison `toNerve` followed by the projection `N(Disk(M))^⊗ → N(Fin∗)`. -/
theorem tensorToManifoldLittleCubesOperadNerve_finProj (k : ℕ) (M : Type) [TopologicalSpace M] :
    OpenDisk.tensorToManifoldLittleCubesOperadNerve k M ≫ ManifoldLittleCubes.finProj k M =
      LocallyDiscreteTop.toNerve ≫ OpenDisk.tensorProj k M := by
  ext n σ
  refine ULift.ext _ _ (CategoryTheory.Functor.hext (fun _ => rfl) fun i j h => heq_of_eq ?_)
  change FinPointed.ofPartial _ = FinPointed.ofPartial _
  refine congrArg FinPointed.ofPartial (funext fun a => ?_)
  exact tensorToManifoldLittleCubesOperad_map_fst k M _ _
    (LocallyDiscreteTop.edge (n := n.unop.len) σ i j (leOfHom h)) a

/-- `ψ` keeps the length: the two-disk object `(ℝ¹, ℝ¹)` of `Disk(ℝ¹)^⊗` goes to an object of
length `2`. -/
theorem tensorToManifoldLittleCubesOperad_len_two :
    ((OpenDisk.tensorToManifoldLittleCubesOperad 1 (𝔼 1)).obj
      (⟨⟨2, fun _ => ⟨Set.univ, isOpen_univ, ⟨Homeomorph.Set.univ (𝔼 1)⟩⟩⟩⟩ :
        OpenDisk.Tensor 1 (𝔼 1))).obj.len = 2 :=
  rfl

/-- The two-disk object `(ℝ¹, ℝ¹)` of `Disk(ℝ¹)^⊗` goes under `ψ` to two charts whose images
are both `ℝ¹`, in order. -/
theorem tensorToManifoldLittleCubesOperad_two_disks :
    ∀ i : Fin 2, Set.range (((OpenDisk.tensorToManifoldLittleCubesOperad 1 (𝔼 1)).obj
      (⟨⟨2, fun _ => ⟨Set.univ, isOpen_univ, ⟨Homeomorph.Set.univ (𝔼 1)⟩⟩⟩⟩ :
        OpenDisk.Tensor 1 (𝔼 1))).obj.obj i).1 = Set.univ :=
  fun _ => range_openDisk_chart _

end Topology.BTop.Sanity
