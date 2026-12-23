/-
Tests for the basics away from the cone-locus.
-/
import Canon.AlgebraicTopology.FactorizationHomology.Stratified
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.OverSliceRightFibration
import Canon.Lemmas.Topology.Conical.ChartFamily
import Canon.Lemmas.Topology.Conical.GlobalChart
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Assembly.EmbeddingSpace
import Canon.Lemmas.Topology.Conical.NerveEdge

/-!
# Tests for `D_{>U}`

* Over the line, which is its own cone-locus, no basic avoids the cone-locus.
* Over the line stratified at a point a line lies in a leg, away from the point, and is sent to
  the line; the stratified line over itself is not of that kind.
* The source of an edge into an object of `D_{>U}` is one, so `D_{>U} → Bsc` is a right
  fibration, as `D_U → Bsc` is one: `D_{>U}` is a category of basics.
-/

noncomputable section

namespace ConeLocusSanity

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet Topology
open Topology.ConicalLevel

/-- The line. -/
def line : BscInfty :=
  ⟨Conical.euclidean 1,
    let ⟨φ, hφ, _, _, h⟩ := Conical.exists_chart_euclidean 1; ⟨φ, hφ, h⟩⟩

/-- The line stratified at a point. -/
def stratifiedLine : BscInfty :=
  ⟨Conical.coneFiniteSet Bool,
    let ⟨φ, hφ, _, _, h⟩ := Conical.exists_chart_coneFiniteSet Bool; ⟨φ, hφ, h⟩⟩

/-- A leg of the stratified line misses the cone-locus and the cone point lies in it. -/
theorem coneLocus_stratifiedLine :
    (OpenCone.apex : OpenCone Bool) ∈ coneLocus stratifiedLine.toSnglr.space ∧
      ∀ t : NNReal, t ≠ 0 →
        (OpenCone.mk t true : OpenCone Bool) ∉ coneLocus stratifiedLine.toSnglr.space := by
  constructor
  · intro y
    exact (bot_le : (⊥ : WithBot (Conical.finiteStratifiedSpace Bool).poset) ≤ _)
  · intro t ht h
    have h₂ : (Conical.finiteStratifiedSpace Bool).openConeStrat (OpenCone.mk t true) =
        WithUpper.toUpper ((PUnit.unit : PUnit.{1}) : WithBot PUnit.{1}) := if_neg ht
    have h₁ := h (OpenCone.apex : OpenCone Bool)
    change (Conical.finiteStratifiedSpace Bool).openConeStrat (OpenCone.mk t true) ≤ _ at h₁
    rw [h₂] at h₁
    exact WithBot.not_coe_le_bot _ h₁

/-- The edge of an object over `Z` leads from its manifold to `Z`. -/
theorem overEdge_faces {Z : SnglrInfty}
    (s : InfinityCat.altSliceOver (Y := Δ[0]) (SSet.const (snglrNerve.vertex Z)) _⦋0⦌) :
    snglrNerve.δ 1 (snglrNerve.overEdge s) = (InfinityCat.altSliceOver.forget _).app _ s ∧
      snglrNerve.δ 0 (snglrNerve.overEdge s) = snglrNerve.vertex Z := by
  obtain ⟨⟨G, v⟩, h0, h1⟩ := s
  let u : (Δ[0] : SSet.{1}) _⦋0⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 _)
  let z : (Δ[0] : SSet.{1}) _⦋1⦌ := SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)
  refine ⟨?_, ?_⟩
  · refine Eq.trans ?_ (ConcreteCategory.congr_hom (congr_app h0 (op ⦋0⦌))
      (show (SSet.stdSimplex.obj ⦋0⦌ ⊗ Δ[0] : SSet.{1}) _⦋0⦌ from (u, u)))
    refine (SSet.δ_naturality_apply G 1 _).symm.trans (congrArg (G.app _) ?_)
    exact Prod.ext (Prod.ext (SSet.stdSimplex.objEquiv.injective (by ext i; simp))
      (SSet.stdSimplex.objEquiv.injective (by ext i; simp)))
      (SSet.stdSimplex.objEquiv.injective (by ext i; fin_cases i; rfl))
  · refine Eq.trans ?_ ((ConcreteCategory.congr_hom (congr_app h1 (op ⦋0⦌))
      (show (SSet.stdSimplex.obj ⦋0⦌ ⊗ Δ[0] : SSet.{1}) _⦋0⦌ from (u, u))).trans ?_)
    · refine (SSet.δ_naturality_apply G 0 _).symm.trans (congrArg (G.app _) ?_)
      exact Prod.ext (Prod.ext (SSet.stdSimplex.objEquiv.injective (by ext i; simp))
        (SSet.stdSimplex.objEquiv.injective (by ext i; simp)))
        (SSet.stdSimplex.objEquiv.injective (by ext i; fin_cases i; rfl))
    · change snglrNerve.map _ (snglrNerve.vertex Z) = snglrNerve.vertex Z
      rw [show SimplexCategory.const ⦋0⦌ _ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id]
      exact Functor.map_id_apply _ _ _

/-- The morphism as an object over its target. -/
theorem exists_over_edge {X Z : SnglrInfty} (f : X ⟶ Z) :
    ∃ s : InfinityCat.altSliceOver (Y := Δ[0]) (SSet.const (snglrNerve.vertex Z)) _⦋0⦌,
      (InfinityCat.altSliceOver.forget _).app (op ⦋0⦌) s = snglrNerve.vertex X ∧
        snglrNerve.overEdge s =
          (CoherentNerve.ofNerve SnglrInfty).app (op ⦋1⦌) (ComposableArrows.mk₁ f) := by
  let e : snglrNerve _⦋1⦌ := (CoherentNerve.ofNerve SnglrInfty).app (op ⦋1⦌) (ComposableArrows.mk₁ f)
  have h₁ : snglrNerve.δ 1 e = snglrNerve.vertex X := by
    rw [← snglrNerve.ofNerve_mk₀]
    exact (SSet.δ_naturality_apply (CoherentNerve.ofNerve SnglrInfty) (n := 0) 1 _).symm.trans
      (congrArg _ (ComposableArrows.ext₀ rfl))
  have h₀ : snglrNerve.δ 0 e = snglrNerve.vertex Z := by
    rw [← snglrNerve.ofNerve_mk₀]
    exact (SSet.δ_naturality_apply (CoherentNerve.ofNerve SnglrInfty) (n := 0) 0 _).symm.trans
      (congrArg _ (ComposableArrows.ext₀ rfl))
  refine ⟨⟨(snd _ _ ≫ SSet.yonedaEquiv.symm e, SSet.yonedaEquiv.symm (snglrNerve.vertex X)),
    ?_, ?_⟩, Equiv.apply_symm_apply _ _, Functor.map_id_apply snglrNerve _ e⟩
  · ext d ⟨x, y⟩
    change snglrNerve.map _ e = snglrNerve.map _ (snglrNerve.vertex X)
    rw [← h₁]
    refine Eq.trans ?_ (Functor.map_comp_apply snglrNerve _ _ e)
    congr 3
    refine Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_)))
    obtain ⟨x⟩ := x
    change (0 : Fin 2) = Fin.succAbove 1 (x.toOrderHom a)
    rw [Subsingleton.elim (α := Fin 1) (x.toOrderHom a) 0]
    rfl
  · ext d ⟨x, y⟩
    change snglrNerve.map _ e = snglrNerve.map _ (snglrNerve.vertex Z)
    rw [← h₀]
    refine Eq.trans ?_ (Functor.map_comp_apply snglrNerve _ _ e)
    congr 3

/-- The line as the leg `t ↦ exp t` of the stratified line. -/
theorem exists_leg :
    ∃ f : line.toSnglr ⟶ stratifiedLine.toSnglr, ∀ z,
      f.1 z ∉ coneLocus stratifiedLine.toSnglr.space := by
  let φ : BasicChart ConicallySmoothStructure (Conical.coneFiniteSet Bool).toStratifiedSpace :=
    BasicChart.mapStr (fun _ => toStructure 2) (Conical.legChart true 0 1)
  haveI : IsEmpty φ.link.carrier := inferInstanceAs (IsEmpty PEmpty)
  refine ⟨⟨fun z => φ.map (z.2, OpenCone.apex),
    isOpenEmbeddingFamily_chart (Y := Conical.coneFiniteSet Bool) (φ := φ)
      (Set.mem_image_of_mem (BasicChart.mapStr fun _ => toStructure 2)
        ((Conical.exists_coneFiniteSet Bool).choose_spec (Or.inr ⟨true, 0, 1, one_pos, rfl⟩)))
      (Fin 0 → ℝ)⟩, fun z => ?_⟩
  exact coneLocus_stratifiedLine.2 _ (ne_of_gt (Real.toNNReal_pos.2 (Real.exp_pos _)))

/-- Over the line there is no object away from the cone-locus, all of the line. -/
theorem isEmpty_offConeLocus_line :
    IsEmpty ((Entrance.offConeLocus line : SSet.{1}) _⦋0⦌) := by
  refine ⟨fun ⟨s, hs, hs'⟩ => ?_⟩
  replace hs' := (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 hs'
  obtain ⟨φ, hφ, -⟩ := (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 hs
  have hsrc : (snglrNerve.overEdge s).obj ⟨⟨0⟩⟩ =
      ((InfinityCat.altSliceOver.forget _).app _ s : snglrNerve _⦋0⦌).obj ⟨⟨0⟩⟩ :=
    congrArg (fun w : snglrNerve _⦋0⦌ => w.obj ⟨⟨0⟩⟩) (overEdge_faces s).1
  have htarget : (snglrNerve.overEdge s).obj ⟨⟨1⟩⟩ = line.toSnglr :=
    congrArg (fun w : snglrNerve _⦋0⦌ => w.obj ⟨⟨0⟩⟩) (overEdge_faces s).2
  let z : (Fin 0 → ℝ) × ((snglrNerve.overEdge s).obj ⟨⟨0⟩⟩).space.carrier :=
    (0, (congrArg (fun w : SnglrInfty => w.space.carrier) hsrc).mpr (φ.map (0, OpenCone.apex)))
  have huniv : coneLocus ((snglrNerve.overEdge s).obj ⟨⟨1⟩⟩).space = Set.univ := by
    rw [htarget]
    exact Set.eq_univ_of_forall fun _ _ => le_rfl
  exact hs' z (huniv ▸ Set.mem_univ _)

/-- Over the stratified line the leg is an object away from the cone point. -/
theorem exists_object_stratifiedLine :
    ∃ s : (Entrance.offConeLocus stratifiedLine : SSet.{1}) _⦋0⦌,
      (InfinityCat.altSliceOver.forget _).app _ s.1 = snglrNerve.vertex line.toSnglr := by
  obtain ⟨f, hf⟩ := exists_leg
  obtain ⟨s, hs, he⟩ := exists_over_edge f
  refine ⟨⟨s, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 ?_,
    (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 ?_⟩, hs⟩
  · exact (congrArg (fun v => (snglrNerve.space v).IsBasic) hs).mpr line.2
  · change ∀ z, _
    rw [he]
    intro z
    rw [show snglrNerve.edgeHom ((CoherentNerve.ofNerve SnglrInfty).app (op ⦋1⦌)
      (ComposableArrows.mk₁ f)) = f from
      CoherentNerve.underlying_ofOrderFunctor_map_edgePath _ _ _ _]
    exact hf z

/-- Over the stratified line its identity is an object of the entrance category that is not away
from the cone-locus: its image contains the cone point, and also points off the cone-locus. -/
theorem exists_object_not_mem_stratifiedLine :
    ∃ s, (InfinityCat.altSliceOver.forget _).app _ s =
        snglrNerve.vertex stratifiedLine.toSnglr ∧
      s ∈ (Entrance stratifiedLine.toSnglr).obj (op ⦋0⦌) ∧
      (∃ z, (snglrNerve.edgeHom (snglrNerve.overEdge s)).1 z ∉
        coneLocus ((snglrNerve.overEdge s).obj ⟨⟨1⟩⟩).space) ∧
      s ∉ (Entrance.offConeLocus stratifiedLine).obj (op ⦋0⦌) := by
  obtain ⟨s, hs, he⟩ := exists_over_edge (𝟙 stratifiedLine.toSnglr)
  have hedge : snglrNerve.edgeHom ((CoherentNerve.ofNerve SnglrInfty).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (𝟙 stratifiedLine.toSnglr))) = 𝟙 stratifiedLine.toSnglr :=
    CoherentNerve.underlying_ofOrderFunctor_map_edgePath _ _ _ _
  refine ⟨s, hs, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2
    ((congrArg (fun v => (snglrNerve.space v).IsBasic) hs).mpr stratifiedLine.2), ?_, fun h => ?_⟩
  · rw [he, hedge]
    exact ⟨(0, OpenCone.mk 1 true), coneLocus_stratifiedLine.2 1 one_ne_zero⟩
  · have h' := (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 h.2
    change ∀ z, _ at h'
    rw [he] at h'
    rw [hedge] at h'
    exact h' (0, OpenCone.apex) coneLocus_stratifiedLine.1

/-- The basic of an object of `D_{>U}` is the one over `U`. -/
theorem toBsc_ι (U : BscInfty) :
    Entrance.offConeLocus.toBsc U ≫ bscNerveι =
      (Entrance.offConeLocus U).ι ≫ InfinityCat.altSliceOver.forget _ :=
  rfl

/-! ### Property (i): closure under precomposition -/

/-- Two points on a path inside one stratum. -/
def SameStratum (X : SnglrInfty) (x y : X.space.carrier) : Prop :=
  ∃ γ : C(ℝ, X.space.carrier), γ 0 = x ∧ γ 1 = y ∧
    ∀ a b, X.space.toStratifiedSpace.strat (γ a) = X.space.toStratifiedSpace.strat (γ b)

/-- The path components of the strata. -/
abbrev Strata (X : SnglrInfty) : Type :=
  Quot (SameStratum X)

/-- The stratum of a piece. -/
def Strata.value {X : SnglrInfty} : Strata X → WithUpper X.space.toStratifiedSpace.poset :=
  Quot.lift X.space.toStratifiedSpace.strat fun _ _ ⟨_, h₀, h₁, h⟩ => h₀ ▸ h₁ ▸ h 0 1

/-- An open embedding takes a path inside a stratum to one. -/
theorem SameStratum.map {X Y : SnglrInfty} (f : X ⟶ Y) {x y : X.space.carrier}
    (h : SameStratum X x y) : SameStratum Y (f.1 (0, x)) (f.1 (0, y)) := by
  obtain ⟨γ, rfl, rfl, hγ⟩ := h
  let c : C(ℝ, (Fin 0 → ℝ) × X.space.carrier) :=
    (ContinuousMap.const ℝ (0 : Fin 0 → ℝ)).prodMk γ
  exact ⟨⟨fun a => f.1 (c a), (continuous_snd.comp f.2.1.continuous).comp c.continuous⟩,
    rfl, rfl, f.2.strat_apply_eq c hγ⟩

/-- An open embedding read on the pieces of strata. -/
def Strata.map {X Y : SnglrInfty} (f : X ⟶ Y) : Strata X → Strata Y :=
  Quot.map (fun x => f.1 (0, x)) fun _ _ h => h.map f

theorem Strata.map_id (X : SnglrInfty) (p : Strata X) : Strata.map (𝟙 X) p = p := by
  induction p using Quot.ind
  rfl

theorem Strata.map_comp {X Y Z : SnglrInfty} (f : X ⟶ Y) (g : Y ⟶ Z) (p : Strata X) :
    Strata.map (f ≫ g) p = Strata.map g (Strata.map f p) := by
  induction p using Quot.ind
  rfl

/-- Embeddings in one family send a point into one piece of a stratum. -/
theorem Strata.map_eq_of_path {X Y : SnglrInfty}
    (e : (embeddingSpace X.space Y.space) _⦋1⦌) {f g : X ⟶ Y}
    (hf : (embeddingSpace X.space Y.space).δ 1 e = f)
    (hg : (embeddingSpace X.space Y.space).δ 0 e = g) (p : Strata X) :
    Strata.map f p = Strata.map g p := by
  subst hf hg
  induction p using Quot.ind with
  | mk x =>
    let t₀ := simplexMap (⇑(SimplexCategory.δ (1 : Fin 2)).toOrderHom) (0 : Fin 0 → ℝ)
    let t₁ := simplexMap (⇑(SimplexCategory.δ (0 : Fin 2)).toOrderHom) (0 : Fin 0 → ℝ)
    let c : C(ℝ, (Fin 1 → ℝ) × X.space.carrier) :=
      ⟨fun a => (t₀ + a • (t₁ - t₀), x), by fun_prop⟩
    refine Quot.sound ⟨⟨fun a => e.1 (c a), (continuous_snd.comp e.2.1.continuous).comp c.continuous⟩,
      ?_, ?_, e.2.strat_apply_eq c fun _ _ => rfl⟩
    · show e.1 (t₀ + (0 : ℝ) • (t₁ - t₀), x) = e.1 (t₀, x)
      rw [zero_smul, add_zero]
    · show e.1 (t₀ + (1 : ℝ) • (t₁ - t₀), x) = e.1 (t₁, x)
      rw [one_smul, add_sub_cancel]

/-- The pieces of strata as a functor. -/
def strata : SnglrInfty ⥤ InducedCategory (Type) Strata where
  obj X := X
  map f := InducedCategory.homMk (TypeCat.ofHom (Strata.map f))
  map_id X := InducedCategory.Hom.ext (ConcreteCategory.hom_ext _ _ (Strata.map_id X))
  map_comp f g := InducedCategory.Hom.ext (ConcreteCategory.hom_ext _ _ (Strata.map_comp f g))

/-- Embeddings in one family send each piece of a stratum to one. -/
theorem strata_constant : CoherentNerve.IsConstantOnEdges strata := fun _ _ e =>
  InducedCategory.Hom.ext (ConcreteCategory.hom_ext _ _ (Strata.map_eq_of_path e rfl rfl))

/-- A simplex of singular manifolds gives a chain of maps of strata. -/
def toStrata : snglrNerve ⟶ nerve (InducedCategory (Type) Strata) where
  app d := ↾fun S => CoherentNerve.toNerveApp strata_constant d.unop.len S
  naturality _ _ f := by
    ext S
    exact CoherentNerve.toNerveApp_naturality strata_constant f.unop S

/-- An arrow of strata meets no least stratum of its target. -/
def MissesLeast (c : ComposableArrows (InducedCategory (Type) Strata) 1) : Prop :=
  ∀ p : Strata (c.obj 0), ∃ q : Strata (c.obj 1),
    ¬ Strata.value ((c.map (homOfLE (Fin.zero_le 1))).hom p) ≤ Strata.value q

/-- The condition on an object is that its arrow of strata misses the least stratum. -/
theorem missesLeast_iff {Z : SnglrInfty}
    (s : InfinityCat.altSliceOver (Y := Δ[0]) (SSet.const (snglrNerve.vertex Z)) _⦋0⦌) :
    MissesLeast (toStrata.app _ (snglrNerve.overEdge s)) ↔
      ∀ z, (snglrNerve.edgeHom (snglrNerve.overEdge s)).1 z ∉
        coneLocus ((snglrNerve.overEdge s).obj ⟨⟨1⟩⟩).space := by
  constructor
  · intro h z hz
    obtain ⟨q, hq⟩ :=
      h (Quot.mk (SameStratum ((snglrNerve.overEdge s).obj ⟨⟨0⟩⟩)) z.2)
    obtain ⟨y, rfl⟩ :=
      Quot.exists_rep (r := SameStratum ((snglrNerve.overEdge s).obj ⟨⟨1⟩⟩)) q
    refine hq (le_of_eq_of_le (b := ((snglrNerve.overEdge s).obj ⟨⟨1⟩⟩).space.toStratifiedSpace.strat
      ((snglrNerve.edgeHom (snglrNerve.overEdge s)).1 z)) ?_ (hz y))
    exact congrArg (fun w => ((snglrNerve.overEdge s).obj ⟨⟨1⟩⟩).space.toStratifiedSpace.strat
      ((snglrNerve.edgeHom (snglrNerve.overEdge s)).1 w))
      (Prod.ext (Subsingleton.elim (α := Fin 0 → ℝ) _ _) rfl)
  · intro h p
    obtain ⟨x, rfl⟩ :=
      Quot.exists_rep (r := SameStratum ((snglrNerve.overEdge s).obj ⟨⟨0⟩⟩)) p
    obtain ⟨y, hy⟩ := not_forall.1 (h (0, x))
    exact ⟨Quot.mk (SameStratum ((snglrNerve.overEdge s).obj ⟨⟨1⟩⟩)) y, hy⟩

/-- Precomposition keeps an arrow off the least stratum. -/
theorem MissesLeast.precomp {c : ComposableArrows (InducedCategory (Type) Strata) 2}
    (h : MissesLeast ((nerve _).δ 0 c)) : MissesLeast ((nerve _).δ 1 c) := by
  obtain ⟨_, _, _, f, g, rfl⟩ := ComposableArrows.mk₂_surjective c
  unfold MissesLeast at h ⊢
  intro p
  exact h (f.hom p)

/-- An arrow followed by an identity misses the least stratum only if it does. -/
theorem MissesLeast.cancel {c : ComposableArrows (InducedCategory (Type) Strata) 2} {Z}
    (hc : (nerve _).δ 0 c = ComposableArrows.mk₁ (𝟙 Z))
    (h : MissesLeast ((nerve _).δ 1 c)) : MissesLeast ((nerve _).δ 2 c) := by
  obtain ⟨X, Y, W, f, g, rfl⟩ := ComposableArrows.mk₂_surjective c
  have hY : Y = Z := congrArg (fun x : ComposableArrows _ 1 => x.obj 0) hc
  have hW : W = Z := congrArg (fun x : ComposableArrows _ 1 => x.obj 1) hc
  subst hY hW
  have hg : g = 𝟙 _ := by
    exact (Functor.congr_hom hc (homOfLE (Fin.zero_le 1))).trans
      ((Category.id_comp _).trans (Category.comp_id _))
  subst hg
  unfold MissesLeast at h ⊢
  intro p
  obtain ⟨q, hq⟩ := h p
  exact ⟨q, hq⟩

/-- An object over `Z` with an edge to one off the cone-locus is itself off it: the image of a
composite embedding lies in that of the last one. -/
theorem not_mem_coneLocus_of_edge {Z : SnglrInfty}
    (e : InfinityCat.altSliceOver (Y := Δ[0]) (SSet.const (snglrNerve.vertex Z)) _⦋1⦌)
    (h : ∀ z, (snglrNerve.edgeHom (snglrNerve.overEdge ((InfinityCat.altSliceOver _).δ 0 e))).1 z ∉
      coneLocus ((snglrNerve.overEdge ((InfinityCat.altSliceOver _).δ 0 e)).obj ⟨⟨1⟩⟩).space) :
    ∀ z, (snglrNerve.edgeHom (snglrNerve.overEdge ((InfinityCat.altSliceOver _).δ 1 e))).1 z ∉
      coneLocus ((snglrNerve.overEdge ((InfinityCat.altSliceOver _).δ 1 e)).obj ⟨⟨1⟩⟩).space := by
  let low : (Δ[1] : SSet.{1}) _⦋2⦌ := SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ 0)
  let high : (Δ[1] : SSet.{1}) _⦋2⦌ := SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ 1)
  let z : (Δ[0] : SSet.{1}) _⦋2⦌ :=
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)
  let G := e.1.1 ≫ toStrata
  let T : (nerve (InducedCategory (Type) Strata)) _⦋2⦌ := G.app _ ((low, z), high)
  let T' : (nerve (InducedCategory (Type) Strata)) _⦋2⦌ := G.app _ ((high, z), low)
  have hid : (nerve _).δ 0 T = ComposableArrows.mk₁ (𝟙 (strata.obj Z)) := by
    refine (SSet.δ_naturality_apply G 0 _).symm.trans (Eq.trans (congrArg (G.app _) (?_ : _ =
      ι₁.app _ ((SSet.stdSimplex.objEquiv.symm (𝟙 _), SSet.stdSimplex.objEquiv.symm
        (SimplexCategory.const _ _ 0)) : (SSet.stdSimplex.obj ⦋1⦌ ⊗ Δ[0] : SSet.{1}) _⦋1⦌))) ?_)
    · exact Prod.ext (Prod.ext (SSet.stdSimplex.objEquiv.injective (by ext i; fin_cases i <;> rfl))
        (SSet.stdSimplex.objEquiv.injective (by ext i; simp)))
        (SSet.stdSimplex.objEquiv.injective (by ext i; fin_cases i <;> rfl))
    refine Eq.trans (congrArg (toStrata.app _) ((ConcreteCategory.congr_hom
      (congr_app e.2.2 (op ⦋1⦌)) _).trans ?_))
      ((CoherentNerve.toNerveApp_ofOrderFunctor strata_constant 1
        (ComposableArrows.mk₁ (𝟙 Z))).trans
        (ComposableArrows.ext₁ rfl rfl ((strata.map_id Z).trans
          ((Category.id_comp _).trans (Category.comp_id _)).symm)))
    change snglrNerve.map _ (snglrNerve.vertex Z) = _
    rw [← snglrNerve.ofNerve_mk₀]
    exact (NatTrans.naturality_apply (CoherentNerve.ofNerve SnglrInfty) _ _).symm.trans
      (congrArg _ (ComposableArrows.ext₁ rfl rfl (by simp; rfl)))
  have ht : (nerve _).δ 0 T' = toStrata.app _
      (snglrNerve.overEdge ((InfinityCat.altSliceOver _).δ 0 e)) := by
    refine (SSet.δ_naturality_apply G 0 _).symm.trans (congrArg (G.app _) ?_)
    exact Prod.ext (Prod.ext (SSet.stdSimplex.objEquiv.injective (by ext i; fin_cases i <;> rfl))
      (SSet.stdSimplex.objEquiv.injective (by ext i; simp)))
      (SSet.stdSimplex.objEquiv.injective (by ext i; fin_cases i <;> rfl))
  have hd : (nerve _).δ 1 T' = (nerve _).δ 1 T := by
    refine (SSet.δ_naturality_apply G 1 _).symm.trans
      (Eq.trans (congrArg (G.app _) ?_) (SSet.δ_naturality_apply G 1 _))
    exact Prod.ext (Prod.ext (SSet.stdSimplex.objEquiv.injective (by ext i; fin_cases i <;> rfl))
      (SSet.stdSimplex.objEquiv.injective (by ext i; simp)))
      (SSet.stdSimplex.objEquiv.injective (by ext i; fin_cases i <;> rfl))
  have hs : (nerve _).δ 2 T = toStrata.app _
      (snglrNerve.overEdge ((InfinityCat.altSliceOver _).δ 1 e)) := by
    refine (SSet.δ_naturality_apply G 2 _).symm.trans (congrArg (G.app _) ?_)
    exact Prod.ext (Prod.ext (SSet.stdSimplex.objEquiv.injective (by ext i; fin_cases i <;> rfl))
      (SSet.stdSimplex.objEquiv.injective (by ext i; simp)))
      (SSet.stdSimplex.objEquiv.injective (by ext i; fin_cases i <;> rfl))
  rw [← missesLeast_iff, ← ht] at h
  rw [← missesLeast_iff, ← hs]
  exact MissesLeast.cancel hid (hd ▸ h.precomp)

/-- The inclusion followed by the projection, on the basics over `U`. -/
abbrev entranceToBsc (U : BscInfty) : (Entrance U.toSnglr : SSet.{1}) ⟶ bscNerve :=
  liftBsc ((Entrance U.toSnglr).ι ≫ InfinityCat.altSliceOver.forget _)
    fun s => by simpa using s.2 (𝟙 _)

/-- `D_U → Bsc` is a right fibration. -/
theorem isRightFibration_entranceToBsc (U : BscInfty) :
    InfinityCat.IsRightFibration (entranceToBsc U) := by
  intro n i hi σ₀ τ hτ
  have h := (InfinityCat.LiftsHomotopiesFromOne.altSliceOver_forget
    (snglrNerve.vertex U.toSnglr)).isRightFibration
  rw [show SSet.yonedaEquiv.symm (snglrNerve.vertex U.toSnglr) =
    SSet.const (snglrNerve.vertex U.toSnglr) from SSet.yonedaEquiv.symm_apply_eq.2 (by rfl)] at h
  obtain ⟨σ, hσ, hστ⟩ := h n i hi (σ₀ ≫ (Entrance U.toSnglr).ι) (τ ≫ bscNerveι)
    (by rw [← Category.assoc, ← hτ]; rfl)
  have hr : Subcomplex.range σ ≤ Entrance U.toSnglr :=
    InfinityCat.range_le_fullSubcomplex _ fun y => by
      have e := ConcreteCategory.congr_hom (congr_app hστ _) y
      show (snglrNerve.space ((σ ≫ InfinityCat.altSliceOver.forget _).app _ y)).IsBasic
      rw [hστ]
      exact ((τ.app _ y).obj ⟨⟨0⟩⟩).2
  refine ⟨Subcomplex.lift σ hr, ?_, ?_⟩
  · rw [← cancel_mono (Entrance U.toSnglr).ι, Category.assoc, Subcomplex.lift_ι, hσ]
  · refine bscNerve.hom_ext (Eq.trans ?_ hστ)
    rfl

/-- **Property (i)**: `D_{>U} → Bsc` is a right fibration. -/
theorem isRightFibration_toBsc (U : BscInfty) :
    InfinityCat.IsRightFibration (Entrance.offConeLocus.toBsc U) := by
  intro n i hi σ₀ τ hτ
  have hle : Entrance.offConeLocus U ≤ Entrance U.toSnglr := inf_le_left
  obtain ⟨σ, hσ, hστ⟩ := isRightFibration_entranceToBsc U n i hi (σ₀ ≫ Subcomplex.homOfLE hle) τ
    (Eq.trans rfl hτ)
  have hhorn : ∀ (y : (Δ[n + 1] : SSet.{1}) _⦋0⦌) (hy : y ∈ (Λ[n + 1, i]).obj (op ⦋0⦌)),
      (σ.app _ y).1 ∈ (Entrance.offConeLocus U).obj (op ⦋0⦌) := fun y hy => by
    have h := congrArg (fun φ => (φ.app _ ⟨y, hy⟩).1) hσ
    exact h ▸ (σ₀.app _ ⟨y, hy⟩).2
  have hrange : Subcomplex.range (σ ≫ (Entrance U.toSnglr).ι) ≤ Entrance.offConeLocus U := by
    refine le_inf ?_ (InfinityCat.range_le_fullSubcomplex _ fun y => ?_)
    · rintro d _ ⟨y, rfl⟩
      exact (σ.app d y).2
    by_cases hy : y ∈ (Λ[n + 1, i]).obj (op ⦋0⦌)
    · exact (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 (hhorn y hy).2
    obtain rfl : n = 0 := by
      by_contra hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      exact hy (by rw [SSet.horn_obj_zero]; trivial)
    obtain rfl : i = 1 := by
      fin_cases i
      · exact absurd hi (lt_irrefl _)
      · rfl
    let e₀ : (Δ[1] : SSet.{1}) _⦋1⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 _)
    have hy₀ : y = (Δ[1] : SSet.{1}).δ 1 e₀ := by
      refine SSet.stdSimplex.ext _ _ fun j => ?_
      fin_cases j
      by_contra hne
      exact hy (fun hall => hne (by
        have := Set.eq_univ_iff_forall.1 hall 0
        simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff] at this
        obtain ⟨k, hk⟩ | hk := this
        · fin_cases k; exact hk
        · exact absurd hk (by decide)))
    have hy₁ : (Δ[1] : SSet.{1}).δ 0 e₀ ∈ (Λ[1, 1]).obj (op ⦋0⦌) := by
      intro hall
      have := Set.eq_univ_iff_forall.1 hall 0
      simp at this
      exact absurd this (by decide)
    subst hy₀
    have h₁ := (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 (hhorn _ hy₁).2
    have q₀ : (InfinityCat.altSliceOver _).δ 0 (σ.app _ e₀).1 =
        (σ.app _ ((Δ[1] : SSet.{1}).δ 0 e₀)).1 :=
      congrArg Subtype.val (SSet.δ_naturality_apply σ 0 e₀).symm
    have q₁ : (InfinityCat.altSliceOver _).δ 1 (σ.app _ e₀).1 =
        (σ.app _ ((Δ[1] : SSet.{1}).δ 1 e₀)).1 :=
      congrArg Subtype.val (SSet.δ_naturality_apply σ 1 e₀).symm
    change (σ.app _ _).1 ∈ _
    rw [← q₁]
    rw [← q₀] at h₁
    exact not_mem_coneLocus_of_edge (σ.app _ e₀).1 h₁
  refine ⟨Subcomplex.lift _ hrange, ?_, ?_⟩
  · rw [← cancel_mono (Entrance.offConeLocus U).ι, Category.assoc, Subcomplex.lift_ι,
      ← Category.assoc, hσ]
    rfl
  · exact Eq.trans rfl hστ

/-- `D_{>U}` as a category of basics. -/
def offConeLocusBasics (U : BscInfty) : CategoryOfBasics where
  carrier := Entrance.offConeLocus U
  toBsc := Entrance.offConeLocus.toBsc U
  isRightFibration := isRightFibration_toBsc U

/-- The leg is sent to the line. -/
theorem exists_toBsc_eq_line :
    ∃ s : (Entrance.offConeLocus stratifiedLine : SSet.{1}) _⦋0⦌,
      bscNerve.space ((Entrance.offConeLocus.toBsc stratifiedLine).app _ s) =
        line.toSnglr.space := by
  obtain ⟨s, hs⟩ := exists_object_stratifiedLine
  exact ⟨s, congrArg snglrNerve.space hs⟩

end ConeLocusSanity

end
