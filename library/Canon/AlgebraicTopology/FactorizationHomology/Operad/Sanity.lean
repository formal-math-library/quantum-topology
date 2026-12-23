import Canon.AlgebraicTopology.FactorizationHomology.Operad
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv


noncomputable section

namespace OperadSanity

open CategoryTheory Topology TopologicalSpace Opposite Simplicial
open scoped NNReal

/-- The open `{b}` of the discrete space `Bool`. -/
def single (b : Bool) : Opens Bool := ⟨{b}, isOpen_discrete _⟩

/-- `{true}` and `{false}` are disjoint. -/
theorem disjoint_single : Disjoint (single true) (single false) := by
  rw [disjoint_iff]
  ext x
  cases x <;>
    simp only [single, Opens.mk_inf_mk, Set.inf_eq_inter, Set.mem_singleton_iff,
      Bool.false_eq_true, not_false_eq_true, Set.inter_singleton_of_notMem, Opens.mk_empty,
      Opens.coe_bot, Set.mem_empty_iff_false]

/-- Disjoint opens `{true}, {false}` of `Bool` have a (binary) multimorphism to `Bool`. -/
theorem opens_binary_disjoint :
    Nonempty ((Opens.operad Bool).Mul (Fin 2) ![single true, single false] (⊤ : Opens Bool)) :=
  ⟨⟨fun i j h => by
    fin_cases i <;> fin_cases j
    · exact (h rfl).elim
    · exact disjoint_single
    · exact disjoint_single.symm
    · exact (h rfl).elim, fun _ => le_top⟩⟩

/-- Overlapping opens `{true}, Bool` have no multimorphism to `Bool`. -/
theorem opens_binary_overlap :
    ¬ Nonempty
      ((Opens.operad Bool).Mul (Fin 2) ![single true, (⊤ : Opens Bool)] (⊤ : Opens Bool)) := by
  rintro ⟨⟨h, -⟩⟩
  have h₀ : single true = ⊥ := disjoint_top.1 (h (show (0 : Fin 2) ≠ 1 by decide))
  have : true ∈ single true := rfl
  rw [h₀] at this
  exact this

/-- There is no unary multimorphism `Bool → {true}`: the source must lie in the target. -/
theorem opens_unary_not_contained :
    ¬ Nonempty ((Opens.operad Bool).Mul Unit (fun _ => (⊤ : Opens Bool)) (single true)) := by
  rintro ⟨⟨-, h⟩⟩
  have : false ∈ single true := h () (Set.mem_univ false)
  simp only [single, Opens.mem_mk, Set.mem_singleton_iff, Bool.false_eq_true] at this

/-- The empty open is a colour, and it maps into every open. -/
theorem opens_empty_colour :
    Nonempty ((Opens.operad Bool).Mul Unit (fun _ => (⊥ : Opens Bool)) (single true)) :=
  ⟨⟨fun i j h => (h (Subsingleton.elim i j)).elim, fun _ => bot_le⟩⟩

/-- `N(Disk(M))^⊗ ⊆ N(U(M))^⊗` is full: the multimorphisms of disks are those of their opens. -/
theorem diskPosetOperad_full {n : ℕ} (M : TopMfld n) {I : Type} [Finite I]
    (U : I → (TopMfld.diskPosetOperad M).Color) (V : (TopMfld.diskPosetOperad M).Color) :
    (TopMfld.diskPosetOperad M).Mul I U V = (Opens.operad M).Mul I (fun i => (U i).1) V.1 := rfl

/-- No colour of `Disk̄_{n/M}` is the empty open (a colour is a single disk). -/
theorem diskPosetOperad_colour_ne_bot {n : ℕ} (M : TopMfld n)
    (U : (TopMfld.diskPosetOperad M).Color) : U.1 ≠ ⊥ := by
  obtain ⟨U, ⟨e⟩⟩ := U
  rintro rfl
  have h := (e.symm 0).2
  rw [← SetLike.mem_coe, Opens.coe_bot] at h
  exact h

/-- `ℝⁿ` itself is a colour of `Disk̄_{n/ℝⁿ}`. -/
theorem diskPosetOperad_top_colour (n : ℕ) :
    ∃ U : (TopMfld.diskPosetOperad (TopMfld.euclidean n)).Color, U.1 = ⊤ :=
  ⟨⟨⊤, ⟨Homeomorph.Set.univ _⟩⟩, rfl⟩

/-- `ℝ⁰` is a point. -/
instance : Subsingleton (EuclideanSpace ℝ (Fin 0)) :=
  (EuclideanSpace.equiv (Fin 0) ℝ).injective.subsingleton

/-- In dimension `0` there are no binary operations: two embeddings of `ℝ⁰` into `ℝ⁰` never have
disjoint images. -/
theorem diskEmbMul_dim_zero_binary (e : Fin 2 → (TopMfld.euclidean 0 ⟶ TopMfld.euclidean 0))
    (f : TopMfld.euclidean 0 ⟶ TopMfld.euclidean 0) :
    IsEmpty (TopMfld.DiskEmbMul (TopMfld.euclidean 0) e f) := by
  refine ⟨fun p => ?_⟩
  let x : TopMfld.euclidean 0 := (0 : EuclideanSpace ℝ (Fin 0))
  have h := p.2.1 (show (0 : Fin 2) ≠ 1 by decide)
  refine Set.disjoint_left.1 h (Set.mem_range_self x) ?_
  rw [Subsingleton.elim (p.1.1 0 x) (p.1.1 1 x)]
  exact Set.mem_range_self x

/-- The nullary operation space of `Disk_{n/M}` is inhabited (the empty embedding). -/
theorem diskEmbMul_nullary {n : ℕ} (M : TopMfld n) (f : TopMfld.euclidean n ⟶ M) :
    Nonempty (TopMfld.DiskEmbMul M (I := Empty) (fun i => i.elim) f) :=
  ⟨⟨(fun i => i.elim, fun i => i.elim), fun i => i.elim, fun i => i.elim⟩⟩

/-- Every colour has an identity: `𝟙` with the constant path. -/
theorem diskEmbMul_unary_id {n : ℕ} (M : TopMfld n) (f : TopMfld.euclidean n ⟶ M) :
    Nonempty (TopMfld.DiskEmbMul M (fun _ : Unit => f) f) :=
  ⟨⟨(fun _ => 𝟙 _, fun _ => MoorePath.const f),
    fun i j h => (h (Subsingleton.elim i j)).elim, fun _ => ⟨rfl, rfl⟩⟩⟩

/-- The open embedding `ℝ¹ → B(0, 1)`, `x ↦ (1 + ‖x‖²)^{-1/2} x`. -/
def ballEmb : TopMfld.euclidean 1 ⟶ TopMfld.euclidean 1 :=
  TopMfld.homMk (fun x => (Homeomorph.unitBall x : EuclideanSpace ℝ (Fin 1)))
    (Metric.isOpen_ball.isOpenEmbedding_subtypeVal.comp Homeomorph.unitBall.isOpenEmbedding)

/-- `ballEmb` has image in the open unit ball. -/
theorem norm_ballEmb_lt (x : EuclideanSpace ℝ (Fin 1)) : ‖ballEmb.1 x‖ < 1 :=
  mem_ball_zero_iff.1 (Homeomorph.unitBall x).2

/-- The vector `2 e₀` of `ℝ¹`. -/
def v₂ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 2

/-- `‖2 e₀‖ = 2`. -/
theorem norm_v₂ : ‖v₂‖ = 2 := by
  rw [v₂, PiLp.norm_single, Real.norm_two]

/-- `ballEmb` translated by `t • 2e₀`. -/
def ballEmbShift (t : ℝ) : TopMfld.euclidean 1 ⟶ TopMfld.euclidean 1 :=
  TopMfld.homMk (fun x => ballEmb.1 x + t • v₂)
    ((Homeomorph.addRight (t • v₂)).isOpenEmbedding.comp ballEmb.2)

/-- The isotopy `t ↦ ballEmb + 2 min(t, 1) e₀` in `Emb(ℝ¹, ℝ¹)` (compact-open topology),
a Moore path of length `1`. -/
def shiftPath : MoorePath {f : C(EuclideanSpace ℝ (Fin 1), EuclideanSpace ℝ (Fin 1)) //
    IsOpenEmbedding f} :=
  ⟨(1, ⟨fun t => ballEmbShift (min (t : ℝ) 1), by
    refine Continuous.subtype_mk ?_ _
    exact (ContinuousMap.curry ⟨fun p : ℝ≥0 × EuclideanSpace ℝ (Fin 1) =>
      ballEmb.1 p.2 + min (p.1 : ℝ) 1 • v₂, (ballEmb.1.continuous.comp continuous_snd).add
        (((NNReal.continuous_coe.comp continuous_fst).min continuous_const).smul
          continuous_const)⟩).continuous⟩), fun t ht => by
    change ballEmbShift (min (t : ℝ) 1) = ballEmbShift (min ((1 : ℝ≥0) : ℝ) 1)
    rw [NNReal.coe_one, min_self, min_eq_right (NNReal.one_le_coe.2 ht)]⟩

/-- The multimorphism space is the homotopy fibre, not the strict one: `e = ballEmb + 2e₀` does
not factor through `f = ballEmb` (it leaves the unit ball), yet `(𝟙, t ↦ f + 2 min(t, 1) e₀)` is a
unary operation `e → f` of `Disk_{1/ℝ¹}`. -/
theorem diskEmbMul_not_strict :
    ∃ e f : TopMfld.euclidean 1 ⟶ TopMfld.euclidean 1, (¬ ∃ g, g ≫ f = e) ∧
      Nonempty (TopMfld.DiskEmbMul (TopMfld.euclidean 1) (fun _ : Unit => e) f) := by
  refine ⟨ballEmbShift 1, ballEmb, ?_, ⟨⟨(fun _ => 𝟙 _, fun _ => shiftPath),
    fun i j h => (h (Subsingleton.elim i j)).elim, fun _ => ⟨?_, ?_⟩⟩⟩⟩
  · rintro ⟨g, hg⟩
    have h : ballEmb.1 (g.1 0) = ballEmb.1 0 + (1 : ℝ) • v₂ :=
      congrArg (fun φ : TopMfld.euclidean 1 ⟶ TopMfld.euclidean 1 => φ.1 0) hg
    rw [one_smul] at h
    have h₁ := norm_ballEmb_lt (g.1 0)
    have h₂ := norm_ballEmb_lt 0
    have h₃ : ‖v₂‖ ≤ ‖ballEmb.1 0 + v₂‖ + ‖ballEmb.1 0‖ := by
      simpa only [add_sub_cancel_left] using norm_sub_le (ballEmb.1 0 + v₂) (ballEmb.1 0)
    rw [← h, norm_v₂] at h₃
    linarith
  · refine Subtype.ext (ContinuousMap.ext fun x => ?_)
    change ballEmb.1 x + min ((0 : ℝ≥0) : ℝ) 1 • v₂ = ballEmb.1 x
    rw [NNReal.coe_zero, min_eq_left zero_le_one, zero_smul, add_zero]
  · change ballEmbShift (min ((1 : ℝ≥0) : ℝ) 1) = ballEmbShift 1
    rw [NNReal.coe_one, min_self]

/-- Composing with the identity of the output colour returns `φ` on the nose (embeddings and
Moore paths): the identity is a strict right unit. -/
theorem diskEmbMul_comp_id {k : ℕ} {X : Type} [TopologicalSpace X] {I : Type} [Finite I]
    {e : I → {f : C(EuclideanSpace ℝ (Fin k), X) // IsOpenEmbedding f}}
    {f : {f : C(EuclideanSpace ℝ (Fin k), X) // IsOpenEmbedding f}} (φ : DiskEmbMul k X e f)
    (i : I) : (DiskEmbMul.comp (fun _ : PUnit => φ, DiskEmbMul.id f)).1.1 ⟨⟨⟩, i⟩ = φ.1.1 i ∧
      (DiskEmbMul.comp (fun _ : PUnit => φ, DiskEmbMul.id f)).1.2 ⟨⟨⟩, i⟩ = φ.1.2 i :=
  ⟨rfl, congrArg (fun x => x.1.2 ⟨⟨⟩, i⟩) ((DiskEmbMul.operadStructure k X).comp_id φ)⟩

/-- Precomposing with the identities of the input colours returns `ω` on the nose: the identity
is a strict left unit. -/
theorem diskEmbMul_id_comp {k : ℕ} {X : Type} [TopologicalSpace X] {J : Type} [Finite J]
    {f : J → {f : C(EuclideanSpace ℝ (Fin k), X) // IsOpenEmbedding f}}
    {f' : {f : C(EuclideanSpace ℝ (Fin k), X) // IsOpenEmbedding f}} (ω : DiskEmbMul k X f f')
    (j : J) : (DiskEmbMul.comp (fun j => DiskEmbMul.id (f j), ω)).1.1 ⟨j, ⟨⟩⟩ = ω.1.1 j ∧
      (DiskEmbMul.comp (fun j => DiskEmbMul.id (f j), ω)).1.2 ⟨j, ⟨⟩⟩ = ω.1.2 j :=
  ⟨rfl, congrArg (fun x => x.1.2 ⟨j, ⟨⟩⟩) ((DiskEmbMul.operadStructure k X).id_comp ω)⟩

/-- Concatenation of Moore paths is strictly associative: `(a * b) * c = a * (b * c)`, lengths and
values. -/
theorem moorePath_trans_assoc {E : Type*} [TopologicalSpace E] (a b c : MoorePath E)
    (hab : a.1.2 a.1.1 = b.1.2 0) (hbc : b.1.2 b.1.1 = c.1.2 0)
    (h₁ : (a.trans b hab).1.2 (a.trans b hab).1.1 = c.1.2 0)
    (h₂ : a.1.2 a.1.1 = (b.trans c hbc).1.2 0) :
    (a.trans b hab).trans c h₁ = a.trans (b.trans c hbc) h₂ := by
  refine Subtype.ext (Prod.ext (add_assoc _ _ _) (ContinuousMap.ext fun t => ?_))
  change (if t ≤ a.1.1 + b.1.1 then (if t ≤ a.1.1 then _ else _) else _) =
    if t ≤ a.1.1 then _ else (if t - a.1.1 ≤ b.1.1 then _ else _)
  simp only [tsub_le_iff_left, tsub_tsub]
  split_ifs with h₃ h₄ h₄ <;> first | rfl | exact absurd (h₄.trans le_self_add) h₃

/-- The image of a concatenation under a continuous map is the concatenation of the images, of the
same length: precomposition `DiskEmbMul.precomp` distributes over Moore concatenation. -/
theorem moorePath_map_trans {E E' : Type*} [TopologicalSpace E] [TopologicalSpace E']
    (F : C(E, E')) (γ δ : MoorePath E) (h : γ.1.2 γ.1.1 = δ.1.2 0)
    (h' : (γ.map F).1.2 (γ.map F).1.1 = (δ.map F).1.2 0) :
    (γ.trans δ h).map F = (γ.map F).trans (δ.map F) h' := by
  refine Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t => ?_))
  change F (if t ≤ γ.1.1 then _ else _) = if t ≤ γ.1.1 then _ else _
  split_ifs <;> rfl

/-- The identity's Moore path has length `0`, and composition adds the lengths of `δⱼ` and `γⱼᵢ`
(Moore concatenation). -/
theorem diskEmbMul_comp_length {k : ℕ} {X : Type} [TopologicalSpace X] {J : Type} [Finite J]
    {I : J → Type} [∀ j, Finite (I j)]
    {e : ∀ j, I j → {f : C(EuclideanSpace ℝ (Fin k), X) // IsOpenEmbedding f}}
    {f : J → {f : C(EuclideanSpace ℝ (Fin k), X) // IsOpenEmbedding f}}
    {f' : {f : C(EuclideanSpace ℝ (Fin k), X) // IsOpenEmbedding f}}
    (φ : ∀ j, DiskEmbMul k X (e j) (f j)) (ω : DiskEmbMul k X f f') (p : Σ j, I j) :
    ((DiskEmbMul.id f').1.2 ⟨⟩).1.1 = 0 ∧
      ((DiskEmbMul.comp (φ, ω)).1.2 p).1.1 = (ω.1.2 p.1).1.1 + ((φ p.1).1.2 p.2).1.1 :=
  ⟨rfl, rfl⟩

/-- On vertices, the simplicial colored operad `diskEmbOperad k X` is the colored operad of points
`DiskEmbMul.operadStructure`: its identities and composites are `DiskEmbMul.id` and
`DiskEmbMul.comp`. -/
theorem diskEmbOperad_vertex {k : ℕ} {X : Type} [TopologicalSpace X] {J : Type} [Finite J]
    {I : J → Type} [∀ j, Finite (I j)]
    {e : ∀ j, I j → {f : C(EuclideanSpace ℝ (Fin k), X) // IsOpenEmbedding f}}
    {f : J → {f : C(EuclideanSpace ℝ (Fin k), X) // IsOpenEmbedding f}}
    {f' : {f : C(EuclideanSpace ℝ (Fin k), X) // IsOpenEmbedding f}}
    (φ : ∀ j, ((diskEmbOperad k X).Mul (I j) (e j) (f j)) _⦋0⦌)
    (ω : ((diskEmbOperad k X).Mul J f f') _⦋0⦌) :
    TopCat.toSSetObj₀Equiv (((diskEmbOperad k X).level _).id f') = DiskEmbMul.id f' ∧
      TopCat.toSSetObj₀Equiv (((diskEmbOperad k X).level _).comp φ ω) =
        DiskEmbMul.comp (fun j => TopCat.toSSetObj₀Equiv (φ j), TopCat.toSSetObj₀Equiv ω) :=
  ⟨rfl, rfl⟩

end OperadSanity
