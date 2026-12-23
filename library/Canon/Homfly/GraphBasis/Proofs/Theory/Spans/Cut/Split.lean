/-
The value of a flat reading of a cut graph split into those of its halves, in a modular category.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.SumSplit
import Canon.Homfly.GraphBasis.Proofs.Closed.Invariant
import Canon.Homfly.GraphBasis.Proofs.Trade.SimpleCoend
import Canon.Other.Proofs.Lemmas.Category.Pivotal.UnitTrace

/-!
# A flat reading with loops split at the sphere

With no red colour, the bichrome value for the categorical trace is the value of a closed graph.
So the value of a flat reading with loops beyond the ball of radius four and inside the unit ball
is the sum, over dual families of the row, of the products of the values of the two halves with
their loops.

## Main results

* `SkeinStructure.GraphBasis.valueWithLoops_split`
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits Set Function Metric
open Canon Canon.SlicedTangle Canon.RibbonValue Canon.Skein Canon.Skein.RibbonLevel
open Lyubashenko.Contraction DGGPR DGGPR.SphereSum
open Lyubashenko.Bichrome (IsAdmissibleGraph graphValue nf pullW_nf)
open scoped Manifold ContDiff

namespace SkeinStructure.GraphBasis

universe w v u

/-- Euclidean three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [IsModularCategory k C]
  [∀ s : Canon.SimpleClass C, HasScalarEnd_o k s.rep]

/-- The scalar of the categorical trace on every object. -/
private def unitTrace (P : (⊤ : ObjectProperty C).FullSubcategory) :
    (P.obj ⟶ P.obj) →ₗ[k] k where
  toFun f := endScalar k (X := 𝟙_ C) (catTrace f)
  map_add' f g := by rw [catTrace_add, endScalar_add]
  map_smul' c f := by rw [catTrace_smul, endScalar_smul, RingHom.id_apply, smul_eq_mul]

omit [∀ s : Canon.SimpleClass C, HasScalarEnd_o k s.rep] in
/-- The trace is cyclic. -/
private theorem unitTrace_comp (P Q : (⊤ : ObjectProperty C).FullSubcategory)
    (f : P.obj ⟶ Q.obj) (g : Q.obj ⟶ P.obj) :
    unitTrace (k := k) P (f ≫ g) = unitTrace (k := k) Q (g ≫ f) :=
  congrArg (endScalar k) (catTrace_comp_comm f g)

omit [∀ s : Canon.SimpleClass C, HasScalarEnd_o k s.rep] in
/-- The trace of an endomorphism through the unit is its scalar on the unit. -/
private theorem unitTrace_through {P : (⊤ : ObjectProperty C).FullSubcategory}
    (v : P.obj ⟶ 𝟙_ C) (x : 𝟙_ C ⟶ P.obj) :
    unitTrace (k := k) P (v ≫ x) = endScalar k (x ≫ v) :=
  congrArg (endScalar k) ((catTrace_comp_comm v x).trans (catTrace_unit _))

variable {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F}

omit [∀ s : Canon.SimpleClass C, HasScalarEnd_o k s.rep] in
/-- **Without red colours** the bichrome value for the categorical trace is the value. -/
private theorem graphValue_eq_value (G : ClosedGraph C) :
    graphValue j α (fun _ => False) (fun P f => unitTrace (k := k) P f) G = value k G := by
  set d := (exists_isIsotopic_isDrawing G).choose_spec.choose
  have sd : Lyubashenko.Bichrome.IsSeparated (fun _ : C => False) d.slices :=
    fun _ _ _ _ _ => not_false
  have r := Lyubashenko.Bichrome.reads_nf d.isPath sd
  have e := pullW_nf (j := j) (α := α) (fun _ : C => False) [] d.isPath sd
    (fun x _ a h => Lyubashenko.Bichrome.red_of_keep_cup h) []
  simp only [List.append_nil, map_whisker_nil] at e
  replace e := eq_of_line_eq (List.append_nil ([] : List (TangleEnd C))).symm e
  rw [pullW_of_isPath r.vec, pullW_of_isPath d.isPath] at e
  show Lyubashenko.Bichrome.value j α _ _ d.slices = diagramValue k d
  rw [Lyubashenko.Bichrome.value, dif_pos ⟨r.vec, trivial⟩]
  refine (unitTrace_through (P := ⟨lineObj (nf (fun _ : C => False) d.slices).ends, trivial⟩)
    _ _).trans (congrArg (endScalar k) (e.trans ?_))
  exact (congrArg (evalPath id boxMap d.slices d.isPath ≫ ·)
    (single_self [] (𝟙 (𝟙_ C)))).trans (Category.comp_id _)

variable {M N₁ N₂ : BordismB.ClosedOrientedManifold 3} {φ₁ : E3 → N₁.carrier}
  {φ₂ : E3 → N₂.carrier} {e₁ : N₁.carrier → M.carrier} {e₂ : N₂.carrier → M.carrier}
  {TX : RibbonGraphB.InManifold C M.orientation} {row : List (C × Bool)} {w ρ : ℝ → ℝ}
  {b : E3 → E3} {FX : E3 → M.carrier} {F₁ : E3 → N₁.carrier} {F₂ : E3 → N₂.carrier}
  {G : ClosedGraph C}

/-- **A flat reading with loops split at the sphere.**  With the loops of one link beyond the ball
of radius four and those of another inside the unit ball, the value is the sum over dual families
of the row of the products of the values of the halves with their loops. -/
theorem valueWithLoops_split (hw : IsPlaceProfile row.length w) (hρ : IsDepthProfile ρ)
    (hG : IsFlatPicture φ₁ φ₂ e₁ e₂ TX row w ρ b FX F₁ F₂ G) (hrow : row ≠ [])
    {A : Type*} [Fintype A] (x : A → (𝟙_ C ⟶ lineObj row)) (y : A → (lineObj row ⟶ 𝟙_ C))
    (hy : ∀ v : lineObj row ⟶ 𝟙_ C, v = ∑ n, endScalar k (x n ≫ v) • y n)
    {H K : A → ClosedGraph C} (hH : ∀ n, IsFarHalf b G (H n) row (y n))
    (hK : ∀ n, IsNearHalf b G (K n) row (x n))
    {L L₁ L₂ : FramedLink (𝓡 3) E3}
    (e : Fin L.numComponents ≃ Fin L₁.numComponents ⊕ Fin L₂.numComponents)
    (hb : ∀ i, L.band i = Sum.elim L₁.band L₂.band (e i))
    (hL₁ : ∀ z ∈ L₁.image, 4 < ‖b z‖) (hL₂ : ∀ z ∈ L₂.image, ‖b z‖ < 1)
    (hd₁ : Disjoint L₁.image G.1.image) (hd₂ : Disjoint L₂.image G.1.image)
    {ι : Type*} [Fintype ι] (col : ι → C) (a : ι → k) :
    valueWithLoops k G L col (fun _ => a) =
      ∑ n, valueWithLoops k (H n) L₁ col (fun _ => a) *
        valueWithLoops k (K n) L₂ col (fun _ => a) := by
  classical
  have : Finite (Canon.SimpleClass C) := IsMultifusionCategory.finite_simpleClass (k := k)
  let _ : Fintype (Canon.SimpleClass C) := Fintype.ofFinite _
  have : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  obtain ⟨F, j, hj⟩ := exists_isRightDualCoend k (homOrthogonal_rep (C := C))
    (fun s f => ⟨endScalar k f, (endScalar_smul_id f).symm⟩) nonempty_decomposition
  obtain ⟨e₀, he₀⟩ := List.exists_mem_of_ne_nil row hrow
  have hI : ModifiedTrace.IsIdeal (⊤ : ObjectProperty C) :=
    ⟨⟨fun {X Y} _ _ => trivial⟩, fun _ _ _ => ⟨trivial, trivial⟩⟩
  have hGA : IsAdmissibleGraph (fun _ => False) ⊤ G := by
    obtain ⟨_, hd, -⟩ := hG.covered ⟨0, List.length_pos_of_ne_nil hrow⟩ (-1) (by norm_num)
    obtain ⟨i, -⟩ := hd
    exact ⟨fun _ _ _ => not_false, i, not_false, trivial⟩
  have hy' : ∀ v : lineObj row ⟶ 𝟙_ C, v = ∑ n, unitTrace (k := k)
      ⟨lineObj row, Lyubashenko.Bichrome.prop_lineObj hI he₀ trivial⟩ (v ≫ x n) • y n :=
    fun v => (hy v).trans
      (Finset.sum_congr rfl fun n _ => congrArg (· • y n) (unitTrace_through
        (P := ⟨lineObj row, Lyubashenko.Bichrome.prop_lineObj hI he₀ trivial⟩) v (x n)).symm)
  have hd₁₂ : ∀ c : Fin L₁.numComponents → C,
      Disjoint L₂.image (withLoops G L₁ c hd₁).1.image := fun c => by
    rw [image_withLoops]
    exact (disjoint_left.2 fun z hz hz' => by linarith [hL₁ z hz', hL₂ z hz]).union_right hd₂
  have hsum := valueWithLoops_eq_sum (k := k) e hb hd₁ hd₂ col (fun _ => a) (fun _ => a)
  refine ((congrArg (valueWithLoops k G L col) (funext fun i => ?_)).trans hsum).trans ?_
  · rcases e i <;> rfl
  obtain ⟨hdH, hdK, -⟩ := hG.graphValue_split (α := (0 : 𝟙_ C ⟶ F)) hj hI (unitTrace (k := k))
    unitTrace_comp hw hρ (fun _ _ => not_false) he₀ trivial hGA x y hy' hH hK L₁ L₂
    (fun _ => 𝟙_ C) (fun _ => 𝟙_ C) hL₁ hL₂ hd₁ (hd₁₂ _)
  simp only [valueWithLoops_of_disjoint (hd₁₂ _), valueWithLoops_of_disjoint (hdH _),
    valueWithLoops_of_disjoint (hdK _)]
  simp only [Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (γ := A)]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_comm (γ := A)]
  refine Finset.sum_congr rfl fun g _ => ?_
  obtain ⟨_, _, key⟩ := hG.graphValue_split (α := (0 : 𝟙_ C ⟶ F)) hj hI (unitTrace (k := k))
    unitTrace_comp hw hρ (fun _ _ => not_false) he₀ trivial hGA x y hy' hH hK L₁ L₂
    (col ∘ f) (col ∘ g) hL₁ hL₂ hd₁ (hd₁₂ _)
  simp only [graphValue_eq_value] at key
  rw [key, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ => by ring

end SkeinStructure.GraphBasis

end
