/-
Horns in a simplicial subset that its edges determine.
-/
import Canon.InfinityCat.CoCartesian
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Simplicial subsets determined by edges

Let `A` be a simplicial subset which contains a simplex once it contains all its edges.  Its
inclusion is an inner fibration when it contains the long edge of a triangle with the two others,
and an edge of `A` is coCartesian for the inclusion when the edges after it are detected by their
composites with it.

* `InfinityCat.innerFibration_ι_of_forall_edge`: the inclusion is an inner fibration.
* `InfinityCat.isCoCartesianEdge_ι_comp_of_detect`: coCartesian edges of the ambient which are
  coCartesian in the subset.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

variable {X S : SSet.{u}}

/-- An edge of a triangle outside a horn is the face opposite to the vertex of the horn. -/
theorem eq_face_of_notMem_horn_two {i : Fin 3} {q : (Δ[2] : SSet.{u}) _⦋1⦌}
    (hq : q ∉ (horn.{u} 2 i).obj (op ⦋1⦌)) :
    q = stdSimplex.objEquiv.symm (SimplexCategory.δ i) := by
  have hle : q 0 ≤ q 1 := stdSimplex.monotone_apply q (by decide)
  have hr : ∀ a : Fin 3, a = i ∨ a = q 0 ∨ a = q 1 := by
    intro a
    by_contra h
    simp only [not_or] at h
    refine hq ((mem_horn_iff_notMem_range q i).2 ⟨a, h.1, ?_⟩)
    rintro ⟨l, hl⟩
    fin_cases l
    · exact h.2.1 hl.symm
    · exact h.2.2 hl.symm
  have key : ∀ i a b : Fin 3, a ≤ b → (∀ c, c = i ∨ c = a ∨ c = b) →
      a = i.succAbove (0 : Fin 2) ∧ b = i.succAbove (1 : Fin 2) := by decide
  obtain ⟨h0, h1⟩ := key i _ _ hle hr
  refine stdSimplex.ext _ _ fun l => ?_
  fin_cases l
  · exact h0
  · exact h1

/-- A face of the simplex of a map is the value at that face of the standard simplex. -/
theorem δ_yonedaEquiv {n : ℕ} (τ : Δ[n + 1] ⟶ X) (j : Fin (n + 2)) :
    X.δ j (yonedaEquiv τ) = τ.app _ (stdSimplex.objEquiv.symm (SimplexCategory.δ j)) :=
  (SSet.δ_naturality_apply τ j _).symm.trans
    (congrArg (τ.app _) (stdSimplex.ext _ _ fun _ => rfl))

variable (A : X.Subcomplex)
  (hedge : ∀ {d : SimplexCategoryᵒᵖ} (s : X.obj d),
    (∀ e : ⦋1⦌ ⟶ d.unop, X.map e.op s ∈ A.obj (op ⦋1⦌)) → s ∈ A.obj d)

include hedge

/-- A simplex lies in the subset when its edges in a horn and outside of it do. -/
theorem range_le_of_horn {n : ℕ} {i : Fin (n + 3)} (σ₀ : (Λ[n + 2, i] : SSet.{u}) ⟶ A)
    (τ : Δ[n + 2] ⟶ X) (h : σ₀ ≫ A.ι = Λ[n + 2, i].ι ≫ τ)
    (hmiss : ∀ q : (Δ[n + 2] : SSet.{u}) _⦋1⦌, q ∉ (horn.{u} (n + 2) i).obj (op ⦋1⦌) →
      τ.app _ q ∈ A.obj _) :
    Subcomplex.range τ ≤ A := by
  rintro d _ ⟨x, rfl⟩
  refine hedge _ fun e => ?_
  rw [← NatTrans.naturality_apply]
  by_cases hq : (Δ[n + 2] : SSet.{u}).map e.op x ∈ (horn.{u} (n + 2) i).obj (op ⦋1⦌)
  · have h' : (σ₀.app _ ⟨_, hq⟩).1 = τ.app _ ((Δ[n + 2] : SSet.{u}).map e.op x) :=
      congrArg (fun φ : (Λ[n + 2, i] : SSet.{u}) ⟶ X => φ.app _ ⟨_, hq⟩) h
    exact h' ▸ (σ₀.app _ ⟨_, hq⟩).2
  · exact hmiss _ hq

omit hedge in
/-- The faces of a triangle on a horn lie in the subset with the horn. -/
theorem δ_mem_of_horn_two {i j : Fin 3} (hij : j ≠ i) (σ₀ : (Λ[2, i] : SSet.{u}) ⟶ A)
    (τ : Δ[2] ⟶ X) (h : σ₀ ≫ A.ι = Λ[2, i].ι ≫ τ) :
    X.δ j (yonedaEquiv τ) ∈ A.obj _ := by
  have hq : stdSimplex.objEquiv.symm (SimplexCategory.δ j) ∈
      (horn.{u} 2 i).obj (op ⦋1⦌) := by
    rw [mem_horn_iff_notMem_range]
    refine ⟨j, hij, ?_⟩
    rintro ⟨l, hl⟩
    exact Fin.succAbove_ne j l hl
  have h' : (σ₀.app _ ⟨_, hq⟩).1 = τ.app _ (stdSimplex.objEquiv.symm (SimplexCategory.δ j)) :=
    congrArg (fun φ : (Λ[2, i] : SSet.{u}) ⟶ X => φ.app _ ⟨_, hq⟩) h
  rw [δ_yonedaEquiv]
  exact h' ▸ (σ₀.app _ ⟨_, hq⟩).2

/-- A triangle or larger simplex lies in the subset with a horn, once the face opposite to the
vertex of the horn does for triangles. -/
theorem range_le_of_horn_two {n : ℕ} {i : Fin (n + 3)} (σ₀ : (Λ[n + 2, i] : SSet.{u}) ⟶ A)
    (τ : Δ[n + 2] ⟶ X) (h : σ₀ ≫ A.ι = Λ[n + 2, i].ι ≫ τ)
    (hmiss : n = 0 → τ.app _ (stdSimplex.objEquiv.symm (SimplexCategory.δ i)) ∈ A.obj _) :
    Subcomplex.range τ ≤ A :=
  range_le_of_horn A hedge σ₀ τ h fun q hq => by
    obtain rfl | hn := Nat.eq_zero_or_pos n
    · exact eq_face_of_notMem_horn_two hq ▸ hmiss rfl
    · refine absurd ?_ hq
      rw [horn_obj_eq_univ i 1 (by omega)]
      trivial

/-- The inclusion is an inner fibration when it contains the long edges of its triangles. -/
theorem innerFibration_ι_of_forall_edge
    (htri : ∀ t : X _⦋2⦌, X.δ 2 t ∈ A.obj _ → X.δ 0 t ∈ A.obj _ → X.δ 1 t ∈ A.obj _) :
    InnerFibration A.ι := by
  rw [innerFibration_iff]
  intro P Q ι hι
  obtain ⟨i, h0, hn⟩ := hι
  rename_i n
  constructor
  intro σ₀ τ sq
  have hle : Subcomplex.range τ ≤ A := range_le_of_horn_two A hedge σ₀ τ sq.w fun h => by
    subst h
    have hi : i = 1 := by
      revert h0 hn
      fin_cases i <;> decide
    subst hi
    exact δ_yonedaEquiv (n := 1) τ 1 ▸ htri _ (δ_mem_of_horn_two A (by decide) σ₀ τ sq.w)
      (δ_mem_of_horn_two A (by decide) σ₀ τ sq.w)
  refine ⟨⟨⟨Subcomplex.lift τ hle, ?_, Subcomplex.lift_ι _ _⟩⟩⟩
  rw [← cancel_mono A.ι, Category.assoc, Subcomplex.lift_ι, sq.w]

/-- A coCartesian edge of the ambient which lies in the subset is coCartesian there, when the
edges after it are detected on their composites with it. -/
theorem isCoCartesianEdge_ι_comp_of_detect (p : X ⟶ S) (e : (A : SSet.{u}) _⦋1⦌)
    (he : IsCoCartesianEdge p e.1)
    (hdet : ∀ t : X _⦋2⦌, X.δ 2 t = e.1 → X.δ 1 t ∈ A.obj _ → X.δ 0 t ∈ A.obj _) :
    IsCoCartesianEdge (A.ι ≫ p) e := by
  intro n σ₀ τ hσ he₀
  obtain ⟨σ, hσ₀, hσp⟩ := he n (σ₀ ≫ A.ι) τ (by rw [Category.assoc, hσ])
    (congrArg Subtype.val he₀)
  have hle : Subcomplex.range σ ≤ A := range_le_of_horn_two A hedge σ₀ σ hσ₀.symm fun h => by
    subst h
    refine δ_yonedaEquiv (n := 1) σ 0 ▸ hdet _ ?_ (δ_mem_of_horn_two A (by decide) σ₀ σ hσ₀.symm)
    refine (δ_yonedaEquiv (n := 1) σ 2).trans ?_
    refine Eq.trans ?_ (congrArg Subtype.val he₀)
    refine Eq.trans ?_ (congrArg (fun φ : (Λ[2, 0] : SSet.{u}) ⟶ X =>
      φ.app _ (hornInitialEdge 0)) hσ₀)
    exact congrArg (σ.app _) (stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
  refine ⟨Subcomplex.lift σ hle, ?_, ?_⟩
  · rw [← cancel_mono A.ι, Category.assoc, Subcomplex.lift_ι, hσ₀]
  · rw [← Category.assoc, Subcomplex.lift_ι, hσp]

end InfinityCat
