/-
Lifts of a coned complex to hyperbolic space and the cone.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.LorentzLabels
import Canon.Lemmas.Triangulation.Realization
import Canon.Manifold3.GromovNorm.Proofs.CuspNeighbourhood

/-!
# Lifts of a coned complex

The simplices off the cone vertices of a coned complex lift to hyperbolic space, their vertices
are sent to points of one orbit and the cone vertices to the null vectors of cusps, alike on common
faces, and the lift of a simplex in a marked part lies in the horoball of its cone vertex.  The
elements that name the points move the base point a bounded distance.

## Main definitions

* `LowDimensionalTopology.Tower.IsConedLift`: the data.

## Main results

* `LowDimensionalTopology.Tower.IsConedLift.apply_section`: sections over one point differ as their vectors.
* `LowDimensionalTopology.Tower.IsConedLift.cusp_mem`: the vectors at the cone vertices.
-/

open Hyperbolic Hyperbolic.UpperHalfSpace Manifold3.Straighten Set AbstractSimplicialComplex
open scoped MatrixGroups

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A null vector names its horoball: isometries that move it alike move the horoball alike. -/
theorem image_highPart_eq_of_cuspVector {g : SL(2, ℂ)}
    {δ δ' : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (h : lorentzRep δ (cuspVector g) = lorentzRep δ' (cuspVector g)) (T : ℝ) :
    δ '' highPart g T = δ' '' highPart g T := by
  suffices key : ∀ {δ δ' : UpperHalfSpace ≃ᵢ UpperHalfSpace},
      lorentzRep δ (cuspVector g) = lorentzRep δ' (cuspVector g) →
        δ '' highPart g T ⊆ δ' '' highPart g T from (key h).antisymm (key h.symm)
  rintro δ δ' h _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  set r : UpperHalfSpace := g⁻¹ • δ'.symm (δ (g • p))
  have hr : g • r = δ'.symm (δ (g • p)) := smul_inv_smul _ _
  refine ⟨g • r, ⟨r, show T < r.t from ?_, rfl⟩, by rw [hr]; exact δ'.apply_symm_apply _⟩
  have hv : ∀ (x : UpperHalfSpace) (ε : UpperHalfSpace ≃ᵢ UpperHalfSpace),
      lorentz (toHyperboloid (ε (g • x))) (lorentzRep ε (cuspVector g)) = -(1 / x.t) :=
    fun x ε => by
      rw [← lorentzRep_toHyperboloid, lorentz_lorentzRep, cuspVector,
        show g • x = moebius g x from rfl, ← lorentzRep_toHyperboloid, lorentz_lorentzRep,
        lorentz_toHyperboloid_infinity]
  have h1 := hv r δ'
  rw [hr, δ'.apply_symm_apply, ← h, hv, neg_inj, one_div, one_div, inv_inj] at h1
  exact h1 ▸ hp

variable {X : Type*} [TopologicalSpace X]

/-- **A lift of a coned complex** over the map `j` of its realisation, with vertices in the orbit
of `q₀`, cusps of the system `C` and displacements at most `R`. -/
structure IsConedLift {S : CompleteStructure X} {k : ℕ} (C : CuspSystem S k) (q₀ : UpperHalfSpace)
    (R : ℝ) {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (A : Finset (Fin n))
    (a : Fin k → Fin n) (j : (Fin n → ℝ) → X)
    (σ : Finset (Fin n) → (Fin n → ℝ) → UpperHalfSpace)
    (z : Finset (Fin n) → Fin n → Fin 4 → ℝ) : Prop where
  /-- The cone vertices are `a`. -/
  cone_eq : A = Finset.univ.image a
  /-- Different cusps have different cone vertices. -/
  cone_injective : Function.Injective a
  /-- A simplex has at most one cone vertex. -/
  card_inter_le : ∀ s ∈ K.faces, (s ∩ A).card ≤ 1
  /-- The sections are continuous. -/
  continuousOn_section : ∀ s ∈ K.faces, Disjoint s A → ContinuousOn (σ s) (closedFace s)
  /-- They lie over `j`. -/
  proj_section : ∀ s ∈ K.faces, Disjoint s A → ∀ x ∈ closedFace s, S.proj (σ s x) = j x
  /-- The vertices go to orbit points. -/
  vertex : ∀ s ∈ K.faces, ∀ i ∈ s, i ∉ A → ∃ γ : S.Γ, z s i = toHyperboloid (γ.1 q₀) ∧
    dist (γ.1 q₀) q₀ ≤ R
  /-- The cone vertices go to translates of the cusps. -/
  cusp : ∀ s ∈ K.faces, ∀ c, a c ∈ s → ∃ δ : S.Γ,
    z s (a c) = lorentzRep δ.1 (cuspVector (C.g c)) ∧ dist (δ.1 q₀) q₀ ≤ R
  /-- The vectors change on a face by an element of the group. -/
  glue : ∀ s ∈ K.faces, ∀ u ⊆ s, u.Nonempty →
    ∃ γ : S.Γ, ∀ i ∈ u, z s i = lorentzRep γ.1 (z u i)
  /-- The sections change by the same element. -/
  glue_section : ∀ s ∈ K.faces, Disjoint s A → ∀ u ⊆ s, u.Nonempty → ∀ γ : S.Γ,
    (∀ i ∈ u, z s i = lorentzRep γ.1 (z u i)) → ∀ x ∈ closedFace u, σ s x = γ.1 (σ u x)
  /-- A marked simplex is over the horoball of its cone vertex. -/
  horoball : ∀ s ∈ K.faces, Disjoint s A → ∀ c, insert (a c) s ∈ K.faces → ∀ γ δ : S.Γ,
    (∀ i ∈ s, z (insert (a c) s) i = lorentzRep γ.1 (z s i)) →
    z (insert (a c) s) (a c) = lorentzRep δ.1 (cuspVector (C.g c)) →
    MapsTo (fun x => γ.1 (σ s x)) (closedFace s) (δ.1 '' highPart (C.g c) 1)

namespace IsConedLift

variable {S : CompleteStructure X} {k : ℕ} {C : CuspSystem S k} {q₀ : UpperHalfSpace} {R : ℝ}
  {n : ℕ} {K : AbstractSimplicialComplex (Fin n)} {A : Finset (Fin n)} {a : Fin k → Fin n}
  {j : (Fin n → ℝ) → X} {σ : Finset (Fin n) → (Fin n → ℝ) → UpperHalfSpace}
  {z : Finset (Fin n) → Fin n → Fin 4 → ℝ} (h : IsConedLift C q₀ R K A a j σ z)
include h

/-- The vectors off the cone vertices are in the cone. -/
theorem mem_futureCone {s : Finset (Fin n)} (hs : s ∈ K.faces) {i : Fin n} (hi : i ∈ s)
    (hiA : i ∉ A) : z s i ∈ futureCone := by
  obtain ⟨γ, hγ, -⟩ := h.vertex s hs i hi hiA
  rw [hγ]
  exact toHyperboloid_mem_futureCone _

/-- The vectors at the cone vertices, brought to time one, are cusps. -/
theorem cusp_mem {Cl : Set (Fin 4 → ℝ)}
    (hC : ∀ c (δ : S.Γ), (timeForm (lorentzRep δ.1 (cuspVector (C.g c))))⁻¹ •
      lorentzRep δ.1 (cuspVector (C.g c)) ∈ Cl)
    {s : Finset (Fin n)} (hs : s ∈ K.faces) {i : Fin n} (hi : i ∈ s) (hiA : i ∈ A) :
    0 < timeForm (z s i) ∧ (timeForm (z s i))⁻¹ • z s i ∈ Cl ∧ z s i ∉ futureCone := by
  obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 (h.cone_eq ▸ hiA)
  obtain ⟨δ, hδ, -⟩ := h.cusp s hs c hi
  obtain ⟨h0, hcl, -, hne⟩ := cuspVector_mem (C.g c)
  rw [hδ]
  refine ⟨time_pos_of_mem_closure (map_mem_closure (lorentzRep δ.1).continuous hcl
    fun v hv => lorentzRep_mem_futureCone δ.1 hv) fun hz =>
      hne ((lorentzRep δ.1).map_eq_zero_iff.1 hz), hC c δ, fun hf => hf.1.ne ?_⟩
  rw [lorentz_lorentzRep]
  exact h0

/-- The element that carries the vectors of a face is unique off the cone vertices. -/
theorem element_eq {s : Finset (Fin n)} (hs : s ∈ K.faces) {i : Fin n} (hi : i ∈ s)
    (hiA : i ∉ A) {γ γ' : S.Γ} (heq : lorentzRep γ.1 (z s i) = lorentzRep γ'.1 (z s i)) :
    γ = γ' := by
  obtain ⟨ε, hε, -⟩ := h.vertex s hs i hi hiA
  rw [hε, lorentzRep_toHyperboloid, lorentzRep_toHyperboloid] at heq
  have hp : (γ'⁻¹ * γ : S.Γ).1 (ε.1 q₀) = ε.1 q₀ := by
    rw [Subgroup.coe_mul, Subgroup.coe_inv, IsometryEquiv.mul_apply,
      toHyperboloid_injective heq]
    exact γ'.1.symm_apply_apply _
  exact (inv_mul_eq_one.1 (Subtype.ext (S.free _ (γ'⁻¹ * γ).2 _ hp))).symm

/-- Sections over one point differ by the element by which the vectors differ on its support. -/
theorem apply_section {s s' : Finset (Fin n)} (hs : s ∈ K.faces) (hs' : s' ∈ K.faces)
    (hd : Disjoint s A) (hd' : Disjoint s' A) {u : Finset (Fin n)} (hus : u ⊆ s) (hus' : u ⊆ s')
    {x : Fin n → ℝ} (hx : x ∈ closedFace u) {γ : S.Γ} (hγ : σ s x = γ.1 (σ s' x)) :
    ∀ i ∈ u, z s i = lorentzRep γ.1 (z s' i) := by
  intro i hi
  have hne : u.Nonempty := ⟨i, hi⟩
  obtain ⟨γ₁, h₁⟩ := h.glue s hs u hus hne
  obtain ⟨γ₂, h₂⟩ := h.glue s' hs' u hus' hne
  have e₁ := h.glue_section s hs hd u hus hne γ₁ h₁ x hx
  have e₂ := h.glue_section s' hs' hd' u hus' hne γ₂ h₂ x hx
  have hp : ((γ * γ₂)⁻¹ * γ₁ : S.Γ).1 (σ u x) = σ u x := by
    rw [Subgroup.coe_mul, Subgroup.coe_inv, IsometryEquiv.mul_apply, ← e₁, hγ, e₂,
      Subgroup.coe_mul]
    exact (γ.1 * γ₂.1).symm_apply_apply _
  have hγ₁ : γ₁ = γ * γ₂ :=
    (inv_mul_eq_one.1 (Subtype.ext (S.free _ ((γ * γ₂)⁻¹ * γ₁).2 _ hp))).symm
  rw [h₁ i hi, h₂ i hi, hγ₁, Subgroup.coe_mul, map_mul]
  rfl

end IsConedLift

end LowDimensionalTopology.Tower

end
