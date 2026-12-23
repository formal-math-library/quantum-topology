import Canon.Hadic.BottomTangleInvariant
import Canon.Hopf.QuantumTrace
import Canon.Lemmas.ComplementaryLemmas.QuantumLink.LegCount
import Canon.Lemmas.Hadic.BottomTangleInvariant

/-!
# Quantum invariants of links coloured by modules of rank one

Let `A` be a topological ribbon Hopf algebra over `k⟦X⟧` with universal R-matrix `R`, and let the
components of a framed link be coloured by modules of rank one, on which `A` acts through characters
`χ₁, …, χₙ` and the balancing element as the identity.  Then the value computed from a bottom tangle
whose closure is the link is the product of the numbers `(χᵢ ⊗̂ χⱼ)(R)` to the power of the linking
number of the components `i` and `j`, for `i = j` to the power of the framing.  In particular it
does not depend on the bottom tangle.
-/

open PowerSeries TensorProduct Hadic Diagram Diagram.Sliced
open scoped Manifold

namespace ComplementaryLemmas.QuantumLink

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
  [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] {Δ : A →ₐ[k⟦X⟧] completedTensor k A A}
  {ε : A →ₐ[k⟦X⟧] k⟦X⟧} {S : A →ₗ[k⟦X⟧] A} {R : completedTensor k A A}

/-- The universal invariant of a bottom tangle seen by characters with the value `1` at the
balancing element, in terms of the linking matrix of the closure. -/
theorem completedPowerForm_bottomTangleInvariant (hS : IsAntipode k Δ ε S)
    (hR : IsUniversalRMatrix k Δ R) {n : ℕ} {χ : Fin n → A →ₐ[k⟦X⟧] k⟦X⟧}
    {u : Fin n → Fin n → k⟦X⟧ˣ}
    (hu : ∀ i j, completedTensorForm k (χ i).toLinearMap (χ j).toLinearMap R = u i j) {g : A}
    (hg : IsUnit g) (hχ : ∀ i, χ i g = 1) {w : List (List Elementary)}
    {K : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (hw : IsClosureLink w n K) :
    completedPowerForm k (fun i => (χ i).toLinearMap) (bottomTangleInvariant k S R g w n) =
      (∏ i, ∏ j, u i j ^ K.toLink.linkingMatrix K.framing i j : k⟦X⟧ˣ) := by
  let χ' : ℕ → A →ₐ[k⟦X⟧] k⟦X⟧ := fun i => if h : i < n then χ ⟨i, h⟩ else ε
  let u' : ℕ → ℕ → k⟦X⟧ˣ := fun i j => if h : i < n ∧ j < n then u ⟨i, h.1⟩ ⟨j, h.2⟩ else 1
  have key := completedPowerForm_beadProduct_eq hS hR (n := n) (χ := χ') (u := u')
    (fun i hi j hj => by
      rw [← AlgHom.toLinearMap_apply, ← completedTensorForm_eq_pairCharacter]
      simpa [χ', u', hi, hj] using hu ⟨i, hi⟩ ⟨j, hj⟩) hg
    (fun i hi => by simpa [χ', hi] using hχ ⟨i, hi⟩) (fun _ => lt_of_mem_beadSlots)
    fun _ _ _ _ _ => countP_isLeg_of_mem_beadSlots hw.1
  rw [bottomTangleInvariant_eq_beadProduct k S R g hw.1]
  have hχ' : (fun i : Fin n => (χ i).toLinearMap) = fun i : Fin n => (χ' i).toLinearMap :=
    funext fun i => by simp [χ']
  rw [hχ', key, prod_zpow_legSign hw]
  simp [u']

/-- **Links coloured by modules of rank one.**  The value computed from a bottom tangle depends on
the closure alone: it is the product of the numbers `(χᵢ ⊗̂ χⱼ)(R)` to the power of the entries of
the linking matrix. -/
theorem completedPowerForm_quantumCharacter (hS : IsAntipode k Δ ε S)
    (hR : IsUniversalRMatrix k Δ R) {n : ℕ} {V : Fin n → Type*} [∀ i, AddCommGroup (V i)]
    [∀ i, Module k⟦X⟧ (V i)] [∀ i, Module.Free k⟦X⟧ (V i)] [∀ i, Module.Finite k⟦X⟧ (V i)]
    (hV : ∀ i, Module.finrank k⟦X⟧ (V i) = 1) {ρ : ∀ i, A →ₐ[k⟦X⟧] Module.End k⟦X⟧ (V i)}
    {χ : Fin n → A →ₐ[k⟦X⟧] k⟦X⟧} (hρ : ∀ i x, ρ i x = algebraMap k⟦X⟧ _ (χ i x))
    {u : Fin n → Fin n → k⟦X⟧ˣ}
    (hu : ∀ i j, completedTensorForm k (χ i).toLinearMap (χ j).toLinearMap R = u i j) {g : A}
    (hg : IsUnit g) (hχ : ∀ i, χ i g = 1) {w : List (List Elementary)}
    {K : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (hw : IsClosureLink w n K) :
    completedPowerForm k (fun i => Hopf.quantumCharacter (ρ i) g)
        (bottomTangleInvariant k S R g w n) =
      (∏ i, ∏ j, u i j ^ K.toLink.linkingMatrix K.framing i j : k⟦X⟧ˣ) := by
  rw [← completedPowerForm_bottomTangleInvariant hS hR hu hg hχ hw]
  congr 2
  refine funext fun i => LinearMap.ext fun x => ?_
  have h : Hopf.quantumCharacter (ρ i) g x = LinearMap.trace k⟦X⟧ (V i) (ρ i (g * x)) := rfl
  rw [h, hρ, map_mul, hχ, one_mul, Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.trace_one,
    hV, Nat.cast_one, smul_eq_mul, mul_one, AlgHom.toLinearMap_apply]

end ComplementaryLemmas.QuantumLink
