/-
Trivialised subquotients on `Y_1`.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.KernelSheaves
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Bubble.LineCoordinates
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Trivialised

/-!
# Line bundles on `Y_1` by degree and weight

Subquotient data on `Y_1` have degree `m` and weight `η` if they are trivialised on the three
opens, the vector of the first chart has weight `η` and, read in the trivialisation of the
overlap, the two vectors are `1` and `T ^ m`.  These add under tensor products; the structure
sheaf has `(0, 0)`, the tautological bundle `(-1, w 0)` and its dual `(1, -w 0)`.

## Main definitions and results

* `CautisKamnitzer.IsLineOfDegree`, `CautisKamnitzer.IsLineOfDegree.tensor`
* `CautisKamnitzer.isLineOfDegree_unit`, `CautisKamnitzer.isLineOfDegree_lineData`,
  `CautisKamnitzer.isLineOfDegree_dualLineData`
-/

noncomputable section

namespace CautisKamnitzer

open Chain Submodule Matrix LaurentPolynomial LaurentCoaction AlgebraicGeometry GradedRingDiagram

variable {N : ℕ} {hn : 1 ≤ N} {d : ℤ} {w : Fin 2 → ℤ} {κ : Type} [Fintype κ]

variable (hn d w) in
/-- The data are a line bundle of degree `m` whose vector on the first chart has weight `η`. -/
def IsLineOfDegree (S : (chartDiagram hn d w).Subquotient κ) (m η : ℤ) : Prop :=
  ∃ (g φ : κ → chartOverlap hn lineOverlap) (g₀ φ₀ : κ → chartOverlap hn (lineOpen 0))
    (g₁ φ₁ : κ → chartOverlap hn (lineOpen 1)),
    S.IsTrivialisedBy lineOverlap g φ η ∧ S.IsTrivialisedBy (lineOpen 0) g₀ φ₀ η ∧
      S.IsTrivialisedBy (lineOpen 1) g₁ φ₁ (η + m * (w 0 - w 1)) ∧
      lineLaurent hn lineOverlap (φ ⬝ᵥ (chartRes hn (le_lineOverlap _) ∘ g₀)) = T 0 ∧
      lineLaurent hn lineOverlap (φ ⬝ᵥ (chartRes hn (le_lineOverlap _) ∘ g₁)) = T m

/-- Forms of products evaluate on products factor by factor. -/
theorem product_dot_comp {A B : Type} [CommRing A] [CommRing B] {κ' : Type} [Fintype κ']
    (f : A →+* B) (φ : κ → B) (φ' : κ' → B) (v : κ → A) (v' : κ' → A) :
    (fun p : κ × κ' => φ p.1 * φ' p.2) ⬝ᵥ (f ∘ fun p => v p.1 * v' p.2) =
      (φ ⬝ᵥ (f ∘ v)) * (φ' ⬝ᵥ (f ∘ v')) := by
  simp only [dotProduct, Function.comp_apply, map_mul, Fintype.sum_prod_type, Finset.sum_mul_sum,
    mul_mul_mul_comm]

/-- A multiple of a vector is what a form that is one on it says. -/
theorem sub_dot_smul_eq_zero {A : Type} [CommRing A] {φ g v : κ → A} (h : φ ⬝ᵥ g = 1)
    (hv : v ∈ span A {g}) : v - (φ ⬝ᵥ v) • g = 0 := by
  obtain ⟨r, rfl⟩ := mem_span_singleton.1 hv
  rw [dotProduct_smul, h, smul_eq_mul, mul_one, sub_self]

/-- What is left of a vector vanishes on the multiples of the form. -/
theorem dot_sub_smul {A : Type} [CommRing A] {φ g v u : κ → A} (h : φ ⬝ᵥ g = 1)
    (hu : u ∈ span A {φ}) : (v - (φ ⬝ᵥ v) • g) ⬝ᵥ u = 0 := by
  obtain ⟨r, rfl⟩ := mem_span_singleton.1 hu
  rw [dotProduct_smul, dotProduct_comm, dotProduct_sub, dotProduct_smul, h]
  simp

/-- **Degrees and weights add.** -/
theorem IsLineOfDegree.tensor {κ' : Type} [Fintype κ'] {S : (chartDiagram hn d w).Subquotient κ}
    {S' : (chartDiagram hn d w).Subquotient κ'} {m η m' η' : ℤ}
    (h : IsLineOfDegree hn d w S m η) (h' : IsLineOfDegree hn d w S' m' η') :
    IsLineOfDegree hn d w (S.tensorSpan S') (m + m') (η + η') := by
  obtain ⟨g, φ, g₀, φ₀, g₁, φ₁, hg, hg₀, hg₁, e₀, e₁⟩ := h
  obtain ⟨g', φ', g₀', φ₀', g₁', φ₁', hg', hg₀', hg₁', e₀', e₁'⟩ := h'
  have hdot {U : ChartSet 1} (h : U ≤ lineOverlap) (v : κ → chartOverlap hn U)
      (v' : κ' → chartOverlap hn U) :
      (fun p : κ × κ' => φ p.1 * φ' p.2) ⬝ᵥ
          (chartRes hn h ∘ fun p => v p.1 * v' p.2) =
        (φ ⬝ᵥ (chartRes hn h ∘ v)) * (φ' ⬝ᵥ (chartRes hn h ∘ v')) :=
    product_dot_comp (chartRes hn h).toRingHom φ φ' v v'
  refine ⟨_, _, _, _, fun p => g₁ p.1 * g₁' p.2, fun p => φ₁ p.1 * φ₁' p.2, hg.tensor hg',
    hg₀.tensor hg₀', ?_, ?_, ?_⟩
  · rw [show η + η' + (m + m') * (w 0 - w 1) =
      (η + m * (w 0 - w 1)) + (η' + m' * (w 0 - w 1)) by ring]
    exact hg₁.tensor hg₁'
  · refine (congrArg (lineLaurent hn lineOverlap) (hdot _ _ _)).trans ?_
    rw [map_mul, e₀, e₀', ← T_add, add_zero]
  · refine (congrArg (lineLaurent hn lineOverlap) (hdot _ _ _)).trans ?_
    rw [map_mul, e₁, e₁', ← T_add]

/-- The constant form one takes the constant one to one. -/
theorem one_dot_comp_one {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    (fun _ : PUnit.{1} => (1 : B)) ⬝ᵥ (f ∘ fun _ => (1 : A)) = 1 := by
  simp [dotProduct]

/-- **The structure sheaf** has degree and weight zero. -/
theorem isLineOfDegree_unit :
    IsLineOfDegree hn d w (Subquotient.unit (chartDiagram hn d w)) 0 0 := by
  have h (U : ChartSet 1) : (Subquotient.unit (chartDiagram hn d w)).IsTrivialisedBy U
      (fun _ => 1) (fun _ => 1) 0 := by
    refine ⟨Submodule.mem_top, fun _ => ?_, fun _ => ?_, by simp [dotProduct], fun v hv => ?_,
      fun v _ => ?_⟩
    · exact one_mem_piece U
    · exact one_mem_piece U
    · rw [(Submodule.mem_bot _).1 hv]
      exact dotProduct_zero _
    · refine (Submodule.mem_bot _).2 (funext fun i => ?_)
      simp [dotProduct]
  refine ⟨_, _, _, _, _, _, h _, h _, by rw [zero_mul, add_zero]; exact h _, ?_, ?_⟩ <;>
  · refine (congrArg (lineLaurent hn lineOverlap)
      (one_dot_comp_one (chartRes hn _).toRingHom)).trans ?_
    rw [map_one, T_zero]

/-- The form of a letter takes the vector of that letter to one. -/
theorem single_dot_lineVector {A : Type} [CommRing A] (hn : 1 ≤ N) (c : Fin 2) (a : A) :
    Pi.single (c, (⟨0, hn⟩ : Fin N)) 1 ⬝ᵥ lineVector c a = 1 := by
  rw [single_dotProduct, one_mul]
  simp [lineVector]

/-- A form of a letter on the moved vector of a letter. -/
theorem single_dot_comp_lineVector {A B : Type} [CommRing A] [CommRing B] (hn : 1 ≤ N)
    (f : A →+* B) (e c : Fin 2) (a : A) :
    Pi.single (e, (⟨0, hn⟩ : Fin N)) 1 ⬝ᵥ (f ∘ lineVector c a) = if e = c then 1 else f a := by
  rw [comp_lineVector, single_dotProduct, one_mul]
  simp [lineVector]

/-- The form of the universal line on a moved vector of a letter. -/
theorem lineVector_dot_comp_single {A B : Type} [CommRing A] [CommRing B] (hn : 1 ≤ N)
    (f : A →+* B) (e c : Fin 2) (b : B) :
    lineVector e b ⬝ᵥ (f ∘ Pi.single (c, (⟨0, hn⟩ : Fin N)) 1) = if c = e then 1 else b := by
  rw [show f ∘ (Pi.single (c, (⟨0, hn⟩ : Fin N)) 1 : Fin 2 × Fin N → A) = Pi.single (c, ⟨0, hn⟩) 1
    from funext fun q => by
      rcases eq_or_ne q (c, ⟨0, hn⟩) with rfl | hq <;> simp [*],
    dotProduct_single, mul_one]
  simp [lineVector]

/-- The homogeneous unit vector at the bottom of a block. -/
theorem isHomogeneous_single_bottom (U : ChartSet 1) (c : Fin 2) {exp : Fin 2 × Fin N → ℤ}
    {η : ℤ} (h : exp (c, ⟨0, hn⟩) = η) :
    IsHomogeneous (X := chartDiagram hn d w) (U := U) exp η
      (Pi.single (c, ⟨0, hn⟩) 1) := fun p => by
  rcases eq_or_ne p (c, ⟨0, hn⟩) with rfl | hp
  · rw [h, sub_self, Pi.single_eq_same]
    exact one_mem_piece U
  · rw [Pi.single_eq_of_ne hp]
    exact zero_mem _

/-- The tautological bundle is trivialised by the vector of each letter. -/
theorem isTrivialisedBy_lineData {U : ChartSet 1} {c : Fin 2} (hc : (fun _ => c) ∈ U.1) :
    (lineData hn d w 0).IsTrivialisedBy U (lineVector c (lineCoord hn hc))
      (Pi.single (c, ⟨0, hn⟩) 1) (w c) := by
  refine ⟨(member_one_chartChain hn hc).ge (mem_span_singleton_self _),
    isHomogeneous_lineVector hn d w hc,
    isHomogeneous_single_bottom (η := -w c) U c (congrArg Neg.neg (torusWeight_bottom hn d w c)),
    single_dot_lineVector hn c _, fun v hv => ?_, fun v hv => ?_⟩
  · have hv' := (member_zero (chartChain hn U)).le hv
    rw [(Submodule.mem_bot (chartOverlap hn U)).1 hv']
    exact dotProduct_zero _
  · have h0 := sub_dot_smul_eq_zero (A := chartOverlap hn U)
      (single_dot_lineVector hn c (lineCoord hn hc)) ((member_one_chartChain hn hc).le hv)
    exact (member_zero (chartChain hn U)).ge ((Submodule.mem_bot _).2 h0)

/-- **The tautological bundle** `E_1` has degree `-1` and weight `w 0`. -/
theorem isLineOfDegree_lineData : IsLineOfDegree hn d w (lineData hn d w 0) (-1) (w 0) := by
  have h0 : (fun _ : Fin 1 => (0 : Fin 2)) ∈ (lineOpen 0).1 := Finset.mem_singleton_self _
  have h1 : (fun _ : Fin 1 => (1 : Fin 2)) ∈ (lineOpen 1).1 := Finset.mem_singleton_self _
  refine ⟨_, _, _, _, lineVector 1 (lineCoord hn h1), Pi.single (1, ⟨0, hn⟩) 1,
    isTrivialisedBy_lineData (mem_lineOverlap 0), isTrivialisedBy_lineData h0, ?_, ?_, ?_⟩
  · rw [show w 0 + -1 * (w 0 - w 1) = w 1 by ring]
    exact isTrivialisedBy_lineData h1
  · refine (congrArg (lineLaurent hn lineOverlap) (single_dot_comp_lineVector hn
      (chartRes hn (le_lineOverlap _)).toRingHom 0 0 (lineCoord hn h0))).trans ?_
    rw [if_pos rfl, map_one, T_zero]
  · refine (congrArg (lineLaurent hn lineOverlap) (single_dot_comp_lineVector hn
      (chartRes hn (le_lineOverlap _)).toRingHom 0 1 (lineCoord hn h1))).trans ?_
    rw [if_neg (by decide)]
    exact (lineLaurent_chartRes _ _).trans (lineLaurent_lineCoord_one h1)

/-- The dual bundle is trivialised by the form of each letter. -/
theorem isTrivialisedBy_dualLineData {U : ChartSet 1} {c : Fin 2} (hc : (fun _ => c) ∈ U.1) :
    (dualLineData hn d w 0).IsTrivialisedBy U (Pi.single (c, ⟨0, hn⟩) 1)
      (lineVector c (lineCoord hn hc)) (-w c) := by
  have hφ : lineVector c (lineCoord hn hc) ⬝ᵥ Pi.single (c, (⟨0, hn⟩ : Fin N)) 1 = 1 := by
    rw [dotProduct_comm]
    exact single_dot_lineVector hn c _
  refine ⟨fun v hv => ?_,
    isHomogeneous_single_bottom U c (congrArg Neg.neg (torusWeight_bottom hn d w c)),
    fun p => ?_, hφ, fun v hv => ?_, fun v _ => ?_⟩
  · rw [(Submodule.mem_bot (chartOverlap hn U)).1 ((member_zero (chartChain hn U)).le hv)]
    exact Finset.sum_eq_zero fun p _ => mul_zero _
  · show lineVector c (lineCoord hn hc) p ∈
      (chartDiagram hn d w).piece U (-(-w c) - -(-torusWeight d w p))
    rw [neg_neg, neg_neg]
    exact isHomogeneous_lineVector hn d w hc p
  · exact (dotProduct_comm _ _).trans
      (hv _ ((member_one_chartChain hn hc).ge (mem_span_singleton_self _)))
  · intro u hu
    exact dot_sub_smul (A := chartOverlap hn U) hφ ((member_one_chartChain hn hc).le hu)

/-- **The dual bundle** `E_1^∨` has degree `1` and weight `-w 0`. -/
theorem isLineOfDegree_dualLineData :
    IsLineOfDegree hn d w (dualLineData hn d w 0) 1 (-w 0) := by
  have h0 : (fun _ : Fin 1 => (0 : Fin 2)) ∈ (lineOpen 0).1 := Finset.mem_singleton_self _
  have h1 : (fun _ : Fin 1 => (1 : Fin 2)) ∈ (lineOpen 1).1 := Finset.mem_singleton_self _
  refine ⟨_, _, _, _, Pi.single (1, ⟨0, hn⟩) 1, lineVector 1 (lineCoord hn h1),
    isTrivialisedBy_dualLineData (mem_lineOverlap 0), isTrivialisedBy_dualLineData h0, ?_, ?_, ?_⟩
  · rw [show -w 0 + 1 * (w 0 - w 1) = -w 1 by ring]
    exact isTrivialisedBy_dualLineData h1
  · refine (congrArg (lineLaurent hn lineOverlap) (lineVector_dot_comp_single hn
      (chartRes hn (le_lineOverlap _)).toRingHom 0 0 _)).trans ?_
    rw [if_pos rfl, map_one, T_zero]
  · refine (congrArg (lineLaurent hn lineOverlap) (lineVector_dot_comp_single hn
      (chartRes hn (le_lineOverlap _)).toRingHom 0 1 _)).trans ?_
    rw [if_neg (by decide)]
    exact lineLaurent_lineCoord_zero _

end CautisKamnitzer

end
