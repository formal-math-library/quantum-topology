/-
Tests of the generalized Dehn surgery invariants of a hyperbolic structure at its torus ends.
-/
import Canon.Hyperbolic.DehnSurgeryInvariant
import Canon.Hyperbolic.GeneralizedDehnSurgery.Sanity
import Canon.Lemmas.Hyperbolic.DevelopingPairFamilies

/-!
# Generalized Dehn surgery invariants: tests

* The complete structure: with respect to a basis of the cusps of a complete structure with `k`
  cusps, the invariants of the complete structure are `(∞, …, ∞)` and nothing else
  (`CompleteStructure.CuspBasis.hasDehnSurgeryInvariants_developingPair_iff`); an instance of
  finite volume with six cusps is the orbit space of a congruence subgroup of the Picard group
  (`exists_cuspBasis_picardModel_hasDehnSurgeryInvariants_iff`).
* Incomplete structures: on the model of a rank two cusp, the orbit space of `H³` by the
  translations by `m a + n b`, a point `d` of `ℝ² ∪ {∞}` is the invariant of some hyperbolic
  structure exactly when `d ≠ (0, 0)` (`exists_hasDehnSurgeryInvariants_cuspModel_iff`). The
  model deformation with parameter `w ≠ 0` has the invariants `± (x, y)`, where
  `x (w a) + y (w b) = 2 π i`, and no others
  (`DevelopingPair.hasDehnSurgeryInvariants_cuspDeformation_iff`); for the square lattice and
  `w = 2 π i` these are `± (1, 0)` (`hasDehnSurgeryInvariants_squareCusp_iff`), so that the
  translation by `1` has trivial holonomy and the translation by `i` does not
  (`hol_squareCusp`).
* The defining equation and its consequences: a finite invariant `(x, y)` at an end solves
  `L (x, y) = 2 π i` for a complex length `L` of the end
  (`DevelopingPair.HasDehnSurgeryInvariants.exists_isComplexLength`), and the invariant `∞`
  means that the structure is complete near the end
  (`DevelopingPair.HasDehnSurgeryInvariants.isCompleteNear`). The value `(0, 0)` never occurs; the
  invariant at one end may be replaced by its negative
  (`DevelopingPair.HasDehnSurgeryInvariants.update_neg`); an invariant `(p, q)` of integers
  kills the holonomy of `m i ^ p * l i ^ q`, the curve that bounds a disc after Dehn filling
  (`DevelopingPair.HasDehnSurgeryInvariants.hol_zpow_mul_zpow`); exchanging the generators of
  every end exchanges the entries of every invariant
  (`DevelopingPair.HasDehnSurgeryInvariants.map_swap`).
* Families that have no invariants: a family containing a pair with a trivial element, and any
  non-empty family on a compact manifold
  (`DevelopingPair.not_hasDehnSurgeryInvariants_of_eq_one`,
  `DevelopingPair.not_hasDehnSurgeryInvariants_of_compactSpace`).
-/

noncomputable section

namespace Hyperbolic

open Complex

namespace DevelopingPair

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}

/-! ### One end -/

/-- For a single end the invariant is the generalized Dehn surgery coefficient of that end. -/
theorem hasDehnSurgeryInvariants_one_iff {P : DevelopingPair S.homeomorph} {m l : S.Γ}
    {d : Fin 1 → OnePoint (ℝ × ℝ)} :
    P.HasDehnSurgeryInvariants ![m] ![l] d ↔ P.HasDehnSurgeryCoefficient m l (d 0) :=
  ⟨fun h => h 0, fun h i => by
    rw [Subsingleton.elim i 0]
    exact h⟩

/-! ### The defining equation -/

/-- **The invariant `∞`.** The structure is complete near an end with the invariant `∞`. -/
theorem HasDehnSurgeryInvariants.isCompleteNear {P : DevelopingPair S.homeomorph}
    {m l : Fin k → S.Γ} {d : Fin k → OnePoint (ℝ × ℝ)} (h : P.HasDehnSurgeryInvariants m l d)
    {i : Fin k} (hi : d i = OnePoint.infty) : P.IsCompleteNear (m i) (l i) :=
  (hasDehnSurgeryCoefficient_infty_iff.1 (hi ▸ h i)).2

/-- **The defining equation.** A finite invariant `(x, y)` at the `i`-th end solves
`L (x, y) = 2 π i` for a complex length `L` of this end, for some direction of its axis. -/
theorem HasDehnSurgeryInvariants.exists_isComplexLength {P : DevelopingPair S.homeomorph}
    {m l : Fin k → S.Γ} {d : Fin k → OnePoint (ℝ × ℝ)} (h : P.HasDehnSurgeryInvariants m l d)
    {i : Fin k} {x y : ℝ} (hi : d i = ((x, y) : ℝ × ℝ)) :
    ∃ (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (L : ℝ × ℝ →ₗ[ℝ] ℂ),
      P.IsComplexLength (m i) (l i) g L ∧ L (x, y) = 2 * Real.pi * I :=
  let ⟨g, L, hL, _, heq⟩ := hasDehnSurgeryCoefficient_coe_iff.1 (hi ▸ h i)
  ⟨g, L, hL, heq⟩

/-- Every pair of the family generates the group of a rank two cusp of the complete structure. -/
theorem HasDehnSurgeryInvariants.isCuspGenerators {P : DevelopingPair S.homeomorph}
    {m l : Fin k → S.Γ} {d : Fin k → OnePoint (ℝ × ℝ)} (h : P.HasDehnSurgeryInvariants m l d)
    (i : Fin k) : S.IsCuspGenerators (m i) (l i) :=
  (h i).isCuspGenerators

/-- **Non-example.** The pair `(0, 0)` is not an invariant at any end. -/
theorem HasDehnSurgeryInvariants.ne_zero {P : DevelopingPair S.homeomorph} {m l : Fin k → S.Γ}
    {d : Fin k → OnePoint (ℝ × ℝ)} (h : P.HasDehnSurgeryInvariants m l d) (i : Fin k) :
    d i ≠ (((0 : ℝ), (0 : ℝ)) : ℝ × ℝ) := fun hi =>
  not_hasDehnSurgeryCoefficient_zero P (m i) (l i) (hi ▸ h i)

/-- **Reversing the geodesic at one end.** A finite invariant `(x, y)` at the `i`-th end may be
replaced by `(-x, -y)`. -/
theorem HasDehnSurgeryInvariants.update_neg {P : DevelopingPair S.homeomorph}
    {m l : Fin k → S.Γ} {d : Fin k → OnePoint (ℝ × ℝ)} (h : P.HasDehnSurgeryInvariants m l d)
    {i : Fin k} {x y : ℝ} (hi : d i = ((x, y) : ℝ × ℝ)) :
    P.HasDehnSurgeryInvariants m l (Function.update d i (((-x, -y) : ℝ × ℝ))) := by
  intro j
  rcases eq_or_ne j i with rfl | hj
  · rw [Function.update_self]
    exact HasDehnSurgeryCoefficient.neg (hi ▸ h j)
  · rw [Function.update_of_ne hj]
    exact h j

/-- **The filling curves have trivial holonomy.** If the invariant at the `i`-th end is a pair
`(p, q)` of integers, the holonomy of `m i ^ p * l i ^ q` is trivial. -/
theorem HasDehnSurgeryInvariants.hol_zpow_mul_zpow {P : DevelopingPair S.homeomorph}
    {m l : Fin k → S.Γ} {d : Fin k → OnePoint (ℝ × ℝ)} (h : P.HasDehnSurgeryInvariants m l d)
    {i : Fin k} {p q : ℤ} (hi : d i = (((p : ℝ), (q : ℝ)) : ℝ × ℝ)) :
    P.hol (m i ^ p * l i ^ q) = 1 :=
  HasDehnSurgeryCoefficient.hol_zpow_mul_zpow (hi ▸ h i)

/-- **Exchanging the generators of every end** exchanges the two entries of every invariant and
fixes `∞`. -/
theorem HasDehnSurgeryInvariants.map_swap {P : DevelopingPair S.homeomorph} {m l : Fin k → S.Γ}
    {d : Fin k → OnePoint (ℝ × ℝ)} (h : P.HasDehnSurgeryInvariants m l d) :
    P.HasDehnSurgeryInvariants l m fun i => (d i).map Prod.swap :=
  fun i => (h i).map_swap

/-! ### Families without invariants -/

/-- **Non-example: a trivial generator.** A family in which some `m i` is the identity has no
invariants for any hyperbolic structure: the pair does not generate the group of an end. -/
theorem not_hasDehnSurgeryInvariants_of_eq_one (P : DevelopingPair S.homeomorph)
    {m : Fin k → S.Γ} (l : Fin k → S.Γ) (d : Fin k → OnePoint (ℝ × ℝ)) {i : Fin k}
    (hi : m i = 1) : ¬ P.HasDehnSurgeryInvariants m l d := fun h =>
  not_hasDehnSurgeryCoefficient_one_left P (l i) (d i) (hi ▸ h i)

/-- **Non-example: a closed manifold.** If `X` is compact, no non-empty family has invariants
for any hyperbolic structure on `X`: a closed manifold has no end. -/
theorem not_hasDehnSurgeryInvariants_of_compactSpace [CompactSpace X]
    (P : DevelopingPair S.homeomorph) (m l : Fin (k + 1) → S.Γ)
    (d : Fin (k + 1) → OnePoint (ℝ × ℝ)) : ¬ P.HasDehnSurgeryInvariants m l d := fun h =>
  not_hasDehnSurgeryCoefficient_of_compactSpace P (m 0) (l 0) (d 0) (h 0)

/-! ### The model deformation of a cusp -/

section Cusp

variable (hΓ : ∀ γ ∈ S.Γ, ∃ c : ℂ, IsTranslationBy γ c)

/-- **Value.** In the model deformation of a cusp with parameter `w ≠ 0`, the invariants of the
end whose group is generated by the translations by `a` and `b`, linearly independent over `ℝ`,
are `(x, y)` and `(-x, -y)`, where `x (w a) + y (w b) = 2 π i`, and no others; in particular the
invariant is not `∞`. -/
theorem hasDehnSurgeryInvariants_cuspDeformation_iff {w a b : ℂ} {m l : S.Γ}
    (hm : IsTranslationBy m a) (hl : IsTranslationBy l b) (hw : w ≠ 0)
    (hab : LinearIndependent ℝ ![a, b])
    (hgen : ∀ γ ∈ S.Γ, γ ∈ Subgroup.closure
      {(m : UpperHalfSpace ≃ᵢ UpperHalfSpace), (l : UpperHalfSpace ≃ᵢ UpperHalfSpace)})
    {x y : ℝ} (hxy : (x : ℂ) * (w * a) + y * (w * b) = 2 * Real.pi * I)
    {d : Fin 1 → OnePoint (ℝ × ℝ)} :
    (cuspDeformation hΓ w).HasDehnSurgeryInvariants ![m] ![l] d ↔
      d 0 = ((x, y) : ℝ × ℝ) ∨ d 0 = ((-x, -y) : ℝ × ℝ) := by
  rw [hasDehnSurgeryInvariants_one_iff]
  constructor
  · exact HasDehnSurgeryCoefficient.eq_or_eq_neg_of_cuspDeformation hΓ hm hl hw hab hxy
  · have h := hasDehnSurgeryCoefficient_cuspDeformation hΓ hm hl hw hab hgen hxy
    rintro (hd | hd)
    · rw [hd]
      exact h
    · rw [hd]
      exact h.neg

end Cusp

end DevelopingPair

/-! ### The complete structure -/

namespace CompleteStructure

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}

/-- **Value at the complete structure.** With respect to a basis of the cusps of a complete
hyperbolic structure whose ends are `k` rank two cusps, the generalized Dehn surgery invariants
of the complete structure are `(∞, …, ∞)` and nothing else. -/
theorem CuspBasis.hasDehnSurgeryInvariants_developingPair_iff (c : S.CuspBasis k)
    {d : Fin k → OnePoint (ℝ × ℝ)} :
    S.developingPair.HasDehnSurgeryInvariants c.meridian c.longitude d ↔
      ∀ i, d i = OnePoint.infty :=
  forall_congr' fun i => c.hasDehnSurgeryCoefficient_developingPair_iff i

end CompleteStructure

/-- **Example of the source's kind.** The orbit space of the congruence subgroup of level `2 + i`
of the Picard group is a complete hyperbolic 3-manifold of finite volume with six cusps. With
respect to a basis of its cusps, the invariants of its complete structure are `∞` at all six
cusps, and nothing else. -/
theorem exists_cuspBasis_picardModel_hasDehnSurgeryInvariants_iff :
    ∃ c : picardModel.CuspBasis 6, picardModel.volume < ⊤ ∧
      ∀ d : Fin 6 → OnePoint (ℝ × ℝ),
        picardModel.developingPair.HasDehnSurgeryInvariants c.meridian c.longitude d ↔
          d = fun _ => OnePoint.infty := by
  obtain ⟨c, -⟩ := exists_cuspBasis_picardModel
  exact ⟨c, c.volume_lt_top, fun d =>
    c.hasDehnSurgeryInvariants_developingPair_iff.trans funext_iff.symm⟩

/-! ### The model of a rank two cusp -/

section CuspModel

variable (a b : ℂ) (h : LinearIndependent ℝ ![a, b])

/-- **Incomplete structures with every invariant but `(0, 0)`.** The orbit space of `H³` by the
translations by `m a + n b` has a hyperbolic structure with generalized Dehn surgery invariant
`d` at its cusp, with respect to the translations by `a` and `b`, exactly when `d ≠ (0, 0)`. -/
theorem exists_hasDehnSurgeryInvariants_cuspModel_iff (d : OnePoint (ℝ × ℝ)) :
    (∃ P : DevelopingPair (cuspModel a b h).homeomorph,
      P.HasDehnSurgeryInvariants ![cuspModelMeridian a b h] ![cuspModelLongitude a b h] ![d]) ↔
      d ≠ (((0 : ℝ), (0 : ℝ)) : ℝ × ℝ) := by
  rw [← exists_hasDehnSurgeryCoefficient_cuspModel_iff a b h d]
  exact exists_congr fun P => DevelopingPair.hasDehnSurgeryInvariants_one_iff

end CuspModel

/-! ### The square cusp -/

/-- **Value for the square cusp.** On the orbit space of `H³` by the translations by the
Gaussian integers, the model deformation with parameter `2 π i` has the invariants `(1, 0)` and
`(-1, 0)` at the cusp, with respect to the translations by `1` and by `i`, and no others: the
lifted holonomies of the two translations are `2 π i` and `-2 π`. -/
theorem hasDehnSurgeryInvariants_squareCusp_iff {d : Fin 1 → OnePoint (ℝ × ℝ)} :
    (DevelopingPair.cuspDeformation
        (exists_forall_apply_eq_of_mem_cuspModel 1 I linearIndependent_real_one_I)
        (2 * Real.pi * I)).HasDehnSurgeryInvariants
        ![cuspModelMeridian 1 I linearIndependent_real_one_I]
        ![cuspModelLongitude 1 I linearIndependent_real_one_I] d ↔
      d 0 = (((1 : ℝ), (0 : ℝ)) : ℝ × ℝ) ∨ d 0 = (((-1 : ℝ), (0 : ℝ)) : ℝ × ℝ) := by
  have key := DevelopingPair.hasDehnSurgeryInvariants_cuspDeformation_iff
    (exists_forall_apply_eq_of_mem_cuspModel 1 I linearIndependent_real_one_I)
    (m := cuspModelMeridian 1 I linearIndependent_real_one_I)
    (l := cuspModelLongitude 1 I linearIndependent_real_one_I)
    (fun p => translation_apply 1 p) (fun p => translation_apply I p)
    Complex.two_pi_I_ne_zero linearIndependent_real_one_I
    (mem_closure_cuspModelMeridian_cuspModelLongitude 1 I linearIndependent_real_one_I)
    (x := 1) (y := 0) (by push_cast; ring) (d := d)
  rw [key, neg_zero]

/-- **The holonomy of the square cusp.** In the model deformation with parameter `2 π i` of the
square cusp, whose invariant is `(1, 0)`, the translation by `1` has trivial holonomy and the
translation by `i` has not: the structure is the one for the filling along the first generator,
not along the second. -/
theorem hol_squareCusp :
    (DevelopingPair.cuspDeformation
        (exists_forall_apply_eq_of_mem_cuspModel 1 I linearIndependent_real_one_I)
        (2 * Real.pi * I)).hol (cuspModelMeridian 1 I linearIndependent_real_one_I) = 1 ∧
      (DevelopingPair.cuspDeformation
        (exists_forall_apply_eq_of_mem_cuspModel 1 I linearIndependent_real_one_I)
        (2 * Real.pi * I)).hol (cuspModelLongitude 1 I linearIndependent_real_one_I) ≠ 1 := by
  have h10 : (DevelopingPair.cuspDeformation
      (exists_forall_apply_eq_of_mem_cuspModel 1 I linearIndependent_real_one_I)
      (2 * Real.pi * I)).HasDehnSurgeryInvariants
      ![cuspModelMeridian 1 I linearIndependent_real_one_I]
      ![cuspModelLongitude 1 I linearIndependent_real_one_I]
      ![(((1 : ℝ), (0 : ℝ)) : ℝ × ℝ)] :=
    hasDehnSurgeryInvariants_squareCusp_iff.2 (Or.inl rfl)
  have h1 := h10.hol_zpow_mul_zpow (i := 0) (p := 1) (q := 0) (by simp)
  simp only [Matrix.cons_val_zero, zpow_one, zpow_zero, mul_one] at h1
  refine ⟨h1, fun h2 => ?_⟩
  rcases DevelopingPair.hol_cuspDeformation_ne_one
    (exists_forall_apply_eq_of_mem_cuspModel 1 I linearIndependent_real_one_I)
    (m := cuspModelMeridian 1 I linearIndependent_real_one_I)
    (l := cuspModelLongitude 1 I linearIndependent_real_one_I)
    (fun p => translation_apply 1 p) (fun p => translation_apply I p)
    Complex.two_pi_I_ne_zero linearIndependent_real_one_I with h | h
  · exact h h1
  · exact h h2

end Hyperbolic

end
