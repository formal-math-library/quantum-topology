import Canon.Lemmas.DerivedGeometry.EtaleLift.Hurewicz
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Amplitude.Existence
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Invariance.Coefficients
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Invariance.HomotopicMaps
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Invariance.HomotopyInverse

/-!
# The amplitude conditions are invariant under quasi-isomorphisms

If `φ : B → A` has a right inverse `g` up to a path, the linear complex of `A` is a retract up to
homotopy of that of `B`, with coefficients in every module. So exactness above degree one and finiteness in degree one pass from `B` to `A`.

* `DerivedGeometry.exists_linearDWith_eq_of_retraction`: exactness with coefficients;
* `DerivedGeometry.isFiniteDegreeOne_of_retraction`: finiteness in degree one.
-/

universe u

open CategoryTheory CommDGAlgCat

namespace DerivedGeometry

open Amplitude PathForms

variable {k : Type u} [CommRing k] [Algebra ℚ k] {A B : CommDGAlgCat.{u} k} (GA : FreeGenerators A)
  (GB : FreeGenerators B) {φ : B ⟶ A} {g : A ⟶ B} {H : A ⟶ PathForms.obj A}

omit [Algebra ℚ k] in
theorem linearComplexMap_eq_linearCombination (z : GB.LinearModule) :
    linearComplexMap GA GB φ z =
      Finsupp.linearCombination A.zeroHomology
        (fun i => GA.linearPart (φ.hom.toAlgHom (GB.gen i)))
        (push (mapZeroHomology φ).toRingHom z) := by
  induction z using Finsupp.induction_linear with
  | zero => rw [LinearMap.map_zero, LinearMap.map_zero, map_zero]
  | add p q hp hq => rw [LinearMap.map_add, LinearMap.map_add, map_add, hp, hq]
  | single i c =>
    rw [linearComplexMap_single, push_single, Finsupp.linearCombination_single]
    rfl

omit [Algebra ℚ k] in
/-- A change of scalars commutes with linear combinations. -/
theorem push_linearCombination {R S : Type u} [CommRing R] [CommRing S] (ψ : R →+* S)
    {ι κ : Type u} (F : ι → κ →₀ R) (z : ι →₀ R) :
    push ψ (Finsupp.linearCombination R F z) =
      Finsupp.linearCombination S (fun i => push ψ (F i)) (push ψ z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add p q hp hq => rw [map_add, LinearMap.map_add, LinearMap.map_add, map_add, hp, hq]
  | single i c =>
    rw [Finsupp.linearCombination_single, push_single, Finsupp.linearCombination_single,
      LinearMap.map_smulₛₗ]

/-- The map of linear complexes keeps the degree. -/
theorem linearComplexMap_mem_linearPiece {n : ℕ} {z : GB.LinearModule}
    (hz : z ∈ GB.linearPiece n) : linearComplexMap GA GB φ z ∈ GA.linearPiece n := by
  rw [← z.sum_single, map_finsuppSum]
  refine Submodule.sum_mem _ fun i hi => ?_
  show linearComplexMap GA GB φ (Finsupp.single i (z i)) ∈ _
  rw [linearComplexMap_single]
  refine Submodule.smul_mem _ _ ((GA.mem_linearPiece).2 fun l hl => ?_)
  have : GB.degree i = n := by_contra fun h =>
    Finsupp.mem_support_iff.1 hi ((GB.mem_linearPiece).1 hz i h)
  exact GA.linearPart_apply_eq_zero (φ.hom.map_mem (GB.gen_mem i)) (by omega)

theorem linearComplexMap_id (z : GA.LinearModule) : linearComplexMap GA GA (𝟙 A) z = z := by
  induction z using Finsupp.induction_linear with
  | zero => exact LinearMap.map_zero _
  | add p q hp hq => rw [LinearMap.map_add, hp, hq]
  | single i c =>
    obtain ⟨a, -, rfl⟩ := GA.exists_classZero_eq c
    rw [linearComplexMap_single, ← classZero_map GA GA (𝟙 A)]
    show GA.classZero a • GA.linearPart (GA.gen i) = _
    rw [GA.linearPart_gen, Finsupp.smul_single_one]

theorem linearComplexMap_comp (z : GA.LinearModule) :
    linearComplexMap GA GA (g ≫ φ) z = linearComplexMap GA GB φ (linearComplexMap GB GA g z) := by
  induction z using Finsupp.induction_linear with
  | zero => rw [LinearMap.map_zero, LinearMap.map_zero, LinearMap.map_zero]
  | add p q hp hq => rw [LinearMap.map_add, LinearMap.map_add, LinearMap.map_add, hp, hq]
  | single i c =>
    obtain ⟨a, -, rfl⟩ := GA.exists_classZero_eq c
    rw [linearComplexMap_single, linearComplexMap_single, LinearMap.map_smulₛₗ,
      ← linearPart_map GA GB φ, ← classZero_map GA GA (g ≫ φ), ← classZero_map GB GA g]
    show _ = mapZeroHomology φ (GB.classZero (g.hom.toAlgHom a)) • _
    rw [← classZero_map GA GB φ]
    rfl

section Retraction

variable (h₀ : H ≫ eval A 0 = g ≫ φ) (h₁ : H ≫ eval A 1 = 𝟙 A)
include h₀ h₁

/-- The homotopy to the identity. -/
theorem retraction_identity (z : GA.LinearModule) :
    z = linearComplexMap GA GB φ (linearComplexMap GB GA g z) +
      (GA.linearD (pathHomotopy GA GA H z) + pathHomotopy GA GA H (GA.linearD z)) := by
  rw [← linearComplexMap_sub, h₁, h₀, linearComplexMap_id, linearComplexMap_comp GA GB,
    add_sub_cancel]

include GA GB in
theorem mapZeroHomology_retraction (h : A.zeroHomology) :
    mapZeroHomology φ (mapZeroHomology g h) = h := by
  obtain ⟨a, -, rfl⟩ := GA.exists_classZero_eq h
  rw [← classZero_map GB GA g, ← classZero_map GA GB φ]
  have e := mapZeroHomology_eval GA GA H
  rw [h₀, h₁] at e
  exact ((classZero_map GA GA (g ≫ φ) a).trans (DFunLike.congr_fun e _).symm).trans
    (classZero_map GA GA (𝟙 A) a).symm

/-- **Exactness with coefficients passes to homotopy retracts**, in the degrees from `c` on. -/
theorem exists_linearDWith_eq_of_retraction {c : ℕ}
    (hB : ∀ (N : Type u) [AddCommGroup N] [Module B.zeroHomology N] (d : ℕ), c ≤ d →
      ∀ z : GB.Index →₀ N, (∀ i, GB.degree i ≠ d → z i = 0) → GB.linearDWith N z = 0 →
        ∃ w : GB.Index →₀ N, (∀ i, GB.degree i ≠ d + 1 → w i = 0) ∧ GB.linearDWith N w = z)
    (N : Type u) [AddCommGroup N] [Module A.zeroHomology N] (d : ℕ) (hd : c ≤ d)
    (z : GA.Index →₀ N) (hz : ∀ i, GA.degree i ≠ d → z i = 0) (hdz : GA.linearDWith N z = 0) :
    ∃ w : GA.Index →₀ N, (∀ i, GA.degree i ≠ d + 1 → w i = 0) ∧ GA.linearDWith N w = z := by
  classical
  let : Module B.zeroHomology N := Module.compHom N (mapZeroHomology φ).toRingHom
  let ψ := (mapZeroHomology φ).toRingHom
  let DA : GA.Index → GA.LinearModule := fun i => GA.linearPart (A.obj.d (GA.gen i))
  let DB : GB.Index → GB.Index →₀ A.zeroHomology := fun i =>
    push ψ (GB.linearPart (B.obj.d (GB.gen i)))
  let P : GB.Index → GA.LinearModule := fun i => GA.linearPart (φ.hom.toAlgHom (GB.gen i))
  let Q : GA.Index → GB.Index →₀ A.zeroHomology := fun j =>
    push ψ (GB.linearPart (g.hom.toAlgHom (GA.gen j)))
  let K : GA.Index → GA.LinearModule := fun j =>
    pathPrimitive GA (H.hom.toAlgHom (GA.gen j))
  have hDA : ∀ x, GA.linearDWith N x = coefficientMap N DA x := fun x => rfl
  have hDB : ∀ x, GB.linearDWith N x = coefficientMap N DB x := fun x => by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | single i y =>
      refine Finsupp.ext fun j => ?_
      rw [GB.linearDWith_single, coefficientMap_single]
      rfl
  have hQD : ∀ j, Finsupp.linearCombination A.zeroHomology DB (Q j) =
      Finsupp.linearCombination A.zeroHomology Q (DA j) := fun j => by
    have e : push ψ (GB.linearD (GB.linearPart (g.hom.toAlgHom (GA.gen j)))) =
        push ψ (linearComplexMap GB GA g (DA j)) := by
      rw [← GB.linearPart_d, ← g.hom.map_d, linearPart_map GB GA g]
    rw [FreeGenerators.linearD, push_linearCombination, linearComplexMap_eq_linearCombination,
      push_linearCombination] at e
    refine e.trans (congrArg _ (Finsupp.ext fun l => ?_))
    rw [push_apply, push_apply]
    exact mapZeroHomology_retraction GA GB h₀ h₁ _
  have hPD : ∀ i, Finsupp.linearCombination A.zeroHomology DA (P i) =
      Finsupp.linearCombination A.zeroHomology P (DB i) := fun i => by
    show GA.linearD (GA.linearPart _) = _
    rw [← GA.linearPart_d, ← φ.hom.map_d, linearPart_map GA GB φ,
      linearComplexMap_eq_linearCombination]
  have hid : ∀ j, Finsupp.single j 1 = Finsupp.linearCombination A.zeroHomology P (Q j) +
      (Finsupp.linearCombination A.zeroHomology DA (K j) +
        Finsupp.linearCombination A.zeroHomology K (DA j)) := fun j => by
    have e := retraction_identity GA GB h₀ h₁ (Finsupp.single j 1)
    have hK : ∀ x, pathHomotopy GA GA H x = Finsupp.linearCombination A.zeroHomology K x := by
      intro x
      induction x using Finsupp.induction_linear with
      | zero => rw [LinearMap.map_zero, map_zero]
      | add p q hp hq => rw [LinearMap.map_add, map_add, hp, hq]
      | single l c =>
        rw [pathHomotopy_single, Finsupp.linearCombination_single, h₀,
          show mapZeroHomology (g ≫ φ) c = c from ?_]
        obtain ⟨a, -, rfl⟩ := GA.exists_classZero_eq c
        rw [← classZero_map GA GA (g ≫ φ)]
        refine (classZero_map GA GB φ _).trans ?_
        exact (congrArg _ (classZero_map GB GA g a)).trans
          (mapZeroHomology_retraction GA GB h₀ h₁ _)
    rw [hK, hK, linearComplexMap_single, map_one, one_smul,
      linearComplexMap_eq_linearCombination, FreeGenerators.linearD,
      Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul,
      one_smul] at e
    exact e
  have hQdeg : ∀ j l, GB.degree l ≠ GA.degree j → Q j l = 0 := fun j l hl => by
    show ψ _ = 0
    rw [GB.linearPart_apply_eq_zero (g.hom.map_mem (GA.gen_mem j)) (by exact_mod_cast hl),
      map_zero]
  obtain ⟨w, hw, hdw⟩ := hB N d hd (coefficientMap N Q z)
    (fun l hl => coefficientMap_apply_eq_zero N Q z l fun j => by
      by_cases hj : GA.degree j = d
      · exact Or.inr (hQdeg j l (hj ▸ hl))
      · exact Or.inl (hz j hj))
    (by
      rw [hDB, coefficientMap_comp, show (fun j => Finsupp.linearCombination A.zeroHomology DB
        (Q j)) = fun j => Finsupp.linearCombination A.zeroHomology Q (DA j) from funext hQD,
        ← coefficientMap_comp, ← hDA, hdz, map_zero])
  refine ⟨coefficientMap N P w + coefficientMap N K z, fun l hl => ?_, ?_⟩
  · rw [Finsupp.add_apply, coefficientMap_apply_eq_zero N P w l fun i => ?_,
      coefficientMap_apply_eq_zero N K z l fun j => ?_, add_zero]
    · by_cases hj : GA.degree j = d
      · refine Or.inr ?_
        show pathPrimitive GA (H.hom.toAlgHom (GA.gen j)) l = 0
        have := pathHomotopy_apply_eq_zero GA GA H (n := d) (z := Finsupp.single j 1)
          (fun i hi => Finsupp.single_eq_of_ne fun e => hi (e ▸ hj)) l hl
        rwa [pathHomotopy_single, map_one, one_smul] at this
      · exact Or.inl (hz j hj)
    · by_cases hi : GB.degree i = d + 1
      · exact Or.inr (GA.linearPart_apply_eq_zero (φ.hom.map_mem (GB.gen_mem i))
          (by rw [hi]; exact_mod_cast hl))
      · exact Or.inl (hw i hi)
  · have e : coefficientMap N P (coefficientMap N Q z) +
        (coefficientMap N DA (coefficientMap N K z) +
          coefficientMap N K (coefficientMap N DA z)) = z := by
      rw [coefficientMap_comp, coefficientMap_comp, coefficientMap_comp, ← coefficientMap_add,
        ← coefficientMap_add, show (fun j => Finsupp.linearCombination A.zeroHomology P (Q j) +
          (Finsupp.linearCombination A.zeroHomology DA (K j) +
            Finsupp.linearCombination A.zeroHomology K (DA j))) = fun j => Finsupp.single j 1 from
          funext fun j => (hid j).symm, coefficientMap_single_one]
    rw [← hdw, hDB, coefficientMap_comp, show (fun i => Finsupp.linearCombination A.zeroHomology P
      (DB i)) = fun i => Finsupp.linearCombination A.zeroHomology DA (P i) from
        funext fun i => (hPD i).symm, ← coefficientMap_comp, ← hDA z, hdz, map_zero,
      add_zero] at e
    rw [hDA, map_add]
    exact e

/-- **Finiteness in degree one passes to homotopy retracts.** -/
theorem isFiniteDegreeOne_of_retraction (hB : IsFiniteDegreeOne GB) : IsFiniteDegreeOne GA := by
  obtain ⟨m, z, hz, hspan⟩ := hB
  refine ⟨m, fun j => linearComplexMap GA GB φ (z j), fun j =>
    ⟨linearComplexMap_mem_linearPiece GA GB (hz j).1,
      by rw [← linearComplexMap_linearD, (hz j).2, LinearMap.map_zero]⟩, fun w hw hdw => ?_⟩
  obtain ⟨c, η, hη, e⟩ := hspan _ (linearComplexMap_mem_linearPiece (φ := g) GB GA hw) (by
    rw [← linearComplexMap_linearD, hdw, LinearMap.map_zero])
  refine ⟨fun j => mapZeroHomology φ (c j),
    linearComplexMap GA GB φ η + pathHomotopy GA GA H w,
    add_mem (linearComplexMap_mem_linearPiece GA GB hη) ((GA.mem_linearPiece).2 fun i hi =>
      pathHomotopy_apply_eq_zero GA GA H ((GA.mem_linearPiece).1 hw) i hi), ?_⟩
  refine (retraction_identity GA GB h₀ h₁ w).trans ?_
  rw [hdw, LinearMap.map_zero, add_zero, e, LinearMap.map_add,
    linearComplexMap_linearD, map_sum, map_add]
  rw [Finset.sum_congr rfl fun j _ => LinearMap.map_smulₛₗ (linearComplexMap GA GB φ) (c j) (z j)]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  abel

end Retraction

end DerivedGeometry
