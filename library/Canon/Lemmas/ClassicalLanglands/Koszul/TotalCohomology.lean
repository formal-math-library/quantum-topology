import Canon.Lemmas.ClassicalLanglands.Koszul.TotalArrows
import Canon.Lemmas.Algebra.Homology.HomologyMultiples

/-!
# The total Koszul complex of commuting elements on a complex of modules

Let commuting elements of a ring act on a complex of modules such that the Koszul complexes of its
cohomology are exact in all degrees but one.  Then the total complex of the elements is exact in one
total degree exactly if the Koszul complex of one cohomology module is.

## Main results

* `Koszul.isTotallyExactAt_of_isExactAt_homology`
* `Koszul.isTotallyExactAt_iff_isExactAt_homology`
-/

noncomputable section

universe u

open CategoryTheory CochainComplex
open SatakeTheory.CoarseFunctor.Detect

namespace Koszul

variable {D : Type u} [Ring D] (K : CochainComplex (ModuleCat.{u} D) ℤ) {n : ℕ} {v : Fin n → D}

theorem sumDelta_comp_sumDelta : sumDelta K ∘ₗ sumDelta K = 0 := by
  have h : sumDiff K ≫ sumDiff K = 0 := sumObj_hom_ext K fun i => by
    rw [sumι_sumDiff_assoc K rfl, Linear.units_smul_comp, Category.assoc, sumι_sumDiff K rfl,
      Linear.comp_units_smul, K.d_comp_d_assoc, Limits.zero_comp, smul_zero, smul_zero,
      Limits.comp_zero]
  exact LinearMap.ext fun x => congr($h x)

theorem commute_sumDelta_sumOp (v : Fin n → D) (i : Fin n) : Commute (sumDelta K) (sumOp K v i) :=
  LinearMap.ext fun x => map_smul (sumDiff K).hom (v i) x

/-- The class in one degree of a cocycle of the direct sum of a complex. -/
theorem exists_sumClass (q : ℤ) :
    ∃ ρ : LinearMap.ker (sumDelta K) →ₗ[ℤ] K.homology q, Function.Surjective ρ ∧
      (∀ x, ρ x = 0 ↔ ∃ y, sumDelta K y = sumProj K q x) ∧
      ∀ (P : D) (x y : LinearMap.ker (sumDelta K)), P • (x : sumObj K) = y → P • ρ x = ρ y := by
  let i : ModuleCat.of D (LinearMap.ker (sumDiff K).hom) ⟶ sumObj K :=
    ModuleCat.ofHom (LinearMap.ker (sumDiff K).hom).subtype
  have hi : i ≫ sumDiff K = 0 := ModuleCat.hom_ext (LinearMap.ext fun x => x.2)
  have h0 : (i ≫ sumπ K q) ≫ K.d q (q + 1) = 0 := by
    have h := congr(i ≫ $(sumDiff_sumπ K (rfl : q + 1 = q + 1)))
    rw [reassoc_of% hi, Limits.zero_comp, Linear.comp_units_smul] at h
    rw [Category.assoc]
    exact (smul_eq_zero_iff_eq _).1 h.symm
  let z := K.liftCycles (i ≫ sumπ K q) (q + 1) (by simp) h0
  have hz (x) : K.iCycles q (z x) = sumπ K q (i x) := congr($(K.liftCycles_i _ _ _ h0) x)
  let e : LinearMap.ker (sumDelta K) →+ LinearMap.ker (sumDiff K).hom :=
    AddMonoidHom.mk' (fun x => ⟨x.1, x.2⟩) fun _ _ => rfl
  refine ⟨((z ≫ K.homologyπ q).hom.toAddMonoidHom.comp e).toIntLinearMap, fun h => ?_, fun x => ?_,
    ?_⟩
  · obtain ⟨c, rfl⟩ := K.exists_homologyπ_apply q h
    have h1 : (K.iCycles q ≫ sumι K q) ≫ sumDiff K = 0 := by
      rw [Category.assoc, sumι_sumDiff K rfl, Linear.comp_units_smul, K.iCycles_d_assoc,
        Limits.zero_comp, smul_zero]
    refine ⟨⟨sumι K q (K.iCycles q c), congr($h1 c)⟩, congrArg (K.homologyπ q) ?_⟩
    refine K.iCycles_injective q ((hz _).trans ?_)
    exact congr($(sumι_sumπ K q) (K.iCycles q c))
  · refine (K.homologyπ_apply_eq_zero_iff q (z (e x))).trans ?_
    have hq : q - 1 + 1 = q := sub_add_cancel q 1
    have h1 : (q.negOnePow • sumι K (q - 1)) ≫ sumDiff K = K.d (q - 1) q ≫ sumι K q := by
      rw [Linear.units_smul_comp, sumι_sumDiff K hq, smul_smul, Int.units_mul_self, one_smul]
    have h2 : (q.negOnePow • sumπ K (q - 1)) ≫ K.d (q - 1) q = sumDiff K ≫ sumπ K q := by
      rw [Linear.units_smul_comp, sumDiff_sumπ K hq]
    rw [hz, CochainComplex.prev]
    exact ⟨fun ⟨w, hw⟩ => ⟨(q.negOnePow • sumι K (q - 1)) w,
        congr($h1 w).trans (congrArg (sumι K q) hw)⟩,
      fun ⟨y, hy⟩ => ⟨(q.negOnePow • sumπ K (q - 1)) y,
        congr($h2 y).trans ((congrArg (sumπ K q) hy).trans congr($(sumι_sumπ K q) _))⟩⟩
  · rintro P x y h
    have h1 : P • e x = e y := Subtype.ext h
    exact (map_smul (z ≫ K.homologyπ q).hom P (e x)).symm.trans (congrArg _ h1)

/-- **The total complex of operators on a complex is exact in a degree** if the Koszul complexes of
the cohomology are exact in all bidegrees of this total degree. -/
theorem isTotallyExactAt_of_isExactAt_homology (hv : ∀ i j, Commute (v i) (v j)) {m : ℤ}
    (hp : ∀ p : ℕ,
      IsExactAt (fun i => Module.toModuleEnd ℤ (K.homology (m - p)) (v i)) Finset.univ p) :
    IsTotallyExactAt (sumDelta K) (sumOp K v) (sumProj K) Finset.univ m := by
  choose ρ hρ hker hsmul using exists_sumClass K
  exact isTotallyExactAt_of_isExactAt (H := fun q => K.homology q)
    (h := fun q i => Module.toModuleEnd ℤ (K.homology q) (v i)) (isGrading_sumProj K v)
    (commute_sumDelta_sumOp K v) hker (fun q i => hsmul q (v i))
    (fun i j => (hv i j).map _) (sumDelta_comp_sumDelta K) hρ hp

/-- **The total complex of operators on a complex** whose cohomology has Koszul cohomology in one
degree only, or has none in other degrees. -/
theorem isTotallyExactAt_iff_isExactAt_homology (hv : ∀ i j, Commute (v i) (v j)) {c : ℕ} (m : ℤ)
    (hp : ∀ q ≠ m - c, ∀ p ≠ c,
      IsExactAt (fun i => Module.toModuleEnd ℤ (K.homology q) (v i)) Finset.univ p) :
    IsTotallyExactAt (sumDelta K) (sumOp K v) (sumProj K) Finset.univ m ↔
      IsExactAt (fun i => Module.toModuleEnd ℤ (K.homology (m - c)) (v i)) Finset.univ c := by
  choose ρ hρ hker hsmul using exists_sumClass K
  exact isTotallyExactAt_iff_isExactAt (H := fun q => K.homology q)
    (h := fun q i => Module.toModuleEnd ℤ (K.homology q) (v i)) (isGrading_sumProj K v)
    (commute_sumDelta_sumOp K v) hker (fun q i => hsmul q (v i))
    (fun i j => (hv i j).map _) (sumDelta_comp_sumDelta K) hρ m hp

end Koszul
