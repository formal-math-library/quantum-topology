/-
Reduction modulo two of the homology of a complex of generators and levels.
-/
import Canon.FloerAnalysis.Naturality.IntegralLift

/-!
# Reduction modulo two is the natural map of homology

When the coefficients of a complex on the pairs of a generator and a level are reduced modulo two,
its homology maps to that of the reduced complex, the class of a cycle to that of its reduction.

## Main result

* `FloerAnalysis.exists_semilinearMap_isModTwoReduction_iff`: the reductions are values of a map.
-/

open HeegaardFloer Polynomial

namespace FloerAnalysis

variable {G : Type*} {L : Set ℤ} {c : G → G → ℤ → ℤ} {c₂ : G → G → ℤ → ZMod 2}

/-- Chains modulo two. -/
private noncomputable def chainsModTwo (G : Type*) (L : Set ℤ) :
    (G × L →₀ ℤ) →+ (G × L →₀ ZMod 2) :=
  Finsupp.mapRange.addMonoidHom (Int.castAddHom (ZMod 2))

private theorem chainsModTwo_single (p : G × L) (r : ℤ) :
    chainsModTwo G L (Finsupp.single p r) = Finsupp.single p (r : ZMod 2) :=
  Finsupp.mapRange_single (hf := map_zero _)

private theorem chainsModTwo_lowerLevel (v : G × L →₀ ℤ) :
    chainsModTwo G L (lowerLevel ℤ G L v) = lowerLevel (ZMod 2) G L (chainsModTwo G L v) := by
  refine DFunLike.congr_fun (Finsupp.addHom_ext (f := (chainsModTwo G L).comp
    (lowerLevel ℤ G L).toAddMonoidHom) (g := (lowerLevel (ZMod 2) G L).toAddMonoidHom.comp
      (chainsModTwo G L)) fun p r => ?_) v
  by_cases h : (p.2 : ℤ) - 1 ∈ L <;> simp [lowerLevel, chainsModTwo_single, h]

private theorem chainsModTwo_levelDifferential (hc : ∀ x y n, c₂ x y n = c x y n)
    (hfin : ∀ p : G × L, {p' : G × L | c p.1 p'.1 (p.2 - p'.2) ≠ 0}.Finite) (v : G × L →₀ ℤ) :
    chainsModTwo G L (levelDifferential c L v) =
      levelDifferential c₂ L (chainsModTwo G L v) := by
  refine DFunLike.congr_fun (Finsupp.addHom_ext (f := (chainsModTwo G L).comp
    (levelDifferential c L).toAddMonoidHom) (g := (levelDifferential c₂ L).toAddMonoidHom.comp
      (chainsModTwo G L)) fun p r => ?_) v
  have h : chainsModTwo G L (∑ᶠ p' : G × L, Finsupp.single p' (c p.1 p'.1 (p.2 - p'.2))) =
      ∑ᶠ p' : G × L, Finsupp.single p' (c₂ p.1 p'.1 (p.2 - p'.2)) := by
    rw [(chainsModTwo G L).map_finsum ((hfin p).subset fun p' hp h0 => hp (by simp [h0]))]
    simp only [chainsModTwo_single, hc]
  simp [levelDifferential, chainsModTwo_single, h, Int.cast_smul_eq_zsmul]

private theorem chainsModTwo_aeval (P : ℤ[X]) (v : G × L →₀ ℤ) :
    chainsModTwo G L (aeval (lowerLevel ℤ G L) P v) =
      aeval (lowerLevel (ZMod 2) G L) (P.map (Int.castRingHom (ZMod 2))) (chainsModTwo G L v) := by
  have h (n : ℕ) (u : G × L →₀ ℤ) : chainsModTwo G L ((lowerLevel ℤ G L ^ n) u) =
      (lowerLevel (ZMod 2) G L ^ n) (chainsModTwo G L u) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply,
        chainsModTwo_lowerLevel, ih]
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp [hP, hQ]
  | monomial n r => simp [aeval_monomial, h]

/-- **Reduction modulo two is a map of homology.**  If the coefficients `c₂` are those of `c` modulo
two, and each generator and level has finitely many nonzero ones, there is a map from the homology
over the integers to that modulo two, linear over the polynomials in `U`, whose value at `h` is the
one class that is a reduction of `h`. -/
theorem exists_semilinearMap_isModTwoReduction_iff (hc : ∀ x y n, c₂ x y n = c x y n)
    (hfin : ∀ p : G × L, {p' : G × L | c p.1 p'.1 (p.2 - p'.2) ≠ 0}.Finite) :
    ∃ m : levelHomology c L →ₛₗ[mapRingHom (Int.castRingHom (ZMod 2))] levelHomology c₂ L,
      ∀ h g, IsModTwoReduction h g ↔ m h = g := by
  let ρ : Module.AEval' (lowerLevel ℤ G L) →ₛₗ[mapRingHom (Int.castRingHom (ZMod 2))]
      Module.AEval' (lowerLevel (ZMod 2) G L) :=
    { toFun v := Module.AEval'.of _ (chainsModTwo G L ((Module.AEval'.of _).symm v))
      map_add' v w := by simp
      map_smul' P v := by
        obtain ⟨v, rfl⟩ := (Module.AEval'.of _).surjective v
        rw [← Module.AEval.of_aeval_smul]
        exact (congrArg _ (chainsModTwo_aeval P v)).trans (Module.AEval.of_aeval_smul ..) }
  have hρ (v) : ρ (Module.AEval'.of _ v) = Module.AEval'.of _ (chainsModTwo G L v) := rfl
  have h1 (v) (hv : v ∈ stableCycles (lowerLevel ℤ G L) (levelDifferential c L)) :
      ρ v ∈ stableCycles (lowerLevel (ZMod 2) G L) (levelDifferential c₂ L) := fun P => by
    obtain ⟨P, rfl⟩ := map_surjective (Int.castRingHom (ZMod 2)) ZMod.intCast_surjective P
    refine (congrArg (fun x => levelDifferential c₂ L ((Module.AEval'.of _).symm x))
      (ρ.map_smulₛₗ P v)).symm.trans ?_
    exact (chainsModTwo_levelDifferential hc hfin _).symm.trans
      ((congrArg _ (hv P)).trans (map_zero _))
  have h2 : Submodule.span ℤ[X] (Module.AEval'.of (lowerLevel ℤ G L) ''
      (LinearMap.range (levelDifferential c L) : Set (G × L →₀ ℤ))) ≤
      (Submodule.span (ZMod 2)[X] (Module.AEval'.of (lowerLevel (ZMod 2) G L) ''
        (LinearMap.range (levelDifferential c₂ L) : Set (G × L →₀ ZMod 2)))).comap ρ := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨_, ⟨chainsModTwo G L u, rfl⟩, ?_⟩
    rw [← chainsModTwo_levelDifferential hc hfin, hρ]
  refine ⟨Submodule.mapQ _ _ ((ρ.domRestrict _).codRestrict _ fun v => h1 v.1 v.2)
    fun v hv => h2 hv, fun h g => ⟨?_, ?_⟩⟩
  · rintro ⟨v, w, rfl, hw, rfl⟩
    exact congrArg Submodule.Quotient.mk (Subtype.ext ((Module.AEval'.of _).symm.injective hw.symm))
  · rintro rfl
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ h
    exact ⟨v, ⟨ρ v.1, h1 v.1 v.2⟩, rfl, rfl, rfl⟩

end FloerAnalysis
