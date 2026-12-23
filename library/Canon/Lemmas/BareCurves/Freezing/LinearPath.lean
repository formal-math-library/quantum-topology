/-
Linear functions of two linear maps, such that a difference stays injective.
-/
import Canon.Lemmas.BareCurves.Freezing.InjectivePath
import Canon.Lemmas.FloerAnalysis.CR.SemiFredholm
import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-!
# A path of linear functions

Let `y - k` be an injective linear map, and let `y` be injective on the kernel of `m`.  Then there
is a path of linear functions of `k` and `m`, from `k` to a function of `m`, such that the
difference with `y` is injective all the time.

## Main result

* `BareCurves.exists_linearPath`
-/

open Function Set
open ContinuousLinearMap (fst snd inl inr precomp)

noncomputable section

namespace BareCurves

variable {V P Q : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup P]
  [NormedSpace ℝ P] [FiniteDimensional ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- The functionals that are functions of `m`. -/
private def functionals (m : V →L[ℝ] Q) : Submodule ℝ (V →L[ℝ] ℝ) :=
  LinearMap.range (precomp (σ := .id ℝ) ℝ m).toLinearMap

/-- The functions of `m` are the operators whose functionals are functions of `m`. -/
private theorem mem_finiteRank_functionals (m : V →L[ℝ] Q) {K : V →L[ℝ] P} :
    K ∈ finiteRank (functionals m) (⊤ : Submodule ℝ P) ↔
      ∃ c : Q →L[ℝ] P, c.comp m = K := by
  refine ⟨fun h => ?_, ?_⟩
  · refine (Submodule.span_le (p := LinearMap.range (precomp P m).toLinearMap)).2 ?_ h
    rintro _ ⟨_, ⟨b, rfl⟩, v, -, rfl⟩
    exact ⟨b.smulRight v, rfl⟩
  · rintro ⟨c, rfl⟩
    let b := Module.finBasis ℝ P
    have h : c.comp m =
        ∑ i, ((b.coord i).toContinuousLinearMap.comp (c.comp m)).smulRight (b i) := by
      ext a
      simp [b.sum_repr]
    rw [h]
    exact Submodule.sum_mem _ fun i _ => smulRight_mem_finiteRank (Q := functionals m)
      ⟨(b.coord i).toContinuousLinearMap.comp c, rfl⟩ trivial

/-- **A path of linear functions** of `k` and `m`, from `k` to a function of `m`, such that the
difference with `y` is injective all the time. -/
theorem exists_linearPath [FiniteDimensional ℝ V] (hVP : Module.finrank ℝ V = Module.finrank ℝ P)
    {y k : V →L[ℝ] P} {m : V →L[ℝ] Q} (h0 : Injective (y - k)) (hm : m ≠ 0)
    (h1 : ∀ a, m a = 0 → y a = 0 → a = 0) :
    ∃ B : ℝ → (P →L[ℝ] P) × (Q →L[ℝ] P), Continuous B ∧ B 0 = (.id ℝ P, 0) ∧ (B 1).1 = 0 ∧
      ∀ t, Injective (y - (B t).1.comp k - (B t).2.comp m) := by
  have := FiniteDimensional.complete ℝ V
  have := FiniteDimensional.complete ℝ P
  obtain ⟨K, hK, hT⟩ :
      ∃ K ∈ finiteRank (functionals m) (⊤ : Submodule ℝ P), Bijective (y + K) := by
    refine exists_bijective_add (FloerAnalysis.isFredholm_of_semiFredholm inferInstance
      (Submodule.closed_of_finiteDimensional _) inferInstance) ?_ (fun a ha h => h1 a ?_ ha)
        fun l hl _ => ContinuousLinearMap.ext fun v => hl v trivial
    · rw [LinearMap.index_eq_of_finiteDimensional, hVP, sub_self]
    · by_contra h2
      obtain ⟨b, hb⟩ := SeparatingDual.exists_eq_one (R := ℝ) h2
      exact one_ne_zero (hb.symm.trans (h _ ⟨b, rfl⟩))
  obtain ⟨q, hq, e, hqe⟩ : ∃ q ∈ functionals m, ∃ e, q e = 1 := by
    obtain ⟨e, he⟩ := DFunLike.ne_iff.1 hm
    obtain ⟨b, hb⟩ := SeparatingDual.exists_eq_one (R := ℝ) he
    exact ⟨_, ⟨b, rfl⟩, e, hb⟩
  let n := k.prod m
  have hmn : functionals m ≤ functionals n := by
    rintro _ ⟨b, rfl⟩
    exact ⟨b.comp (snd ℝ P Q), rfl⟩
  let S : Set (P × Q →L[ℝ] P) := {C | Injective (y - C.comp n)}
  have hS {C C' : P × Q →L[ℝ] P} (hC : C ∈ S) (h : C.comp n = C'.comp n) : JoinedIn S C C' := by
    refine .of_segment_subset ?_
    rintro _ ⟨a, b, -, -, hab, rfl⟩
    show Injective (y - (a • C + b • C').comp n)
    rwa [ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp, ContinuousLinearMap.smul_comp,
      ← h, ← add_smul, hab, one_smul]
  let Φ : (P × Q →L[ℝ] P) →ₗ[ℝ] V →L[ℝ] P := (precomp P n).toLinearMap
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : (V →L[ℝ] P) →ₗ[ℝ] P × Q →L[ℝ] P, ∀ C : P × Q →L[ℝ] P,
      (Ψ (C.comp n)).comp n = C.comp n := by
    obtain ⟨g, hg⟩ := Φ.rangeRestrict.exists_rightInverse_of_surjective Φ.range_rangeRestrict
    obtain ⟨Ψ, hΨ⟩ := g.exists_extend
    refine ⟨Ψ, fun C => ?_⟩
    have h2 := congrArg Subtype.val (LinearMap.congr_fun hg ⟨_, C, rfl⟩)
    rw [← hΨ] at h2
    exact h2
  obtain ⟨c₀, rfl⟩ := (mem_finiteRank_functionals m).1 hK
  obtain ⟨c, hc⟩ : ∃ c : Q →L[ℝ] P, JoinedIn S (fst ℝ P Q) (c.comp (snd ℝ P Q)) := by
    obtain ⟨𝒦, h2, -, h3⟩ := exists_joinedIn_or (K := -k - c₀.comp m) hT
      (fun l hl _ => ContinuousLinearMap.ext fun v => hl v trivial)
      ((mem_finiteRank_functionals n).2 ⟨-fst ℝ P Q - c₀.comp (snd ℝ P Q), rfl⟩) (by
        convert h0 using 2
        abel) (hmn hq) (V₁ := ⊤) (e := e) trivial hqe
    have key {L : V →L[ℝ] P} (hL : L ∈ finiteRank (functionals m)
        (⊤ : Submodule ℝ P)) (h : JoinedIn {K' | K' ∈ 𝒦 ∧ Injective (y + c₀.comp m + K')}
        (-k - c₀.comp m) L) : ∃ c : Q →L[ℝ] P, JoinedIn S (fst ℝ P Q) (c.comp (snd ℝ P Q)) := by
      obtain ⟨c, rfl⟩ := (mem_finiteRank_functionals m).1 hL
      let G (K' : V →L[ℝ] P) : P × Q →L[ℝ] P := Ψ (-(c₀.comp m + K'))
      have hG (C : P × Q →L[ℝ] P) (a : V) : G (C.comp n) (n a) = -(c₀ (m a) + C (n a)) := by
        have h5 : -(c₀.comp m + C.comp n) = (-(c₀.comp (snd ℝ P Q) + C)).comp n :=
          ContinuousLinearMap.ext fun _ => rfl
        have h6 := hΨ (-(c₀.comp (snd ℝ P Q) + C))
        rw [← h5] at h6
        exact DFunLike.congr_fun h6 a
      have h4 : JoinedIn S (G (-k - c₀.comp m)) (G (c.comp m)) := by
        refine (h.map (f := G) ?_).mono ?_
        · exact (LinearMap.continuous_of_finiteDimensional Ψ).comp (by fun_prop)
        · rintro _ ⟨K', hK', rfl⟩
          obtain ⟨C, rfl⟩ := (mem_finiteRank_functionals n).1 (h2 hK'.1)
          show Injective (y - (G (C.comp n)).comp n)
          convert hK'.2 using 2
          ext a
          show y a - G (C.comp n) (n a) = y a + c₀ (m a) + C (n a)
          rw [hG]
          abel
      refine ⟨-(c₀ + c), .trans (y := G (-k - c₀.comp m)) (hS h0 ?_)
        (h4.trans (hS h4.target_mem ?_))⟩
      · ext a
        refine Eq.trans ?_ (hG (-fst ℝ P Q - c₀.comp (snd ℝ P Q)) a).symm
        show k a = -(c₀ (m a) + (-k a - c₀ (m a)))
        abel
      · exact ContinuousLinearMap.ext fun a => hG (c.comp (snd ℝ P Q)) a
    exact h3.elim (key (zero_mem _))
      (key (Submodule.smul_mem _ _ (smulRight_mem_finiteRank hq trivial)))
  let γ := hc.somePath
  refine ⟨fun t => ((γ.extend t).comp (inl ℝ P Q), (γ.extend t).comp (inr ℝ P Q)), ?_, ?_, ?_,
    fun t => ?_⟩
  · exact (γ.continuous_extend.clm_comp continuous_const).prodMk
      (γ.continuous_extend.clm_comp continuous_const)
  · simp
  · ext
    simp
  · have h2 : Injective (y - (γ.extend t).comp n) := hc.somePath_mem (projIcc 0 1 zero_le_one t)
    convert h2 using 2
    ext a
    show y a - γ.extend t (k a, 0) - γ.extend t (0, m a) = y a - γ.extend t (k a, m a)
    rw [sub_sub, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

end BareCurves
