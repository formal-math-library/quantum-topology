/-
The currents of index one are finite in number, for regular structures.
-/
import Canon.FloerApplications.TaubesIsomorphism.Homology
import Canon.Lemmas.EmbeddedContact.Nearby.ConstantSequence
import Canon.Lemmas.EmbeddedContact.Nearby.CurrentLimit
import Canon.Lemmas.EmbeddedContact.Nearby.Cylinders
import Canon.Lemmas.EmbeddedContact.Regular.Basic
import Canon.Lemmas.EmbeddedContact.Regular.Isolated
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Action

/-!
# Finite counts for regular structures

For a regular structure there are finitely many currents of index one between two admissible orbit
sets, up to translation: a sequence of such currents has a subsequence that tends to a current of
index one, and these are isolated.

## Main result

* `EmbeddedContact.IsRegularStructure.hasFiniteCounts`
-/

open Filter Manifold3 Set Topology FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

/-- A current and its translates have the same translates. -/
theorem range_translate_translate {M : Type*} (s : ℝ) (𝒟 : Set (ℝ × M) →₀ ℕ) :
    (range fun c : ℝ => translate c (translate s 𝒟)) = range fun c : ℝ => translate c 𝒟 := by
  have h (c : ℝ) : translate c (translate s 𝒟) = translate (s + c) 𝒟 := by
    rw [translate, translate, translate, ← Finsupp.mapDomain_comp]
    refine congrArg (Finsupp.mapDomain · 𝒟) (funext fun S => ?_)
    simp only [Function.comp_apply, image_image, add_assoc]
  simp_rw [h]
  exact (Equiv.addLeft s).surjective.range_comp fun c => translate c 𝒟

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}

/-- **Finite counts**: for a regular structure on a manifold in the lowest universe there are
finitely many counted currents between two orbit sets, up to translation. -/
theorem IsRegularStructure.hasFiniteCounts (h : IsRegularStructure α J)
    (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) : HasFiniteCounts α J Γ := by
  have hJ := h.isCompatibleStructure
  have hX := isTamedStructure_complexStructure hα hJ
  refine fun p => ⟨((finite_setOf_action_le hα hn (action α p.1)).preimage
    (f := fun m : Generator α Γ => m.1) Subtype.val_injective.injOn).subset ?_, fun m => ?_⟩
  · rintro m ⟨_, 𝒞, ⟨h𝒞, -⟩, rfl⟩
    exact ⟨m.2.1.1, ((isTamedCurrent_complexStructure hα hJ).2 h𝒞).action_le hα hX⟩
  by_contra hinf
  let P := Set.Infinite.natEmbedding _ hinf
  choose 𝒞 h𝒞 hP using fun n => (P n).2
  choose u hu using fun n => (h𝒞 n).1
  have hinj {i j : ℕ} {s t : ℝ} {𝒟 : Set (ℝ × M) →₀ ℕ} (hi : 𝒞 i = translate s 𝒟)
      (hj : 𝒞 j = translate t 𝒟) : i = j := by
    refine P.injective (Subtype.ext ?_)
    rw [← hP, ← hP]
    simp only [hi, hj, range_translate_translate]
  have hpm : p.1 ≠ m.1 := fun hpm => by
    have h1 (n) := ((isTamedCurrent_complexStructure hα hJ).2 (h𝒞 n).1).eq_cylinderCurrent hα hX
      (congrArg (action α) hpm.symm)
    have h2 := translate_translate_neg 0 (cylinderCurrent p.1)
    exact zero_ne_one (hinj ((h1 0).trans h2.symm) ((h1 1).trans h2.symm))
  obtain ⟨c, χ, a, 𝒟, hχ, -, -, h𝒟, hlim⟩ :=
    (isNearSequence_const hα hn hJ (action α p.1 + 1)).1.exists_isBrokenLimit hα hn hJ he h.one_le
      hpm (lt_add_one _) (𝒞 := 𝒞) (I := fun _ => 1) (fun _ => le_rfl) fun n => by
        obtain ⟨-, ψ, hψ, hψα, v, hv, hI⟩ := ((h𝒞 n).2 1).2 rfl
        exact ⟨ψ, v, hψ, hψα, fun k => ⟨(hv.isCurve k).isTamedCurve hα hJ, hv.image_eq k⟩,
          hv.exists_ends, hI⟩
  have hZ : (fun n => {x | currentWeight (𝒞 (χ n)) x ≠ 0}) = fun n => ⋃ k, (u (χ n) k).image :=
    funext fun n => Set.ext fun x => by
      simp [currentWeight_ne_zero_iff, (hu (χ n)).image_eq]
  rw [hZ] at hlim
  have h1 := h.eventually_eq_translate hα hn he p.2.1 m.2.1 (fun n => hu (χ n))
    (fun n => ((h𝒞 (χ n)).2 1).2 rfl) h𝒟 hlim
  obtain ⟨n, ⟨s, hs⟩, t, ht⟩ := (h1.and ((tendsto_add_atTop_nat 1).eventually h1)).exists
  exact (hχ n.lt_succ_self).ne (hinj hs ht)

end EmbeddedContact
