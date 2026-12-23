/-
Holomorphic currents of index at most one tend to a current of index one.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.Inequality
import Canon.Lemmas.EmbeddedContact.Index.Unique
import Canon.Lemmas.EmbeddedContact.IndexLimits.Additivity
import Canon.Lemmas.EmbeddedContact.Nearby.FamilyCurrents
import Canon.Lemmas.EmbeddedContact.Nearby.Subsequences
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Action
import Canon.Lemmas.EmbeddedContact.WeightedCurve.CurrentLimits
import Canon.Lemmas.EmbeddedContact.WeightedCurve.CylinderEnds

/-!
# Limits of currents of index at most one

Holomorphic currents for structures that tend to a symplectisation tend to a broken current.  The
index is additive, and each level has an index at least one.  So currents of index at most one with
different ends tend to one current of index one.

## Main results

* `EmbeddedContact.IsNearSequence.exists_isBrokenLimit`
-/

open Filter Manifold3 Set FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {L : ℝ}
  {α' : ℕ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X' : ℕ → M → ℝ × Space →L[ℝ] ℝ × Space} {p m : Set M →₀ ℕ}

/-- **Currents of index at most one** tend to a current of index one. In the end their index is one,
too. -/
theorem IsNearSequence.exists_isBrokenLimit (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (hJ : IsCompatibleStructure α J) (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hs : IsNearSequence o α J L α' X')
    (hreg : ∀ u : Parametrisation M, u.IsCurve α J → ¬ IsOrbitCylinder α u → ∀ n,
      HasCurveIndex α J u n → 1 ≤ n)
    (hpm : p ≠ m) (hpL : action α p < L) {𝒞 : ℕ → Set (ℝ × M) →₀ ℕ} {I : ℕ → ℤ} (hI : ∀ n, I n ≤ 1)
    (h : ∀ n, HasTamedIndex α J (α' n) (X' n) p m (𝒞 n) (I n)) :
    ∃ (c : ℕ → (ℂ → ℝ × M) → ℤ) (χ : ℕ → ℕ) (a : ℕ → ℝ) (𝒟 : Set (ℝ × M) →₀ ℕ), StrictMono χ ∧
      (∀ᶠ n in atTop, I (χ n) = 1) ∧ (∀ n, IsCurrentCount (α' n) (X' n) (𝒞 n) (c n)) ∧
      HasECHIndex α J p m 𝒟 1 ∧
      IsBrokenLimit α (complexStructure α J) (fun n => {x | currentWeight (𝒞 (χ n)) x ≠ 0}) (c ∘ χ)
        (k := 1) (fun n _ => a n) (fun _ => 𝒟) ![m, p] := by
  have hX := isTamedStructure_complexStructure hα hJ
  obtain ⟨ψ, hψ, hψα, hψC⟩ := exists_isFrameOn_reebOrbits hα hn
  -- the curves have ends for the form `α`, and an index in the frame `ψ`
  have hE (n) {w : ↥(𝒞 n).support → Parametrisation M}
      (hw : ∀ k, (w k).IsTamedCurve (α' n) (X' n) ∧ (w k).image = (k : Set (ℝ × M))) :
      HasFamilyEnds α w (fun k => 𝒞 n (k : Set (ℝ × M))) p m ∧
        HasFamilyIndex α J ψ w (fun k => 𝒞 n (k : Set (ℝ × M))) p m (I n) := by
    obtain ⟨ψ', v, -, -, hv, ⟨P, N, hPN, hp, hm⟩, hvI⟩ := h n
    choose φ hφ using fun k => (hv k).1.exists_isReparametrisation
      (hs.isTamedStructure n).toIsInvariantStructure (hw k).1 ((hv k).2.trans (hw k).2.symm)
    have hwI := hvI.of_isReparametrisation hφ fun k => (hw k).1.2.2.2.1
    have hwE : HasFamilyEnds α w (fun k => 𝒞 n (k : Set (ℝ × M))) p m := by
      obtain ⟨c, -, -, hc, -⟩ := id hwI
      exact ⟨P, N, fun k => ((hφ k).hasEnds (hPN k)).of_isFramedSurface hα (hs.isContactForm n)
        (hc k).1, hp, hm⟩
    exact ⟨hwE, hwI.of_isFrameOn hα hn hJ he hψ hψα hψC hwE⟩
  have hp : IsOrbitSet α p := by
    obtain ⟨-, v, -, -, hv, -⟩ := h 0
    obtain ⟨P, N, hPN, rfl, -⟩ := (hE 0 hv).1
    intro C hC
    obtain ⟨k, -, hC⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hC)
    exact (hPN k).isOrbitSet.1 C (Finsupp.support_smul hC)
  obtain ⟨c, χ, l, a, 𝒟, r, hc, hχ, rfl, rfl, hlim, -⟩ := IsTamedCurrent.exists_isBrokenLimit he hα
    hn hX hs.isContactForm hs.isTamedStructure hs.toTendstoStructure hs.isReebOrbit_iff hp hpL
    fun n => (h n).isTamedCurrent
  -- the indices of the levels
  choose v hv using fun i => (isTamedCurrent_complexStructure hα hJ).1 (hlim.isTamedCurrent i)
  choose I' hI' using fun i => exists_hasFamilyIndex hα hn hJ he hψ hψα hψC (hv i).isCurve
    (fun k => 𝒟 i (k : Set (ℝ × M))) (hv i).isOrbitSet.1 (hv i).isOrbitSet.2
  have hECH (i) : HasECHIndex α J (r i.succ) (r i.castSucc) (𝒟 i) (I' i) :=
    ⟨hJ, ψ, hψ, hψα, v i, hv i, hI' i⟩
  have h1 (i) : 1 ≤ I' i := by
    obtain ⟨h₁, h₂, -⟩ := (hECH i).nonneg_and_eq_one hα hn he hreg
    refine Int.add_one_le_iff.2 (h₁.lt_of_ne fun h₀ => (hlim.action_lt i).ne ?_)
    rw [(hlim.isTamedCurrent i).eq_of_forall_cylinder hα hX (h₂ h₀.symm)]
  choose w hw hwc using fun n => (hc n).exists_countsDiscs hα (hs.isContactForm n)
  have hsum : ∀ᶠ n in atTop, I (χ n) = ∑ i, I' i := (hlim.eventually_index_eq hα hn hJ he hv
    (u := fun n => w (χ n)) (d := fun n k => 𝒞 (χ n) (k : Set (ℝ × M)))
    (fun n k x hx => currentWeight_ne_zero_iff.2 ⟨k, k.2, (hw (χ n) k).2 ▸ hx⟩)
    (fun n => hwc (χ n)) (fun n k => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 k.2))
    (fun n => (hE (χ n) (hw (χ n))).1) hI').mono fun n hn' => hn' _ (hE (χ n) (hw (χ n))).2
  obtain ⟨n, hn'⟩ := hsum.exists
  have h2 : ∑ i, I' i ≤ 1 := hn'.ge.trans (hI (χ n))
  have h3 : l ≤ 1 := by
    have h4 := (Finset.sum_le_sum fun i _ => h1 i).trans h2
    simpa using h4
  interval_cases l
  · exact absurd rfl hpm
  · have h4 : I' 0 = 1 := (by simpa using h2 : I' 0 ≤ 1).antisymm (h1 0)
    have h5 : ![r 0, r (Fin.last 1)] = r := funext fun i => by fin_cases i <;> rfl
    have h6 : (fun n (_ : Fin 1) => a n 0) = a :=
      funext fun n => funext fun i => congrArg (a n) (Subsingleton.elim 0 i)
    have h7 : (fun _ : Fin 1 => 𝒟 0) = 𝒟 := funext fun i => congrArg 𝒟 (Subsingleton.elim 0 i)
    refine ⟨c, χ, fun n => a n 0, 𝒟 0, hχ, hsum.mono fun n h => h.trans (by simp [h4]), hc,
      h4 ▸ hECH 0, ?_⟩
    rwa [h5, h6, h7]

end EmbeddedContact
