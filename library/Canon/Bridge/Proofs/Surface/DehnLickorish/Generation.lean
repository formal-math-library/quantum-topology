/-
Humphries' twists generate the mapping class group.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.GenusOne
import Canon.Bridge.Proofs.Surface.DehnLickorish.Reduction
import Canon.Bridge.Proofs.Surface.DehnLickorish.Stabiliser
import Canon.Bridge.Proofs.Surface.DehnLickorish.StandardSystem
import Canon.Bridge.Proofs.Surface.DehnLickorish.SystemPushes
import Canon.Bridge.Proofs.Surface.DehnLickorish.Transversality

/-!
# Generation by the twists about the curves of a system

By induction on the genus, from the torus: the stabiliser of the first curve is reached by the
twists of the system, as they generate on the capped surface and push the new points.

## Main results

* `Surface.DehnLickorish.eq_top_of_system`: on a model surface;
* `Surface.DehnLickorish.closure_twists_eq_top`: on every closed oriented surface.
-/

noncomputable section

open Set Function Canon
open scoped Manifold ContDiff

namespace Surface.DehnLickorish

/-- A subgroup holding the positive twists about the curves of a transverse system is the whole
mapping class group. -/
theorem eq_top_of_system
    {g : ℕ} (hg : 1 ≤ g) {S : ClosedOrientedManifold 2} (hS : IsSurfaceOfType g 0 S.carrier)
    (H : Subgroup (MappingClassGroup S.orientation (∅ : Set S.carrier)))
    (c : ℕ → SimpleClosedCurve (𝓡 2) S.carrier)
    (hmeet : ∀ i ∈ humphriesIndices g, ∀ j ∈ humphriesIndices g, humphriesMeets i j →
      (c i).IsTransverse (c j) ∧ ((c i).range ∩ (c j).range).ncard = 1)
    (hdisj : ∀ i ∈ humphriesIndices g, ∀ j ∈ humphriesIndices g, i ≠ j → ¬ humphriesMeets i j →
      Disjoint (c i).range (c j).range)
    (hH : ∀ i ∈ humphriesIndices g, ∀ (e : ℝ × ℝ → S.carrier) (he : IsAnnularBand (𝓡 2) e),
      IsOrientationPreserving Skein.Torus.planeManifoldOrientation S.orientation e →
      range (fun x => e (x, 0)) = (c i).range → Band.twistClass S.orientation he 1 ∈ H) :
    H = ⊤ := by
  induction g, hg using Nat.le_induction generalizing S with
  | base =>
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
    have h1 : 1 ∈ humphriesIndices 1 := by simp [humphriesIndices]
    have h2 : 2 ∈ humphriesIndices 1 := by simp [humphriesIndices]
    obtain ⟨ht, hcard⟩ := hmeet 1 h1 2 h2 (by simp [humphriesMeets])
    obtain ⟨ea, hea, hca, hpa⟩ := (c 1).exists_band S.orientation Skein.Torus.planeOrientation
    obtain ⟨eb, heb, hcb, hpb⟩ := (c 2).exists_band S.orientation Skein.Torus.planeOrientation
    rw [eq_top_iff, ← MappingClassGroup.closure_twistClass_eq_top_of_genus_one hS ht hcard hea heb
      hca hcb, Subgroup.closure_le]
    rintro x (rfl | rfl)
    · exact hH 1 h1 ea hea hpa (congrArg range (funext hca))
    · exact hH 2 h2 eb heb hpb (congrArg range (funext hcb))
  | succ n hn ih =>
    have := hS.connectedSpace
    have h2g : 2 ≤ n + 1 := by omega
    have h1 : 1 ∈ humphriesIndices (n + 1) := by
      rw [humphriesIndices, if_pos h2g, Finset.mem_range]; omega
    have h2 : 2 ∈ humphriesIndices (n + 1) := by
      rw [humphriesIndices, if_pos h2g, Finset.mem_range]; omega
    obtain ⟨ht, hcard⟩ := hmeet 1 h1 2 h2 (.inl ⟨le_rfl, rfl⟩)
    have hconn := S.isConnected_compl_of_isTransverse ht hcard
    obtain ⟨C⟩ := (c 1).nonempty_cutAndCap
    obtain ⟨-, hS'⟩ := C.isSurfaceOfType_surface hS hconn
    have hall : ∀ i ∈ humphriesIndices (n + 1), ∀ (e : ℝ × ℝ → S.carrier)
        (he : IsAnnularBand (𝓡 2) e), range (fun x => e (x, 0)) = (c i).range →
          Band.twistClass S.orientation he 1 ∈ H :=
      fun i hi e he hr => Transitivity.twistClass_mem_of_positive H (hH i hi) he hr
    obtain ⟨r, v, hr, hv, hrv⟩ := Transitivity.exists_reversing H ht hcard fun e he _ h =>
      h.elim (hall 1 h1 e he) (hall 2 h2 e he)
    obtain ⟨q, y, hqy, hy⟩ := exists_pushes_eq_top h2g hS hmeet hdisj
      (fun i hi _ => hH i hi) hconn C
    refine Transitivity.eq_top_of_system H h2g hmeet hdisj hH (fun f u hu hfu => ?_) hr hv hrv
    exact mk_mem_of_apply_eq_strictMono h2g hS hconn (hall 1 h1) hr hv hrv
      (exists_mem_mk_capHom_eq H c h2g hmeet hdisj hH C fun d hdm hdd K hK =>
        ih hS' K d hdm hdd hK) hqy hy hu hfu

/-- The Dehn twists about the curves of a Humphries system generate the mapping class group. -/
theorem closure_twists_eq_top
    {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] [T2Space S] {g : ℕ} (Sg : ClosedOriented S g) (hg : 1 ≤ g)
    {c : ℕ → Set S} {τ : ℕ → Mod Sg.orientation (∅ : Set S)} (hc : IsHumphriesSystem g c)
    (hτ : ∀ i ∈ humphriesIndices g, IsDehnTwist Sg.orientation ∅ (c i) (τ i)) :
    Subgroup.closure (τ '' (humphriesIndices g : Set ℕ)) = ⊤ := by
  obtain ⟨T, Φ, hΦ, hT⟩ := Sg.exists_model_other
  obtain ⟨e, he, hpos, hcore, hsys, hback⟩ := exists_model_bands hΦ hc hτ
  refine hback fun H hH => ?_
  classical
  have h1 : 1 ∈ humphriesIndices g := by
    unfold humphriesIndices; split <;> simp <;> omega
  let γ : ℕ → SimpleClosedCurve (𝓡 2) T.carrier := fun i =>
    if hi : i ∈ humphriesIndices g then (he ⟨i, hi⟩).parallel 0 else (he ⟨1, h1⟩).parallel 0
  have hγ : ∀ i, i ∈ humphriesIndices g → (γ i).range = Φ '' c i := fun i hi => by
    rw [show γ i = (he ⟨i, hi⟩).parallel 0 from dif_pos hi]
    exact hcore ⟨i, hi⟩
  have hγsys : IsHumphriesSystem g fun i => (γ i).range :=
    ⟨fun i hi => by simpa only [hγ i hi] using hsys.isNonseparatingCurve i hi,
      fun i hi j hj h => by simpa only [hγ i hi, hγ j hj] using hsys.crossOnce i hi j hj h,
      fun i hi j hj hne h => by
        simpa only [hγ i hi, hγ j hj] using hsys.disjoint i hi j hj hne h⟩
  obtain ⟨c', hmeet, hdisj, -, hcls⟩ := hγsys.exists_isTransverse
  refine eq_top_of_system hg hT H c' hmeet hdisj fun i hi b hb hp hr => ?_
  rw [← hcls i hi (e ⟨i, hi⟩) b (he ⟨i, hi⟩) hb (hpos ⟨i, hi⟩) hp
    ((hcore ⟨i, hi⟩).trans (hγ i hi).symm) hr]
  exact hH ⟨i, hi⟩

end Surface.DehnLickorish
