/-
Sewing from finitely many points over one value.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.LocalTransitive
import Canon.Goldman.Ergodicity.Proofs.Compact.SubmersionNull
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Sewing from several points over one value

Let motions act on charts at finitely many points over one value `μ₀` of a map and move its
values: a family `F j` gives the new value from the parameters of the fibres and the old value.
If they keep a set `Φ` of values up to null sets and their velocities span the values, then the
translations of the parameters and these motions act transitively near the base point, so `Φ` is
null or conull near `μ₀`.  The parameters of the fibres come from straightening submersions at the
points, so motions of spaces mapped submersively to the values will do.

## Main results

* `Goldman.CompactErgodicity.Orbit.exists_nhds_null_or_conull_of_sections`
* `Goldman.CompactErgodicity.Orbit.exists_nhds_null_or_conull_of_submersions`
* `Goldman.CompactErgodicity.Orbit.exists_nhds_null_or_conull_of_slice_rates`
-/

open MeasureTheory Set Filter Function Module
open scoped Topology

noncomputable section

namespace Goldman.CompactErgodicity.Orbit

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [MeasurableSpace U] [BorelSpace U] {ρ : Measure U} [ρ.IsAddHaarMeasure]
  {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [MeasurableSpace K] [BorelSpace K] {lam : Measure K} [lam.IsAddHaarMeasure]

/-- **Sewing from several points.** Let families of values, starting at the old value, keep the
set `Φ` up to null sets of parameters and values at small times, and let their velocities at the
base point span the values.  Then `Φ` is null or conull near the base value. -/
theorem exists_nhds_null_or_conull_of_sections {n : ℕ} {Φ : Set K} (hΦ : MeasurableSet Φ)
    {u₀ : U} {μ₀ : K} {F : Fin n → ℝ × U × K → K}
    (hF : ∀ j, ContDiffAt ℝ 1 (F j) (0, u₀, μ₀))
    (h0 : ∀ j, ∀ᶠ z in 𝓝 (u₀, μ₀), F j (0, z) = z.2)
    (hnull : ∀ j, ∃ N ∈ 𝓝 (u₀, μ₀), ∀ᶠ t in 𝓝 (0 : ℝ),
      (ρ.prod lam) {z ∈ N | ¬(F j (t, z) ∈ Φ ↔ z.2 ∈ Φ)} = 0)
    (hspan : Submodule.span ℝ (range fun j => fderiv ℝ (F j) (0, u₀, μ₀) (1, 0)) = ⊤) :
    ∃ W ∈ 𝓝 μ₀, lam (W ∩ Φ) = 0 ∨ lam (W \ Φ) = 0 := by
  let b := Module.finBasis ℝ U
  let H : Fin (finrank ℝ U + n) → ℝ × U × K → U × K := Fin.append
    (fun i z => (z.2.1 + z.1 • b i, z.2.2)) fun j z => (z.2.1, F j z)
  have hA : MeasurableSet (Prod.snd ⁻¹' Φ : Set (U × K)) := measurable_snd hΦ
  have hH : ∀ i, ContDiffAt ℝ 1 (H i) (0, u₀, μ₀) := fun i => by
    induction i using Fin.addCases with
    | left i =>
      simp only [H, Fin.append_left]
      exact ((contDiffAt_snd.fst).add (contDiffAt_fst.smul contDiffAt_const)).prodMk
        contDiffAt_snd.snd
    | right j =>
      simp only [H, Fin.append_right]
      exact contDiffAt_snd.fst.prodMk (hF j)
  have hH0 : ∀ i, ∀ᶠ z in 𝓝 (u₀, μ₀), H i (0, z) = z := fun i => by
    induction i using Fin.addCases with
    | left i => simp [H]
    | right j =>
      filter_upwards [h0 j] with z hz
      simp [H, hz]
  -- translations and motions span
  have hHs : Submodule.span ℝ (range fun i => fderiv ℝ (H i) (0, u₀, μ₀) (1, 0)) = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    set S := Submodule.span ℝ (range fun i => fderiv ℝ (H i) (0, u₀, μ₀) (1, 0))
    have hl : ∀ i, ((b i, (0 : K)) : U × K) ∈ S := fun i => Submodule.subset_span ⟨i.castAdd n, by
      have h : HasFDerivAt (fun z : ℝ × U × K => (z.2.1 + z.1 • b i, z.2.2))
          ((((ContinuousLinearMap.fst ℝ U K).comp (ContinuousLinearMap.snd ℝ ℝ (U × K))) +
            (ContinuousLinearMap.fst ℝ ℝ (U × K)).smulRight (b i)).prod
            ((ContinuousLinearMap.snd ℝ U K).comp (ContinuousLinearMap.snd ℝ ℝ (U × K))))
          (0, u₀, μ₀) :=
        (hasFDerivAt_snd.fst.add (hasFDerivAt_fst.smul_const (b i))).prodMk hasFDerivAt_snd.snd
      simp only [H, Fin.append_left, h.fderiv]
      simp⟩
    have hr : ∀ j, (((0 : U), fderiv ℝ (F j) (0, u₀, μ₀) (1, 0)) : U × K) ∈ S := fun j =>
      Submodule.subset_span ⟨j.natAdd (finrank ℝ U), by
        have h : HasFDerivAt (fun z : ℝ × U × K => (z.2.1, F j z))
            (((ContinuousLinearMap.fst ℝ U K).comp (ContinuousLinearMap.snd ℝ ℝ (U × K))).prod
              (fderiv ℝ (F j) (0, u₀, μ₀))) (0, u₀, μ₀) :=
          hasFDerivAt_snd.fst.prodMk ((hF j).differentiableAt one_ne_zero).hasFDerivAt
        simp only [H, Fin.append_right, h.fderiv]
        simp⟩
    have h1 : Submodule.map (LinearMap.inl ℝ U K) ⊤ ≤ S := by
      rw [← b.span_eq, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact hl i
    have h2 : Submodule.map (LinearMap.inr ℝ U K) ⊤ ≤ S := by
      rw [← hspan, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      exact hr j
    simpa using S.add_mem (h1 (Submodule.mem_map_of_mem (Submodule.mem_top (x := x.1))))
      (h2 (Submodule.mem_map_of_mem (Submodule.mem_top (x := x.2))))
  obtain ⟨W, hW, hWA⟩ := exists_nhds_null_or_conull_of_families (μ := ρ.prod lam)
    (p := (u₀, μ₀)) hA hH hH0 hHs fun i => by
      induction i using Fin.addCases with
      | left i => exact ⟨univ, univ_mem, .of_forall fun s => by simp [H]⟩
      | right j => simpa [H] using hnull j
  obtain ⟨U₀, K₀, hU₀, hK₀, hUK⟩ : ∃ (U₀ : Set U) (K₀ : Set K),
      U₀ ∈ 𝓝 u₀ ∧ K₀ ∈ 𝓝 μ₀ ∧ U₀ ×ˢ K₀ ⊆ W := by
    rw [nhds_prod_eq, mem_prod_iff] at hW
    obtain ⟨U₀, hU₀, K₀, hK₀, h⟩ := hW
    exact ⟨U₀, K₀, hU₀, hK₀, h⟩
  refine ⟨K₀, hK₀, hWA.imp (fun h => ?_) fun h => ?_⟩ <;>
    refine (mul_eq_zero.1 ?_).resolve_left (Measure.measure_pos_of_mem_nhds ρ hU₀).ne' <;>
    rw [← Measure.prod_prod] <;> refine measure_mono_null ?_ h <;>
    exact fun z hz => ⟨hUK ⟨hz.1, hz.2.1⟩, hz.2.2⟩

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] {μX : Measure X} [μX.IsAddHaarMeasure]

/-- A differentiable map between spaces of the same dimension takes null sets to null sets. -/
theorem measure_image_eq_zero_of_finrank_eq {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] {ν : Measure Y}
    [ν.IsAddHaarMeasure] (h : finrank ℝ X = finrank ℝ Y) {f : X → Y} {s : Set X}
    (hf : DifferentiableOn ℝ f s) (hs : μX s = 0) : ν (f '' s) = 0 := by
  let e : Y ≃L[ℝ] X := ContinuousLinearEquiv.ofFinrankEq h.symm
  have himg : μX (e '' (f '' s)) = 0 := by
    rw [← image_comp]
    exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μX
      (e.differentiable.comp_differentiableOn hf) hs
  have hmap := e.toHomeomorph.toMeasurableEquiv.map_apply (μ := ν) (e '' (f '' s))
  rw [show ⇑e.toHomeomorph.toMeasurableEquiv = e from rfl, preimage_image_eq _ e.injective,
    Measure.isAddLeftInvariant_eq_smul (ν.map e) μX, Measure.smul_apply, himg, smul_zero] at hmap
  exact hmap.symm

/-- **Sewing from submersions.** Let finitely many points `p j` lie over `μ₀` under submersions
`m j`, let a set near each point agree almost everywhere with the preimage of `Φ`, and let motions
keep these sets up to null sets.  If the images of their velocities span the values, then `Φ` is
null or conull near `μ₀`. -/
theorem exists_nhds_null_or_conull_of_submersions {n : ℕ} {Φ : Set K} (hΦ : MeasurableSet Φ)
    {μ₀ : K} {m : Fin n → X → K} {p : Fin n → X} (hm : ∀ j, ContDiffAt ℝ 1 (m j) (p j))
    (hmp : ∀ j, m j (p j) = μ₀) (hsub : ∀ j, Surjective (fderiv ℝ (m j) (p j)))
    {A : Fin n → Set X} (hA : ∀ j, ∃ N ∈ 𝓝 (p j), μX {x ∈ N | ¬(x ∈ A j ↔ m j x ∈ Φ)} = 0)
    {s : Fin n → ℝ × X → X} (hs : ∀ j, ContDiffAt ℝ 1 (s j) (0, p j))
    (hs0 : ∀ j, ∀ᶠ x in 𝓝 (p j), s j (0, x) = x)
    (hnull : ∀ j, ∃ N ∈ 𝓝 (p j), ∀ᶠ t in 𝓝 (0 : ℝ),
      μX {x ∈ N | ¬(s j (t, x) ∈ A j ↔ x ∈ A j)} = 0)
    (hspan : Submodule.span ℝ
      (range fun j => fderiv ℝ (m j) (p j) (fderiv ℝ (s j) (0, p j) (1, 0))) = ⊤) :
    ∃ W ∈ 𝓝 μ₀, lam (W ∩ Φ) = 0 ∨ lam (W \ Φ) = 0 := by
  -- straighten the submersions, with parameters of the fibres
  obtain ⟨d, hd⟩ : ∃ d, d = finrank ℝ X - finrank ℝ K := ⟨_, rfl⟩
  have hker : ∀ j, ∃ Q : X →L[ℝ] EuclideanSpace ℝ (Fin d),
      Bijective (Q.prod (fderiv ℝ (m j) (p j))) := by
    intro j
    set D := (fderiv ℝ (m j) (p j)).toLinearMap
    have hr : LinearMap.range D = ⊤ := LinearMap.range_eq_top.2 (hsub j)
    have hrk := D.finrank_range_add_finrank_ker
    rw [hr, finrank_top] at hrk
    obtain ⟨P, hP⟩ := (LinearMap.ker D).subtype.exists_leftInverse_of_injective
      (Submodule.ker_subtype _)
    let e : LinearMap.ker D ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) := LinearEquiv.ofFinrankEq _ _ (by
      simp only [finrank_euclideanSpace_fin]
      omega)
    refine ⟨(e.toLinearMap ∘ₗ P).toContinuousLinearMap, ?_⟩
    have hinj : Injective ((e.toLinearMap ∘ₗ P).prod D) := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨h1, h2⟩ : e (P x) = 0 ∧ D x = 0 := Prod.mk.inj hx
      have h3 : P x = (⟨x, LinearMap.mem_ker.2 h2⟩ : LinearMap.ker D) :=
        LinearMap.congr_fun hP ⟨x, LinearMap.mem_ker.2 h2⟩
      rw [LinearEquiv.map_eq_zero_iff, h3] at h1
      exact congrArg Subtype.val h1
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [finrank_prod, finrank_euclideanSpace_fin]; omega)).1 hinj⟩
  choose Q hQ using hker
  let L := fun j => (LinearEquiv.ofBijective _ (hQ j)).toContinuousLinearEquiv
  let Ψ : Fin n → X → EuclideanSpace ℝ (Fin d) × K := fun j x => (Q j x, m j x)
  have hΨ : ∀ j, ContDiffAt ℝ 1 (Ψ j) (p j) := fun j => (Q j).contDiff.contDiffAt.prodMk (hm j)
  have hΨd : ∀ j, HasFDerivAt (Ψ j) (L j : X →L[ℝ] EuclideanSpace ℝ (Fin d) × K) (p j) := fun j =>
    ((Q j).hasFDerivAt.prodMk ((hm j).differentiableAt one_ne_zero).hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun _ => rfl)
  set G := fun j => (hΨ j).localInverse (hΨd j) one_ne_zero
  have hGp : ∀ j, G j (Q j (p j), μ₀) = p j := fun j => by
    rw [← hmp j]
    exact (hΨ j).localInverse_apply_image (hΨd j) one_ne_zero
  have hG : ∀ j, ContDiffAt ℝ 1 (G j) (Q j (p j), μ₀) := fun j => by
    rw [← hmp j]
    exact (hΨ j).to_localInverse (hΨd j) one_ne_zero
  have hGright : ∀ j, ∀ᶠ y in 𝓝 (Q j (p j), μ₀), Ψ j (G j y) = y := fun j => by
    rw [← hmp j]
    exact ((hΨ j).hasStrictFDerivAt' (hΨd j) one_ne_zero).eventually_right_inverse
  let u₀ : Fin n → EuclideanSpace ℝ (Fin d) := fun j => Q j (p j)
  let π : ∀ _ : Fin n, (Fin n → EuclideanSpace ℝ (Fin d)) × K →L[ℝ] EuclideanSpace ℝ (Fin d) × K :=
    fun j =>
    ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℝ _ K)).prod
      (ContinuousLinearMap.snd ℝ _ K)
  let F : Fin n → ℝ × (Fin n → EuclideanSpace ℝ (Fin d)) × K → K :=
    fun j z => m j (s j (z.1, G j (π j z.2)))
  have hπ : ∀ j, π j (u₀, μ₀) = (Q j (p j), μ₀) := fun j => rfl
  have hGπ : ∀ j, ContDiffAt ℝ 1 (fun z => G j (π j z)) (u₀, μ₀) := fun j =>
    ContDiffAt.comp _ (g := G j) (by rw [hπ]; exact hG j) (π j).contDiff.contDiffAt
  have hin : ∀ j, ContDiffAt ℝ 1
      (fun z : ℝ × (Fin n → EuclideanSpace ℝ (Fin d)) × K => (z.1, G j (π j z.2)))
      (0, u₀, μ₀) := fun j =>
    contDiffAt_fst.prodMk (ContDiffAt.comp _ (g := fun z => G j (π j z))
      (f := fun z : ℝ × (Fin n → EuclideanSpace ℝ (Fin d)) × K => z.2) (hGπ j) contDiffAt_snd)
  have hout : ∀ j, ContDiffAt ℝ 1 (fun w => m j (s j w)) (0, p j) := fun j =>
    ContDiffAt.comp _ (g := m j) (by rw [(hs0 j).self_of_nhds]; exact hm j) (hs j)
  refine exists_nhds_null_or_conull_of_sections
    (ρ := (Measure.addHaar : Measure (Fin n → EuclideanSpace ℝ (Fin d)))) hΦ (u₀ := u₀) (F := F)
    (fun j => ?_)
    (fun j => ?_) (fun j => ?_) ?_
  · exact ContDiffAt.comp _ (g := fun w => m j (s j w)) (by simpa [hπ, hGp] using hout j) (hin j)
  · have h1 : Tendsto (π j) (𝓝 (u₀, μ₀)) (𝓝 (Q j (p j), μ₀)) :=
      hπ j ▸ (π j).continuous.tendsto _
    have h2 : Tendsto (fun z => G j (π j z)) (𝓝 (u₀, μ₀)) (𝓝 (p j)) := by
      have := (hGπ j).continuousAt.tendsto
      rwa [hπ, hGp] at this
    filter_upwards [h1.eventually (hGright j), h2.eventually (hs0 j)] with z hz hz0
    show m j (s j (0, G j (π j z))) = z.2
    rw [hz0]
    exact congrArg Prod.snd hz
  · obtain ⟨N₁, hN₁, hA₁⟩ := hA j
    obtain ⟨N₂, hN₂, hn₂⟩ := hnull j
    obtain ⟨N₃, hN₃, hn₃⟩ :=
      exists_nhds_eventually_measure_preimage_eq_zero (μ := μX) (hs j) (hs0 j)
    obtain ⟨N₄, hN₄, hN₄o, hp₄⟩ := eventually_nhds_iff.1 (((hGright j).and
      ((((hΨ j).eventually (by simp)).mono fun x hx => hx.differentiableAt one_ne_zero)
        |> (show Tendsto (G j) (𝓝 (Q j (p j), μ₀)) (𝓝 (p j)) from
          by simpa [hGp] using (hG j).continuousAt.tendsto).eventually)))
    have hs' : ∀ᶠ w in 𝓝 ((0 : ℝ), p j), s j w ∈ N₁ :=
      (hs j).continuousAt.eventually
        (show ∀ᶠ y in 𝓝 (s j (0, p j)), y ∈ N₁ from (hs0 j).self_of_nhds.symm ▸ hN₁)
    obtain ⟨pt, ht, px, hx, hall⟩ := eventually_prod_iff.1 (nhds_prod_eq (X := ℝ) (Y := X) ▸ hs')
    have h2 : Tendsto (fun z => G j (π j z)) (𝓝 (u₀, μ₀)) (𝓝 (p j)) := by
      have := (hGπ j).continuousAt.tendsto
      rwa [hπ, hGp] at this
    refine ⟨{z | π j z ∈ N₄ ∧ G j (π j z) ∈ N₁ ∩ N₂ ∩ N₃ ∩ {x | px x}},
      ((π j).continuous.tendsto _ |>.eventually (hN₄o.mem_nhds (hπ j ▸ hp₄))).and
        (h2.eventually (inter_mem (inter_mem (inter_mem hN₁ hN₂) hN₃) hx)), ?_⟩
    filter_upwards [ht, hn₂, hn₃] with t htt hbad hpre
    -- the bad points of `X`
    set Z := {x ∈ N₁ | ¬(x ∈ A j ↔ m j x ∈ Φ)} ∪ ({x ∈ N₂ | ¬(s j (t, x) ∈ A j ↔ x ∈ A j)} ∪
      {x ∈ N₃ | s j (t, x) ∈ {y ∈ N₁ | ¬(y ∈ A j ↔ m j y ∈ Φ)}})
    have hZ : μX Z = 0 := measure_union_null hA₁ (measure_union_null hbad (hpre _ hA₁))
    have hZ' : ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod lam)
        (Ψ j '' (Z ∩ {x | DifferentiableAt ℝ (Ψ j) x})) = 0 :=
      measure_image_eq_zero_of_finrank_eq (L j).toLinearEquiv.finrank_eq
        (fun x hx => (hx.2 : DifferentiableAt ℝ (Ψ j) x).differentiableWithinAt)
        (measure_mono_null inter_subset_left hZ)
    refine measure_mono_null ?_ (measure_preimage_linearMap_eq_zero
      ((Measure.addHaar : Measure (Fin n → EuclideanSpace ℝ (Fin d))).prod lam)
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod lam)
      (L := π j)
      (fun y => ⟨(fun _ => y.1, y.2), rfl⟩) hZ')
    rintro z ⟨⟨hz₄, ⟨⟨⟨hz₁, hz₂⟩, hz₃⟩, hzx⟩⟩, hne⟩
    obtain ⟨hinv, hdiff⟩ := hN₄ _ hz₄
    refine ⟨G j (π j z), ⟨?_, hdiff⟩, hinv⟩
    have hmz : m j (G j (π j z)) = z.2 := congrArg Prod.snd hinv
    by_cases hiff : G j (π j z) ∈ A j ↔ m j (G j (π j z)) ∈ Φ
    · by_cases hiff' : s j (t, G j (π j z)) ∈ A j ↔ G j (π j z) ∈ A j
      · refine Or.inr (Or.inr ⟨hz₃, hall htt hzx, fun h => hne ?_⟩)
        show m j (s j (t, G j (π j z))) ∈ Φ ↔ _
        rw [← h, hiff', hiff, hmz]
      · exact Or.inr (Or.inl ⟨hz₂, hiff'⟩)
    · exact Or.inl ⟨hz₁, hiff⟩
  · rw [← hspan]
    congr 1
    refine congrArg range (funext fun j => ?_)
    have hsd := ((hs j).differentiableAt one_ne_zero)
    have hmd := ((hm j).differentiableAt one_ne_zero)
    have hGd := ((hGπ j).differentiableAt one_ne_zero)
    have hd : HasFDerivAt (F j) ((fderiv ℝ (m j) (p j)).comp ((fderiv ℝ (s j) (0, p j)).comp
        ((ContinuousLinearMap.fst ℝ ℝ _).prod ((fderiv ℝ (fun z => G j (π j z)) (u₀, μ₀)).comp
          (ContinuousLinearMap.snd ℝ ℝ _))))) (0, u₀, μ₀) :=
      HasFDerivAt.comp _ (g := m j)
        (by simpa [hπ, hGp, (hs0 j).self_of_nhds] using hmd.hasFDerivAt)
        (HasFDerivAt.comp _ (g := s j) (by simpa [hπ, hGp] using hsd.hasFDerivAt)
          (hasFDerivAt_fst.prodMk (HasFDerivAt.comp _ (g := fun z => G j (π j z))
            (f := fun z : ℝ × (Fin n → EuclideanSpace ℝ (Fin d)) × K => z.2) hGd.hasFDerivAt
            hasFDerivAt_snd)))
    rw [hd.fderiv]
    simp

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] in
/-- **Sewing in a box.** In a box over the values let a set agree almost everywhere with the
preimage of `Φ`, and let motions keep it up to null sets near the points of the slice over `μ₀`.
If no non-zero functional kills the rates of the values at all these points, then `Φ` is null or
conull near `μ₀`. -/
theorem exists_nhds_null_or_conull_of_slice_rates {κ : Type*} {Φ : Set K} (hΦ : MeasurableSet Φ)
    {O : Set (U × K)} (hO : IsOpen O) {A : Set (U × K)}
    (hA : (ρ.prod lam) {x ∈ O | ¬(x ∈ A ↔ x.2 ∈ Φ)} = 0) {μ₀ : K}
    {s : κ → ℝ × U × K → U × K}
    (hs : ∀ i u, (u, μ₀) ∈ O → ContDiffAt ℝ 1 (s i) (0, u, μ₀))
    (hs0 : ∀ i u, (u, μ₀) ∈ O → ∀ᶠ x in 𝓝 (u, μ₀), s i (0, x) = x)
    (hnull : ∀ i u, (u, μ₀) ∈ O → ∃ N ∈ 𝓝 (u, μ₀), ∀ᶠ t in 𝓝 (0 : ℝ),
      (ρ.prod lam) {x ∈ N | ¬(s i (t, x) ∈ A ↔ x ∈ A)} = 0)
    (hspan : ∀ f : K →ₗ[ℝ] ℝ, (∀ i u, (u, μ₀) ∈ O →
      f (fderiv ℝ (s i) (0, u, μ₀) (1, 0)).2 = 0) → f = 0) :
    ∃ W ∈ 𝓝 μ₀, lam (W ∩ Φ) = 0 ∨ lam (W \ Φ) = 0 := by
  let v : {q : κ × U // (q.2, μ₀) ∈ O} → K := fun q =>
    (fderiv ℝ (s q.1.1) (0, q.1.2, μ₀) (1, 0)).2
  have htop : Submodule.span ℝ (range v) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    exact hf (hspan f fun i u hu => hle (Submodule.subset_span ⟨⟨(i, u), hu⟩, rfl⟩))
  obtain ⟨T, hTsub, hspanT, hli⟩ := exists_linearIndependent ℝ (range v)
  have : Finite T := hli.setFinite.to_subtype
  obtain ⟨n, ⟨eT⟩⟩ := Finite.exists_equiv_fin T
  choose q hq using fun x : T => hTsub x.2
  let w : Fin n → {q : κ × U // (q.2, μ₀) ∈ O} := fun j => q (eT.symm j)
  refine exists_nhds_null_or_conull_of_submersions (μX := ρ.prod lam) hΦ
    (m := fun _ x => x.2) (p := fun j => ((w j).1.2, μ₀)) (A := fun _ => A)
    (s := fun j => s (w j).1.1) (fun j => contDiffAt_snd) (fun j => rfl) (fun j => ?_)
    (fun j => ⟨O, hO.mem_nhds (w j).2, hA⟩) (fun j => hs _ _ (w j).2) (fun j => hs0 _ _ (w j).2)
    (fun j => hnull _ _ (w j).2) ?_
  · rw [fderiv_snd]
    exact fun y => ⟨(0, y), rfl⟩
  · refine eq_top_iff.2 ((htop.symm.trans hspanT.symm).le.trans (Submodule.span_le.2 ?_))
    intro x hx
    refine Submodule.subset_span ⟨eT ⟨x, hx⟩, ?_⟩
    simp only [w, eT.symm_apply_apply, fderiv_snd]
    exact hq ⟨x, hx⟩

end Goldman.CompactErgodicity.Orbit
