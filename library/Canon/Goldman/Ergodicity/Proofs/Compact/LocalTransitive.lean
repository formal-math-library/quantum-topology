/-
Sets kept up to null sets by flows with spanning velocities are locally null or conull.
-/
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Local transitivity

Let finitely many families `F i (t, ·)` of maps of a finite-dimensional space, continuously
differentiable near `(0, p)` and the identity at `t = 0`, have velocities at `p` that span the
space, and let each map of the families keep a measurable set `A` up to null sets near `p`.  Their
composite `Ψ (t, ·)` keeps `A` up to null sets as well, and `(t, x) ↦ (Ψ (t, x), x)` covers a
square `W ×ˢ W` about `(p, p)`; so the product of `W ∩ A` and `W \ A` is null, and `A` is null or
conull on `W`.

## Main results

* `Goldman.CompactErgodicity.exists_nhds_null_or_conull_of_families`
* `Goldman.CompactErgodicity.measure_inter_eq_zero_or_sdiff_eq_zero_of_locally`: from local to
  global.
-/

open Set Filter MeasureTheory Function
open scoped Topology

noncomputable section

namespace Goldman.CompactErgodicity

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] in
/-- The derivative at `(0, p)` of a family that starts at the identity is the identity on the
second factor. -/
theorem fderiv_apply_zero_fst {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Ψ : P × X → X} {p : X} (hΨ : DifferentiableAt ℝ Ψ (0, p))
    (h0 : ∀ᶠ x in 𝓝 p, Ψ (0, x) = x) (w : X) : fderiv ℝ Ψ (0, p) (0, w) = w := by
  have h := (hΨ.hasFDerivAt.comp p (hasFDerivAt_prodMk_right (0 : P) p)).unique
    ((hasFDerivAt_id p).congr_of_eventuallyEq h0)
  simpa using DFunLike.congr_fun h w

/-- Near `p` the preimage of a null set under a member close to the identity of a family that
starts at the identity is null. -/
theorem exists_nhds_eventually_measure_preimage_eq_zero {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] {Ψ : P × X → X} {p : X}
    (hΨ : ContDiffAt ℝ 1 Ψ (0, p)) (h0 : ∀ᶠ x in 𝓝 p, Ψ (0, x) = x) :
    ∃ N ∈ 𝓝 p, ∀ᶠ t in 𝓝 (0 : P), ∀ Z, μ Z = 0 → μ {x ∈ N | Ψ (t, x) ∈ Z} = 0 := by
  have hd : DifferentiableAt ℝ Ψ (0, p) := hΨ.differentiableAt one_ne_zero
  have hp : Ψ (0, p) = p := h0.self_of_nhds
  set D : P × X →L[ℝ] P × X := (ContinuousLinearMap.fst ℝ P X).prod (fderiv ℝ Ψ (0, p))
  have hD : Injective D.toLinearMap := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨v, w⟩ h
    obtain ⟨rfl, hw⟩ : v = 0 ∧ fderiv ℝ Ψ (0, p) (v, w) = 0 := by simpa [D] using h
    rw [fderiv_apply_zero_fst hd h0] at hw
    simp [hw]
  let L := (LinearEquiv.ofInjectiveEndo D.toLinearMap hD).toContinuousLinearEquiv
  let Φ : P × X → P × X := fun z => (z.1, Ψ z)
  have hΦ : ContDiffAt ℝ 1 Φ (0, p) := contDiffAt_fst.prodMk hΨ
  have hΦd : HasFDerivAt Φ (L : P × X →L[ℝ] P × X) (0, p) :=
    (hasFDerivAt_fst.prodMk hd.hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
  set G := hΦ.localInverse hΦd one_ne_zero
  have hG : ∀ᶠ y in 𝓝 (Φ (0, p)), DifferentiableAt ℝ G y :=
    ((hΦ.to_localInverse hΦd one_ne_zero).eventually (by simp)).mono
      fun _ h => h.differentiableAt one_ne_zero
  have hev : ∀ᶠ z in 𝓝 ((0 : P), p), G (Φ z) = z ∧ DifferentiableAt ℝ G (Φ z) :=
    (hΦ.hasStrictFDerivAt' hΦd one_ne_zero).eventually_left_inverse.and
      (hΦ.continuousAt.eventually hG)
  obtain ⟨pt, ht, px, hx, hall⟩ := eventually_prod_iff.1 (nhds_prod_eq (X := P) (Y := X) ▸ hev)
  refine ⟨{x | px x}, hx, ht.mono fun t htt Z hZ => measure_mono_null ?_
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ
      (f := fun y => (G (t, y)).2) (s := Z ∩ {y | DifferentiableAt ℝ G (t, y)})
      (fun y hy => ?_) (measure_mono_null inter_subset_left hZ))⟩
  · rintro x ⟨hxN, hxZ⟩
    obtain ⟨hinv, hdiff⟩ := hall htt hxN
    exact ⟨Ψ (t, x), ⟨hxZ, hdiff⟩, congrArg Prod.snd hinv⟩
  · exact ((hy.2 : DifferentiableAt ℝ G (t, y)).comp y
      ((differentiableAt_const t).prodMk differentiableAt_id)).snd.differentiableWithinAt

/-- Composites of families that keep `A` up to null sets do so too, and their velocity is the
sum of the velocities. -/
theorem exists_composite_family {p : X} {A : Set X} :
    ∀ {n : ℕ} (F : Fin n → ℝ × X → X), (∀ i, ContDiffAt ℝ 1 (F i) (0, p)) →
      (∀ i, ∀ᶠ x in 𝓝 p, F i (0, x) = x) →
      (∀ i, ∃ N ∈ 𝓝 p, ∀ᶠ s in 𝓝 (0 : ℝ), μ {x ∈ N | ¬(F i (s, x) ∈ A ↔ x ∈ A)} = 0) →
      ∃ Ψ : (Fin n → ℝ) × X → X, ContDiffAt ℝ 1 Ψ (0, p) ∧ (∀ᶠ x in 𝓝 p, Ψ (0, x) = x) ∧
        (∀ v, fderiv ℝ Ψ (0, p) (v, 0) = ∑ i, v i • fderiv ℝ (F i) (0, p) (1, 0)) ∧
        ∃ N ∈ 𝓝 p, ∀ᶠ t in 𝓝 (0 : Fin n → ℝ), μ {x ∈ N | ¬(Ψ (t, x) ∈ A ↔ x ∈ A)} = 0 := by
  intro n
  induction n with
  | zero =>
    intro F _ _ _
    exact ⟨Prod.snd, contDiffAt_snd, .of_forall fun _ => rfl,
      fun v => by simp [fderiv_snd], univ, univ_mem, .of_forall fun t => by simp⟩
  | succ n ih =>
    intro F hF h0 hA
    obtain ⟨Ψ', hΨ', hΨ'0, hΨ'v, N', hN', hnull'⟩ :=
      ih (fun i => F i.succ) (fun i => hF _) (fun i => h0 _) fun i => hA _
    obtain ⟨Np, hNp, hpre⟩ := exists_nhds_eventually_measure_preimage_eq_zero (μ := μ) hΨ' hΨ'0
    obtain ⟨M, hM, hnull0⟩ := hA 0
    let τ : (Fin (n + 1) → ℝ) →L[ℝ] (Fin n → ℝ) :=
      ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ
    let ε : (Fin (n + 1) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
    let J : (Fin (n + 1) → ℝ) × X → ℝ × X := fun z => (ε z.1, Ψ' (τ z.1, z.2))
    have hp : Ψ' (0, p) = p := hΨ'0.self_of_nhds
    have hJ0 : J (0, p) = (0, p) := by simp [J, hp]
    have hτ : ContDiffAt ℝ 1
        (fun z : (Fin (n + 1) → ℝ) × X => (τ z.1, z.2)) (0, p) :=
      (τ.contDiff.contDiffAt.comp _ contDiffAt_fst).prodMk contDiffAt_snd
    have hΨ'' : ContDiffAt ℝ 1 (fun z : (Fin (n + 1) → ℝ) × X => Ψ' (τ z.1, z.2)) (0, p) :=
      ContDiffAt.comp _ (g := Ψ') (by simpa using hΨ') hτ
    have hJ : ContDiffAt ℝ 1 J (0, p) := (ε.contDiff.contDiffAt.comp _ contDiffAt_fst).prodMk hΨ''
    refine ⟨F 0 ∘ J, ContDiffAt.comp _ (hJ0 ▸ hF 0) hJ, ?_, fun v => ?_, ?_⟩
    · filter_upwards [hΨ'0, h0 0] with x hx hx0
      simp [J, hx, hx0]
    · have hd0 := ((hF 0).differentiableAt one_ne_zero)
      have hdJ : HasFDerivAt J ((ε.comp (ContinuousLinearMap.fst ℝ _ X)).prod
          ((fderiv ℝ Ψ' (0, p)).comp ((τ.comp (ContinuousLinearMap.fst ℝ _ X)).prod
            (ContinuousLinearMap.snd ℝ _ X)))) (0, p) :=
        (ε.hasFDerivAt.comp _ hasFDerivAt_fst).prodMk
          (HasFDerivAt.comp _ (g := Ψ')
            (by simpa using (hΨ'.differentiableAt one_ne_zero).hasFDerivAt)
            ((τ.hasFDerivAt.comp _ hasFDerivAt_fst).prodMk hasFDerivAt_snd))
      rw [(HasFDerivAt.comp (0, p) (hJ0 ▸ hd0.hasFDerivAt) hdJ).fderiv]
      have hsplit : ((v 0, ∑ i : Fin n, v i.succ • fderiv ℝ (F i.succ) (0, p) (1, 0)) : ℝ × X) =
          v 0 • ((1 : ℝ), (0 : X)) +
            (0, ∑ i : Fin n, v i.succ • fderiv ℝ (F i.succ) (0, p) (1, 0)) := by
        simp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', hΨ'v, hJ0]
      rw [show τ v = fun i => v i.succ from rfl, show ε v = v 0 from rfl, hsplit, map_add, map_smul,
        fderiv_apply_zero_fst hd0 (h0 0), Fin.sum_univ_succ]
    · have hev : ∀ᶠ z in 𝓝 ((0 : Fin (n + 1) → ℝ), p), Ψ' (τ z.1, z.2) ∈ M :=
        hΨ''.continuousAt.eventually (show ∀ᶠ y in 𝓝 (Ψ' (τ 0, p)), y ∈ M by simpa [hp] using hM)
      obtain ⟨pt, ht, px, hx, hall⟩ :=
        eventually_prod_iff.1 (nhds_prod_eq (X := Fin (n + 1) → ℝ) (Y := X) ▸ hev)
      have hτ0 : Tendsto τ (𝓝 0) (𝓝 0) := τ.continuous.tendsto' 0 0 (map_zero τ)
      have hε0 : Tendsto ε (𝓝 0) (𝓝 0) := ε.continuous.tendsto' 0 0 (map_zero ε)
      refine ⟨N' ∩ Np ∩ {x | px x}, inter_mem (inter_mem hN' hNp) hx, ?_⟩
      filter_upwards [ht, hτ0.eventually hnull', hτ0.eventually hpre, hε0.eventually hnull0]
        with t htt hn' hp' hn0
      refine measure_mono_null (fun x hx => ?_) (measure_union_null hn' (hp' _ hn0))
      obtain ⟨⟨⟨hxN', hxNp⟩, hxp⟩, hne⟩ := hx
      by_cases h : Ψ' (τ t, x) ∈ A ↔ x ∈ A
      · exact Or.inr ⟨hxNp, hall htt hxp, fun h' => hne (h'.trans h)⟩
      · exact Or.inl ⟨hxN', h⟩

/-- **Local transitivity.** If families of maps starting at the identity have velocities at `p`
spanning the space and keep the measurable set `A` up to null sets near `p`, then `A` is null or
conull near `p`. -/
theorem exists_nhds_null_or_conull_of_families {p : X} {A : Set X} (hA : MeasurableSet A) {n : ℕ}
    {F : Fin n → ℝ × X → X} (hF : ∀ i, ContDiffAt ℝ 1 (F i) (0, p))
    (h0 : ∀ i, ∀ᶠ x in 𝓝 p, F i (0, x) = x)
    (hspan : Submodule.span ℝ (range fun i => fderiv ℝ (F i) (0, p) (1, 0)) = ⊤)
    (hnull : ∀ i, ∃ N ∈ 𝓝 p, ∀ᶠ s in 𝓝 (0 : ℝ), μ {x ∈ N | ¬(F i (s, x) ∈ A ↔ x ∈ A)} = 0) :
    ∃ W ∈ 𝓝 p, μ (W ∩ A) = 0 ∨ μ (W \ A) = 0 := by
  obtain ⟨Ψ, hΨ, hΨ0, hΨv, N, hN, hΨnull⟩ := exists_composite_family (μ := μ) F hF h0 hnull
  obtain ⟨R, hR⟩ := LinearMap.exists_rightInverse_of_surjective
    (Fintype.linearCombination ℝ fun i => fderiv ℝ (F i) (0, p) (1, 0))
    (by rw [Fintype.range_linearCombination, hspan])
  set R' : X →L[ℝ] Fin n → ℝ := LinearMap.toContinuousLinearMap R
  set f : X × X → X := fun z => Ψ (R' z.1, z.2)
  have hf : ContDiffAt ℝ 1 f (0, p) := ContDiffAt.comp _ (g := Ψ) (by simpa using hΨ)
    ((R'.contDiff.contDiffAt.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
  have hf0 : ∀ᶠ x in 𝓝 p, f (0, x) = x := by simpa [f] using hΨ0
  have hfd : DifferentiableAt ℝ f (0, p) := hf.differentiableAt one_ne_zero
  have hvel : ∀ v, fderiv ℝ f (0, p) (v, 0) = v := fun v => by
    have h : HasFDerivAt f ((fderiv ℝ Ψ (0, p)).comp
        ((R'.comp (ContinuousLinearMap.fst ℝ X X)).prod (ContinuousLinearMap.snd ℝ X X))) (0, p) :=
      HasFDerivAt.comp _ (g := Ψ) (by simpa using (hΨ.differentiableAt one_ne_zero).hasFDerivAt)
        ((R'.hasFDerivAt.comp _ hasFDerivAt_fst).prodMk hasFDerivAt_snd)
    rw [h.fderiv]
    simpa [hΨv, R', Fintype.linearCombination_apply] using LinearMap.congr_fun hR v
  set D : X × X →L[ℝ] X × X := (fderiv ℝ f (0, p)).prod (ContinuousLinearMap.snd ℝ X X)
  have hD : Injective D.toLinearMap := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨v, w⟩ h
    obtain ⟨hv, rfl⟩ : fderiv ℝ f (0, p) (v, w) = 0 ∧ w = 0 := by simpa [D] using h
    simpa [hvel] using hv
  let L := (LinearEquiv.ofInjectiveEndo D.toLinearMap hD).toContinuousLinearEquiv
  let Φ : X × X → X × X := fun z => (f z, z.2)
  have hΦ : ContDiffAt ℝ 1 Φ (0, p) := hf.prodMk contDiffAt_snd
  have hΦd : HasFDerivAt Φ (L : X × X →L[ℝ] X × X) (0, p) :=
    (hfd.hasFDerivAt.prodMk hasFDerivAt_snd).congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
  have hR0 : Tendsto (fun z : X × X => R' z.1) (𝓝 (0, p)) (𝓝 0) :=
    (R'.continuous.comp continuous_fst).tendsto' _ _ (by simp)
  obtain ⟨O, hO, hOo, hmem⟩ := _root_.eventually_nhds_iff.1
    (((hf.eventually (by simp)).and (hR0.eventually hΨnull)).and
      ((continuous_snd.tendsto ((0 : X), p)).eventually (eventually_of_mem hN fun _ h => h)))
  have himg : Φ '' O ∈ 𝓝 (p, p) := by
    have h := image_mem_map (m := Φ) (hOo.mem_nhds hmem)
    rw [(hΦ.hasStrictFDerivAt' hΦd one_ne_zero).map_nhds_eq_of_equiv] at h
    simpa [Φ, hf0.self_of_nhds] using h
  rw [nhds_prod_eq, mem_prod_self_iff] at himg
  obtain ⟨W, hW, hWsub⟩ := himg
  set Z := O ∩ (f ⁻¹' A ∩ (Prod.snd ⁻¹' Aᶜ)) with hZdef
  have hfO : ContinuousOn f O := fun z hz => (hO z hz).1.1.continuousAt.continuousWithinAt
  have hZm : MeasurableSet Z := by
    have h : O ∩ f ⁻¹' A = Subtype.val '' (O.domRestrict f ⁻¹' A) := by
      ext z
      simp [Set.domRestrict_apply, and_comm]
    rw [hZdef, ← inter_assoc, h]
    exact (hOo.measurableSet.subtype_image
      ((continuousOn_iff_continuous_domRestrict.1 hfO).measurable hA)).inter
        (measurable_snd hA.compl)
  have hZ : μ.prod μ Z = 0 := by
    rw [Measure.measure_prod_null hZm]
    refine ae_of_all _ fun s => ?_
    rcases (Prod.mk s ⁻¹' Z).eq_empty_or_nonempty with h | ⟨x₀, hx₀⟩
    · simp [h]
    · refine measure_mono_null (t := {x ∈ N | ¬(Ψ (R' s, x) ∈ A ↔ x ∈ A)})
        (fun x hx => ⟨(hO _ hx.1).2, fun h => hx.2.2 (h.1 hx.2.1)⟩) ((hO _ hx₀.1).1.2)
  have hsq : (W ∩ A) ×ˢ (W \ A) ⊆ Φ '' Z := by
    rintro ⟨y, x⟩ ⟨⟨hyW, hyA⟩, hxW, hxA⟩
    obtain ⟨z, hz, hzΦ⟩ := hWsub (mk_mem_prod hyW hxW)
    obtain ⟨rfl, rfl⟩ : f z = y ∧ z.2 = x := Prod.ext_iff.1 hzΦ
    exact ⟨z, ⟨hz, hyA, hxA⟩, rfl⟩
  refine ⟨W, hW, mul_eq_zero.1 ?_⟩
  rw [← Measure.prod_prod]
  exact measure_mono_null hsq (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    (μ.prod μ) (fun z hz => (((hO z hz.1).1.1.differentiableAt one_ne_zero).prodMk
      differentiableAt_snd).differentiableWithinAt) hZ)

/-- **From local to global.** On a preconnected open set whose non-empty open parts are not null,
a set that is locally null or conull is null or conull. -/
theorem measure_inter_eq_zero_or_sdiff_eq_zero_of_locally {Y : Type*} [TopologicalSpace Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] {ν : Measure Y} {C A : Set Y}
    (hC : IsPreconnected C) (hCo : IsOpen C)
    (hpos : ∀ O ⊆ C, IsOpen O → ν O = 0 → O = ∅)
    (hloc : ∀ y ∈ C, ∃ O, IsOpen O ∧ y ∈ O ∧ (ν (O ∩ A) = 0 ∨ ν (O \ A) = 0)) :
    ν (C ∩ A) = 0 ∨ ν (C \ A) = 0 := by
  have key : ∀ B : Set Y, IsOpen (⋃₀ {O | IsOpen O ∧ ν (O ∩ B) = 0}) ∧
      ν (⋃₀ {O | IsOpen O ∧ ν (O ∩ B) = 0} ∩ B) = 0 := fun B => by
    refine ⟨isOpen_sUnion fun O h => h.1, ?_⟩
    obtain ⟨T, hTc, hTsub, hT⟩ :=
      TopologicalSpace.isOpen_sUnion_countable {O | IsOpen O ∧ ν (O ∩ B) = 0} fun O h => h.1
    rw [← hT, sUnion_eq_biUnion, iUnion₂_inter]
    exact (measure_biUnion_null_iff hTc).2 fun O hO => (hTsub hO).2
  obtain ⟨hU, hU0⟩ := key A
  obtain ⟨hV, hV0⟩ := key Aᶜ
  set U := ⋃₀ {O | IsOpen O ∧ ν (O ∩ A) = 0}
  set V := ⋃₀ {O | IsOpen O ∧ ν (O ∩ Aᶜ) = 0}
  have hcov : C ⊆ C ∩ U ∪ C ∩ V := fun y hy => by
    obtain ⟨O, hO, hyO, h | h⟩ := hloc y hy
    · exact Or.inl ⟨hy, O, ⟨hO, h⟩, hyO⟩
    · exact Or.inr ⟨hy, O, ⟨hO, h⟩, hyO⟩
  have hdisj : Disjoint (C ∩ U) (C ∩ V) := disjoint_iff_inter_eq_empty.2 <|
    hpos _ (inter_subset_left.trans inter_subset_left) ((hCo.inter hU).inter (hCo.inter hV))
      (measure_mono_null (fun y hy => (em (y ∈ A)).imp (fun h => ⟨hy.1.2, h⟩) fun h => ⟨hy.2.2, h⟩)
        (measure_union_null hU0 hV0))
  refine (hC.subset_or_subset (hCo.inter hU) (hCo.inter hV) hdisj hcov).imp
    (fun h => ?_) fun h => ?_
  · exact measure_mono_null (inter_subset_inter_left _ (h.trans inter_subset_right)) hU0
  · exact measure_mono_null (inter_subset_inter_left _ (h.trans inter_subset_right)) hV0

end Goldman.CompactErgodicity
