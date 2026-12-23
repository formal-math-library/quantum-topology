/-
Slopes of the curves on the sphere with four marked points.
-/
import Canon.Lemmas.Checks.Surface.EssentialCurve
import Canon.Lemmas.Surface.BirmanHilden.Deck
import Canon.FurtherTheorems.CurveGraphDiameter.Proofs.Torus
import Canon.FurtherTheorems.CurveGraphDiameter.Proofs.TorusCover
import Canon.Surface.TorusCurve.Proofs

/-!
# Slopes on the sphere with four marked points

The torus covers the sphere with four marked points, and a loop of the torus has a slope, the pair
of the degrees of its coordinates.  If an injective loop of slope `v` not zero lies over a simple
closed curve off the marked points, this curve is essential, and the loops over the isotopic curves
have the slopes `v` and `-v`.  A loop meets both another loop and its inverse at least as often as
the determinant of the slopes says, so the curves below loops of slopes `v` and `w` have at least
`2 |det v w|` common points.

## Main definition

* `FurtherTheorems.CurveGraphDiameter.LiesOver q γ C`: the loop `γ` lies over the curve `C`.

## Main results

* `FurtherTheorems.CurveGraphDiameter.two_mul_natAbs_det_le`: the bound.
* `FurtherTheorems.CurveGraphDiameter.LiesOver.exists_of_isotopicB`: loops over isotopic curves.
* `FurtherTheorems.CurveGraphDiameter.LiesOver.isEssentialCurve`: the curves are essential.
* `FurtherTheorems.CurveGraphDiameter.exists_liesOver`: all coprime pairs are slopes.
-/

open Function Set Surface Topology unitInterval
open Surface.BirmanHilden

noncomputable section

namespace FurtherTheorems.CurveGraphDiameter

variable {q : Circle × Circle → OnePoint ℂ}

/-- A homotopy of the image of a loop off the marked points lifts to the torus. -/
theorem exists_lift_homotopic (hq : IsBranchedOver 3 q) {γ : C(Circle, Circle × Circle)}
    {f g : C(Circle, Compl 3)} (h : f.Homotopic g) (hγ : ∀ z, q (γ z) = f z) :
    ∃ δ : C(Circle, Circle × Circle), γ.Homotopic δ ∧ ∀ z, q (δ z) = g z := by
  obtain ⟨H⟩ := h
  have hB : ∀ y : OnePoint ℂ × ℝ, y ∈ (lineBranch 3)ᶜ ↔ y.1 ∈ (branchSet 3)ᶜ := fun y => by
    simp [lineBranch]
  have hcov := BranchedCover.isCoveringMap_restrictPreimage hq
  let K : C(I × Circle, ↥(lineBranch 3)ᶜ) :=
    ⟨fun x => ⟨(H x, 0), (hB _).2 (H x).2⟩, by fun_prop⟩
  let γ' : C(Circle, ↥(Prod.map q (id : ℝ → ℝ) ⁻¹' (lineBranch 3)ᶜ)) :=
    ⟨fun z => ⟨(γ z, 0), (hB _).2 (show q (γ z) ∈ _ by rw [hγ]; exact (f z).2)⟩, by fun_prop⟩
  have h0 : ∀ z, K (0, z) = (lineBranch 3)ᶜ.restrictPreimage (Prod.map q id) (γ' z) := fun z =>
    Subtype.ext (Prod.ext (by simp [K, γ', hγ]) rfl)
  let L := hcov.liftHomotopy K γ' h0
  have hL : ∀ x, q (L x).1.1 = H x := fun x =>
    congrArg (fun y : ↥(lineBranch 3)ᶜ => y.1.1) (congrFun (hcov.liftHomotopy_lifts K γ' h0) x)
  refine ⟨⟨fun z => (L (1, z)).1.1, by fun_prop⟩, ⟨{
      toFun := fun x => (L x).1.1
      continuous_toFun := by fun_prop
      map_zero_left := fun z =>
        congrArg (fun y => y.1.1) (hcov.liftHomotopy_zero K γ' h0 z)
      map_one_left := fun _ => rfl }⟩, fun z => ?_⟩
  show q (L (1, z)).1.1 = g z
  rw [hL, H.apply_one]

/-- The slope of a loop on the torus: the degrees of its coordinates. -/
def slope (γ : C(Circle, Circle × Circle)) : ℤ × ℤ := (Torus.loopClass γ 0, Torus.loopClass γ 1)

/-- Homotopic loops have the same slope. -/
theorem slope_eq_of_homotopic {γ δ : C(Circle, Circle × Circle)} (h : γ.Homotopic δ) :
    slope γ = slope δ := by
  rw [slope, slope, Torus.loopClass_eq_of_homotopic h]

/-- A loop of slope zero is null-homotopic. -/
theorem slope_eq_zero_iff {γ : C(Circle, Circle × Circle)} : slope γ = 0 ↔ γ.Nullhomotopic := by
  rw [← Torus.loopClass_eq_zero_iff, slope, Prod.mk_eq_zero]
  exact ⟨fun h => funext (Fin.forall_fin_two.2 h), fun h => by simp [h]⟩

/-- The slope of an injective loop is a coprime pair or zero. -/
theorem isCoprime_slope {γ : C(Circle, Circle × Circle)} (hγ : Injective γ) (h : slope γ ≠ 0) :
    IsCoprime (slope γ).1 (slope γ).2 :=
  SimpleLoop.isCoprime_loopClass_of_injective γ hγ fun h0 => h (by simp [slope, h0])

/-- Injective loops of slopes `v` and `w` have at least `|det v w|` common points. -/
theorem natAbs_det_slope_le {γ δ : C(Circle, Circle × Circle)} (hγ : Injective γ)
    (hδ : Injective δ) : ((det (slope γ) (slope δ)).natAbs : ℕ∞) ≤ (range γ ∩ range δ).encard := by
  by_cases h : slope γ = 0
  · simp [h, det_eq]
  have hom : ∀ γ : C(Circle, Circle × Circle), ∃ H : C(I × Circle, Circle × Circle),
      (∀ z, H (0, z) = (z ^ (slope γ).1, z ^ (slope γ).2)) ∧ ∀ z, H (1, z) = γ z := fun γ => by
    obtain ⟨p, q, h⟩ := exists_homotopic_torusCurve_proved γ
    have hpq : slope γ = (p, q) := by
      rw [slope_eq_of_homotopic h, slope, Torus.loopClass_slopeMap]
      rfl
    obtain ⟨H⟩ := h.symm
    rw [hpq]
    exact ⟨H.toContinuousMap, H.apply_zero, H.apply_one⟩
  obtain ⟨A, hA0, hA1⟩ := hom γ
  obtain ⟨B, hB0, hB1⟩ := hom δ
  have := Torus.natAbs_le_encard_of_homotopy A.continuous B.continuous hA0 hB0
    (isCoprime_slope hγ h) (by simpa only [hA1] using hγ) (by simpa only [hB1] using hδ)
  simpa only [hA1, hB1, det_eq] using this

/-- The inverse loop has the opposite slope. -/
theorem slope_inv (γ : C(Circle, Circle × Circle)) : slope γ⁻¹ = -slope γ := by
  have h : ∀ f : C(Circle, Circle), Circle.degree f⁻¹ = -Circle.degree f := fun f => by
    have h := Circle.degree_zpow_mul_zpow f f (-1) 0
    rw [zero_mul, add_zero, neg_one_mul] at h
    rw [← h]
    congr 1
    ext z
    simp
  exact Prod.ext (h (ContinuousMap.fst.comp γ)) (h (ContinuousMap.snd.comp γ))

/-- The loop `γ` of the torus lies over the simple closed curve `C` off the marked points. -/
def LiesOver (q : Circle × Circle → OnePoint ℂ) (γ : C(Circle, Circle × Circle))
    (C : Set (Compl 3)) : Prop :=
  Injective (q ∘ γ) ∧ range (q ∘ γ) = Subtype.val '' C

/-- Curves below loops of slopes `v` and `w` have at least `2 |det v w|` common points. -/
theorem two_mul_natAbs_det_le (hq : IsBranchedOver 3 q) (hqf : ∀ a b, q a = q b ↔ b = a ∨ b = a⁻¹)
    {γ δ : C(Circle, Circle × Circle)} {C D : Set (Compl 3)} (hγ : LiesOver q γ C)
    (hδ : LiesOver q δ D) : ((2 * (det (slope γ) (slope δ)).natAbs : ℕ) : ℕ∞) ≤ (C ∩ D).encard := by
  have h1 := natAbs_det_slope_le hγ.1.of_comp hδ.1.of_comp
  have h2 := natAbs_det_slope_le (δ := δ⁻¹) hγ.1.of_comp (inv_injective.comp hδ.1.of_comp)
  have h3 : det (slope γ) (slope δ⁻¹) = -det (slope γ) (slope δ) := by
    simp only [slope_inv, det_eq, Prod.fst_neg, Prod.snd_neg]
    ring
  rw [h3, Int.natAbs_neg] at h2
  have hinv : ∀ a, q a⁻¹ = q a := fun a => ((hqf _ _).2 (.inr rfl)).symm
  have hd : Disjoint (range γ ∩ range δ) (range γ ∩ range ⇑δ⁻¹) := by
    rw [disjoint_left]
    rintro _ ⟨-, z, rfl⟩ ⟨-, z', hz⟩
    have hz' : (δ z')⁻¹ = δ z := hz
    obtain rfl : z' = z := hδ.1 ((hinv _).symm.trans (congrArg q hz'))
    obtain ⟨⟨y, hy⟩, -, hyz⟩ := hδ.2.subset (mem_range_self z')
    obtain ⟨u, v, huv, hu, hv, -⟩ := hq.exists_pair hy
    have h : ∀ u, q u = y → u = δ z' := fun u hu =>
      ((hqf _ _).1 ((hu.trans hyz).symm)).elim id fun h => h.trans hz'
    exact huv ((h u hu).trans (h v hv).symm)
  have hsub : q '' (range γ ∩ range δ ∪ range γ ∩ range ⇑δ⁻¹) ⊆ Subtype.val '' (C ∩ D) := by
    rw [image_inter Subtype.val_injective, ← hγ.2, ← hδ.2, range_comp, range_comp]
    rintro _ ⟨x, ⟨hx, hx'⟩ | ⟨hx, z, rfl⟩, rfl⟩
    · exact ⟨mem_image_of_mem q hx, mem_image_of_mem q hx'⟩
    · exact ⟨mem_image_of_mem q hx, _, mem_range_self z, (hinv _).symm⟩
  have hinj : InjOn q (range γ ∩ range δ ∪ range γ ∩ range ⇑δ⁻¹) := by
    rintro _ (⟨⟨z, rfl⟩, -⟩ | ⟨⟨z, rfl⟩, -⟩) _ (⟨⟨z', rfl⟩, -⟩ | ⟨⟨z', rfl⟩, -⟩) h <;>
      exact congrArg γ (hγ.1 h)
  have h4 := encard_le_encard hsub
  rw [hinj.encard_image, encard_union_eq hd, Subtype.val_injective.encard_image] at h4
  refine le_trans ?_ h4
  rw [two_mul, Nat.cast_add]
  exact add_le_add h1 h2

/-- The curve below a loop is parametrised by it. -/
theorem LiesOver.exists_parametrisation (hq : IsBranchedOver 3 q) {γ : C(Circle, Circle × Circle)}
    {C : Set (Compl 3)} (hγ : LiesOver q γ C) :
    ∃ f : C(Circle, Compl 3), Injective f ∧ range f = C ∧ ∀ z, q (γ z) = f z := by
  have hmem : ∀ z, ∃ x ∈ C, (x : OnePoint ℂ) = q (γ z) := fun z => hγ.2.subset (mem_range_self z)
  choose f hfC hf using hmem
  have hfq : Subtype.val ∘ f = q ∘ γ := funext hf
  refine ⟨⟨f, continuous_induced_rng.2 (hfq ▸ hq.continuous_fun.comp γ.continuous)⟩,
    Injective.of_comp (hfq ▸ hγ.1), Subtype.val_injective.image_injective ?_, fun z => (hf z).symm⟩
  exact (range_comp Subtype.val f).symm.trans ((congrArg range hfq).trans hγ.2)

/-- The loops over isotopic curves have the same slopes up to sign. -/
theorem LiesOver.exists_of_isotopicB (hq : IsBranchedOver 3 q) {γ : C(Circle, Circle × Circle)}
    {C D : Set (Compl 3)} (hγ : LiesOver q γ C) (h : IsotopicB C D) :
    ∃ δ, LiesOver q δ D ∧ slope δ = slope γ := by
  obtain ⟨F, hF, hFe, hF0, rfl⟩ := h
  obtain ⟨f, hfi, rfl, hf⟩ := hγ.exists_parametrisation hq
  let i : Circle → range f := fun z => ⟨f z, z, rfl⟩
  have hi : Continuous i := f.continuous.subtype_mk _
  have his : Surjective i := by
    rintro ⟨_, z, rfl⟩
    exact ⟨z, rfl⟩
  obtain ⟨δ, hδ, hδq⟩ := exists_lift_homotopic (f := f)
    (g := ⟨fun z => F (1, i z), by fun_prop⟩) hq ⟨{
      toFun := fun x => F (x.1, i x.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun z => hF0 _
      map_one_left := fun z => rfl }⟩ hf
  have hδF : q ∘ δ = Subtype.val ∘ (fun x => F (1, x)) ∘ i := funext hδq
  refine ⟨δ, ⟨?_, ?_⟩, (slope_eq_of_homotopic hδ).symm⟩
  · rw [hδF]
    exact Subtype.val_injective.comp ((hFe 1).injective.comp fun z z' h =>
      hfi (congrArg Subtype.val h))
  · rw [hδF, range_comp, his.range_comp]

/-- The loops over a small neighbourhood of a point of the sphere have slope zero. -/
theorem exists_mem_nhds_slope_eq_zero (hq : IsBranchedOver 3 q)
    (hqf : ∀ a b, q a = q b ↔ b = a ∨ b = a⁻¹) (y : OnePoint ℂ) :
    ∃ U ∈ 𝓝 y, ∀ δ : C(Circle, Circle × Circle), (∀ z, q (δ z) ∈ U) → slope δ = 0 := by
  obtain ⟨u, rfl⟩ := hq.surjective y
  have hne : ∀ w : Circle, ∃ a, a ≠ w ∧ a ≠ w⁻¹ := fun w => by
    rcases eq_or_ne w 1 with rfl | hw
    · exact ⟨-1, Torus.neg_one_ne_one, by simpa using Torus.neg_one_ne_one⟩
    · exact ⟨1, hw.symm, (inv_ne_one.2 hw).symm⟩
  obtain ⟨a, ha, ha'⟩ := hne u.1
  obtain ⟨b, hb, hb'⟩ := hne u.2
  have hK : IsClosed {x : Circle × Circle | x.1 = a ∨ x.2 = b} :=
    (isClosed_eq continuous_fst continuous_const).union
      (isClosed_eq continuous_snd continuous_const)
  refine ⟨(q '' {x | x.1 = a ∨ x.2 = b})ᶜ,
    (hK.isCompact.image hq.continuous_fun).isClosed.isOpen_compl.mem_nhds ?_, fun δ hδ => ?_⟩
  · rintro ⟨x, hx, hxu⟩
    rcases (hqf _ _).1 hxu.symm with rfl | rfl
    · exact hx.elim (fun h => ha h.symm) fun h => hb h.symm
    · exact hx.elim (fun h => ha' h.symm) fun h => hb' h.symm
  · have h : ∀ z, (δ z).1 ≠ a ∧ (δ z).2 ≠ b := fun z =>
      not_or.1 fun h => hδ z (mem_image_of_mem q h)
    exact Prod.ext
      (Circle.degree_eq_zero_iff_nullhomotopic.2
        (Circle.nullhomotopic_of_forall_ne _ a fun z => (h z).1))
      (Circle.degree_eq_zero_iff_nullhomotopic.2
        (Circle.nullhomotopic_of_forall_ne _ b fun z => (h z).2))

/-- The curves below loops of slope not zero are essential. -/
theorem LiesOver.isEssentialCurve (hq : IsBranchedOver 3 q)
    (hqf : ∀ a b, q a = q b ↔ b = a ∨ b = a⁻¹) {γ : C(Circle, Circle × Circle)} {C : Set (Compl 3)}
    (hγ : LiesOver q γ C) (h0 : slope γ ≠ 0) : IsEssentialCurve C := by
  obtain ⟨f, hfi, rfl, hf⟩ := hγ.exists_parametrisation hq
  have key : ∀ y : OnePoint ℂ, ¬ ∀ U ∈ 𝓝 y, ∃ g : C(Circle, Compl 3), f.Homotopic g ∧
      ∀ z, (g z : OnePoint ℂ) ∈ U := fun y h => by
    obtain ⟨U, hU, hUs⟩ := exists_mem_nhds_slope_eq_zero hq hqf y
    obtain ⟨g, hg, hgU⟩ := h U hU
    obtain ⟨δ, hδ, hδg⟩ := exists_lift_homotopic hq hg hf
    exact h0 ((slope_eq_of_homotopic hδ).trans (hUs δ fun z => hδg z ▸ hgU z))
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let e : OnePoint ℂ ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    onePointEquivSphereOfFinrankEq (by simp [Complex.finrank_real_complex])
  have hB := finite_branchSet 3
  refine (Checks.EssentialCurve.isEssentialCurve_range_iff (ι := e ∘ Subtype.val)
    (e.isOpenEmbedding.comp hB.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal) ?_
    (f.continuous.isClosedEmbedding hfi).isEmbedding).2 ⟨fun ⟨y, hy⟩ => key y fun U hU =>
      ⟨_, hy, fun _ => mem_of_mem_nhds hU⟩, fun ⟨v, _, hv⟩ => key (e.symm v) fun U hU => ?_⟩
  · rw [range_comp, Subtype.range_coe, ← image_compl_eq e.bijective, compl_compl]
    exact hB.image e
  · obtain ⟨g, hg, hgU⟩ := hv (e.symm ⁻¹' U) (e.symm.continuous.continuousAt.preimage_mem_nhds hU)
    exact ⟨g, hg, fun z => by simpa using hgU z⟩

/-- A homeomorphism of the sphere that keeps the marked points lifts, so the image of a curve below
a loop of slope not zero is below such a loop. -/
theorem LiesOver.exists_image (hq : IsBranchedOver 3 q) {γ : C(Circle, Circle × Circle)}
    {C D : Set (Compl 3)} (hγ : LiesOver q γ C) (h0 : slope γ ≠ 0) {g : OnePoint ℂ ≃ₜ OnePoint ℂ}
    (hg : g '' branchSet 3 = branchSet 3) (h : g '' (Subtype.val '' C) = Subtype.val '' D) :
    ∃ δ, LiesOver q δ D ∧ slope δ ≠ 0 := by
  have : LocallyPathConnectedSpace (Circle × Circle) :=
    isOfType_torus.locallyPathConnectedSpace
  obtain ⟨a, ha⟩ := hq.surjective (basePoint 3)
  obtain ⟨a', ha'⟩ := hq.surjective (g (q a))
  obtain ⟨f, hf, -⟩ := exists_lift (by norm_num) hq hg ha ha'
  have hfγ : q ∘ f ∘ γ = g ∘ q ∘ γ := funext fun z => hf _
  refine ⟨(f : C(Circle × Circle, Circle × Circle)).comp γ, ⟨?_, ?_⟩, fun h => h0 ?_⟩
  · show Injective (q ∘ f ∘ γ)
    rw [hfγ]
    exact g.injective.comp hγ.1
  · show range (q ∘ f ∘ γ) = _
    rw [hfγ, range_comp, hγ.2, h]
  · rw [slope_eq_zero_iff] at h ⊢
    have := h.comp_right (f.symm : C(Circle × Circle, Circle × Circle))
    rwa [← ContinuousMap.comp_assoc, Homeomorph.symm_comp_toContinuousMap,
      ContinuousMap.id_comp] at this

/-- Every coprime pair is the slope of a loop over a simple closed curve: a straight loop that does
not meet its inverse. -/
theorem exists_liesOver (hq : IsBranchedOver 3 q) (hqf : ∀ a b, q a = q b ↔ b = a ∨ b = a⁻¹)
    {v : ℤ × ℤ} (hv : IsCoprime v.1 v.2) :
    ∃ (C : Set (Compl 3)) (γ : C(Circle, Circle × Circle)), LiesOver q γ C ∧ slope γ = v := by
  obtain ⟨s, -, -, hs⟩ := exists_section hv
  obtain ⟨w, hw⟩ : ∃ w : Circle, w ≠ w⁻¹ := by
    refine ⟨Circle.exp (Real.pi / 2), fun h => Circle.exp_pi_ne_one ?_⟩
    rw [← add_halves Real.pi, Circle.exp_add]
    exact eq_inv_iff_mul_eq_one.1 h
  let γ : C(Circle, Circle × Circle) := ⟨fun z => (z ^ v.1, z ^ v.2) * s w, by fun_prop⟩
  have hline : ∀ z : Circle, height v (z ^ v.1, z ^ v.2) = 1 := fun z =>
    (line_eq hv).subset (mem_range_self z)
  have hγ : ∀ z, height v (γ z) = w := fun z => by
    show height v (_ * _) = w
    rw [map_mul, hline, hs, one_mul]
  have hne : ∀ z z', γ z' ≠ (γ z)⁻¹ := fun z z' h => hw (by
    rw [← hγ z, ← map_inv, ← h, hγ, hγ])
  have hmem : ∀ z, q (γ z) ∉ branchSet 3 := fun z h =>
    hne z z (hq.eq_of_mem h ((hqf _ _).2 (.inr rfl)).symm).symm
  refine ⟨range fun z => ⟨q (γ z), hmem z⟩, γ, ⟨fun z z' h => ?_, ?_⟩, ?_⟩
  · have h1 := ((hqf _ _).1 h).resolve_right (hne z z')
    exact (Torus.slopeMap_injective hv (mul_right_cancel h1)).symm
  · rw [← range_comp]
    rfl
  · have h : ∀ (n : ℤ) (c : Circle), Circle.degree ⟨fun z => z ^ n * c, by fun_prop⟩ = n :=
      fun n c => by
        have h := Circle.degree_zpow_mul_zpow (ContinuousMap.id Circle) (.const Circle c) n 1
        rw [Circle.degree_id, Circle.degree_const, mul_one, mul_zero, add_zero] at h
        simpa using h
    exact Prod.ext (h _ _) (h _ _)

/-- The loops over one curve have the same slope up to sign. -/
theorem LiesOver.det_slope_eq_zero (hq : IsBranchedOver 3 q)
    (hqf : ∀ a b, q a = q b ↔ b = a ∨ b = a⁻¹) {γ δ : C(Circle, Circle × Circle)}
    {C : Set (Compl 3)} (hγ : LiesOver q γ C) (hδ : LiesOver q δ C) :
    det (slope γ) (slope δ) = 0 := by
  obtain ⟨f, hfi, rfl, hf⟩ := hγ.exists_parametrisation hq
  obtain ⟨g, hgi, hgf, hg⟩ := hδ.exists_parametrisation hq
  -- reparametrise
  let F := (f.continuous.isClosedEmbedding hfi).isEmbedding.toHomeomorph
  let u : Circle ≃ₜ Circle := ((g.continuous.isClosedEmbedding hgi).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr hgf)).trans F.symm
  have hu : ∀ z, f (u z) = g z := fun z => congrArg Subtype.val (F.apply_symm_apply _)
  have hδu : ∀ z, δ z = γ (u z) ∨ δ z = (γ (u z))⁻¹ := fun z =>
    (hqf _ _).1 (by rw [hf, hu, hg])
  have hne : ∀ z, (γ z)⁻¹ ≠ γ z := fun z h => by
    obtain ⟨a, b, hab, ha, hb, -⟩ := hq.exists_pair (f z).2
    have h1 : ∀ x, q x = f z → x = γ z := fun x hx =>
      ((hqf _ _).1 ((hf z).trans hx.symm)).elim id fun h' => h'.trans h
    exact hab ((h1 a ha).trans (h1 b hb).symm)
  have hcl : IsClopen {z | δ z = γ (u z)} := by
    refine ⟨isClosed_eq (by fun_prop) (by fun_prop), isClosed_compl_iff.1 ?_⟩
    convert isClosed_eq (f := fun z => δ z) (g := fun z => (γ (u z))⁻¹) (by fun_prop) (by fun_prop)
    ext z
    exact ⟨(hδu z).resolve_left, fun h h' => hne (u z) (h.symm.trans h')⟩
  have hs : slope (γ.comp u) = slope γ ∨ slope (γ.comp u) = -slope γ :=
    (Torus.loopClass_comp_homeomorph γ u).imp (fun h => by rw [slope, h, slope])
      fun h => by rw [slope, h, slope]; rfl
  have hδs : slope δ = slope (γ.comp u) ∨ slope δ = -slope (γ.comp u) := by
    rcases isClopen_iff.1 hcl with h | h
    · rw [← slope_inv]
      exact .inr (congrArg slope (ContinuousMap.ext fun z =>
        (hδu z).resolve_left fun h' => notMem_empty z (h.subset h')))
    · exact .inl (congrArg slope (ContinuousMap.ext fun z => h.superset (mem_univ z)))
  rcases hδs with h | h <;> rcases hs with h' | h' <;> rw [h, h'] <;> simp [det_eq, mul_comm]

end FurtherTheorems.CurveGraphDiameter
