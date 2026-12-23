/-
Moves of the core of an immersed tube carry the tube along.
-/
import Canon.Lemmas.DiscEmbedding.Dual.DomainImplant
import Canon.Lemmas.Manifold.ImplantOn
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Separation.Hausdorff

/-!
# Tubes follow the moves of their cores

A flow implanted in a piece of the domain of the core of an immersed tube extends to the tube,
shrunk along its fibres: the lift of the core extends to a thin part of the tube, and the flow is
implanted there. So an immersed sphere with trivialised normal bundle stays one under the finger
and Whitney moves.

## Main results

* `DiscEmbedding.exists_lift_extension`: lifts extend from compact sets.
* `DiscEmbedding.exists_tube_implant`: the moved tube.
-/

open Set Function Filter Metric Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {I : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [T2Space M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : E → M} {N : Set E}

/-- A lift along a local diffeomorphism extends from a compact set to an open one. -/
theorem exists_lift_extension {Z : Type*} [TopologicalSpace Z] [T2Space Z] (hN : IsOpen N)
    (hq : ∀ z ∈ N, IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ q z) {G : Z → M} (hG : Continuous G)
    {L : Set Z} (hL : IsCompact L) {ι : Z → E} (hιc : ContinuousOn ι L) (hιN : MapsTo ι L N)
    (hι : ∀ z ∈ L, q (ι z) = G z) :
    ∃ (V : Set Z) (ι' : Z → E), L ⊆ V ∧ IsLiftOn q N G V ι' ∧ EqOn ι' ι L := by
  rcases isEmpty_or_nonempty Z with hZ | hZ
  · exact ⟨univ, isEmptyElim, subset_univ _,
      ⟨isOpen_univ, fun z => isEmptyElim z, fun z => isEmptyElim z, fun z => isEmptyElim z⟩,
      fun z => isEmptyElim z⟩
  set π : Z × E → Z × M := fun p => (p.1, q p.2) with hπdef
  set S : Set (Z × E) := (fun z => (z, ι z)) '' L with hSdef
  have hS : IsCompact S := hL.image_of_continuousOn (continuousOn_id.prodMk hιc)
  have hinj : InjOn π S := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
    obtain rfl := congrArg Prod.fst h
    rfl
  obtain ⟨t, ht, hSt, hinjt⟩ := hinj.exists_isOpen_superset hS
    (by
      rintro _ ⟨z, hz, rfl⟩
      exact continuousAt_fst.prodMk
        (ContinuousAt.comp (hq _ (hιN hz)).contMDiffAt.continuousAt continuousAt_snd))
    (by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨Φ, hzΦ, hΦ⟩ := hq _ (hιN hz)
      refine ⟨univ ×ˢ Φ.source, (isOpen_univ.prod Φ.open_source).mem_nhds ⟨mem_univ _, hzΦ⟩,
        fun a ha b hb h => ?_⟩
      simp only [hπdef, Prod.mk.injEq] at h
      exact Prod.ext h.1 (Φ.toPartialEquiv.injOn ha.2 hb.2 (by rw [← hΦ ha.2, ← hΦ hb.2]; exact h.2)))
  set t' := t ∩ univ ×ˢ N with ht'def
  have hopen : ∀ O, IsOpen O → O ⊆ t' → IsOpen (π '' O) := by
    intro O hO hOt
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨⟨z, e⟩, hze, rfl⟩
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 (hO.mem_nhds hze)
    have hB' : q '' (interior B ∩ N) ∈ 𝓝 (q e) :=
      (isOpen_image_of_isLocalDiffeomorphAt (isOpen_interior.inter hN)
        fun p hp => hq p hp.2).mem_nhds
          ⟨e, ⟨mem_interior_iff_mem_nhds.2 hB, (hOt hze).2.2⟩, rfl⟩
    refine mem_of_superset (prod_mem_nhds hA hB') ?_
    rintro ⟨a, b⟩ ⟨ha, p, hp, rfl⟩
    exact ⟨(a, p), hAB ⟨ha, interior_subset hp.1⟩, rfl⟩
  set V : Set Z := {z | (z, G z) ∈ π '' t'} with hVdef
  set ι' : Z → E := fun z => (invFunOn π t' (z, G z)).2 with hι'def
  have hinv : ∀ z ∈ V, invFunOn π t' (z, G z) ∈ t' ∧ π (invFunOn π t' (z, G z)) = (z, G z) :=
    fun z hz => ⟨invFunOn_mem hz, invFunOn_eq hz⟩
  have hV : IsOpen V :=
    (hopen t' (ht.inter (isOpen_univ.prod hN)) Subset.rfl).preimage (continuous_id.prodMk hG)
  refine ⟨V, ι', fun z hz => ⟨(z, ι z), ⟨hSt ⟨z, hz, rfl⟩, mem_univ _, hιN hz⟩,
      Prod.ext rfl (hι z hz)⟩,
    ⟨hV, (continuousOn_open_iff hV).2 fun O hO => ?_, fun z hz => (hinv z hz).1.2.2,
      fun z hz => congrArg Prod.snd (hinv z hz).2⟩, fun z hz => ?_⟩
  · have : V ∩ ι' ⁻¹' O = (fun z => (z, G z)) ⁻¹' (π '' (t' ∩ univ ×ˢ O)) := by
      ext z
      constructor
      · rintro ⟨hz, hzO⟩
        exact ⟨_, ⟨(hinv z hz).1, mem_univ _, hzO⟩, (hinv z hz).2⟩
      · rintro ⟨p, hp, hpz⟩
        have hz : z ∈ V := ⟨p, hp.1, hpz⟩
        refine ⟨hz, ?_⟩
        have := hinjt (hinv z hz).1.1 hp.1.1 ((hinv z hz).2.trans hpz.symm)
        simp only [mem_preimage, hι'def, this]
        exact hp.2.2
    rw [this]
    exact (hopen _ ((ht.inter (isOpen_univ.prod hN)).inter (isOpen_univ.prod hO))
      inter_subset_left).preimage (continuous_id.prodMk hG)
  · have hmem : (z, ι z) ∈ t' := ⟨hSt ⟨z, hz, rfl⟩, mem_univ _, hιN hz⟩
    have hzV : z ∈ V := ⟨_, hmem, Prod.ext rfl (hι z hz)⟩
    have := hinjt (hinv z hzV).1.1 hmem.1 ((hinv z hzV).2.trans (Prod.ext rfl (hι z hz).symm))
    simp only [hι'def, this]

variable {EY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [FiniteDimensional ℝ EY]
  {HY : Type*} [TopologicalSpace HY]
  {J : ModelWithCorners ℝ EY HY} {Y : Type*} [TopologicalSpace Y] [ChartedSpace HY Y] [T2Space Y]
  [LocallyCompactSpace Y]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ EY] [T2Space Y] [LocallyCompactSpace Y] [FiniteDimensional ℝ F] in
/-- Squeezing the fibres of a product into a small ball has injective differential. -/
theorem injective_mfderiv_squeeze {c : ℝ} (hc : 0 < c) (p : Y × F) :
    Injective (mfderiv (J.prod 𝓘(ℝ, F)) (J.prod 𝓘(ℝ, F))
      (fun r : Y × F => (r.1, c • OpenPartialHomeomorph.univUnitBall r.2)) p) := by
  set φ := fun r : Y × F => (r.1, c • OpenPartialHomeomorph.univUnitBall r.2)
  set ψ := fun r : Y × F => (r.1, OpenPartialHomeomorph.univUnitBall.symm (c⁻¹ • r.2))
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hmem : c⁻¹ • (φ p).2 ∈ ball (0 : F) 1 := by
    simp only [φ, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    exact OpenPartialHomeomorph.univUnitBall.map_source (mem_univ p.2)
  have hψ : MDifferentiableAt (J.prod 𝓘(ℝ, F)) (J.prod 𝓘(ℝ, F)) ψ (φ p) := by
    refine mdifferentiableAt_fst.prodMk ?_
    have h1 : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ OpenPartialHomeomorph.univUnitBall.symm
        (c⁻¹ • (φ p).2) :=
      (OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.contDiffAt
        (isOpen_ball.mem_nhds hmem)).contMDiffAt
    have h2 : ContMDiffAt (J.prod 𝓘(ℝ, F)) 𝓘(ℝ, F) ∞ (fun r : Y × F => c⁻¹ • r.2) (φ p) :=
      (((contDiff_const_smul c⁻¹).contMDiff).comp contMDiff_snd).contMDiffAt
    exact (h1.comp (φ p) h2).mdifferentiableAt hne
  have hφ : MDifferentiableAt (J.prod 𝓘(ℝ, F)) (J.prod 𝓘(ℝ, F)) φ p := by
    refine mdifferentiableAt_fst.prodMk (ContMDiffAt.mdifferentiableAt (n := ∞) ?_ hne)
    exact ((((OpenPartialHomeomorph.contDiff_univUnitBall).const_smul c).contMDiff).comp
      contMDiff_snd).contMDiffAt
  have hid : ψ ∘ φ = id := funext fun r => Prod.ext rfl (by
    simp only [ψ, φ, Function.comp_apply, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    exact OpenPartialHomeomorph.univUnitBall.left_inv (mem_univ _))
  have h := mfderiv_comp p hψ hφ
  rw [hid, mfderiv_id] at h
  exact Injective.of_comp (f := mfderiv (J.prod 𝓘(ℝ, F)) (J.prod 𝓘(ℝ, F)) ψ (φ p)) fun a b hab =>
    (congrFun (congrArg DFunLike.coe h) a).trans (hab.trans
      (congrFun (congrArg DFunLike.coe h) b).symm)

variable [FiniteDimensional ℝ EM]

/-- **A moved tube.** A flow implanted in a piece of the domain of the core of an immersed tube
is the core of an immersed tube, whose points are points of the given one or points of `q '' N`. -/
theorem exists_tube_implant (hdim : Module.finrank ℝ EY + Module.finrank ℝ F = Module.finrank ℝ EM)
    (hN : IsOpen N) (hq : ∀ z ∈ N, IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ q z) {G : Y × F → M}
    (hG : ContMDiff (J.prod 𝓘(ℝ, F)) I ∞ G)
    (hGb : ∀ p, Bijective (mfderiv (J.prod 𝓘(ℝ, F)) I G p))
    {U K : Set Y} {ι : Y → E} (hι : IsLiftOn q N (fun y => G (y, 0)) U ι) (hK : IsCompact K)
    (hKU : K ⊆ U) {C : Set E} (hC : C ⊆ N) {Θ : ℝ → E → E}
    (hΘ : ContDiff ℝ ∞ fun p : ℝ × E => Θ p.1 p.2) (h0 : ∀ z, Θ 0 z = z)
    (hadd : ∀ r t z, Θ (r + t) z = Θ r (Θ t z)) (hfix : ∀ t, ∀ z ∉ C, Θ t z = z)
    (hfixU : ∀ y ∈ U, y ∉ K → ∀ᶠ p in 𝓝 (ι y), ∀ t, Θ t p = p) :
    ∃ (G' : Y × F → M) (c : ℝ) (L : Set Y), 0 < c ∧ IsCompact L ∧ L ⊆ U ∧
      ContMDiff (J.prod 𝓘(ℝ, F)) I ∞ G' ∧
      (∀ p, Bijective (mfderiv (J.prod 𝓘(ℝ, F)) I G' p)) ∧
      (∀ y, G' (y, 0) = domainImplant (fun y => G (y, 0)) q U ι (Θ 1) y) ∧
      (∀ p, G' p ∈ q '' N ∨ G' p ∈ range G) ∧
      ∀ y ∉ L, ∀ v, G' (y, v) = G (y, c • OpenPartialHomeomorph.univUnitBall v) := by
  classical
  obtain ⟨K₁, hK₁, hKK₁, hK₁U⟩ := exists_compact_between hK hι.isOpen hKU
  set Q := interior {p | ∀ t, Θ t p = p}
  have hL : IsCompact (K₁ ×ˢ ({0} : Set F)) := hK₁.prod isCompact_singleton
  obtain ⟨V, ι', hLV, hι', heq⟩ := exists_lift_extension hN hq hG.continuous hL
    (ι := fun p => ι p.1)
    (hι.continuousOn.comp continuous_fst.continuousOn fun p hp => hK₁U hp.1)
    (fun p hp => hι.mapsTo (hK₁U hp.1))
    (fun p hp => by
      rw [hι.apply_eq p.1 (hK₁U hp.1)]
      exact congrArg G (Prod.ext rfl hp.2.symm))
  have hR : IsOpen (V ∩ ι' ⁻¹' Q) :=
    hι'.continuousOn.isOpen_inter_preimage hι'.isOpen isOpen_interior
  have hedge : (K₁ \ interior K₁) ×ˢ ({0} : Set F) ⊆ V ∩ ι' ⁻¹' Q := by
    rintro ⟨y, v⟩ ⟨hy, hv⟩
    refine ⟨hLV ⟨hy.1, hv⟩, mem_interior_iff_mem_nhds.2 ?_⟩
    rw [heq ⟨hy.1, hv⟩]
    exact hfixU y (hK₁U hy.1) fun h => hy.2 (hKK₁ h)
  obtain ⟨u₁, v₁, -, hv₁, hu₁, h0v₁, huv₁⟩ :=
    generalized_tube_lemma (hK₁.diff isOpen_interior) isCompact_singleton hR hedge
  obtain ⟨u₂, v₂, -, hv₂, hu₂, h0v₂, huv₂⟩ :=
    generalized_tube_lemma hK₁ isCompact_singleton hι'.isOpen hLV
  obtain ⟨c, hc, hcv⟩ := Metric.mem_nhds_iff.1
    ((hv₁.inter hv₂).mem_nhds ⟨h0v₁ rfl, h0v₂ rfl⟩)
  set φ := fun r : Y × F => (r.1, c • OpenPartialHomeomorph.univUnitBall r.2) with hφdef
  have hball : ∀ r : Y × F, (φ r).2 ∈ v₁ ∩ v₂ := fun r => hcv (by
    rw [mem_ball_zero_iff, hφdef, norm_smul, Real.norm_of_nonneg hc.le]
    exact mul_lt_of_lt_one_right hc (mem_ball_zero_iff.1
      (OpenPartialHomeomorph.univUnitBall.map_source (mem_univ r.2))))
  have hφs : ContMDiff (J.prod 𝓘(ℝ, F)) (J.prod 𝓘(ℝ, F)) ∞ φ :=
    contMDiff_fst.prodMk
      ((((OpenPartialHomeomorph.contDiff_univUnitBall).const_smul c).contMDiff).comp contMDiff_snd)
  set Gc := G ∘ φ with hGc
  have hGcs : ContMDiff (J.prod 𝓘(ℝ, F)) I ∞ Gc := hG.comp hφs
  set U' : Set (Y × F) := interior K₁ ×ˢ univ
  set κ : Y × F → E := ι' ∘ φ
  have hφV : ∀ r : Y × F, r.1 ∈ K₁ → φ r ∈ V := fun r hr => huv₂ ⟨hu₂ hr, (hball r).2⟩
  have hκ : IsLiftOn q N Gc U' κ :=
    ⟨isOpen_interior.prod isOpen_univ,
      hι'.continuousOn.comp hφs.continuous.continuousOn fun r hr => hφV r (interior_subset hr.1),
      fun r hr => hι'.mapsTo (hφV r (interior_subset hr.1)),
      fun r hr => hι'.apply_eq _ (hφV r (interior_subset hr.1))⟩
  set K' : Set (Y × F) := (K₁ ×ˢ univ) ∩ κ ⁻¹' Qᶜ
  have hK' : IsClosed K' := ContinuousOn.preimage_isClosed_of_isClosed
    (hι'.continuousOn.comp hφs.continuous.continuousOn fun r hr => hφV r hr.1)
    (hK₁.isClosed.prod isClosed_univ) isOpen_interior.isClosed_compl
  have hK'U : K' ⊆ U' := fun r hr => ⟨by_contra fun h =>
    hr.2 (huv₁ (show φ r ∈ u₁ ×ˢ v₁ from ⟨hu₁ ⟨hr.1.1, h⟩, (hball r).1⟩)).2, mem_univ _⟩
  have hfixK : ∀ t, ∀ r ∈ U', r ∉ K' → Θ t (κ r) = κ r := fun t r hr hrK =>
    (interior_subset (s := {p | ∀ t, Θ t p = p})
      (not_not.1 fun h => hrK ⟨⟨interior_subset hr.1, mem_univ _⟩, h⟩)) t
  have hback : ∀ t z, Θ (-t) (Θ t z) = z := fun t z => by rw [← hadd, neg_add_cancel, h0]
  have hmaps : MapsTo (Θ 1) N N := by
    intro z hz
    by_contra hcN
    have h1 := hback 1 z
    rw [hfix (-1) _ fun h => hcN (hC h)] at h1
    exact hcN (h1.symm ▸ hz)
  have hslice : ∀ t, ContDiff ℝ ∞ (Θ t) := fun t =>
    hΘ.comp ((contDiff_const (c := t)).prodMk contDiff_id)
  have hs : ContMDiff (J.prod 𝓘(ℝ, F)) I ∞ (domainImplant Gc q U' κ (Θ 1)) := fun r =>
    contMDiffWithinAt_univ.1 (hκ.contMDiffWithinAt_domainImplant_const hq hK' hK'U (hslice 1)
      hmaps (hfixK 1) (hGcs r).contMDiffWithinAt)
  have hinj : ∀ r, Injective (mfderiv (J.prod 𝓘(ℝ, F)) I (domainImplant Gc q U' κ (Θ 1)) r) := by
    intro r
    have h := hκ.injective_mfderivWithin_domainImplant (s := univ) hq hK' hK'U (hslice 1) hmaps
      (hfixK 1) (fun z => ?_) (uniqueMDiffWithinAt_univ _) (hGcs r).contMDiffWithinAt (x := r) ?_
    · rwa [mfderivWithin_univ] at h
    · have h2 := fderiv_comp z ((hslice (-1)).differentiable (by simp) (Θ 1 z))
        ((hslice 1).differentiable (by simp) z)
      rw [show Θ (-1) ∘ Θ 1 = id from funext (hback 1), fderiv_id] at h2
      exact LeftInverse.injective (g := fderiv ℝ (Θ (-1)) (Θ 1 z)) fun v =>
        (congrArg (fun L : E →L[ℝ] E => L v) h2).symm
    · rw [mfderivWithin_univ, hGc, mfderiv_comp r ((hG (φ r)).mdifferentiableAt (by simp))
        ((hφs r).mdifferentiableAt (by simp))]
      exact (hGb (φ r)).1.comp (injective_mfderiv_squeeze hc r)
  refine ⟨domainImplant Gc q U' κ (Θ 1), c, K₁, hc, hK₁, hK₁U, hs, fun r => ⟨hinj r, ?_⟩,
    fun y => ?_, fun r => ?_, fun y hy v => ?_⟩
  · exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (mfderiv (J.prod 𝓘(ℝ, F)) I (domainImplant Gc q U' κ (Θ 1)) r).toLinearMap)
      (show Module.finrank ℝ (EY × F) = Module.finrank ℝ EM by
        rw [Module.finrank_prod, hdim])).1 (hinj r)
  · have hφ0 : φ (y, 0) = (y, 0) := by simp [hφdef]
    by_cases hy : y ∈ interior K₁
    · rw [domainImplant_of_mem _ (show (y, (0 : F)) ∈ U' from ⟨hy, mem_univ _⟩),
        domainImplant_of_mem _ (hK₁U (interior_subset hy))]
      show q (Θ 1 (ι' (φ (y, 0)))) = _
      rw [hφ0, heq (show (y, (0 : F)) ∈ K₁ ×ˢ ({0} : Set F) from ⟨interior_subset hy, rfl⟩)]
    · rw [domainImplant_of_notMem _ (fun h : (y, (0 : F)) ∈ U' => hy h.1),
        hι.domainImplant_eq (fun z hz hzK => (hfixU z hz hzK).self_of_nhds 1)
          fun h => hy (hKK₁ h)]
      show G (φ (y, 0)) = _
      rw [hφ0]
  · by_cases hr : r ∈ U'
    · exact Or.inl ⟨_, hmaps (hκ.mapsTo hr), (domainImplant_of_mem _ hr).symm⟩
    · exact Or.inr ⟨φ r, (domainImplant_of_notMem (f := Gc) (q := q) (ι := κ) (Θ 1) hr).symm⟩
  · exact domainImplant_of_notMem _ fun h : (y, v) ∈ U' => hy (interior_subset h.1)

end DiscEmbedding
