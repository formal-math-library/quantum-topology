/-
Decorated cobordisms are combinations of surfaces whose components are closed off by lids.
-/
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.CollarIsotopy
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.CollarStandard
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.ConeSlice
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.LidPieces
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.LocalInstance
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.Squeeze
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Value

/-!
# Decorated cobordisms with contractible components

Near the boundary of the solid cylinder a cobordism is a collar, which is a cone in suitable
coordinates of the open cylinder.  A large sphere meets it in disjoint circles.  Closed off by lids
over these circles, the collar becomes a surface whose components are contractible, with one lid on
each.  Every morphism in Wehrli's category is a combination of classes of this surface, with at most
one dot on each lid, and of spheres beside it.

## Main results

* `ComparisonTheorems.WehrliEmbedded.contractibleSpace_of_mem_pieces`: the components.
* `ComparisonTheorems.WehrliEmbedded.LocalTheory.exists_lidded_of_isCobordism`: the surfaces with lids in
  a local theory.
* `ComparisonTheorems.WehrliEmbedded.DecoratedCobordism.exists_lidded`: the surfaces with lids span the
  morphisms.
-/

open Set Function Metric BarNatan.CylinderCobordism
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.WehrliEmbedded

open FurtherNotions FurtherNotions.AnnularCobordism

section Components

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] {f : X → Y}

/-- An injective continuous map of a compact set carries its components to those of the image. -/
theorem image_connectedComponentIn_of_injOn {A : Set X} (hA : IsCompact A) (hf : ContinuousOn f A)
    (hi : InjOn f A) {p : X} (hp : p ∈ A) :
    f '' connectedComponentIn A p = connectedComponentIn (f '' A) (f p) := by
  refine (hf.image_connectedComponentIn_subset hp).antisymm fun y hy => ?_
  have := isCompact_iff_compactSpace.1 hA
  have h1 := hf.domRestrict.isClosedEmbedding hi.injective
  have h2 : connectedComponentIn (f '' A) (f p) ⊆ range (A.domRestrict f) := by
    rw [range_domRestrict]
    exact connectedComponentIn_subset _ _
  have h3 := (isPreconnected_connectedComponentIn.preimage_of_isClosedMap hi.injective
    h1.isClosedMap h2).image Subtype.val continuous_subtype_val.continuousOn
  obtain ⟨x, rfl⟩ := h2 hy
  exact ⟨x, h3.subset_connectedComponentIn
    ⟨⟨p, hp⟩, mem_connectedComponentIn (mem_image_of_mem f hp), rfl⟩
    (by rintro _ ⟨z, -, rfl⟩; exact z.2) ⟨x, hy, rfl⟩, rfl⟩

/-- The image of a compact contractible set under an injective continuous map is contractible. -/
theorem contractibleSpace_image {K : Set X} (hK : IsCompact K) (hf : ContinuousOn f K)
    (hi : InjOn f K) [ContractibleSpace K] : ContractibleSpace (f '' K) := by
  have := isCompact_iff_compactSpace.1 hK
  rw [← range_domRestrict]
  exact (hf.domRestrict.isClosedEmbedding
    hi.injective).isEmbedding.toHomeomorph.symm.contractibleSpace

end Components

/-- The open cylinder is connected. -/
theorem isConnected_interior_solidCylinder : IsConnected (interior solidCylinder) := by
  rw [interior_solidCylinder]
  exact ((convex_ball (0 : ℂ) 1).isConnected ⟨0, by simp⟩).prod (isConnected_Ioo one_pos)

/-- A map of the solid cylinder that keeps the radii and the levels gives coordinates of the open
cylinder. -/
theorem isWindow_comp_conical {Ψ : ℂ × ℝ → ℂ × ℝ} (hΨ : ContDiff ℝ ∞ Ψ)
    (hb : BijOn Ψ solidCylinder solidCylinder) (hn : ∀ q, ‖(Ψ q).1‖ = ‖q.1‖ ∧ (Ψ q).2 = q.2)
    (hd : ∀ q ∈ solidCylinder, Bijective (fderiv ℝ Ψ q)) :
    IsWindow (interior solidCylinder) (Ψ ∘ conical) ∧
      interior solidCylinder ⊆ range (Ψ ∘ conical) := by
  have hi : ∀ q, Ψ q ∈ interior solidCylinder ↔ q ∈ interior solidCylinder := fun q => by
    rw [interior_solidCylinder, mem_prod, mem_prod, mem_ball_zero_iff, mem_ball_zero_iff, (hn q).1,
      (hn q).2]
  have hc : ∀ q, conical q ∈ interior solidCylinder := fun q => by
    rw [interior_solidCylinder]
    exact conical_mem q
  have hcs := contDiff_conical
  refine ⟨⟨hΨ.comp hcs, fun q q' h => isWindow_conical.injective
    (hb.injOn (interior_subset (hc q)) (interior_subset (hc q')) h), fun q => ?_,
    range_subset_iff.2 fun q => (hi _).2 (hc q)⟩, fun p hp => ?_⟩
  · rw [fderiv_comp q (hΨ.differentiable (by simp) _) (hcs.differentiable (by simp) q)]
    exact (hd _ (interior_subset (hc q))).comp (isWindow_conical.bijective_fderiv q)
  · obtain ⟨q, -, rfl⟩ := hb.surjOn (interior_subset hp)
    have h1 := (hi q).1 hp
    rw [interior_solidCylinder] at h1
    exact ⟨conicalInv q, congrArg Ψ (conical_conicalInv h1)⟩

/-- **The components of a surface closed off by lids.** -/
theorem contractibleSpace_of_mem_pieces {P : Set ℂ} {C A : Set (ℂ × ℝ)} {Ψ : ℂ × ℝ → ℂ × ℝ} {ε : ℝ}
    (hC : C ⊆ solidCylinder) (hA : IsClosed A) (hε : 0 < ε) (hΨ : Continuous Ψ)
    (hb : BijOn Ψ solidCylinder solidCylinder) (hcol : HasCollar P ε (Ψ ⁻¹' C)) {w : ℂ} {R : ℝ}
    (hw : ‖w‖ = 1) (hR : 0 < R) (hcone : IsConeOff w R (Ψ ∘ conical ⁻¹' C)) {𝒞 : Set (Set ℂ)}
    (hf : 𝒞.Finite) {D : Set ℂ → Set (ℂ × ℝ)} (hD : ∀ K ∈ 𝒞, IsLid K 1 (D K))
    (hd : 𝒞.PairwiseDisjoint D) (hmem : ∀ z s, s ≤ 1 →
      ((Ψ ∘ conical) (shell w (R * Real.exp 1) (z, s)) ∈ C ↔ z ∈ ⋃₀ 𝒞))
    (hAC : A = C \ Ψ ∘ conical '' {q | normSq q < (R * Real.exp 2) ^ 2} ∪
      ((Ψ ∘ conical) ∘ shell w (R * Real.exp 1)) '' ⋃ K ∈ 𝒞, D K) {K : Set (ℂ × ℝ)}
    (hK : K ∈ pieces A) :
    ContractibleSpace K ∧
      ∃! L, L ∈ 𝒞 ∧ ((Ψ ∘ conical) ∘ shell w (R * Real.exp 1)) '' D L ⊆ K := by
  set R' := R * Real.exp 1 with hR'R
  have hR' : 0 < R' := by positivity
  have h2 : R' * Real.exp (- -1) = R * Real.exp 2 := by
    rw [hR'R, mul_assoc, ← Real.exp_add]
    norm_num
  have hcs : ∀ q, conical q ∈ solidCylinder := fun q =>
    interior_subset (interior_solidCylinder.symm ▸ conical_mem q)
  have hi : ∀ {q p}, p ∈ solidCylinder → Ψ (conical q) = Ψ p → conical q = p := fun hp h =>
    hb.injOn (hcs _) hp h
  have hlid : ∀ q ∈ ⋃ K ∈ 𝒞, D K, -1 < q.2 := fun q hq => by
    obtain ⟨K, hK, hq⟩ := mem_iUnion₂.1 hq
    exact ((hD K hK).subset hq).1
  -- the ball with the lids
  set M : Set (ℂ × ℝ) := conical '' {q | normSq q ≤ (R * Real.exp 2) ^ 2} with hM
  have hMc : IsCompact M := (isCompact_normSq_le _).image contDiff_conical.continuous
  have hout : ∀ q ∈ solidCylinder, q ∉ M → (Ψ q ∈ A ↔ Ψ q ∈ C) := fun q hq hqM => by
    rw [hAC]
    constructor
    · rintro (h | ⟨y, hy, hyq⟩)
      · exact h.1
      · refine absurd ⟨_, ?_, hi hq hyq⟩ hqM
        rw [mem_ofPred_eq, ← h2, normSq_shell_le_iff hw hR']
        exact (hlid y hy).le
    · refine fun h => Or.inl ⟨h, ?_⟩
      rintro ⟨y, hy, hyq⟩
      exact hqM ⟨y, le_of_lt (mem_ofPred_eq.mp hy), hi hq hyq⟩
  obtain ⟨δ, hδ, hδM⟩ := hMc.exists_forall_le'
    (f := fun p : ℂ × ℝ => min (1 - ‖p.1‖) (min p.2 (1 - p.2))) (by fun_prop) (a := 0) (by
      rintro _ ⟨q, -, rfl⟩
      obtain ⟨h, h'⟩ := conical_mem q
      exact lt_min (sub_pos.2 (mem_ball_zero_iff.1 h)) (lt_min h'.1 (sub_pos.2 h'.2)))
  set η := min (δ / 2) (min ε (1 / 4))
  have hη : 0 < η := lt_min (half_pos hδ) (lt_min hε (by norm_num))
  have hηδ : η < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hηε : η ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  have hη4 : η ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hMη : ∀ q ∈ M, ‖q.1‖ < 1 - η ∧ η < q.2 ∧ q.2 < 1 - η := fun q hq => by
    have h := le_min_iff.1 (hδM q hq)
    have h' := le_min_iff.1 h.2
    exact ⟨by linarith [h.1], by linarith [h'.1], by linarith [h'.2]⟩
  -- the surface with the straight collar
  set A' : Set (ℂ × ℝ) := solidCylinder ∩ Ψ ⁻¹' A
  have hAs : A ⊆ solidCylinder := by
    rw [hAC]
    rintro _ (h | ⟨q, -, rfl⟩)
    exacts [hC h.1, hb.mapsTo (hcs _)]
  have himg : Ψ '' A' = A := by
    refine (image_subset_iff.2 inter_subset_right).antisymm fun p hp => ?_
    obtain ⟨q, hq, rfl⟩ := hb.surjOn (hAs hp)
    exact ⟨q, ⟨hq, hp⟩, rfl⟩
  have hA' : ∀ {q}, q ∈ solidCylinder → q ∉ M → (q ∈ A' ↔ q ∈ Ψ ⁻¹' C) := fun {q} hq hqM =>
    (and_iff_right hq).trans (hout q hq hqM)
  have hcyl : ∀ {z : ℂ} {t : ℝ}, ‖z‖ ≤ 1 → 0 ≤ t → t ≤ 1 → (z, t) ∈ solidCylinder :=
    fun hz h0 h1 => ⟨mem_closedBall_zero_iff.2 hz, h0, h1⟩
  have hcol' : HasCollar P η A' := by
    refine ⟨fun z t hz h0 ht => ?_, fun z t hz ht h1 => ?_, fun z t hz hz1 h0 h1 => ?_⟩
    · rw [hA' (hcyl hz h0 (by linarith)) fun h => (hMη _ h).2.1.not_ge ht,
        hA' (hcyl hz le_rfl zero_le_one) fun h => (hMη _ h).2.1.not_ge hη.le]
      exact hcol.bottom z t hz h0 (ht.trans hηε)
    · rw [hA' (hcyl hz (by linarith) h1) fun h => (hMη _ h).2.2.not_ge ht,
        hA' (hcyl hz zero_le_one le_rfl) fun h => (hMη _ h).2.2.not_ge (by linarith)]
      exact hcol.top z t hz (by linarith) h1
    · rw [hA' (hcyl hz1 h0 h1) fun h => (hMη _ h).1.not_ge hz]
      exact hcol.wall z t (by linarith) hz1 h0 h1
  -- the surface in the coordinates
  have hfi : Injective (Ψ ∘ conical) := fun q q' h => isWindow_conical.injective (hi (hcs _) h)
  have hfA : ∀ q, Ψ (conical q) ∈ A ↔ (R * Real.exp 2) ^ 2 ≤ normSq q ∧ Ψ (conical q) ∈ C ∨
      q ∈ shell w R' '' ⋃ K ∈ 𝒞, D K := fun q => by
    have h3 := hfi.mem_set_image (s := {q | normSq q < (R * Real.exp 2) ^ 2}) (a := q)
    have h4 := hfi.mem_set_image (s := shell w R' '' ⋃ K ∈ 𝒞, D K) (a := q)
    rw [comp_apply, ← image_comp] at h4
    rw [comp_apply, mem_ofPred_eq] at h3
    rw [hAC, mem_union, h4, mem_sdiff, h3, not_lt, and_comm]
  have hshell := isWindow_shell hw hR'
  have hup : ∀ q : ℂ × ℝ, -1 < q.2 → (conical (shell w R' q) ∈ A' ↔ q ∈ ⋃ K ∈ 𝒞, D K) :=
    fun q hq => by
      have h3 : ¬(R * Real.exp 2) ^ 2 ≤ normSq (shell w R' q) := by
        rwa [not_le, ← h2, normSq_shell_lt_iff hw hR']
      rw [mem_inter_iff, and_iff_right (hcs _), mem_preimage, hfA, hshell.injective.mem_set_image]
      exact or_iff_right fun h => h3 h.1
  have hlow : ∀ z s, s ≤ -1 → (conical (shell w R' (z, s)) ∈ A' ↔ z ∈ ⋃₀ 𝒞) := fun z s hs => by
    have h3 : (R * Real.exp 2) ^ 2 ≤ normSq (shell w R' (z, s)) := by
      rw [← not_lt, ← h2, normSq_shell_lt_iff hw hR']
      exact hs.not_gt
    rw [mem_inter_iff, and_iff_right (hcs _), mem_preimage, hfA, hshell.injective.mem_set_image,
      and_iff_right h3]
    exact (or_iff_left fun h => (hlid _ h).not_ge hs).trans (hmem z s (by linarith))
  have hAe : A' ∩ ball 0 1 ×ˢ Ioo 0 1 ⊆ range (conical ∘ shell w R') := by
    rintro q ⟨hq, hq'⟩
    rw [← range_conical] at hq'
    obtain ⟨q, rfl⟩ := hq'
    rcases (hfA q).1 hq.2 with ⟨h, h'⟩ | ⟨q, -, rfl⟩
    · refine ⟨shellInv w R' q, ?_⟩
      rw [comp_apply, hcone.shell_shellInv hw hR hR' h' ((pow_le_pow_left₀ hR.le
        (le_mul_of_one_le_right hR.le (Real.one_le_exp zero_le_two)) 2).trans h)]
    · exact mem_range_self q
  have hbox : ∀ q : ℂ × ℝ, -1 ≤ q.2 →
      conical (shell w R' q) ∈ closedBall (0 : ℂ) (1 - η) ×ˢ Icc η (1 - η) := fun q hq => by
    obtain ⟨h3, h4, h5⟩ := hMη (conical (shell w R' q)) ⟨_, by
      rwa [mem_ofPred_eq, ← h2, normSq_shell_le_iff hw hR'], rfl⟩
    exact ⟨mem_closedBall_zero_iff.2 h3.le, h4.le, h5.le⟩
  have hAc : IsCompact A' := isCompact_solidCylinder.inter_right (hA.preimage hΨ)
  have hinj : InjOn Ψ A' := hb.injOn.mono inter_subset_left
  obtain ⟨_, hp, rfl⟩ := hK
  rw [← himg] at hp
  obtain ⟨p, hp, rfl⟩ := hp
  obtain ⟨h3, L, hL, hLu⟩ := hcol'.contractibleSpace_and_existsUnique inter_subset_left hη
    (by linarith) (isWindow_conical.precomp hshell) hAe hbox hf hD hd hlow hup hp
  have h4 := image_connectedComponentIn_of_injOn hAc hΨ.continuousOn hinj hp
  have h5 := connectedComponentIn_subset A' p
  rw [himg] at h4
  rw [← h4]
  refine ⟨contractibleSpace_image (hAc.of_isClosed_subset (isClosed_of_mem_pieces hAc.isClosed
    (mem_image_of_mem _ hp)) h5) hΨ.continuousOn (hinj.mono h5), L, ⟨hL.1, ?_⟩, fun L' hL' =>
      hLu L' ⟨hL'.1, ?_⟩⟩
  · rw [comp_assoc, image_comp]
    exact image_mono hL.2
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨x, hx, hxq⟩ := hL'.2 (mem_image_of_mem _ hq)
    rw [comp_apply, hi (h5 hx).1 hxq.symm]
    exact hx

/-- **Cobordisms with contractible components.**  Let the surface `X₀` of a local theory on the open
cylinder be a cobordism.  There is a surface whose components are contractible, with a marked part
in each component, such that the class of every surface that agrees with `X₀` near the boundary of
the cylinder is a combination of classes of this surface with spheres added, where each marked part
carries at most one dot. -/
theorem LocalTheory.exists_lidded_of_isCobordism {P O₁ O₂ : Set ℂ} {S V : Type*} [AddCommGroup V]
    (L : LocalTheory (interior solidCylinder) S V) {X₀ : S}
    (hX₀ : IsCobordism P O₁ O₂ (L.carrier X₀))
    (hv₀ : BarNatan.EmbeddedCob3.IsVertical (L.carrier X₀)) {τ : S → ℕ → S}
    (hτ : ∀ (E W : S) (b : ℂ × ℝ → ℂ × ℝ), IsWindow (interior solidCylinder) b →
      IsCompact (b ⁻¹' L.carrier W) → L.LooksLike b ∅ ∅ E → L.AgreeOff b W E →
        L.cls W ∈ AddSubgroup.closure (range fun n => L.cls (τ E n))) :
    ∃ (ι : Type) (A : Set (ℂ × ℝ)) (D : ι → Set (ℂ × ℝ)) (x : ι → ℂ × ℝ) (E : Set ι → S),
      (∀ i, IsPreconnected (D i)) ∧ (∀ i, D i ⊆ A) ∧
      (∀ K ∈ pieces A, ContractibleSpace K ∧ ∃! i, D i ⊆ K) ∧ (∀ i, x i ∈ D i) ∧
      (∀ s, L.carrier (E s) = A) ∧ (∀ s, L.dots (E s) = x '' s) ∧
      ∀ (X : S) (K : Set (ℂ × ℝ)), IsCompact K → K ⊆ interior solidCylinder →
        (∀ q ∉ K, (q ∈ L.carrier X ↔ q ∈ L.carrier X₀) ∧ (q ∈ L.dots X ↔ q ∈ L.dots X₀)) →
          L.cls X ∈ AddSubgroup.closure {v | ∃ s n, L.cls (τ (E s) n) = v} := by
  obtain ⟨Ψ, ε, hε, hε1, hΨ, hb, hn, hd, hv, hr⟩ := exists_standardCollar hX₀ hv₀
  have hcol : HasCollar P ε (Ψ ⁻¹' L.carrier X₀) :=
    ⟨fun z t hz h0 h1 => (hv z t hz).1 h0 h1, fun z t hz h0 h1 => (hv z t hz).2 h0 h1,
      fun z t h1 h2 h3 h4 => hr z t h1 h2 ⟨h3, h4⟩⟩
  obtain ⟨R₀, hR₀, hcone, hdir⟩ := hcol.exists_cone hε hε1
  obtain ⟨w, hw, hwP⟩ : ∃ w : ℂ, ‖w‖ = 1 ∧ w ∉ P := by
    have h1 : (sphere (0 : ℂ) 1).Infinite := by
      refine (isPreconnected_sphere ?_ (0 : ℂ) 1).infinite_of_nontrivial
        ⟨1, by simp, -1, by simp, by norm_num⟩
      rw [Complex.rank_real_complex]
      norm_num
    obtain ⟨w, hw, hwP⟩ := h1.exists_notMem_finite hX₀.1.1
    exact ⟨w, mem_sphere_zero_iff_norm.1 hw, hwP⟩
  obtain ⟨hf, hfr⟩ := isWindow_comp_conical hΨ hb hn hd
  set f := Ψ ∘ conical
  obtain ⟨c, hc, hcd⟩ :=
    exists_normSq_lt ((L.finite_dots X₀).preimage hf.injective.injOn).isCompact
  set R := R₀ + (c + 1)
  have hR : 0 < R := by positivity
  have hRR : R₀ ≤ R := le_add_of_nonneg_right (by positivity)
  have hconeR : IsConeOff w R (f ⁻¹' L.carrier X₀) :=
    ⟨fun q a hq ha => hcone q a ((pow_le_pow_left₀ hR₀.le hRR 2).trans hq) ha,
      fun a ha h => hwP ((hdir w hw a (hRR.trans ha)).1 h)⟩
  have hdots : L.dots X₀ ⊆ f '' {q | normSq q ≤ R ^ 2} := fun p hp => by
    obtain ⟨q, rfl⟩ := hfr (L.dots_subset X₀ hp).2
    refine mem_image_of_mem f ((hcd q hp).le.trans ?_)
    nlinarith
  obtain ⟨𝒞, D, x, E, h𝒞, hDx, hDd, hmem, hE, hspan⟩ := L.exists_lidded hf hτ hw hR hconeR hdots
  set e := f ∘ shell w (R * Real.exp 1)
  have he : Continuous e := hf.contDiff.continuous.comp contDiff_shell.continuous
  have hval : ∀ s : Set 𝒞, Subtype.val '' s ⊆ 𝒞 := fun s => by
    rintro _ ⟨K, -, rfl⟩
    exact K.2
  have hA : ∀ s : Set 𝒞, L.carrier (E (Subtype.val '' s)) = L.carrier (E ∅) := fun s =>
    (hE _ (hval s)).1.trans (hE ∅ (empty_subset 𝒞)).1.symm
  refine ⟨𝒞, L.carrier (E ∅), fun K => e '' D K, fun K => e (x K), fun s => E (Subtype.val '' s),
    fun K => ?_, fun K => ?_, fun K hK => ?_, fun K => mem_image_of_mem e (hDx K K.2).2, hA,
    fun s => ?_, fun X K hK hKi hKX => ?_⟩
  · have := (hDx K K.2).1.contractibleSpace
    exact (isPreconnected_iff_preconnectedSpace.2 inferInstance).image e he.continuousOn
  · rw [(hE ∅ (empty_subset 𝒞)).1]
    exact (image_mono (subset_biUnion_of_mem (u := D) K.2)).trans subset_union_right
  · obtain ⟨h1, K', hK', hu⟩ := contractibleSpace_of_mem_pieces hX₀.2.2.2.1
      (L.isClosed (E ∅)) hε hΨ.continuous hb hcol hw hR hconeR h𝒞 (fun K hK => (hDx K hK).1) hDd
      hmem (hE ∅ (empty_subset 𝒞)).1 hK
    exact ⟨h1, ⟨K', hK'.1⟩, hK'.2, fun K hK => Subtype.ext (hu K ⟨K.2, hK⟩)⟩
  · refine (hE _ (hval s)).2.trans ?_
    rw [image_image, image_image]
  · obtain ⟨W, hW, hWX⟩ := L.exists_squeezed hf hfr hR hconeR hdots hK hKi hKX
    refine AddSubgroup.closure_mono ?_ (hW ▸ hspan W hWX)
    rintro _ ⟨𝒟, h𝒟, n, rfl⟩
    refine ⟨Subtype.val ⁻¹' 𝒟, n, congrArg (fun s => L.cls (τ (E s) n)) ?_⟩
    rw [Subtype.image_preimage_coe, inter_eq_right.2 h𝒟]

/-- **Decorated cobordisms with contractible components.**  Between two curves there is a surface
whose components are contractible, with a marked part in each component, such that all classes are
combinations of classes of this surface with spheres added, where each marked part carries at most
one dot. -/
theorem DecoratedCobordism.exists_lidded {P : Set ℂ} {O O' : EmbeddedCobEll P}
    (X₀ : DecoratedCobordism P O.curve O'.curve)
    {τ : DecoratedCobordism P O.curve O'.curve → ℕ → DecoratedCobordism P O.curve O'.curve}
    (hτ : ∀ (E W : DecoratedCobordism P O.curve O'.curve) (b : ℂ × ℝ → ℂ × ℝ),
      IsWindow (interior solidCylinder) b → IsCompact (b ⁻¹' (localTheory O O').carrier W) →
        (localTheory O O').LooksLike b ∅ ∅ E → (localTheory O O').AgreeOff b W E →
          (localTheory O O').cls W ∈
            AddSubgroup.closure (range fun n => (localTheory O O').cls (τ E n))) :
    ∃ (ι : Type) (A : Set (ℂ × ℝ)) (D : ι → Set (ℂ × ℝ)) (x : ι → ℂ × ℝ)
      (E : Set ι → DecoratedCobordism P O.curve O'.curve), (∀ i, IsPreconnected (D i)) ∧
        (∀ i, D i ⊆ A) ∧ (∀ K ∈ pieces A, ContractibleSpace K ∧ ∃! i, D i ⊆ K) ∧
        (∀ i, x i ∈ D i) ∧ (∀ s, (E s).surface = A) ∧ (∀ s, (E s).dots = x '' s) ∧
        ∀ X, EmbeddedCobEll.homMk X ∈
          AddSubgroup.closure {v : O ⟶ O' | ∃ s n, EmbeddedCobEll.homMk (τ (E s) n) = v} := by
  obtain ⟨ι, A, D, x, E, h1, h2, h3, h4, h5, h6, h7⟩ :=
    (localTheory O O').exists_lidded_of_isCobordism X₀.isCobordism X₀.isVertical hτ
  refine ⟨ι, A, D, x, E, h1, h2, h3, h4, h5, h6, fun X => ?_⟩
  obtain ⟨Y, K, hXY, hK, hKi, hKX⟩ := X.exists_isotopic_eq_off X₀
  rw [EmbeddedCobEll.homMk_eq_of_isotopic hXY]
  exact h7 Y K hK hKi hKX

end ComparisonTheorems.WehrliEmbedded
