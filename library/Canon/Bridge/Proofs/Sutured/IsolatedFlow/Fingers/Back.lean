/-
A side flow carried back along a family of signs, with the slab over which it extends a flow.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Edge
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Extension
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Family
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.FingerFamily
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.KeptSigns
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Transport

/-!
# Carrying a flow back along fingers

While a sign moves transversally on the edge of a fixed side, diffeomorphisms follow it.  The last
of them, or its inverse, carries a side flow for one end of the family to one for the other, and
with it the isolated states and the extension over a slab.  The diffeomorphism is kept in sight:
it is the end of a motion which keeps the side, so what is read on the flow is only composed
with it.

## Main results

* `Canon.Sutured.exists_motion_of_signFamily`
* `Canon.Sutured.SideFlow.carry`, `Canon.Sutured.SideFlow.IsIsolated.carry`
* `Canon.Sutured.SideFlow.IsSlabExtension.carry`
* `Canon.Sutured.Piece.IsFingerFamily.exists_back`
-/

noncomputable section

open Set Filter Topology Function Module
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]

/-- While a sign moves transversally on the edge of a side, diffeomorphisms that start at the
identity keep the side and follow the sign, and fix a given closed set off the edge; the last
preserves orientation. -/
theorem exists_motion_of_signFamily [PreconnectedSpace N] (o : Manifold.Orientation (𝓡 3) N)
    {h : N → ℝ} (hh : Chartwise.IsCompactSide h) {S : ℝ → N → ℝ}
    (hS : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × N => S p.1 p.2)
    (ht : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, h x = 0 → S t x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, S t y)) x))
    {C : Set N} (hC : IsClosed C) (hC0 : ∀ x ∈ C, h x ≠ 0) :
    ∃ e : ℝ → (N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N), Continuous (fun p : ℝ × N => e p.1 p.2) ∧
      Continuous (fun p : ℝ × N => (e p.1).symm p.2) ∧
      (∀ x, e 0 x = x) ∧ (∀ r, ∀ x ∈ C, e r x = x) ∧ o.Preserves o (e 1) ∧
      ∀ r ∈ Icc (0 : ℝ) 1, ∀ x, (0 < h (e r x) ↔ 0 < h x) ∧ (h (e r x) = 0 ↔ h x = 0) ∧
        (h x = 0 → (0 < S r (e r x) ↔ 0 < S 0 x) ∧ (S r (e r x) = 0 ↔ S 0 x = 0)) := by
  rcases isEmpty_or_nonempty N with hN | hN
  · exact ⟨fun _ => Diffeomorph.refl (𝓡 3) N ∞, continuous_snd, continuous_snd, fun x => rfl,
      fun _ _ _ => rfl, fun x => isEmptyElim x, fun _ _ x => isEmptyElim x⟩
  obtain ⟨x₀, hx₀⟩ := (dense_setOf_ne_zero hh.regular).nonempty
  have hU : IsOpen {x | h x ≠ 0} := isOpen_ne_fun hh.contMDiff.continuous continuous_const
  obtain ⟨K, hK, hKc, hKU⟩ := exists_mem_nhds_isClosed_subset (hU.mem_nhds hx₀)
  have hhp : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × N => h p.2 :=
    hh.contMDiff.comp contMDiff_snd
  have hSs : ∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (S t) := fun t =>
    hS.comp (contMDiff_const.prodMk contMDiff_id)
  obtain ⟨e, hec, hec', he0, heoff, heZ⟩ := exists_motion_of_family (M := N) (ι := Fin 2)
    (σ := ![fun p => h p.2, fun p => S p.1 p.2])
    (Z := ![{p | h p.2 = 0}, {p | h p.2 = 0 ∧ S p.1 p.2 = 0}])
    (L := {x | h x = 0}) (W := (K ∪ C)ᶜ)
    (fun i => by fin_cases i <;> [exact hhp; exact hS])
    (fun i => by
      fin_cases i
      · exact isClosed_eq hhp.continuous continuous_const
      · exact (isClosed_eq hhp.continuous continuous_const).inter
          (isClosed_eq hS.continuous continuous_const))
    (isClosed_eq hh.contMDiff.continuous continuous_const).isCompact (hKc.union hC).isOpen_compl
    (fun x hx hxK => hxK.elim (fun h1 => hKU h1 hx) fun h1 => hC0 x h1 hx)
    (fun i p hp _ => by fin_cases i <;> [exact hp; exact hp.1])
    (fun i p hp _ => by fin_cases i <;> [exact hp; exact hp.2])
    (fun r hr x hx v => by
      have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) h x :=
        (hh.contMDiff x).mdifferentiableAt (by simp)
      by_cases hs : S r x = 0
      · obtain ⟨w, hw0, hw1⟩ := (surjective_mfderiv_pair_iff hd
          ((hSs r x).mdifferentiableAt (by simp))).1 (ht r hr x hx hs) (v 0) (v 1)
        exact ⟨w, fun i _ => by fin_cases i <;> [exact hw0; exact hw1]⟩
      · let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x
        obtain ⟨w, hw⟩ := LinearMap.surjective (f := D.toLinearMap) (fun e =>
          hh.regular x hx (ContinuousLinearMap.ext fun u => LinearMap.congr_fun e u)) (v 0)
        exact ⟨w, fun i hi => by fin_cases i <;> [exact hw; exact absurd hi.2 hs]⟩)
    (fun i p hp _ => Eventually.of_forall fun q hq => by
      fin_cases i
      · exact hq 0 hp
      · exact ⟨hq 0 hp.1, hq 1 hp⟩)
  have hfix : ∀ᶠ x in 𝓝 x₀, e 1 x = x :=
    eventually_of_mem hK fun x hx => heoff 1 x (not_not_intro (Or.inl hx))
  refine ⟨e, hec, hec', he0, fun r x hx => heoff r x (not_not_intro (Or.inr hx)),
    preserves_of_eventually_eq_id o (e 1) hfix, fun r hr x => ?_⟩
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, t * r ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨mul_nonneg ht.1 hr.1, mul_le_one₀ ht.2 hr.1 hr.2⟩
  have hz : ∀ t ∈ Icc (0 : ℝ) 1, h (e t x) = 0 ↔ h x = 0 := fun t ht => heZ t ht 0 x
  have hz' : ∀ t ∈ Icc (0 : ℝ) 1,
      (h (e t x) = 0 ∧ S t (e t x) = 0) ↔ (h x = 0 ∧ S 0 x = 0) := fun t ht => heZ t ht 1 x
  have hcurve : Continuous fun t => e (t * r) x :=
    hec.comp ((continuous_id.mul continuous_const).prodMk continuous_const)
  refine ⟨?_, hz r hr, fun hx => ⟨?_, ?_⟩⟩
  · have := pos_iff_of_zero_iff (g := fun t => h (e (t * r) x))
      (hh.contMDiff.continuous.comp hcurve).continuousOn fun t ht => by
        rw [hz _ (hmem t ht), zero_mul, he0]
    simpa [he0] using this
  · have := pos_iff_of_zero_iff (g := fun t => S (t * r) (e (t * r) x))
      (hS.continuous.comp ((continuous_id.mul continuous_const).prodMk hcurve)).continuousOn
      fun t ht => by
        have h2 := hz' _ (hmem t ht)
        rw [(hz _ (hmem t ht)).2 hx, hx] at h2
        simpa [he0] using h2
    simpa [he0] using this
  · have h2 := hz' r hr
    rw [(hz r hr).2 hx, hx] at h2
    simpa using h2

namespace SideFlow

variable {o : Manifold.Orientation (𝓡 3) N} {h s h₀ s₀ : N → ℝ} (F : SideFlow o h s)

omit [T2Space N] [CompactSpace N] in
/-- The points forced to have multiplicity zero in the image. -/
theorem forcedZero_map (Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (hΦ : o.Preserves o Φ)
    (hh : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ) h) (hs : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ) s) (S : Set N) :
    (F.map Φ hΦ hh hs).forcedZero (Φ '' S) = Φ '' F.forcedZero S := by
  have hinj : Injective (Φ : N → N) := Φ.injective
  ext y
  obtain ⟨x, rfl⟩ : ∃ x, Φ x = y := ⟨Φ.symm y, Φ.apply_symm_apply y⟩
  simp only [forcedZero, regular_map, hinj.mem_set_image, mem_ofPred_eq]
  refine and_congr_right fun hx => ?_
  have hcomp : connectedComponentIn (Φ '' F.regular) (Φ x) =
      Φ '' connectedComponentIn F.regular x :=
    (Φ.toHomeomorph.image_connectedComponentIn hx).symm
  have hclo : closure (Φ '' connectedComponentIn F.regular x) =
      Φ '' closure (connectedComponentIn F.regular x) :=
    (Φ.toHomeomorph.image_closure _).symm
  rw [hcomp, ← image_inter hinj, image_nonempty, hclo]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨q, hq, hq', w, hw, rfl⟩
    exact ⟨w, by simpa using hq, by simpa using hq', hw⟩
  · rintro ⟨q, hq, hq', hw⟩
    exact ⟨Φ q, by simpa using hq, by simpa using hq', q, hw, rfl⟩

omit [T2Space N] [CompactSpace N] in
/-- The wide regular set of the image. -/
theorem wideRegular_map (Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (hΦ : o.Preserves o Φ)
    (hh : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ) h) (hs : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ) s) {d m : ℕ}
    (lo hi : SlabIndex d m ≃ Fin F.size) :
    (F.map Φ hΦ hh hs).wideRegular lo hi = Φ '' F.wideRegular lo hi := by
  have hinj : Injective (Φ : N → N) := Φ.injective
  ext y
  obtain ⟨x, rfl⟩ : ∃ x, Φ x = y := ⟨Φ.symm y, Φ.apply_symm_apply y⟩
  have hu : ∀ p, Φ x ∈ unstableIn (h ∘ Φ.symm) (fieldImage Φ F.field) (Φ p) ↔
      x ∈ unstableIn h F.field p := fun p => by rw [unstableIn_fieldImage, hinj.mem_set_image]
  have hs' : ∀ p, Φ x ∈ stableIn (h ∘ Φ.symm) (fieldImage Φ F.field) (Φ p) ↔
      x ∈ stableIn h F.field p := fun p => by rw [stableIn_fieldImage, hinj.mem_set_image]
  rw [hinj.mem_set_image]
  refine and_congr (by simp) (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
  · exact forall_congr' fun i => (hs' (F.low i)).not
  · exact forall_congr' fun j => (hu (F.high j)).not
  · exact forall_congr' fun k => imp_congr (hu (F.low (lo k))) Iff.rfl
  · exact forall_congr' fun k => imp_congr (hs' (F.high (hi k))) Iff.rfl

omit [T2Space N] [CompactSpace N] in
/-- The points of the image joined to the sheet or to the sutures. -/
theorem flatZero_map (Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (hΦ : o.Preserves o Φ)
    (hh : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ) h) (hs : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ) s) {d m : ℕ}
    (lo hi : SlabIndex d m ≃ Fin F.size) (S : Set N) :
    (F.map Φ hΦ hh hs).flatZero lo hi (Φ '' S) = Φ '' F.flatZero lo hi S := by
  have hinj : Injective (Φ : N → N) := Φ.injective
  ext y
  obtain ⟨x, rfl⟩ : ∃ x, Φ x = y := ⟨Φ.symm y, Φ.apply_symm_apply y⟩
  have hw := F.wideRegular_map Φ hΦ hh hs lo hi
  rw [hinj.mem_set_image]
  refine (and_congr (by rw [hw, hinj.mem_set_image]) Iff.rfl).trans (and_congr_right fun hx => ?_)
  have hcomp : connectedComponentIn ((F.map Φ hΦ hh hs).wideRegular lo hi) (Φ x) =
      Φ '' connectedComponentIn (F.wideRegular lo hi) x := by
    rw [hw]
    exact (Φ.toHomeomorph.image_connectedComponentIn hx).symm
  have hclo : closure (Φ '' connectedComponentIn (F.wideRegular lo hi) x) =
      Φ '' closure (connectedComponentIn (F.wideRegular lo hi) x) :=
    (Φ.toHomeomorph.image_closure _).symm
  rw [hcomp, regular_map, ← image_inter hinj, ← image_inter hinj, image_nonempty, hclo]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨q, hq, hq', w, hw, rfl⟩
    exact ⟨w, by simpa using hq, by simpa using hq', hw⟩
  · rintro ⟨q, hq, hq', hw⟩
    exact ⟨Φ q, by simpa using hq, by simpa using hq', q, hw, rfl⟩

omit [T2Space N] [CompactSpace N] in
/-- An extension over a slab is carried by an orientation preserving diffeomorphism. -/
theorem IsSlabExtension.map {F₀ : SideFlow o h₀ s₀} {S : Set N} {m : ℕ}
    {lo hi : SlabIndex F₀.size m ≃ Fin F.size} (E : F.IsSlabExtension F₀ S lo hi)
    (Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (hΦ : o.Preserves o Φ) (hh : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ) h)
    (hs : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ) s) (hh₀ : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ) h₀)
    (hs₀ : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ) s₀) :
    (F.map Φ hΦ hh hs).IsSlabExtension (F₀.map Φ hΦ hh₀ hs₀) (Φ '' S) lo hi := by
  have hinj : Injective (Φ : N → N) := Φ.injective
  have hmem : ∀ y, ∃ x, Φ x = y := fun y => ⟨Φ.symm y, Φ.apply_symm_apply y⟩
  have hnhds : ∀ (A : Set N) q, 𝓝[Φ '' A] (Φ q) = Filter.map Φ (𝓝[A] q) := fun A q =>
    (Φ.toHomeomorph.isEmbedding.map_nhdsWithin_eq A q).symm
  have hconn : ∀ i j : Fin F.size,
      (F.map Φ hΦ hh hs).connection i j = Φ '' F.connection i j := connection_map Φ F hΦ hh hs
  have hdisj : ∀ (x : Set N) (i j : Fin F.size),
      Disjoint (Φ '' x) ((F.map Φ hΦ hh hs).connection i j) ↔ Disjoint x (F.connection i j) :=
    fun x i j => by rw [hconn, disjoint_image_iff hinj]
  exact
    { side := fun y hy => by
        obtain ⟨x, rfl⟩ := hmem y
        simpa using E.side x (by simpa using hy)
      field_eq := fun y hy => by
        obtain ⟨x, rfl⟩ := hmem y
        show fieldImage Φ F.field (Φ x) = fieldImage Φ F₀.field (Φ x)
        rw [fieldImage_apply, fieldImage_apply, E.field_eq x (by simpa using hy)]
      height_edge := fun y hy => E.height_edge (Φ.symm y) hy
      low_child := fun i => congrArg Φ (E.low_child i)
      high_child := fun j => congrArg Φ (E.high_child j)
      off_cut := fun z y hy => by
        obtain ⟨x, rfl⟩ := hmem y
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := E.off_cut z x (by simpa using hy)
        have hu : ∀ p, x ∉ unstableIn h F.field p →
            Φ x ∉ unstableIn (h ∘ Φ.symm) (fieldImage Φ F.field) (Φ p) := fun p hx hx' => by
          rw [unstableIn_fieldImage] at hx'
          exact hx (hinj.mem_set_image.1 hx')
        have hst : ∀ p, x ∉ stableIn h F.field p →
            Φ x ∉ stableIn (h ∘ Φ.symm) (fieldImage Φ F.field) (Φ p) := fun p hx hx' => by
          rw [stableIn_fieldImage] at hx'
          exact hx (hinj.mem_set_image.1 hx')
        exact ⟨hu _ h1, hst _ h2, hst _ h3, hu _ h4, hst _ h5, hu _ h6⟩
      low_mid := fun z j hj => E.low_mid z j
        (image_nonempty.1 ((congrArg Set.Nonempty (hconn _ _)).mp hj))
      high_mid := fun z i hi' => E.high_mid z i
        (image_nonempty.1 ((congrArg Set.Nonempty (hconn _ _)).mp hi'))
      middle := fun z => (congrArg IsConnected (hconn _ _)).mpr
        ((E.middle z).image _ Φ.continuous.continuousOn)
      below := fun z => (congrArg IsConnected (hconn _ _)).mpr
        ((E.below z).image _ Φ.continuous.continuousOn)
      above := fun z => (congrArg IsConnected (hconn _ _)).mpr
        ((E.above z).image _ Φ.continuous.continuousOn)
      pattern := fun x y D hx hy hD hpos hmid => by
        have hsurj : Surjective (Φ : N → N) := Φ.surjective
        obtain ⟨x, rfl⟩ := hsurj.image_surjective x
        obtain ⟨y, rfl⟩ := hsurj.image_surjective y
        rw [regular_map] at hpos ⊢
        obtain ⟨h1, h2⟩ := E.pattern x y (D ∘ Φ) ((isState_map_iff Φ F hΦ hh hs).1 hx)
          ((isState_map_iff Φ F hΦ hh hs).1 hy) (IsDomain.of_map Φ F hΦ hh hs hD)
          (fun q hq => hpos _ (mem_image_of_mem Φ hq))
          (hmid.imp (fun hm z => (hdisj x _ _).1 (hm z)) fun hm z => (hdisj y _ _).1 (hm z))
        refine ⟨?_, fun z => ⟨(hdisj x _ _).2 (h2 z).1, (hdisj y _ _).2 (h2 z).2⟩⟩
        rw [← image_inter hinj]
        rintro _ ⟨q, hq, rfl⟩
        exact h1 q hq
      outer_low := fun z => by
        obtain ⟨q, hq, hne, hev⟩ := E.outer_low z
        refine ⟨Φ q, ?_, hinj.ne hne, ?_⟩
        · simp only [SideFlow.map, comp_apply, unstableIn_fieldImage]
          exact mem_image_of_mem Φ hq
        · rw [regular_map, forcedZero_map, hnhds, eventually_map]
          exact hev.mono fun r hr => mem_image_of_mem Φ hr
      outer_high := fun z => by
        obtain ⟨q, hq, hne, hev⟩ := E.outer_high z
        refine ⟨Φ q, ?_, hinj.ne hne, ?_⟩
        · simp only [SideFlow.map, comp_apply, stableIn_fieldImage]
          exact mem_image_of_mem Φ hq
        · rw [regular_map, forcedZero_map, hnhds, eventually_map]
          exact hev.mono fun r hr => mem_image_of_mem Φ hr
      suture := fun y hy hy' => by
        obtain ⟨q, rfl⟩ := hmem y
        exact (congrArg (fun A => Φ q ∈ A) (F.flatZero_map Φ hΦ hh hs lo hi S)).mpr
          (mem_image_of_mem Φ (E.suture q (by simpa using hy) (by simpa using hy')))
      between := fun y hy hy' => by
        rw [regular_map] at hy
        obtain ⟨r, hr, rfl⟩ := hy
        refine (E.between r hr (by simpa using hy')).imp (fun h1 => ?_) ?_
        · exact (congrArg (fun A => Φ r ∈ A) (F.flatZero_map Φ hΦ hh hs lo hi S)).mpr
            (mem_image_of_mem Φ h1)
        · rintro ⟨w, hw, hw'⟩
          refine ⟨Φ w, ?_, by simpa using hw'⟩
          refine (congrArg (fun A => Φ w ∈ connectedComponentIn A (Φ r))
            (F.wideRegular_map Φ hΦ hh hs lo hi)).mpr ?_
          rw [show connectedComponentIn (Φ '' F.wideRegular lo hi) (Φ r) =
              Φ '' connectedComponentIn (F.wideRegular lo hi) r from
              (Φ.toHomeomorph.image_connectedComponentIn
                (connectedComponentIn_nonempty_iff.1 ⟨w, hw⟩)).symm]
          exact mem_image_of_mem Φ hw }

variable {h' s' : N → ℝ}

omit [T2Space N] [CompactSpace N] in
/-- An extension over a slab depends on the side and on the signs on its edge. -/
theorem IsSlabExtension.ofEdge {F₀ : SideFlow o h₀ s₀} {S : Set N} {m : ℕ}
    {lo hi : SlabIndex F₀.size m ≃ Fin F.size} (E : F.IsSlabExtension F₀ S lo hi)
    (hpos : ∀ x, 0 < h x ↔ 0 < h' x) (hzero : ∀ x, h x = 0 ↔ h' x = 0)
    (hsign : ∀ x, h x = 0 → (0 < s x ↔ 0 < s' x) ∧ (s x = 0 ↔ s' x = 0))
    (hedge : ∃ c : N → ℝ, Continuous c ∧
      ∀ x, h' x = 0 → 0 < c x ∧ rateAlong F.field h' x = -(c x * s' x))
    (hrate : ∀ x, h' x = 0 → s' x = 0 → 0 < rateAlong F.field s' x) :
    (F.ofEdge hpos hzero hsign hedge hrate).IsSlabExtension F₀ S lo hi := by
  have hfz : (F.ofEdge hpos hzero hsign hedge hrate).forcedZero S = F.forcedZero S := by
    ext q
    simp only [forcedZero, regular_ofEdge, mem_ofPred_eq]
    refine and_congr_right fun _ => or_congr Iff.rfl (exists_congr fun x => ⟨?_, ?_⟩)
    · rintro ⟨h1, h2, h3⟩
      exact ⟨(hzero x).2 h1, (hsign x ((hzero x).2 h1)).2.2 h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨(hzero x).1 h1, (hsign x h1).2.1 h2, h3⟩
  obtain ⟨hun, hst⟩ := discs_congr hpos F.field
  have hmu : ∀ p x, x ∈ unstableIn h F.field p ↔ x ∈ unstableIn h' F.field p :=
    fun p x => by rw [hun]
  have hms : ∀ p x, x ∈ stableIn h F.field p ↔ x ∈ stableIn h' F.field p :=
    fun p x => by rw [hst]
  have hconn : ∀ i j : Fin F.size,
      (F.ofEdge hpos hzero hsign hedge hrate).connection i j = F.connection i j := fun i j =>
    congrFun (congrFun (F.connection_ofEdge hpos hzero hsign hedge hrate) i) j
  have hwide : (F.ofEdge hpos hzero hsign hedge hrate).wideRegular lo hi = F.wideRegular lo hi := by
    ext x
    refine and_congr (hpos x).symm (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
    · exact forall_congr' fun i => (hms (F.low i) x).not.symm
    · exact forall_congr' fun j => (hmu (F.high j) x).not.symm
    · exact forall_congr' fun k => imp_congr (hmu (F.low (lo k)) x).symm Iff.rfl
    · exact forall_congr' fun k => imp_congr (hms (F.high (hi k)) x).symm Iff.rfl
  have hflat : (F.ofEdge hpos hzero hsign hedge hrate).flatZero lo hi S = F.flatZero lo hi S := by
    ext r
    refine and_congr (by rw [hwide]) (or_congr (by rw [hwide, regular_ofEdge]) ?_)
    refine exists_congr fun x => ?_
    rw [hwide]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨(hzero x).2 h1, (hsign x ((hzero x).2 h1)).2.2 h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨(hzero x).1 h1, (hsign x h1).2.1 h2, h3⟩
  exact
    { side := fun x hx => (hpos x).1 (E.side x hx)
      field_eq := E.field_eq
      height_edge := E.height_edge
      low_child := E.low_child
      high_child := E.high_child
      off_cut := fun z x hx => by
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := E.off_cut z x hx
        exact ⟨(hmu _ _).not.1 h1, (hms _ _).not.1 h2, (hms _ _).not.1 h3, (hmu _ _).not.1 h4,
          (hms _ _).not.1 h5, (hmu _ _).not.1 h6⟩
      low_mid := fun z j hj => E.low_mid z j ((congrArg Set.Nonempty (hconn _ _)).mp hj)
      high_mid := fun z i hi' => E.high_mid z i ((congrArg Set.Nonempty (hconn _ _)).mp hi')
      middle := fun z => (congrArg IsConnected (hconn _ _)).mpr (E.middle z)
      below := fun z => (congrArg IsConnected (hconn _ _)).mpr (E.below z)
      above := fun z => (congrArg IsConnected (hconn _ _)).mpr (E.above z)
      pattern := fun x y D hx hy hD hp hmid => by
        rw [regular_ofEdge] at hp ⊢
        have hdisj : ∀ (a : Set N) (i j : Fin F.size),
            Disjoint a ((F.ofEdge hpos hzero hsign hedge hrate).connection i j) ↔
              Disjoint a (F.connection i j) := fun a i j => by rw [hconn]
        exact E.pattern x y D ((F.isState_ofEdge_iff hpos hzero hsign hedge hrate).1 hx)
          ((F.isState_ofEdge_iff hpos hzero hsign hedge hrate).1 hy)
          (IsDomain.of_ofEdge F hpos hzero hsign hedge hrate hD) hp
          (hmid.imp (fun hm z => (hdisj x _ _).1 (hm z)) fun hm z => (hdisj y _ _).1 (hm z))
          |>.imp id fun h2 z => ⟨(hdisj x _ _).2 (h2 z).1, (hdisj y _ _).2 (h2 z).2⟩
      outer_low := fun z => by
        rw [regular_ofEdge, hfz]
        obtain ⟨q, hq, hne, hev⟩ := E.outer_low z
        exact ⟨q, (hmu _ _).1 hq, hne, hev⟩
      outer_high := fun z => by
        rw [regular_ofEdge, hfz]
        obtain ⟨q, hq, hne, hev⟩ := E.outer_high z
        exact ⟨q, (hms _ _).1 hq, hne, hev⟩
      suture := fun q hq hq' => hflat ▸ E.suture q hq hq'
      between := fun r hr hr' => by
        rw [regular_ofEdge] at hr
        rw [hflat, hwide]
        exact E.between r hr hr' }

section

variable (Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (hΦ : o.Preserves o Φ) (hh : Chartwise.IsCompactSide h)
  (hh' : Chartwise.IsCompactSide h') (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s)
  (hs' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s')
  (ht : ∀ x, h x = 0 → s x = 0 →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, s y)) x))
  (ht' : ∀ x, h' x = 0 → s' x = 0 →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h' y, s' y)) x))
  (hpos : ∀ x, 0 < h' (Φ x) ↔ 0 < h x) (hzero : ∀ x, h' (Φ x) = 0 ↔ h x = 0)
  (hsign : ∀ x, h x = 0 → (0 < s' (Φ x) ↔ 0 < s x) ∧ (s' (Φ x) = 0 ↔ s x = 0))

include hΦ hh hh' hs hs' ht ht' hpos hzero hsign in
/-- The rates of a carried flow at the second side and sign. -/
theorem rate_carry :
    (∃ c : N → ℝ, Continuous c ∧ ∀ x, h' x = 0 →
      0 < c x ∧ rateAlong (fieldImage Φ F.field) h' x = -(c x * s' x)) ∧
    ∀ x, h' x = 0 → s' x = 0 → 0 < rateAlong (fieldImage Φ F.field) s' x := by
  have hbij : ∀ y, Bijective (differential (𝓡 3) (𝓡 3) Φ.symm y) := fun y =>
    bijective_differential (Φ.symm.isLocalDiffeomorph y) (by simp)
  have hc : Chartwise.IsCompactSide (h ∘ Φ.symm) := ⟨hh.contMDiff.comp Φ.symm.contMDiff,
    fun x hx hd => hh.regular _ hx (ContinuousLinearMap.ext fun w => by
      obtain ⟨u, rfl⟩ := (hbij x).2 w
      rw [mfderiv_comp x ((hh.contMDiff _).mdifferentiableAt (by simp))
        (Φ.symm.mdifferentiable (by simp) x)] at hd
      exact DFunLike.congr_fun hd u),
    (isClosed_le continuous_const (hh.contMDiff.continuous.comp Φ.symm.continuous)).isCompact⟩
  refine (F.map Φ hΦ (hh.contMDiff.mdifferentiable (by simp))
    (hs.mdifferentiable (by simp))).rate_of_congr hc hh' (Set.ext fun y => ?_) (fun y hy => ?_)
    (hs.comp Φ.symm.contMDiff) hs' (fun y hy hy' => ?_) ht'
  · have h1 := hpos (Φ.symm y)
    have h2 := hzero (Φ.symm y)
    rw [Φ.apply_symm_apply] at h1 h2
    simp only [mem_ofPred_eq, comp_apply, le_iff_lt_or_eq, eq_comm (a := (0 : ℝ)), h1, h2]
  · have := hsign (Φ.symm y) hy
    rw [Φ.apply_symm_apply] at this
    exact ⟨this.1.symm, this.2.symm⟩
  · have hpair : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, s y)) (Φ.symm y) :=
      ((hh.contMDiff _).mdifferentiableAt (by simp)).prodMk_space
        ((hs _).mdifferentiableAt (by simp))
    rw [show (fun y => ((h ∘ Φ.symm) y, (s ∘ Φ.symm) y)) = (fun y => (h y, s y)) ∘ Φ.symm from rfl,
      mfderiv_comp y hpair (Φ.symm.mdifferentiable (by simp) y)]
    exact (ht _ hy hy').comp (hbij y).2

/-- The flow carried by a diffeomorphism that takes the side and the signs on its edge to those of
a second side and sign. -/
def carry : SideFlow o h' s' :=
  (F.map Φ hΦ (hh.contMDiff.mdifferentiable (by simp)) (hs.mdifferentiable (by simp))).ofEdge
    (fun y => by simpa using (hpos (Φ.symm y)).symm)
    (fun y => by simpa using (hzero (Φ.symm y)).symm)
    (fun y hy => by
      have := hsign (Φ.symm y) hy
      rw [Φ.apply_symm_apply] at this
      exact ⟨this.1.symm, this.2.symm⟩)
    (F.rate_carry Φ hΦ hh hh' hs hs' ht ht' hpos hzero hsign).1
    (F.rate_carry Φ hΦ hh hh' hs hs' ht ht' hpos hzero hsign).2

/-- The image of an isolated state is isolated for the carried flow. -/
theorem IsIsolated.carry {x : Set N} (hx : F.IsIsolated x) :
    (F.carry Φ hΦ hh hh' hs hs' ht ht' hpos hzero hsign).IsIsolated (Φ '' x) :=
  IsIsolated.ofEdge _ _ _ _ _ _ (hx.map Φ F hΦ _ _)

/-- The carried flow extends the image of the flow of the cut over the image of the slab. -/
theorem IsSlabExtension.carry {F₀ : SideFlow o h₀ s₀} {S : Set N} {m : ℕ}
    {lo hi : SlabIndex F₀.size m ≃ Fin F.size} (E : F.IsSlabExtension F₀ S lo hi)
    (hh₀ : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ) h₀) (hs₀ : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ) s₀) :
    (F.carry Φ hΦ hh hh' hs hs' ht ht' hpos hzero hsign).IsSlabExtension
      (F₀.map Φ hΦ hh₀ hs₀) (Φ '' S) lo hi :=
  IsSlabExtension.ofEdge _ (IsSlabExtension.map F E Φ hΦ _ _ hh₀ hs₀) _ _ _ _ _

end

end SideFlow

namespace Piece

variable [PreconnectedSpace N] {P : Piece N} {φ : N → ℂ}

/-- **Back along fingers.** Let `s` have on the edge the signs of the start of a finger family,
and let the family end in `T 1`.  A motion that starts at the identity, keeps the side and fixes
a given closed set off the edge ends in an orientation preserving diffeomorphism along which every
flow for `T 1` is carried to one for `s`. -/
theorem IsFingerFamily.exists_back {T : ℝ → N → ℝ} (hT : P.IsFingerFamily φ T)
    (o : Manifold.Orientation (𝓡 3) N) {s : N → ℝ}
    (hsign : ∀ x, P.height x = 0 → (0 < s x ↔ 0 < T 0 x) ∧ (s x = 0 ↔ T 0 x = 0))
    {C : Set N} (hC : IsClosed C) (hC0 : ∀ x ∈ C, P.height x ≠ 0) :
    ∃ e : ℝ → (N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N), Continuous (fun p : ℝ × N => e p.1 p.2) ∧
      Continuous (fun p : ℝ × N => (e p.1).symm p.2) ∧
      (∀ x, e 0 x = x) ∧ (∀ r, ∀ x ∈ C, e r x = x) ∧ o.Preserves o (e 1) ∧
      (∀ r ∈ Icc (0 : ℝ) 1, ∀ x, (0 < P.height (e r x) ↔ 0 < P.height x) ∧
        (P.height (e r x) = 0 ↔ P.height x = 0)) ∧
      ∀ x, P.height x = 0 → (0 < s (e 1 x) ↔ 0 < T 1 x) ∧ (s (e 1 x) = 0 ↔ T 1 x = 0) := by
  obtain ⟨e, hec, hec', he0, heC, he1, hall⟩ := exists_motion_of_signFamily o P.isCompactSide
    (S := fun t => T (1 - t))
    (hT.contMDiff.comp (((contMDiff_const (c := (1 : ℝ))).sub contMDiff_fst).prodMk contMDiff_snd))
    (fun t _ => hT.transverse (1 - t)) hC hC0
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine ⟨e, hec, hec', he0, heC, he1, fun r hr x => ⟨(hall r hr x).1, (hall r hr x).2.1⟩, fun x hx => ?_⟩
  have h := (hall 1 h1m x).2.2 hx
  have hex := (hall 1 h1m x).2.1.2 hx
  simp only [sub_self, sub_zero] at h
  exact ⟨(hsign _ hex).1.trans h.1, (hsign _ hex).2.trans h.2⟩

end Piece

end Canon.Sutured

end
