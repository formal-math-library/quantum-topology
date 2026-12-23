/-
Two parametrisations of one link of a marked surface differ by changes of parameters.
-/
import Canon.Bridge.Proofs.Skein.Marked.Curves
import Canon.Bridge.Proofs.Skein.Marked.Normals
import Canon.Bridge.Proofs.Skein.Marked.Untwisted
import Canon.Lemmas.Skein.TanglePieceCount
import Canon.Lemmas.Skein.RelFibred.CoreMatching
import Canon.Lemmas.Skein.Wall.Reparam

/-!
# Parametrisations of one link

Two parametrisations of one link of a marked surface have the same annuli, and their rectangles
are the same sets up to numbering, each read in the other's parameters.  The same change of
parameters may be made in every link with rectangles numbered likewise, and it keeps goodness.

## Main results

* `Skein.MarkedBridge.RectChange`: a change of parameters of the rectangle.
* `Skein.MarkedBridge.exists_rectChange`: two parametrisations of one link differ by such changes.
* `Skein.MarkedBridge.isMarkedLinkParam_comp_rectChange`, `Skein.MarkedBridge.isGood_comp`: links
  in new parameters.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Skein.MarkedBridge

/-- A change of parameters of the rectangle that carries the ends onto ends, in either order and
in either direction. -/
structure RectChange (Λ : ℝ × ℝ → ℝ × ℝ) : Prop where
  /-- It is smooth on the rectangle. -/
  contDiffOn : ContDiffOn ℝ ∞ Λ bandRect
  /-- It maps the rectangle into itself. -/
  mapsTo : MapsTo Λ bandRect bandRect
  /-- It is injective on the rectangle. -/
  injOn : InjOn Λ bandRect
  /-- It is onto the rectangle. -/
  surjOn : SurjOn Λ bandRect bandRect
  /-- Its differential is injective on the rectangle. -/
  immersion : ∀ p ∈ bandRect, Injective (fderivWithin ℝ Λ bandRect p)
  /-- Exactly the ends go to the ends. -/
  end_iff : ∀ p ∈ bandRect, (Λ p).1 = 0 ∨ (Λ p).1 = 1 ↔ p.1 = 0 ∨ p.1 = 1

/-- The points of one end go to one end. -/
theorem RectChange.end_fst {Λ : ℝ × ℝ → ℝ × ℝ} (hΛ : RectChange Λ) {t : ℝ}
    (ht : t = 0 ∨ t = 1) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    (Λ (t, s)).1 = (Λ (t, 0)).1 := by
  have hm : ∀ u ∈ Icc (-1 : ℝ) 1, ((t, u) : ℝ × ℝ) ∈ bandRect := fun u hu =>
    mem_bandRect_end ht hu
  refine eq_of_continuousOn_of_forall_exists_intCast isPreconnected_Icc
    (continuous_fst.comp_continuousOn (hΛ.contDiffOn.continuousOn.comp (by fun_prop) hm))
    (fun u hu => ?_) hs ⟨by norm_num, zero_le_one⟩
  rcases (hΛ.end_iff _ (hm u hu)).2 ht with h | h
  · exact ⟨0, by simpa using h⟩
  · exact ⟨1, by simpa using h⟩

/-- The two ends go to different ends. -/
theorem RectChange.end_inj {Λ : ℝ × ℝ → ℝ × ℝ} (hΛ : RectChange Λ) {t t' : ℝ}
    (ht : t = 0 ∨ t = 1) (ht' : t' = 0 ∨ t' = 1) (he : (Λ (t, 0)).1 = (Λ (t', 0)).1) :
    t = t' := by
  by_contra hne
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  have hend := (hΛ.end_iff _ (mem_bandRect_end ht h0)).2 ht
  have hd : 1 - (Λ (t, 0)).1 = 0 ∨ 1 - (Λ (t, 0)).1 = 1 := by
    rcases hend with e | e <;> simp [e]
  obtain ⟨r, hr, hre⟩ := hΛ.surjOn (mem_bandRect_end hd h0)
  have hr1 : r.1 = 0 ∨ r.1 = 1 := (hΛ.end_iff r hr).1 (by rw [hre]; exact hd)
  have hrt : r.1 = t ∨ r.1 = t' := by
    rcases hr1 with e | e <;> rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl <;>
      first | exact (hne rfl).elim | exact Or.inl e | exact Or.inr e
  have h : (Λ (r.1, r.2)).1 = (Λ (t, 0)).1 := by
    rcases hrt with e | e <;> rw [e]
    · exact hΛ.end_fst ht hr.2
    · rw [hΛ.end_fst ht' hr.2, he]
  rw [Prod.mk.eta, hre] at h
  rcases hend with e | e <;> norm_num [e] at h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {B : Set F}
  {n n' m m' : ℕ}
  {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}
  {c' : Fin n' → ℝ × ℝ → F × ℝ} {a' : Fin m' → ℝ × ℝ → F × ℝ}

/-- **A link in new parameters of its rectangles**, its annuli replaced by annuli with the same
points, is a link with the same points. -/
theorem isMarkedLinkParam_comp_rectChange [IsManifold I ∞ F]
    (h : IsMarkedLinkParam I B c a) (hc' : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) c')
    (hset : bandSet c' = bandSet c) (τ : Fin m' ≃ Fin m) {Λ : Fin m' → ℝ × ℝ → ℝ × ℝ}
    (hΛ : ∀ j, RectChange (Λ j)) :
    IsMarkedLinkParam I B c' (fun j => a (τ j) ∘ Λ j) ∧
      bandSystemSet c' (fun j => a (τ j) ∘ Λ j) = bandSystemSet c a := by
  obtain ⟨⟨-, h2, h3, h4, h5, h6⟩, hh, hB, hU⟩ := h
  have harc : arcBandSet (fun j => a (τ j) ∘ Λ j) = arcBandSet a := by
    ext x
    simp only [arcBandSet, mem_iUnion, mem_image, comp_apply]
    constructor
    · rintro ⟨j, p, hp, rfl⟩
      exact ⟨τ j, Λ j p, (hΛ j).mapsTo hp, rfl⟩
    · rintro ⟨i, q, hq, rfl⟩
      obtain ⟨j, rfl⟩ := τ.surjective i
      obtain ⟨p, hp, rfl⟩ := (hΛ j).surjOn hq
      exact ⟨j, p, hp, rfl⟩
  refine ⟨⟨⟨hc', fun j => ?_, fun j p hp => ?_, fun i j p hp q hq e => ?_, fun j p hp => ?_, ?_⟩,
    fun j p hp q hq hpq he => ?_, fun j t ht => ?_, fun j => ?_⟩, ?_⟩
  · exact (h2 (τ j)).comp (hΛ j).contDiffOn.contMDiffOn (hΛ j).mapsTo
  · have hd1 : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a (τ j)) bandRect (Λ j p) :=
      ((h2 (τ j)).mdifferentiableOn (by simp)) _ ((hΛ j).mapsTo hp)
    have hd2 : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (Λ j) bandRect p :=
      ((hΛ j).contDiffOn.contMDiffOn.mdifferentiableOn (by simp)) p hp
    rw [mfderivWithin_comp p hd1 hd2 (hΛ j).mapsTo (TangleStack.uniqueMDiffOn_bandRect p hp),
      mfderivWithin_eq_fderivWithin]
    exact (h3 (τ j) _ ((hΛ j).mapsTo hp)).comp ((hΛ j).immersion p hp)
  · obtain ⟨hij, hpq⟩ := h4 (τ i) (τ j) _ ((hΛ i).mapsTo hp) _ ((hΛ j).mapsTo hq) e
    obtain rfl := τ.injective hij
    exact ⟨rfl, (hΛ i).injOn hp hq hpq⟩
  · exact (h5 (τ j) _ ((hΛ j).mapsTo hp)).trans ((hΛ j).end_iff p hp)
  · rw [harc, hset]
    exact h6
  · obtain ⟨t, s⟩ := p
    obtain ⟨t', s'⟩ := q
    obtain rfl : t = t' := hpq
    exact hh (τ j) _ ((hΛ j).mapsTo hp) _ ((hΛ j).mapsTo hq)
      (((hΛ j).end_fst he hp.2).trans ((hΛ j).end_fst he hq.2).symm)
      (((hΛ j).end_iff _ hp).2 he)
  · have ht' : t = 0 ∨ t = 1 := ht
    have h0 : ((t, 0) : ℝ × ℝ) ∈ bandRect :=
      mem_bandRect_end ht' ⟨by norm_num, zero_le_one⟩
    have hend : (Λ j (t, 0)).1 = 0 ∨ (Λ j (t, 0)).1 = 1 := ((hΛ j).end_iff _ h0).2 ht'
    obtain ⟨q, ⟨hq, hq1, hqB⟩, huniq⟩ := hB (τ j) _ hend
    obtain ⟨p, hp, rfl⟩ := (hΛ j).surjOn hq
    have hpe : p.1 = 0 ∨ p.1 = 1 := ((hΛ j).end_iff p hp).1 (hq1.symm ▸ hend)
    -- the end of `p` is `t`
    have hpt : p.1 = t := (hΛ j).end_inj hpe ht'
      (((hΛ j).end_fst hpe hp.2).symm.trans hq1)
    refine ⟨p, ⟨hp, hpt, hqB⟩, fun r ⟨hr, hr1, hrB⟩ => (hΛ j).injOn hr hp
      (huniq _ ⟨(hΛ j).mapsTo hr, ?_, hrB⟩)⟩
    obtain ⟨u, s⟩ := r
    obtain rfl : u = t := hr1
    exact (hΛ j).end_fst ht' hr.2
  · exact isUntwistedBand_comp (hU (τ j)) (hΛ j).contDiffOn (hΛ j).mapsTo (hΛ j).injOn
      (hΛ j).immersion (hΛ j).end_iff
  · show bandSet c' ∪ arcBandSet _ = bandSet c ∪ arcBandSet a
    rw [harc, hset]

/-- **Two parametrisations of one link** have the same annuli, and each rectangle of the second
is one of the first in other parameters. -/
theorem exists_rectChange [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] (h :
    IsMarkedLinkParam I B c a)
    (h' : IsMarkedLinkParam I B c' a') (hset : bandSystemSet c' a' = bandSystemSet c a) :
    bandSet c' = bandSet c ∧ ∃ (τ : Fin m' ≃ Fin m) (Λ : Fin m' → ℝ × ℝ → ℝ × ℝ),
      (∀ j, RectChange (Λ j)) ∧ ∀ j, ∀ p ∈ bandRect, a (τ j) (Λ j p) = a' j p := by
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ bandRect :=
    mem_bandRect_end (.inl rfl) ⟨by norm_num, zero_le_one⟩
  have hrect : ∀ {k k₀ : ℕ} {b : Fin k₀ → ℝ × ℝ → F × ℝ} {d : Fin k → ℝ × ℝ → F × ℝ},
      IsBandSystem (I.prod 𝓘(ℝ, ℝ)) b d →
      (∀ x, IsConnected (tangleBand b d x)) ∧ (∀ x, IsClosed (tangleBand b d x)) ∧
        Pairwise (Disjoint on tangleBand b d) := by
    intro k k₀ b d hb
    refine ⟨fun x => ?_, fun x => ?_, fun x y hxy => ?_⟩
    · cases x with
      | inl i => exact hb.1.isConnected_band i
      | inr j =>
        exact ((convex_Icc 0 1).prod (convex_Icc (-1) 1)).isConnected ⟨_, h00⟩ |>.image _
          (hb.2.1 j).continuousOn
    · cases x with
      | inl i => exact (hb.1.isCompact_band i).isClosed
      | inr j => exact ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
          (hb.2.1 j).continuousOn).isClosed
    · have hd := hb.2.2.2.2.2
      rw [onFun, Set.disjoint_left]
      rcases x with i | j <;> rcases y with i' | j' <;> intro z hz hz'
      · exact Set.disjoint_left.1 (hb.1.pairwise_disjoint_band fun e => hxy (congrArg Sum.inl e))
          hz hz'
      · refine Set.disjoint_left.1 hd ?_ (mem_iUnion.2 ⟨j', hz'⟩)
        rw [bandSet_eq_iUnion]
        exact mem_iUnion.2 ⟨i, hz⟩
      · refine Set.disjoint_left.1 hd ?_ (mem_iUnion.2 ⟨j, hz⟩)
        rw [bandSet_eq_iUnion]
        exact mem_iUnion.2 ⟨i', hz'⟩
      · obtain ⟨p, hp, rfl⟩ := hz
        obtain ⟨q, hq, e⟩ := hz'
        exact hxy (congrArg Sum.inr (hb.2.2.2.1 j' j q hq p hp e).1.symm)
  -- a rectangle meets a rectangle: it has a boundary point
  have hmeet : ∀ {k k₀ l l₀ : ℕ} {b : Fin k₀ → ℝ × ℝ → F × ℝ} {d : Fin k → ℝ × ℝ → F × ℝ}
      {b' : Fin l₀ → ℝ × ℝ → F × ℝ} {d' : Fin l → ℝ × ℝ → F × ℝ},
      IsBandSystem (I.prod 𝓘(ℝ, ℝ)) b d → IsBandSystem (I.prod 𝓘(ℝ, ℝ)) b' d' →
      bandSystemSet b d = bandSystemSet b' d' →
      ∀ j, ∃ j', (d j '' bandRect ∩ d' j' '' bandRect).Nonempty := by
    intro k k₀ l l₀ b d b' d' hb hb' he j
    have hm : d j (0, 0) ∈ bandSystemSet b' d' :=
      he ▸ Or.inr (mem_iUnion.2 ⟨j, mem_image_of_mem _ h00⟩)
    rcases hm with hm | hm
    · obtain ⟨i, s, t, ht, e⟩ := hm
      have hi := hb'.1.2.2.2.2 i s t ht
      rw [e] at hi
      exact absurd ((hb.2.2.2.2.1 j _ h00).2 (.inl rfl))
        ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hi)
    · obtain ⟨j', hj'⟩ := mem_iUnion.1 hm
      exact ⟨j', _, mem_image_of_mem _ h00, hj'⟩
  obtain ⟨hP, hPc, hPd⟩ := hrect h'.1
  obtain ⟨hQ, hQc, hQd⟩ := hrect h.1
  obtain ⟨σ, τ, hσ, hτ⟩ := RelFibred.exists_equiv_sum_of_iUnion_eq hP hPc hPd hQ hQc hQd
    (by rw [← bandSystemSet_eq_iUnion_tangleBand, ← bandSystemSet_eq_iUnion_tangleBand, hset])
    (hmeet h'.1 h.1 hset) (hmeet h.1 h'.1 hset.symm)
  refine ⟨?_, τ, ?_⟩
  · rw [bandSet_eq_iUnion, bandSet_eq_iUnion]
    exact (iUnion_congr hσ).trans (σ.surjective.iUnion_comp fun i => band c i)
  have harc : ∀ j, ∃ Λ, RectChange Λ ∧ ∀ p ∈ bandRect, a (τ j) (Λ p) = a' j p := by
    intro j
    have hinj : InjOn (a (τ j)) bandRect := fun p hp q hq e =>
      (h.1.2.2.2.1 (τ j) (τ j) p hp q hq e).2
    obtain ⟨Λ, hs, hm, hΛ⟩ := exists_contDiffOn_rect_transition (h'.1.2.1 j) (h.1.2.1 (τ j))
      hinj (h.1.2.2.1 (τ j)) (hτ j).subset
    refine ⟨Λ, ⟨hs, hm, fun p hp q hq e => ?_, fun q hq => ?_, fun p hp => ?_, fun p hp => ?_⟩,
      hΛ⟩
    · exact (h'.1.2.2.2.1 j j p hp q hq (by rw [← hΛ p hp, ← hΛ q hq, e])).2
    · obtain ⟨p, hp, e⟩ := (hτ j).superset (mem_image_of_mem (a (τ j)) hq)
      exact ⟨p, hp, hinj (hm hp) hq ((hΛ p hp).trans e)⟩
    · have hu := TangleStack.uniqueMDiffOn_bandRect p hp
      have hd1 : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a (τ j)) bandRect (Λ p) :=
        ((h.1.2.1 (τ j)).mdifferentiableOn (by simp)) _ (hm hp)
      have hd2 : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) Λ bandRect p :=
        (hs.contMDiffOn.mdifferentiableOn (by simp)) p hp
      have hcongr : mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a' j) bandRect p =
          mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a (τ j) ∘ Λ) bandRect p :=
        mfderivWithin_congr (fun x hx => (hΛ x hx).symm) (hΛ p hp).symm
      have hi := h'.1.2.2.1 j p hp
      rw [hcongr, mfderivWithin_comp p hd1 hd2 hm hu, mfderivWithin_eq_fderivWithin] at hi
      exact Injective.of_comp hi
    · exact (h.1.2.2.2.2.1 (τ j) _ (hm hp)).symm.trans
        (by rw [hΛ p hp]; exact h'.1.2.2.2.2.1 j p hp)
  choose Λ hΛ hΛa using harc
  exact ⟨Λ, hΛ, hΛa⟩

/-- Good rectangles stay good in new parameters: at an end only the velocity along the rectangle
has a component off the wall. -/
theorem isGood_comp {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
    [IsManifold (𝓡∂ 2) ∞ F] {g : ℝ × ℝ → F × ℝ} (hg : IsRectBand (𝓡∂ 2) g)
    (hh : ∀ p ∈ bandRect, ∀ q ∈ bandRect, p.1 = q.1 → p.1 = 0 ∨ p.1 = 1 → (g p).2 = (g q).2)
    (hgood : IsGood g) {Λ : ℝ × ℝ → ℝ × ℝ} (hΛ : RectChange Λ) : IsGood (g ∘ Λ) := by
  intro p hp he hz
  have hu := TangleStack.uniqueMDiffOn_bandRect p hp
  set L : ℝ × ℝ →L[ℝ] ℝ × ℝ := fderivWithin ℝ Λ bandRect p with hL
  set G : ℝ × ℝ →L[ℝ] Vec3 :=
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) Canon.Skein.thickeningModel g bandRect (Λ p) with hG
  have hd1 : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) Canon.Skein.thickeningModel g bandRect (Λ p) :=
    (hg.smooth.mdifferentiableOn (by simp)) _ (hΛ.mapsTo hp)
  have hd2 : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) Λ bandRect p :=
    (hΛ.contDiffOn.contMDiffOn.mdifferentiableOn (by simp)) p hp
  have hvel : ∀ v : ℝ × ℝ,
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) Canon.Skein.thickeningModel (g ∘ Λ) bandRect p v : Vec3) =
        G (L v) := fun v => by
    rw [mfderivWithin_comp p hd1 hd2 hΛ.mapsTo hu, mfderivWithin_eq_fderivWithin]
    rfl
  have hend := (hΛ.end_iff p hp).2 he
  have hacr : (bandAcross g (Λ p)).1 0 = 0 := (bandAcross_end hg hh (hΛ.mapsTo hp) hend).1
  have hcoord : ∀ w : ℝ × ℝ, (G w).1 0 = w.1 * (bandVel g (Λ p)).1 0 := fun w => by
    have hw : G w = w.1 • bandVel g (Λ p) + w.2 • bandAcross g (Λ p) := by
      show G w = w.1 • G (1, 0) + w.2 • G (0, 1)
      rw [← map_smul, ← map_smul, ← map_add]
      simp
    rw [hw]
    simp [hacr]
  -- the image of an end stays on one end
  have hcross : (L (0, 1)).1 = 0 := by
    obtain ⟨t, s⟩ := p
    have hline : HasFDerivWithinAt (fun u : ℝ => ((t, u) : ℝ × ℝ))
        (ContinuousLinearMap.inr ℝ ℝ ℝ) (Icc (-1) 1) s :=
      ((hasFDerivAt_const t s).prodMk (hasFDerivAt_id s)).hasFDerivWithinAt
    have hΛd : HasFDerivWithinAt Λ L bandRect (t, s) :=
      (hΛ.contDiffOn.differentiableOn (by simp) _ hp).hasFDerivWithinAt
    have h1 := hasFDerivAt_fst.comp_hasFDerivWithinAt (𝕜 := ℝ) s
      (hΛd.comp s hline fun u hu => mem_bandRect_end he hu)
    have h2 : HasFDerivWithinAt (fun u : ℝ => (Λ (t, u)).1) (0 : ℝ →L[ℝ] ℝ) (Icc (-1) 1) s :=
      (hasFDerivWithinAt_const ((Λ (t, 0)).1) s _).congr (fun u hu => hΛ.end_fst he hu)
        (hΛ.end_fst he hp.2)
    have h3 := (uniqueDiffOn_Icc (by norm_num) s hp.2).eq h1 h2
    simpa using DFunLike.congr_fun h3 1
  have hne : (L (1, 0)).1 ≠ 0 := by
    intro h0
    obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective
      (f := (L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))).1 (hΛ.immersion p hp) (1, 0)
    have hsplit : L v = v.1 • L (1, 0) + v.2 • L (0, 1) := by
      rw [← map_smul, ← map_smul, ← map_add]
      simp
    have := congrArg Prod.fst (hsplit.symm.trans hv)
    simp [h0, hcross] at this
  have hz' : (G (L (1, 0))).1 0 = 0 := by
    rw [← hvel]
    exact hz
  rw [hcoord] at hz'
  exact hgood _ (hΛ.mapsTo hp) hend ((mul_eq_zero.1 hz').resolve_left hne)

end Skein.MarkedBridge
