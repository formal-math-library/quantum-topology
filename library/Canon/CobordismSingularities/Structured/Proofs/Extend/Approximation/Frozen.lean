import Canon.CobordismSingularities.Structured.Proofs.Extend.Approximation.BandExtend
import Canon.CobordismSingularities.Structured.Proofs.Extend.Approximation.Jet
import Canon.CobordismSingularities.Structured.Proofs.Extend.SmoothFamilies
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.FibreSubmanifold

/-!
# The inverse of a wall over one squashed point

Over one squashed point the free parts of a wall form an embedded image of a link, so the inverse
is the restriction of a smooth map.  The product in the bands of a flat bordism holds for it on
the image, so it can be corrected to maps that are products in the bands near the image.

## Main results

* `CobordismSingularities.Extend.exists_frozen_leftInverse`: the smooth inverse.
* `CobordismSingularities.Extend.exists_frozen`: the band maps with the jet of the inverse.
-/

open Bundle Filter HigherBord Set Topology Canon Canon.Bordism
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m l : ℕ} {K : Fin n → ℕ} {N : ℕ} {X : SingularityShape n k}
  {p : X.toStructured.Tuple m K l} {i : Fin k} {W : ℝ} {β : Fin m}
  {R : ∀ x : (X.toStructured.bundle i.succ).Base, LinkRetraction X.toStructured i x}

/-- **The inverse of a wall over one squashed point is smooth.** -/
theorem exists_frozen_leftInverse (hflat : IsFlat W p) (hW : 0 < W) (hX : ∀ i x, X.IsLink i x)
    (hkn : k ≤ n) (hroom : IsWallRoom X p i β R N) (j : Fin ((i : ℕ) + 1)) (u : Ambient N n l) :
    ∃ Θ : (Fin N → ℝ) → Fin N → ℝ, ContDiff ℝ ∞ Θ ∧
      ∀ s ∈ srcPoints p i β j, (memberPoint p i W β N j s).2 = u →
        Θ (memberPoint p i W β N j s).1 = restrictSeq N (linkEmb k i s.2) ∧
        ∀ w, ((s.1, 0), (s.2, w)) ∈ wallSource p i j β →
          fderiv ℝ Θ (memberPoint p i W β N j s).1 (freeVector p i β N j s w) =
            restrictSeq N (linkEmb k i w) := by
  by_cases hex : ∃ s ∈ srcPoints p i β j, (memberPoint p i W β N j s).2 = u
  swap
  · exact ⟨id, contDiff_id, fun s hs hu => absurd ⟨s, hs, hu⟩ hex⟩
  obtain ⟨s₀, hs₀, hu₀⟩ := hex
  obtain ⟨h, hh, hval⟩ := exists_smooth_free hX hkn hroom hs₀
  obtain ⟨zS, hS, h1, -⟩ := mem_wallSource_iff.1 hs₀
  have hn := i.isLt.trans_le hkn
  have hX' := SingularityShape.isLinkFibre_toStructured hX i
  have hreg := isRegularLink_toStructured hkn hX i j
  set x := zS.2.proj
  have hspec := fun q hq => linkPoint_spec (X := X.toStructured) hX' hn (hroom.linkRoom hS)
    (j := j) (q := q) hq
  have hsrc : ∀ {e : PointVector}, (x, e) ∈ X.toStructured.linkVectors i j →
      ((s₀.1, 0), e) ∈ wallSource p i j β := fun he => mem_wallSource_iff.2 ⟨zS, hS, h1, he⟩
  -- the compact part of the double
  let Sx : Set (Fin N → ℝ) := linkDouble X.toStructured i x N j
  let C : Set (Fin N → ℝ) := (fun e => restrictSeq N (linkEmb k i e)) ''
    (Prod.fst '' {q | (x, q) ∈ X.toStructured.linkVectors i j})
  have hC : IsCompact C := (hreg.isCompact_points x).image
    ((continuous_restrictSeq N).comp (continuous_linkEmb i.isLt.le))
  have hCS : C ⊆ Sx := by
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact (hspec q hq).2.1
  have hzero : ∀ {e : ℕ → ℝ}, ((s₀.1, 0), (e, 0)) ∈ wallSource p i j β →
      freeVector p i β N j (s₀.1, e) 0 = 0 := fun {e} he => by
    rw [← (hval e 0 he).2, linkEmb_zero i.isLt.le]
    exact map_zero _
  have hinj : InjOn h C := by
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩ _ ⟨_, ⟨q', hq', rfl⟩, rfl⟩ he
    have hm := hsrc (hreg.zero_mem hq)
    have hm' := hsrc (hreg.zero_mem hq')
    rw [(hval _ _ hm).1, (hval _ _ hm').1] at he
    have h2 := eq_of_free_eq hroom hm hm' rfl he ((hzero hm).trans (hzero hm').symm)
    exact congrArg (fun z : FamilyVector n l × PointVector =>
      restrictSeq N (linkEmb k i z.2.1)) h2
  have himm : ∀ y ∈ C, InjOn (fderiv ℝ h y) (Submodule.span ℝ (tangentConeAt ℝ Sx y)) := by
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩ v hv v' hv' he
    obtain ⟨w, hw, hwl⟩ := ((hspec q hq).2.2 v).1 hv
    obtain ⟨w', hw', hwl'⟩ := ((hspec q hq).2.2 v').1 hv'
    have hres : ∀ {v : Fin N → ℝ} {w : ℕ → ℝ}, extendZero N v = linkEmb k i w →
        v = restrictSeq N (linkEmb k i w) := fun {v w} h => by
      rw [← h]
      funext c
      simp [restrictSeq, extendZero, c.isLt]
    rw [hres hw, hres hw', (hval _ _ (hsrc hwl)).2, (hval _ _ (hsrc hwl')).2] at he
    have := freeVector_injective (s := (s₀.1, q.1)) hroom (hsrc hwl) (hsrc hwl') he
    exact extendZero_injective N (hw.trans ((congrArg _ this).trans hw'.symm))
  -- the left inverse
  have hsub := (isFibrewiseSubmanifold_linkDouble (X := X.toStructured) hX' hn (hroom.linkRoom hS)
    j Unit).isSubmanifold_fibre ()
  obtain ⟨U, O, Θ, -, hU, hO, hCO, hΘ, hΘh⟩ := exists_leftInverse_nhds hsub
    (h := fun z : (Fin N → ℝ) × Unit => h z.1) (IsSmoothAlongFibres.of_contDiff hh) hC hCS
    (a₀ := ()) hinj himm
  have hΘd : ContDiff ℝ ∞ fun y => Θ (y, ()) :=
    contDiff_iff_contDiffAt.2 fun y => hΘ.1 (y, ()) ⟨trivial, hU⟩
  refine ⟨fun y => Θ (y, ()), hΘd, fun s hs hu => ?_⟩
  -- the member over the point is that of the chosen source
  obtain ⟨zS', hS', h1', hv⟩ := mem_wallSource_iff.1 hs
  have hsq := squashPoint_eq_of_restrictPoint_eq hroom hs hs₀ (hu.trans hu₀.symm)
  have h01 : zS'.1.1 = s.1 ∧ zS.1.1 = s₀.1 := ⟨congrArg Prod.fst h1', congrArg Prod.fst h1⟩
  have hmove : ∀ w, ((s.1, 0), (s.2, w)) ∈ wallSource p i j β →
      zS.2.proj = zS'.2.proj ∧ ((s₀.1, 0), (s.2, w)) ∈ wallSource p i j β ∧
        freePart k i (wallFun p i j β ((s₀.1, 0), (s.2, w))).1 =
          freePart k i (wallFun p i j β ((s.1, 0), (s.2, w))).1 ∧
        freePart k i (wallFun p i j β ((s₀.1, 0), (s.2, w))).2 =
          freePart k i (wallFun p i j β ((s.1, 0), (s.2, w))).2 := by
    intro w hw
    have := wallFun_eq_of_squashPoint_eq hflat hW hX hkn hS' hS
      (h01.1.symm ▸ h01.2.symm ▸ hsq) (e := (s.2, w)) (h01.1.symm ▸ hw)
    rwa [h01.1, h01.2] at this
  obtain ⟨hlab, hm, hpt, -⟩ := hmove 0 hs
  have hmem : restrictSeq N (linkEmb k i s.2) ∈ C :=
    ⟨s.2, ⟨(s.2, 0), show (x, _) ∈ _ by rw [show x = zS'.2.proj from hlab]; exact hv, rfl⟩, rfl⟩
  have hy : h (restrictSeq N (linkEmb k i s.2)) = (memberPoint p i W β N j s).1 := by
    rw [(hval _ _ hm).1, hpt]
    rfl
  refine ⟨?_, fun w hw => ?_⟩
  · rw [← hy]
    exact hΘh () hU _ ⟨hCS hmem, hCO hmem⟩
  obtain ⟨-, hw', -, hvec⟩ := hmove w hw
  obtain ⟨zw, hzw, hzw1, hwv⟩ := mem_wallSource_iff.1 hw'
  rw [proj_eq (p.2.1 i.succ) β hzw hS (congrArg Prod.fst (hzw1.trans h1.symm))] at hwv
  obtain ⟨⟨-, hz2⟩, -, hspan⟩ := hspec _ hwv
  have hfree : fderiv ℝ h (restrictSeq N (linkEmb k i s.2)) (restrictSeq N (linkEmb k i w)) =
      freeVector p i β N j s w :=
    (hval _ _ hw').2.trans (congrArg (restrictSeq N) hvec)
  rw [← hy, ← hfree]
  have h2 : HasFDerivWithinAt (fun y => Θ (h y, ())) (ContinuousLinearMap.id ℝ (Fin N → ℝ)) Sx
      (restrictSeq N (linkEmb k i s.2)) :=
    (hasFDerivWithinAt_id _ Sx).congr_of_eventuallyEq
      (eventually_of_mem (inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds (hCO hmem)))) fun y hy => hΘh () hU y hy)
      (hΘh () hU _ ⟨hCS hmem, hCO hmem⟩)
  have hcomp : HasFDerivWithinAt (fun y => Θ (h y, ()))
      ((fderiv ℝ (fun y => Θ (y, ())) (h (restrictSeq N (linkEmb k i s.2)))).comp
        (fderiv ℝ h (restrictSeq N (linkEmb k i s.2)))) Sx
      (restrictSeq N (linkEmb k i s.2)) :=
    ((hΘd.differentiable (by simp) _).hasFDerivAt.comp _
      (hh.differentiable (by simp) _).hasFDerivAt).hasFDerivWithinAt
  exact LinearMap.eqOn_span
    (f := ((fderiv ℝ (fun y => Θ (y, ())) (h (restrictSeq N (linkEmb k i s.2)))).comp
      (fderiv ℝ h (restrictSeq N (linkEmb k i s.2)))).toLinearMap)
    (g := LinearMap.id) (hcomp.unique_on h2) ((hspan _).2 ⟨w, hz2, hwv⟩)

/-- **Band maps with the jet of the inverse over one squashed point.** -/
theorem exists_frozen (hflat : IsFlat W p) (hW : 0 < W) (hs : IsStraightBelow X i p)
    (hX : ∀ i x, X.IsLink i x) (hkn : k ≤ n) (hroom : IsWallRoom X p i β R N)
    {Pr : Fin ((i : ℕ) + 1) → (Fin N → ℝ) × Ambient N n l → (Fin N → ℝ) →L[ℝ] Fin N → ℝ}
    {J : Fin ((i : ℕ) + 1) → (Fin N → ℝ) × Ambient N n l →
      (Fin N → ℝ) × ((Fin N → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin N → ℝ))}
    (hJ : IsWallJet p i W β N Pr J) (u : Ambient N n l) :
    ∃ (O : Fin ((i : ℕ) + 1) → Set ((Fin N → ℝ) × Ambient N n l))
      (P : Fin ((i : ℕ) + 1) → (Fin N → ℝ) × Ambient N n l → Fin N → ℝ),
      (linkBandCoords N i.isLt).IsBandFamily (fun _ _ => 1) (W / 2) O P ∧
        ∀ j, ∀ q ∈ memberSet p i W β N j, q.2 = u →
          q ∈ O j ∧ memberJet (Pr j) (P j) q = J j q := by
  choose Θ hΘ hval using fun j => exists_frozen_leftInverse hflat hW hX hkn hroom j u
  let F := Fin N → ℝ
  set B := linkBandCoords N i.isLt
  -- put the maps of deeper strata into their coordinates
  let κ : Fin ((i : ℕ) + 1) → F →L[ℝ] F := Fin.cases (ContinuousLinearMap.id ℝ F) B.proj
  let P : Fin ((i : ℕ) + 1) → F × Ambient N n l → F := fun j z => κ j (Θ j z.1)
  have hκ : ∀ j, ∀ s ∈ srcPoints p i β j, ∀ w, ((s.1, 0), (s.2, w)) ∈ wallSource p i j β →
      κ j (restrictSeq N (linkEmb k i w)) = restrictSeq N (linkEmb k i w) ∧
        κ j (restrictSeq N (linkEmb k i s.2)) = restrictSeq N (linkEmb k i s.2) := by
    intro j
    induction j using Fin.cases with
    | zero => exact fun s _ w _ => ⟨rfl, rfl⟩
    | succ m =>
      intro s hs w hw
      obtain ⟨zS, -, zE, hE, -, he⟩ := hw
      have he' : zE.1.1 = (s.2, w) := (congrArg Prod.snd he :).symm
      have hslot : ∀ v : ℕ → ℝ, (∀ c ∉ stratumCoords i (m.succ : ℕ), v c = 0) →
          B.proj m (restrictSeq N (linkEmb k i v)) = restrictSeq N (linkEmb k i v) := by
        intro v hv
        funext c
        show keepCoords N _ _ c = _
        rw [keepCoords_apply]
        split_ifs with hc
        · rfl
        · refine (by_contra fun hne => hc ?_ :)
          obtain ⟨d, hd⟩ : ∃ d, linkCoord k i d = c := by
            by_contra hd
            exact hne (linkEmb_eq_zero (fun d h => hd ⟨d, h⟩) v).symm
          rw [← hd, linkCoord_mem_linkSlots i.isLt m.isLt, ← Fin.val_succ]
          refine by_contra fun hn => hne ?_
          show 0 = linkEmb k i v c
          rw [← hd, linkEmb_apply_linkCoord i.isLt.le, hv d hn]
      exact ⟨hslot w fun c hc => by simpa [he'] using (eq_zero_of_mem_link hX hE hc).2,
        hslot s.2 fun c hc => by simpa [he'] using (eq_zero_of_mem_link hX hE hc).1⟩
  have hPd : ∀ j, ContDiff ℝ ∞ (P j) := fun j =>
    (κ j).contDiff.comp ((hΘ j).comp contDiff_fst)
  have hPval : ∀ j, ∀ s ∈ srcPoints p i β j, (memberPoint p i W β N j s).2 = u →
      P j (memberPoint p i W β N j s) = restrictSeq N (linkEmb k i s.2) ∧
      ∀ w, ((s.1, 0), (s.2, w)) ∈ wallSource p i j β →
        fderiv ℝ (P j) (memberPoint p i W β N j s) (freeVector p i β N j s w, 0) =
          restrictSeq N (linkEmb k i w) := by
    intro j s hs hu
    refine ⟨?_, fun w hw => ?_⟩
    · show κ j (Θ j _) = _
      rw [(hval j s hs hu).1, (hκ j s hs 0 hs).2]
    · have hd : HasFDerivAt (P j) (((κ j).comp (fderiv ℝ (Θ j) (memberPoint p i W β N j s).1)).comp
          (ContinuousLinearMap.fst ℝ F (Ambient N n l))) (memberPoint p i W β N j s) :=
        ((κ j).hasFDerivAt.comp _ ((hΘ j).differentiable (by simp) _).hasFDerivAt).comp _
          hasFDerivAt_fst
      rw [hd.fderiv]
      show κ j (fderiv ℝ (Θ j) _ (freeVector p i β N j s w)) = _
      rw [(hval j s hs hu).2 w hw, (hκ j s hs w hw).1]
  let S : Fin ((i : ℕ) + 1) → Set (F × Ambient N n l) := fun j =>
    {q ∈ memberSet p i W β N j | q.2 = u}
  let T : Fin ((i : ℕ) + 1) → F × Ambient N n l → Set (F × Ambient N n l) := fun j q =>
    {v | ∃ s ∈ srcPoints p i β j, memberPoint p i W β N j s = q ∧
      ∃ w, ((s.1, 0), (s.2, w)) ∈ wallSource p i j β ∧ v = (freeVector p i β N j s w, 0)}
  -- the product in the bands on the members
  have hband : ∀ (m' : Fin (i : ℕ)) (j : Fin ((i : ℕ) + 1)), j ≤ m'.castSucc → ∀ q ∈ S j,
      q ∈ B.band (fun _ _ => 1) W m' →
      (B.proj m' q.1, q.2) ∈ S m'.succ ∧
        P j q = B.replace m' q.1 (P m'.succ (B.proj m' q.1, q.2)) ∧
        ∀ v ∈ T j q, (B.proj m' v.1, v.2) ∈ T m'.succ (B.proj m' q.1, q.2) ∧
          fderiv ℝ (P j) q v = B.replace m' v.1
            (fderiv ℝ (P m'.succ) (B.proj m' q.1, q.2) (B.proj m' v.1, v.2)) := by
    intro m' j hj q hq hqb
    obtain ⟨hqm, hqu⟩ := hq
    have key : ∀ s ∈ srcPoints p i β j, memberPoint p i W β N j s = q →
        ∀ w, ((s.1, 0), (s.2, w)) ∈ wallSource p i j β →
        ∃ s' ∈ srcPoints p i β m'.succ,
          memberPoint p i W β N m'.succ s' = (B.proj m' q.1, q.2) ∧
          ∃ w', ((s'.1, 0), (s'.2, w')) ∈ wallSource p i m'.succ β ∧
            B.proj m' (freeVector p i β N j s w) = freeVector p i β N m'.succ s' w' ∧
            B.replace m' q.1 (restrictSeq N (linkEmb k i s'.2)) =
              restrictSeq N (linkEmb k i s.2) ∧
            B.replace m' (freeVector p i β N j s w) (restrictSeq N (linkEmb k i w')) =
              restrictSeq N (linkEmb k i w) := by
      intro s hs' hsq w hw
      have hlt : (wallFun p i j β ((s.1, 0), (s.2, w))).1 (radialCoord k m') < W := by
        rw [wallFun_fst_eq hw hs' rfl rfl]
        have h1 : |radialFunctional N k m' q.1| < W * 1 := hqb
        rw [radialFunctional_apply, ← hsq,
          show (memberPoint p i W β N j s).1 = restrictSeq N (freePart k i
            (wallFun p i j β ((s.1, 0), (s.2, 0))).1) from rfl,
          (extendZero_restrictSeq_free hroom hs').1, freePart,
          ← Collar.linkCoord_radialCoord m'.isLt i.isLt.le, linkEmb_apply_linkCoord i.isLt.le]
          at h1
        simp only [linkProj, Collar.linkCoord_radialCoord m'.isLt i.isLt.le, mul_one] at h1
        exact (le_abs_self _).trans_lt h1
      obtain ⟨eS, heS, ⟨p1, p2⟩, ⟨d1, d2⟩, -⟩ :=
        exists_band_source hflat hW hs hX hkn m' hj hw hlt
      have hs'' : (s.1, eS.1) ∈ srcPoints p i β m'.succ := mem_srcPoints hX hkn heS
      have hproj : ∀ a b : ℕ → ℝ, (linkSlots k i m').indicator a = b →
          B.proj m' (restrictSeq N a) = restrictSeq N b := fun a b h => funext fun c => by
        show keepCoords N _ _ c = _
        classical
        rw [keepCoords_apply, restrictSeq, restrictSeq, ← h, indicator_apply]
      have hfst : ∀ {j'} {e : PointVector} (he : ((s.1, 0), e) ∈ wallSource p i j' β),
          (wallFun p i j' β ((s.1, 0), e)).1 = (wallFun p i j' β ((s.1, 0), (e.1, 0))).1 :=
        fun {j' e} he => wallFun_fst_eq he (mem_srcPoints hX hkn he) rfl rfl
      refine ⟨(s.1, eS.1), hs'', Prod.ext ?_ ?_, eS.2, heS, hproj _ _ p2, ?_, ?_⟩
      · rw [← hsq]
        refine ((hproj _ _ p1).trans ?_).symm.trans ?_
        · exact congrArg (fun y => restrictSeq N (freePart k i y)) (hfst heS)
        · exact congrArg (fun y => B.proj m' (restrictSeq N (freePart k i y))) (hfst hw)
      · rw [← hsq]
        rfl
      · rw [← hsq]
        funext c
        have h := congrFun d1 c
        have h' := congrFun (hproj _ _ p1) c
        simp only [Pi.sub_apply, restrictSeq] at h h'
        show (memberPoint p i W β N j s).1 c +
          (restrictSeq N (linkEmb k i eS.1) c - B.proj m' (memberPoint p i W β N j s).1 c) = _
        rw [show (memberPoint p i W β N j s).1 = restrictSeq N (freePart k i
          (wallFun p i j β ((s.1, 0), (s.2, w))).1) by
            rw [hfst hw]; rfl]
        simp only [restrictSeq]
        rw [show B.proj m' (restrictSeq N _) c = _ from h']
        linarith
      · funext c
        have h := congrFun d2 c
        have h' := congrFun (hproj _ _ p2) c
        simp only [Pi.sub_apply, restrictSeq] at h h'
        show freeVector p i β N j s w c +
          (restrictSeq N (linkEmb k i eS.2) c - B.proj m' (freeVector p i β N j s w) c) = _
        simp only [freeVector, restrictSeq]
        rw [show B.proj m' (restrictSeq N _) c = _ from h']
        linarith
    obtain ⟨s, hs', hsq⟩ := id hqm
    obtain ⟨s', hs'', hsq', w', -, -, hrep, -⟩ := key s hs' hsq 0 hs'
    refine ⟨⟨⟨s', hs'', hsq'⟩, hqu⟩, ?_, fun v hv => ?_⟩
    · rw [← hsq', (hPval _ s' hs'' (by rw [hsq']; exact hqu)).1, ← hsq,
        (hPval j s hs' (by rw [hsq]; exact hqu)).1, hsq]
      exact hrep.symm
    · obtain ⟨s₁, hs₁, hsq₁, w, hw, rfl⟩ := hv
      obtain ⟨s₂, hs₂, hsq₂, w₂, hw₂, hv₂, -, hrep₂⟩ := key s₁ hs₁ hsq₁ w hw
      refine ⟨⟨s₂, hs₂, hsq₂, w₂, hw₂, Prod.ext hv₂ rfl⟩, ?_⟩
      show fderiv ℝ (P j) q (freeVector p i β N j s₁ w, 0) = _
      dsimp only
      rw [hv₂, ← hsq₂, (hPval _ s₂ hs₂ (by rw [hsq₂]; exact hqu)).2 w₂ hw₂, ← hsq₁,
        (hPval j s₁ hs₁ (by rw [hsq₁]; exact hqu)).2 w hw]
      exact hrep₂.symm
  obtain ⟨O, P', hP', hS⟩ := B.exists_isBandFamily_correct (a := W / 2) (b := W)
    (w := fun _ _ => (1 : ℝ)) ⟨fun _ => contDiff_const, fun _ _ => one_pos, fun _ _ => rfl⟩
    (by positivity) (by linarith) (S := S) (T := T) (O := fun _ => univ) (P := P)
    (fun _ => isOpen_univ) (fun j => (hPd j).contDiffOn) (fun _ => subset_univ _)
    (fun m' q _ _ => (B.proj_proj le_rfl _).1) hband
  refine ⟨O, P', hP', fun j q hq hqu => ?_⟩
  obtain ⟨hSO, hSP⟩ := hS j
  refine ⟨hSO ⟨hq, hqu⟩, ?_⟩
  obtain ⟨hv, hd⟩ := hSP q ⟨hq, hqu⟩
  obtain ⟨s, hs', rfl⟩ := hq
  obtain ⟨hPs, hPw⟩ := hPval j s hs' hqu
  refine Prod.ext (hv.trans (hPs.trans (hJ.fst j s hs').symm)) (ContinuousLinearMap.ext fun v => ?_)
  obtain ⟨w, hw, hpr, hJv⟩ := hJ.exists_vector j s hs' v
  rw [hJv]
  refine Prod.ext ?_ rfl
  show fderiv ℝ (fun y => P' j (y, (memberPoint p i W β N j s).2)) _ (Pr j _ v) = _
  rw [fderiv_member (((hP'.contDiffOn j).contDiffAt ((hP'.isOpen j).mem_nhds
    (hSO ⟨⟨s, hs', rfl⟩, hqu⟩))).differentiableAt (by simp)), hpr]
  show fderiv ℝ (P' j) _ (freeVector p i β N j s w, 0) = _
  rw [hd _ ⟨s, hs', rfl, w, hw, rfl⟩, hPw w hw]

end CobordismSingularities.Extend
