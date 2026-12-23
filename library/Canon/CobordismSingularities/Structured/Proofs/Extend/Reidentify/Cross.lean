import Canon.CobordismSingularities.Structured.Proofs.Extend.Reidentify.Move
import Canon.CobordismSingularities.Structured.Proofs.Extend.Reidentify.Pullback

/-!
# The automorphisms of a reidentification commute with all bands

Where the band of the reidentified wall meets that of another wall a vector is one near a corner
of the deeper link, so the new vector of the one link gives that of the other: at the walls of
greater codimension the part of the link vector at the reidentified link is replaced, at those of
smaller codimension the vector of the link is kept.

## Main results

* `CobordismSingularities.Extend.exists_cornerPoint`: the corners of framed links.
* `CobordismSingularities.Extend.IsReidentification.exists_reVector_bandVector`: the walls of
  greater codimension.
* `CobordismSingularities.Extend.IsReidentification.reVector_bandVector_of_lt`: those of smaller
  codimension.
* `CobordismSingularities.Extend.IsReidentification.isBandAut`: both together.
-/

open Bundle Function HigherBord Set

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m l : ℕ} {K : Fin n → ℕ} {X : SingularityShape n k}
  {p : X.toStructured.Tuple m K l} {W w : ℝ} {β : Fin m}

section Corner

variable {I : Fin k} {i' : Fin (I : ℕ)} {q : FamilyVector n l × PointVector} {a b : ℝ}
  {e : PointVector}

/-- **Corners of framed links.** A vector of the wall of codimension `i' + 1` over a moved vector
of the wall of codimension `I + 1`, moved, is a moved vector of the latter over the corner
point. -/
theorem exists_cornerPoint (hX : ∀ i x, X.IsLink i x) (hflat : IsFlat W p)
    {j : Fin ((i' : ℕ) + 1)} (hq : q ∈ wallSource p I i'.succ β) (ha : 0 ≤ a) (haW : a < W)
    (he : (bandVector p I i'.succ β q a b, e) ∈ wallSource p (i'.castLE I.isLt.le) j β) {a' : ℝ}
    (ha' : 0 ≤ a') (ha'W : a' < W) (b' : ℝ) :
    (q.1, cornerPoint I i' a' b' q.2 e) ∈
        wallSource p I (j.castLE (Nat.succ_le_succ i'.isLt.le)) β ∧
      bandVector p (i'.castLE I.isLt.le) j β (bandVector p I i'.succ β q a b, e) a' b' =
        bandVector p I (j.castLE (Nat.succ_le_succ i'.isLt.le)) β
          (q.1, cornerPoint I i' a' b' q.2 e) a b := by
  obtain ⟨p', ⟨zS, -, -, hp'⟩, h⟩ := exists_bandVector_corner (j' := j) hflat hq ha haW he
    (exists_linkWall_of_isLinkFibre (SingularityShape.isLinkFibre_toStructured hX I))
  obtain ⟨-, -, -, -, -, -, hpt⟩ := hp'
  obtain rfl : p' = productPoint I i' q.2 e := hpt
  exact h a' b' ha' ha'W

/-- At a corner the part at the shorter link is replaced. -/
theorem newSource_cornerPoint (hX : ∀ i x, X.IsLink i x) (hq : q ∈ wallSource p I i'.succ β)
    (v : PointVector) :
    newSource i' I (cornerPoint I i' a b q.2 e) v = cornerPoint I i' a b q.2 v := by
  obtain ⟨zS, -, zE, hE, -, rfl⟩ := hq
  have key : ∀ (eS e v : ℕ → ℝ) (a : ℝ), (∀ c, eS (linkCoord I i' c) = 0) →
      linkReplace I i' (Pi.single (radialCoord I i') a + (linkEmb I i' e + eS)) v =
        Pi.single (radialCoord I i') a + (linkEmb I i' v + eS) := fun eS e v a h0 => by
    have h1 : linkProj I i' (Pi.single (radialCoord I i') a + (linkEmb I i' e + eS)) = e := by
      funext c
      simp [linkProj, h0, linkEmb_apply_linkCoord i'.isLt.le,
        Pi.single_eq_of_ne (linkCoord_ne_radialCoord i'.isLt c)]
    rw [linkReplace, h1, show linkEmb I i' v = linkEmb I i' (v - e) + linkEmb I i' e by
      rw [← linkEmb_add i'.isLt.le, sub_add_cancel]]
    abel
  have h0 := fun c => eq_zero_of_mem_link hX hE (r := linkCoord I i' c)
    (linkCoord_notMem_stratumCoords i'.isLt (by simp) c)
  rw [newSource, if_neg i'.isLt.ne']
  exact Prod.ext (key _ e.1 v.1 a fun c => (h0 c).1) (key _ e.2 v.2 b fun c => (h0 c).2)

/-- Along a band the links over the strata stay the same. -/
theorem bandVector_mem_wallSource (hkn : k ≤ n) (hX : ∀ i x, X.IsLink i x) (hflat : IsFlat W p)
    {j : Fin ((i' : ℕ) + 1)} (hq : q ∈ wallSource p I i'.succ β) (ha : 0 ≤ a) (haW : a < W)
    (he : (bandVector p I i'.succ β q a b, e) ∈ wallSource p (i'.castLE I.isLt.le) j β) {a' : ℝ}
    (ha' : 0 ≤ a') (ha'W : a' < W) (b' : ℝ) :
    (bandVector p I i'.succ β q a' b', e) ∈ wallSource p (i'.castLE I.isLt.le) j β := by
  obtain ⟨⟨y, v⟩, hz, e1, hev⟩ := mem_wallSource_iff.1 he
  obtain rfl : y = bandVector p I i'.succ β q a b := e1
  obtain ⟨zS, hS, hS1, hlink⟩ :=
    (mem_strata_bandVector_iff (j := i'.succ) hflat hq ha haW).1 hz
  have hreg := isRegularLink_toStructured hkn hX I i'.succ
  obtain ⟨v', hv'⟩ := hreg.full _ hlink b' zS.2 rfl
  refine mem_wallSource_iff.2 ⟨(bandVector p I i'.succ β q a' b', v'),
    (mem_strata_bandVector_iff (j := i'.succ) hflat hq ha' ha'W).2 ⟨zS, hS, hS1, hv'⟩, rfl, ?_⟩
  show (v'.proj, e) ∈ _
  rw [hreg.proj_eq _ hv' _ hlink rfl rfl]
  exact hev

end Corner

variable {i : Fin k} {κ : Fin ((i : ℕ) + 1) → Fin m → FamilyVector n l → PointVector}

namespace IsReidentification

/-- The radial coordinates and those of the deeper stratum stay. -/
theorem reVector_apply_of_mem (h : IsReidentification X i W w p κ) (hflat : IsFlat W p)
    {j : Fin ((i : ℕ) + 1)} {y : FamilyVector n l}
    (hy : y ∈ Prod.fst '' p.strata (j.castLE (Nat.succ_le_succ i.isLt.le)) β) {c : ℕ}
    (hc : c = radialCoord k i ∨ c ∈ stratumCoords k ((i : ℕ) + 1)) :
    (reVector i W p κ (j.castLE (Nat.succ_le_succ i.isLt.le)) β y).1.1 c = y.1.1 c ∧
      (reVector i W p κ (j.castLE (Nat.succ_le_succ i.isLt.le)) β y).2.1 c = y.2.1 c := by
  rcases le_or_gt W (y.1.1 (radialCoord k i)) with hW | hW
  · rw [reVector_of_le hW]
    exact ⟨rfl, rfl⟩
  obtain ⟨q, hq, ha, hy'⟩ := exists_eq_bandVector hflat hy hW
  have hM := reVector_bandVector (κ := κ) hq hW (y.2.1 (radialCoord k i))
  rw [← hy'] at hM
  rw [hM]
  rcases eq_or_ne c (radialCoord k i) with rfl | hne
  · exact bandVector_radial _ _ _
  · have hm := h.mem j β q hq _ (y.2.1 (radialCoord k i)) ha hW
    rw [← hy'] at hm
    obtain ⟨h1, h2⟩ := bandVector_apply_of_mem hm (y.1.1 (radialCoord k i))
      (y.2.1 (radialCoord k i)) (hc.resolve_left hne) hne
    refine ⟨h1.trans ?_, h2.trans ?_⟩
    · conv_rhs => rw [hy']
      exact (bandVector_apply_of_mem hq _ _ (hc.resolve_left hne) hne).1.symm
    · conv_rhs => rw [hy']
      exact (bandVector_apply_of_mem hq _ _ (hc.resolve_left hne) hne).2.symm

/-- A moved vector of a stratum has the same links over it. -/
theorem reVector_mem_wallSource_iff (h : IsReidentification X i W w p κ) (hflat : IsFlat W p)
    (hB : ∀ j β, IsFibreAut (Prod.fst '' p.strata j β) (reVector i W p κ j β)) {I : Fin k}
    {J : Fin ((I : ℕ) + 1)} {s : FamilyVector n l} (hs : s ∈ Prod.fst '' p.strata I.succ β)
    {e : PointVector} :
    (reVector i W p κ I.succ β s, e) ∈ wallSource p I J β ↔ (s, e) ∈ wallSource p I J β := by
  obtain ⟨z, hz, rfl⟩ := hs
  obtain ⟨z', hz', he⟩ := (hB I.succ β).bijOn.mapsTo ⟨z, hz, rfl⟩
  have hl := h.proj_eq hflat hz hz' he
  constructor
  · intro hm
    obtain ⟨z₁, hz₁, e1, hv⟩ := mem_wallSource_iff.1 hm
    obtain rfl := eq_of_fst_eq (p.2.1 I.succ) β hz₁ hz' (e1.trans he.symm)
    exact mem_wallSource_iff.2 ⟨z, hz, rfl, hl ▸ hv⟩
  · intro hm
    obtain ⟨z₁, hz₁, e1, hv⟩ := mem_wallSource_iff.1 hm
    obtain rfl := eq_of_fst_eq (p.2.1 I.succ) β hz₁ hz e1
    exact mem_wallSource_iff.2 ⟨z', hz', he, hl.symm ▸ hv⟩

/-- **At the walls of the codimensions `I + 1 ≥ i + 1`** the part of the vector of the link at
the link of codimension `i + 1` is replaced in the band. -/
theorem exists_reVector_bandVector (h : IsReidentification X i W w p κ) (hkn : k ≤ n)
    (hX : ∀ i x, X.IsLink i x) (hflat : IsFlat W p) {I : Fin k} (hi : i ≤ I)
    (j : Fin ((i : ℕ) + 1)) {q : FamilyVector n l × PointVector}
    (hq : q ∈ wallSource p I (j.castLE (Nat.succ_le_succ hi)) β) :
    ∃ q' ∈ wallSource p I (j.castLE (Nat.succ_le_succ hi)) β, q'.1 = q.1 ∧
      q'.2 = (if (wallImage p I (j.castLE (Nat.succ_le_succ hi)) β q).1.1 (radialCoord k i) < W
        then newSource i I q.2
          (κ j β (wallImage p I (j.castLE (Nat.succ_le_succ hi)) β q)) else q.2) ∧
      ∀ a b : ℝ, 0 ≤ a → a < w →
        reVector i W p κ (j.castLE (Nat.succ_le_succ i.isLt.le)) β
            (bandVector p I (j.castLE (Nat.succ_le_succ hi)) β q a b) =
          bandVector p I (j.castLE (Nat.succ_le_succ hi)) β q' a b := by
  have hW : 0 < W := h.pos.trans_le h.le
  rcases hi.eq_or_lt with rfl | hlt
  · have hq' : q ∈ wallSource p i j β := hq
    have hm := h.mem j β q hq' 0 0 le_rfl hW
    rw [bandVector_zero hq'] at hm
    refine ⟨(q.1, κ j β (wallImage p i j β q)), hm, rfl, ?_, fun a b ha haw => ?_⟩
    · rw [if_pos]
      · rw [newSource, if_pos rfl]
        rfl
      · exact lt_of_eq_of_lt (wallFun_proj hq').2.2.1 hW
    · refine (reVector_bandVector (j := j) hq' (haw.trans_le h.le) b).trans ?_
      rw [h.const j β q hq' a b ha haw, bandVector_zero hq']
      rfl
  set jI := j.castLE (Nat.succ_le_succ hi)
  set jk := j.castLE (Nat.succ_le_succ i.isLt.le)
  let i' : Fin (I : ℕ) := ⟨i, hlt⟩
  have hne : radialCoord k i ≠ radialCoord k I := by
    have := I.isLt
    have : (i : ℕ) < I := hlt
    unfold radialCoord
    omega
  have hmemI : radialCoord k I ∈ stratumCoords k ((i : ℕ) + 1) :=
    radialCoord_mem_stratumCoords hlt I.isLt
  set y := wallImage p I jI β q with hydef
  have hra : ∀ a b, (bandVector p I jI β q a b).1.1 (radialCoord k i) = y.1.1 (radialCoord k i) :=
    fun a b => update_of_ne hne _ _
  rcases le_or_gt W (y.1.1 (radialCoord k i)) with hWy | hWy
  · refine ⟨q, hq, rfl, by rw [if_neg hWy.not_gt], fun a b _ _ => reVector_of_le ?_⟩
    rw [hra]
    exact hWy
  set ai := y.1.1 (radialCoord k i)
  set bi := y.2.1 (radialCoord k i)
  have hyV : y ∈ wallVectors p I jI β :=
    (wallImage_image (isRegularLink_toStructured hkn hX I jI)).le ⟨q, hq, rfl⟩
  obtain ⟨q₁, hq₁, hai, hy₁⟩ : ∃ q₁ ∈ wallSource p i j β, 0 ≤ ai ∧
      y = bandVector p i j β q₁ ai bi := exists_eq_bandVector (j := j) hflat hyV.1 hWy
  obtain ⟨hr1, hr2⟩ : q₁.1.1.1 (radialCoord k I) = 0 ∧ q₁.1.2.1 (radialCoord k I) = 0 := by
    obtain ⟨h1, h2⟩ := bandVector_apply_of_mem (i := i) (j := j) hq₁ ai bi hmemI hne.symm
    rw [← hy₁] at h1 h2
    exact ⟨h1.symm.trans hyV.2.1, h2.symm.trans hyV.2.2⟩
  obtain ⟨qS, hqS, hS⟩ :
      ∃ qS ∈ wallSource p I i'.succ β, q₁.1 = bandVector p I i'.succ β qS 0 0 := by
    obtain ⟨z, hz, hz1, -⟩ := mem_wallSource_iff.1 hq₁
    have hw : q₁.1 ∈ wallVectors p I i'.succ β := ⟨⟨z, hz, hz1⟩, hr1, hr2⟩
    rw [← wallImage_image (isRegularLink_toStructured hkn hX I i'.succ)] at hw
    obtain ⟨qS, hqS, he⟩ := hw
    exact ⟨qS, hqS, by rw [bandVector_zero hqS, he]⟩
  have hq₁' : (bandVector p I i'.succ β qS 0 0, q₁.2) ∈ wallSource p i j β := by
    rw [← hS]
    exact hq₁
  obtain ⟨hqC, hC⟩ :=
    exists_cornerPoint (I := I) (i' := i') (j := j) hX hflat hqS le_rfl hW hq₁' hai hWy bi
  have hqe : q = (qS.1, cornerPoint I i' ai bi qS.2 q₁.2) := by
    refine injOn_wallImage hq hqC ?_
    rw [← bandVector_zero hqC, ← hC, ← hS]
    exact hy₁
  set v := κ j β y with hv
  have hslide : ∀ a b, 0 ≤ a → a < w →
      κ j β (bandVector p i j β (bandVector p I i'.succ β qS a b, q₁.2) ai bi) = v :=
    fun a b ha haw => by
    have := h.slide I hlt j β q₁ hq₁ (by rw [hr1]; exact h.pos) a b ai bi ha haw hai hWy
    rw [hS, setCoord_bandVector, ← hy₁] at this
    exact this
  have hnew : ∀ a b, 0 ≤ a → a < w →
      (qS.1, cornerPoint I i' ai bi qS.2 v) ∈ wallSource p I jI β ∧
      reVector i W p κ jk β (bandVector p I jI β q a b) =
        bandVector p I jI β (qS.1, cornerPoint I i' ai bi qS.2 v) a b := fun a b ha haw => by
    have haW := haw.trans_le h.le
    have hm : (bandVector p I i'.succ β qS a b, q₁.2) ∈ wallSource p i j β :=
      bandVector_mem_wallSource (I := I) (i' := i') (j := j) hkn hX hflat hqS le_rfl hW hq₁' ha
        haW b
    have hm' := h.mem j β _ hm ai bi hai hWy
    rw [hslide a b ha haw] at hm'
    obtain ⟨h1, h2⟩ := exists_cornerPoint (I := I) (i' := i') (j := j) hX hflat hqS ha
      haW hm' hai hWy bi
    refine ⟨h1, ?_⟩
    rw [hqe]
    obtain ⟨-, h3⟩ := exists_cornerPoint (I := I) (i' := i') (j := j) hX hflat hqS ha
      haW hm hai hWy bi
    refine (congrArg (reVector i W p κ jk β) h3.symm).trans
      ((reVector_bandVector (j := j) hm hWy bi).trans ?_)
    rw [hslide a b ha haw]
    exact h2
  refine ⟨(qS.1, cornerPoint I i' ai bi qS.2 v), (hnew 0 0 le_rfl h.pos).1,
    (congrArg Prod.fst hqe).symm, ?_, fun a b ha haw => (hnew a b ha haw).2⟩
  rw [if_pos hWy, congrArg Prod.snd hqe]
  exact (newSource_cornerPoint hX hqS v).symm

/-- **At the walls of smaller codimensions** the vector of the link is kept. -/
theorem reVector_bandVector_of_lt (h : IsReidentification X i W w p κ) (hkn : k ≤ n)
    (hX : ∀ i x, X.IsLink i x)
    (hflat : IsFlat W p) (hB : ∀ j β, IsFibreAut (Prod.fst '' p.strata j β) (reVector i W p κ j β))
    {I : Fin k} (hi : I < i) (J : Fin ((I : ℕ) + 1)) {q : FamilyVector n l × PointVector}
    (hq : q ∈ wallSource p I J β) {a : ℝ} (ha : 0 ≤ a) (haw : a < w) (b : ℝ) :
    (reVector i W p κ I.succ β q.1, q.2) ∈ wallSource p I J β ∧
      reVector i W p κ (J.castLE (Nat.succ_le_succ I.isLt.le)) β (bandVector p I J β q a b) =
        bandVector p I J β (reVector i W p κ I.succ β q.1, q.2) a b := by
  obtain ⟨zS, hS, hS1, -⟩ := mem_wallSource_iff.1 hq
  have hqV : q.1 ∈ Prod.fst '' p.strata I.succ β := ⟨zS, hS, hS1⟩
  have hq' := (h.reVector_mem_wallSource_iff hflat hB hqV).2 hq
  refine ⟨hq', ?_⟩
  let i' : Fin (i : ℕ) := ⟨I, hi⟩
  have hne : radialCoord k i ≠ radialCoord k I := by
    have := i.isLt
    have : (I : ℕ) < i := hi
    unfold radialCoord
    omega
  have hr := bandVector_apply_of_mem hq a b
    (radialCoord_mem_stratumCoords (show (I : ℕ) < i from hi) i.isLt) hne
  rcases le_or_gt W (q.1.1.1 (radialCoord k i)) with hW | hW
  · have e : reVector i W p κ I.succ β q.1 = q.1 := reVector_of_le hW
    rw [e]
    exact reVector_of_le (hW.trans_eq hr.1.symm)
  set ai := q.1.1.1 (radialCoord k i)
  set bi := q.1.2.1 (radialCoord k i)
  obtain ⟨qS, hqS, hai, hS'⟩ : ∃ qS ∈ wallSource p i i'.succ β, 0 ≤ ai ∧
      q.1 = bandVector p i i'.succ β qS ai bi :=
    exists_eq_bandVector (j := i'.succ) hflat hqV hW
  have hM : reVector i W p κ I.succ β q.1 =
      bandVector p i i'.succ β (qS.1, κ i'.succ β (bandVector p i i'.succ β qS ai bi)) ai bi := by
    rw [hS']
    exact reVector_bandVector (j := i'.succ) hqS hW bi
  rw [hM] at hq' ⊢
  have hqe : q = (bandVector p i i'.succ β qS ai bi, q.2) := Prod.ext hS' rfl
  have haW := haw.trans_le h.le
  obtain ⟨hC, hCe⟩ := exists_cornerPoint (I := i) (i' := i') (j := J) hX hflat hqS hai hW
    (hqe ▸ hq) ha haW b
  obtain ⟨-, hCe'⟩ := exists_cornerPoint (I := i) (i' := i') (j := J) hX hflat
    (h.mem i'.succ β qS hqS ai bi hai hW) hai hW hq' ha haW b
  have he := bandVector_mem_wallSource (I := i) (i' := i') (j := J) hkn hX hflat hqS hai hW
    (hqe ▸ hq) le_rfl (h.pos.trans_le h.le) 0
  rw [bandVector_zero hqS] at he
  rw [hqe]
  refine (congrArg (reVector i W p κ _ β) hCe).trans
    ((reVector_bandVector (j := J.castLE (Nat.succ_le_succ i'.isLt.le)) hC hW bi).trans ?_)
  rw [h.band i' J β qS.1 qS.2 q.2 a b ha haw hqS he ai bi hai hW]
  exact hCe'.symm

/-- **The automorphisms commute with the bands of all walls.** -/
theorem isBandAut (h : IsReidentification X i W w p κ) (hkn : k ≤ n) (hX : ∀ i x, X.IsLink i x)
    (hflat : IsFlat W p) : IsBandAut w p (reVector i W p κ) := by
  have hB : ∀ j β, IsFibreAut (Prod.fst '' p.strata j β) (reVector i W p κ j β) := fun j β => by
    rcases lt_or_ge (i : ℕ) j with hj | hj
    · rw [show reVector i W p κ j β = id from funext fun y => reVector_of_lt hj y]
      exact isFibreAut_id _
    · exact h.isFibreAut (j := ⟨j, Nat.lt_succ_of_le hj⟩) hflat
        (isRegularLink_toStructured hkn hX i _)
  refine ⟨hB, fun I J β q hq => ?_, fun I J β q' hq' => ?_⟩
  · rcases lt_or_ge (i : ℕ) J with hJ | hJ
    · have hI : (i : ℕ) < I.succ := lt_of_lt_of_le hJ J.isLt.le
      exact ⟨q, hq, (reVector_of_lt hI _).symm, fun a b _ _ =>
        reVector_of_lt (j := J.castLE (Nat.succ_le_succ I.isLt.le)) hJ _⟩
    rcases lt_or_ge (I : ℕ) i with hI | hI
    · exact ⟨_, (h.reVector_bandVector_of_lt hkn hX hflat hB hI J hq le_rfl h.pos 0).1, rfl,
        fun a b ha haw => (h.reVector_bandVector_of_lt hkn hX hflat hB hI J hq ha haw b).2⟩
    obtain ⟨q', hq', e, -, hband⟩ :=
      h.exists_reVector_bandVector hkn hX hflat hI ⟨J, Nat.lt_succ_of_le hJ⟩ hq
    exact ⟨q', hq', e.trans (reVector_of_lt (Nat.lt_succ_of_le hI) _).symm, hband⟩
  · rcases lt_or_ge (i : ℕ) J with hJ | hJ
    · exact ⟨q', hq', reVector_of_lt (j := J.castLE (Nat.succ_le_succ I.isLt.le)) hJ _⟩
    rcases lt_or_ge (I : ℕ) i with hI | hI
    · obtain ⟨zS, hS, hS1, -⟩ := mem_wallSource_iff.1 hq'
      obtain ⟨s, hs, hse⟩ := (hB I.succ β).bijOn.surjOn ⟨zS, hS, hS1⟩
      have hq : (s, q'.2) ∈ wallSource p I J β :=
        (h.reVector_mem_wallSource_iff hflat hB hs).1 (by rw [hse]; exact hq')
      refine ⟨_, hq, ?_⟩
      have := (h.reVector_bandVector_of_lt hkn hX hflat hB hI J hq le_rfl h.pos 0).2
      rw [bandVector_zero hq] at this
      simp only [hse, bandVector_zero hq', Prod.mk.eta] at this
      exact this
    have hwall := wallImage_image (p := p) (β := β) (isRegularLink_toStructured hkn hX I J)
    obtain ⟨hV, h1, h2⟩ := hwall.le ⟨q', hq', rfl⟩
    obtain ⟨y, hy, hye⟩ := (hB _ β).bijOn.surjOn hV
    obtain ⟨e1, e2⟩ := h.reVector_apply_of_mem hflat (j := ⟨J, Nat.lt_succ_of_le hJ⟩) hy
      (c := radialCoord k I) (hI.eq_or_lt.imp (fun e => by rw [e])
        fun hlt => radialCoord_mem_stratumCoords hlt I.isLt)
    have hye' : reVector i W p κ
        (Fin.castLE (Nat.succ_le_succ i.isLt.le) ⟨J, Nat.lt_succ_of_le hJ⟩) β y =
        wallImage p I J β q' := hye
    rw [hye'] at e1 e2
    obtain ⟨q, hq, hqy⟩ := hwall.ge ⟨hy, e1.symm.trans h1, e2.symm.trans h2⟩
    exact ⟨q, hq, by rw [hqy]; exact hye⟩

end IsReidentification

end CobordismSingularities.Extend
