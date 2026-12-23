import Canon.CobordismSingularities.Structured.Proofs.Extend.Approximation.BandExtend
import Canon.CobordismSingularities.Structured.Proofs.Extend.Formula.Homotopy
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.FibreSubmanifold

/-!
# The new link vectors are bijections

Over a point of the stratum the new link points are products near the corners of the link, so they
extend to a symmetric map of the closed double; moving the radial coordinate of the band from the
edge is a homotopy of it through immersions, from the identity.  So the new link points are
bijections of the points of the link, and the new link vectors, affine over each point with
injective linear part, bijections of its vectors.

## Main results

* `CobordismSingularities.Extend.IsStage.exists_bandFamily_reLink`: the smooth maps, products in
  the bands.
* `CobordismSingularities.Extend.IsStage.bijOn_reLink`: the bijections.
-/

open Bundle Filter HigherBord Set Topology
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m l : ℕ} {K : Fin n → ℕ} {X : SingularityShape n k} {i : Fin k}
  {R : ∀ x : (X.toStructured.bundle i.succ).Base, LinkRetraction X.toStructured i x}
  {W : ℝ} {τ A C : (Fin (l + 1) → ℝ) → ℝ}
  {G : Fin ((i : ℕ) + 1) → Fin m → (ℕ → ℝ) → TotalInf n l → ℕ → ℝ}
  {p : X.toStructured.Tuple m K l} {j : Fin ((i : ℕ) + 1)} {β : Fin m}
  {zS : X.toStructured.Graph i.succ l}

variable (h : IsStage X i R W τ A C G p) (hX : ∀ i x, X.IsLink i x) (hk : k ≤ n)

include h hX hk in
/-- **The smooth maps are products in the bands**, on open sets around the points of the link. -/
theorem IsStage.exists_bandFamily_reLink (hS : zS ∈ p.strata i.succ β) {M N : ℕ}
    (hroom : IsLinkRoom X.toStructured i zS.2.proj M N) :
    ∃ c > (0 : ℝ), ∃ (O : Fin ((i : ℕ) + 1) → Set ((Fin N → ℝ) × ℝ))
      (P : Fin ((i : ℕ) + 1) → (Fin N → ℝ) × ℝ → Fin N → ℝ),
      (linkBandCoords N i.isLt).IsBandFamily (fun _ _ => 1) c O P ∧
      ∀ j, ∀ v w : ℕ → ℝ, (zS.2.proj, (v, w)) ∈ X.toStructured.linkVectors i j → ∀ a : ℝ,
        let e := reLink X i R W τ G p j β (bandVector p i j β ((zS.1.1, 0), (v, w)) a 0)
        (restrictSeq N (linkEmb k i v), a) ∈ O j ∧
          P j (restrictSeq N (linkEmb k i v), a) = restrictSeq N (linkEmb k i e.1) ∧
          fderiv ℝ (P j) (restrictSeq N (linkEmb k i v), a) (restrictSeq N (linkEmb k i w), 0) =
            restrictSeq N (linkEmb k i e.2) := by
  have hreg := isRegularLink_toStructured hk hX i
  choose O P hO hP hsupp hval using fun j => h.exists_smooth_reLink hX hk hS N j
  obtain ⟨b, hb, hwidth⟩ := h.exists_band_width hX hk hS
  set x := zS.2.proj
  let B := linkBandCoords N i.isLt
  let E : (ℕ → ℝ) → Fin N → ℝ := fun v => restrictSeq N (linkEmb k i v)
  let S : Fin ((i : ℕ) + 1) → Set ((Fin N → ℝ) × ℝ) := fun j =>
    {q | ∃ v, (x, (v, (0 : ℕ → ℝ))) ∈ X.toStructured.linkVectors i j ∧ q.1 = E v}
  let T : Fin ((i : ℕ) + 1) → (Fin N → ℝ) × ℝ → Set ((Fin N → ℝ) × ℝ) := fun j q =>
    {u | u.2 = 0 ∧ ∃ v w, (x, (v, w)) ∈ X.toStructured.linkVectors i j ∧ q.1 = E v ∧ u.1 = E w}
  -- a vector near a corner
  have hband : ∀ (m' : Fin (i : ℕ)) (j : Fin ((i : ℕ) + 1)), j ≤ m'.castSucc → ∀ v w : ℕ → ℝ,
      (x, (v, w)) ∈ X.toStructured.linkVectors i j → |B.radial m' (E v)| < b → ∀ a : ℝ,
      ∃ eS : PointVector, (x, eS) ∈ X.toStructured.linkVectors i m'.succ ∧
        B.proj m' (E v) = E eS.1 ∧ B.proj m' (E w) = E eS.2 ∧
        P j (E v, a) = B.replace m' (E v) (P m'.succ (E eS.1, a)) ∧
        fderiv ℝ (P j) (E v, a) (E w, 0) =
          B.replace m' (E w) (fderiv ℝ (P m'.succ) (E eS.1, a) (E eS.2, 0)) := by
    intro m' j hj v w hvw hlt a
    have hq := mem_wallSource_zero hS hvw
    have hv0 := (hreg j).zero_mem hvw
    have hw' : (wallFun p i j β ((zS.1.1, 0), (v, w))).1 (radialCoord k m') < W / 2 := by
      rw [wallFun_fst_eq hq (mem_wallSource_zero hS hv0) rfl rfl]
      refine hwidth m' j hj v hv0 ?_
      rw [hroom.radial_linkEmb hv0] at hlt
      exact (le_abs_self _).trans_lt hlt
    obtain ⟨eS, hqS, hE1, hE2, hre⟩ := h.exists_reLink_band hX hk hq hj hw' a 0
    have hS₀ := exists_zero_vector (p.2.1 i.succ) β hS
    have hlkS : (x, eS) ∈ X.toStructured.linkVectors i m'.succ :=
      mem_linkVectors_of_mem_wallSource (zS := ((zS.1.1, 0), TotalSpace.mk zS.2.proj 0)) hqS hS₀ rfl
    have hp1 : B.proj m' (E v) = E eS.1 :=
      (keepCoords_restrictSeq N _ _).trans (congrArg _ hE1)
    have hp2 : B.proj m' (E w) = E eS.2 :=
      (keepCoords_restrictSeq N _ _).trans (congrArg _ hE2)
    obtain ⟨-, hv1, hd1⟩ := hval j M hroom v w hvw a
    obtain ⟨-, hv2, hd2⟩ := hval m'.succ M hroom eS.1 eS.2 hlkS a
    have hlin : ∀ v₁ v₂ v₃ : ℕ → ℝ, E (v₁ - v₂ + v₃) = E v₁ + (E v₃ - E v₂) := fun v₁ v₂ v₃ => by
      simp only [E, linkEmb_add i.isLt.le, linkEmb_sub i.isLt.le]
      funext c
      simp only [restrictSeq, Pi.add_apply, Pi.sub_apply]
      ring
    refine ⟨eS, hlkS, hp1, hp2, ?_, ?_⟩
    · rw [hv1, hv2, hre, BandCoords.replace, hp1]
      exact hlin v eS.1 _
    · rw [hd1, hd2, hre, BandCoords.replace, hp2]
      exact hlin w eS.2 _
  have hw1 : B.IsWidth (fun (_ : Fin (i : ℕ)) (_ : (Fin N → ℝ) × ℝ) => (1 : ℝ)) :=
    ⟨fun _ => contDiff_const, fun _ _ => one_pos, fun _ _ => rfl⟩
  have hSO : ∀ j, S j ⊆ O j := by
    rintro j ⟨y, a⟩ ⟨v, hv, rfl⟩
    exact (hval j M hroom v 0 hv a).1
  obtain ⟨O', P', hF, hP'⟩ := BandCoords.exists_isBandFamily_correct (B := B) (S := S) (T := T)
    hw1 (half_pos hb).le (half_lt_self hb) hO hP hSO
    (fun m' z hz _ => hsupp m'.succ m' rfl z hz) (by
      rintro m' j hj ⟨y, a⟩ ⟨v, hv, rfl : y = _⟩ hlt
      have hlt' : |B.radial m' (E v)| < b := (show _ < b * (1 : ℝ) from hlt).trans_eq (mul_one b)
      obtain ⟨eS, hlkS, hp1, -, hval1, -⟩ := hband m' j hj v 0 hv hlt' a
      refine ⟨⟨eS.1, (hreg m'.succ).zero_mem hlkS, hp1⟩, by rw [hval1, hp1], ?_⟩
      rintro ⟨u, t⟩ ⟨rfl : t = 0, v', w, hvw, hvv, rfl : u = _⟩
      dsimp only at hvv
      obtain ⟨eS, hlkS, hp1, hp2, -, hd⟩ := hband m' j hj v' w hvw (hvv ▸ hlt') a
      refine ⟨⟨rfl, eS.1, eS.2, hlkS, ?_, hp2⟩, ?_⟩
      · rw [hvv, hp1]
      · rw [hvv, hp1, hp2, hd])
  refine ⟨b / 2, half_pos hb, O', P', hF, fun j v w hvw a => ?_⟩
  obtain ⟨-, hv1, hd1⟩ := hval j M hroom v w hvw a
  have hmem : (E v, a) ∈ S j := ⟨v, (hreg j).zero_mem hvw, rfl⟩
  obtain ⟨hsub, hfix⟩ := hP' j
  obtain ⟨h1, h2⟩ := hfix _ hmem
  exact ⟨hsub hmem, h1.trans hv1, (h2 _ ⟨rfl, v, w, hvw, rfl, rfl⟩).trans hd1⟩

include h hX hk in
/-- **The new link vectors are bijections** of the vectors of the link over every point and radial
coordinate. -/
theorem IsStage.bijOn_reLink (j : Fin ((i : ℕ) + 1)) (β : Fin m) (s : FamilyVector n l)
    (a b : ℝ) :
    BijOn (fun e => reLink X i R W τ G p j β (bandVector p i j β (s, e) a b))
      {e | (s, e) ∈ wallSource p i j β} {e | (s, e) ∈ wallSource p i j β} := by
  classical
  by_cases hne : ∃ e, (s, e) ∈ wallSource p i j β
  swap
  · exact ⟨fun e he => absurd ⟨e, he⟩ hne, fun e he => absurd ⟨e, he⟩ hne,
      fun e he => absurd ⟨e, he⟩ hne⟩
  obtain ⟨e₀, he₀⟩ := hne
  obtain ⟨zS, hS, rfl, -⟩ := mem_wallSource_iff.1 he₀
  have hn : (i : ℕ) < n := i.isLt.trans_le hk
  have hXf := SingularityShape.isLinkFibre_toStructured hX i
  have hreg := isRegularLink_toStructured hk hX i j
  have hS₀ := exists_zero_vector (p.2.1 i.succ) β hS
  set x := zS.2.proj
  have hsrc : ∀ e, (zS.1, e) ∈ wallSource p i j β ↔
      (x, e) ∈ X.toStructured.linkVectors i j := fun e =>
    ⟨fun he => mem_linkVectors_of_mem_wallSource he hS rfl,
      fun he => mem_wallSource_iff.2 ⟨zS, hS, rfl, he⟩⟩
  obtain ⟨M, N₀, hN⟩ := exists_isLinkRoom (x := x) hXf hn
  obtain ⟨hkN, hroom⟩ := hN N₀ le_rfl
  obtain ⟨c, hc, O, P, hF, hval⟩ := h.exists_bandFamily_reLink hX hk hS hroom
  let B := linkBandCoords N₀ i.isLt
  let e : Fin (i : ℕ) → Fin N₀ → ℝ := fun m' =>
    Pi.single ⟨radialCoord k m', by
      have := m'.isLt
      have := i.isLt
      unfold radialCoord
      omega⟩ 1
  have he : B.IsRadialFrame e := isRadialFrame_linkBandCoords i.isLt hkN
  obtain ⟨g, hg, hgP, hgsym⟩ := BandCoords.exists_reflectionExtension he hc hF
  set D := linkDouble X.toStructured i x N₀ j
  let E : (ℕ → ℝ) → Fin N₀ → ℝ := fun v => restrictSeq N₀ (linkEmb k i v)
  have hfib := isFibrewiseSubmanifold_linkDouble hXf hn hroom j Unit
  have hrank : ∀ y ∈ D, Module.finrank ℝ (Submodule.span ℝ (tangentConeAt ℝ D y)) =
      (i : ℕ) - (j : ℕ) := fun y hy => hfib.finrank_span_tangentConeAt (p := (y, ())) hy
  let f : (ℕ → ℝ) → (ℕ → ℝ) → ℝ → PointVector := fun v w a =>
    reLink X i R W τ G p j β (bandVector p i j β ((zS.1.1, 0), (v, w)) a 0)
  have hf : ∀ v w, (x, (v, w)) ∈ X.toStructured.linkVectors i j → ∀ a,
      (x, f v w a) ∈ X.toStructured.linkVectors i j := fun v w hvw a =>
    mem_linkVectors_of_mem_wallSource (zS := ((zS.1.1, 0), TotalSpace.mk zS.2.proj 0))
      (h.reLink_mem hX hk (mem_wallSource_zero hS hvw) a 0) hS₀ rfl
  have hinj : ∀ v, (x, (v, (0 : ℕ → ℝ))) ∈ X.toStructured.linkVectors i j → ∀ w w',
      (x, (v, w)) ∈ X.toStructured.linkVectors i j →
      (x, (v, w')) ∈ X.toStructured.linkVectors i j → ∀ a, (f v w a).2 = (f v w' a).2 → w = w' := by
    intro v hv w w' hw hw' a he'
    by_contra hne
    have hsum := h.reLink_smul_add hX hk (mem_wallSource_zero hS hw)
      (mem_wallSource_zero hS hw') rfl rfl a 0 0 1 (-1)
    simp only [smul_zero, add_zero, mul_zero] at hsum
    refine h.reLink_snd_ne_zero hX hk
      (mem_wallSource_zero hS (hreg.smul_add x v w w' hw hw' 1 (-1))) rfl
      (fun h0 => hne (sub_eq_zero.1 (by simpa [sub_eq_add_neg] using h0))) a ?_
    rw [hsum]
    simp only [one_smul, neg_smul]
    exact add_neg_eq_zero.2 he'
  have hEinj : ∀ {q q' : PointVector}, (x, q) ∈ X.toStructured.linkVectors i j →
      (x, q') ∈ X.toStructured.linkVectors i j →
      (E q.1 = E q'.1 → q.1 = q'.1) ∧ (E q.2 = E q'.2 → q.2 = q'.2) := fun hq hq' =>
    ⟨fun he' => linkEmb_injective i.isLt.le ((hroom.extendZero_linkEmb hq).1.symm.trans
        ((congrArg (extendZero N₀) he').trans (hroom.extendZero_linkEmb hq').1)),
      fun he' => linkEmb_injective i.isLt.le ((hroom.extendZero_linkEmb hq).2.symm.trans
        ((congrArg (extendZero N₀) he').trans (hroom.extendZero_linkEmb hq').2))⟩
  -- the maps on the orthant
  have hon : ∀ v w, (x, (v, w)) ∈ X.toStructured.linkVectors i j → ∀ a,
      (B.fold e j (E v), a) ∈ O j ∧ g j (E v, a) = E (f v w a).1 ∧
        fderiv ℝ (g j) (E v, a) (E w, 0) = E (f v w a).2 := by
    intro v w hvw a
    obtain ⟨hO, hP1, hP2⟩ := hval j v w hvw a
    have hv := (hroom.mem_nonneg_iff hX (j := j) (y := E v)).2 ⟨v, hreg.zero_mem hvw, rfl⟩
    obtain ⟨hfold, hge⟩ := hgP j (E v, a) hv.2
    have hO' : (B.fold e j (E v), a) ∈ O j := by
      rw [hfold]
      exact hO
    refine ⟨hO', hge.trans hP1, ?_⟩
    rw [he.fderiv_eq (j := j) hv.2
      ((hg.contDiffOn j).contDiffAt ((hg.isOpen j).mem_nhds hO') |>.differentiableAt (by simp))
      ((hF.contDiffOn j).contDiffAt ((hF.isOpen j).mem_nhds hO) |>.differentiableAt (by simp))
      (Eventually.of_forall fun q hq => (hgP j q hq).2)]
    exact hP2
  have hpts := BandCoords.bijOn_nonneg (g := g j) he
    (hfib.isSubmanifold_fibre ()) (isCompact_linkDouble hXf hn hroom j)
    (fun m' hj y hy => ?sym) (hg.isOpen j) (hg.contDiffOn j)
    (fun m' hj q hq => ⟨show (B.fold e j (B.reflect e m' q.1), q.2) ∈ O j by
      rw [(hgsym m' j hj q).1]; exact hq, (hgsym m' j hj q).2 hq⟩)
    (fun y hy a => ?orth) (a₀ := W) (fun y hy => ?idn) a
  case sym =>
    have hlt : radialCoord k m' < N₀ := by
      have := m'.isLt
      have := i.isLt
      unfold radialCoord
      omega
    show B.reflect e m' y ∈ D
    convert update_neg_mem_linkDouble (N := N₀) hj hy hlt using 1
    funext c
    simp only [B, BandCoords.reflect, e, linkBandCoords, radialFunctional_apply, extendZero,
      dif_pos hlt, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    rcases eq_or_ne c ⟨radialCoord k m', hlt⟩ with rfl | hc
    · simp
      ring
    · simp [hc]
  case orth =>
    obtain ⟨v, hv, rfl⟩ := (hroom.mem_nonneg_iff hX).1 hy
    obtain ⟨hO, hg1, -⟩ := hon v 0 hv a
    refine ⟨hO, ?_, ?_⟩
    · rw [hg1]
      exact (hroom.mem_nonneg_iff hX).2 ⟨_, hreg.zero_mem (hf v 0 hv a), rfl⟩
    · intro u hu u' hu' huu
      obtain ⟨w, hw, rfl⟩ := (hroom.mem_span_iff hX hk hv).1 hu
      obtain ⟨w', hw', rfl⟩ := (hroom.mem_span_iff hX hk hv).1 hu'
      dsimp only at huu
      rw [(hon v w hw a).2.2, (hon v w' hw' a).2.2] at huu
      rw [hinj v hv w w' hw hw' a ((hEinj (hf v w hw a) (hf v w' hw' a)).2 huu)]
  case idn =>
    obtain ⟨v, hv, rfl⟩ := (hroom.mem_nonneg_iff hX).1 hy
    obtain ⟨-, hg1, -⟩ := hon v 0 hv W
    rw [hg1]
    have hold : f v 0 W = (v, 0) :=
      h.reLink_eq_old_of_lt hX hk (mem_wallSource_zero hS hv) 0 (half_lt_self h.pos)
    rw [hold]
  -- the vectors
  have hfst : ∀ v w, (x, (v, w)) ∈ X.toStructured.linkVectors i j →
      (reLink X i R W τ G p j β (bandVector p i j β (zS.1, (v, w)) a b)).1 = (f v w a).1 :=
    fun v w hvw => reLink_fst_eq ((hsrc _).2 hvw) (mem_wallSource_zero hS hvw) rfl rfl a b 0
  have hfst' : ∀ v w w', (x, (v, w)) ∈ X.toStructured.linkVectors i j →
      (x, (v, w')) ∈ X.toStructured.linkVectors i j → (f v w a).1 = (f v w' a).1 :=
    fun v w w' hw hw' =>
      reLink_fst_eq (mem_wallSource_zero hS hw) (mem_wallSource_zero hS hw') rfl rfl a 0 0
  have haff : ∀ v w, (x, (v, w)) ∈ X.toStructured.linkVectors i j →
      (reLink X i R W τ G p j β (bandVector p i j β (zS.1, (v, w)) a b)).2 =
        (reLink X i R W τ G p j β (bandVector p i j β (zS.1, (v, 0)) a b)).2 + (f v w a).2 := by
    intro v w hvw
    have hsum := h.reLink_smul_add hX hk ((hsrc (v, 0)).2 (hreg.zero_mem hvw))
      (mem_wallSource_zero hS hvw) rfl rfl a b 0 1 1
    simp only [one_smul, zero_add, one_mul, add_zero, smul_zero, mul_zero] at hsum
    exact hsum
  have hto : ∀ e ∈ {e | (zS.1, e) ∈ wallSource p i j β},
      reLink X i R W τ G p j β (bandVector p i j β (zS.1, e) a b) ∈
        {e | (zS.1, e) ∈ wallSource p i j β} := fun e he => h.reLink_mem hX hk he a b
  refine ⟨hto, ?_, ?_⟩
  · rintro ⟨v, w⟩ hvw ⟨v', w'⟩ hvw' he'
    obtain hvw := (hsrc _).1 hvw
    obtain hvw' := (hsrc _).1 hvw'
    dsimp only at he'
    have h1 : (f v w a).1 = (f v' w' a).1 := by
      rw [← hfst v w hvw, ← hfst v' w' hvw', he']
    obtain rfl : v = v' := by
      have hv := hreg.zero_mem hvw
      have hv' := hreg.zero_mem hvw'
      refine (hEinj hv hv').1 (hpts.injOn ((hroom.mem_nonneg_iff hX).2 ⟨v, hv, rfl⟩)
        ((hroom.mem_nonneg_iff hX).2 ⟨v', hv', rfl⟩) ?_)
      show g j (E v, a) = g j (E v', a)
      rw [(hon v w hvw a).2.1, (hon v' w' hvw' a).2.1, h1]
    have h2 := congrArg Prod.snd he'
    rw [haff v w hvw, haff v w' hvw'] at h2
    rw [hinj v (hreg.zero_mem hvw) w w' hvw hvw' a (add_left_cancel h2)]
  · rintro ⟨v', w'⟩ hvw'
    obtain hvw' := (hsrc _).1 hvw'
    obtain ⟨y, hy, hye⟩ := hpts.surjOn
      ((hroom.mem_nonneg_iff hX).2 ⟨v', hreg.zero_mem hvw', rfl⟩)
    obtain ⟨v, hv, rfl⟩ := (hroom.mem_nonneg_iff hX).1 hy
    dsimp only at hye
    rw [(hon v 0 hv a).2.1] at hye
    have hv' : (f v 0 a).1 = v' := (hEinj (hf v 0 hv a) hvw').1 hye
    have hc0 : (x, (v', (reLink X i R W τ G p j β
        (bandVector p i j β (zS.1, (v, 0)) a b)).2)) ∈ X.toStructured.linkVectors i j := by
      have := (hsrc _).1 (hto (v, 0) ((hsrc _).2 hv))
      rwa [← Prod.mk.eta (p := reLink X i R W τ G p j β (bandVector p i j β (zS.1, (v, 0)) a b)),
        hfst v 0 hv, hv'] at this
    set T := Submodule.span ℝ (tangentConeAt ℝ D (E v))
    set T' := Submodule.span ℝ (tangentConeAt ℝ D (E v'))
    let Lg : (Fin N₀ → ℝ) →ₗ[ℝ] (Fin N₀ → ℝ) :=
      ((fderiv ℝ (g j) (E v, a)).comp (ContinuousLinearMap.inl ℝ _ ℝ)).toLinearMap
    have hmaps : ∀ u : T, Lg u ∈ T' := fun u => by
      obtain ⟨w, hw, hu⟩ := (hroom.mem_span_iff hX hk hv).1 u.2
      refine (hroom.mem_span_iff hX hk (hreg.zero_mem hvw')).2 ⟨(f v w a).2, ?_, ?_⟩
      · have := hf v w hw a
        rwa [← Prod.mk.eta (p := f v w a), hfst' v w 0 hw hv, hv'] at this
      · show fderiv ℝ (g j) (E v, a) ((u : Fin N₀ → ℝ), 0) = _
        rw [hu]
        exact (hon v w hw a).2.2
    let Φ : T →ₗ[ℝ] T' := (Lg.comp T.subtype).codRestrict T' hmaps
    have hΦ : Function.Injective Φ := fun u u' huu => Subtype.ext (by
      obtain ⟨w, hw, hu⟩ := (hroom.mem_span_iff hX hk hv).1 u.2
      obtain ⟨w', hw', hu'⟩ := (hroom.mem_span_iff hX hk hv).1 u'.2
      have h' : fderiv ℝ (g j) (E v, a) ((u : Fin N₀ → ℝ), 0) =
          fderiv ℝ (g j) (E v, a) ((u' : Fin N₀ → ℝ), 0) := congrArg Subtype.val huu
      rw [hu, hu', (hon v w hw a).2.2, (hon v w' hw' a).2.2] at h'
      rw [hu, hu', hinj v hv w w' hw hw' a ((hEinj (hf v w hw a) (hf v w' hw' a)).2 h')])
    have hsurj : Function.Surjective Φ :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
        rw [hrank _ hy.1, hrank _ ((hroom.mem_nonneg_iff hX).2
          ⟨v', hreg.zero_mem hvw', rfl⟩).1])).1 hΦ
    have hneg := hreg.smul_add x _ _ _ hvw' hc0 1 (-1)
    obtain ⟨u, hu⟩ := hsurj ⟨_, (hroom.mem_span_iff hX hk (hreg.zero_mem hvw')).2 ⟨_, hneg, rfl⟩⟩
    obtain ⟨w, hw, huw⟩ := (hroom.mem_span_iff hX hk hv).1 u.2
    have hd : fderiv ℝ (g j) (E v, a) ((u : Fin N₀ → ℝ), 0) = _ := congrArg Subtype.val hu
    rw [huw, (hon v w hw a).2.2] at hd
    have hd' := (hEinj (hf v w hw a) hneg).2 hd
    refine ⟨(v, w), (hsrc _).2 hw, ?_⟩
    show reLink X i R W τ G p j β (bandVector p i j β (zS.1, (v, w)) a b) = (v', w')
    refine Prod.ext ((hfst v w hw).trans ((hfst' v w 0 hw hv).trans hv')) ?_
    rw [haff v w hw, hd']
    simp

end CobordismSingularities.Extend
