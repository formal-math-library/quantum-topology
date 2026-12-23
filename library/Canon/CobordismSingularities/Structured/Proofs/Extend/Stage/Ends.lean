import Canon.CobordismSingularities.Structured.Proofs.Extend.Approximation.Squash
import Canon.CobordismSingularities.Structured.Proofs.Extend.Formula.Band
import Canon.CobordismSingularities.Structured.Proofs.Extend.Reidentify.Defs
import Canon.CobordismSingularities.Structured.Proofs.Extend.Stage.Band
import Canon.CobordismSingularities.Structured.Proofs.Extend.Stage.Retract
import Canon.CobordismSingularities.Structured.Proofs.Extend.Transport.Bands
import Canon.CobordismSingularities.Structured.Proofs.Extend.Transport.Defs

/-!
# The start of a stage

Where the time vanishes, and where neither a coordinate is spread nor anything is to move, the new
link vectors are the old ones and no vector moves, so the stage starts at the bordism.

## Main results

* `CobordismSingularities.Extend.reLink_eq_old`, `moveVector_eq_self`.
* `CobordismSingularities.Extend.reidentified_eq_self`, `transported_eq_self`.
-/

open Function HigherBord Set
open scoped ContDiff Topology

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m l : ℕ} {K : Fin n → ℕ} {X : SingularityShape n k} {i : Fin k}
  {R : ∀ x : (X.toStructured.bundle i.succ).Base, LinkRetraction X.toStructured i x}
  {W : ℝ} {τ A C : (Fin (l + 1) → ℝ) → ℝ}
  {G : Fin ((i : ℕ) + 1) → Fin m → (ℕ → ℝ) → TotalInf n l → ℕ → ℝ}
  {p : X.toStructured.Tuple m K l} {j : Fin ((i : ℕ) + 1)} {β : Fin m}

/-- A parameter at which nothing is to move: the time is zero, or there is no spreading, no
witness, the approximations keep everything and the wall is straight. -/
def IsStillAt (τ A C : (Fin (l + 1) → ℝ) → ℝ)
    (G : Fin ((i : ℕ) + 1) → Fin m → (ℕ → ℝ) → TotalInf n l → ℕ → ℝ)
    (p : X.toStructured.Tuple m K l) (s : ExtSimplex l) : Prop :=
  τ s.1 = 0 ∨ A s.1 = 0 ∧ C s.1 = 0 ∧
    (∀ j β (a : ℕ → ℝ) (b : TotalInf n l), b.2.2 = s → G j β a b = a) ∧
      ∀ j β, ∀ q ∈ wallSource p i j β, q.1.1.2.2 = s →
        freePart k i (wallFun p i j β q).1 = linkEmb k i q.2.1 ∧
          freePart k i (wallFun p i j β q).2 = linkEmb k i q.2.2

variable (hX : ∀ i x, X.IsLink i x) (hk : k ≤ n)

include hX hk in
/-- **At a still parameter the link vectors are kept.** -/
theorem reLink_eq_old {q : FamilyVector n l × PointVector} (hq : q ∈ wallSource p i j β)
    (hs : IsStillAt τ A C G p q.1.1.2.2) (a b : ℝ) :
    reLink X i R W τ G p j β (bandVector p i j β q a b) = q.2 := by
  obtain ⟨zS, hS, h1, hv⟩ := mem_wallSource_iff.1 hq
  rw [reLink_bandVector hq hS h1]
  refine curveVector_retract hX hk hv fun t => ?_
  rcases hs with hτ | ⟨-, -, hG, hp⟩
  · simp [reSegment, lineMap, bandVector, setCoord, wallImage, hτ]
  · obtain ⟨h2, h3⟩ := hp j β q hq rfl
    obtain ⟨f1, f2⟩ := freePart_bandVector (p := p) (i := i) (j := j) (β := β) q a b
    have hfree : freePart k i (lineMap (bandVector p i j β q a b) t).1 =
        linkEmb k i (q.2.1 + t • q.2.2) := by
      show freePart k i ((bandVector p i j β q a b).1.1 + t • (bandVector p i j β q a b).2.1) = _
      rw [freePart_add i.isLt.le, freePart_smul i.isLt.le, f1, f2, h2, h3,
        linkEmb_add i.isLt.le, linkEmb_smul i.isLt.le]
    have hval : approxValue i W G j β (lineMap (bandVector p i j β q a b) t) =
        freePart k i (lineMap (bandVector p i j β q a b) t).1 := hG j β _ _ rfl
    rw [reSegment, hval, hfree, ← add_smul, sub_add_cancel, one_smul]

variable (hflat : IsFlat W p) (hW : 0 < W)

include hX hk hflat hW in
/-- **At a still parameter nothing moves.** -/
theorem moveVector_eq_self {y : FamilyVector n l}
    (hy : y ∈ Prod.fst '' p.strata (j.castLE (Nat.succ_le_succ i.isLt.le)) β)
    (hs : IsStillAt τ A C G p y.1.2.2) : moveVector X i R W τ A C G p j β y = y := by
  have key : ∀ x, (movedPoint X i R W τ A C G x j β y.1 = y.1.1 ∧ ∀ c, HasDerivAt
      (fun t => movedPoint X i R W τ A C G x j β (lineMap y t) c) (y.2.1 c) 0) →
      (((movedPoint X i R W τ A C G x j β (lineMap y 0), y.1.2),
        ((fun c => deriv (fun t => movedPoint X i R W τ A C G x j β (lineMap y t) c) 0),
          y.2.2)) : FamilyVector n l) = y := by
    rintro x ⟨h0, hd⟩
    refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext (funext fun c => (hd c).deriv) rfl)
    show movedPoint X i R W τ A C G x j β (lineMap y 0) = y.1.1
    simpa [lineMap] using h0
  have hline : ∀ c, HasDerivAt (fun t => (lineMap y t).1 c) (y.2.1 c) 0 := fun c => by
    simpa [lineMap] using ((hasDerivAt_id (0 : ℝ)).mul_const (y.2.1 c)).const_add (y.1.1 c)
  have hconst : ∀ (x) (z : TotalInf n l),
      τ z.2.2.1 * bandProfile (W / 4) (z.1 (radialCoord k i)) = 0 →
        movedPoint X i R W τ A C G x j β z = z.1 := fun x z h => by
    simp only [movedPoint, h, isotopy_time_zero, sub_add_cancel]
  unfold moveVector
  split_ifs with hlabel
  swap
  · rfl
  obtain ⟨hS, hzS⟩ := hlabel.choose_spec
  generalize hlabel.choose = zS at hS hzS
  refine key _ ?_
  by_cases hσ : ∀ᶠ t in 𝓝 (0 : ℝ),
      τ y.1.2.2.1 * bandProfile (W / 4) ((lineMap y t).1 (radialCoord k i)) = 0
  · refine ⟨hconst _ _ ?_, fun c => (hline c).congr_of_eventuallyEq
      (hσ.mono fun t h => congrFun (hconst _ (lineMap y t) h) c)⟩
    simpa [lineMap] using hσ.self_of_nhds
  rcases hs with hτ | ⟨hA, hC, hG, hp⟩
  · exact absurd (Filter.Eventually.of_forall fun t => by simp [hτ]) hσ
  have hlt : y.1.1 (radialCoord k i) < W := by
    by_contra hge
    refine hσ ((((continuous_const.add (continuous_id.mul continuous_const))).continuousAt
      (f := fun t : ℝ => y.1.1 (radialCoord k i) + t * y.2.1 (radialCoord k i))).eventually
      (Ioi_mem_nhds (by linarith : W / 8 < y.1.1 (radialCoord k i) + 0 * _)) |>.mono fun t ht => ?_)
    rw [bandProfile, Real.smoothTransition.one_of_one_le, sub_self, mul_zero]
    have h1 : 2 < 4 * (lineMap y t).1 (radialCoord k i) / (W / 4) := by
      rw [lt_div_iff₀ (by linarith)]
      simp only [lineMap, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith [show W / 8 < _ from ht]
    nlinarith
  obtain ⟨q, hq, -, hyq⟩ := exists_eq_bandVector hflat hy hlt
  obtain ⟨zS', hS', h1, hv⟩ := mem_wallSource_iff.1 hq
  have hzz : zS' = zS := eq_of_fst_eq (p.2.1 i.succ) β hS' hS
    (h1.trans (by rw [hzS, hyq, stratumPart_bandVector hq]))
  subst hzz
  obtain ⟨h2, h3⟩ := hp j β q hq (by rw [hyq]; rfl)
  obtain ⟨f1, f2⟩ := freePart_bandVector (p := p) (i := i) (j := j) (β := β) q
    (y.1.1 (radialCoord k i)) (y.2.1 (radialCoord k i))
  rw [← hyq] at f1 f2
  have hfree : ∀ t : ℝ, freePart k i (lineMap y t).1 = linkEmb k i (q.2.1 + t • q.2.2) :=
      fun t => by
    show freePart k i (y.1.1 + t • y.2.1) = _
    rw [freePart_add i.isLt.le, freePart_smul i.isLt.le, f1, f2, h2, h3,
      linkEmb_add i.isLt.le, linkEmb_smul i.isLt.le]
  have hval : ∀ t : ℝ, movedPoint X i R W τ A C G zS'.2.proj j β (lineMap y t) = fun c =>
      (lineMap y t).1 c + stepWeight (τ y.1.2.2.1 *
          bandProfile (W / 4) ((lineMap y t).1 (radialCoord k i))) *
        (retract X i R zS'.2.proj j (linkEmb k i (q.2.1 + t • q.2.2)) c -
          linkEmb k i (q.2.1 + t • q.2.2) c) := fun t => by
    have happrox : approxValue i W G j β (lineMap y t) = freePart k i (lineMap y t).1 :=
      hG j β _ _ rfl
    funext c
    simp only [movedPoint, happrox, hfree, show (lineMap y t).2.2 = y.1.2.2 from rfl, hA, hC,
      spreadWeight, witnessAmount, zero_mul, isotopy_zero_zero, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  have hR0 := retract_linkEmb (R := R) hX hk hv
  refine ⟨?_, fun c => ?_⟩
  · have := hval 0
    simp only [lineMap, zero_smul, add_zero, hR0, sub_self, mul_zero] at this
    exact this
  have hd : DifferentiableAt ℝ (fun t : ℝ => stepWeight (τ y.1.2.2.1 *
      bandProfile (W / 4) ((lineMap y t).1 (radialCoord k i)))) 0 := by
    have h1 : ContDiff ℝ ∞ fun a : ℝ => stepWeight (τ y.1.2.2.1 * bandProfile (W / 4) a) := by
      have := Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))
      unfold stepWeight bandProfile
      fun_prop
    exact (h1.differentiable (by simp) _).comp (0 : ℝ) (hline _).differentiableAt
  have hl : HasDerivAt (fun t : ℝ => linkEmb k i (q.2.1 + t • q.2.2) c)
      (linkEmb k i q.2.2 c) 0 := by
    simp only [linkEmb_add i.isLt.le, linkEmb_smul i.isLt.le, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const _).const_add (linkEmb k i q.2.1 c)
  have := (hline c).add
    (hd.hasDerivAt.mul ((hasDerivAt_retract_linkEmb (R := R) hX hk hv c).sub hl))
  refine (this.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  · simp [hR0]
  · simp [hval, Pi.add_apply, Pi.mul_apply, Pi.sub_apply]

include hX hk hflat hW in
/-- **At still parameters the new values and identifications are the old ones.** -/
theorem reidentified_eq_self (hsb : IsStraightBelow X i p)
    (hs : ∀ s : ExtSimplex l, IsStillAt τ A C G p s) :
    (p.intervals, reStrata X i W p (reLink X i R W τ G p),
      reWalls X i W p (reLink X i R W τ G p)) = p.1 := by
  have hreg := fun i j => isRegularLink_toStructured hk hX i j
  have hstr : reStrata X i W p (reLink X i R W τ G p) = p.strata := by
    funext j β
    by_cases hj : (j : ℕ) ≤ i
    swap
    · exact dif_neg hj
    obtain ⟨j', rfl⟩ : ∃ j' : Fin ((i : ℕ) + 1), j'.castLE (Nat.succ_le_succ i.isLt.le) = j :=
      ⟨⟨j, Nat.lt_succ_of_le hj⟩, rfl⟩
    unfold reStrata
    rw [dif_pos hj]
    simp only [Fin.val_castLE, Fin.eta]
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hz : W ≤ z.1.1.1 (radialCoord k i)
      · exact h1 hz
      obtain ⟨ha, zS, hS, e1, e2, ⟨e, he⟩, hlink⟩ := h2 (not_le.1 hz)
      obtain ⟨hq, hwall⟩ := mem_walls_iff.1 he
      have hz1 : z.1 = bandVector p i j' β (zS.1, e) (z.1.1.1 (radialCoord k i))
          (z.1.2.1 (radialCoord k i)) := by
        replace hwall : wallFun p i j' β (zS.1, e) = (update z.1.1.1 (radialCoord k i) 0,
            update z.1.2.1 (radialCoord k i) 0) := hwall
        simp only [bandVector, setCoord, wallImage, hwall, update_idem, update_eq_self, e1, e2]
      rw [hz1, reLink_eq_old hX hk hq (hs _), ← hz1] at hlink
      have := (mem_strata_bandVector_iff hflat hq ha (not_le.1 hz) (v := z.2)).2
        ⟨zS, hS, rfl, hlink⟩
      rwa [← hz1] at this
    · intro hz
      refine ⟨fun _ => hz, fun hlt => ?_⟩
      obtain ⟨q, hq, ha, hzq⟩ := exists_eq_bandVector hflat ⟨z, hz, rfl⟩ hlt
      have hz' : (bandVector p i j' β q (z.1.1.1 (radialCoord k i))
          (z.1.2.1 (radialCoord k i)), z.2) ∈
            p.strata (j'.castLE (Nat.succ_le_succ i.isLt.le)) β := by rw [← hzq]; exact hz
      obtain ⟨zS, hS, e1, hlink⟩ := (mem_strata_bandVector_iff hflat hq ha hlt).1 hz'
      refine ⟨ha, zS, hS, ?_, ?_, ⟨q.2, ?_⟩, ?_⟩
      · rw [e1, hzq]; rfl
      · rw [e1, hzq]; rfl
      · refine mem_walls_iff.2 ⟨by rw [e1]; exact hq, ?_⟩
        rw [show ((zS.1, q.2) : FamilyVector n l × PointVector) = q from Prod.ext e1 rfl]
        obtain ⟨-, -, h1, h2⟩ := wallFun_proj hq
        rw [hzq]
        have u1 : update (wallFun p i j' β q).1 (radialCoord k i) 0 = (wallFun p i j' β q).1 :=
          update_eq_self_iff.2 h1.symm
        have u2 : update (wallFun p i j' β q).2 (radialCoord k i) 0 = (wallFun p i j' β q).2 :=
          update_eq_self_iff.2 h2.symm
        simp only [bandVector, setCoord, wallImage, update_idem, u1, u2, Prod.mk.eta]
      · rw [hzq, reLink_eq_old hX hk hq (hs _), ← hzq]
        exact hlink
  refine Prod.ext rfl (Prod.ext hstr ?_)
  funext i' j β
  by_cases hi : i' < i
  · simp only [reWalls, if_pos hi, hstr]
    exact (hsb i' j β hi).symm
  by_cases hj : (j : ℕ) ≤ i
  swap
  · simp only [reWalls, if_neg hi, dif_neg hj]
  obtain ⟨j', rfl⟩ : ∃ j' : Fin ((i : ℕ) + 1),
      j'.castLE (Nat.succ_le_succ (not_lt.1 hi : (i : ℕ) ≤ i')) = j :=
    ⟨⟨j, Nat.lt_succ_of_le hj⟩, rfl⟩
  unfold reWalls
  dsimp only
  rw [if_neg hi, dif_pos hj]
  simp only [Fin.val_castLE, Fin.eta]
  have key : ∀ {w : WallGraph n l} {e : PointVector}, ((w.1.1, e), w.2) ∈
      p.walls i' (j'.castLE (Nat.succ_le_succ (not_lt.1 hi : (i : ℕ) ≤ i'))) β →
      (if w.2.1 (radialCoord k i) < W then newSource i i' e (reLink X i R W τ G p
        j' β ((w.2.1, w.1.1.1.2), (w.2.2, w.1.1.2.2))) else e) = e := by
    intro w e hw
    obtain ⟨hq, hfun⟩ := mem_walls_iff.1 hw
    split_ifs with hlt
    swap
    · rfl
    have hvec : (((w.2.1, w.1.1.1.2), (w.2.2, w.1.1.2.2)) : FamilyVector n l) =
        wallImage p i' (j'.castLE (Nat.succ_le_succ (not_lt.1 hi : (i : ℕ) ≤ i'))) β
          (w.1.1, e) := by
      simp [wallImage, hfun]
    rw [hvec]
    rcases (not_lt.1 hi).lt_or_eq with hlt' | rfl
    · obtain ⟨qi, hqi, a, b, -, -, himg, h1, h2⟩ :=
        exists_band_of_wall hk hX hflat hW hlt' (j := j') hq (by rw [hfun]; exact hlt)
      rw [himg, reLink_eq_old hX hk hqi (hs _), newSource, if_neg (Fin.val_ne_of_ne hlt'.ne')]
      have hz : linkEmb (i' : ℕ) i 0 = 0 := by
        simpa using linkEmb_smul (Nat.le_of_lt hlt') (0 : ℝ) 0
      simp [linkReplace, ← h1, ← h2, hz]
    · rw [newSource, if_pos rfl]
      exact (congrArg (reLink X i R W τ G p j' β) (bandVector_zero hq).symm).trans
        (reLink_eq_old hX hk (j := j') (q := (w.1.1, e)) hq (hs _) 0 0)
  ext w
  constructor
  · rintro ⟨e, he, hw⟩
    rw [key he] at hw
    subst hw
    exact he
  · intro hw
    exact ⟨w.1.2, hw, (key (w := w) (e := w.1.2) hw).symm⟩

include hX hk hflat hW in
/-- **At still parameters the moved strata and identifications are the old ones.** -/
theorem transported_eq_self (hsb : IsStraightBelow X i p)
    (hs : ∀ s : ExtSimplex l, IsStillAt τ A C G p s) :
    (p.intervals, transportStrata X i p (moveVector X i R W τ A C G p),
      transportWalls X i p (moveVector X i R W τ A C G p)) = p.1 := by
  have hstr : transportStrata X i p (moveVector X i R W τ A C G p) = p.strata := by
    funext j β
    by_cases hj : (j : ℕ) ≤ i
    swap
    · exact dif_neg hj
    obtain ⟨j', rfl⟩ : ∃ j' : Fin ((i : ℕ) + 1), j'.castLE (Nat.succ_le_succ i.isLt.le) = j :=
      ⟨⟨j, Nat.lt_succ_of_le hj⟩, rfl⟩
    refine (dif_pos hj).trans ?_
    refine (image_congr (g := id) fun z hz => ?_).trans (image_id _)
    exact Prod.ext (moveVector_eq_self hX hk hflat hW (j := j') ⟨z, hz, rfl⟩ (hs _)) rfl
  refine Prod.ext rfl (Prod.ext hstr ?_)
  funext i' j β
  by_cases hi : i' < i
  · simp only [transportWalls, if_pos hi, hstr]
    exact (hsb i' j β hi).symm
  by_cases hj : (j : ℕ) ≤ i
  swap
  · simp only [transportWalls, if_neg hi, dif_neg hj]
  simp only [transportWalls, if_neg hi, dif_pos hj]
  refine (image_congr (g := id) fun w hw => ?_).trans (image_id _)
  obtain ⟨hq, hfun⟩ := mem_walls_iff.1 (show (w.1, w.2) ∈ p.walls i' j β from hw)
  have hy : ((w.2.1, w.1.1.1.2), (w.2.2, w.1.1.2.2)) ∈
      Prod.fst '' p.strata (j.castLE (Nat.succ_le_succ i'.isLt.le)) β := by
    rw [show ((w.2.1, w.1.1.1.2), (w.2.2, w.1.1.2.2)) = wallImage p i' j β w.1 by
      simp [wallImage, hfun]]
    exact wallImage_mem_image (isRegularLink_toStructured hk hX i' j) hq
  rw [moveVector_eq_self hX hk hflat hW (j := ⟨j, Nat.lt_succ_of_le hj⟩) hy (hs _)]
  rfl

end CobordismSingularities.Extend
