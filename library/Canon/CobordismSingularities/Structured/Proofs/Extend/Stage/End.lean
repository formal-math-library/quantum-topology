import Canon.CobordismSingularities.Structured.Proofs.Extend.Formula.Band
import Canon.CobordismSingularities.Structured.Proofs.Extend.Formula.Local
import Canon.CobordismSingularities.Structured.Proofs.Extend.Reidentify.Defs
import Canon.CobordismSingularities.Structured.Proofs.Extend.Stage.Ends
import Canon.CobordismSingularities.Structured.Proofs.Extend.Transport.Defs

/-!
# The end of a stage

At time one the moved vector of a source is the product of the vector of the stratum with the new
link vector, so the wall of codimension `i + 1` becomes straight.

## Main results

* `CobordismSingularities.Extend.moveVector_wallImage`: the moved vectors at time one.
* `CobordismSingularities.Extend.transportWalls_eq_product`: the wall becomes straight.
-/

open Function HigherBord Set
open scoped Topology

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m l : ℕ} {K : Fin n → ℕ} {X : SingularityShape n k} {i : Fin k}
  {R : ∀ x : (X.toStructured.bundle i.succ).Base, LinkRetraction X.toStructured i x}
  {W : ℝ} {τ A C : (Fin (l + 1) → ℝ) → ℝ}
  {G : Fin ((i : ℕ) + 1) → Fin m → (ℕ → ℝ) → TotalInf n l → ℕ → ℝ}
  {p : X.toStructured.Tuple m K l} {j : Fin ((i : ℕ) + 1)} {β : Fin m}
  {q : FamilyVector n l × PointVector}

/-- The value of a retraction lies in the coordinates of the link. -/
theorem linkEmb_linkProj_retract {x : (X.toStructured.bundle i.succ).Base} {v : ℕ → ℝ}
    (hv : ((restrictSeq (R x).N v, 0) : (Fin (R x).N → ℝ) × (Fin 0 → ℝ)) ∈ (R x).O j) :
    linkEmb k i (linkProj k i (retract X i R x j v)) = retract X i R x j v := by
  obtain ⟨w, hw, -⟩ := (R x).isBandedRetraction.mem j _ hv
  rw [retract, hw]
  exact congrArg (linkEmb k i) (funext fun c => linkEmb_apply_linkCoord i.isLt.le w c)

/-- **At time one a source moves to the product** of the vector of the stratum with the new link
vector. -/
theorem moveVector_wallImage (h : IsStage X i R W τ A C G p) (hX : ∀ i x, X.IsLink i x)
    (hk : k ≤ n) (hq : q ∈ wallSource p i j β)
    (hτ : τ q.1.1.2.2.1 = 1) :
    moveVector X i R W τ A C G p j β (wallImage p i j β q) =
      (((productPoint k i (q.1.1.1, q.1.2.1) (reLink X i R W τ G p j β (wallImage p i j β q))).1,
        q.1.1.2),
      ((productPoint k i (q.1.1.1, q.1.2.1) (reLink X i R W τ G p j β (wallImage p i j β q))).2,
        q.1.2.2)) := by
  classical
  obtain ⟨zS, hS, h1, -⟩ := mem_wallSource_iff.1 hq
  have hpart : stratumPart k i (wallImage p i j β q) = q.1 := by
    rw [← bandVector_zero hq, stratumPart_bandVector hq]
  have hκ := reLink_bandVector (R := R) (τ := τ) (G := G) (W := W) hq hS h1 0 0
  rw [bandVector_zero hq] at hκ
  obtain ⟨hp1, hp2, hr1, hr2⟩ := wallFun_proj hq
  set y := wallImage p i j β q with hy
  set γ := fun t : ℝ => retract X i R zS.2.proj j (approxValue i W G j β (lineMap y t)) with hγ
  -- at time one both curves are the retracted approximation
  have hone : ∀ {w : ℝ} (t : ℝ), 0 < w →
      τ (lineMap y t).2.2.1 * bandProfile w ((lineMap y t).1 (radialCoord k i)) = 1 :=
      fun t hw => by
    have hz : (lineMap y t).1 (radialCoord k i) = 0 := by
      simp [lineMap, hy, wallImage, hr1, hr2]
    rw [hz, show (lineMap y t).2.2 = q.1.1.2.2 from rfl, hτ]
    rw [bandProfile, Real.smoothTransition.zero_of_nonpos (by norm_num)]
    ring
  have hre : reLink X i R W τ G p j β y = curveVector fun t => linkProj k i (γ t) := by
    refine hκ.trans (congrArg curveVector (funext fun t => ?_))
    simp [reCurve, reSegment, hone t h.pos, hγ]
  have hmove : ∀ t, movedPoint X i R W τ A C G zS.2.proj j β (lineMap y t) =
      (lineMap y t).1 - freePart k i (lineMap y t).1 + γ t := fun t => by
    simp [movedPoint, hone t (by linarith [h.pos] : 0 < W / 4), isotopy_time_one, hγ]
  have hlabel : ∃ zS ∈ p.strata i.succ β, zS.1 = stratumPart k i y :=
    ⟨zS, hS, h1.trans hpart.symm⟩
  obtain ⟨hS', he'⟩ := hlabel.choose_spec
  have hx : hlabel.choose.2.proj = zS.2.proj :=
    congrArg (fun w => w.2.proj) (eq_of_fst_eq (p.2.1 i.succ) β hS' hS
      (he'.trans (hpart.trans h1.symm)))
  rw [moveVector, dif_pos hlabel]
  simp only [hx]
  rw [hre]
  have hev := h.eventually_approx_mem hX hk hq hS h1 0 0
  have hdiff := h.differentiableAt_retract_approxValue hX hk hq hS h1 0 0
  rw [bandVector_zero hq, ← hy] at hev hdiff
  have hrest : ∀ (v : ℕ → ℝ) (c : ℕ), v (radialCoord k i) = 0 →
      v c - freePart k i v c = (stratumCoords k (i + 1)).indicator v c := fun v c hv => by
    rw [freePart_eq_indicator i.isLt.le, indicator_apply, indicator_apply]
    by_cases hc : c ∈ range (linkCoord k i)
    · rw [if_pos hc, if_neg ((mem_range_linkCoord i.isLt).1 hc).1, sub_self]
    · rw [if_neg hc, sub_zero]
      by_cases hs : c ∈ stratumCoords k ((i : ℕ) + 1)
      · rw [if_pos hs]
      · rw [if_neg hs]
        by_cases hr : c = radialCoord k i
        · rw [hr, hv]
        · exact absurd ((mem_range_linkCoord i.isLt).2 ⟨hs, hr⟩) hc
  have hlin : ∀ (t : ℝ) (c : ℕ), (lineMap y t).1 c - freePart k i (lineMap y t).1 c =
      q.1.1.1 c + t * q.1.2.1 c := fun t c => by
    rw [hrest _ c (by simp [lineMap, hy, wallImage, hr1, hr2]), ← hp1, ← hp2]
    by_cases hc : c ∈ stratumCoords k ((i : ℕ) + 1) <;> simp [hc, lineMap, hy, wallImage]
  refine Prod.ext (Prod.ext (funext fun c => ?_) rfl) (Prod.ext (funext fun c => ?_) rfl)
  · show movedPoint X i R W τ A C G zS.2.proj j β (lineMap y 0) c =
      linkEmb k i (linkProj k i (γ 0)) c + q.1.1.1 c
    rw [hmove, linkEmb_linkProj_retract hev.self_of_nhds]
    simp only [Pi.add_apply, Pi.sub_apply, hlin, hγ]
    ring
  show deriv (fun t => movedPoint X i R W τ A C G zS.2.proj j β (lineMap y t) c) 0 =
    linkEmb k i (fun c => deriv (fun t => linkProj k i (γ t) c) 0) c + q.1.2.1 c
  have hemb : linkEmb k i (fun c => deriv (fun t => linkProj k i (γ t) c) 0) c =
      deriv (fun t => γ t c) 0 := by
    by_cases hc : c ∈ range (linkCoord k i)
    · obtain ⟨d, rfl⟩ := hc
      exact linkEmb_apply_linkCoord i.isLt.le _ d
    · rw [linkEmb_eq_zero fun d hd => hc ⟨d, hd⟩]
      refine ((Filter.EventuallyEq.deriv_eq (f₁ := fun t => γ t c) (f := fun _ => (0 : ℝ))
        (hev.mono fun t ht => ?_)).trans (deriv_const _ _)).symm
      show γ t c = 0
      show retract X i R zS.2.proj j (approxValue i W G j β (lineMap (wallImage p i j β q) t)) c = 0
      rw [← linkEmb_linkProj_retract ht, linkEmb_eq_zero fun d hd => hc ⟨d, hd⟩]
  rw [hemb]
  have hd : DifferentiableAt ℝ (fun t : ℝ => γ t c) 0 := hdiff c
  have hl : HasDerivAt (fun t : ℝ => q.1.1.1 c + t * q.1.2.1 c) (q.1.2.1 c) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (q.1.2.1 c)).const_add (q.1.1.1 c)
  rw [show (fun t => movedPoint X i R W τ A C G zS.2.proj j β (lineMap y t) c) =
    fun t => q.1.1.1 c + t * q.1.2.1 c + γ t c from funext fun t => by
      simp [hmove, hlin]]
  rw [(hl.fun_add hd.hasDerivAt).deriv]
  ring

/-- **At time one the wall becomes straight.** -/
theorem transportWalls_eq_product (h : IsStage X i R W τ A C G p) (hX : ∀ i x, X.IsLink i x)
    (hk : k ≤ n)
    (hκ : IsReidentification X i W (W / 4) p (reLink X i R W τ G p))
    (hτ : ∀ s : ExtSimplex l, τ s.1 = 1) {p₁ : X.toStructured.Tuple m K l}
    (hp₁ : p₁.1 = (p.intervals, reStrata X i W p (reLink X i R W τ G p),
      reWalls X i W p (reLink X i R W τ G p))) (β : Fin m) :
    transportWalls X i p₁ (moveVector X i R W τ A C G p) i j β =
      X.productWalls (transportStrata X i p₁ (moveVector X i R W τ A C G p)) i j β := by
  have hj : ((j : Fin ((i : ℕ) + 1)) : ℕ) ≤ i := Nat.le_of_lt_succ j.isLt
  have hwalls : p₁.walls i j β = reWalls X i W p (reLink X i R W τ G p) i j β :=
    congrArg (fun t => t.2.2 i j β) hp₁
  have hS : transportStrata X i p₁ (moveVector X i R W τ A C G p) i.succ β =
      p.strata i.succ β := by
    have hne : ¬ ((i.succ : Fin (k + 1)) : ℕ) ≤ i := by simp
    rw [transportStrata, dif_neg hne]
    refine (congrArg (fun t => t.2.1 i.succ β) hp₁).trans ?_
    exact dif_neg hne
  simp only [transportWalls, lt_irrefl, if_false, dif_pos hj, SingularityShape.productWalls, hS,
    hwalls, reWalls, Fin.eta]
  have hwall : ∀ w : WallGraph n l, ∀ e, ((w.1.1, e), w.2) ∈ p.walls i j β →
      (if w.2.1 (radialCoord k i) < W then newSource i i e (reLink X i R W τ G p j β
        ((w.2.1, w.1.1.1.2), (w.2.2, w.1.1.2.2))) else e) =
        reLink X i R W τ G p j β (wallImage p i j β (w.1.1, e)) := by
    intro w e he
    obtain ⟨hq, hfun⟩ := mem_walls_iff.1 he
    obtain ⟨-, -, hr, -⟩ := wallFun_proj hq
    rw [if_pos (by rw [← hfun, hr]; exact h.pos), newSource, if_pos rfl, wallImage, hfun]
  ext w'
  constructor
  · rintro ⟨w, ⟨e, he, hw⟩, rfl⟩
    rw [hwall w e he] at hw
    obtain ⟨hq, hfun⟩ := mem_walls_iff.1 he
    refine ⟨w.1, ?_, Prod.ext rfl ?_⟩
    · have := hκ.mem j β _ hq 0 0 le_rfl h.pos
      rw [bandVector_zero hq, ← hw] at this
      exact this
    · have hv : (((w.2.1, w.1.1.1.2), (w.2.2, w.1.1.2.2)) : FamilyVector n l) =
          wallImage p i j β (w.1.1, e) := by simp [wallImage, hfun]
      dsimp only
      rw [hv, moveVector_wallImage h hX hk hq (hτ _), ← hw]
  · rintro ⟨q', hq', rfl⟩
    obtain ⟨e, he, heq⟩ := (hκ.bijOn j β q'.1 0 0 le_rfl h.pos).surjOn
      (show q'.2 ∈ {e | (q'.1, e) ∈ wallSource p i j β} from hq')
    replace he : (q'.1, e) ∈ wallSource p i j β := he
    dsimp only at heq
    rw [bandVector_zero he] at heq
    have hwe : (((q', wallFun p i j β (q'.1, e)) : WallGraph n l).1.1, e) =
        (q'.1, e) := rfl
    have hmem : ((q'.1, e), wallFun p i j β (q'.1, e)) ∈ p.walls i j β :=
      mem_walls_iff.2 ⟨he, rfl⟩
    refine ⟨(q', wallFun p i j β (q'.1, e)), ⟨e, hmem, ?_⟩, ?_⟩
    · exact heq.symm.trans (hwall (q', wallFun p i j β (q'.1, e)) e hmem).symm
    · refine Prod.ext rfl ?_
      show ((moveVector X i R W τ A C G p j β (wallImage p i j β (q'.1, e))).1.1,
        (moveVector X i R W τ A C G p j β (wallImage p i j β (q'.1, e))).2.1) = _
      rw [moveVector_wallImage h hX hk he (hτ _), heq]

end CobordismSingularities.Extend
