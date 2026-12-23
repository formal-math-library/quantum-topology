import Canon.CobordismSingularities.Collar.Proofs.LinkCell
import Canon.CobordismSingularities.Collar.Proofs.Source
import Canon.CobordismSingularities.Collar.Proofs.Export
import Canon.CobordismSingularities.Collar.Proofs.HalfCell
import Canon.CobordismSingularities.Cone
import Canon.Lemmas.CobordismSingularities.Test.Cone

/-!
# The cone on a link is a product with the link

The standard end bent along the curve of a cone is the standard half cell, a bordism with free
boundary whose collar is exact up to the radial coordinate `1` and whose boundary is the origin.
Bending commutes with the product with a link, so the product of this bordism with the link at a
label of the greatest codimension is the cone on the link, its boundary being the vertex.

## Main definitions

* `CobordismSingularities.Collar.curvedEnd hk`: the standard end bent along the curve of a cone.

## Main results

* `CobordismSingularities.Collar.isCollared_curvedEnd`, `isWallSupported_curvedEnd`,
  `mem_sourceSub_curvedEnd`: it lies in the source of the collar square.
* `CobordismSingularities.Collar.linkProduct_bendGraph`: bending commutes with the product.
* `CobordismSingularities.Collar.halfCell_graph`: the half cell is the bent end.
* `CobordismSingularities.Collar.sourcePhi_halfCell`: the product with the link is the cone.
* `CobordismSingularities.Collar.targetCells_halfCell`: the square of the half cell and its end.
-/

open CategoryTheory Simplicial Opposite Bundle HigherBord HigherCat CobordismLow CobordismLow.Local
open CobordismProgram.Fold (FrGraph frameCoord)
open CobordismSingularities.Test (IsCollared IsWallSupported wallTriple bendHeight bendSide
  coneVertex isConeHeight_bendHeight bendHeight_eq_coneRise pathProfile pathIntervals sum_curveFrame
  curveFrame)

noncomputable section

namespace CobordismSingularities.Collar

variable {n k : ℕ}

/-- The standard end of the directions from `k` on, over the intervals of a link, bent along the
curve of a cone in the direction `k`. -/
def curvedEnd (hk : k < n) : Set (FrGraph (n - (k + 1)) n 0) :=
  bendGraph ⟨k, hk⟩ (standardEnd (boxFamily (linkIntervals n k)) k (n - (k + 1)))

/-- The first position of a bent triple vanishes at the vertex alone. -/
theorem eq_zero_of_coneRadial_eq_zero {s : ℝ} (hs : 0 ≤ s) (h : coneRadial s = 0) : s = 0 :=
  le_antisymm (not_lt.1 fun h' => (coneRadial_pos h').ne' h) hs

/-- Removing the last coordinate of a frame removes the time of the direction `c`. -/
theorem update_slots_sub_single {m d c : ℕ} (u : EuclideanSpace ℝ (Fin (m + 1))) (b : ℝ)
    (hc : c < d) (a : ℝ) :
    Function.update (slots c (u - EuclideanSpace.single (Fin.last m) b) : Fin d → ℝ) ⟨c, hc⟩ a =
      Function.update (slots c u) ⟨c, hc⟩ a := by
  funext i
  by_cases hi : i = ⟨c, hc⟩
  · subst hi
    simp
  · have hic : (i : ℕ) ≠ c := fun h => hi (Fin.ext h)
    rw [Function.update_of_ne hi, Function.update_of_ne hi, slots, slots, if_neg hic, if_neg hic]
    split_ifs
    · show u.ofLp _ - (EuclideanSpace.single (Fin.last m) b).ofLp _ = _
      rw [PiLp.single_apply, if_neg (Fin.castSucc_lt_last _).ne, sub_zero]
    · rfl

/-- The collar of the bent end is exact below the radial coordinate `1`. -/
theorem isCollared_curvedEnd (hk : k < n) : IsCollared (coneIntervals n k) (curvedEnd hk) := by
  refine ⟨fun _ => 1, continuousOn_const, fun _ _ => one_pos, fun z _ hlt => ⟨?_, ?_⟩⟩
  · rintro ⟨s, hs, zE, ⟨hx, ht, hbox, hvx, hvt⟩, rfl⟩
    have hs1 : s < 1 := lt_one_of_coneRadial_lt_one hlt
    have habs : |s| < 1 := abs_lt.2 ⟨by linarith [hs.1], hs1⟩
    have hlast : zE.1.2.2 ⟨k, hk⟩ = zE.2.snd (Fin.last _) := by
      rw [hvt, slots_apply_self]
    refine ⟨coneRadial_nonneg_iff.2 hs.1, ?_, ?_⟩
    · show (1 - deriv coneRise s) * zE.1.2.2 ⟨k, hk⟩ = zE.2.snd (Fin.last _)
      rw [deriv_coneRise_eq_zero habs, sub_zero, one_mul, hlast]
    · let u : EuclideanSpace ℝ (Fin (n - (k + 1) + 1)) :=
        zE.2.snd - EuclideanSpace.single (Fin.last _) (zE.2.snd (Fin.last _))
      refine ⟨0, ⟨le_rfl, by norm_num⟩, (((0, zE.1.1.2), (0, slots k u)), ⟨PUnit.unit, u⟩),
        ⟨rfl, ht, hbox, rfl, rfl⟩, ?_⟩
      refine Prod.ext (Prod.ext (Prod.ext ?_ (Prod.ext ?_ rfl)) (Prod.ext ?_ ?_)) rfl
      · show Function.update (shiftInf (coneRadial s) zE.1.1.1) 0 0 = shiftInf (coneRadial 0) 0
        rw [hx, coneRadial_eq_self (s := 0) (by simp)]
        funext q
        cases q <;> simp [shiftInf]
      · show Function.update zE.1.1.2.1 ⟨k, hk⟩ _ = Function.update zE.1.1.2.1 ⟨k, hk⟩ _
        rw [coneRise_eq_zero habs.le, coneRise_eq_zero (by simp)]
      · show Function.update (shiftInf _ zE.1.2.1) 0 0 =
          shiftInf ((1 - deriv coneRise 0) * slots k u ⟨k, hk⟩) 0
        rw [hvx, slots_apply_self]
        funext q
        cases q <;> simp [shiftInf, u]
      · show Function.update zE.1.2.2 ⟨k, hk⟩ _ = Function.update (slots k u) ⟨k, hk⟩ _
        rw [update_slots_sub_single _ _ hk, hvt, deriv_coneRise_eq_zero habs,
          deriv_coneRise_eq_zero (by simp), zero_mul, zero_mul]
  · rintro ⟨h0, hv, s, hs, zE, ⟨hx, ht, hbox, hvx, hvt⟩, e⟩
    have hs0 : s = 0 := eq_zero_of_coneRadial_eq_zero hs.1 <| by
      simpa [wallTriple, bendPoint, shiftInf] using
        (congrArg (fun y : FrGraph (n - (k + 1)) n 0 => y.1.1.1 0) e).symm
    subst hs0
    have habs : |z.1.1.1 0| < 1 := abs_lt.2 ⟨by linarith, hlt⟩
    refine ⟨z.1.1.1 0, ⟨h0, by linarith⟩, (((0, zE.1.1.2), (0, slots k z.2.snd)), z.2),
      ⟨rfl, ht, hbox, rfl, rfl⟩, ?_⟩
    refine Prod.ext (Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext ?_ ?_)) rfl
    · show z.1.1.1 = shiftInf (coneRadial (z.1.1.1 0)) 0
      rw [coneRadial_eq_self habs.le]
      funext q
      cases q with
      | zero => rfl
      | succ q =>
        have := congrArg (fun y : FrGraph (n - (k + 1)) n 0 => y.1.1.1 (q + 1)) e
        simpa [wallTriple, bendPoint, shiftInf, hx] using this
    · have := congrArg (fun y : FrGraph (n - (k + 1)) n 0 => y.1.1.2.1) e
      simpa [wallTriple, bendPoint, coneRise_eq_zero habs.le, coneRise_eq_zero] using this
    · have := congrArg (fun y : FrGraph (n - (k + 1)) n 0 => y.1.1.2.2) e
      exact this
    · show z.1.2.1 = shiftInf ((1 - deriv coneRise _) * slots k z.2.snd ⟨k, hk⟩) 0
      rw [deriv_coneRise_eq_zero habs, sub_zero, one_mul, slots_apply_self]
      funext q
      cases q with
      | zero => exact hv
      | succ q =>
        have := congrArg (fun y : FrGraph (n - (k + 1)) n 0 => y.1.2.1 (q + 1)) e
        simpa [wallTriple, bendPoint, shiftInf, hvx] using this
    · have hu : zE.2.snd = frameCoord z -
          EuclideanSpace.single (Fin.last _) (frameCoord z (Fin.last _)) :=
        (congrArg (fun y : FrGraph (n - (k + 1)) n 0 => y.2.snd) e).symm
      have := congrArg (fun y : FrGraph (n - (k + 1)) n 0 => y.1.2.2) e
      simp only [wallTriple, bendPoint] at this
      show z.1.2.2 = Function.update (slots k z.2.snd) ⟨k, hk⟩ _
      rw [this, hvt, hu, update_slots_sub_single _ _ hk, deriv_coneRise_eq_zero habs,
        deriv_coneRise_eq_zero (by simp), zero_mul, zero_mul]
      rfl

/-- The boundary of the bent end is the origin. -/
theorem isWallSupported_curvedEnd (hk : k < n) : IsWallSupported (curvedEnd hk) := by
  rintro _ ⟨s, -, zE, ⟨hx, -, -, hvx, -⟩, rfl⟩ - i hi
  obtain ⟨i, rfl⟩ : ∃ q, i = q + 1 := ⟨i - 1, by omega⟩
  exact ⟨congrFun hx i, fun _ => congrFun hvx i⟩

/-- A bordism with the intervals of a cone whose graph is the bent end lies in the source of the
collar square. -/
theorem mem_sourceSub_curvedEnd (hk : k < n)
    (q : (((PBordFrBdryGamma (n - (k + 1)) n).obj (1 : ℕ)).obj
      (op (morphismIndex n (k + 1)))) _⦋0⦌)
    (hI : q.1.1.1 = coneIntervals n k) (hG : q.1.1.2 0 = curvedEnd hk) :
    (sourceSub (n - (k + 1)) n).Mem (d := topIndex (morphismIndex n (k + 1))) (l := op ⦋0⦌) q := by
  have hG' : ∀ β, q.1.1.2 β = curvedEnd hk := fun β => by
    obtain rfl := Subsingleton.elim β (0 : Fin 1)
    exact hG
  refine ⟨fun β => ?_, fun β => ?_⟩
  · show IsCollared q.1.1.1 (q.1.1.2 β)
    rw [hG', hI]
    exact isCollared_curvedEnd hk
  · show IsWallSupported (q.1.1.2 β)
    rw [hG']
    exact isWallSupported_curvedEnd hk

/-- Bending in front commutes with the product with a link. -/
theorem linkProduct_bendGraph {m d : ℕ} {Z X F : Type} {E : X → Type} {ι ι' L L' : ℕ → ℕ} {c : ℕ}
    (hι : ι.Injective) (hι' : ι'.Injective) (hL' : L'.Injective) (h0 : ι 0 = 0)
    (hsucc : ∀ p, ι (p + 1) = ι' p + 1) (hLL' : ∀ p, L p = L' p + 1) (p : Fin d)
    (GW : Set (GraphInf (EuclideanSpace ℝ (Fin (m + 1)))
      (Bundle.Trivial Z (EuclideanSpace ℝ (Fin (m + 1)))) d 0))
    (GE : Set (GraphInf F E d 0)) :
    linkProduct ι L c (bendGraph p GW) GE = bendGraph p (linkProduct ι' L' c GW GE) := by
  have key : ∀ (b : ℝ) (v w : ℕ → ℝ),
      push ι (shiftInf b v) + push L w = shiftInf b (push ι' v + push L' w) := fun b v w => by
    rw [funext hLL', push_shiftInf hι hι' h0 hsucc, push_succ hL', shiftInf_add, add_zero]
  ext z
  constructor
  · rintro ⟨_, ⟨s, hs, zW, hW, rfl⟩, zE, hE, h1, h2, h3, h4⟩
    refine ⟨s, hs, (((push ι' zW.1.1.1 + push L' zE.1.1.1, zW.1.1.2),
      (push ι' zW.1.2.1 + push L' zE.1.2.1, zW.1.2.2)), z.2),
      ⟨zW, hW, zE, hE, rfl, rfl, h3, h4⟩, ?_⟩
    exact Prod.ext (Prod.ext (h1.trans (Prod.ext (key _ _ _) rfl))
      (h2.trans (Prod.ext (key _ _ _) rfl))) rfl
  · rintro ⟨s, hs, w, ⟨zW, hW, zE, hE, h1, h2, h3, h4⟩, rfl⟩
    refine ⟨bendPoint p s zW, ⟨s, hs, zW, hW, rfl⟩, zE, hE, ?_, ?_, h3, h4⟩
    · show (shiftInf _ w.1.1.1, (Function.update w.1.1.2.1 p _, w.1.1.2.2)) = _
      rw [h1]
      exact Prod.ext (key _ _ _).symm rfl
    · show (shiftInf ((1 - deriv coneRise s) * w.1.2.2 p) w.1.2.1, Function.update w.1.2.2 p _) = _
      rw [h2]
      exact Prod.ext (key _ _ _).symm rfl

variable (X : SingularityDatum n (k + 1)) (x : X.Label (Fin.last (k + 1)))

/-- The boundary of the bent end, labelled, is the vertex of the cone. -/
theorem wallPart_curvedEnd :
    wallPart (wallCoord k) (WithTopology.toTopology ⊥ x) (curvedEnd X.length_le) =
      vertexGraph X.length_le (coneIntervals n k) x := by
  have hn : k + 1 ≤ n := X.length_le
  have hzero : ∀ a : ℝ, a = 0 → push (wallCoord k) (shiftInf a 0) = 0 := by
    rintro a rfl
    rw [show shiftInf (0 : ℝ) (0 : ℕ → ℝ) = 0 from funext fun q => by cases q <;> rfl]
    exact push_zero_seq _
  have hr : coneRise 0 = 0 := coneRise_eq_zero (by simp)
  have hd : deriv coneRise 0 = 0 := deriv_coneRise_eq_zero (by simp)
  ext z
  constructor
  · rintro ⟨_, ⟨s, hs, zE, ⟨hx, ht, hbox, hvx, hvt⟩, rfl⟩, h0, hv, h1, h2, h3, h4⟩
    obtain rfl : s = 0 := eq_zero_of_coneRadial_eq_zero hs.1 h0
    have hu : zE.1.2.2 ⟨k, X.length_le⟩ = 0 := by
      simpa [bendPoint, shiftInf, hd] using hv
    obtain ⟨hz1, hz2⟩ := Prod.mk.inj h1
    obtain ⟨hz3, hz4⟩ := Prod.mk.inj h2
    have hlow : ∀ d : Fin n, (d : ℕ) < k + 1 → z.1.1.2.1 d = 1 / 2 ∧ z.1.2.2 d = 0 := by
      intro d hd'
      rw [hz2, hz4]
      dsimp only [bendPoint]
      rw [hr, hd, zero_mul, add_zero]
      by_cases h : d = ⟨k, X.length_le⟩
      · subst h
        exact ⟨Function.update_self .., Function.update_self ..⟩
      · have hlt : (d : ℕ) < k := lt_of_le_of_ne (Nat.le_of_lt_succ hd') fun e => h (Fin.ext e)
        rw [Function.update_of_ne h, Function.update_of_ne h]
        exact ⟨ht d hlt, by rw [hvt]; exact slots_apply_lt _ hlt⟩
    refine ⟨?_, ?_, fun d hd' => (hlow d hd').1, ?_, fun d hd' => (hlow d hd').2, ?_⟩
    · rw [hz1]
      dsimp only [bendPoint]
      rw [hx]
      exact hzero _ h0
    · rw [hz2]
      intro d
      dsimp only [bendPoint]
      rw [hr, add_zero, (SingularityDatum.coneIntervals_span d _).1,
        (SingularityDatum.coneIntervals_span d _).2]
      by_cases h : d = ⟨k, X.length_le⟩
      · subst h
        rw [Function.update_self]
        norm_num
      · have hne : (d : ℕ) ≠ k := fun e => h (Fin.ext e)
        have hb := hbox d
        rw [← (SingularityDatum.intervals_eq_of_ne hne 0 0 _ rfl).1,
          ← (SingularityDatum.intervals_eq_of_ne hne (Fin.last _) (Fin.last _) _
            (by simp [SingularityDatum.morphismIndex_succ_of_ne hne])).2,
          (SingularityDatum.coneIntervals_span d _).1,
          (SingularityDatum.coneIntervals_span d _).2] at hb
        rw [Function.update_of_ne h]
        exact hb
    · rw [hz3]
      dsimp only [bendPoint]
      rw [hvx, hd, sub_zero, one_mul, hu]
      exact hzero _ rfl
    · refine TotalSpace.ext h3 (heq_of_eq ?_)
      show z.2.snd = vertexFrame X.length_le z.1.2.2
      ext e
      rw [h4 e, hz4]
      show zE.2.snd e.castSucc = Function.update zE.1.2.2 _ _ ⟨k + 1 + (e : ℕ), _⟩
      rw [Function.update_of_ne (fun h => by simp [Fin.ext_iff] at h; omega), hvt,
        slots_apply_castSucc]
  · rintro ⟨hx, hbox, ht, hvx, hvt, h2⟩
    let u : EuclideanSpace ℝ (Fin (n - (k + 1) + 1)) := unslots (c := k) (by omega) z.1.2.2
    have hu : slots k u = z.1.2.2 :=
      slots_unslots _ _ fun d hd' => hvt d (Nat.lt_succ_of_lt hd')
    have hk0 : z.1.2.2 ⟨k, X.length_le⟩ = 0 := hvt _ k.lt_succ_self
    let zE : FrGraph (n - (k + 1)) n 0 :=
      (((0, (Function.update z.1.1.2.1 ⟨k, X.length_le⟩ (7 / 8), z.1.1.2.2)), (0, z.1.2.2)),
        ⟨PUnit.unit, u⟩)
    refine ⟨bendPoint ⟨k, X.length_le⟩ 0 zE,
      ⟨0, ⟨le_rfl, by norm_num⟩, zE, ⟨rfl, fun d hd' => ?_, X.update_mem_box hbox, rfl, hu.symm⟩,
        rfl⟩, coneRadial_eq_self (by simp), ?_, ?_, ?_, ?_, fun e => ?_⟩
    · show Function.update z.1.1.2.1 _ _ d = _
      rw [Function.update_of_ne (fun h => hd'.ne (congrArg Fin.val h))]
      exact ht d (Nat.lt_succ_of_lt hd')
    · simp [bendPoint, zE, shiftInf, hd, hk0]
    · refine Prod.ext ?_ (Prod.ext ?_ rfl)
      · exact hx.trans (hzero _ (coneRadial_eq_self (by simp))).symm
      · show z.1.1.2.1 = Function.update (Function.update _ _ _) _ _
        rw [Function.update_idem, hr, add_zero, Function.update_eq_self_iff.2
          (ht ⟨k, X.length_le⟩ k.lt_succ_self).symm]
    · refine Prod.ext ?_ ?_
      · exact hvx.trans (hzero _ (by simp [hd, hk0, zE])).symm
      · show z.1.2.2 = Function.update z.1.2.2 _ _
        rw [Function.update_eq_self_iff.2]
        simp [hd, hk0, zE]
    · rw [h2]
    · show z.2.snd e = u e.castSucc
      rw [h2]
      simp [u, unslots, vertexFrame]
      rfl

/-- **The product with the link is the cone.** -/
theorem sourcePhi_curvedEnd (h : IsProductLabel X x)
    {q : (((PBordFrBdryGamma (n - (k + 1)) n).obj (1 : ℕ)).obj
      (op (morphismIndex n (k + 1)))) _⦋0⦌}
    (hq : (UnitPart.outOfUnit X.coneDirection (morphismIndex n (k + 1))).IsTrivialOn q)
    (hqS : (sourceSub (n - (k + 1)) n).Mem (d := topIndex (morphismIndex n (k + 1)))
      (l := op ⦋0⦌) q)
    (hI : q.1.1.1 = coneIntervals n k) (hG : q.1.1.2 0 = curvedEnd X.length_le) :
    ((sourcePhi h).app (topIndex (morphismIndex n (k + 1)))).app (op ⦋0⦌)
      (UnitPart.subVertex (sourceSub (n - (k + 1)) n) (UnitPart.trivialVertex hq) hqS).1 =
        X.cone x := by
  have hn : k + 1 ≤ n := X.length_le
  refine Subtype.ext (Prod.ext hI (funext fun j => funext fun β => ?_))
  obtain rfl := Subsingleton.elim β (0 : Fin 1)
  show phiGraphs X x (q.1.1.2 0) j = X.coneGraphs x j 0
  rw [hG]
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [phiGraphs_last, X.coneGraphs_last]
    exact wallPart_curvedEnd X x
  · rw [phiGraphs_castSucc, X.coneGraphs_castSucc, curvedEnd,
      linkProduct_bendGraph (wallCoord_injective k) (bodyCoord_injective k)
        (linkCoord_injective le_rfl) rfl (fun _ => rfl) (linkCoord_succ le_rfl),
      linkProduct_standardEnd_link X (bodyCoord k) x (by omega) i]
    rfl

/-! ### The half cell -/

section HalfCell

variable {m c d : ℕ}

/-- The speed of the height is that of the rise. -/
theorem deriv_bendSide_add (σ : ℝ) :
    deriv bendSide σ + deriv bendSide (-σ) = deriv coneRise σ := by
  rw [← bendHeight_eq_coneRise]
  exact (Test.hasDerivAt_bendHeight σ).deriv.symm

/-- The slope of the standard cone is the speed of the radial coordinate. -/
theorem pathProfile_slope_zero (σ : ℝ) :
    (pathProfile isConeHeight_bendHeight).slope 0 σ = 1 - deriv coneRise σ := by
  show (1 - 0) * (1 - (deriv bendSide σ + deriv bendSide (-σ))) + 0 * (1 / 2 : ℝ) = _
  rw [deriv_bendSide_add]
  ring

/-- The position of the standard cone is the radial coordinate. -/
theorem pathProfile_zero (σ : ℝ) :
    (pathProfile isConeHeight_bendHeight).toFun 0 σ = coneRadial σ := by
  show (1 - 0) * (σ - bendHeight σ) + 0 * (σ / 2) = _
  rw [bendHeight_eq_coneRise, coneRadial]
  ring

/-- The frame of the standard cone in the plane of the curve. -/
theorem extendZeroProd_curveFrame (u : EuclideanSpace ℝ (Fin (m + 1))) (b : ℝ) :
    extendZeroProd 1 (m + 1) (∑ i, u i • curveFrame m (1 - b) 1 i) =
      (shiftInf ((1 - b) * slots 0 u (0 : Fin (m + 1))) (0 : ℕ → ℝ),
        Function.update (slots 0 u : Fin (m + 1) → ℝ) 0 (b * slots 0 u (0 : Fin (m + 1)))) := by
  rw [sum_curveFrame]
  have h0 : slots 0 u (0 : Fin (m + 1)) = u (Fin.last m) := slots_apply_self u m.succ_pos
  refine Prod.ext ?_ (funext fun q => ?_)
  · show extendZero 1 _ = _
    rw [extendZero_eq_shiftInf _ (a := (1 - b) * u (Fin.last m)) (by ring), h0]
    congr 1
  · induction q using Fin.cases with
    | zero =>
      show _ = Function.update (slots 0 u : Fin (m + 1) → ℝ) 0 _ 0
      rw [Function.update_self, h0]
      simp [extendZeroProd]
      ring
    | succ q =>
      show _ =
        Function.update (slots 0 u : Fin (m + 1) → ℝ) 0 (b * slots 0 u (0 : Fin (m + 1))) q.succ
      rw [Function.update_of_ne (Fin.succ_ne_zero q)]
      simp [extendZeroProd, slots]

/-- The standard cone is the end point bent along the curve of a cone. -/
theorem coneVertex_graph (β : Fin 1) :
    (coneVertex m isConeHeight_bendHeight).1.1.2 β =
      bendGraph (0 : Fin (m + 1))
        (standardEnd (boxFamily fun i : Fin (m + 1) => endShape i 0) 0 m) := by
  ext z
  constructor
  · rintro ⟨⟨hx, hbox, hr, hv⟩, h0⟩
    rw [ExtSimplex.stepTime_zero] at hr hv
    rw [pathProfile_zero] at hr
    simp only [pathProfile_slope_zero, max_self, add_zero] at hv
    set σ := z.1.1.1 0 + z.1.1.2.1 0 - 1 / 2 with hσ
    have h0' : 0 ≤ coneRadial σ := hr ▸ h0
    have hs : 0 ≤ σ := coneRadial_nonneg_iff.1 h0'
    have ht : z.1.1.2.1 0 = 1 / 2 + coneRise σ := by
      have := coneRadial_add_coneRise σ
      linarith
    have hrise : coneRise σ < 1 / 2 := by
      have h1 : z.1.1.2.1 0 < 1 := (hbox 0).2
      linarith
    refine ⟨σ, ⟨hs, (coneRise_lt_half_iff hs).1 hrise⟩,
      (((0, (Function.update z.1.1.2.1 0 (7 / 8), z.1.1.2.2)), (0, slots 0 z.2.snd)), z.2),
      ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _), fun i => ?_, rfl, rfl⟩, ?_⟩
    · dsimp only
      induction i using Fin.cases with
      | zero =>
        rw [Function.update_self]
        exact ⟨show (3 / 4 : ℝ) < 7 / 8 by norm_num, show (7 / 8 : ℝ) < 1 by norm_num⟩
      | succ i =>
        rw [Function.update_of_ne (Fin.succ_ne_zero i)]
        exact hbox i.succ
    · refine Prod.ext (Prod.ext (Prod.ext ?_ (Prod.ext ?_ rfl))
        (hv.trans (extendZeroProd_curveFrame z.2.snd _))) rfl
      · show z.1.1.1 = shiftInf (coneRadial σ) 0
        rw [hx, extendZero_eq_shiftInf _ (a := coneRadial σ) hr]
        congr 1
      · show z.1.1.2.1 = Function.update (Function.update _ _ _) 0 _
        rw [Function.update_idem, ← ht, Function.update_eq_self]
  · rintro ⟨s, ⟨hs0, hs1⟩, y, ⟨hx, -, hbox, hvx, hvt⟩, rfl⟩
    have hσ : coneRadial s + Function.update y.1.1.2.1 0 (1 / 2 + coneRise s) 0 - 1 / 2 = s := by
      rw [Function.update_self]
      linarith [coneRadial_add_coneRise s]
    refine ⟨⟨?_, fun i => ?_, ?_, ?_⟩, coneRadial_nonneg_iff.2 hs0⟩
    · show shiftInf (coneRadial s) y.1.1.1 = extendZero 1 fun _ => coneRadial s
      rw [hx, extendZero_eq_shiftInf (fun _ : Fin 1 => coneRadial s) (a := coneRadial s) rfl]
      congr 1
    · dsimp only [bendPoint]
      induction i using Fin.cases with
      | zero =>
        rw [Function.update_self]
        have h1 := coneRise_nonneg hs0
        have h2 := (coneRise_lt_half_iff hs0).2 hs1
        exact ⟨show (0 : ℝ) < _ by linarith, show _ < (1 : ℝ) by linarith⟩
      | succ i =>
        rw [Function.update_of_ne (Fin.succ_ne_zero i)]
        exact hbox i.succ
    · show coneRadial s = (pathProfile isConeHeight_bendHeight).toFun
        (ExtSimplex.stepTime (fun _ => 0) y.1.1.2.2)
        (coneRadial s + Function.update y.1.1.2.1 0 (1 / 2 + coneRise s) 0 - 1 / 2)
      rw [hσ, ExtSimplex.stepTime_zero, pathProfile_zero]
    · show (shiftInf _ y.1.2.1, Function.update y.1.2.2 0 _) = extendZeroProd 1 (m + 1)
        (∑ i, y.2.snd i • curveFrame m ((pathProfile isConeHeight_bendHeight).slope
          (ExtSimplex.stepTime (fun _ => 0) y.1.1.2.2)
          (coneRadial s + Function.update y.1.1.2.1 0 (1 / 2 + coneRise s) 0 - 1 / 2))
          (1 + max (ExtSimplex.stepTime (fun _ => 0) y.1.1.2.2) 0) i)
      rw [hσ, ExtSimplex.stepTime_zero, pathProfile_slope_zero, max_self, add_zero,
        extendZeroProd_curveFrame, hvx, hvt]

/-- Changing the first time after the front changes the first of the other times. -/
theorem frontTimes_update {d₀ : ℕ} (hd : c + (d₀ + 1) = d) (a v : ℝ) (t : Fin (d₀ + 1) → ℝ) :
    frontTimes hd a (Function.update t 0 v) =
      Function.update (frontTimes hd a t) (⟨c, by omega⟩ : Fin d) v := by
  funext j
  rcases lt_trichotomy (j : ℕ) c with hj | hj | hj
  · rw [frontTimes_of_lt hd _ _ hj, Function.update_of_ne (fun h => hj.ne (congrArg Fin.val h)),
      frontTimes_of_lt hd _ _ hj]
  · rw [show j = (⟨c, by omega⟩ : Fin d) from Fin.ext hj,
      frontTimes_of_eq hd _ _ (i := 0) (by simp), Function.update_self, Function.update_self]
  · have e : (j : ℕ) = c + ((⟨j - c, by omega⟩ : Fin (d₀ + 1)) : ℕ) := by simp; omega
    rw [frontTimes_of_eq hd _ _ e,
      Function.update_of_ne (fun h => by simp [Fin.ext_iff] at h; omega),
      Function.update_of_ne (fun h => hj.ne' (congrArg Fin.val h)),
      frontTimes_of_eq hd _ _ e]

/-- Bending commutes with looped directions in front. -/
theorem image_frontGraph_bendGraph {d₀ l : ℕ} {Y F : Type} {E : Y → Type}
    (hd : c + (d₀ + 1) = d) (G : Set (GraphInf F E (d₀ + 1) l)) :
    frontGraph hd '' bendGraph 0 G = bendGraph ⟨c, by omega⟩ (frontGraph hd '' G) := by
  have key : ∀ (s : ℝ) (z : GraphInf F E (d₀ + 1) l),
      frontGraph hd (bendPoint 0 s z) = bendPoint ⟨c, by omega⟩ s (frontGraph hd z) := by
    intro s z
    have h0 : frontTimes hd 0 z.1.2.2 (⟨c, by omega⟩ : Fin d) = z.1.2.2 0 :=
      frontTimes_of_eq hd _ _ (by simp)
    simp only [frontGraph, bendPoint, frontTimes_update hd, h0]
  ext z
  constructor
  · rintro ⟨_, ⟨s, hs, y, hy, rfl⟩, rfl⟩
    exact ⟨s, hs, _, ⟨y, hy, rfl⟩, key s y⟩
  · rintro ⟨s, hs, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨_, ⟨s, hs, y, hy, rfl⟩, key s y⟩

/-- The intervals of the half cell are those of a cone. -/
theorem halfCell_intervals (hd : c + (m + 1) = d) : (halfCell hd).1.1.1 = coneIntervals d c := by
  funext i
  change frontIntervals (cellShape 0) c (fun j : Fin d => (morphismIndex d (c + 1) j).len) i = _
  simp only [frontIntervals, cellShape, coneIntervals]
  split_ifs <;> first | rfl | omega

variable {n k : ℕ}

/-- **The half cell is the standard end bent along the curve of a cone.** -/
theorem halfCell_graph (hd : k + (n - (k + 1) + 1) = n) (β : Fin 1) :
    (halfCell hd).1.1.2 β = curvedEnd (show k < n by omega) := by
  show frontGraph hd '' (coneVertex _ isConeHeight_bendHeight).1.1.2 β = _
  rw [coneVertex_graph, image_frontGraph_bendGraph hd,
    image_frontGraph_standardEnd hd (J := endShape) (K := fun _ => 0)
      (k := fun i => (morphismIndex n k i).len) morphismIndex_len_pos
      (fun i j h => morphismIndex_len_eq_zero i j h)]
  exact congrArg (fun B => bendGraph _ (standardEnd (boxFamily B) k _)) (endCell_intervals hd)

/-- The half cell lies in the source of the collar square. -/
theorem mem_sourceSub_halfCell (hd : k + (n - (k + 1) + 1) = n) :
    (sourceSub (n - (k + 1)) n).Mem (d := topIndex (morphismIndex n (k + 1))) (l := op ⦋0⦌)
      (halfCell hd) :=
  mem_sourceSub_curvedEnd _ _ (halfCell_intervals hd) (halfCell_graph hd 0)

/-- **The product of the half cell with the link is the cone.** -/
theorem sourcePhi_halfCell (X : SingularityDatum n (k + 1)) (x : X.Label (Fin.last (k + 1)))
    (h : IsProductLabel X x) (hd : k + (n - (k + 1) + 1) = n) :
    ((sourcePhi h).app (topIndex (morphismIndex n (k + 1)))).app (op ⦋0⦌)
      (UnitPart.subVertex (sourceSub (n - (k + 1)) n)
        (UnitPart.trivialVertex (p := halfCell hd)
          (B := UnitPart.outOfUnit X.coneDirection (morphismIndex n (k + 1)))
          (isTrivialOn_halfTuple hd fun _ => 0))
        (mem_sourceSub_halfCell hd)).1 = X.cone x :=
  sourcePhi_curvedEnd X x h _ _ (halfCell_intervals hd) (halfCell_graph hd 0)

/-- **The square of the half cell and its end.** -/
theorem targetCells_halfCell (hd : c + (m + 1) = d) :
    targetCells (⟨c, by omega⟩ : Fin d) ≫
        (UnitPart.outOfUnit (⟨c, by omega⟩ : Fin d) (morphismIndex d (c + 1))).cellNat
          (A := PBordFrBdryGamma m d) (halfCell hd) (isTrivialOn_halfTuple hd fun _ => 0) =
      (UnitPart.looped c (morphismIndex d c)).cellNat (A := PBordFrGamma (m + 1) d)
          (endCell hd) (isTrivialOn_endCell hd) ≫
        Functor.uncurry.map (PBordFrBdryGamma.inclusion m d) := by
  have ht := (isTrivialOn_halfTuple hd fun _ => 0).target (i := (⟨c, by omega⟩ : Fin d))
  have h := targetHom_halfCell hd
  have ht' : (UnitPart.looped c (morphismIndex d c)).IsTrivialOn
      (cellImage (PBordFrBdryGamma.inclusion m d) (c := morphismIndex d c) (endCell hd)) := by
    unfold cellImage
    rw [← h]
    exact ht
  refine (targetCells_comp_cellNat (A := PBordFrBdryGamma m d) _ _ _).trans (Eq.trans ?_
    (cellNat_comp (PBordFrBdryGamma.inclusion m d) _ _ _ ht').symm)
  congr 1

end HalfCell

end CobordismSingularities.Collar

end
