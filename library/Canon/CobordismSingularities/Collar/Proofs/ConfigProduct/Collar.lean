import Canon.CobordismSingularities.Collar.Proofs.ConfigProduct.Values
import Canon.CobordismSingularities.Collar.Proofs.PointDatum
import Canon.CobordismSingularities.Collar.Proofs.ProductCollar
import Canon.CobordismSingularities.Proofs.Excision.ConeFrames

/-!
# The collars of products of configurations with a link

A product of a configuration of the point datum with the link at a label of codimension `k + 1`
has collars.  Against the greatest codimension they come from the collar of the double at its
wall, which is the cone on the point; against a lower codimension they come from the collar of
the link, whose width at the time of the slice serves for all times and parameters.

## Main definitions

* `CobordismSingularities.Collar.coneFrame k f`: a frame of the wall with the radial vector.

## Main results

* `CobordismSingularities.Collar.mem_coneSet_pointShape_iff`: the cone of the point.
* `CobordismSingularities.Collar.exists_width_isLinkFrame`: the collar of a link by frames.
* `CobordismSingularities.Collar.exists_width_productStrata`: the collars below the top.
* `CobordismSingularities.Collar.exists_collar_productStrata`: the collars of a product.
-/

open Bundle Set Canon.Bordism
open CobordismLow
open CobordismSingularities.Excision
open HigherBord (ExtSimplex)

noncomputable section

namespace CobordismSingularities.Collar

variable {n k l : ℕ}

/-- A cone vector is the radial and link components plus a combination of the frame. -/
theorem coneVector_eq {N : ℕ} (A : ℕ → ℝ) (u : EuclideanSpace ℝ (Fin N))
    (g : Fin N → Ambient n) :
    ((A + ∑ q, u q • (g q).1, ∑ q, u q • (g q).2) : Ambient n) = (A, 0) + ∑ q, u q • g q := by
  refine Prod.ext ?_ ?_ <;> simp [Prod.fst_sum, Prod.snd_sum]

/-- A frame of the stratum of codimension `k + 1` followed by the radial vector. -/
def coneFrame (k : ℕ) (f : Fin n → Ambient n) : Fin n → Ambient n := fun d ↦
  if (d : ℕ) < n - (k + 1) then f d else if (d : ℕ) = n - (k + 1) then (Pi.single 0 1, 0) else 0

/-- The radial component and the components on a frame of a basis vector give the vector of the
frame with the radial one. -/
theorem radial_add_sum_eq_coneFrame (f : Fin n → Ambient n) {d : Fin n}
    (hd : (d : ℕ) < n - k) {b : ℝ} {w : EuclideanSpace ℝ (Fin (n - (k + 1)))}
    (h : withLast w b = reframe (n - (k + 1) + 1)
      (EuclideanSpace.single (⟨d, hd⟩ : Fin (n - k)) (1 : ℝ))) :
    ((Pi.single 0 b, 0) : Ambient n) + ∑ q, w q • f (q.castLE (Nat.sub_le _ _)) =
      coneFrame k f d := by
  have hlast : b = if n - (k + 1) = (d : ℕ) then (1 : ℝ) else 0 := by
    have := congrArg (fun u ↦ u (Fin.last _)) h
    simp only [show withLast w b (Fin.last _) = b by simp [withLast]] at this
    rw [show (Fin.last (n - (k + 1)) : Fin _) = ⟨n - (k + 1), Nat.lt_succ_self _⟩ from rfl,
      reframe_apply _ _ (show n - (k + 1) < n - k by omega)] at this
    simpa [Pi.single_apply, Fin.ext_iff] using this
  have hq : ∀ q : Fin (n - (k + 1)), w q = if (q : ℕ) = d then (1 : ℝ) else 0 := fun q ↦ by
    have := congrArg (fun u ↦ u q.castSucc) h
    simp only [show withLast w b q.castSucc = w q by simp [withLast]] at this
    rw [show q.castSucc = ⟨(q : ℕ), q.castSucc.isLt⟩ from rfl,
      reframe_apply _ _ (show (q : ℕ) < n - k by omega)] at this
    simpa [Pi.single_apply, Fin.ext_iff] using this
  unfold coneFrame
  split_ifs with h₁ h₂
  · rw [hlast, if_neg (by omega), Finset.sum_eq_single ⟨d, h₁⟩ (fun q _ hne ↦ ?_) (by simp),
      hq, if_pos rfl, one_smul]
    · refine Prod.ext ?_ ?_ <;> simp
    · rw [hq, if_neg (fun e ↦ hne (Fin.ext e)), zero_smul]
  · rw [hlast, if_pos h₂.symm, Finset.sum_eq_zero fun q _ ↦ ?_, add_zero]
    rw [hq, if_neg (by omega), zero_smul]
  · omega

/-- **The cone of the point.** The folded points of codimension `k` in the product with the cone
on the point are those of the wall moved out along the radial coordinate, the frame being that of
the wall with the radial vector. -/
theorem mem_coneSet_pointShape_iff (hk : k < n)
    {S : Set (Point n l × ConfigValue (pointShape n k))}
    {z : Point n l × ConfigValue (pointShape n k)} :
    z ∈ coneSet (Fin.last k) S ↔ codim z.2 = k ∧ ∃ zW ∈ S, codim zW.2 = k + 1 ∧
      ∃ a : ℝ, 0 ≤ a ∧ z.1 = ((Pi.single 0 a + zW.1.1.1, zW.1.1.2), zW.1.2) ∧
        z.2.2 = coneFrame k zW.2.2 := by
  have hr : radialCoord (k + 1) (Fin.last k) = 0 := Nat.sub_self _
  have hL : linkEmb (k + 1) k 0 = 0 := push_zero (linkCoord_injective k.le_succ)
  constructor
  · rintro ⟨zW, hW, y, hy, j, zE, hE, a, ha, h1, h2, h3⟩
    obtain rfl : j = Fin.last k := Fin.ext (le_antisymm (Nat.le_of_lt_succ j.isLt) hE.1)
    refine ⟨by rw [codim, h2]; rfl, zW, hW, by rw [codim, hy]; rfl, a, ha, ?_, funext fun d ↦ ?_⟩
    · obtain ⟨hx, -⟩ := mem_pointEnd_iff.1 hE
      rw [h1, hr, hx]
      show ((Pi.single 0 a + linkEmb (k + 1) k 0 + _, _), _) = _
      rw [hL, add_zero]
    · have hd' := h3 d
      by_cases hd : (d : ℕ) < n - k
      · rw [dif_pos (show (d : ℕ) < n - ((Fin.last k : Fin (k + 1)) : ℕ) from hd)] at hd'
        obtain ⟨zV, hV, -, hval, b, w, hu, he⟩ := hd'
        obtain ⟨-, -, -, hvx, u, hu', hval'⟩ := mem_pointEnd_iff.1 hV
        have hbw : withLast w b = u :=
          slots_injective (d := n) (c := k) (by simp only [Fin.val_last]; omega)
            ((linkDirection_eq_slots _ _ b w).symm.trans (hu.symm.trans hu'))
        rw [he, coneVector_eq, hr, hvx]
        show ((Pi.single 0 b + linkEmb (k + 1) k 0, 0) : Ambient n) + _ = _
        rw [hL, add_zero]
        refine radial_add_sum_eq_coneFrame _ hd ?_
        rw [hbw, ← show zV.2.snd = EuclideanSpace.single (⟨d, hd⟩ : Fin (n - k)) (1 : ℝ) from hval,
          hval']
        exact (reframe_reframe (show n - (k + 1) + 1 ≤ n - k by omega) u).symm
      · rw [dif_neg (show ¬(d : ℕ) < n - ((Fin.last k : Fin (k + 1)) : ℕ) from hd)] at hd'
        rw [hd', coneFrame, if_neg (by omega), if_neg (by omega)]
  · rintro ⟨hc, zW, hW, hcW, a, ha, h1, h2⟩
    obtain ⟨j, y, hy⟩ : ∃ j y, zW.2.1.ofTopology = ⟨j, y⟩ := ⟨_, _, rfl⟩
    obtain rfl : j = (Fin.last k).succ := Fin.ext (by
      rw [codim, hy] at hcW
      exact hcW)
    obtain ⟨j, y', hy'⟩ : ∃ j y, z.2.1.ofTopology = ⟨j, y⟩ := ⟨_, _, rfl⟩
    obtain rfl : j = (Fin.last k).castSucc := Fin.ext (by
      rw [codim, hy'] at hc
      exact hc)
    let xE : HigherBord.TotalInf n 0 :=
      (0, (fun d : Fin n ↦ if (d : ℕ) < k then 1 / 2 else 7 / 8), ExtSimplex.vertex 0)
    have hmem : ∀ u : EuclideanSpace ℝ (Fin (n - (k + 1) + 1)),
        (((xE, ((0 : ℕ → ℝ), slots k u)),
          ⟨WithTopology.toTopology ⊥ ⟨le_rfl⟩, reframe (n - k) u⟩) :
            StratumGraph n k (PLift (k ≤ k)) 0) ∈ pointEnd n k k := fun u ↦
      mem_pointEnd_iff.2 ⟨rfl, fun d hd ↦ if_pos hd, linkTime_mem_box _, rfl, u, rfl, rfl⟩
    refine ⟨zW, hW, y, hy, Fin.last k, _, hmem 0, a, ha, ?_, ?_, fun d ↦ ?_⟩
    · rw [h1, hr]
      show _ = ((Pi.single 0 a + linkEmb (k + 1) k 0 + _, _), _)
      rw [hL, add_zero]
    · rw [hy']
      exact Sigma.ext rfl (heq_of_eq (Subsingleton.elim (α := PLift (k ≤ k)) _ _))
    · by_cases hd : (d : ℕ) < n - k
      · rw [dif_pos (show (d : ℕ) < n - ((Fin.last k : Fin (k + 1)) : ℕ) from hd)]
        let u : EuclideanSpace ℝ (Fin (n - (k + 1) + 1)) := reframe (n - (k + 1) + 1)
          (EuclideanSpace.single (⟨d, hd⟩ : Fin (n - k)) (1 : ℝ))
        refine ⟨_, hmem u, rfl, reframe_reframe (show n - k ≤ n - (k + 1) + 1 by omega) _,
          u (Fin.last _), WithLp.toLp 2 fun q ↦ u q.castSucc, ?_, ?_⟩
        · show slots k u = linkDirection n k _ _
          exact ((linkDirection_eq_slots _ _ _ _).trans
            (congrArg (slots k) (withLast_self u))).symm
        · rw [h2, coneVector_eq, hr]
          show _ = ((Pi.single 0 _ + linkEmb (k + 1) k 0, 0) : Ambient n) + _
          rw [hL, add_zero]
          exact (radial_add_sum_eq_coneFrame _ hd (withLast_self u)).symm
      · rw [dif_neg (show ¬(d : ℕ) < n - ((Fin.last k : Fin (k + 1)) : ℕ) from hd), h2,
          coneFrame, if_neg (by omega), if_neg (by omega)]

/-- Moving a radial coordinate keeps it. -/
theorem collarMove_single_zero (a : ℝ) : collarMove k (Pi.single 0 a) = Pi.single 0 a := by
  have h : (Pi.single 0 a : ℕ → ℝ) ∘ bulkCoord k = Pi.single 0 a := funext fun q ↦ by
    cases q <;> simp [bulkCoord]
  rw [collarMove, moveCoord, h, push_single (wallCoord_injective k)]
  rfl

variable {X : SingularityShape n (k + 1)} {x : X.Label (Fin.last k).succ}

/-- Moving frames commutes with adding the radial vector. -/
theorem moveFrame_coneFrame (f : Fin n → Ambient n) :
    moveFrame k (coneFrame k f) = coneFrame k (moveFrame k f) := by
  funext q
  simp only [moveFrame, coneFrame]
  split_ifs
  · rfl
  · rw [collarMove_single_zero]
  · exact Prod.ext (push_zero (wallCoord_injective k)) rfl

/-- The vectors of the cone on a link at the greatest codimension are the vectors of the product of
the link with the frame with the radial vector. -/
theorem isConeVector_last_iff (hk : k < n) {j : Fin (k + 1)} {xE : HigherBord.TotalInf n 0}
    (f : Fin n → Ambient n) (d : Fin (n - (j : ℕ))) (e : Ambient n) :
    IsConeVector X (Fin.last k) x j xE f d e ↔ IsLinkVector x j xE (coneFrame k f) d e := by
  refine exists_congr fun zE ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ exists₂_congr fun b w ↦ and_congr_right fun _ ↦ ?_
  have hrad : coneFrame k f ⟨n - (k + 1), by omega⟩ = (Pi.single 0 1, 0) := by
    simp [coneFrame]
  have hbody : ∀ q : Fin (n - (k + 1)), coneFrame k f (q.castLE (Nat.sub_le _ _)) =
      f (q.castLE (Nat.sub_le _ _)) := fun q ↦ by
    simp [coneFrame]
  rw [coneVector_eq, dif_pos (by omega : n - (k + 1) < n), hrad]
  simp only [hbody, Fin.val_last, show radialCoord (k + 1) k = 0 from Nat.sub_self _]
  have h : ((Pi.single 0 b + linkEmb (k + 1) k zE.1.2.1, 0) : Ambient n) =
      (linkEmb (k + 1) k zE.1.2.1, 0) + b • (Pi.single 0 1, 0) := by
    refine Prod.ext ?_ (by simp)
    simp [add_comm, ← Pi.single_smul]
  rw [h, add_assoc]

/-- With the moved frame of a wall, the vectors of the cone on a link are the vectors of the
product of the link with the moved frame with the radial vector. -/
theorem isConeVector_moveFrame_iff (hk : k < n) {j : Fin (k + 1)} {xE : HigherBord.TotalInf n 0}
    (f : Fin n → Ambient n) (d : Fin (n - (j : ℕ))) (e : Ambient n) :
    IsConeVector X (Fin.last k) x j xE (moveFrame k f) d e ↔
      IsLinkVector x j xE (moveFrame k (coneFrame k f)) d e := by
  rw [moveFrame_coneFrame]
  exact isConeVector_last_iff hk _ d e

variable {S : Set (Point n l × ConfigValue (pointShape n k))}

/-- Where the collar of a configuration of the point datum holds, the collar against the greatest
codimension of its product with a link holds. -/
theorem mem_productStrata_iff_coneSet_last (hk : k < n) {O : Set ((Fin n → ℝ) × _)} {c : ℝ}
    (hS : ∀ z : Point n l × ConfigValue (pointShape n k), timeParam z.1 ∈ O → codim z.2 ≤ k →
      z.1.1.1 0 < c → (z ∈ S ↔ z ∈ coneSet (Fin.last k) S))
    {z : Point n l × ConfigValue X} (hO : timeParam z.1 ∈ O) (hz : codim z.2 ≤ k)
    (hc : z.1.1.1 0 < c) :
    z ∈ productStrata x S ↔ z ∈ coneSet (Fin.last k) (productStrata x S) := by
  have hr : radialCoord (k + 1) (Fin.last k) = 0 := Nat.sub_self _
  have h0 : ∀ v u : ℕ → ℝ, (linkEmb (k + 1) k u + collarMove k v) 0 = v 0 := fun v u ↦ by
    rw [Pi.add_apply, linkEmb_apply_of_mem_collarCoords _ (mem_insert 0 _), zero_add]
    exact push_apply (wallCoord_injective k) (v ∘ bulkCoord k) 0
  constructor
  · rintro (⟨hl, -⟩ | ⟨_, ⟨zS, ⟨hzS, hcod⟩, rfl⟩, j, zE, hE, h1, h2, h3⟩)
    · rw [codim, hl] at hz
      simp at hz
    · obtain ⟨-, zW, hW, hcW, a, ha, hp, hf⟩ := (mem_coneSet_pointShape_iff hk).1
        ((hS zS (by rw [h1] at hO; exact hO) hcod.le
          (by rw [h1] at hc; exact (h0 _ _).symm.trans_lt hc)).1 hzS)
      refine ⟨((moveFactor k zW).1, wallValue x zW.2.2), Or.inl ⟨rfl, zW, hW, hcW, rfl⟩, x, rfl,
        j, zE, hE, a, ha, ?_, h2, fun d ↦ ?_⟩
      · rw [h1, hr]
        simp only [moveFactor, hp]
        rw [collarMove_add, collarMove_single_zero]
        refine Prod.ext (Prod.ext ?_ rfl) rfl
        show _ = Pi.single 0 a + linkEmb (k + 1) k _ + collarMove k _
        abel_nf
      · have hd' := h3 d
        split_ifs at hd' ⊢ with hd
        · refine (isConeVector_moveFrame_iff hk _ _ _).2 ?_
          rw [← hf]
          exact hd'
        · exact hd'
  · rintro ⟨zP, hP, y, hy, j, zE, hE, a, ha, h1, h2, h3⟩
    rcases hP with ⟨hl, zW, hW, hcW, he⟩ | h
    · obtain rfl : y = x := eq_of_heq (Sigma.mk.inj_iff.1 (hy.symm.trans hl)).2
      obtain ⟨he1, he2⟩ := Prod.ext_iff.1 he
      simp only [moveFactor] at he1 he2
      rw [he1] at h1
      let zS : Point n l × ConfigValue (pointShape n k) :=
        (((Pi.single 0 a + zW.1.1.1, zW.1.1.2), zW.1.2),
          (WithTopology.toTopology ⊥ ⟨(Fin.last k).castSucc, ⟨le_rfl⟩⟩, coneFrame k zW.2.2))
      have hzS : zS ∈ S := by
        refine (hS zS (by rw [h1] at hO; exact hO) le_rfl ?_).2
          ((mem_coneSet_pointShape_iff hk).2 ⟨rfl, zW, hW, hcW, a, ha, rfl, rfl⟩)
        rw [h1] at hc
        show Pi.single (M := fun _ ↦ ℝ) 0 a 0 + zW.1.1.1 0 < c
        rw [Pi.single_eq_same, ← h0 zW.1.1.1 zE.1.1.1]
        simpa [hr, show radialCoord (k + 1) k = 0 from Nat.sub_self _, add_assoc] using hc
      refine Or.inr ⟨_, ⟨zS, ⟨hzS, rfl⟩, rfl⟩, j, zE, hE, ?_, h2, fun d ↦ ?_⟩
      · rw [h1, hr]
        simp only [moveFactor, zS]
        rw [collarMove_add, collarMove_single_zero]
        refine Prod.ext (Prod.ext ?_ rfl) rfl
        show Pi.single 0 a + linkEmb (k + 1) k _ + collarMove k _ = _
        abel_nf
      · have hd' := h3 d
        split_ifs at hd' ⊢ with hd
        · exact (isConeVector_moveFrame_iff hk _ _ _).1 (he2 ▸ hd')
        · exact hd'
    · have := codim_le_of_mem_productSet h
      rw [codim, hy] at this
      simp at this

/-- A vector of a link built from a frame by a cone is carried to the sum of the carried parts. -/
theorem joinVector_add_sum (hk : k < n) (f : Fin n → Ambient n) {N : ℕ} (A : ℕ → ℝ)
    (u : EuclideanSpace ℝ (Fin N)) (g : Fin N → Ambient n) :
    joinVector hk f ((A, 0) + ∑ q, u q • g q) =
      (linkEmb (k + 1) k A, 0) + ∑ q, u q • joinVector hk f (g q) := by
  let L : Ambient n →ₗ[ℝ] Ambient n :=
    { toFun := joinVector hk f
      map_add' := fun e e' ↦ by
        simp only [joinVector, Prod.fst_add, Prod.snd_add, linkEmb_add k.le_succ]
        rw [add_add_add_comm]
        refine congrArg₂ (· + ·) (Prod.ext rfl (add_zero _).symm) ?_
        simp only [collarComb, ← Finset.sum_add_distrib, ← add_smul]
        refine Finset.sum_congr rfl fun q _ ↦ congrArg (· • f _) ?_
        refine Fin.lastCases ?_ (fun q ↦ ?_) q <;> simp [unslots]
      map_smul' := fun t e ↦ by
        simp only [joinVector, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_add,
          linkEmb_eq_push, push_smul (linkCoord_injective k.le_succ), Prod.smul_mk, smul_zero]
        congr 1
        simp only [collarComb, Finset.smul_sum, smul_smul]
        refine Finset.sum_congr rfl fun q _ ↦ congrArg (· • f _) ?_
        refine Fin.lastCases ?_ (fun q ↦ ?_) q <;> simp [unslots] }
  show L _ = _
  rw [map_add, map_sum]
  simp only [map_smul]
  congr 1
  show joinVector hk f (A, 0) = _
  refine add_eq_left.2 (Finset.sum_eq_zero fun q _ ↦ ?_)
  refine Fin.lastCases ?_ (fun q ↦ ?_) q <;> simp [unslots]

/-- The sum of a link part made of a radial coordinate, a link of lower codimension and a further
point, moved. -/
theorem linkEmb_coneSum {i : ℕ} (hi : i < k) (a : ℝ) (v s : ℕ → ℝ) :
    linkEmb (k + 1) k (Pi.single (radialCoord k i) a + linkEmb k i v + s) =
      Pi.single (radialCoord (k + 1) i) a + linkEmb (k + 1) i v + linkEmb (k + 1) k s := by
  simp only [linkEmb_eq_push, push_add (linkCoord_injective k.le_succ),
    push_single (linkCoord_injective k.le_succ), linkCoord_radialCoord hi k.le_succ,
    push_push (linkCoord_injective k.le_succ) (linkCoord_injective hi.le)]
  rw [show linkCoord (k + 1) k ∘ linkCoord k i = linkCoord (k + 1) i from
    funext (linkCoord_linkCoord hi k.le_succ)]

/-- **The collar of a link by frames.** Below a width in the radial coordinate of codimension
`i + 1`, the frames of a stratum `j ≤ i` of the link at the time of the slice are built by the
vectors of the cone from the frames of the stratum `i + 1`. -/
theorem exists_width_isLinkFrame (hk : k < n) (hlink : ∀ i (y : X.Label i.succ), X.IsLink i y)
    (i : Fin k) :
    ∃ c : ℝ, 0 < c ∧ ∀ (j : Fin ((i : ℕ) + 1)) (xE : ℕ → ℝ)
      (w : WithDiscreteTopology
        (X.Label (j.castLE (Nat.succ_le_succ i.isLt.le)).castSucc) × (Fin n → Ambient n)),
      xE (radialCoord k i) < c →
      (fold (k - (j : ℕ)) xE = xE ∧ IsLinkFrame x (j.castLE (Nat.succ_le_succ i.isLt.le)) xE w ↔
        ∃ (xS : ℕ → ℝ) (wS : WithDiscreteTopology (X.Label i.succ.castSucc) ×
            (Fin n → Ambient n)),
          (fold (k - ((i : ℕ) + 1)) xS = xS ∧ IsLinkFrame x i.succ xS wS) ∧
          ∃ zE ∈ X.link i.castSucc wS.1.ofTopology j, ∃ a : ℝ, 0 ≤ a ∧
            xE = Pi.single (radialCoord k i) a + linkEmb k i zE.1.1.1 + xS ∧
            w.1 = zE.2.proj ∧
            ∀ d : Fin n, if hd : (d : ℕ) < n - (j : ℕ) then
                IsConeVector (X.truncate k k.le_succ) i wS.1.ofTopology j zE.1.1 wS.2 ⟨d, hd⟩
                  (w.2 d)
              else w.2 d = 0) := by
  have hx : X.IsLink (Fin.last k) x := hlink _ x
  let p : (X.truncate k k.le_succ).Tuple 1 (fun d ↦ (morphismIndex n k d).len) 0 :=
    ⟨(linkIntervals n k, fun J _ ↦ X.link (Fin.last k) x J),
      SingularityShape.IsLink.isTuple X hk hlink (Fin.last k) x⟩
  choose δ _ hpos hδ using fun j : Fin ((i : ℕ) + 1) ↦ hx.1.2.2 i j 0
  let q₀ : (Fin n → ℝ) × ExtSimplex 0 := (sliceTime n k, ExtSimplex.vertex 0)
  refine ⟨Finset.univ.inf' Finset.univ_nonempty fun j ↦ δ j q₀,
    (Finset.lt_inf'_iff _).2 fun j _ ↦ hpos j q₀ (sliceTime_mem_box k _),
    fun j xE w hsmall ↦ ?_⟩
  replace hsmall : xE (radialCoord k i) < δ j q₀ :=
    hsmall.trans_le (Finset.inf'_le _ (Finset.mem_univ j))
  have hcone := isFrameAt_iff_cone (X := X.truncate k k.le_succ) hk.le
    (fun i' y ↦ hlink i'.castSucc y) p (β := (0 : Fin 1)) (q := (xE, q₀))
    (fun z hz ↦ hδ j z (by rw [hz]; exact hsmall)) w.1.ofTopology w.2
  constructor
  · rintro ⟨hfold, hw⟩
    have hw' : IsFrameAt (X.link (Fin.last k) x (j.castLE (Nat.succ_le_succ i.isLt.le)))
        ((fold (k - (j : ℕ)) xE, q₀) : HigherBord.TotalInf n 0) w := hw
    rw [hfold] at hw'
    obtain ⟨⟨xS, tS⟩, y, fr, hfr, zE, hE, a, ha, hq, hlab, hd⟩ := hcone.1 hw'
    obtain ⟨hq1, rfl⟩ := Prod.ext_iff.1 hq
    obtain ⟨z, hz, hzq, -⟩ := hfr.1
    have hfoldS : fold (k - ((i : ℕ) + 1)) xS = xS :=
      fold_of_mem_linkPositions (j := i.succ) hx ⟨z, hz, congrArg Prod.fst hzq⟩
    refine ⟨xS, (WithTopology.toTopology ⊥ y, fr), ⟨hfoldS, ?_⟩, zE, hE, a, ha, hq1, ?_, hd⟩
    · show IsFrameAt _ ((fold (k - ((i : ℕ) + 1)) xS, q₀) : HigherBord.TotalInf n 0) _
      rw [hfoldS]
      exact hfr
    · exact congrArg (WithTopology.toTopology ⊥) hlab
  · rintro ⟨xS, wS, ⟨hfoldS, hwS⟩, zE, hE, a, ha, hq, hlab, hd⟩
    have hwS' : IsFrameAt (X.link (Fin.last k) x i.succ)
        ((fold (k - ((i : ℕ) + 1)) xS, q₀) : HigherBord.TotalInf n 0) wS := hwS
    rw [hfoldS] at hwS'
    have h := hcone.2 ⟨(xS, q₀), wS.1.ofTopology, wS.2, hwS', zE, hE, a, ha, Prod.ext hq rfl,
      congrArg WithTopology.ofTopology hlab, hd⟩
    obtain ⟨z, hz, hzq, -⟩ := h.1
    have hfold : fold (k - (j : ℕ)) xE = xE :=
      fold_of_mem_linkPositions (j := j.castLE (Nat.succ_le_succ i.isLt.le)) hx
        ⟨z, hz, congrArg Prod.fst hzq⟩
    refine ⟨hfold, ?_⟩
    show IsFrameAt _ ((fold (k - (j : ℕ)) xE, q₀) : HigherBord.TotalInf n 0) w
    rw [hfold]
    exact h

/-- **The collars below the top.** One width in the radial coordinate of codimension `i + 1 ≤ k`
serves for all products with the link. -/
theorem exists_width_productStrata (hk : k < n) (hlink : ∀ i (y : X.Label i.succ), X.IsLink i y)
    (i : Fin k) :
    ∃ c : ℝ, 0 < c ∧ ∀ {Y : SingularityShape n (k + 1)} (S : Set (Point n l × ConfigValue Y))
      (z : Point n l × ConfigValue X), codim z.2 ≤ i →
      z.1.1.1 (radialCoord (k + 1) i) < c →
        (z ∈ productStrata x S ↔ z ∈ coneSet i.castSucc (productStrata x S)) := by
  have hx : X.IsLink (Fin.last k) x := hlink _ x
  obtain ⟨c, hc, hkey⟩ := exists_width_isLinkFrame (x := x) hk hlink i
  refine ⟨c, hc, fun {Y} S z hz hsmall ↦ ?_⟩
  have hrad : ∀ v u : ℕ → ℝ,
      (linkEmb (k + 1) k u + collarMove k v) (radialCoord (k + 1) i) = u (radialCoord k i) :=
    fun v u ↦ by
      rw [← linkCoord_radialCoord i.isLt k.le_succ, add_comm]
      exact congrFun (linkBack_collarMove_add v u) _
  constructor
  · intro hP
    rcases (mem_productStrata_iff hk hx).1 hP with
      ⟨zS, hS, hcod, rfl⟩ | ⟨zS, hS, hcod, J, xE, w, hfold, hw, rfl⟩
    · rw [codim_wallValue] at hz
      exact absurd hz (by omega)
    · rw [codim_linkSumValue] at hz
      obtain ⟨j, rfl⟩ : ∃ j : Fin ((i : ℕ) + 1),
          j.castLE (Nat.succ_le_succ i.isLt.le) = J := ⟨⟨J, Nat.lt_succ_of_le hz⟩, rfl⟩
      obtain ⟨xS, wS, ⟨hfoldS, hwS⟩, zE, hE, a, ha, hxE, hlab, hvec⟩ :=
        (hkey j xE w ((hrad _ _).symm.trans_lt hsmall)).1 ⟨hfold, hw⟩
      refine ⟨(((linkEmb (k + 1) k xS + collarMove k zS.1.1.1, zS.1.1.2), zS.1.2),
          linkSumValue hk i.succ zS.2.2 wS),
        (mem_productStrata_iff hk hx).2 (Or.inr ⟨zS, hS, hcod, i.succ, xS, wS, hfoldS, hwS, rfl⟩),
        wS.1.ofTopology, rfl, j, zE, hE, a, ha, ?_, ?_, fun d ↦ ?_⟩
      · refine Prod.ext (Prod.ext ?_ rfl) rfl
        show linkEmb (k + 1) k xE + _ = _ + (linkEmb (k + 1) k xS + _)
        rw [hxE, linkEmb_coneSum i.isLt, add_assoc]
        rfl
      · show (⟨_, w.1.ofTopology⟩ : Σ j, X.Label j) = _
        rw [hlab]
        rfl
      · have hd' := hvec d
        split_ifs at hd' ⊢ with hd
        · obtain ⟨zV, hV, hVq, hval, b, u, hu, he⟩ := hd'
          refine ⟨zV, hV, hVq, hval, b, u, hu, ?_⟩
          show joinVector hk _ (w.2 d) = _
          rw [he, coneVector_eq, coneVector_eq, joinVector_add_sum]
          refine congrArg₂ (· + ·) (Prod.ext ?_ rfl) rfl
          simpa [linkEmb_eq_push, push_zero (linkCoord_injective k.le_succ)] using
            linkEmb_coneSum i.isLt b zV.1.2.1 0
        · show joinVector hk _ (w.2 d) = 0
          rw [hd', joinVector_zero]
  · rintro ⟨zP, hP, y, hy, j, zE, hE, a, ha, h1, h2, h3⟩
    rcases (mem_productStrata_iff hk hx).1 hP with
      ⟨zS, hS, hcod, rfl⟩ | ⟨zS, hS, hcod, J, xS, wS, hfoldS, hwS, rfl⟩
    · have := congrArg (fun q : Σ j, X.Label j ↦ (q.1 : ℕ)) hy
      simp [wallValue] at this
      omega
    · obtain rfl : J = i.succ := Fin.castSucc_injective _ ((congrArg Sigma.fst hy).trans rfl)
      obtain rfl : y = wS.1.ofTopology := (eq_of_heq (Sigma.mk.inj_iff.1 hy).2).symm
      let xE := Pi.single (radialCoord k i) a + linkEmb k i zE.1.1.1 + xS
      have hpos : z.1.1.1 = linkEmb (k + 1) k xE + collarMove k zS.1.1.1 := by
        rw [h1, linkEmb_coneSum i.isLt]
        show Pi.single (radialCoord (k + 1) i) a + linkEmb (k + 1) i _ +
          (linkEmb (k + 1) k xS + _) = _
        abel
      -- the vectors of the link which give those of the point
      have hchoice : ∀ d : Fin n, ∃ e : Ambient n, z.2.2 d = joinVector hk (moveFrame k zS.2.2) e ∧
          if hd : (d : ℕ) < n - (j : ℕ) then
            IsConeVector (X.truncate k k.le_succ) i wS.1.ofTopology j zE.1.1 wS.2 ⟨d, hd⟩ e
          else e = 0 := fun d ↦ by
        have hd' := h3 d
        split_ifs at hd' ⊢ with hd
        · obtain ⟨zV, hV, hVq, hval, b, u, hu, he⟩ := hd'
          refine ⟨_, ?_, zV, hV, hVq, hval, b, u, hu, rfl⟩
          rw [he, coneVector_eq, coneVector_eq, joinVector_add_sum]
          refine congrArg₂ (· + ·) (Prod.ext ?_ rfl) rfl
          simpa [linkEmb_eq_push, push_zero (linkCoord_injective k.le_succ)] using
            (linkEmb_coneSum i.isLt b zV.1.2.1 0).symm
        · exact ⟨0, hd'.trans (joinVector_zero hk _).symm, rfl⟩
      choose e he hcone using hchoice
      obtain ⟨hfold, hw⟩ := (hkey j xE (zE.2.proj, e) (by rwa [hpos, hrad] at hsmall)).2
        ⟨xS, wS, ⟨hfoldS, hwS⟩, zE, hE, a, ha, rfl, rfl, hcone⟩
      refine (mem_productStrata_iff hk hx).2 (Or.inr ⟨zS, hS, hcod,
        j.castLE (Nat.succ_le_succ i.isLt.le), xE, (zE.2.proj, e), hfold, hw, ?_⟩)
      refine Prod.ext (Prod.ext (Prod.ext hpos ?_) ?_) (Prod.ext ?_ (funext he))
      · exact (congrArg (fun q : Point n l ↦ q.1.2) h1 :)
      · exact (congrArg (fun q : Point n l ↦ q.2) h1 :)
      · refine (WithTopology.toTopology_ofTopology _ z.2.1).symm.trans ?_
        rw [h2]
        rfl

/-- **The collars of a product.** The product of a configuration of the point datum with a link
has the collars of a configuration. -/
theorem exists_collar_productStrata (hk : k < n) (hlink : ∀ i (y : X.Label i.succ), X.IsLink i y)
    {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}
    {σ : StructuredFamily (fieldStructure (configType (pointShape n k))) m K a} {β : Fin m}
    (h : IsConfigPart σ β) (i : Fin (k + 1)) {q₀ : (Fin n → ℝ) × _}
    (hq : q₀ ∈ σ.family.intervals.box) :
    ∃ O, IsOpen O ∧ q₀ ∈ O ∧ ∃ c : ℝ, 0 < c ∧ ∀ z : Point n a.len × ConfigValue X,
      timeParam z.1 ∈ O → codim z.2 ≤ i → z.1.1.1 (radialCoord (k + 1) i) < c →
        (z ∈ productStrata x (strata σ β) ↔ z ∈ coneSet i (productStrata x (strata σ β))) := by
  induction i using Fin.lastCases with
  | last =>
    obtain ⟨O, hO, hmem, c, hc, hiff⟩ := h.collar (Fin.last k) q₀ hq
    have hr : radialCoord (k + 1) (Fin.last k) = 0 := Nat.sub_self _
    refine ⟨O, hO, hmem, c, hc, fun z hzO hz hzc ↦ ?_⟩
    rw [hr] at hzc
    exact mem_productStrata_iff_coneSet_last hk
      (fun z h₁ h₂ h₃ ↦ hiff z h₁ h₂ (by rwa [hr])) hzO hz hzc
  | cast i =>
    obtain ⟨c, hc, hiff⟩ := exists_width_productStrata (x := x) (l := a.len) hk hlink i
    exact ⟨univ, isOpen_univ, trivial, c, hc, fun z _ hz hzc ↦ hiff _ z hz hzc⟩

end CobordismSingularities.Collar
