import Canon.CobordismSingularities.Structured.Proofs.Extend.BandFacts
import Canon.CobordismSingularities.Structured.Proofs.Extend.Formula.Bumps
import Canon.CobordismSingularities.Structured.Proofs.Extend.Formula.Retraction

/-!
# The moved free coordinates as functions of finitely many coordinates

The moved point of a stage changes the free coordinates alone, by a map of these coordinates and
of the rest of the point, which does not see the signs of the radial coordinates from the
codimension `i + 1` on.  It is smooth where the approximation is given and its value lies where
the retraction is defined, and on the deeper strata of a link it stays in their coordinates.

## Main definitions

* `CobordismSingularities.Extend.ambientPoint u`: a point of `ℝ^r` in `ℝ^∞`.
* `CobordismSingularities.Extend.freeFin r k i`: the free coordinates of `ℝ^r`.
* `CobordismSingularities.Extend.restPoint k i W u`: the rest, with the radial part squashed.
* `CobordismSingularities.Extend.bandValue`: the moved free coordinates.
* `CobordismSingularities.Extend.bandDomain`: where they are smooth.

## Main results

* `CobordismSingularities.Extend.restrictSeq_movedPoint`: the moved point by these maps.
* `CobordismSingularities.Extend.contDiffOn_bandValue`: smoothness.
-/

open HigherBord Set
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m l r : ℕ}

/-- A point of `ℝ^r` as one of `ℝ^∞`, with the parameter read in the chart. -/
def ambientPoint (u : Ambient r n l) : TotalInf n l := (extendZero r u.1, boxParam u)

/-- A point of a family is itself. -/
theorem ambientPoint_toAmbient (x : Total r n l) : ambientPoint x.toAmbient = x.toInf :=
  Prod.ext rfl (Prod.ext rfl ((ExtSimplex.chart l).symm_apply_apply x.2.2))

/-- Restricting undoes it. -/
theorem ambientPoint_restrictPoint {y : TotalInf n l} (h : ∀ c, r ≤ c → y.1 c = 0) :
    ambientPoint (restrictPoint r y) = y :=
  Prod.ext (extendZero_restrictSeq h) (boxParam_restrictPoint y)

/-- The coordinates of the point are smooth. -/
theorem contDiff_ambientPoint (c : ℕ) :
    ContDiff ℝ ∞ fun u : Ambient r n l => (ambientPoint u).1 c := by
  show ContDiff ℝ ∞ fun u : Ambient r n l => extendZero r u.1 c
  unfold extendZero
  split_ifs
  · exact (contDiff_apply ℝ ℝ _).comp contDiff_fst
  · exact contDiff_const

/-- The free coordinates at a cone point of codimension `i + 1` in `ℝ^r`. -/
def freeFin (r k i : ℕ) : (Fin r → ℝ) →L[ℝ] (Fin r → ℝ) := keepCoords r (range (linkCoord k i))

/-- The free part in `ℝ^r`. -/
theorem extendZero_freeFin {i : ℕ} (h : i ≤ k) (e : Fin r → ℝ) :
    extendZero r (freeFin r k i e) = freePart k i (extendZero r e) := by
  rw [freeFin, extendZero_keepCoords, freePart_eq_indicator h]

open scoped Classical in
/-- A point without its free coordinates, the radial coordinates from the codimension `i + 1` on
squashed within a sixteenth of `W`. -/
def restPoint (k i : ℕ) (W : ℝ) (u : Ambient r n l) : Ambient r n l :=
  (fun c => if (c : ℕ) ∈ range (linkCoord k i) then 0
    else if (c : ℕ) < k - i then squashCoord (W / 16) (u.1 c) else u.1 c, u.2)

/-- The rest is smooth. -/
theorem contDiff_restPoint {i : ℕ} {W : ℝ} (hW : 0 < W) :
    ContDiff ℝ ∞ (restPoint (r := r) (n := n) (l := l) k i W) := by
  refine (contDiff_pi.2 fun c => ?_).prodMk contDiff_snd
  split_ifs
  · exact contDiff_const
  · exact (contDiff_squashCoord (by linarith)).comp ((contDiff_apply ℝ ℝ c).comp contDiff_fst)
  · exact (contDiff_apply ℝ ℝ c).comp contDiff_fst

variable {X : SingularityShape n k} (i : Fin k)
  (R : ∀ x : (X.toStructured.bundle i.succ).Base, LinkRetraction X.toStructured i x)
  (W : ℝ) (τ A C : (Fin (l + 1) → ℝ) → ℝ)
  (G : Fin ((i : ℕ) + 1) → Fin m → (ℕ → ℝ) → TotalInf n l → ℕ → ℝ)
  (x : (X.toStructured.bundle i.succ).Base) (j : Fin ((i : ℕ) + 1)) (β : Fin m)

/-- The moved free coordinates `e` over the point `y`, the first `r` of them. -/
def bandValue (e : Fin r → ℝ) (y : TotalInf n l) : Fin r → ℝ :=
  let σ := τ y.2.2.1 * bandProfile (W / 4) (y.1 (radialCoord k i))
  restrictSeq r (isotopy k i (W / 8) (spreadWeight (A y.2.2.1) σ) (witnessAmount (C y.2.2.1) σ)
    (stepWeight σ) (extendZero r e) (retract X i R x j
      (G j β (extendZero r e) (squashPoint k i W (stratumPoint k i y)))))

variable {i R W τ A C G x j β}

/-- **The moved point by the moved free coordinates.** -/
theorem restrictSeq_movedPoint {y : TotalInf n l} (hy : ∀ c, r ≤ c → y.1 c = 0) :
    restrictSeq r (movedPoint X i R W τ A C G x j β y) =
      restrictSeq r y.1 - freeFin r k i (restrictSeq r y.1) +
        bandValue i R W τ A C G x j β (freeFin r k i (restrictSeq r y.1)) y := by
  have hf : extendZero r (freeFin r k i (restrictSeq r y.1)) = freePart k i y.1 := by
    rw [extendZero_freeFin i.isLt.le, extendZero_restrictSeq hy]
  funext c
  have hc : freeFin r k i (restrictSeq r y.1) c = freePart k i y.1 c := by
    rw [← hf, extendZero, dif_pos c.isLt]
  simp only [bandValue, hf, Pi.add_apply, Pi.sub_apply, hc]
  rfl

/-- The rest gives the same squashed point of the stratum and the same profile. -/
theorem squashPoint_restPoint (hW : 0 < W) (u : Ambient r n l) :
    squashPoint k i W (stratumPoint k i (ambientPoint (restPoint k i W u))) =
        squashPoint k i W (stratumPoint k i (ambientPoint u)) ∧
      bandProfile (W / 4) ((ambientPoint (restPoint k i W u)).1 (radialCoord k i)) =
        bandProfile (W / 4) ((ambientPoint u).1 (radialCoord k i)) := by
  classical
  have hi := i.isLt
  refine ⟨Prod.ext (funext fun c => ?_) rfl, ?_⟩
  · simp only [squashPoint, stratumPoint, ambientPoint, indicator_apply]
    by_cases hc : c ∈ stratumCoords k ((i : ℕ) + 1)
    swap
    · simp [hc]
    have hfree : c ∉ range (linkCoord k i) := fun h => ((mem_range_linkCoord hi).1 h).1 hc
    simp only [hc, if_true, extendZero]
    by_cases hr : c < r
    swap
    · simp [hr]
    simp only [hr, dif_pos, restPoint, hfree, if_false]
    split_ifs with h1 h2
    · exact squashCoord_squashCoord (by linarith) (by linarith) _
    · exact absurd (by omega : c < k - i) h2
    · rcases hc with hc | hc
      · exact absurd hc h1
      · omega
    · rfl
  · have hfree : radialCoord k i ∉ range (linkCoord k i) := fun h =>
      ((mem_range_linkCoord hi).1 h).2 rfl
    simp only [ambientPoint, extendZero]
    by_cases hr : radialCoord k i < r
    swap
    · simp [hr]
    simp only [hr, dif_pos, restPoint, hfree, if_false,
      show radialCoord k i < k - i by unfold radialCoord; omega, if_true]
    exact bandProfile_squashCoord (by linarith) (by linarith) (by linarith) _

/-- The moved free coordinates see only the rest. -/
theorem bandValue_restPoint (hW : 0 < W) (e : Fin r → ℝ) (u : Ambient r n l) :
    bandValue i R W τ A C G x j β e (ambientPoint (restPoint k i W u)) =
      bandValue i R W τ A C G x j β e (ambientPoint u) := by
  obtain ⟨h1, h2⟩ := squashPoint_restPoint (i := i) hW u
  have h3 : (ambientPoint (restPoint k i W u)).2 = (ambientPoint u).2 := rfl
  simp only [bandValue, h1, h2, h3]

/-- Outside the band nothing moves. -/
theorem bandValue_eq_self {y : TotalInf n l}
    (h : bandProfile (W / 4) (y.1 (radialCoord k i)) = 0) (e : Fin r → ℝ) :
    bandValue i R W τ A C G x j β e y = e := by
  simp only [bandValue, h, mul_zero, isotopy_time_zero]
  funext c
  exact dif_pos c.isLt

variable (i W) in
/-- The arguments of an approximation by maps of `N` coordinates. -/
def approxArg (N : ℕ) (q : (Fin r → ℝ) × Ambient r n l) : (Fin N → ℝ) × Ambient N n l :=
  (restrictSeq N (extendZero r q.1),
    restrictPoint N (squashPoint k i W (stratumPoint k i (ambientPoint q.2))))

/-- The arguments are smooth. -/
theorem contDiff_approxArg (hW : 0 < W) (N : ℕ) :
    ContDiff ℝ ∞ (approxArg (r := r) (n := n) (l := l) i W N) := by
  classical
  refine (contDiff_pi.2 fun c => ?_).prodMk ((contDiff_pi.2 fun c => ?_).prodMk
    (contDiff_boxParam.comp contDiff_snd))
  · show ContDiff ℝ ∞ fun q : (Fin r → ℝ) × Ambient r n l => extendZero r q.1 c
    unfold extendZero
    split_ifs
    · exact (contDiff_apply ℝ ℝ _).comp contDiff_fst
    · exact contDiff_const
  · show ContDiff ℝ ∞ fun q : (Fin r → ℝ) × Ambient r n l =>
      (squashPoint k i W (stratumPoint k i (ambientPoint q.2))).1 c
    simp only [squashPoint, stratumPoint, indicator_apply]
    have h := (contDiff_ambientPoint (r := r) (n := n) (l := l) c).comp
      (contDiff_snd (E := Fin r → ℝ))
    split_ifs
    · exact (contDiff_squashCoord hW).comp h
    · exact (contDiff_squashCoord hW).comp contDiff_const
    · exact h
    · exact contDiff_const

variable {N : ℕ} {O : Fin ((i : ℕ) + 1) → Set ((Fin N → ℝ) × Ambient N n l)}
  {F : Fin ((i : ℕ) + 1) → (Fin N → ℝ) × Ambient N n l → Fin N → ℝ}

variable (i R W x j) in
/-- Where the approximation is given and its value is in the domain of the retraction. -/
def bandDomain (O : Fin ((i : ℕ) + 1) → Set ((Fin N → ℝ) × Ambient N n l))
    (F : Fin ((i : ℕ) + 1) → (Fin N → ℝ) × Ambient N n l → Fin N → ℝ) :
    Set ((Fin r → ℝ) × Ambient r n l) :=
  {q | approxArg i W N q ∈ O j ∧ (restrictSeq (R x).N (extendMap N (F j) (extendZero r q.1)
    (squashPoint k i W (stratumPoint k i (ambientPoint q.2)))), 0) ∈ (R x).O j}

/-- The values of the approximation are smooth there. -/
theorem contDiffOn_extendMap (hW : 0 < W) (hF : ContDiffOn ℝ ∞ (F j) (O j)) (c : ℕ) :
    ContDiffOn ℝ ∞ (fun q : (Fin r → ℝ) × Ambient r n l => extendMap N (F j) (extendZero r q.1)
      (squashPoint k i W (stratumPoint k i (ambientPoint q.2))) c)
      (approxArg i W N ⁻¹' O j) := by
  unfold extendMap
  split_ifs with hc
  · exact ((contDiff_apply ℝ ℝ _).comp_contDiffOn hF).comp
      (contDiff_approxArg hW N).contDiffOn fun q hq => hq
  · refine ContDiff.contDiffOn ?_
    unfold extendZero
    split_ifs
    · exact (contDiff_apply ℝ ℝ _).comp contDiff_fst
    · exact contDiff_const

/-- The domain is open. -/
theorem isOpen_bandDomain (hW : 0 < W) (hO : IsOpen (O j)) (hF : ContDiffOn ℝ ∞ (F j) (O j)) :
    IsOpen (bandDomain (r := r) i R W x j O F) :=
  ContinuousOn.isOpen_inter_preimage
    (f := fun q : (Fin r → ℝ) × Ambient r n l => ((restrictSeq (R x).N (extendMap N (F j)
      (extendZero r q.1) (squashPoint k i W (stratumPoint k i (ambientPoint q.2))))),
        (0 : Fin 0 → ℝ)))
    ((continuousOn_pi.2 fun c : Fin (R x).N =>
      (contDiffOn_extendMap hW hF (c : ℕ)).continuousOn).prodMk continuousOn_const)
    (hO.preimage (contDiff_approxArg hW N).continuous) ((R x).isBandedRetraction.isOpen j)

/-- **The moved free coordinates are smooth.** -/
theorem contDiffOn_bandValue (hW : 0 < W) (hτ : ContDiff ℝ ∞ τ) (hA : ContDiff ℝ ∞ A)
    (hC : ContDiff ℝ ∞ C) (hF : ContDiffOn ℝ ∞ (F j) (O j))
    (heq : ∀ (a : ℕ → ℝ) (b : TotalInf n l), (restrictSeq N a, restrictPoint N b) ∈ O j →
      G j β a b = extendMap N (F j) a b) :
    ContDiffOn ℝ ∞ (fun q : (Fin r → ℝ) × Ambient r n l =>
      bandValue i R W τ A C G x j β q.1 (ambientPoint q.2)) (bandDomain i R W x j O F) := by
  let T := ((ℝ × ℝ) × ℝ) × (Fin r → ℝ) × (Fin (R x).N → ℝ)
  let H : T → Fin r → ℝ := fun z =>
    restrictSeq r (isotopy k i (W / 8) z.1.1.1 z.1.1.2 z.1.2 (extendZero r z.2.1)
      (extendZero (R x).N z.2.2))
  have hH : ContDiff ℝ ∞ H := contDiff_pi.2 fun c =>
    contDiff_isotopy _ (contDiff_fst.comp (contDiff_fst.comp contDiff_fst))
      (contDiff_snd.comp (contDiff_fst.comp contDiff_fst)) (contDiff_snd.comp contDiff_fst)
      (fun p => by
        unfold extendZero
        split_ifs
        · exact (contDiff_apply ℝ ℝ _).comp (contDiff_fst.comp contDiff_snd)
        · exact contDiff_const)
      (fun p => by
        unfold extendZero
        split_ifs
        · exact (contDiff_apply ℝ ℝ _).comp (contDiff_snd.comp contDiff_snd)
        · exact contDiff_const) c
  have hs : ContDiff ℝ ∞ fun q : (Fin r → ℝ) × Ambient r n l => (ambientPoint q.2).2.2.1 :=
    (contDiff_snd.comp contDiff_boxParam).comp contDiff_snd
  have hσ : ContDiff ℝ ∞ fun q : (Fin r → ℝ) × Ambient r n l =>
      τ (ambientPoint q.2).2.2.1 * bandProfile (W / 4) ((ambientPoint q.2).1 (radialCoord k i)) :=
    (hτ.comp hs).mul ((contDiff_bandProfile _).comp
      ((contDiff_ambientPoint _).comp contDiff_snd))
  have hst : ∀ a b : ℝ, ContDiff ℝ ∞ fun σ : ℝ => Real.smoothTransition (a * σ - b) :=
    fun a b => Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have ha : ContDiff ℝ ∞ fun q : (Fin r → ℝ) × Ambient r n l => spreadWeight
      (A (ambientPoint q.2).2.2.1)
      (τ (ambientPoint q.2).2.2.1 *
        bandProfile (W / 4) ((ambientPoint q.2).1 (radialCoord k i))) :=
    ((hA.comp hs).mul ((Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).comp
      hσ)).mul (contDiff_const.sub ((hst 5 4).comp hσ))
  have hc : ContDiff ℝ ∞ fun q : (Fin r → ℝ) × Ambient r n l => witnessAmount
      (C (ambientPoint q.2).2.2.1)
      (τ (ambientPoint q.2).2.2.1 *
        bandProfile (W / 4) ((ambientPoint q.2).1 (radialCoord k i))) :=
    ((hC.comp hs).mul ((hst 5 1).comp hσ)).mul (contDiff_const.sub ((hst 5 3).comp hσ))
  have hR : ContDiffOn ℝ ∞ (fun q : (Fin r → ℝ) × Ambient r n l => (R x).R j
      (restrictSeq (R x).N (extendMap N (F j) (extendZero r q.1)
        (squashPoint k i W (stratumPoint k i (ambientPoint q.2)))), 0))
      (bandDomain i R W x j O F) :=
    ((R x).isBandedRetraction.contDiffOn j).comp
      (((contDiffOn_pi.2 fun c : Fin (R x).N => contDiffOn_extendMap hW hF (c : ℕ)).mono
        fun q hq => hq.1).prodMk contDiffOn_const) fun q hq => hq.2
  have hall := hH.comp_contDiffOn (((ha.prodMk hc).prodMk ((hst 5 2).comp hσ)).contDiffOn.prodMk
    (contDiff_fst.contDiffOn.prodMk hR))
  refine hall.congr fun q hq => ?_
  simp only [bandValue, retract, H, Function.comp_apply,
    heq (extendZero r q.1) _ hq.1]
  rfl

/-- **On a deeper stratum the moved coordinates stay in its coordinates.** -/
theorem keepCoords_bandValue {m' : Fin (i : ℕ)} {e : Fin r → ℝ} {y : TotalInf n l}
    (he : keepCoords r (linkSlots k i m') e = e)
    (hmem : (restrictSeq (R x).N (G m'.succ β (extendZero r e)
      (squashPoint k i W (stratumPoint k i y))), 0) ∈ (R x).O m'.succ) :
    keepCoords r (linkSlots k i m') (bandValue i R W τ A C G x m'.succ β e y) =
      bandValue i R W τ A C G x m'.succ β e y := by
  classical
  funext c
  rw [keepCoords_apply]
  split_ifs with hc
  · rfl
  have hb : ∀ b, blockCoord k i b ≠ c := fun b hb =>
    hc (hb ▸ blockCoord_mem_linkSlots m'.isLt i.isLt b)
  have hu : ∀ u : ℕ → ℝ, extendZero r e = u → u c = 0 := fun u hu => by
    rw [← hu, ← he, extendZero_keepCoords, indicator_of_notMem hc]
  have hR : retract X i R x m'.succ (G m'.succ β (extendZero r e)
      (squashPoint k i W (stratumPoint k i y))) c = 0 := by
    rw [retract, ← (R x).proj_apply m' hmem]
    show extendZero _ (keepCoords _ _ _) (c : ℕ) = 0
    rw [extendZero_keepCoords, indicator_of_notMem hc]
  simp only [bandValue, restrictSeq, isotopy_of_forall_ne _ _ _ _ _ _ hb, hu _ rfl, hR]
  ring

end CobordismSingularities.Extend
