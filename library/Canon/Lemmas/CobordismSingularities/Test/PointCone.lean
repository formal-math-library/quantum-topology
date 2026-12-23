import Canon.CobordismSingularities.Bord
import Canon.CobordismProgram.FreeBoundary
import Canon.Lemmas.CobordismSingularities.Test.Collared
import Canon.Lemmas.CobordismSingularities.Test.Unlabel
import Canon.Lemmas.CobordismSingularities.Test.WallSlice

/-!
# The cone on a point

In length one, with one label in each codimension and the point with the frame of the end of the
half-interval as link, the product of a stratum of codimension one with the cone on the link is the
exact collar of that stratum.  So the cone and support conditions of a bordism with these
singularities say that its open stratum has an exact collar with boundary on the even positions,
and the stratum of codimension one is the wall of the open stratum.

## Main definitions

* `CobordismSingularities.Test.IsPointLink X`: every link is the point with this frame.
* `CobordismSingularities.Test.wallStratum`: the wall of the open stratum as a stratum of
  codimension one.

## Main results

* `CobordismSingularities.Test.mem_coneGraph_wallStratum_iff`: the cone is the collar.
* `CobordismSingularities.Test.cone_wallStratum`, `wallStratum_supported`: from free boundary.
* `CobordismSingularities.Test.eq_wallStratum_of_cone`, `isCollared_bulk`,
  `isInwardFramed_bulk`, `isWallSupported_bulk`: to free boundary.
-/

open CategoryTheory Bundle HigherBord CobordismProgram CobordismProgram.Fold

noncomputable section

namespace CobordismSingularities.Test

variable {n l : ℕ} {K : Fin (n + 1) → ℕ}

/-- Every link of the shape is the point at the origin with the frame of the end of the
half-interval. -/
structure IsPointLink (X : SingularityShape (n + 1) 1) : Prop where
  /-- The shape is a singularity datum. -/
  isLink : ∀ i x, X.IsLink i x
  /-- A triple of a link lies over the origin, its vector has no position, and its value is the
  vector in the frame. -/
  mem : ∀ x, ∀ z ∈ X.link 0 x 0, z.1.1.1 = 0 ∧ z.1.2.1 = 0 ∧
    (z.2.snd : EuclideanSpace ℝ (Fin (n + 1))) =
      ∑ i, z.1.2.2 i • halfIntervalFrame n i
  /-- Every vector in the directions of the cylinder occurs. -/
  exists_mem : ∀ x (u : Fin (n + 1) → ℝ), ∃ z ∈ X.link 0 x 0, z.1.2.2 = u

/-- The wall of a graph as a stratum of codimension one. -/
def wallStratum (L : Type) (H : Set (FrGraph n (n + 1) l)) : Set (StratumGraph (n + 1) 1 L l) :=
  labelledWallGraph (WithDiscreteTopology L) H

/-- The value of the point at the vector of a radial component and a frame of the stratum is the
frame of the stratum followed by the radial component. -/
theorem sum_linkDirection (b : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ∑ i, linkDirection (n + 1) 0 b v i • halfIntervalFrame n i =
      WithLp.toLp 2 (Fin.snoc v.ofLp b) := by
  refine PiLp.ext fun j => ?_
  have h : ∀ i, halfIntervalFrame n i j = if j = (finRotate (n + 1)).symm i then 1 else 0 := by
    intro i
    rw [halfIntervalFrame, OrthonormalBasis.reindex_apply, EuclideanSpace.basisFun_apply,
      PiLp.single_apply]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, h, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (finRotate (n + 1) j) (fun i _ hi => if_neg fun h => hi ?_) (by simp),
    if_pos (by simp)]
  · rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
    · have he : finRotate (n + 1) i.castSucc = i.succ := by simp
      rw [he, linkDirection, dif_pos (by simp)]
      simp
    · rw [finRotate_last, linkDirection, dif_neg (by simp), if_pos (by simp), Fin.snoc_last]
  · rw [h, Equiv.apply_symm_apply]

/-- The inclusion of the coordinates of a link moves the origin to the origin. -/
theorem linkEmb_zero (k i : ℕ) : linkEmb k i 0 = 0 := by
  funext p
  classical
  simp [linkEmb, Function.extend_def]

/-- A wall triple of an inward framed graph has no first component. -/
theorem wall_fst_zero {H : Set (FrGraph n (n + 1) l)} (hin : GraphInf.IsInwardFramed H)
    {L : Type} {w : StratumGraph (n + 1) 1 L l} (hw : w ∈ wallStratum L H) : w.1.2.1 0 = 0 := by
  have h := hin _ hw.2 hw.1
  simp only [GraphInf.lastCoord, padValue] at h
  exact sign_eq_zero_iff.1 (h.symm.trans (by simp))

/-- Dropping the last coordinate of the value and the first of point and vector. -/
theorem wallTriple_eq {z : FrGraph n (n + 1) l} {a b : ℝ} {y : TotalInf (n + 1) l}
    {u : (ℕ → ℝ) × (Fin (n + 1) → ℝ)} {v : EuclideanSpace ℝ (Fin n)} (hy : y.1 0 = 0)
    (hu : u.1 0 = 0) (h1 : z.1.1 = (Pi.single 0 a + y.1, y.2))
    (h2 : z.1.2 = (Pi.single 0 b + u.1, u.2))
    (h3 : frameCoord z = WithLp.toLp 2 (Fin.snoc v.ofLp b)) :
    wallTriple z = ((y, u), TotalSpace.mk' _ PUnit.unit (padValue v)) := by
  have ht : z.1.1.2 = y.2 := by rw [h1]
  have hu2 : z.1.2.2 = u.2 := by rw [h2]
  refine Prod.ext (Prod.ext (Prod.ext ?_ ht) (Prod.ext ?_ hu2))
    (congrArg (TotalSpace.mk' _ PUnit.unit) (PiLp.ext fun j => ?_))
  · show Function.update z.1.1.1 0 0 = y.1
    rw [h1]
    funext p
    rcases eq_or_ne p 0 with rfl | hp <;> simp [*]
  · show Function.update z.1.2.1 0 0 = u.1
    rw [h2]
    funext p
    rcases eq_or_ne p 0 with rfl | hp <;> simp [*]
  · rw [h3]
    rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
    · simp [padValue, (Fin.castSucc_lt_last i).ne]
    · simp [padValue]

variable {X : SingularityShape (n + 1) 1}

/-- **The cone on the point over the wall is the collar.** -/
theorem mem_coneGraph_wallStratum_iff (hX : IsPointLink X) [Unique (X.Label (0 : Fin 1).succ)]
    [Subsingleton (X.Label 0)]
    {H : Set (FrGraph n (n + 1) l)} (hin : GraphInf.IsInwardFramed H)
    (z : X.Graph ((0 : Fin 1).castLE (Nat.succ_le_succ (Nat.zero_le 1))) l) :
    z ∈ X.coneGraph 0 0 (wallStratum _ H) ↔
      0 ≤ z.1.1.1 0 ∧ z.1.2.1 0 = frameCoord (unlabel z) (Fin.last n) ∧
        wallTriple (unlabel z) ∈ H := by
  constructor
  · rintro ⟨zS, hS, zE, hE, a, b, ha, h1, h2, h3, h4⟩
    obtain ⟨hx, hvx, hval⟩ := hX.mem _ _ hE
    rw [hx, linkEmb_zero, add_zero] at h1
    rw [hvx, linkEmb_zero, add_zero] at h2
    have hval' : frameCoord (unlabel z) = WithLp.toLp 2 (Fin.snoc
        (zS.2.snd : EuclideanSpace ℝ (Fin n)).ofLp b) := by
      rw [← sum_linkDirection]
      refine (congrArg (fun y : TotalSpace (EuclideanSpace ℝ (Fin (n + 1)))
        (Bundle.Trivial (WithDiscreteTopology (X.Label _)) (EuclideanSpace ℝ (Fin (n + 1)))) =>
          (y.snd : EuclideanSpace ℝ (Fin (n + 1)))) h4).trans (hval.trans ?_)
      exact Finset.sum_congr rfl fun i _ => by rw [h3]; rfl
    have hb : z.1.2.1 0 = b := by
      rw [congrArg Prod.fst h2]
      show (Pi.single (radialCoord 1 0) b + zS.1.2.1 : ℕ → ℝ) 0 = b
      simp [radialCoord, wall_fst_zero hin hS]
    refine ⟨?_, ?_, ?_⟩
    · rw [congrArg Prod.fst h1]
      show 0 ≤ (Pi.single (radialCoord 1 0) a + zS.1.1.1 : ℕ → ℝ) 0
      simpa [radialCoord, hS.1] using ha
    · rw [hb, hval']
      simp
    · rw [wallTriple_eq (y := zS.1.1) (u := zS.1.2) hS.1 (wall_fst_zero hin hS) h1 h2 hval']
      exact hS.2
  · rintro ⟨ha, hb, hH⟩
    let v : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 (Fin.init (frameCoord (unlabel z)).ofLp)
    have hval : frameCoord (unlabel z) = WithLp.toLp 2 (Fin.snoc v.ofLp (z.1.2.1 0)) := by
      rw [hb]
      exact (congrArg (WithLp.toLp 2) (Fin.snoc_init_self _)).symm
    have h1 : z.1.1 = (Pi.single 0 (z.1.1.1 0) + Function.update z.1.1.1 0 0, z.1.1.2) := by
      refine Prod.ext (funext fun p => ?_) rfl
      rcases eq_or_ne p 0 with rfl | hp
      · simp
      · simp [hp]
    have h2 : z.1.2 = (Pi.single 0 (z.1.2.1 0) + Function.update z.1.2.1 0 0, z.1.2.2) := by
      refine Prod.ext (funext fun p => ?_) rfl
      rcases eq_or_ne p 0 with rfl | hp
      · simp
      · simp [hp]
    rw [wallTriple_eq (z := unlabel z) (y := (Function.update z.1.1.1 0 0, z.1.1.2))
      (u := (Function.update z.1.2.1 0 0, z.1.2.2)) (by simp) (by simp) h1 h2 hval] at hH
    let zS : StratumGraph (n + 1) 1 (X.Label (0 : Fin 1).succ) l :=
      (((Function.update z.1.1.1 0 0, z.1.1.2), (Function.update z.1.2.1 0 0, z.1.2.2)),
        TotalSpace.mk' _ (WithTopology.toTopology ⊥ default) v)
    have hS : zS ∈ wallStratum _ H := ⟨Function.update_self (0 : ℕ) 0 z.1.1.1, hH⟩
    obtain ⟨zE, hE, hu⟩ :=
      hX.exists_mem zS.2.proj.ofTopology (linkDirection (n + 1) 0 (z.1.2.1 0) v)
    obtain ⟨hx, hvx, he⟩ := hX.mem _ _ hE
    refine ⟨zS, hS, zE, hE, z.1.1.1 0, z.1.2.1 0, ha, ?_, ?_, hu, ?_⟩
    · rw [hx, linkEmb_zero, add_zero]
      exact h1
    · rw [hvx, linkEmb_zero, add_zero]
      exact h2
    · refine TotalSpace.ext ?_ ?_
      · exact congrArg (WithTopology.toTopology ⊥) (Subsingleton.elim (α := X.Label 0) _ _)
      · refine heq_of_eq ?_
        show frameCoord (unlabel z) = _
        rw [hval, ← sum_linkDirection]
        refine (he.trans ?_).symm
        exact Finset.sum_congr rfl fun i _ => by rw [hu]

variable {I : ∀ d : Fin (n + 1), IntSimplex (K d) l}

/-- A collared, inward framed graph over the boxes satisfies the cone condition with its wall. -/
theorem cone_wallStratum (hX : IsPointLink X) [Unique (X.Label (0 : Fin 1).succ)]
    [Subsingleton (X.Label 0)] {H : Set (FrGraph n (n + 1) l)}
    (hbox : ∀ z ∈ H, z.1.1.2 ∈ boxFamily I) (hin : GraphInf.IsInwardFramed H)
    (hcol : IsCollared I H) :
    ∃ ε : (Fin (n + 1) → ℝ) × ExtSimplex l → ℝ, ContinuousOn ε (boxFamily I) ∧
      (∀ q ∈ boxFamily I, 0 < ε q) ∧
      ∀ z : X.Graph ((0 : Fin 1).castLE (Nat.succ_le_succ (Nat.zero_le 1))) l,
        z.1.1.1 0 < ε z.1.1.2 →
          (unlabel z ∈ H ↔ z ∈ X.coneGraph 0 0 (wallStratum _ H)) := by
  obtain ⟨ε, hε, hpos, h⟩ := hcol
  refine ⟨ε, hε, hpos, fun z hz => ?_⟩
  rw [mem_coneGraph_wallStratum_iff hX hin]
  exact ⟨fun hH => (h _ (hbox _ hH) hz).1 hH, fun hc => (h (unlabel z)
    (hbox (wallTriple (unlabel z)) hc.2.2 :) hz).2 hc⟩

/-- The wall of a graph supported on the even positions has its coordinates among those of the
stratum of codimension one. -/
theorem wallStratum_supported {L : Type} {H : Set (FrGraph n (n + 1) l)}
    (hin : GraphInf.IsInwardFramed H) (hs : IsWallSupported H)
    {w : StratumGraph (n + 1) 1 L l} (hw : w ∈ wallStratum L H) (p : ℕ)
    (hp : p ∉ stratumCoords 1 1) : w.1.1.1 p = 0 ∧ w.1.2.1 p = 0 := by
  rcases Nat.eq_zero_or_pos p with rfl | h0
  · exact ⟨hw.1, wall_fst_zero hin hw⟩
  · have hodd : p % 2 = 1 := by
      simp only [stratumCoords, Set.mem_ofPred_eq, not_or, not_and] at hp
      have h := hp.2 h0
      simp only [pow_one] at h
      omega
    obtain ⟨h1, h2⟩ := hs _ hw.2 hw.1 p hodd
    exact ⟨h1, h2 (wall_fst_zero hin hw)⟩

section Back

variable (hX : IsPointLink X) {G₀ : Set (X.Graph 0 l)}
  {G₁ : Set (X.Graph (0 : Fin 1).succ l)}
  (hsupp : ∀ w ∈ G₁, ∀ p ∉ stratumCoords 1 1, w.1.1.1 p = 0 ∧ w.1.2.1 p = 0)
  {ε : (Fin (n + 1) → ℝ) × ExtSimplex l → ℝ}
  (hpos : ∀ q ∈ boxFamily I, 0 < ε q)
  (hbox₁ : ∀ w ∈ G₁, w.1.1.2 ∈ boxFamily I) (hbox₀ : ∀ z ∈ G₀, z.1.1.2 ∈ boxFamily I)
  (hcone : ∀ z : X.Graph 0 l, z.1.1.1 0 < ε z.1.1.2 → (z ∈ G₀ ↔ z ∈ X.coneGraph 0 0 G₁))

include hX hsupp hpos hbox₀ hcone in
/-- The open stratum is inward framed along the hyperplane. -/
theorem isInwardFramed_bulk : GraphInf.IsInwardFramed (unlabel '' G₀) := by
  rintro _ ⟨z, hz, rfl⟩ h0
  have h0' : z.1.1.1 0 = 0 := h0
  obtain ⟨zS, hS, zE, hE, a, b, -, h1, h2, h3, h4⟩ :=
    (hcone z (h0'.symm ▸ hpos _ (hbox₀ z hz))).1 hz
  obtain ⟨-, hvx, hval⟩ := hX.mem _ _ hE
  rw [hvx, linkEmb_zero, add_zero] at h2
  have hzero : (0 : ℕ) ∉ stratumCoords 1 1 := by simp [stratumCoords]
  show SignType.sign (GraphInf.lastCoord (unlabel z)) = SignType.sign (z.1.2.1 0)
  refine congrArg SignType.sign ?_
  rw [congrArg Prod.fst h2]
  show (z.2.snd : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n) =
    (Pi.single (radialCoord 1 0) b + zS.1.2.1 : ℕ → ℝ) 0
  rw [show (z.2.snd : EuclideanSpace ℝ (Fin (n + 1))) = zE.2.snd from congrArg
    (fun y : TotalSpace (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial (WithDiscreteTopology (X.Label _)) (EuclideanSpace ℝ (Fin (n + 1)))) =>
        (y.snd : EuclideanSpace ℝ (Fin (n + 1)))) h4, hval, h3]
  refine (congrArg (fun y : EuclideanSpace ℝ (Fin (n + 1)) => y (Fin.last n))
    (sum_linkDirection b zS.2.snd)).trans ?_
  simp [radialCoord, (hsupp zS hS 0 hzero).2]

include hX hsupp hpos hbox₁ hbox₀ hcone in
/-- **The stratum of codimension one is the wall of the open one.** -/
theorem eq_wallStratum_of_cone [Subsingleton (X.Label (0 : Fin 1).succ)]
    [Unique (X.Label 0)] :
    G₁ = wallStratum _ (unlabel '' G₀) := by
  have hzero : (0 : ℕ) ∉ stratumCoords 1 1 := by simp [stratumCoords]
  ext w
  constructor
  · intro hw
    obtain ⟨hx0, hv0⟩ := hsupp w hw 0 hzero
    let z : X.Graph 0 l := (w.1, TotalSpace.mk' _ (WithTopology.toTopology ⊥ default)
      (padValue w.2.snd))
    obtain ⟨zE, hE, hu⟩ := hX.exists_mem w.2.proj.ofTopology (linkDirection (n + 1) 0 0 w.2.snd)
    obtain ⟨hx, hvx, he⟩ := hX.mem _ _ hE
    have hz : z ∈ X.coneGraph 0 0 G₁ := by
      refine ⟨w, hw, zE, hE, 0, 0, le_rfl, ?_, ?_, hu, ?_⟩
      · rw [hx, linkEmb_zero, Pi.single_zero, zero_add, zero_add]
      · rw [hvx, linkEmb_zero, Pi.single_zero, zero_add, zero_add]
      · refine TotalSpace.ext ?_ ?_
        · exact congrArg (WithTopology.toTopology ⊥) (Subsingleton.elim (α := X.Label 0) _ _)
        · refine heq_of_eq (Eq.symm (he.trans ?_))
          rw [hu]
          exact sum_linkDirection 0 w.2.snd
    exact ⟨hx0, z, (hcone z (hx0.symm ▸ hpos _ (hbox₁ w hw))).2 hz, rfl⟩
  · rintro ⟨hx0, z, hz, hzw⟩
    have h11 : z.1 = w.1 := congrArg Prod.fst hzw
    have hz0 : z.1.1.1 0 = 0 := by rw [h11]; exact hx0
    obtain ⟨zS, hS, zE, hE, a, b, -, h1, h2, h3, h4⟩ :=
      (hcone z (hz0.symm ▸ hpos _ (hbox₀ z hz))).1 hz
    obtain ⟨hx, hvx, hval⟩ := hX.mem _ _ hE
    rw [hx, linkEmb_zero, add_zero] at h1
    rw [hvx, linkEmb_zero, add_zero] at h2
    have hv : padValue (w.2.snd : EuclideanSpace ℝ (Fin n)) = WithLp.toLp 2 (Fin.snoc
        (zS.2.snd : EuclideanSpace ℝ (Fin n)).ofLp b) := by
      rw [← sum_linkDirection]
      refine ((congrArg (fun y : FrGraph n (n + 1) l => frameCoord y) hzw).symm.trans
        ((congrArg (fun y : TotalSpace (EuclideanSpace ℝ (Fin (n + 1)))
          (Bundle.Trivial (WithDiscreteTopology (X.Label _)) (EuclideanSpace ℝ (Fin (n + 1)))) =>
            (y.snd : EuclideanSpace ℝ (Fin (n + 1)))) h4).trans (hval.trans ?_)))
      exact Finset.sum_congr rfl fun i _ => by rw [h3]; rfl
    have hb : b = 0 := by
      have := congrArg (fun y : EuclideanSpace ℝ (Fin (n + 1)) => y (Fin.last n)) hv
      simpa [padValue] using this.symm
    have hval' : (w.2.snd : EuclideanSpace ℝ (Fin n)) = zS.2.snd := PiLp.ext fun i => by
      have := congrArg (fun y : EuclideanSpace ℝ (Fin (n + 1)) => y i.castSucc) hv
      simpa [padValue] using this
    have ha : a = 0 := by
      have := congrFun (congrArg Prod.fst h1) 0
      simp [radialCoord, (hsupp zS hS 0 hzero).1, hz0] at this
      linarith
    subst ha hb
    simp only [Pi.single_zero, zero_add] at h1 h2
    have : w = zS := Prod.ext (h11.symm.trans (Prod.ext h1 h2))
      (TotalSpace.ext (congrArg (WithTopology.toTopology ⊥)
        (Subsingleton.elim (α := X.Label (0 : Fin 1).succ) _ _)) (heq_of_eq hval'))
    exact this ▸ hS

include hX hsupp hpos hbox₁ hbox₀ hcone in
/-- The open stratum has an exact collar. -/
theorem isCollared_bulk (hε : ContinuousOn ε (boxFamily I))
    [Unique (X.Label (0 : Fin 1).succ)] [Unique (X.Label 0)] :
    IsCollared I (unlabel '' G₀) := by
  refine ⟨ε, hε, hpos, fun z hz hlt => ?_⟩
  have hin := isInwardFramed_bulk hX hsupp hpos hbox₀ hcone
  let z' : X.Graph 0 l := (z.1, TotalSpace.mk' _ (WithTopology.toTopology ⊥ default) (frameCoord z))
  have hc : z' ∈ G₀ ↔ 0 ≤ z.1.1.1 0 ∧ z.1.2.1 0 = frameCoord z (Fin.last n) ∧
      wallTriple z ∈ unlabel '' G₀ := by
    have h := hcone z' hlt
    rw [eq_wallStratum_of_cone hX hsupp hpos hbox₁ hbox₀ hcone] at h
    exact h.trans (mem_coneGraph_wallStratum_iff hX hin z')
  constructor
  · rintro ⟨y, hy, rfl⟩
    have : y = z' := Prod.ext rfl (TotalSpace.ext
      (congrArg (WithTopology.toTopology ⊥) (Subsingleton.elim (α := X.Label 0) _ _))
        (heq_of_eq rfl))
    exact hc.1 (this ▸ hy)
  · exact fun h => ⟨z', hc.2 h, rfl⟩

include hX hsupp hpos hbox₁ hbox₀ hcone in
/-- The boundary of the open stratum is supported on the even positions. -/
theorem isWallSupported_bulk [Unique (X.Label (0 : Fin 1).succ)] [Unique (X.Label 0)] :
    IsWallSupported (unlabel '' G₀) := by
  have hin := isInwardFramed_bulk hX hsupp hpos hbox₀ hcone
  have h₁ := eq_wallStratum_of_cone hX hsupp hpos hbox₁ hbox₀ hcone
  rintro _ ⟨z, hz, rfl⟩ h0 i hi
  have h0' : z.1.1.1 0 = 0 := h0
  have hodd : i ∉ stratumCoords 1 1 := by
    simp only [stratumCoords, Set.mem_ofPred_eq, pow_one]
    omega
  obtain ⟨-, hb, hw⟩ :=
    (mem_coneGraph_wallStratum_iff hX hin z).1
      (h₁ ▸ (hcone z (h0'.symm ▸ hpos _ (hbox₀ z hz))).1 hz)
  let w : X.Graph (0 : Fin 1).succ l := ((wallTriple (unlabel z)).1,
    TotalSpace.mk' _ (WithTopology.toTopology ⊥ default)
      (WithLp.toLp 2 (Fin.init (frameCoord (unlabel z)).ofLp) :
      EuclideanSpace ℝ (Fin n)))
  have hwm : w ∈ G₁ := by
    rw [h₁]
    refine ⟨show Function.update z.1.1.1 0 (0 : ℝ) 0 = 0 by simp, ?_⟩
    have hv : padValue (w.2.snd : EuclideanSpace ℝ (Fin n)) = frameCoord (unlabel z) -
        EuclideanSpace.single (Fin.last n) (frameCoord (unlabel z) (Fin.last n)) :=
      PiLp.ext fun j => by
        rcases Fin.eq_castSucc_or_eq_last j with ⟨k, rfl⟩ | rfl
        · simp [padValue, w, Fin.init]
        · simp [padValue, w]
    rw [hv]
    exact hw
  obtain ⟨h1, h2⟩ := hsupp w hwm i hodd
  have hi0 : i ≠ 0 := by omega
  constructor
  · simpa [w, wallTriple, unlabel, hi0] using h1
  · intro _
    simpa [w, wallTriple, unlabel, hi0] using h2

end Back

end CobordismSingularities.Test
