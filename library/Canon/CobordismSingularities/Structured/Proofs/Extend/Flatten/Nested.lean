import Canon.CobordismSingularities.Collar.Proofs.Coords
import Canon.CobordismSingularities.Structured.Proofs.Extend.Flatten.Collars

/-!
# The nestings after a step of flattening

The pushes commute with the products inside the links, so every nesting of the new walls is one
of the old walls read at pushed vectors; where the pushed coordinate is that of one of the two
walls, its bound grows by the depth.  The correction plays no part, as the identifications do not
depend on the values.

## Main definitions

* `CobordismSingularities.Extend.IsNestedUpTo`: nestings with two bounds.

## Main results

* `CobordismSingularities.Extend.isNestedUpTo_deep_deep`: two deeper walls.
* `CobordismSingularities.Extend.exists_isNestedUpTo_deep_pushed`,
  `exists_isNestedUpTo_pushed_shallow`: one of the walls is that of the pushed coordinate.
* `CobordismSingularities.Extend.exists_isNestedUpTo_deep_shallow`,
  `exists_isNestedUpTo_shallow_shallow`: the other cases.
-/

open Bundle Function HigherBord Set

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m l : ℕ}

/-- The identifications agree with those inside the links where the radial coordinate of the
deeper codimension is less than `ε` and that of the other one less than `ε'`. -/
def IsNestedUpTo (X : StructuredShape n k) (i : Fin k) (i' : Fin (i : ℕ))
    (j : Fin ((i' : ℕ) + 1)) (ε ε' : (Fin n → ℝ) × ExtSimplex l → ℝ)
    (G : Set (X.Graph i.succ l)) (Wij Wii' Wi'j : Set (WallGraph n l)) : Prop :=
  ∀ zS ∈ G, ∀ eS ∈ X.link i i'.succ, ∀ y e' q q' : PointVector, ∀ a a' b b' : ℝ,
    0 ≤ a → a < ε zS.1.1.2 → 0 ≤ a' → a' < ε' zS.1.1.2 → eS.1.2 = (b, zS.2) →
    ((zS.1, eS.1.1), y) ∈ Wii' →
    ((((Pi.single (radialCoord k i) a + y.1, zS.1.1.2),
      (Pi.single (radialCoord k i) b + y.2, zS.1.2.2)), e'), q) ∈ Wi'j →
    (((zS.2.proj, eS.1.1), e'), q') ∈ X.linkWall i i' j →
    ((zS.1, (Pi.single (radialCoord i i') a' + q'.1, Pi.single (radialCoord i i') b' + q'.2)),
      (Pi.single (radialCoord k i') a' + q.1 - Pi.single (radialCoord k i) a,
        Pi.single (radialCoord k i') b' + q.2 - Pi.single (radialCoord k i) b)) ∈ Wij

/-- Nestings hold up to smaller bounds. -/
theorem IsNestedUpTo.mono {X : StructuredShape n k} {i : Fin k} {i' : Fin (i : ℕ)}
    {j : Fin ((i' : ℕ) + 1)} {ε ε' δ δ' : (Fin n → ℝ) × ExtSimplex l → ℝ}
    {G : Set (X.Graph i.succ l)} {Wij Wii' Wi'j : Set (WallGraph n l)}
    (h : IsNestedUpTo X i i' j ε ε' G Wij Wii' Wi'j) (h1 : ∀ zS ∈ G, δ zS.1.1.2 ≤ ε zS.1.1.2)
    (h2 : ∀ zS ∈ G, δ' zS.1.1.2 ≤ ε' zS.1.1.2) : IsNestedUpTo X i i' j δ δ' G Wij Wii' Wi'j :=
  fun zS hS eS heS y e' q q' a a' b b' ha ha1 ha' ha'1 =>
    h zS hS eS heS y e' q q' a a' b b' ha (ha1.trans_le (h1 zS hS)) ha'
      (ha'1.trans_le (h2 zS hS))

/-- The push leaves a part along another coordinate. -/
theorem pushPair_single_add {c r : ℕ} (hr : c ≠ r) (W δ a b : ℝ) (x : PointVector) :
    pushPair c W δ (Pi.single r a + x.1, Pi.single r b + x.2) =
      (Pi.single r a + (pushPair c W δ x).1, Pi.single r b + (pushPair c W δ x).2) := by
  refine Prod.ext (funext fun q => ?_) (funext fun q => ?_) <;>
    rcases eq_or_ne q c with rfl | hq <;>
    simp [pushPair, *]

/-- The push of a part along its coordinate. -/
theorem pushPair_single_self {c : ℕ} {W δ a : ℝ} (hW : 0 < W) (ha : a ≤ 3 * W) (b : ℝ)
    {x : PointVector} (h1 : x.1 c = 0) (h2 : x.2 c = 0) :
    pushPair c W δ (Pi.single c a + x.1, Pi.single c b + x.2) =
      (Pi.single c (push W δ a) + x.1, Pi.single c b + x.2) := by
  refine Prod.ext (funext fun q => ?_) (funext fun q => ?_) <;>
    rcases eq_or_ne q c with rfl | hq <;>
    simp [pushPair, pushRate_of_le hW ha, *]

/-- The push leaves the parts added and taken away along other coordinates. -/
theorem pushPair_single_add_sub {c r r' : ℕ} (hr : c ≠ r) (hr' : c ≠ r') (W δ a a' b b' : ℝ)
    (x : PointVector) :
    pushPair c W δ (Pi.single r' a' + x.1 - Pi.single r a, Pi.single r' b' + x.2 - Pi.single r b) =
      (Pi.single r' a' + (pushPair c W δ x).1 - Pi.single r a,
        Pi.single r' b' + (pushPair c W δ x).2 - Pi.single r b) := by
  refine Prod.ext (funext fun q => ?_) (funext fun q => ?_) <;>
    rcases eq_or_ne q c with rfl | hq <;>
    simp [pushPair, *]

/-- Pushing a moved point and vector of a wall of another coordinate. -/
theorem movePush_single_add {c r : ℕ} (hr : c ≠ r) (W : ℝ) (d : ExtSimplex l → ℝ)
    (x : PointVector) (t : (Fin n → ℝ) × ExtSimplex l) (v : Fin n → ℝ) (a b : ℝ) :
    movePush c W d ((Pi.single r a + x.1, t), (Pi.single r b + x.2, v)) =
      ((Pi.single r a + (pushPair c W (d t.2) x).1, t),
        (Pi.single r b + (pushPair c W (d t.2) x).2, v)) := by
  rw [movePush_eq]
  dsimp only
  rw [pushPair_single_add hr]

/-- The push at a corner deeper than the pushed coordinate is that of the shorter link. -/
theorem pushPair_cornerPoint_deep {i i' c : ℕ} (h : i' < i) {eS e : PointVector}
    (h1 : eS.1 (linkCoord i i' c) = 0) (h2 : eS.2 (linkCoord i i' c) = 0) (W δ a b : ℝ) :
    pushPair (linkCoord i i' c) W δ (cornerPoint i i' a b eS e) =
        cornerPoint i i' a b eS (pushPair c W δ e) ∧
      (cornerPoint i i' a b eS e).1 (linkCoord i i' c) = e.1 c ∧
      (cornerPoint i i' a b eS e).2 (linkCoord i i' c) = e.2 c := by
  have hne := linkCoord_ne_radialCoord h c
  have ha : (cornerPoint i i' a b eS e).1 (linkCoord i i' c) = e.1 c ∧
      (cornerPoint i i' a b eS e).2 (linkCoord i i' c) = e.2 c := by
    simp [cornerPoint, productPoint, hne, h1, h2, linkEmb_apply_linkCoord h.le]
  refine ⟨?_, ha⟩
  refine Prod.ext (funext fun q => ?_) (funext fun q => ?_) <;>
    rcases eq_or_ne q (linkCoord i i' c) with rfl | hq
  · simp only [pushPair, update_self, ha.1]
    simp [cornerPoint, productPoint, hne, h1, linkEmb_apply_linkCoord h.le]
  · simp only [pushPair, update_of_ne hq]
    simp [cornerPoint, productPoint, linkEmb_update h.le, update_of_ne hq]
  · simp only [pushPair, update_self, ha.1, ha.2]
    simp [cornerPoint, productPoint, hne, h2, linkEmb_apply_linkCoord h.le]
  · simp only [pushPair, update_of_ne hq]
    simp [cornerPoint, productPoint, linkEmb_update h.le, update_of_ne hq]

/-- The push at a corner shallower than the pushed coordinate is that of the deeper stratum. -/
theorem pushPair_cornerPoint_shallow {i i' r : ℕ} (h1 : r ≠ radialCoord i i')
    (h2 : ∀ c, linkCoord i i' c ≠ r) (W δ a b : ℝ) (eS e : PointVector) :
    pushPair r W δ (cornerPoint i i' a b eS e) =
        cornerPoint i i' a b (pushPair r W δ eS) e ∧
      (cornerPoint i i' a b eS e).1 r = eS.1 r ∧ (cornerPoint i i' a b eS e).2 r = eS.2 r := by
  refine ⟨?_, by simp [cornerPoint, productPoint, h1, linkEmb_eq_zero h2]⟩
  refine Prod.ext (funext fun q => ?_) (funext fun q => ?_) <;>
    rcases eq_or_ne q r with rfl | hq <;>
    simp [pushPair, cornerPoint, productPoint, linkEmb_eq_zero h2, *]

variable {K : Fin n → ℕ} {X : SingularityShape n k} {p : X.toStructured.Tuple m K l}
  {i₀ i : Fin k} {A W : ℝ} {d : ExtSimplex l → ℝ}

/-- **The old nesting at a corner**, read in the identifications. -/
theorem nested_wall (hX : ∀ i x, X.IsLink i x) {i' : Fin (i : ℕ)} {j : Fin ((i' : ℕ) + 1)}
    {β : Fin m} {ε : (Fin n → ℝ) × ExtSimplex l → ℝ}
    (hreg : IsRegularLink X.toStructured i i'.succ)
    (hcol : X.toStructured.IsCollared i i'.succ (fun _ => A) (p.strata i.succ β)
      (p.strata (i'.succ.castLE (Nat.succ_le_succ i.isLt.le)) β) (p.walls i i'.succ β))
    (hn : IsNestedWithin p i i' j β A ε) {zS : X.toStructured.Graph i.succ l}
    (hS : zS ∈ p.strata i.succ β) {e e' : PointVector}
    (hy : (zS.1, e) ∈ wallSource p i i'.succ β) {a a' b b' : ℝ}
    (he' : ((((Pi.single (radialCoord k i) a + (wallFun p i i'.succ β (zS.1, e)).1, zS.1.1.2),
      (Pi.single (radialCoord k i) b + (wallFun p i i'.succ β (zS.1, e)).2, zS.1.2.2)), e')) ∈
        wallSource p (i'.castLE i.isLt.le) j β)
    (ha : 0 ≤ a) (ha1 : a < A) (ha' : 0 ≤ a') (ha'1 : a' < ε zS.1.1.2) :
    ((zS.1, cornerPoint i i' a' b' e e'),
      (Pi.single (radialCoord k i') a' + (wallFun p (i'.castLE i.isLt.le) j β
          (((Pi.single (radialCoord k i) a + (wallFun p i i'.succ β (zS.1, e)).1, zS.1.1.2),
            (Pi.single (radialCoord k i) b + (wallFun p i i'.succ β (zS.1, e)).2, zS.1.2.2)),
              e')).1 - Pi.single (radialCoord k i) a,
        Pi.single (radialCoord k i') b' + (wallFun p (i'.castLE i.isLt.le) j β
          (((Pi.single (radialCoord k i) a + (wallFun p i i'.succ β (zS.1, e)).1, zS.1.1.2),
            (Pi.single (radialCoord k i) b + (wallFun p i i'.succ β (zS.1, e)).2, zS.1.2.2)),
              e')).2 - Pi.single (radialCoord k i) b)) ∈
      p.walls i (j.castLE (Nat.succ_le_succ i'.isLt.le)) β := by
  obtain ⟨zq, hzq, hq1, zE, hE, hxe⟩ := mem_wallSource_iff.1 hy
  obtain rfl : zq = zS := eq_of_fst_eq (p.2.1 _) β hzq hS hq1
  obtain ⟨hx, he⟩ := Prod.ext_iff.1 hxe
  dsimp only at hx he
  obtain ⟨v, hv⟩ := hreg.full zE hE b zq.2 hx.symm
  rw [he] at hv
  have hmem : (bandVector p i i'.succ β (zq.1, e) a b, v) ∈
      p.strata (i'.succ.castLE (Nat.succ_le_succ i.isLt.le)) β :=
    (hcol _ ((bandVector_radial _ _ _).1.trans_lt ha1)).2
      ⟨zq, hS, _, hv, _, mem_walls_iff.2 ⟨hy, rfl⟩, a, b, ha, rfl,
        congrArg Prod.fst (bandVector_eq hy _ _), congrArg Prod.snd (bandVector_eq hy _ _), rfl⟩
  have he'' : (bandVector p i i'.succ β (zq.1, e) a b, e') ∈
      wallSource p (i'.castLE i.isLt.le) j β := by
    rwa [bandVector_eq hy]
  obtain ⟨hq, heq⟩ := nested_band hX hn (eS := ((e, (b, zq.2)), v)) hS hv rfl hy hmem ha ha1 ha'
    ha'1 he'' b'
  rw [bandVector_eq he'', bandVector_eq hq, bandVector_eq hy] at heq
  refine mem_walls_iff.2 ⟨hq, Prod.ext ?_ ?_⟩
  · exact eq_sub_of_add_eq' (congrArg (fun u : FamilyVector n l => u.1.1) heq).symm
  · exact eq_sub_of_add_eq' (congrArg (fun u : FamilyVector n l => u.2.1) heq).symm

/-- The radial coordinate of a smaller codimension is none of those of the shorter links. -/
theorem radialCoord_ne_of_lt {i' i₀ i : ℕ} (h : i' < i₀) (h' : i₀ < i) :
    radialCoord i i₀ ≠ radialCoord i i' ∧ ∀ c, linkCoord i i' c ≠ radialCoord i i₀ := by
  refine ⟨by simp only [radialCoord]; omega, fun c => ?_⟩
  rcases lt_or_ge c i' with hc | hc
  · rw [linkCoord_of_lt hc]; simp only [radialCoord]; omega
  · rw [linkCoord_of_le hc]; simp only [radialCoord]; omega

/-- The radial coordinates of different codimensions differ. -/
theorem radialCoord_ne_of_ne {i i' : Fin k} (h : i ≠ i') :
    radialCoord k i ≠ radialCoord k i' := by
  have := i.isLt
  have := i'.isLt
  have := Fin.val_ne_of_ne h
  simp only [radialCoord]
  omega

variable (h : IsCorrectable p i₀ A W d) (β : Fin m)

include h in
/-- **The nesting of two deeper walls keeps the width.** -/
theorem isNestedUpTo_deep_deep {i' : Fin (i : ℕ)} (hi : i₀ < i)
    (hi' : i₀ < i'.castLE i.isLt.le) (j : Fin ((i₀ : ℕ) + 1)) :
    IsNestedUpTo X.toStructured i i' (upIndex (i := i'.castLE i.isLt.le) hi' j)
      (fun _ => A) (fun _ => A)
      (p.strata i.succ β)
      (deepWall (radialCoord k i₀) (radialCoord i i₀) W d (p.walls i (upIndex hi j) β))
      (p.walls i i'.succ β)
      (deepWall (radialCoord k i₀) (radialCoord i' i₀) W d
        (p.walls (i'.castLE i.isLt.le) (upIndex (i := i'.castLE i.isLt.le) hi' j) β)) := by
  rintro zS hS eS heS y e' q q' a a' b b' ha ha1 ha' ha'1 - hy ⟨hu, hold, hlow⟩ hy'
  obtain ⟨-, -, -, -, -, -, hpt⟩ := hy'
  dsimp only at hpt
  subst hpt
  obtain ⟨hys, rfl⟩ := mem_walls_iff.1 hy
  obtain ⟨he', hval⟩ := mem_walls_iff.1 hold
  dsimp only at hu hlow he' hval
  have hR : linkCoord i i' (radialCoord i' i₀) = radialCoord i i₀ :=
    Collar.linkCoord_radialCoord (show (i₀ : ℕ) < i' from hi') i'.isLt.le
  have hnot : linkCoord i i' (radialCoord i' i₀) ∉ stratumCoords i ((i' : ℕ) + 1) := by
    rw [hR]
    exact _root_.CobordismSingularities.radialCoord_notMem_stratumCoords hi
      (Nat.lt_succ_of_lt (show (i₀ : ℕ) < i' from hi'))
  obtain ⟨h1, h2⟩ := eq_zero_of_mem_link h.isLink heS hnot
  obtain ⟨hcp, hc1, hc2⟩ := pushPair_cornerPoint_deep (e := e') i'.isLt h1 h2 W
    (d zS.1.1.2.2) a' b'
  rw [hR] at hcp hc1 hc2
  have key := nested_wall (b' := b') h.isLink (h.regular i i'.succ)
    (h.flat.collared i hi i'.succ β)
    (h.flat.nested i i' hi' (upIndex (i := i'.castLE i.isLt.le) hi' j) β)
    hS hys he' ha ha1
    ha' ha'1
  rw [hval, ← hcp] at key
  have hr : radialCoord k i₀ ≠ radialCoord k i := radialCoord_ne_of_ne (ne_of_lt hi)
  have hr' : radialCoord k i₀ ≠ radialCoord k (i'.castLE i.isLt.le) :=
    radialCoord_ne_of_ne (ne_of_lt hi')
  rw [Fin.val_castLE] at hr'
  refine ⟨hc1 ▸ hu, ?_, fun hle => ?_⟩
  · dsimp only
    rw [pushPair_single_add_sub hr hr']
    exact key
  · obtain ⟨g1, g2⟩ := hlow (hc1.symm.trans_le hle)
    refine ⟨?_, ?_⟩
    · exact Eq.trans (by simp [hr, hr']) (g1.trans hc1.symm)
    · exact Eq.trans (by simp [hr, hr']) (g2.trans hc2.symm)

include h in
/-- **The nesting at the pushed wall inside a deeper one grows by the depth.** -/
theorem exists_isNestedUpTo_deep_pushed (hi : i₀ < i) (j : Fin ((i₀ : ℕ) + 1)) :
    ∃ ε : (Fin n → ℝ) × ExtSimplex l → ℝ, ContinuousOn ε (boxFamily p.intervals) ∧
      (∀ t ∈ boxFamily p.intervals, 0 < ε t) ∧
      IsNestedUpTo X.toStructured i ⟨i₀, hi⟩ j (fun _ => A)
        (fun t => min (d t.2 + ε t) (3 * W)) (p.strata i.succ β)
        (deepWall (radialCoord k i₀) (radialCoord i i₀) W d (p.walls i (upIndex hi j) β))
        (p.walls i (⟨i₀, hi⟩ : Fin (i : ℕ)).succ β) (p.walls i₀ j β) := by
  obtain ⟨ε, hc, hpos, hn⟩ := h.flat.nested_below i ⟨i₀, hi⟩ hi (Nat.lt_succ_self _) j β
  refine ⟨ε, hc, hpos, ?_⟩
  intro zS hS eS heS y e' q q' a a' b b' ha ha1 ha' ha'1 hb hy hq hy'
  have hW := h.depth.pos
  obtain ⟨hd0, -⟩ := h.depth.mem zS.1.1.2.2
  obtain ⟨hlt, h3⟩ := lt_min_iff.1 ha'1
  have hpush : push W (d zS.1.1.2.2) a' < ε zS.1.1.2 := by
    rw [push, pushLine_of_le hW h3.le]
    exact max_lt (hpos _ (p.subset_box _ β hS)) (by linarith)
  have key := hn zS hS eS heS y e' q q' a _ b b' ha ha1 (push_nonneg ..) hpush hb hy hq hy'
  obtain ⟨-, -, -, -, -, -, hpt⟩ := hy'
  dsimp only at hpt
  subst hpt
  obtain ⟨hq', rfl⟩ := mem_walls_iff.1 hq
  obtain ⟨-, -, hq1, hq2⟩ := wallFun_proj hq'
  obtain ⟨h1, h2⟩ := eq_zero_of_mem_link h.isLink heS
    (_root_.CobordismSingularities.radialCoord_notMem_stratumCoords hi (Nat.lt_succ_self _))
  have hP : (productPoint i i₀ eS.1.1 e').1 (radialCoord i i₀) = 0 ∧
      (productPoint i i₀ eS.1.1 e').2 (radialCoord i i₀) = 0 := by
    have he : ∀ v, linkEmb (i : ℕ) i₀ v (radialCoord i i₀) = 0 :=
      linkEmb_eq_zero fun c => linkCoord_ne_radialCoord hi c
    simp [productPoint, he, h1, h2]
  have hr : radialCoord k i₀ ≠ radialCoord k i := radialCoord_ne_of_ne (ne_of_lt hi)
  refine ⟨?_, ?_, fun _ => ?_⟩
  · simpa [hP.1] using ha'
  · dsimp only
    rw [pushPair_single_self hW h3.le b' hP.1 hP.2, add_sub_assoc, add_sub_assoc]
    rw [pushPair_single_self (x := (_ - _, _ - _)) hW h3.le b' (by simp [hr, hq1])
      (by simp [hr, hq2])]
    rw [add_sub_assoc, add_sub_assoc] at key
    exact key
  · simp [hP.1, hP.2, hq1, hq2, hr]

include h in
/-- **A deeper wall and a shallower one.** -/
theorem exists_isNestedUpTo_deep_shallow {i' : Fin (i : ℕ)} (hi : i₀ < i)
    (hi' : (i' : ℕ) < i₀) (j : Fin ((i' : ℕ) + 1)) :
    ∃ ε : (Fin n → ℝ) × ExtSimplex l → ℝ, ContinuousOn ε (boxFamily p.intervals) ∧
      (∀ t ∈ boxFamily p.intervals, 0 < ε t) ∧
      IsNestedUpTo X.toStructured i i' j (fun _ => A) ε (p.strata i.succ β)
        (deepWall (radialCoord k i₀) (radialCoord i i₀) W d
          (p.walls i (j.castLE (Nat.succ_le_succ i'.isLt.le)) β))
        (deepWall (radialCoord k i₀) (radialCoord i i₀) W d (p.walls i i'.succ β))
        (shallowWall (radialCoord k i₀) W d (p.walls (i'.castLE i.isLt.le) j β)) := by
  obtain ⟨ε, hc, hpos, hn⟩ := h.flat.nested_below i i' hi (Nat.lt_succ_of_lt hi') j β
  refine ⟨ε, hc, hpos, ?_⟩
  rintro zS hS eS heS y e' q q' a a' b b' ha ha1 ha' ha'1 - ⟨hu, hyold, hlow⟩
    ⟨-, hqold, hq1, hq2⟩ hy'
  obtain ⟨-, -, -, -, -, -, hpt⟩ := hy'
  dsimp only at hpt
  subst hpt
  obtain ⟨hys, hyv⟩ := mem_walls_iff.1 hyold
  obtain ⟨he', hval⟩ := mem_walls_iff.1 hqold
  dsimp only at hu hlow hys hyv he' hval hq1 hq2
  have hr : radialCoord k i₀ ≠ radialCoord k i := radialCoord_ne_of_ne (ne_of_lt hi)
  have hr' : radialCoord k i₀ ≠ radialCoord k i' :=
    radialCoord_ne_of_ne (i := i₀) (i' := i'.castLE i.isLt.le) (ne_of_gt hi')
  obtain ⟨hne, hnot⟩ := radialCoord_ne_of_lt hi' hi
  obtain ⟨hcp, hc1, hc2⟩ := pushPair_cornerPoint_shallow hne hnot W (d zS.1.1.2.2) a' b'
    eS.1.1 e'
  rw [movePush_single_add hr, ← hyv] at he' hval
  have key := nested_wall (b' := b') h.isLink (h.regular i i'.succ)
    (h.flat.collared i hi i'.succ β) hn hS hys he' ha ha1 ha' ha'1
  rw [hval, ← hcp] at key
  refine ⟨hc1 ▸ hu, ?_, fun hle => ?_⟩
  · dsimp only
    rw [pushPair_single_add_sub hr hr']
    exact key
  · obtain ⟨g1, g2⟩ := hlow (hc1.symm.trans_le hle)
    refine ⟨?_, ?_⟩
    · exact Eq.trans (by simp [hr, hr', hq1]) (g1.trans hc1.symm)
    · exact Eq.trans (by simp [hr, hr', hq2]) (g2.trans hc2.symm)

include h in
/-- **The nesting inside the pushed wall grows by the depth.** -/
theorem exists_isNestedUpTo_pushed_shallow (i' : Fin (i₀ : ℕ)) (j : Fin ((i' : ℕ) + 1)) :
    ∃ ε : (Fin n → ℝ) × ExtSimplex l → ℝ, ContinuousOn ε (boxFamily p.intervals) ∧
      (∀ t ∈ boxFamily p.intervals, 0 < ε t) ∧
      IsNestedUpTo X.toStructured i₀ i' j (fun t => min (d t.2 + ε t) (3 * W)) ε
        (p.strata i₀.succ β) (p.walls i₀ (j.castLE (Nat.succ_le_succ i'.isLt.le)) β)
        (p.walls i₀ i'.succ β)
        (shallowWall (radialCoord k i₀) W d (p.walls (i'.castLE i₀.isLt.le) j β)) := by
  obtain ⟨ε, hc, hpos, hn⟩ := p.2.2.2.2.2.1 i₀ i' j β
  refine ⟨ε, hc, hpos, ?_⟩
  rintro zS hS eS heS y e' q q' a a' b b' ha ha1 ha' ha'1 hb hy ⟨-, hqold, hq1, hq2⟩ hy'
  have hW := h.depth.pos
  obtain ⟨hd0, -⟩ := h.depth.mem zS.1.1.2.2
  obtain ⟨hlt, h3⟩ := lt_min_iff.1 ha1
  have hpush : push W (d zS.1.1.2.2) a < ε zS.1.1.2 := by
    rw [push, pushLine_of_le hW h3.le]
    exact max_lt (hpos _ (p.subset_box _ β hS)) (by linarith)
  obtain ⟨hys, rfl⟩ := mem_walls_iff.1 hy
  obtain ⟨-, -, hy1, hy2⟩ := wallFun_proj hys
  rw [movePush_eq] at hqold
  dsimp only at hqold hq1 hq2
  rw [pushPair_single_self hW h3.le b hy1 hy2] at hqold
  simp only [Pi.add_apply, Pi.single_eq_same, hy1, hy2, add_zero] at hq1 hq2
  have key := hn zS hS eS heS _ e' _ q' _ a' b b' (push_nonneg ..) hpush ha' ha'1 hb hy hqold hy'
  have hr' : radialCoord k i₀ ≠ radialCoord k i' :=
    radialCoord_ne_of_ne (i := i₀) (i' := i'.castLE i₀.isLt.le) (ne_of_gt i'.isLt)
  convert key using 2
  refine Prod.ext (funext fun c => ?_) (funext fun c => ?_) <;>
    rcases eq_or_ne c (radialCoord k i₀) with rfl | hcn <;>
    simp [pushPair, pushRate_of_le hW h3.le, *]

include h in
/-- **Two shallower walls.** -/
theorem exists_isNestedUpTo_shallow_shallow (hi : i < i₀) (i' : Fin (i : ℕ))
    (j : Fin ((i' : ℕ) + 1)) :
    ∃ ε : (Fin n → ℝ) × ExtSimplex l → ℝ, ContinuousOn ε (boxFamily p.intervals) ∧
      (∀ t ∈ boxFamily p.intervals, 0 < ε t) ∧
      IsNestedUpTo X.toStructured i i' j ε ε (flatStrata p i₀ A W d i.succ β)
        (shallowWall (radialCoord k i₀) W d
          (p.walls i (j.castLE (Nat.succ_le_succ i'.isLt.le)) β))
        (shallowWall (radialCoord k i₀) W d (p.walls i i'.succ β))
        (shallowWall (radialCoord k i₀) W d (p.walls (i'.castLE i.isLt.le) j β)) := by
  obtain ⟨ε, hc, hpos, hn⟩ := p.2.2.2.2.2.1 i i' j β
  refine ⟨ε, hc, hpos, ?_⟩
  rintro zS hS eS heS y e' q q' a a' b b' ha ha1 ha' ha'1 hb ⟨h0, hyold, hy1, hy2⟩
    ⟨-, hqold, hq1, hq2⟩ hy'
  dsimp only at h0 hyold hy1 hy2 hqold hq1 hq2
  obtain ⟨-, ⟨z₀, hz₀, hz₀1⟩, -⟩ :=
    (mem_flatStrata_iff (j := ⟨(i : ℕ) + 1, Nat.succ_lt_succ hi⟩)).1 hS
  have hlab : zS.2.proj = z₀.2.proj :=
    proj_eq_flatStrata h (j := ⟨(i : ℕ) + 1, Nat.succ_lt_succ hi⟩) hS hz₀
      (congrArg Prod.fst hz₀1.symm)
  obtain ⟨v, hv⟩ := (h.regular i i'.succ).full eS heS b z₀.2 (by rw [hb, hlab])
  have hr : radialCoord k i₀ ≠ radialCoord k i := radialCoord_ne_of_ne (ne_of_gt hi)
  have hr' : radialCoord k i₀ ≠ radialCoord k i' :=
    radialCoord_ne_of_ne (i := i₀) (i' := i'.castLE i.isLt.le)
      (ne_of_gt (lt_trans (show (i' : ℕ) < i from i'.isLt) hi))
  rw [movePush_single_add hr] at hqold
  have key := hn z₀ hz₀ _ hv (pushPair (radialCoord k i₀) W (d zS.1.1.2.2) y) e'
    (pushPair (radialCoord k i₀) W (d zS.1.1.2.2) q) q' a a' b b' ha
    (by rw [hz₀1]; exact ha1) ha' (by rw [hz₀1]; exact ha'1) rfl (by rw [hz₀1]; exact hyold)
    (by rw [hz₀1]; exact hqold) (by rw [← hlab]; exact hy')
  rw [hz₀1] at key
  refine ⟨h0, ?_, ?_, ?_⟩
  · dsimp only
    rw [pushPair_single_add_sub hr hr']
    exact key
  · dsimp only
    rw [← hy1]
    simp [hr, hr', hq1]
  · dsimp only
    rw [← hy2]
    simp [hr, hr', hq2]

end CobordismSingularities.Extend
