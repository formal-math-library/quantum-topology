import Canon.CobordismSingularities.Structured.Proofs.Extend.Transport.Collars

/-!
# Moved identifications at the corners

The moved identifications agree at the corners with those inside the links: below the codimension
at which the strata move on as the products do, from it on as the old identifications do.

## Main results

* `CobordismSingularities.Extend.IsTransport.exists_isNested`: the agreement at the corners.
-/

open Bundle HigherBord Set Function

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m l : ℕ} {X : SingularityShape n k} {K : Fin n → ℕ} {i : Fin k} {w w₀ : ℝ}
  {p : X.toStructured.Tuple m K l}
  {f : Fin ((i : ℕ) + 1) → Fin m → FamilyVector n l → FamilyVector n l}

/-- Clearing a coordinate subtracts a multiple of the unit vector. -/
private theorem update_zero_eq_sub {r : ℕ} {y : ℕ → ℝ} {a : ℝ} (hy : y r = a) :
    update y r 0 = y - Pi.single r a := by
  subst hy
  funext c
  rcases eq_or_ne c r with rfl | hc <;> simp [*]

namespace IsTransport

variable (h : IsTransport X i w w₀ p f)

include h in
/-- The agreement at the corners of a codimension below that at which the strata move on. -/
theorem exists_isNested_of_lt (hk : k ≤ n) (hX : ∀ i x, X.IsLink i x) (hflat : IsFlat w p)
    (hs : IsStraightBelow X i p) {c : Fin k} (hc : c < i) (d : Fin (c : ℕ))
    (j : Fin ((d : ℕ) + 1)) (β : Fin m) :
    ∃ ε : (Fin n → ℝ) × ExtSimplex l → ℝ, ContinuousOn ε (boxFamily p.intervals) ∧
      (∀ t ∈ boxFamily p.intervals, 0 < ε t) ∧
      X.toStructured.IsNested c d j ε (transportStrata X i p f c.succ β)
        (transportWalls X i p f c (j.castLE (Nat.succ_le_succ d.isLt.le)) β)
        (transportWalls X i p f c d.succ β) (transportWalls X i p f (d.castLE c.isLt.le) j β) := by
  obtain ⟨ε₁, hc₁, hp₁, hε₁⟩ := h.exists_isCollared hk hX hflat hs c d.succ β
  obtain ⟨ε₂, hc₂, hp₂, hε₂⟩ := h.exists_isCollared hk hX hflat hs (d.castLE c.isLt.le) j β
  obtain ⟨ε₃, hc₃, hp₃, hε₃⟩ := h.exists_isCollared hk hX hflat hs c
    (j.castLE (Nat.succ_le_succ d.isLt.le)) β
  refine ⟨fun t => min (ε₁ t) (min (ε₂ t) (ε₃ t)), hc₁.inf (hc₂.inf hc₃),
    fun t ht => lt_min (hp₁ t ht) (lt_min (hp₂ t ht) (hp₃ t ht)), ?_⟩
  have hd : d.castLE c.isLt.le < i :=
    lt_trans (show d.castLE c.isLt.le < c from d.isLt) hc
  rw [transportWalls_of_lt hc, transportWalls_of_lt hc, transportWalls_of_lt hd]
  refine SingularityShape.isNested_productWalls hX
    (fun a => isBundleStratum_iff.1 (h.isBundleStratum_transportStrata a))
    (fun a β' z hz q hq => h.eq_zero_of_mem_transportStrata hz hq) c d j β ?_
  intro a b hab
  have key : a < i → ∀ {δ}, X.toStructured.IsCollared a b δ (transportStrata X i p f a.succ β)
      (transportStrata X i p f (b.castLE (Nat.succ_le_succ a.isLt.le)) β)
      (transportWalls X i p f a b β) →
      ∀ z : X.Graph (b.castLE (Nat.succ_le_succ a.isLt.le)) l,
        z.1.1.1 (radialCoord k a) < δ z.1.1.2 →
          (z ∈ transportStrata X i p f (b.castLE (Nat.succ_le_succ a.isLt.le)) β ↔
            z ∈ X.coneGraph a b (transportStrata X i p f a.succ β)) := by
    intro ha δ hδ z hz
    rw [← SingularityShape.coneGraph_productWalls (G := transportStrata X i p f) a b β,
      ← transportWalls_of_lt ha]
    exact hδ z hz
  rcases hab with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩
  · obtain rfl : b = d.succ := Fin.ext hb
    exact fun z hz => key hc hε₁ z (hz.trans_le (min_le_left _ _))
  · obtain rfl : b = j := Fin.ext hb
    exact fun z hz => key hd hε₂ z (hz.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  · obtain rfl : b = j.castLE (Nat.succ_le_succ d.isLt.le) := Fin.ext hb
    exact fun z hz => key hc hε₃ z (hz.trans_le ((min_le_right _ _).trans (min_le_right _ _)))

include h in
/-- The agreement at a corner where the wall of the smaller codimension is a product. -/
theorem isNested_of_lt_of_le (hk : k ≤ n) (hX : ∀ i x, X.IsLink i x) (hflat : IsFlat w p)
    (hs : IsStraightBelow X i p) {c : Fin k} (hc : i ≤ c) {d : Fin (c : ℕ)}
    (hd : (d : ℕ) < i) (j : Fin ((d : ℕ) + 1)) (β : Fin m) :
    X.toStructured.IsNested c d j (fun _ => w₀) (p.strata c.succ β)
      (transportWalls X i p f c (j.castLE (Nat.succ_le_succ d.isLt.le)) β)
      (transportWalls X i p f c d.succ β) (transportWalls X i p f (d.castLE c.isLt.le) j β) := by
  have hj : (j : ℕ) ≤ i := (Nat.le_of_lt_succ j.isLt).trans hd.le
  have hreg := isRegularLink_toStructured hk hX c d.succ
  let D : Fin (i : ℕ) := ⟨d, hd⟩
  let J : Fin ((i : ℕ) + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  let g : FamilyVector n l → FamilyVector n l := f D.succ β
  rw [transportWalls_eq hc (j := j.castLE (Nat.succ_le_succ d.isLt.le)) hj,
    transportWalls_eq hc (j := d.succ) (Nat.succ_le_of_lt hd),
    transportWalls_of_lt (i' := d.castLE c.isLt.le) hd]
  intro zS hS eS heS y e' q q' a a' b b' ha ha1 ha' ha'1 hv hy hq hq'
  obtain ⟨Q, hQ, he⟩ := hy
  obtain rfl : Q = (zS.1, eS.1.1) := congrArg Prod.fst he
  obtain rfl := (congrArg Prod.snd he :)
  obtain ⟨hwall, hqe⟩ := SingularityShape.mem_productWalls.1 hq
  replace hqe : q = productPoint k d
      (Pi.single (radialCoord k c) a + (g (wallImage p c d.succ β (zS.1, eS.1.1))).1.1,
        Pi.single (radialCoord k c) b + (g (wallImage p c d.succ β (zS.1, eS.1.1))).2.1) e' := hqe
  subst hqe
  set Y := wallImage p c d.succ β (zS.1, eS.1.1) with hYdef
  have hY := wallImage_mem_image hreg hQ
  obtain ⟨-, -, p3, p4⟩ := wallFun_proj hQ
  obtain ⟨t1, t2⟩ := h.apply_times (j := D.succ) hY
  obtain ⟨r1, r2⟩ := h.apply_radial (j := D.succ) hY hc
  -- the vector of the stratum below the moved one, and its label
  obtain ⟨zS', hS', zE', hE', hlab, he'⟩ := hwall
  rw [transportStrata_of_le (j := (d.castLE c.isLt.le).succ) (Nat.succ_le_of_lt hd)] at hS'
  obtain ⟨z, hz, rfl⟩ := hS'
  have hval := hflat.bandVector_mem (j := d.succ) hS heS hv ha (ha1.trans h.lt)
  have hzb : z.1 = bandVector p c d.succ β (zS.1, eS.1.1) a b := by
    refine h.injOn_apply (j := D.succ) (β := β) ⟨z, hz, rfl⟩ ⟨_, hval, rfl⟩ ?_
    refine (congrArg Prod.fst he' :).symm.trans ?_
    refine Eq.trans ?_ (h.apply_bandVector hk hX hc (j := d.succ) (Nat.succ_le_of_lt hd) hQ ha
      ha1).symm
    refine Eq.trans ?_ (setCoord_eq_single_add (r1.trans p3) (r2.trans p4)).symm
    exact Prod.ext (Prod.ext rfl t1.symm) (Prod.ext rfl t2.symm)
  obtain ⟨v₀, hv₀⟩ := hreg.full eS heS 0 zS.2 (by rw [hv])
  have hproj : zE'.1.2.2.proj = v₀.proj := by
    rw [hreg.proj_eq _ hv₀ _ heS (by rw [hv]) rfl]
    exact hlab.trans (congrArg (fun x => x.2.proj)
      (eq_of_fst_eq (p.2.1 _) β hz hval hzb) :)
  have hz₁ := mem_strata_of_mem_link hS hv₀
  have hQ' : (Y, e') ∈ wallSource p (d.castLE c.isLt.le) j β :=
    ⟨_, hz₁, zE', hE', hproj, Prod.ext rfl (congrArg Prod.snd he' :)⟩
  have hold : ((((Pi.single (radialCoord k c) 0 + (wallFun p c d.succ β (zS.1, eS.1.1)).1,
        zS.1.1.2), (Pi.single (radialCoord k c) 0 + (wallFun p c d.succ β (zS.1, eS.1.1)).2,
          zS.1.2.2)), e'), productPoint k d (Y.1.1, Y.2.1) e') ∈
      p.walls (d.castLE c.isLt.le) j β := by
    rw [hs (d.castLE c.isLt.le) j β hd]
    refine SingularityShape.mem_productWalls.2 ⟨?_, ?_⟩
    · show (((Pi.single (radialCoord k c) 0 + _, _), _), e') ∈ wallSource p (d.castLE c.isLt.le) j β
      rw [← bandVector_eq hQ 0 0, bandVector_zero hQ]
      exact hQ'
    · simp [Y, wallImage]
  obtain ⟨hcorner, hT⟩ := mem_walls_iff.1 (hflat.nested c d j β zS hS _ hv₀
    (wallFun p c d.succ β (zS.1, eS.1.1)) e' _ q' 0 a' 0 b' le_rfl h.pos_width ha'
    (ha'1.trans h.lt) rfl (mem_walls_iff.2 ⟨hQ, rfl⟩) hold hq')
  have hkd : (d : ℕ) < k := d.isLt.trans c.isLt
  have hzero : ∀ j' : Fin ((i : ℕ) + 1), (j' : ℕ) = (d : ℕ) + 1 → ∀ y ∈
      Prod.fst '' p.strata (j'.castLE (Nat.succ_le_succ i.isLt.le)) β,
      (f j' β y).1.1 (radialCoord k d) = 0 ∧ (f j' β y).2.1 (radialCoord k d) = 0 := by
    rintro j' hj' _ ⟨z, hz, rfl⟩
    exact (h.keep j' β z hz).2.2 _
      (hj'.symm ▸ CobordismSingularities.radialCoord_notMem_stratumCoords hkd (Nat.lt_succ_self _))
  obtain ⟨g1, g2⟩ := hzero D.succ rfl Y hY
  obtain ⟨s1, s2⟩ := productVector_radial hkd e' (⟨g1, g2⟩ :
    (g Y).1.1 (radialCoord k d) = 0 ∧ (g Y).2.1 (radialCoord k d) = 0)
  have hYd : Y.1.1 (radialCoord k d) = 0 ∧ Y.2.1 (radialCoord k d) = 0 :=
    p.2.2.1 _ β _ hz₁ _
      (CobordismSingularities.radialCoord_notMem_stratumCoords hkd (Nat.lt_succ_self _))
  obtain ⟨o1, o2⟩ := productVector_radial hkd e' hYd
  refine ⟨_, hcorner, Prod.ext rfl ?_⟩
  have hwi : ∀ {j' : Fin ((c : ℕ) + 1)} (u : FamilyVector n l × PointVector) {T : PointVector},
      wallFun p c j' β u = T →
        wallImage p c j' β u = ((T.1, u.1.1.2), (T.2, u.1.2.2)) := by
    rintro _ u _ rfl
    rfl
  have hband : f J β (setCoord (radialCoord k d) a' b' (productVector k d Y e')) =
      setCoord (radialCoord k d) a' b' (productVector k d (g Y) e') :=
    h.band D j β _ hz₁ e' hQ' a' b' ha' ha'1
  rw [setCoord_eq_single_add o1 o2, setCoord_eq_single_add s1 s2] at hband
  simp only [hwi _ hT, Pi.single_zero, sub_zero]
  refine (congrArg (fun y : FamilyVector n l => (y.1.1, y.2.1)) hband :).trans ?_
  refine Prod.ext ?_ ?_ <;> simp only [productVector, productPoint, g, Y] <;> abel

include h in
/-- The agreement at a corner where both identifications are moved. -/
theorem isNested_of_le (hk : k ≤ n) (hX : ∀ i x, X.IsLink i x) (hflat : IsFlat w p)
    {c : Fin k} {d : Fin (c : ℕ)} (hd : (i : ℕ) ≤ d) {j : Fin ((d : ℕ) + 1)}
    (hj : (j : ℕ) ≤ i) (β : Fin m) :
    X.toStructured.IsNested c d j (fun _ => w₀) (p.strata c.succ β)
      (transportWalls X i p f c (j.castLE (Nat.succ_le_succ d.isLt.le)) β)
      (transportWalls X i p f c d.succ β) (transportWalls X i p f (d.castLE c.isLt.le) j β) := by
  have hc : i < c := show (i : ℕ) < c from lt_of_le_of_lt hd d.isLt
  let J : Fin ((i : ℕ) + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  have hreg := isRegularLink_toStructured hk hX (d.castLE c.isLt.le) j
  rw [transportWalls_eq hc.le (j := j.castLE (Nat.succ_le_succ d.isLt.le)) hj,
    transportWalls_of_gt hc.le (j := d.succ) (Nat.lt_succ_of_le hd),
    transportWalls_eq (i' := d.castLE c.isLt.le) hd hj]
  intro zS hS eS heS y e' q q' a a' b b' ha ha1 ha' ha'1 hv hy hq hq'
  obtain ⟨hQ, rfl⟩ := mem_walls_iff.1 hy
  obtain ⟨Q', hQ', he⟩ := hq
  obtain rfl : Q' = (((Pi.single (radialCoord k c) a + (wallFun p c d.succ β (zS.1, eS.1.1)).1,
      zS.1.1.2), (Pi.single (radialCoord k c) b + (wallFun p c d.succ β (zS.1, eS.1.1)).2,
        zS.1.2.2)), e') := congrArg Prod.fst he
  obtain rfl := (congrArg Prod.snd he :)
  obtain ⟨hcorner, hT⟩ := mem_walls_iff.1 (hflat.nested c d j β zS hS eS heS
    (wallFun p c d.succ β (zS.1, eS.1.1)) e' _ q' a a' b b' ha (ha1.trans h.lt) ha'
    (ha'1.trans h.lt) hv hy (mem_walls_iff.2 ⟨hQ', rfl⟩) hq')
  set P := wallImage p (d.castLE c.isLt.le) j β
    (((Pi.single (radialCoord k c) a + (wallFun p c d.succ β (zS.1, eS.1.1)).1, zS.1.1.2),
      (Pi.single (radialCoord k c) b + (wallFun p c d.succ β (zS.1, eS.1.1)).2, zS.1.2.2)), e')
    with hP
  have hPmem := wallImage_mem_image hreg hQ'
  obtain ⟨r1, r2⟩ := h.apply_radial (j := J) hPmem (i' := d.castLE c.isLt.le) hd
  obtain ⟨c1, c2⟩ := h.apply_radial (j := J) hPmem hc.le
  obtain ⟨p1, p2, p3, p4⟩ := wallFun_proj hQ'
  obtain ⟨t1, t2⟩ := h.apply_times (j := J) hPmem
  have hne : radialCoord k c ≠ radialCoord k d := by
    have := d.isLt
    have := c.isLt
    unfold radialCoord
    omega
  have hmem : radialCoord k c ∈ stratumCoords k ((d : ℕ) + 1) := by
    left
    have := d.isLt
    have := c.isLt
    unfold radialCoord
    omega
  obtain ⟨-, -, y3, y4⟩ := wallFun_proj hQ
  have hPc : P.1.1 (radialCoord k c) = a ∧ P.2.1 (radialCoord k c) = b := by
    constructor
    · have := congrFun p1 (radialCoord k c)
      rw [Fin.val_castLE, indicator_of_mem hmem] at this
      refine this.trans ?_
      simp [y3]
    · have := congrFun p2 (radialCoord k c)
      rw [Fin.val_castLE, indicator_of_mem hmem] at this
      refine this.trans ?_
      simp [y4]
  -- the old corner is the band vector cleared at the deeper radial coordinate
  let Z := bandVector p (d.castLE c.isLt.le) j β
    (((Pi.single (radialCoord k c) a + (wallFun p c d.succ β (zS.1, eS.1.1)).1, zS.1.1.2),
      (Pi.single (radialCoord k c) b + (wallFun p c d.succ β (zS.1, eS.1.1)).2, zS.1.2.2)), e')
    a' b'
  have hZ : Z ∈ Prod.fst '' p.strata (J.castLE (Nat.succ_le_succ i.isLt.le)) β :=
    bandVector_mem hflat hreg hQ' ha' (ha'1.trans h.lt) _
  obtain ⟨z, hz, hzZ⟩ := hZ
  have hzc : z.1.1.1 (radialCoord k c) = a := by
    rw [hzZ]
    exact (update_of_ne hne _ _).trans hPc.1
  have hslide := h.slide c hc J β z hz (hzc ▸ ha1.trans h.lt) 0 0 le_rfl h.pos_width
  have hfZ : f J β Z = setCoord (radialCoord k d) a' b' (f J β P) :=
    h.apply_bandVector hk hX (i' := d.castLE c.isLt.le) hd hj hQ' ha' ha'1
  rw [hzZ, hfZ] at hslide
  have hclear : ∀ Y : FamilyVector n l,
      (Y.1.1 (radialCoord k c) = a ∧ Y.2.1 (radialCoord k c) = b) →
      (Y.1.1 (radialCoord k d) = 0 ∧ Y.2.1 (radialCoord k d) = 0) →
      setCoord (radialCoord k c) 0 0 (setCoord (radialCoord k d) a' b' Y) =
        ((Pi.single (radialCoord k d) a' + Y.1.1 - Pi.single (radialCoord k c) a, Y.1.2),
          (Pi.single (radialCoord k d) b' + Y.2.1 - Pi.single (radialCoord k c) b, Y.2.2)) := by
    intro Y hYc hYd
    rw [setCoord_eq_single_add (r := radialCoord k d) hYd.1 hYd.2, setCoord]
    refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl) <;> refine update_zero_eq_sub ?_
    · simp [hne, hYc.1]
    · simp [hne, hYc.2]
  refine ⟨_, hcorner, Prod.ext rfl ?_⟩
  have hwi : ∀ {j' : Fin ((c : ℕ) + 1)} (u : FamilyVector n l × PointVector) {T : PointVector},
      wallFun p c j' β u = T →
        wallImage p c j' β u = ((T.1, u.1.1.2), (T.2, u.1.2.2)) := by
    rintro _ u _ rfl
    rfl
  rw [hclear (f J β P) ⟨c1.trans hPc.1, c2.trans hPc.2⟩ ⟨r1.trans p3, r2.trans p4⟩] at hslide
  have hold : setCoord (radialCoord k c) 0 0 Z = ((Pi.single (radialCoord k d) a' + P.1.1 -
      Pi.single (radialCoord k c) a, zS.1.1.2), (Pi.single (radialCoord k d) b' + P.2.1 -
        Pi.single (radialCoord k c) b, zS.1.2.2)) :=
    hclear P hPc ⟨p3, p4⟩
  rw [hold] at hslide
  simp only [hwi _ hT]
  exact congrArg (fun y : FamilyVector n l => (y.1.1, y.2.1)) hslide

include h in
/-- **The moved identifications agree at the corners with those inside the links.** -/
theorem exists_isNested (hk : k ≤ n) (hX : ∀ i x, X.IsLink i x) (hflat : IsFlat w p)
    (hs : IsStraightBelow X i p) (c : Fin k) (d : Fin (c : ℕ)) (j : Fin ((d : ℕ) + 1))
    (β : Fin m) :
    ∃ ε : (Fin n → ℝ) × ExtSimplex l → ℝ, ContinuousOn ε (boxFamily p.intervals) ∧
      (∀ t ∈ boxFamily p.intervals, 0 < ε t) ∧
      X.toStructured.IsNested c d j ε (transportStrata X i p f c.succ β)
        (transportWalls X i p f c (j.castLE (Nat.succ_le_succ d.isLt.le)) β)
        (transportWalls X i p f c d.succ β) (transportWalls X i p f (d.castLE c.isLt.le) j β) := by
  rcases lt_or_ge c i with hc | hc
  · exact h.exists_isNested_of_lt hk hX hflat hs hc d j β
  refine ⟨fun _ => w₀, continuousOn_const, fun _ _ => h.pos, ?_⟩
  rw [transportStrata_of_lt (j := c.succ) (Nat.lt_succ_of_le hc)]
  rcases lt_or_ge (d : ℕ) i with hd | hd
  · exact h.isNested_of_lt_of_le hk hX hflat hs hc hd j β
  rcases le_or_gt (j : ℕ) i with hj | hj
  · exact h.isNested_of_le hk hX hflat hd hj β
  rw [transportWalls_of_gt hc (j := j.castLE (Nat.succ_le_succ d.isLt.le)) hj,
    transportWalls_of_gt hc (j := d.succ) (Nat.lt_succ_of_le hd),
    transportWalls_of_gt (i' := d.castLE c.isLt.le) hd hj]
  exact (hflat.mono h.lt.le).nested c d j β

end IsTransport

end CobordismSingularities.Extend
