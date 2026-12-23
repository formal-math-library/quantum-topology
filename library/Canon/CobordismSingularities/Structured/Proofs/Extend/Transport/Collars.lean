import Canon.CobordismSingularities.Structured.Proofs.Excision.DecodeWidths
import Canon.CobordismSingularities.Structured.Proofs.Extend.Transport.Walls

/-!
# The collars of moved strata

The moved strata are products in bands of the moved identifications: in the constant width from
the codimension at which they move on, below it in a continuous positive width, as the moved
radial coordinate of a point outside the band is positive.

## Main results

* `CobordismSingularities.Extend.IsTransport.exists_isCollared`: the collars.
-/

open Bundle HigherBord Set Function Filter Topology

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m l : ℕ} {X : SingularityShape n k} {K : Fin n → ℕ} {i i' : Fin k} {w w₀ : ℝ}
  {p : X.toStructured.Tuple m K l}
  {f : Fin ((i : ℕ) + 1) → Fin m → FamilyVector n l → FamilyVector n l}

/-- A straight identification gives products. -/
theorem wallImage_eq_productVector (hs : IsStraightBelow X i p) (hi : i' < i)
    {j : Fin ((i' : ℕ) + 1)} {β : Fin m} {q : FamilyVector n l × PointVector}
    (hq : q ∈ wallSource p i' j β) : wallImage p i' j β q = productVector k i' q.1 q.2 := by
  have hw : (q, productPoint k i' (q.1.1.1, q.1.2.1) q.2) ∈ p.walls i' j β := by
    rw [hs i' j β hi]
    exact SingularityShape.mem_productWalls.2 ⟨hq, rfl⟩
  rw [wallImage, (mem_walls_iff.1 hw).2]
  rfl

/-- The radial coordinate of a product with a stratum is zero. -/
theorem productVector_radial {a : ℕ} (ha : a < k) {s : FamilyVector n l} (e : PointVector)
    (hs : s.1.1 (radialCoord k a) = 0 ∧ s.2.1 (radialCoord k a) = 0) :
    (productVector k a s e).1.1 (radialCoord k a) = 0 ∧
      (productVector k a s e).2.1 (radialCoord k a) = 0 := by
  simp [productVector, productPoint, linkEmb_eq_zero (linkCoord_ne_radialCoord ha), hs.1, hs.2]

namespace IsTransport

variable (h : IsTransport X i w w₀ p f)

include h in
/-- The moved radial coordinate outside the band has a continuous positive lower bound. -/
theorem exists_radial_width (hi : i' < i) (j : Fin ((i' : ℕ) + 1)) (β : Fin m) :
    ∃ ε : (Fin n → ℝ) × ExtSimplex l → ℝ, ContinuousOn ε (boxFamily p.intervals) ∧
      (∀ t ∈ boxFamily p.intervals, 0 < ε t) ∧ (∀ t, ε t ≤ w₀) ∧
      ∀ z ∈ p.strata (j.castLE (Nat.succ_le_succ i'.isLt.le)) β,
        (f ⟨j, Nat.lt_succ_of_le ((Nat.le_of_lt_succ j.isLt).trans hi.le)⟩ β z.1).1.1
          (radialCoord k i') < ε z.1.1.2 → z.1.1.1 (radialCoord k i') < w₀ := by
  let J : Fin ((i : ℕ) + 1) := ⟨j, Nat.lt_succ_of_le ((Nat.le_of_lt_succ j.isLt).trans hi.le)⟩
  let ρ := radialCoord k i'
  let G := p.strata (j.castLE (Nat.succ_le_succ i'.isLt.le)) β
  have hG := p.2.1 (j.castLE (Nat.succ_le_succ i'.isLt.le))
  have : LocallyCompactSpace (ExtSimplex l) := ExtSimplex.isLocallyCompactSpace l
  obtain ⟨ε, hεc, hεpos, hε⟩ := Structured.Excision.exists_continuousOn_width
    (S := boxFamily p.intervals) (Φ := fun t c => ∀ z ∈ G, z.1.1.2 = t → w₀ ≤ z.1.1.1 ρ →
      c ≤ (f J β z.1).1.1 ρ)
    (fun t c c' hle hc z hz ht hr => hle.trans (hc z hz ht hr)) fun t ht => by
      obtain ⟨T, hT, hTsub, hTc⟩ := local_compact_nhds ((isOpen_boxes p.intervals).mem_nhds ht)
      let P := ((fun z => z.1.1) '' G ∩ Prod.snd ⁻¹' T) ∩ {s : TotalInf n l | w₀ ≤ s.1 ρ}
      have hP : IsCompact P := (isCompact_points hG β hTsub hTc).inter_right
        (isClosed_le continuous_const ((continuous_apply ρ).comp continuous_fst))
      have hzero : ∀ s ∈ (fun z => z.1.1) '' G,
          ((s, 0) : FamilyVector n l) ∈ Prod.fst '' G := by
        rintro _ ⟨z, hz, rfl⟩
        exact ⟨_, exists_zero_vector hG β hz, rfl⟩
      have hg : ContinuousOn (fun s : TotalInf n l => (f J β (s, 0)).1.1 ρ) P :=
        ((continuous_apply ρ).comp (continuous_fst.comp continuous_fst)).comp_continuousOn
          ((h.continuousOn_apply (j := J) (β := β)).comp
            (continuous_id.prodMk continuous_const).continuousOn fun s hs => hzero s hs.1.1)
      obtain ⟨c, hc, hle⟩ : ∃ c > 0, ∀ s ∈ P, c ≤ (f J β (s, 0)).1.1 ρ := by
        refine hP.exists_forall_le' hg fun s hs => ?_
        obtain ⟨z, hz, rfl⟩ := hs.1.1
        exact h.radial_pos ⟨i', hi⟩ J β (Nat.le_of_lt_succ j.isLt) _
          (exists_zero_vector hG β hz) hs.2
      refine ⟨c, hc, eventually_of_mem hT fun t' ht' z hz hzt hr => ?_⟩
      refine (hle z.1.1 ⟨⟨⟨z, hz, rfl⟩, ?_⟩, hr⟩).trans_eq ?_
      · show z.1.1.2 ∈ T
        rwa [hzt]
      · exact congrFun (congrArg Prod.fst
          (h.apply_fst_eq (j := J) (hzero _ ⟨z, hz, rfl⟩) ⟨z, hz, rfl⟩ rfl)) ρ
  refine ⟨fun t => min (ε t) w₀, hεc.inf continuousOn_const,
    fun t ht => lt_min (hεpos t ht) h.pos, fun t => min_le_right _ _, fun z hz hlt => ?_⟩
  refine not_le.1 fun hr => not_lt.2 ?_ (lt_min_iff.1 hlt).1
  exact hε z.1.1.2 (p.subset_box _ β hz) z hz rfl hr

include h in
/-- From the codimension at which the strata move on the collars have the constant width. -/
theorem isCollared_of_le (hk : k ≤ n) (hX : ∀ i x, X.IsLink i x) (hflat : IsFlat w p)
    (hi : i ≤ i') {j : Fin ((i' : ℕ) + 1)} (hj : (j : ℕ) ≤ i) (β : Fin m) :
    X.toStructured.IsCollared i' j (fun _ => w₀) (p.strata i'.succ β)
      (transportStrata X i p f (j.castLE (Nat.succ_le_succ i'.isLt.le)) β)
      (transportWalls X i p f i' j β) := by
  let J : Fin ((i : ℕ) + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  have hreg := isRegularLink_toStructured hk hX i' j
  rw [transportStrata_of_le (j := j.castLE (Nat.succ_le_succ i'.isLt.le)) hj,
    transportWalls_eq hi hj]
  have key : ∀ q ∈ wallSource p i' j β, ∀ a b : ℝ, 0 ≤ a → a < w₀ →
      f J β (bandVector p i' j β q a b) =
        ((Pi.single (radialCoord k i') a + (f J β (wallImage p i' j β q)).1.1, q.1.1.2),
          (Pi.single (radialCoord k i') b + (f J β (wallImage p i' j β q)).2.1, q.1.2.2)) := by
    intro q hq a b ha ha1
    have hmem := wallImage_mem_image hreg hq
    obtain ⟨r1, r2⟩ := h.apply_radial (j := J) hmem hi
    obtain ⟨-, -, p3, p4⟩ := wallFun_proj hq
    obtain ⟨t1, t2⟩ := h.apply_times (j := J) hmem
    rw [h.apply_bandVector hk hX hi hj hq ha ha1,
      setCoord_eq_single_add (r1.trans p3) (r2.trans p4), t1, t2]
    rfl
  intro z hlt
  constructor
  · rintro ⟨z, hz, rfl⟩
    replace hlt : z.1.1.1 (radialCoord k i') < w₀ :=
      (h.apply_radial (j := J) ⟨z, hz, rfl⟩ hi).1 ▸ hlt
    obtain ⟨zS, hS, zE, hE, a, b, hq, ha, -, hb, hv, he⟩ :=
      exists_bandVector (hflat.collared i' _ β) hz (hlt.trans h.lt)
    have ha1 : a < w₀ := by rwa [he, (bandVector_radial _ _ _).1] at hlt
    have hk' := key _ hq a b ha ha1
    rw [← he] at hk'
    exact ⟨zS, hS, zE, hE, _, ⟨_, hq, rfl⟩, a, b, ha, hb, congrArg Prod.fst hk',
      congrArg Prod.snd hk', hv.symm⟩
  · rintro ⟨zS, hS, zE, hE, y, hy, a, b, ha, hb, h1, h2, h3⟩
    obtain ⟨q, hq, he⟩ := hy
    obtain rfl : q = (zS.1, zE.1.1) := congrArg Prod.fst he
    obtain rfl := (congrArg Prod.snd he :)
    have hmem := wallImage_mem_image hreg hq
    have ha1 : a < w₀ := by
      rw [congrArg Prod.fst h1] at hlt
      change (Pi.single (radialCoord k i') a + (f J β (wallImage p i' j β (zS.1, zE.1.1))).1.1 :
        ℕ → ℝ) (radialCoord k i') < w₀ at hlt
      rwa [Pi.add_apply, Pi.single_eq_same, (h.apply_radial (j := J) hmem hi).1,
        show (wallImage p i' j β (zS.1, zE.1.1)).1.1 (radialCoord k i') = 0 from
          (wallFun_proj hq).2.2.1, add_zero] at hlt
    refine ⟨_, hflat.bandVector_mem hS hE hb ha (ha1.trans h.lt), ?_⟩
    exact Prod.ext ((key _ hq a b ha ha1).trans (Prod.ext h1 h2).symm) h3.symm

include h in
/-- The collars into the strata which do not move are unchanged. -/
theorem isCollared_of_gt (hflat : IsFlat w p) (hi : i ≤ i') {j : Fin ((i' : ℕ) + 1)}
    (hj : (i : ℕ) < j) (β : Fin m) :
    X.toStructured.IsCollared i' j (fun _ => w₀) (p.strata i'.succ β)
      (transportStrata X i p f (j.castLE (Nat.succ_le_succ i'.isLt.le)) β)
      (transportWalls X i p f i' j β) := by
  rw [transportStrata_of_lt (j := j.castLE (Nat.succ_le_succ i'.isLt.le)) hj,
    transportWalls_of_gt hi hj]
  exact (hflat.mono h.lt.le).collared i' j β

include h in
/-- **The collars of the moved strata.** -/
theorem exists_isCollared (hk : k ≤ n) (hX : ∀ i x, X.IsLink i x) (hflat : IsFlat w p)
    (hs : IsStraightBelow X i p) (i' : Fin k) (j : Fin ((i' : ℕ) + 1)) (β : Fin m) :
    ∃ ε : (Fin n → ℝ) × ExtSimplex l → ℝ, ContinuousOn ε (boxFamily p.intervals) ∧
      (∀ t ∈ boxFamily p.intervals, 0 < ε t) ∧
      X.toStructured.IsCollared i' j ε (transportStrata X i p f i'.succ β)
        (transportStrata X i p f (j.castLE (Nat.succ_le_succ i'.isLt.le)) β)
        (transportWalls X i p f i' j β) := by
  rcases le_or_gt i i' with hi | hi
  · refine ⟨fun _ => w₀, continuousOn_const, fun _ _ => h.pos, ?_⟩
    rw [transportStrata_of_lt (j := i'.succ) (Nat.lt_succ_of_le hi)]
    rcases le_or_gt (j : ℕ) i with hj | hj
    exacts [h.isCollared_of_le hk hX hflat hi hj β, h.isCollared_of_gt hflat hi hj β]
  obtain ⟨ε, hεc, hεpos, hεle, hε⟩ := h.exists_radial_width hi j β
  refine ⟨ε, hεc, hεpos, ?_⟩
  have hj : (j : ℕ) ≤ i := (Nat.le_of_lt_succ j.isLt).trans hi.le
  let d : Fin (i : ℕ) := ⟨i', hi⟩
  let J : Fin ((i : ℕ) + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  let g : FamilyVector n l → FamilyVector n l := f d.succ β
  rw [transportStrata_of_le (j := i'.succ) (Nat.succ_le_of_lt hi),
    transportStrata_of_le (j := j.castLE (Nat.succ_le_succ i'.isLt.le)) hj,
    transportWalls_of_lt hi]
  have hzero : ∀ zS ∈ p.strata i'.succ β,
      (g zS.1).1.1 (radialCoord k i') = 0 ∧ (g zS.1).2.1 (radialCoord k i') = 0 :=
    fun zS hS => (h.keep d.succ β zS hS).2.2 _
      (CobordismSingularities.radialCoord_notMem_stratumCoords i'.isLt (Nat.lt_succ_self _))
  have key : ∀ zS ∈ p.strata i'.succ β, ∀ e, (zS.1, e) ∈ wallSource p i' j β →
      ∀ a b : ℝ, 0 ≤ a → a < w₀ →
        f J β (bandVector p i' j β (zS.1, e) a b) =
          ((Pi.single (radialCoord k i') a + (productVector k i' (g zS.1) e).1.1, zS.1.1.2),
            (Pi.single (radialCoord k i') b + (productVector k i' (g zS.1) e).2.1, zS.1.2.2)) := by
    intro zS hS e hq a b ha ha1
    obtain ⟨r1, r2⟩ := productVector_radial i'.isLt e (hzero zS hS)
    obtain ⟨t1, t2⟩ := h.apply_times (j := d.succ) ⟨zS, hS, rfl⟩
    rw [bandVector, wallImage_eq_productVector hs hi hq]
    refine (h.band d j β zS hS e hq a b ha ha1).trans ?_
    show setCoord (radialCoord k i') a b (productVector k i' (g zS.1) e) = _
    rw [setCoord_eq_single_add r1 r2]
    exact Prod.ext (Prod.ext rfl t1) (Prod.ext rfl t2)
  intro z hlt
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hlt' : z.1.1.1 (radialCoord k i') < w₀ :=
      hε z hz ((h.apply_times (j := J) ⟨z, hz, rfl⟩).1 ▸ hlt)
    obtain ⟨zS, hS, zE, hE, a, b, hq, ha, -, hb, hv, he⟩ :=
      exists_bandVector (hflat.collared i' _ β) hz (hlt'.trans h.lt)
    have ha1 : a < w₀ := by rwa [he, (bandVector_radial _ _ _).1] at hlt'
    have hk' := key zS hS zE.1.1 hq a b ha ha1
    rw [← he] at hk'
    obtain ⟨t1, t2⟩ := h.apply_times (j := d.succ) ⟨zS, hS, rfl⟩
    refine ⟨(g zS.1, zS.2), ?_, zE, hE, _, SingularityShape.mem_productWalls.2
      ⟨⟨(g zS.1, zS.2), ?_, zE, hE, by rw [hb], rfl⟩, rfl⟩, a, b, ha, hb,
      (congrArg Prod.fst hk').trans (Prod.ext rfl t1.symm),
      (congrArg Prod.snd hk').trans (Prod.ext rfl t2.symm), hv.symm⟩
    · exact ⟨zS, hS, rfl⟩
    · rw [transportStrata_of_le (j := i'.succ) (Nat.succ_le_of_lt hi)]
      exact ⟨zS, hS, rfl⟩
  · rintro ⟨_, ⟨zS, hS, rfl⟩, zE, hE, y, hy, a, b, ha, hb, h1, h2, h3⟩
    replace hy : y = productPoint k i' ((g zS.1).1.1, (g zS.1).2.1) zE.1.1 :=
      (SingularityShape.mem_productWalls.1 hy).2
    subst hy
    have hq : (zS.1, zE.1.1) ∈ wallSource p i' j β := ⟨zS, hS, zE, hE, by rw [hb], rfl⟩
    obtain ⟨t1, t2⟩ := h.apply_times (j := d.succ) ⟨zS, hS, rfl⟩
    have hz0 := (productVector_radial i'.isLt zE.1.1 (hzero zS hS)).1
    have ha1 : a < w₀ := by
      refine lt_of_lt_of_le ?_ (hεle z.1.1.2)
      rw [congrArg Prod.fst h1] at hlt
      change (Pi.single (radialCoord k i') a + (productVector k i' (g zS.1) zE.1.1).1.1 :
        ℕ → ℝ) (radialCoord k i') < ε z.1.1.2 at hlt
      rwa [Pi.add_apply, Pi.single_eq_same, hz0, add_zero] at hlt
    refine ⟨_, hflat.bandVector_mem hS hE hb ha (ha1.trans h.lt), Prod.ext ?_ h3.symm⟩
    refine (key zS hS zE.1.1 hq a b ha ha1).trans (Eq.symm ?_)
    exact Prod.ext (h1.trans (Prod.ext rfl t1)) (h2.trans (Prod.ext rfl t2))

end IsTransport

end CobordismSingularities.Extend
