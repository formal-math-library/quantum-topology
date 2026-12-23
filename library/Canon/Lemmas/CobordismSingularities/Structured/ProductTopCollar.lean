import Canon.Lemmas.CobordismSingularities.Structured.HalfIntervalCone
import Canon.Lemmas.CobordismSingularities.Structured.ProductTopWall
import Canon.Lemmas.CobordismSingularities.Structured.Shift

/-!
# The collar along the free boundary of a product with smoothed fibres

Near the free boundary a product with smoothed fibres is the boundary plus the cones on the moved
fibres.  Near a corner inside the fibres the identifications agree, given that the moves commute
there with small radial translations.

## Main results

* `CobordismSingularities.StructuredSingularityDatum.exists_isCollared_productTop`: the collar.
* `CobordismSingularities.StructuredSingularityDatum.exists_isNested_productTop`: the corners.
-/

open CategoryTheory Bundle HigherBord Function

namespace CobordismSingularities

variable {n k l m : ℕ}

/-- Putting sequences at the slots of a free boundary is additive. -/
theorem wallSlotEmb_add (k : ℕ) (v w : ℕ → ℝ) :
    wallSlotEmb k (v + w) = wallSlotEmb k v + wallSlotEmb k w := funext fun i => by
  by_cases hi : ∃ q, wallSlot k q = i
  · obtain ⟨q, rfl⟩ := hi
    simp only [Pi.add_apply, wallSlotEmb_apply]
  · simp [wallSlotEmb, extend_apply' _ _ _ hi]

/-- The coordinate across a free boundary is put at the radial coordinate `0`. -/
theorem wallSlotEmb_single_zero (k : ℕ) (a : ℝ) :
    wallSlotEmb k (Pi.single 0 a) = Pi.single 0 a := funext fun i => by
  by_cases hi : ∃ q, wallSlot k q = i
  · obtain ⟨q, rfl⟩ := hi
    rw [wallSlotEmb_apply]
    cases q with
    | zero => rw [wallSlot_zero]
    | succ q => simp [wallSlot, Pi.single_eq_of_ne]
  · rw [wallSlotEmb, extend_apply' _ _ _ hi, Pi.single_eq_of_ne fun h : i = 0 =>
      hi ⟨0, (wallSlot_zero k).trans h.symm⟩]
    rfl

/-- A moved sequence keeps its coordinate across a free boundary. -/
theorem wallSlotEmb_apply_zero (k : ℕ) (v : ℕ → ℝ) : wallSlotEmb k v 0 = v 0 := by
  simpa only [wallSlot_zero] using wallSlotEmb_apply k v 0

/-- A vector of a boundary is determined by its place in the product. -/
theorem productVector_wallSlot_inj (h : k + (n - (k + 1) + 1) = n)
    {z z' : FamilyVector (n - (k + 1) + 1) l}
    (e : productVector (n := n) (wallSlotEmb k) z (0 : PointVector) =
      productVector (wallSlotEmb k) z' 0) : z = z' := by
  have a1 := congrArg (fun x : FamilyVector n l => x.1.1) e
  have a2 := congrArg (fun x : FamilyVector n l => x.2.1) e
  simp only [productVector, Prod.fst_zero, Prod.snd_zero, add_zero] at a1 a2
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (congrArg (fun x : FamilyVector n l => x.1.2.2) e :)))
    (Prod.ext ?_ ?_)
  · exact funext fun i => by simpa [wallSlotEmb_apply] using congrFun a1 (wallSlot k i)
  · exact lastTimes_injective h (1 / 2) (congrArg (fun x : FamilyVector n l => x.1.2.1) e :)
  · exact funext fun i => by simpa [wallSlotEmb_apply] using congrFun a2 (wallSlot k i)
  · exact lastTimes_injective h 0 (congrArg (fun x : FamilyVector n l => x.2.2) e :)

namespace StructuredSingularityDatum

variable (X : StructuredSingularityDatum n (k + 1)) {α : C(ExtSimplex l, X.TopFrame)}
  {S : SmoothingGraph k l} (hS : X.IsSmoothing α S) {c : Fin n → SimplexCategory}
  (φ : c ⟶ morphismIndex n k)

include hS in
/-- A point of a moved fibre comes from one point of the fibre. -/
theorem IsSmoothing.eq_of_mem {j : Fin (k + 1)} {s : ExtSimplex l} {e e' p : PointVector}
    (h : ((s, e), p) ∈ S j) (h' : ((s, e'), p) ∈ S j) : e = e' := by
  obtain ⟨σ, hσ, -, hinj, -, -⟩ := hS.1 j
  rw [hσ] at h h'
  obtain ⟨q, hq, hqe⟩ := h
  obtain ⟨q', hq', hqe'⟩ := h'
  have h1 : q = (s, e) := congrArg Prod.fst hqe
  have h2 : q' = (s, e') := congrArg Prod.fst hqe'
  have h3 : σ q = σ q' := (congrArg Prod.snd hqe :).trans (congrArg Prod.snd hqe' :).symm
  have := hinj hq hq' (Prod.ext (by rw [h1, h2]) h3)
  rw [h1, h2] at this
  exact congrArg Prod.snd this

/-- The boundary of a bordism with free boundary has no component across it. -/
theorem boundary_zero {d : ℕ} {K : Fin (d + 1) → ℕ}
    (p : (halfIntervalEnd d).datum.toShape.Tuple m K l) (β : Fin m) :
    ∀ z ∈ p.1.2 (Fin.succ 0) β, z.1.1.1 0 = 0 ∧ z.1.2.1 0 = 0 := fun z hz =>
  p.2.2.1 (Fin.succ 0) β z hz 0 fun h => by
    rcases h with h | ⟨h, -⟩
    · exact absurd h (Nat.not_lt_zero 0)
    · exact absurd h (by omega)

/-- Near the free boundary the product is the boundary plus the cones on the moved fibres. -/
theorem exists_isCollared_productTop
    (p : (halfIntervalEnd (n - (k + 1))).datum.toShape.Tuple m
      (fun q => (c (lastDirection X.length_eq q)).len) l)
    (β : Fin m) (j : Fin (k + 1)) :
    ∃ ε : (Fin n → ℝ) × ExtSimplex l → ℝ,
      ContinuousOn ε (boxFamily (productIntervals X.length_eq φ p.1.1)) ∧
      (∀ q ∈ boxFamily (productIntervals X.length_eq φ p.1.1), 0 < ε q) ∧
      X.toStructuredShape.IsCollared (Fin.last k) j ε (X.productTop α (p.1.2 1 β))
        (X.productStratum α S (wallSlotEmb k) (shiftInf 0) (p.1.2 0 β) j)
        (productTopWall S ((fun z => z.1) '' p.1.2 1 β) j) := by
  obtain ⟨ε₀, hc, hpos, hε⟩ := p.2.2.2 0 0 β
  let late : (Fin n → ℝ) × ExtSimplex l → (Fin (n - (k + 1) + 1) → ℝ) × ExtSimplex l :=
    fun q => (fun i => q.1 (lastDirection X.length_eq i), q.2)
  have hlate : ∀ (c' : ℝ) (t : Fin (n - (k + 1) + 1) → ℝ) (s : ExtSimplex l),
      late (lastTimes n k c' t, s) = (t, s) := fun c' t s =>
    Prod.ext (funext fun i => lastTimes_lastDirection X.length_eq c' t i) rfl
  refine ⟨fun q => ε₀ (late q), hc.comp ((continuous_pi fun i =>
      (continuous_apply _).comp continuous_fst).prodMk continuous_snd).continuousOn
      fun q hq => boxFamily_of_productIntervals X.length_eq φ _ hq,
    fun q hq => hpos _ (boxFamily_of_productIntervals X.length_eq φ _ hq), fun z hz => ?_⟩
  have hr : radialCoord (k + 1) ((Fin.last k : Fin (k + 1)) : ℕ) = 0 := by simp [radialCoord]
  rw [hr] at hz
  constructor
  · rintro ⟨zN, hN, e, q, hq, h1, hlink⟩
    have hlt : zN.1.1.1 (radialCoord 1 0) < ε₀ zN.1.1.2 := by
      rw [h1] at hz
      change wallSlotEmb k zN.1.1.1 0 + 0 < ε₀ (late (lastTimes n k (1 / 2) zN.1.1.2.1, _)) at hz
      rw [hlate, add_zero, wallSlotEmb_apply_zero] at hz
      exact hz
    obtain ⟨zH, hH, a, b, ha, e1, e2, e3⟩ :=
      (mem_coneGraph_halfIntervalEnd_iff _ _).1 ((hε zN hlt).1 hN)
    have et : zN.1.1.2 = zH.1.1.2 := by rw [e1]
    have ev : zN.1.2.2 = zH.1.2.2 := by rw [e2]
    rw [e3, et] at hlink
    refine ⟨(productVector (wallSlotEmb k) zH.1 0, ⟨(α zH.1.1.2.2).proj,
        (α zH.1.1.2.2).basis.repr.symm zH.2.snd⟩), ⟨zH, hH, rfl, rfl⟩,
      ((e, (b, ⟨(α zH.1.1.2.2).proj, (α zH.1.1.2.2).basis.repr.symm zH.2.snd⟩)), z.2),
      hlink, (wallSlotEmb k zH.1.1.1 + shiftInf 0 q.1, wallSlotEmb k zH.1.2.1 + shiftInf 0 q.2),
      ⟨zH.1, ⟨zH, hH, rfl⟩, q, et ▸ hq, rfl, rfl⟩, a, b, ha, rfl, ?_, ?_, rfl⟩
    · rw [h1, hr]
      refine Prod.ext ?_ ?_
      · show wallSlotEmb k zN.1.1.1 + _ = _
        rw [e1, wallSlotEmb_add, wallSlotEmb_single_zero]
        exact add_assoc _ _ _
      · show (lastTimes n k (1 / 2) zN.1.1.2.1, zN.1.1.2.2) = _
        rw [et]
        rfl
    · rw [h1, hr]
      refine Prod.ext ?_ ?_
      · show wallSlotEmb k zN.1.2.1 + _ = _
        rw [e2, wallSlotEmb_add, wallSlotEmb_single_zero]
        exact add_assoc _ _ _
      · show lastTimes n k 0 zN.1.2.2 = _
        rw [ev]
        rfl
  · rintro ⟨zS, ⟨zH, hH, s1, s2⟩, zE, hE, pw, ⟨q, ⟨zH', hH', hqz⟩, pp, hpp, w1, w2⟩, a, b, ha,
      hv, e1, e2, e3⟩
    have hq : q = zH.1 := productVector_wallSlot_inj X.length_eq (w1.symm.trans s1)
    subst hq
    change zE.1.2 = _ at hv
    change pw = _ at w2
    rw [hr] at e1 e2
    obtain ⟨h00, h01⟩ := boundary_zero p β zH hH
    let val := (CobordismProgram.halfIntervalFrame (n - (k + 1))).repr.symm
      (WithLp.toLp 2 (linkDirection (n - (k + 1) + 1) 0 b zH.2.snd))
    let zN : (halfIntervalEnd (n - (k + 1))).datum.toShape.Graph 0 l :=
      (((Pi.single 0 a + zH.1.1.1, zH.1.1.2), (Pi.single 0 b + zH.1.2.1, zH.1.2.2)),
        ⟨WithTopology.toTopology ⊥ (Link.regularLabel 0), val⟩)
    have hlt : zN.1.1.1 (radialCoord 1 0) < ε₀ zN.1.1.2 := by
      rw [e1, s1, w2] at hz
      change (Pi.single 0 a : ℕ → ℝ) 0 + (wallSlotEmb k zH.1.1.1 0 + 0) <
        ε₀ (late (lastTimes n k (1 / 2) zH.1.1.2.1, zH.1.1.2.2)) at hz
      rw [hlate, wallSlotEmb_apply_zero, h00] at hz
      show (Pi.single 0 a : ℕ → ℝ) 0 + zH.1.1.1 0 < ε₀ zH.1.1.2
      rw [h00]
      simpa using hz
    have hN : zN ∈ p.1.2 0 β := (hε zN hlt).2 ((mem_coneGraph_halfIntervalEnd_iff _ _).2
      ⟨zH, hH, a, b, ha, rfl, rfl, splitLast_halfIntervalFrame b zH.2.snd⟩)
    refine ⟨zN, hN, zE.1.1, pp, hpp, ?_, ?_⟩
    · refine Prod.ext (e1.trans ?_) (e2.trans ?_)
      · rw [w2, s1]
        refine Prod.ext ?_ rfl
        show Pi.single 0 a + (wallSlotEmb k zH.1.1.1 + shiftInf 0 pp.1) =
          wallSlotEmb k (Pi.single 0 a + zH.1.1.1) + shiftInf 0 pp.1
        rw [wallSlotEmb_add, wallSlotEmb_single_zero]
        exact (add_assoc _ _ _).symm
      · rw [w2, s1]
        refine Prod.ext ?_ rfl
        show Pi.single 0 b + (wallSlotEmb k zH.1.2.1 + shiftInf 0 pp.2) =
          wallSlotEmb k (Pi.single 0 b + zH.1.2.1) + shiftInf 0 pp.2
        rw [wallSlotEmb_add, wallSlotEmb_single_zero]
        exact (add_assoc _ _ _).symm
    · have hval : splitLast zN.2.snd = (b, zH.2.snd) := splitLast_halfIntervalFrame b zH.2.snd
      rw [hval, e3]
      have : zE.1 = (zE.1.1, (b, (⟨(α zH.1.1.2.2).proj,
          (α zH.1.1.2.2).basis.repr.symm zH.2.snd⟩ : X.topBundle.Total))) :=
        Prod.ext rfl (hv.trans (Prod.ext rfl s2))
      exact this ▸ hE

include hS in
/-- Near a corner inside the fibres the identification along the free boundary agrees with those
inside the fibres, given that the move commutes there with small radial translations. -/
theorem exists_isNested_productTop
    (p : (halfIntervalEnd (n - (k + 1))).datum.toShape.Tuple m
      (fun q => (c (lastDirection X.length_eq q)).len) l)
    (β : Fin m) (i : Fin k) (j : Fin ((i : ℕ) + 1)) {ε : ExtSimplex l → ℝ} (hc : Continuous ε)
    (hpos : ∀ s, 0 < ε s)
    (hrad : ∀ s (eS e' e q : PointVector),
      ((((α s).proj, eS), e'), e) ∈ X.linkWall (Fin.last k) i j →
      ((s, e), q) ∈ S (j.castLE (Nat.succ_le_succ i.isLt.le)) → ∀ a b : ℝ, 0 ≤ a → a < ε s →
        ((s, (Pi.single (radialCoord k i) a + e.1, Pi.single (radialCoord k i) b + e.2)),
          (Pi.single (radialCoord k i) a + q.1, Pi.single (radialCoord k i) b + q.2)) ∈
            S (j.castLE (Nat.succ_le_succ i.isLt.le))) :
    ∃ ε : (Fin n → ℝ) × ExtSimplex l → ℝ,
      ContinuousOn ε (boxFamily (productIntervals X.length_eq φ p.1.1)) ∧
      (∀ q ∈ boxFamily (productIntervals X.length_eq φ p.1.1), 0 < ε q) ∧
      X.toStructuredShape.IsNested (Fin.last k) i j ε (X.productTop α (p.1.2 1 β))
        (productTopWall S ((fun z => z.1) '' p.1.2 1 β)
          (j.castLE (Nat.succ_le_succ i.isLt.le)))
        (productTopWall S ((fun z => z.1) '' p.1.2 1 β) i.succ)
        (X.productWall α S (wallSlotEmb k) (shiftInf 0) ((fun z => z.1) '' p.1.2 0 β) i j) := by
  refine ⟨fun q => ε q.2, (hc.comp continuous_snd).continuousOn, fun q _ => hpos _, ?_⟩
  rintro zS ⟨zH, hH, s1, s2⟩ eS heS y e' pw p' a a' b b' ha ha1 ha' ha'1 hv
    ⟨q, ⟨zH', hH', hqz⟩, pS, hpS, w1, w2⟩ ⟨q₁, hq₁, eS₁, pS₁, e, p₀, hS₁, hwall, hp₀, v1, v2⟩ hq'
  have hr : radialCoord (k + 1) ((Fin.last k : Fin (k + 1)) : ℕ) = 0 := by simp [radialCoord]
  simp only [hr] at v1 ⊢
  obtain rfl : q = zH.1 := productVector_wallSlot_inj X.length_eq (w1.symm.trans s1)
  change y = _ at w2
  change pw = _ at v2
  have hfree := (hS.1 _).apply_bodySlot hpS
  have hfree₁ := (hS.1 _).apply_bodySlot hS₁
  have a1 := congrArg (fun x : FamilyVector n l => x.1.1) v1
  have a2 := congrArg (fun x : FamilyVector n l => x.2.1) v1
  simp only [productVector, w2] at a1 a2
  rw [← add_assoc, ← wallSlotEmb_single_zero k a, ← wallSlotEmb_add] at a1
  rw [← add_assoc, ← wallSlotEmb_single_zero k b, ← wallSlotEmb_add] at a2
  obtain ⟨f1, g1⟩ := wallSlotEmb_add_shiftInf_inj (fun i => (hfree i).1)
    (fun i => (hfree₁ i).1) a1
  obtain ⟨f2, g2⟩ := wallSlotEmb_add_shiftInf_inj (fun i => (hfree i).2)
    (fun i => (hfree₁ i).2) a2
  obtain rfl : pS = pS₁ := Prod.ext g1 g2
  have hs : q₁.1.2.2 = zH.1.1.2.2 := by
    have := congrArg (fun x : FamilyVector n l => x.1.2.2) v1
    exact this.symm.trans (by rw [s1]; rfl)
  rw [hs] at hS₁ hwall hp₀
  obtain rfl : eS.1.1 = eS₁ := hS.eq_of_mem X hpS hS₁
  obtain rfl : p' = e := by
    obtain ⟨F, hF, -⟩ := (X.isLinkBundle (Fin.last k)).2.1 i j
    have h1 := hq'
    rw [s2] at h1
    change _ ∈ X.linkWall (Fin.last k) i j at h1
    rw [show X.linkWall (Fin.last k) i j = _ from hF] at h1 hwall
    obtain ⟨u, -, hu⟩ := h1
    obtain ⟨u', -, hu'⟩ := hwall
    have e1 : u = u' := (congrArg Prod.fst hu :).trans (congrArg Prod.fst hu' :).symm
    exact (congrArg Prod.snd hu :).symm.trans (e1 ▸ congrArg Prod.snd hu')
  have ha'2 : a' < ε zH.1.1.2.2 := by
    have := ha'1
    rw [s1] at this
    exact this
  refine ⟨zH.1, ⟨zH, hH, rfl⟩, _, hrad _ _ _ _ _ hwall hp₀ a' b' ha' ha'2, s1, ?_⟩
  have hi : (i : ℕ) < k := i.isLt
  refine Prod.ext ?_ ?_
  · show Pi.single (radialCoord (k + 1) i) a' + pw.1 - Pi.single 0 a =
      wallSlotEmb k zH.1.1.1 + shiftInf 0 (Pi.single (radialCoord k i) a' + p₀.1)
    rw [v2]
    dsimp only
    rw [← f1, wallSlotEmb_add, wallSlotEmb_single_zero, ← single_radial_add_shiftInf hi]
    abel
  · show Pi.single (radialCoord (k + 1) i) b' + pw.2 - Pi.single 0 b =
      wallSlotEmb k zH.1.2.1 + shiftInf 0 (Pi.single (radialCoord k i) b' + p₀.2)
    rw [v2]
    dsimp only
    rw [← f2, wallSlotEmb_add, wallSlotEmb_single_zero, ← single_radial_add_shiftInf hi]
    abel

end StructuredSingularityDatum

end CobordismSingularities
