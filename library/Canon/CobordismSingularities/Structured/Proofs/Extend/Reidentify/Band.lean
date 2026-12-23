import Canon.CobordismSingularities.Structured.Proofs.Extend.BandFacts
import Canon.CobordismSingularities.Structured.Proofs.Extend.Flat
import Canon.CobordismSingularities.Structured.Proofs.Extend.WallFacts

/-!
# The vectors of a flat bordism in the bands

In a band of a flat bordism a stratum consists of the moved vectors of the wall with the values of
the link, and at a corner of two bands the two descriptions agree.

## Main results

* `CobordismSingularities.Extend.mem_strata_bandVector_iff`: the values in a band.
* `CobordismSingularities.Extend.exists_eq_bandVector`: the vectors of a band.
* `CobordismSingularities.Extend.exists_bandVector_corner`: the corners.
-/

open Function HigherBord Set

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m l : ℕ} {K : Fin n → ℕ} {X : StructuredShape n k} {p : X.Tuple m K l} {i : Fin k}
  {j : Fin ((i : ℕ) + 1)} {β : Fin m} {q q' : FamilyVector n l × PointVector} {W a b a' b' : ℝ}

/-- The coordinates of the stratum. -/
theorem bandVector_apply_of_mem (hq : q ∈ wallSource p i j β) (a b : ℝ) {c : ℕ}
    (hc : c ∈ stratumCoords k ((i : ℕ) + 1)) (hne : c ≠ radialCoord k i) :
    (bandVector p i j β q a b).1.1 c = q.1.1.1 c ∧
      (bandVector p i j β q a b).2.1 c = q.1.2.1 c := by
  obtain ⟨h1, h2, -, -⟩ := wallFun_proj hq
  rw [← h1, ← h2, indicator_of_mem hc, indicator_of_mem hc]
  simp [bandVector, setCoord, wallImage, update_of_ne hne]

/-- In the band a vector has the value of the link. -/
theorem mem_strata_bandVector_iff (hflat : IsFlat W p) (hq : q ∈ wallSource p i j β)
    (ha : 0 ≤ a) (haW : a < W)
    {v : (X.bundle (j.castLE (Nat.succ_le_succ i.isLt.le))).Total} :
    (bandVector p i j β q a b, v) ∈ p.strata (j.castLE (Nat.succ_le_succ i.isLt.le)) β ↔
      ∃ zS ∈ p.strata i.succ β, zS.1 = q.1 ∧ ((q.2, (b, zS.2)), v) ∈ X.link i j := by
  have hz : (bandVector p i j β q a b).1.1 (radialCoord k i) < W := by
    rw [(bandVector_radial q a b).1]
    exact haW
  refine (hflat.collared i j β (bandVector p i j β q a b, v) hz).trans ⟨?_, ?_⟩
  · rintro ⟨zS, hS, ⟨⟨e, c⟩, v'⟩, hE, y, hy, a', b', -, hc, e1, e2, e3⟩
    obtain ⟨hq', rfl⟩ := mem_walls_iff.1 hy
    change c = (b', zS.2) at hc
    subst hc
    change v = v' at e3
    subst e3
    obtain ⟨e4, -, rfl⟩ := bandVector_injective hq hq'
      ((Prod.ext e1 e2).trans (bandVector_eq hq' a' b').symm)
    exact ⟨zS, hS, (congrArg Prod.fst e4).symm, by
      rw [show q.2 = e from congrArg Prod.snd e4]
      exact hE⟩
  · rintro ⟨zS, hS, e1, hE⟩
    refine ⟨zS, hS, _, hE, wallFun p i j β q, ?_, a, b, ha, rfl, ?_, ?_, rfl⟩
    · rw [show (zS.1, ((q.2, (b, zS.2)), v).1.1) = q from Prod.ext e1 rfl]
      exact mem_walls_iff.2 ⟨hq, rfl⟩
    · rw [e1]
      exact congrArg Prod.fst (bandVector_eq hq a b)
    · rw [e1]
      exact congrArg Prod.snd (bandVector_eq hq a b)

/-- Moved vectors of the wall are vectors of the stratum. -/
theorem bandVector_mem (hflat : IsFlat W p) (hreg : IsRegularLink X i j)
    (hq : q ∈ wallSource p i j β) (ha : 0 ≤ a) (haW : a < W) (b : ℝ) :
    bandVector p i j β q a b ∈
      Prod.fst '' p.strata (j.castLE (Nat.succ_le_succ i.isLt.le)) β := by
  obtain ⟨zS, hS, zE, hE, hx, rfl⟩ := id hq
  obtain ⟨v, hv⟩ := hreg.full zE hE b zS.2 hx.symm
  exact ⟨_, (mem_strata_bandVector_iff hflat hq ha haW).2 ⟨zS, hS, rfl, hv⟩, rfl⟩

/-- A vector of the stratum in the band is a moved vector of the wall. -/
theorem exists_eq_bandVector (hflat : IsFlat W p) {y : FamilyVector n l}
    (hy : y ∈ Prod.fst '' p.strata (j.castLE (Nat.succ_le_succ i.isLt.le)) β)
    (hlt : y.1.1 (radialCoord k i) < W) :
    ∃ q ∈ wallSource p i j β, 0 ≤ y.1.1 (radialCoord k i) ∧
      y = bandVector p i j β q (y.1.1 (radialCoord k i)) (y.2.1 (radialCoord k i)) := by
  obtain ⟨z, hz, rfl⟩ := hy
  obtain ⟨zS, hS, zE, hE, y, hy, a, b, ha, -, e1, e2, -⟩ := (hflat.collared i j β z hlt).1 hz
  obtain ⟨hq, rfl⟩ := mem_walls_iff.1 hy
  have e : z.1 = bandVector p i j β (zS.1, zE.1.1) a b :=
    (Prod.ext e1 e2).trans (bandVector_eq hq a b).symm
  have hrad := bandVector_radial (p := p) (β := β) (i := i) (j := j) (zS.1, zE.1.1) a b
  rw [← e] at hrad
  exact ⟨_, hq, hrad.1 ▸ ha, by rw [hrad.1, hrad.2]; exact e⟩

/-- **Corners.** A vector of the wall of codimension `i' + 1` over a vector in the band of the wall
of codimension `i + 1`, moved, is a moved vector of the latter, over the vector that the
identification inside the link gives. -/
theorem exists_bandVector_corner (hflat : IsFlat W p) {i' : Fin (i : ℕ)}
    {j' : Fin ((i' : ℕ) + 1)}
    (hq : q ∈ wallSource p i i'.succ β) (ha : 0 ≤ a) (haW : a < W) {e : PointVector}
    (he : (bandVector p i i'.succ β q a b, e) ∈ wallSource p (i'.castLE i.isLt.le) j' β)
    (hlw : ∀ eS ∈ X.link i i'.succ, ∀ e' : PointVector,
      (eS.2.proj, e') ∈ X.linkVectors (i'.castLE i.isLt.le) j' →
        ∃ y, (((eS.1.2.2.proj, eS.1.1), e'), y) ∈ X.linkWall i i' j') :
    ∃ p' : PointVector, (∃ zS ∈ p.strata i.succ β, zS.1 = q.1 ∧
        (((zS.2.proj, q.2), e), p') ∈ X.linkWall i i' j') ∧
      ∀ a' b' : ℝ, 0 ≤ a' → a' < W →
        (q.1, (Pi.single (radialCoord i i') a' + p'.1, Pi.single (radialCoord i i') b' + p'.2)) ∈
            wallSource p i (j'.castLE (Nat.succ_le_succ i'.isLt.le)) β ∧
          bandVector p (i'.castLE i.isLt.le) j' β (bandVector p i i'.succ β q a b, e) a' b' =
            bandVector p i (j'.castLE (Nat.succ_le_succ i'.isLt.le)) β
              (q.1, (Pi.single (radialCoord i i') a' + p'.1,
                Pi.single (radialCoord i i') b' + p'.2)) a b := by
  obtain ⟨zy, hzy, e1, hev⟩ := mem_wallSource_iff.1 he
  change zy.1 = bandVector p i i'.succ β q a b at e1
  obtain ⟨zy₁, zy₂⟩ := zy
  change zy₁ = _ at e1
  subst e1
  obtain ⟨zS, hS, hS1, hlink⟩ := (mem_strata_bandVector_iff (j := i'.succ) hflat hq ha haW).1 hzy
  obtain ⟨p', hp'⟩ := hlw _ hlink e hev
  refine ⟨p', ⟨zS, hS, hS1, hp'⟩, fun a' b' ha' ha'W => ?_⟩
  have hq1 : q = (zS.1, ((q.2, (b, zS.2)), zy₂).1.1) := Prod.ext hS1.symm rfl
  have hy : ((zS.1, ((q.2, (b, zS.2)), zy₂).1.1), wallFun p i i'.succ β q) ∈
      p.walls i i'.succ β := by
    rw [← hq1]
    exact mem_walls_iff.2 ⟨hq, rfl⟩
  have hpw : ((((Pi.single (radialCoord k i) a + (wallFun p i i'.succ β q).1, zS.1.1.2),
      (Pi.single (radialCoord k i) b + (wallFun p i i'.succ β q).2, zS.1.2.2)), e),
      wallFun p (i'.castLE i.isLt.le) j' β (bandVector p i i'.succ β q a b, e)) ∈
      p.walls (i'.castLE i.isLt.le) j' β := by
    rw [hS1, ← bandVector_eq hq]
    exact mem_walls_iff.2 ⟨he, rfl⟩
  obtain ⟨hq3, h3⟩ := mem_walls_iff.1
    (hflat.nested i i' j' β zS hS _ hlink _ e _ p' a a' b b' ha haW ha' ha'W rfl hy hpw hp')
  rw [hS1] at hq3 h3
  refine ⟨hq3, ?_⟩
  rw [bandVector_eq he, bandVector_eq hq3, h3]
  simp [bandVector, setCoord, wallImage]

end CobordismSingularities.Extend
