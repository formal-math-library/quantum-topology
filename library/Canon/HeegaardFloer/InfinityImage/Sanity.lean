/-
Tests for the natural map to the plus flavour and the bottom of the tower.
-/
import Canon.HeegaardFloer.InfinityImage
import Canon.HeegaardFloer.InfinityImage.Homology.Sanity
import Canon.HeegaardFloer.InfinityImage.Witnesses.TwoBigons
import Canon.HeegaardFloer.InfinityImage.Witnesses.TwoWaves
import Canon.HeegaardFloer.Invariance.Sanity
import Canon.HeegaardFloer.RelativeGrading.Sanity
import Canon.HeegaardFloer.TorsionStructure.Sanity
import Canon.Lemmas.FloerTheory.CorrectionTermTests.Choice
import Canon.Lemmas.FloerAnalysis.Flavours.LevelExact
import Canon.Lemmas.HeegaardFloer.DiagramTower
import Canon.Lemmas.HeegaardFloer.TorsionChernClass
import Canon.Lemmas.HeegaardFloer.TowerKernel
import Canon.Lemmas.FurtherNotions.GenusZeroCounts
import Canon.Manifold3.RationalHomologySphere.Sanity
import Mathlib.Tactic

/-!
# Tests for the natural map `π` and the bottom of the tower

* `HF⁺` and `HF^∞` are the sums of their parts, `U` lowers the degree by two, `π` keeps it and has
  one value at each class.  It is a linear map of the exact triangle with `HF⁻`, and its image is a
  kernel there.
* When `HF^∞` is `ℤ[U, U⁻¹]` there is exactly one bottom `d`, and the greatest degree of a class
  that `π` kills, the source's `d⁻`, is `d - 2`.
* On a rational homology sphere the bottom is the source's: the least degree of an element of
  infinite order of `HF⁺` that is a value of `π`.
* For the counts of a diagram modulo two the pieces are the parts of a degree of the homologies of
  the flavours `+` and `∞`.
* On the diagram of genus zero the parts of `HF⁺` go up from the degree of the generator and those
  of `HF^∞` go both ways, `π` kills the class of `[x, -1]` and keeps that of `[x, 0]`, and the
  bottom of the tower is the degree of the generator; without a generator there is none.
* On a diagram of the three-sphere with three generators the parts of `HF⁺(S³)` and `HF^∞(S³)` are
  those of the source, every class of `HF⁺(S³)` is a value of `π`, and the bottom of the tower is
  zero in each absolute grading.  With two of the generators alone the lowest class of `HF⁺` has
  infinite order, but it is not a value of `π` and gives no bottom.
* On a diagram of `S² × S¹` the parts of `HF⁺` and `HF^∞` and the least degree in the definition of
  the bottom are computed for two systems of orientations; for one of them the lowest class has
  order two and there is no such degree.  As `S² × S¹` is no rational homology sphere, no number is
  a bottom there.
* For any complex of levels a torsion class below a tower, or a class below it outside the image of
  `π`, does not move the bottom.
-/

noncomputable section

namespace FloerAnalysis

namespace InfinityImageSanity

open HeegaardFloer HeegaardFloer.PolynomialHomology FlavourLevels
open FloerAnalysis.PolynomialHomology GenusZeroCounts
open scoped Polynomial LaurentPolynomial

section Levels

variable (R : Type*) [CommRing R] (G : Type*)

open Classical in
/-- The map that sends `[x, i]` to `[x, i + e]`, or to zero when that is no level of the target. -/
private def levelShift (e : ℤ) (L L' : Set ℤ) : (G × L →₀ R) →ₗ[R] (G × L' →₀ R) :=
  Finsupp.linearCombination R fun p : G × L =>
    if h : (p.2 : ℤ) + e ∈ L' then Finsupp.single (p.1, ⟨(p.2 : ℤ) + e, h⟩) 1 else 0

variable {R G} {L L' L'' : Set ℤ} {c : G → G → ℤ → R}

open Classical in
/-- A coordinate of a shifted chain. -/
private theorem levelShift_apply (e : ℤ) (v : G × L →₀ R) (x : G) (k : L') :
    levelShift R G e L L' v (x, k) =
      if h : (k : ℤ) - e ∈ L then v (x, ⟨(k : ℤ) - e, h⟩) else 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]; split_ifs <;> simp
  | single p r =>
    obtain ⟨u, i⟩ := p
    simp only [levelShift, Finsupp.linearCombination_single]
    by_cases he : (i : ℤ) + e = k
    · have hk : (k : ℤ) - e ∈ L := by rw [← he, add_sub_cancel_right]; exact i.2
      have hi : (i : ℤ) + e ∈ L' := he ▸ k.2
      have e₁ : (⟨(i : ℤ) + e, hi⟩ : L') = k := Subtype.ext he
      have e₂ : (⟨(k : ℤ) - e, hk⟩ : L) = i := Subtype.ext (show (k : ℤ) - e = i by omega)
      rw [dif_pos hi, dif_pos hk, e₁, e₂, Finsupp.smul_single, smul_eq_mul, mul_one]
      simp [Finsupp.single_apply]
    · have hL : (if h : (k : ℤ) - e ∈ L then Finsupp.single (u, i) r (x, ⟨(k : ℤ) - e, h⟩)
          else 0) = 0 := by
        by_cases h : (k : ℤ) - e ∈ L
        · rw [dif_pos h]
          refine Finsupp.single_eq_of_ne fun h' => he ?_
          have h₂ : (k : ℤ) - e = i := congrArg (fun p : G × L => (p.2 : ℤ)) h'
          omega
        · rw [dif_neg h]
      refine Eq.trans ?_ hL.symm
      by_cases h : (i : ℤ) + e ∈ L'
      · rw [dif_pos h, Finsupp.smul_apply, Finsupp.single_eq_of_ne, smul_zero]
        intro h'
        have h₂ : (k : ℤ) = i + e := congrArg (fun p : G × L' => (p.2 : ℤ)) h'
        exact he h₂.symm
      · rw [dif_neg h, smul_zero, Finsupp.zero_apply]

open Classical in
/-- The coordinate of a chain at `[x, n]`, zero when `n` is no level. -/
private def levelCoordinate (v : G × L →₀ R) (x : G) (n : ℤ) : R :=
  if h : n ∈ L then v (x, ⟨n, h⟩) else 0

private theorem apply_eq_levelCoordinate (v : G × L →₀ R) (x : G) (k : L) :
    v (x, k) = levelCoordinate v x k := by
  simp [levelCoordinate]

open Classical in
/-- A coordinate of a chain that is shifted twice. -/
private theorem levelShift_levelShift_apply (e e' : ℤ) (v : G × L →₀ R) (x : G) (k : L'') :
    levelShift R G e' L' L'' (levelShift R G e L L' v) (x, k) =
      if (k : ℤ) - e' ∈ L' ∧ (k : ℤ) - e' - e ∈ L then
        levelCoordinate v x ((k : ℤ) - e' - e) else 0 := by
  rw [levelShift_apply]
  by_cases h : (k : ℤ) - e' ∈ L'
  · rw [dif_pos h]
    have key := levelShift_apply e v x (⟨(k : ℤ) - e', h⟩ : L')
    by_cases h' : (k : ℤ) - e' - e ∈ L
    · rw [if_pos (And.intro h h')]
      exact key
    · rw [if_neg (fun H : (k : ℤ) - e' ∈ L' ∧ (k : ℤ) - e' - e ∈ L => h' H.2)]
      exact key.trans (dif_neg h')
  · rw [dif_neg h, if_neg (fun H : (k : ℤ) - e' ∈ L' ∧ (k : ℤ) - e' - e ∈ L => h H.1)]

/-- `U` is the shift by minus one. -/
private theorem lowerLevel_eq : lowerLevel R G L = levelShift R G (-1) L L := by
  refine Finsupp.lhom_ext fun p r => ?_
  simp only [lowerLevel, levelShift, Finsupp.linearCombination_single]
  by_cases h : (p.2 : ℤ) - 1 ∈ L
  · rw [dif_pos h, dif_pos (show (p.2 : ℤ) + -1 ∈ L by rwa [← sub_eq_add_neg])]
    rfl
  · rw [dif_neg h, dif_neg (show (p.2 : ℤ) + -1 ∉ L by rwa [← sub_eq_add_neg])]

/-- A coordinate of the differential on a generator. -/
private theorem levelDifferential_single_apply [Finite G]
    (hfin : ∀ x y, ∀ i ∈ L, {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite) (x : G) (i : L) (r : R)
    (y : G) (k : L) :
    levelDifferential c L (Finsupp.single (x, i) r) (y, k) = r * c x y ((i : ℤ) - k) := by
  have hs : (Function.support fun p : G × L =>
      Finsupp.single p (c x p.1 ((i : ℤ) - p.2))).Finite := by
    refine Set.Finite.subset ((((Set.finite_univ (α := G)).prod
      (Set.finite_iUnion fun y => hfin x y i i.2))).preimage
        (f := fun p : G × L => (p.1, (p.2 : ℤ))) ?_) fun p hp =>
      ⟨trivial, Set.mem_iUnion.2 ⟨p.1, p.2.2, fun e => hp (by simp [e])⟩⟩
    exact fun p _ q _ e => Prod.ext (congrArg Prod.fst e :) (Subtype.ext (congrArg Prod.snd e :))
  simp only [levelDifferential, Finsupp.linearCombination_single, Finsupp.smul_apply, smul_eq_mul]
  congr 1
  have := (Finsupp.applyAddHom (y, k)).map_finsum hs
  simp only [Finsupp.applyAddHom_apply] at this
  rw [this, finsum_eq_single _ (y, k) fun p hp => Finsupp.single_eq_of_ne hp.symm,
    Finsupp.single_eq_same]

/-- Finitely many multiplicities make the sums of the differential finite on any levels. -/
private theorem finite_of_finite (hf : ∀ x y, {n | c x y n ≠ 0}.Finite) (L : Set ℤ) (x y : G)
    (i : ℤ) : {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite :=
  ((hf x y).image fun n => i - n).subset fun k hk => ⟨i - k, hk.2, sub_sub_cancel _ _⟩

/-- A shift is a chain map when no arrow runs from a discarded level to a kept one. -/
private theorem levelShift_levelDifferential [Finite G]
    (hfin : ∀ x y, ∀ i ∈ L, {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite)
    (hfin' : ∀ x y, ∀ i ∈ L', {k | k ∈ L' ∧ c x y (i - k) ≠ 0}.Finite)
    (hneg : ∀ x y n, n < 0 → c x y n = 0) (e : ℤ)
    (h : ∀ i ∈ L, ∀ k ∈ L', (k - e ∈ L ↔ i + e ∈ L') ∨ i + e < k) (v : G × L →₀ R) :
    levelShift R G e L L' (levelDifferential c L v) =
      levelDifferential c L' (levelShift R G e L L' v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single p r =>
    obtain ⟨x, i⟩ := p
    refine Finsupp.ext fun ⟨y, k⟩ => ?_
    rw [levelShift_apply]
    by_cases hi : (i : ℤ) + e ∈ L'
    · have hs : levelShift R G e L L' (Finsupp.single (x, i) r) =
          Finsupp.single (x, (⟨(i : ℤ) + e, hi⟩ : L')) r := by
        simp only [levelShift, Finsupp.linearCombination_single]
        rw [dif_pos hi, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hs, levelDifferential_single_apply hfin']
      by_cases hk : (k : ℤ) - e ∈ L
      · rw [dif_pos hk, levelDifferential_single_apply hfin]
        exact congrArg (fun n => r * c x y n)
          (show (i : ℤ) - ((k : ℤ) - e) = (i : ℤ) + e - k by omega)
      · rw [dif_neg hk]
        have hlt : (i : ℤ) + e < k := (h i i.2 k k.2).resolve_left fun h' => hk (h'.2 hi)
        exact (mul_eq_zero_of_right r
          (hneg x y _ (show (i : ℤ) + e - k < 0 by omega))).symm
    · have hs : levelShift R G e L L' (Finsupp.single (x, i) r) = 0 := by
        simp only [levelShift, Finsupp.linearCombination_single]
        rw [dif_neg hi, smul_zero]
      rw [hs, map_zero, Finsupp.zero_apply]
      by_cases hk : (k : ℤ) - e ∈ L
      · rw [dif_pos hk, levelDifferential_single_apply hfin]
        have hlt : (i : ℤ) + e < k := (h i i.2 k k.2).resolve_left fun h' => hi (h'.1 hk)
        exact mul_eq_zero_of_right r
          (hneg x y _ (show (i : ℤ) - ((k : ℤ) - e) < 0 by omega))
      · exact dif_neg hk

/-- On levels without gaps, as those of a flavour, `U` commutes with the differential. -/
private theorem commute_lowerLevel [Finite G] (hL : L.OrdConnected)
    (hfin : ∀ x y, ∀ i ∈ L, {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite)
    (hneg : ∀ x y n, n < 0 → c x y n = 0) :
    Commute (lowerLevel R G L) (levelDifferential c L) := by
  rw [commute_iff_eq]
  refine LinearMap.ext fun v => ?_
  change lowerLevel R G L (levelDifferential c L v) =
    levelDifferential c L (lowerLevel R G L v)
  rw [lowerLevel_eq]
  refine levelShift_levelDifferential hfin hfin hneg (-1) (fun i hi k hk => ?_) v
  rcases lt_or_ge (i + -1) k with h | h
  · exact Or.inr h
  · have h₁ : k - -1 ∈ L := hL.out hk hi ⟨by omega, by omega⟩
    have h₂ : i + -1 ∈ L := hL.out hk hi ⟨by omega, by omega⟩
    exact Or.inl (iff_of_true h₁ h₂)

end Levels

section Graph

variable {R : Type*} [CommRing R] {G : Type*} {c : G → G → ℤ → R}

/-- The projection keeps every coordinate of a level `≥ 0`. -/
theorem plusProjection_apply (v : G × Flavour.infinity.levels →₀ R) (x : G)
    (k : Flavour.plus.levels) :
    plusProjection R G v (x, k) = v (x, ⟨(k : ℤ), trivial⟩) := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single p r =>
    obtain ⟨u, i⟩ := p
    simp only [plusProjection, Finsupp.linearCombination_single]
    split_ifs with h
    · rw [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply, Finsupp.single_apply]
      exact if_congr (by simp [Prod.ext_iff, Subtype.ext_iff]) rfl rfl
    · rw [smul_zero, Finsupp.coe_zero, Pi.zero_apply, Finsupp.single_eq_of_ne]
      intro e
      have : (k : ℤ) = i := congrArg (fun p : G × Flavour.infinity.levels => (p.2 : ℤ)) e
      exact h (this ▸ k.2)

/-- The projection is the shift of the levels by zero. -/
theorem plusProjection_eq_levelShift :
    plusProjection R G = levelShift R G 0 Flavour.infinity.levels Flavour.plus.levels := by
  refine LinearMap.ext fun v => Finsupp.ext fun ⟨x, k⟩ => ?_
  rw [plusProjection_apply, levelShift_apply,
    dif_pos (show (k : ℤ) - 0 ∈ Flavour.infinity.levels from trivial)]
  simp only [sub_zero]

/-- The projection commutes with `U`. -/
theorem plusProjection_lowerLevel (v : G × Flavour.infinity.levels →₀ R) :
    plusProjection R G (lowerLevel R G Flavour.infinity.levels v) =
      lowerLevel R G Flavour.plus.levels (plusProjection R G v) := by
  refine Finsupp.ext fun ⟨x, k⟩ => ?_
  have hk : (0 : ℤ) ≤ k := k.2
  have h : (k : ℤ) - -1 ∈ Flavour.plus.levels := show (0 : ℤ) ≤ _ by omega
  rw [plusProjection_apply, lowerLevel_eq, lowerLevel_eq, levelShift_apply, levelShift_apply,
    dif_pos (show (k : ℤ) - -1 ∈ Flavour.infinity.levels from trivial), dif_pos h,
    plusProjection_apply]

/-- The projection commutes with the polynomials in `U`. -/
theorem plusProjection_aeval (P : R[X]) (v : G × Flavour.infinity.levels →₀ R) :
    plusProjection R G (Polynomial.aeval (lowerLevel R G Flavour.infinity.levels) P v) =
      Polynomial.aeval (lowerLevel R G Flavour.plus.levels) P (plusProjection R G v) := by
  induction P using Polynomial.induction_on generalizing v with
  | C r => simp [Module.algebraMap_end_apply]
  | add p q hp hq => simp [hp, hq]
  | monomial n r ih =>
    rw [pow_succ, ← mul_assoc, map_mul _ _ Polynomial.X, map_mul _ _ Polynomial.X,
      Polynomial.aeval_X, Polynomial.aeval_X, Module.End.mul_apply, Module.End.mul_apply, ih,
      plusProjection_lowerLevel]

/-- `π` sends zero to zero. -/
theorem mapsToPlus_zero : LevelMapsToPlus c 0 0 :=
  ⟨0, 0, rfl, by simp, rfl⟩

/-- `π` is additive. -/
theorem mapsToPlus_add {h h' : (levelHomology c Flavour.infinity.levels)}
    {g g' : (levelHomology c Flavour.plus.levels)}
    (H : LevelMapsToPlus c h g) (H' : LevelMapsToPlus c h' g') : LevelMapsToPlus c (h + h')
        (g + g') := by
  obtain ⟨v, w, rfl, e, rfl⟩ := H
  obtain ⟨v', w', rfl, e', rfl⟩ := H'
  exact ⟨v + v', w + w', rfl, by simp [e, e'], rfl⟩

/-- `π` commutes with the action of the polynomials. -/
theorem mapsToPlus_smul {h : (levelHomology c Flavour.infinity.levels)}
    {g : (levelHomology c Flavour.plus.levels)} (P : R[X])
    (H : LevelMapsToPlus c h g) : LevelMapsToPlus c (P • h) (P • g) := by
  obtain ⟨v, w, rfl, e, rfl⟩ := H
  refine ⟨P • v, P • w, rfl, ?_, rfl⟩
  obtain ⟨a, ha⟩ := (Module.AEval'.of (lowerLevel R G Flavour.infinity.levels)).surjective
    (v : Module.AEval' (lowerLevel R G Flavour.infinity.levels))
  obtain ⟨b, hb⟩ := (Module.AEval'.of (lowerLevel R G Flavour.plus.levels)).surjective
    (w : Module.AEval' (lowerLevel R G Flavour.plus.levels))
  rw [← ha, ← hb] at e
  simp only [LinearEquiv.symm_apply_apply] at e
  rw [Submodule.coe_smul, Submodule.coe_smul, ← ha, ← hb]
  simp [Module.AEval'.of, e, plusProjection_aeval]

/-- The image of `π` is the set of its values. -/
theorem mem_infinityImage_iff (g : (levelHomology c Flavour.plus.levels)) :
    g ∈ levelInfinityImage c ↔ ∃ h, LevelMapsToPlus c h g := by
  refine ⟨fun hg => ?_, fun hg => Submodule.subset_span hg⟩
  induction hg using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact ⟨0, mapsToPlus_zero⟩
  | add x y _ _ hx hy =>
    obtain ⟨h, H⟩ := hx
    obtain ⟨h', H'⟩ := hy
    exact ⟨h + h', mapsToPlus_add H H'⟩
  | smul P x _ hx =>
    obtain ⟨h, H⟩ := hx
    exact ⟨P • h, mapsToPlus_smul P H⟩

/-- The class in `HF⁺` of a cycle. -/
def plusClass (h : Commute (lowerLevel R G Flavour.plus.levels)
    (levelDifferential c Flavour.plus.levels)) (w : G × Flavour.plus.levels →₀ R)
    (hw : levelDifferential c _ w = 0) : (levelHomology c Flavour.plus.levels) :=
  cycleClass h w hw

/-- The class in `HF^∞` of a cycle. -/
def infClass (h : Commute (lowerLevel R G Flavour.infinity.levels)
    (levelDifferential c Flavour.infinity.levels)) (v : G × Flavour.infinity.levels →₀ R)
    (hv : levelDifferential c _ v = 0) : (levelHomology c Flavour.infinity.levels) :=
  cycleClass h v hv

theorem plusClass_eq_zero {h} {w : G × Flavour.plus.levels →₀ R} {hw} :
    plusClass (c := c) h w hw = 0 ↔ w ∈ LinearMap.range (levelDifferential c _) :=
  cycleClass_eq_zero h

theorem C_smul_plusClass_eq_zero {h} {w : G × Flavour.plus.levels →₀ R} {hw} (r : R) :
    Polynomial.C r • plusClass (c := c) h w hw = 0 ↔
      r • w ∈ LinearMap.range (levelDifferential c _) := by
  have e : Polynomial.C r • plusClass (c := c) h w hw =
      plusClass h (r • w) (by rw [map_smul, hw, smul_zero]) := C_smul_cycleClass h r w hw
  rw [e, plusClass_eq_zero]

variable [Finite G] (hf : ∀ x y, {n | c x y n ≠ 0}.Finite) (hneg : ∀ x y n, n < 0 → c x y n = 0)

include hf hneg

theorem commute_infinity :
    Commute (lowerLevel R G Flavour.infinity.levels)
      (levelDifferential c Flavour.infinity.levels) :=
  commute_lowerLevel (L := Flavour.infinity.levels) Set.ordConnected_univ
    (fun x y i _ => finite_of_finite hf _ x y i) hneg

omit hf in
theorem commute_plus :
    Commute (lowerLevel R G Flavour.plus.levels) (levelDifferential c Flavour.plus.levels) :=
  commute_lowerLevel (L := Flavour.plus.levels) Set.ordConnected_Ici
    (fun x y i _ => (Set.finite_Icc 0 i).subset fun k hk =>
      ⟨hk.1, not_lt.1 fun h => hk.2 (hneg x y _ (show i - k < 0 by omega))⟩) hneg

/-- The projection is a chain map. -/
theorem plusProjection_levelDifferential (v : G × Flavour.infinity.levels →₀ R) :
    plusProjection R G (levelDifferential c _ v) =
      levelDifferential c _ (plusProjection R G v) := by
  rw [plusProjection_eq_levelShift]
  refine levelShift_levelDifferential (fun x y i _ => finite_of_finite hf _ x y i)
    (fun x y i _ => finite_of_finite hf _ x y i) hneg 0 (fun i _ k hk => ?_) v
  have h0 : (0 : ℤ) ≤ k := hk
  change ((k : ℤ) - 0 ∈ Set.univ ↔ (0 : ℤ) ≤ i + 0) ∨ i + 0 < k
  simp only [Set.mem_univ, true_iff]
  omega

/-- `π` sends the class of a cycle to that of its part on the levels `≥ 0`, and to nothing
else. -/
theorem mapsToPlus_cycleClass_iff (v : G × Flavour.infinity.levels →₀ R)
    (hv : levelDifferential c _ v = 0) (g : (levelHomology c Flavour.plus.levels)) :
    LevelMapsToPlus c (infClass (commute_infinity hf hneg) v hv) g ↔
      g = plusClass (commute_plus hneg) (plusProjection R G v)
        (by rw [← plusProjection_levelDifferential hf hneg, hv, map_zero]) := by
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, hh, e, rfl⟩
    obtain ⟨v', rfl⟩ := (Module.AEval'.of _).surjective a
    obtain ⟨w, rfl⟩ := (Module.AEval'.of _).surjective b
    simp only [LinearEquiv.symm_apply_apply] at e
    have hv' := (mem_stableCycles (commute_infinity hf hneg)).1 ha
    obtain ⟨u, hu⟩ := sub_mem_range (commute_infinity hf hneg) (hv := hv') (hw := hv) hh
    refine cycleClass_eq (commute_plus hneg)
      (hv := (mem_stableCycles (commute_plus hneg)).1 hb) ⟨plusProjection R G u, ?_⟩
    rw [← plusProjection_levelDifferential hf hneg, hu, map_sub, e]
  · rintro rfl
    exact ⟨⟨_, (mem_stableCycles (commute_infinity hf hneg)).2 hv⟩,
      ⟨_, (mem_stableCycles (commute_plus hneg)).2
        (by rw [← plusProjection_levelDifferential hf hneg, hv, map_zero])⟩, rfl, by simp, rfl⟩

/-- `π` is single valued. -/
theorem mapsToPlus_unique {h : (levelHomology c Flavour.infinity.levels)}
    {g g' : (levelHomology c Flavour.plus.levels)}
    (H : LevelMapsToPlus c h g) (H' : LevelMapsToPlus c h g') : g = g' := by
  obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq (commute_infinity hf hneg) h
  exact ((mapsToPlus_cycleClass_iff hf hneg v hv g).1 H).trans
    ((mapsToPlus_cycleClass_iff hf hneg v hv g').1 H').symm

/-- The part of a cycle on the levels `≥ 0` is its value. -/
theorem mapsToPlus_of_projection (v : G × Flavour.infinity.levels →₀ R)
    (hv : levelDifferential c _ v = 0) (w : G × Flavour.plus.levels →₀ R)
    (hw : levelDifferential c _ w = 0) (h : plusProjection R G v = w) :
    LevelMapsToPlus c (infClass (commute_infinity hf hneg) v hv)
      (plusClass (commute_plus hneg) w hw) := by
  subst h
  exact (mapsToPlus_cycleClass_iff hf hneg v hv _).2 rfl

/-- `π` is defined everywhere. -/
theorem exists_mapsToPlus (h : (levelHomology c Flavour.infinity.levels))
    : ∃ g, LevelMapsToPlus c h g := by
  obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq (commute_infinity hf hneg) h
  exact ⟨_, (mapsToPlus_cycleClass_iff hf hneg v hv _).2 rfl⟩

/-- `π` is a linear map of the exact triangle of `HF⁻`, `HF^∞` and `HF⁺`. -/
theorem exists_exact_levelMapsToPlus
    (hsq : ∀ v, levelDifferential c Flavour.infinity.levels
      (levelDifferential c Flavour.infinity.levels v) = 0) :
    ∃ (i : levelHomology c Flavour.minus.levels →ₗ[R[X]] levelHomology c Flavour.infinity.levels)
      (p : levelHomology c Flavour.infinity.levels →ₗ[R[X]] levelHomology c Flavour.plus.levels)
      (k : levelHomology c Flavour.plus.levels →ₗ[R[X]] levelHomology c Flavour.minus.levels),
      (∀ h, LevelMapsToPlus c h (p h)) ∧
        Function.Exact i p ∧ Function.Exact p k ∧ Function.Exact k i := by
  have hfL := fun (L : Set ℤ) x y i (_ : i ∈ L) =>
    finite_of_finite (c := c) hf L x y i
  have mM : ∀ i : ℤ, i ∈ Flavour.minus.levels ↔ i < 0 := fun i => Iff.rfl
  have mP : ∀ i : ℤ, i ∈ Flavour.plus.levels ↔ 0 ≤ i := fun i => Iff.rfl
  have mI : ∀ i : ℤ, i ∈ Flavour.infinity.levels ↔ True := fun i => Iff.rfl
  refine Exists.elim (PolynomialHomology.exists_exact
    (commute_lowerLevel (L := Flavour.minus.levels) Set.ordConnected_Iio (hfL _) hneg)
    (commute_infinity hf hneg) (commute_plus hneg)
    (levelShift R G 0 Flavour.minus.levels Flavour.infinity.levels)
    (plusProjection R G)
    (levelShift R G 0 Flavour.plus.levels Flavour.infinity.levels)
    (levelShift R G 0 Flavour.infinity.levels Flavour.minus.levels) hsq
    (fun v => levelShift_levelDifferential (hfL _) (hfL _) hneg 0
      (fun i hi k hk => by simp only [mM, mI, iff_true] at hi hk ⊢; omega) v)
    (plusProjection_levelDifferential hf hneg) ?_ plusProjection_lowerLevel ?_ ?_ ?_ ?_)
    fun i ⟨p, k, h₁, h₂, h₃, _, hp⟩ => ⟨i, p, k, fun h => ?_, h₁, h₂, h₃⟩
  case refine_6 =>
    obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq (commute_infinity hf hneg) h
    exact (mapsToPlus_cycleClass_iff hf hneg v hv _).2 (hp v hv)
  all_goals
    intro v
    refine Finsupp.ext fun ⟨x, j⟩ => ?_
    have hj := j.2
    simp only [mM, mP, mI] at hj
    have hv := apply_eq_levelCoordinate v x
    simp only [plusProjection_eq_levelShift, lowerLevel_eq, Finsupp.add_apply, Finsupp.coe_zero,
      Pi.zero_apply, levelShift_levelShift_apply, hv, mM, mP, mI, true_and, and_true, sub_zero,
      sub_neg_eq_add]
    split_ifs
    all_goals first | (exfalso; omega) | skip
    all_goals first | simp only [add_zero, zero_add] | skip
    all_goals first | rfl | (congr 1; omega)

omit hf hneg in
/-- When the homology of the infinity complex is one copy of the Laurent polynomials there is
exactly one bottom, and the greatest degree of a class that `π` kills is two less. -/
theorem exists_isLevelTowerBottom [_root_.IsDomain R] {M : G → ℤ} (H : GradedTower.IsGradedBy c M)
    (a : ℚ) (e : levelHomology c infinityPairLevels ≃ₗ[R[X]] R[T;T⁻¹]) :
    ∃ d, (∀ d', IsLevelTowerBottom c M a d' ↔ d' = d) ∧
      IsGreatest {q : ℚ | ∃ k : ℤ, ∃ h ∈ levelInfinityPiece c M k,
        h ≠ 0 ∧ LevelMapsToPlus c h 0 ∧ q = k + a} (d - 2) := by
  have hn := H.eq_zero_of_neg
  obtain ⟨d, hd, hu⟩ := GradedTower.existsUnique_isTowerBottom H a
    (GradedTower.exists_forall_C_smul_ne_zero e)
  refine ⟨d, fun d' => ⟨hu d', fun h => h ▸ hd⟩, ?_⟩
  obtain ⟨⟨k, g, hg, hgi, hg0, rfl⟩, hmin⟩ := hd
  obtain ⟨h, hh, hhg⟩ := GradedTower.exists_mem_infinityPiece H hg hgi
  have h0 : h ≠ 0 := by
    rintro rfl
    exact hg0 1 one_ne_zero (by rw [mapsToPlus_unique H.finite hn hhg mapsToPlus_zero, smul_zero])
  constructor
  · by_contra hno
    have hle : k + a ≤ (k - 2 : ℤ) + a := hmin ⟨k - 2, (Polynomial.X : R[X]) • g,
      GradedTower.X_smul_mem_piece H Flavour.plus hg, Submodule.smul_mem _ _ hgi, fun r hr hr0 =>
        hno ⟨_, _, GradedTower.monomial_smul_mem_piece H r 1 hh,
          GradedTower.smul_ne_zero_of_equiv e (mul_ne_zero (Polynomial.C_ne_zero.2 hr)
            (pow_ne_zero 1 Polynomial.X_ne_zero)) h0, ?_, ?_⟩, rfl⟩
    · push_cast at hle
      linarith
    · have h1 : (Polynomial.C r * Polynomial.X ^ 1 : R[X]) • g = 0 := by rw [pow_one, mul_smul, hr0]
      exact h1 ▸ mapsToPlus_smul _ hhg
    · push_cast
      ring
  · rintro _ ⟨l, h', hh', h0', hk, rfl⟩
    by_contra hlt
    have hkl : k - 2 < l := by
      by_contra hkl
      have : (l : ℚ) ≤ (k - 2 : ℤ) := by exact_mod_cast not_lt.1 hkl
      push_cast at this
      exact hlt (by linarith)
    have hI := GradedTower.isInternal_piece H Flavour.infinity
    have hX := fun r i {k} {x} => GradedTower.monomial_smul_mem_piece H r i (k := k) (h := x)
    rcases le_or_gt k l with hle | hgt
    · obtain ⟨i, r, s, hs, -, hrs⟩ := GradedTower.exists_monomial_smul_eq e hI hX hh hh' h0 h0' hle
      have h1 := mapsToPlus_smul (Polynomial.C r * Polynomial.X ^ i) hk
      rw [smul_zero, hrs] at h1
      exact hg0 s hs (mapsToPlus_unique H.finite hn (mapsToPlus_smul _ hhg) h1)
    · obtain ⟨i, -, -, -, hi, -⟩ :=
        GradedTower.exists_monomial_smul_eq e hI hX hh' hh h0' h0 hgt.le
      omega

end Graph

section Diagram

open scoped Manifold ContDiff

variable {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- For the counts of a diagram modulo two the modules are the homologies of `+` and `∞`, and,
when the relative grading has no indeterminacy, the pieces their parts of a degree. -/
theorem plusPiece_levelCount (D : AnalyticDiagram o) (J : D.StructurePath)
    (G : Set D.Generator) (hd : D.gradingIndeterminacy G = 0)
    (M : {M : D.Generator → ℤ // D.IsRelativeGrading G M}) (k : ℤ) :
    let c := fun x y : G => levelCount SymmetricProductSpace.mk (Set.range ∘ D.lower)
      (Set.range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct) (y.1 : D.SymProduct)
    levelHomology c Flavour.plus.levels = D.homology J .plus G ∧
      levelHomology c Flavour.infinity.levels = D.homology J .infinity G ∧
      levelPlusPiece c (fun x : G => M.1 x) k = D.homologyDegree J .plus G M k ∧
      levelInfinityPiece c (fun x : G => M.1 x) k = D.homologyDegree J .infinity G M k := by
  have h : ∀ {L : Set ℤ}, levelResidue (L := L) 0 (fun x : G => M.1 x) =
      levelDegree fun x : G => M.1 x := fun {L} => funext fun p => Int.emod_zero _
  refine ⟨rfl, rfl, ?_, ?_⟩ <;>
    rw [AnalyticDiagram.homologyDegree, hd, Nat.cast_zero, Int.emod_zero, h] <;> rfl

/-- When finitely many multiplicities count at each pair, `π` has one value at each class. -/
theorem existsUnique_mapsToPlus (D : AnalyticDiagram o) (or : D.Orientations) (J : D.StructurePath)
    (G : Set D.Generator) [Finite G]
    (hf : ∀ x y, {n | integralCoefficients or J G x y n ≠ 0}.Finite)
    (h : D.integralHomology or J .infinity G) : ∃! g, MapsToPlus or J G h g := by
  have hn : ∀ x y n, n < 0 → integralCoefficients or J G x y n = 0 :=
    fun x y n hn => integralCoefficients_of_neg or J G x y hn
  obtain ⟨g, hg⟩ := exists_mapsToPlus hf hn h
  exact ⟨g, hg, fun g' hg' => mapsToPlus_unique hf hn hg' hg⟩

/-- The image of `π` is the set of its values. -/
theorem mem_infinityImage_diagram (D : AnalyticDiagram o) (or : D.Orientations)
    (J : D.StructurePath) (G : Set D.Generator) (g : D.integralHomology or J .plus G) :
    g ∈ infinityImage or J G ↔ ∃ h, MapsToPlus or J G h g :=
  mem_infinityImage_iff g

/-- `U` lowers the degree of `HF⁺` and of `HF^∞` by two. -/
theorem X_smul_mem_pieces [CompactSpace Y] (D : AnalyticDiagram o) (or : D.Orientations)
    (J : D.StructurePath) (G : Set D.Generator) [Finite G]
    (M : {M : D.Generator → ℤ // D.IsRelativeGrading G M ∧ D.gradingIndeterminacy G = 0})
    (k : ℤ) :
    (∀ g ∈ plusPiece or J G M k,
      (Polynomial.X : ℤ[X]) • g ∈ plusPiece or J G M (k - 2)) ∧
    ∀ h ∈ infinityPiece or J G M k,
      (Polynomial.X : ℤ[X]) • h ∈ infinityPiece or J G M (k - 2) := by
  have H := GradedTower.isGradedBy_integralCoefficients or J M.2.1 M.2.2
  exact ⟨fun g hg => GradedTower.X_smul_mem_piece H Flavour.plus hg,
    fun h hh => GradedTower.X_smul_mem_piece H Flavour.infinity hh⟩

/-- `HF⁺` and `HF^∞` are the direct sums of their parts, and `π` keeps the degree. -/
theorem isInternal_pieces (D : AnalyticDiagram o) (or : D.Orientations) (J : D.StructurePath)
    (G : Set D.Generator) [Finite G]
    (M : {M : D.Generator → ℤ // D.IsRelativeGrading G M ∧ D.gradingIndeterminacy G = 0}) :
    DirectSum.IsInternal (plusPiece or J G M) ∧ DirectSum.IsInternal (infinityPiece or J G M) ∧
      ∀ k, ∀ h ∈ infinityPiece or J G M k, ∀ g,
        MapsToPlus or J G h g → g ∈ plusPiece or J G M k := by
  have H := GradedTower.isGradedBy_integralCoefficients or J M.2.1 M.2.2
  refine ⟨GradedTower.isInternal_piece H Flavour.plus,
    GradedTower.isInternal_piece H Flavour.infinity, fun k h hh g hg => ?_⟩
  obtain ⟨v, hv, hs, rfl⟩ := exists_of_mem_piece (H.commute Flavour.infinity) hh
  obtain rfl := (GradedTower.mapsToPlus_iff H v hv g).1 hg
  refine cycleClass_mem_piece _ ((Finsupp.mem_supported' ℤ _).2 fun ⟨x, i⟩ hi => ?_)
  rw [GradedTower.projection_apply]
  exact (Finsupp.mem_supported' ℤ v).1 hs _ hi

/-- The kernel of `π` is the image of `HF⁻`: when the differential of `CF^∞` squares to zero, a
class goes to zero exactly when it holds a cycle on the pairs `[x, i]` with `i < 0`. -/
theorem mapsToPlus_zero_iff (D : AnalyticDiagram o) (or : D.Orientations) (J : D.StructurePath)
    (G : Set D.Generator) [Finite G]
    (hf : ∀ x y, {n | integralCoefficients or J G x y n ≠ 0}.Finite)
    (hsq : ∀ v, levelDifferential (integralCoefficients or J G) Flavour.infinity.levels
      (levelDifferential (integralCoefficients or J G) Flavour.infinity.levels v) = 0)
    (h : infinityHomology or J G) :
    MapsToPlus or J G h 0 ↔ ∃ (v : G × Flavour.infinity.levels →₀ ℤ)
      (hv : levelDifferential (integralCoefficients or J G) Flavour.infinity.levels v = 0),
      infClass (commute_infinity hf fun x y _ hn => integralCoefficients_of_neg or J G x y hn)
        v hv = h ∧ ∀ p, 0 ≤ (p.2 : ℤ) → v p = 0 := by
  have hn : ∀ x y n, n < 0 → integralCoefficients or J G x y n = 0 :=
    fun x y n hn => integralCoefficients_of_neg or J G x y hn
  constructor
  · intro H
    obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq (commute_infinity hf hn) h
    obtain ⟨u, hu⟩ := plusClass_eq_zero.1 ((mapsToPlus_cycleClass_iff hf hn v hv 0).1 H).symm
    let w := levelShift ℤ G 0 Flavour.plus.levels Flavour.infinity.levels u
    have hw : plusProjection ℤ G w = u := Finsupp.ext fun ⟨x, k⟩ => by
      rw [plusProjection_apply, levelShift_apply,
        dif_pos (show (k : ℤ) - 0 ∈ Flavour.plus.levels by simp)]
      simp only [sub_zero]
    refine ⟨v - levelDifferential _ _ w, by rw [map_sub, hv, hsq, sub_zero],
      cycleClass_eq _ ⟨-w, by rw [map_neg]; abel⟩, ?_⟩
    rintro ⟨x, k⟩ hk
    have h1 := DFunLike.congr_fun hu (x, ⟨k, hk⟩)
    rw [← hw, ← plusProjection_levelDifferential hf hn, plusProjection_apply,
      plusProjection_apply] at h1
    exact sub_eq_zero.2 h1.symm
  · rintro ⟨v, hv, rfl, h0⟩
    refine (mapsToPlus_cycleClass_iff hf hn v hv 0).2 (Eq.symm (plusClass_eq_zero.2 ⟨0, ?_⟩))
    rw [map_zero, eq_comm]
    exact Finsupp.ext fun ⟨x, k⟩ => (plusProjection_apply v x k).trans (h0 _ k.2)

/-- So `π` is a linear map of the exact triangle of `HF⁻`, `HF^∞` and `HF⁺`, and its image is the
kernel of the next map. -/
theorem exists_exact_mapsToPlus (D : AnalyticDiagram o) (or : D.Orientations)
    (J : D.StructurePath) (G : Set D.Generator) [Finite G]
    (hf : ∀ x y, {n | integralCoefficients or J G x y n ≠ 0}.Finite)
    (hsq : ∀ v, levelDifferential (integralCoefficients or J G) Flavour.infinity.levels
      (levelDifferential (integralCoefficients or J G) Flavour.infinity.levels v) = 0) :
    ∃ (i : D.integralHomology or J .minus G →ₗ[ℤ[X]] infinityHomology or J G)
      (p : infinityHomology or J G →ₗ[ℤ[X]] plusHomology or J G)
      (k : plusHomology or J G →ₗ[ℤ[X]] D.integralHomology or J .minus G),
      (∀ h, MapsToPlus or J G h (p h)) ∧ Function.Exact i p ∧ Function.Exact p k ∧
        Function.Exact k i ∧ infinityImage or J G = LinearMap.ker k := by
  have hn : ∀ x y n, n < 0 → integralCoefficients or J G x y n = 0 :=
    fun x y n hn => integralCoefficients_of_neg or J G x y hn
  obtain ⟨i, p, k, h, h₁, h₂, h₃⟩ := exists_exact_levelMapsToPlus hf hn hsq
  refine ⟨i, p, k, h, h₁, h₂, h₃, Submodule.ext fun g => ?_⟩
  refine (mem_infinityImage_iff g).trans (Iff.trans ?_ (h₂ g).symm)
  exact ⟨fun ⟨a, ha⟩ => ⟨a, mapsToPlus_unique hf hn (h a) ha⟩, fun ⟨a, ha⟩ => ⟨a, ha ▸ h a⟩⟩

/-- When `HF^∞` is `ℤ[U, U⁻¹]`, as on a rational homology sphere, there is exactly one least degree
`d` in the definition of the bottom, and the greatest degree in which `π` kills a class that is not
zero is `d - 2`. -/
theorem exists_isLeastFreeDegree (D : AnalyticDiagram o) (or : D.Orientations)
    (J : D.StructurePath) (G : Set D.Generator) [Finite G]
    (M : {M : D.Generator → ℤ // D.IsRelativeGrading G M ∧ D.gradingIndeterminacy G = 0}) (a : ℚ)
    (e : infinityHomology or J G ≃ₗ[ℤ[X]] ℤ[T;T⁻¹]) :
    ∃ d, (∀ d', IsLeastFreeDegree (plusPiece or J G M) (infinityImage or J G) a d' ↔ d' = d) ∧
      IsGreatest {q : ℚ | ∃ k : ℤ, ∃ h ∈ infinityPiece or J G M k,
        h ≠ 0 ∧ MapsToPlus or J G h 0 ∧ q = k + a} (d - 2) :=
  exists_isLevelTowerBottom (GradedTower.isGradedBy_integralCoefficients or J M.2.1 M.2.2) a e

/-- The source's formula `d⁻ = d - 2`: then the bottom of the tower lies two above the greatest
absolute degree of a class of `HF^∞` that `π` kills, so of the image of `HF⁻ → HF^∞`. -/
theorem isGreatest_of_isTowerBottom [CompactSpace Y] {D : AnalyticDiagram o} {deg : DegreeFamily}
    (hdeg : IsAbsoluteGrading deg) (or : D.Orientations)
    (J : D.StructurePath) (t : Manifold.VectorFieldClass (𝓡 3) Y)
    (e : infinityHomology or J (D.spinGenerators t) ≃ₗ[ℤ[X]] ℤ[T;T⁻¹]) {d : ℚ}
    (hd : IsTowerBottom or J t d) :
    ∃ (M : {M : D.Generator → ℤ // D.IsRelativeGrading (D.spinGenerators t) M ∧
        D.gradingIndeterminacy (D.spinGenerators t) = 0}) (a : ℚ),
      (∀ x ∈ D.spinGenerators t, deg D x = M.1 x + a) ∧
        IsGreatest {q : ℚ | ∃ k : ℤ, ∃ h ∈ infinityPiece or J (D.spinGenerators t) M k,
          h ≠ 0 ∧ MapsToPlus or J (D.spinGenerators t) h 0 ∧ q = k + a} (d - 2) := by
  obtain ⟨M, a, hl, hb⟩ := hd.2.2 deg hdeg
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  obtain ⟨d', h, h'⟩ := exists_isLeastFreeDegree D or J (D.spinGenerators t) M a e
  exact ⟨M, a, hl.2, (h d).1 hb ▸ h'⟩

/-- On a rational homology sphere, the source's setting, every structure is torsion, so the degrees
are `M x + a` for a relative grading `M`.  For a generic path the bottom of the tower is then the
least degree of a homogeneous element of infinite order of `HF⁺` that is a value of `π`, in every
absolute grading, given that there is one.  There `hD` and `h0` hold for all diagrams of positive
genus, by `FloerAnalysis.RationalGrading.isAdmissibleFor` and
`FloerAnalysis.RationalGrading.gradingIndeterminacy_eq_zero`. -/
theorem isTowerBottom_iff_of_isRationalHomologySphere [CompactSpace Y]
    (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y) {D : AnalyticDiagram o}
    (hdeg : ∃ deg : DegreeFamily, IsAbsoluteGrading deg) (or : D.Orientations)
    {J : D.StructurePath} {t : Manifold.VectorFieldClass (𝓡 3) Y} (hg : 0 < D.genus)
    (hD : D.IsAdmissibleFor .infinity t) (hJ : J ∈ GenericPaths D)
    (h0 : D.gradingIndeterminacy (D.spinGenerators t) = 0) (d : ℚ) :
    IsTowerBottom or J t d ↔ ∀ deg : DegreeFamily, IsAbsoluteGrading deg →
      ∃ (M : {M : D.Generator → ℤ // D.IsRelativeGrading (D.spinGenerators t) M ∧
          D.gradingIndeterminacy (D.spinGenerators t) = 0}) (a : ℚ),
        (∀ x ∈ D.spinGenerators t, deg D x = M.1 x + a) ∧
          IsLeast {q : ℚ | ∃ k : ℤ, ∃ g ∈ plusPiece or J (D.spinGenerators t) M k,
            ¬ IsOfFinAddOrder g ∧ (∃ h, MapsToPlus or J (D.spinGenerators t) h g) ∧
              q = k + a} d := by
  have key : ∀ (M : {M : D.Generator → ℤ // D.IsRelativeGrading (D.spinGenerators t) M ∧
      D.gradingIndeterminacy (D.spinGenerators t) = 0}) (a : ℚ),
      IsLeastFreeDegree (plusPiece or J (D.spinGenerators t) M)
        (infinityImage or J (D.spinGenerators t)) a d ↔
      IsLeast {q : ℚ | ∃ k : ℤ, ∃ g ∈ plusPiece or J (D.spinGenerators t) M k,
        ¬ IsOfFinAddOrder g ∧ (∃ h, MapsToPlus or J (D.spinGenerators t) h g) ∧ q = k + a} d :=
    fun M a => iff_of_eq (congrArg (fun S => IsLeast S d) (Set.ext fun q => exists_congr fun k =>
      exists_congr fun g => and_congr_right fun _ => by
        rw [isOfFinAddOrder_iff_zsmul_eq_zero, mem_infinityImage_diagram, and_left_comm]
        exact and_congr_left' (by simp [eq_intCast, Int.cast_smul_eq_zsmul])))
  have htt := hasTorsionChernClass_of_isRationalHomologySphere o hY t
  refine ⟨fun h deg hdeg => ?_, fun h => ⟨⟨hY, hg, hD, hJ⟩, hdeg, fun deg hdeg => ?_⟩⟩
  · obtain ⟨M, a, hl, hb⟩ := h.2.2 deg hdeg
    exact ⟨M, a, hl.2, (key M a).1 hb⟩
  · obtain ⟨M, a, hl, hb⟩ := h deg hdeg
    exact ⟨M, a, ⟨M.2.1, hl, htt⟩, (key M a).2 hb⟩

/-- The bottom of the tower is one number, although every absolute grading has a say. -/
theorem isTowerBottom_unique [CompactSpace Y] {D : AnalyticDiagram o} (or : D.Orientations)
    (J : D.StructurePath) (t : Manifold.VectorFieldClass (𝓡 3) Y) {d d' : ℚ}
    (hd : IsTowerBottom or J t d) (hd' : IsTowerBottom or J t d') : d = d' :=
  FloerTheory.CorrectionTermTests.isTowerBottom_unique hd hd'

end Diagram

section Arrow

variable {R : Type*} [CommRing R] {G : Type*}

open Classical in
/-- The coefficients of one arrow from `x` to `y` with coefficient `m` and multiplicity `e`. -/
def arrowCoeff (x y : G) (m : R) (e : ℤ) : G → G → ℤ → R :=
  fun u w n => if u = x ∧ w = y ∧ n = e then m else 0

theorem arrow_finite (x y : G) (m : R) (e : ℤ) (u w : G) :
    {n | arrowCoeff x y m e u w n ≠ 0}.Finite :=
  (Set.finite_singleton e).subset fun n hn => by
    simp only [arrowCoeff, Set.mem_ofPred_eq, ne_eq, ite_eq_right_iff, not_forall] at hn
    exact hn.1.2.2

theorem arrow_neg (x y : G) (m : R) {e : ℤ} (he : 0 ≤ e) (u w : G) (n : ℤ) (hn : n < 0) :
    arrowCoeff x y m e u w n = 0 :=
  if_neg fun h => by omega

variable [Finite G]

open Classical in
/-- A coordinate of the differential of an arrow. -/
theorem arrow_apply (x y : G) (m : R) (e : ℤ) (L : Set ℤ) (v : G × L →₀ R) (w : G) (k : L) :
    levelDifferential (arrowCoeff x y m e) L v (w, k) =
      if h : w = y ∧ (k : ℤ) + e ∈ L then m * v (x, ⟨(k : ℤ) + e, h.2⟩) else 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add, Finsupp.add_apply, ha, hb]
    split_ifs <;> simp [mul_add]
  | single p r =>
    obtain ⟨u, i⟩ := p
    rw [levelDifferential_single_apply fun a b i _ =>
      finite_of_finite (arrow_finite x y m e) L a b i]
    by_cases h : w = y ∧ (k : ℤ) + e ∈ L
    · rw [dif_pos h, Finsupp.single_apply]
      simp only [arrowCoeff, h.1, true_and, Prod.mk.injEq, Subtype.ext_iff]
      by_cases h' : u = x ∧ (i : ℤ) = k + e
      · rw [if_pos ⟨h'.1, by omega⟩, if_pos h', mul_comm]
      · rw [if_neg (fun h'' => h' ⟨h''.1, by omega⟩), if_neg h', mul_zero, mul_zero]
    · rw [dif_neg h, arrowCoeff, if_neg, mul_zero]
      rintro ⟨-, h₁, h₂⟩
      refine h ⟨h₁, ?_⟩
      rw [show (k : ℤ) + e = i by omega]
      exact i.2

variable {x y : G} {m : R} {e : ℤ} (he : 0 ≤ e)
include he

/-- The class in `HF⁺` of an arrow whose support lies at the target is killed by the
coefficient. -/
theorem C_smul_eq_zero_of_target (g : (levelHomology (arrowCoeff x y m e) Flavour.plus.levels))
    (w : G × Flavour.plus.levels →₀ R) (hw : levelDifferential (arrowCoeff x y m e) _ w = 0)
    (hg : g = plusClass (commute_plus (arrow_neg x y m he)) w hw)
    (hs : ∀ u i, u ≠ y → w (u, i) = 0) : Polynomial.C m • g = 0 := by
  classical
  subst hg
  refine (C_smul_plusClass_eq_zero m).2 ?_
  have key : ∀ v : G × Flavour.plus.levels →₀ R, (∀ u i, u ≠ y → v (u, i) = 0) →
      ∃ a, levelDifferential (arrowCoeff x y m e) _ a = m • v := by
    intro v hv
    refine ⟨v.sum fun p r => Finsupp.single
      (x, (⟨(p.2 : ℤ) + e, show (0 : ℤ) ≤ _ by
        have : (0 : ℤ) ≤ p.2 := p.2.2
        omega⟩ : Flavour.plus.levels)) r, ?_⟩
    refine Finsupp.ext fun ⟨u, k⟩ => ?_
    rw [arrow_apply, Finsupp.smul_apply, smul_eq_mul]
    have hk : (k : ℤ) + e ∈ Flavour.plus.levels := show (0 : ℤ) ≤ _ by
      have : (0 : ℤ) ≤ k := k.2
      omega
    by_cases hu : u = y
    · subst hu
      rw [dif_pos ⟨rfl, hk⟩, Finsupp.sum_apply, Finsupp.sum,
        Finset.sum_eq_single (u, k) (fun p hp hne => ?_) (fun h => by simp_all)]
      · simp
      · refine Finsupp.single_eq_of_ne fun h => hne ?_
        have h2 : (k : ℤ) + e = p.2 + e :=
          congrArg (fun q : G × Flavour.plus.levels => (q.2 : ℤ)) h
        refine Prod.ext ?_ (Subtype.ext (by dsimp only at h2 ⊢; omega))
        by_contra h1
        exact Finsupp.mem_support_iff.1 hp (hv p.1 p.2 h1)
    · rw [dif_neg (fun h => hu h.1), hv u k hu, mul_zero]
  exact key w hs

omit he in
/-- With a regular coefficient, a cycle of `CF^∞` vanishes at the source of the arrow. -/
theorem cycle_source_eq_zero [_root_.IsDomain R] (hm : m ≠ 0)
    {v : G × Flavour.infinity.levels →₀ R}
    (hv : levelDifferential (arrowCoeff x y m e) _ v = 0) (i : Flavour.infinity.levels) :
    v (x, i) = 0 := by
  have := congrArg (fun z : G × Flavour.infinity.levels →₀ R =>
    z (y, ⟨(i : ℤ) - e, trivial⟩)) hv
  simp only [arrow_apply, Finsupp.coe_zero, Pi.zero_apply,
    dif_pos (show y = y ∧ (i : ℤ) - e + e ∈ Flavour.infinity.levels from ⟨rfl, trivial⟩),
    sub_add_cancel] at this
  exact (mul_eq_zero.1 this).resolve_left hm

/-- In a degree that the other generators avoid, the classes in the image of `π` are killed by
the coefficient of the arrow. -/
theorem C_smul_eq_zero_of_mem [_root_.IsDomain R] (hm : m ≠ 0) (hxy : x ≠ y) (M : G → ℤ) {k : ℤ}
    (hk : ∀ u, u ≠ x → u ≠ y → ∀ i : ℕ, M u + 2 * (i : ℤ) ≠ k)
    {g : (levelHomology (arrowCoeff x y m e) Flavour.plus.levels)} (hg : g ∈ levelPlusPiece _ M k)
    (hi : g ∈ levelInfinityImage (arrowCoeff x y m e)) : Polynomial.C m • g = 0 := by
  obtain ⟨w, hw, hws, rfl⟩ := exists_of_mem_piece (commute_plus (arrow_neg x y m he)) hg
  refine C_smul_eq_zero_of_target he _ w hw rfl fun u i hu => ?_
  obtain ⟨h, H⟩ := (mem_infinityImage_iff _).1 hi
  obtain ⟨v, hv, rfl⟩ :=
    exists_cycleClass_eq (commute_infinity (arrow_finite x y m e) (arrow_neg x y m he)) h
  obtain ⟨a, ha⟩ := sub_mem_range _
    ((mapsToPlus_cycleClass_iff (arrow_finite x y m e) (arrow_neg x y m he) v hv _).1 H)
  have hx := congrArg (fun z : G × Flavour.plus.levels →₀ R => z (u, i)) ha
  simp only [arrow_apply, dif_neg (fun h : u = y ∧ _ => hu h.1), Finsupp.sub_apply,
    plusProjection_apply] at hx
  by_cases hux : u = x
  · subst hux
    rw [cycle_source_eq_zero hm hv, sub_zero] at hx
    exact hx.symm
  · refine (Finsupp.mem_supported' R w).1 hws (u, i) fun h' => ?_
    have h0 : (0 : ℤ) ≤ i := i.2
    have hd : M u + 2 * (i : ℤ) = k := h'
    exact hk u hux hu (i : ℤ).toNat (by omega)

/-- One generator besides an arrow carries a tower whose bottom is its degree, whatever the
degrees and the coefficient of the arrow. -/
theorem isTowerBottom_arrow [_root_.IsDomain R] (hm : m ≠ 0) (hxy : x ≠ y) {z : G} (hzx : z ≠ x)
    (hzy : z ≠ y) (M : G → ℤ) (hall : ∀ u, u ≠ x → u ≠ y → u = z) (a : ℚ) :
    IsLevelTowerBottom (arrowCoeff x y m e) M a (M z + a) := by
  classical
  let i₀ : Flavour.plus.levels := ⟨0, le_refl (0 : ℤ)⟩
  let j₀ : Flavour.infinity.levels := ⟨0, trivial⟩
  have hb : ∀ (L : Set ℤ) (i : L) (r : R),
      levelDifferential (arrowCoeff x y m e) L (Finsupp.single (z, i) r) = 0 := fun L i r =>
    Finsupp.ext fun ⟨u, k⟩ => by
      rw [arrow_apply, Finsupp.coe_zero, Pi.zero_apply]
      split_ifs with h
      · rw [Finsupp.single_eq_of_ne (fun e => hzx (congrArg Prod.fst e).symm), mul_zero]
      · rfl
  have hproj : plusProjection R G (Finsupp.single (z, j₀) 1) = Finsupp.single (z, i₀) 1 :=
    Finsupp.ext fun ⟨u, k⟩ => by
      rw [plusProjection_apply, Finsupp.single_apply, Finsupp.single_apply]
      exact if_congr (by simp [j₀, i₀, Prod.ext_iff, Subtype.ext_iff]) rfl rfl
  have hcP := commute_plus (c := arrowCoeff x y m e) (arrow_neg x y m he)
  refine ⟨⟨M z, plusClass hcP (Finsupp.single (z, i₀) 1) (hb _ _ _), ?_, ?_, ?_, rfl⟩, ?_⟩
  · refine cycleClass_mem_piece hcP (Finsupp.single_mem_supported R 1 ?_)
    simp [levelDegree, i₀]
  · refine (mem_infinityImage_iff _).2
      ⟨_, mapsToPlus_of_projection (arrow_finite x y m e) (arrow_neg x y m he)
        (Finsupp.single (z, j₀) 1) (hb _ _ _) _ _ hproj⟩
  · intro r hr h
    obtain ⟨u, hu⟩ := (C_smul_plusClass_eq_zero r).1 h
    have := congrArg (fun v : G × Flavour.plus.levels →₀ R => v (z, i₀)) hu
    simp only [arrow_apply, dif_neg (fun h : z = y ∧ _ => hzy h.1)] at this
    simp at this
    exact hr this.symm
  · rintro q ⟨k, g, hg, hi, hne, rfl⟩
    by_contra hlt
    have hkz : k < M z := by
      by_contra h'
      exact hlt (add_le_add (Int.cast_le.2 (not_lt.1 h')) le_rfl)
    refine hne m hm (C_smul_eq_zero_of_mem he hm hxy M (fun u hux huy i => ?_) hg hi)
    rw [hall u hux huy]
    omega

omit he in
/-- An arrow alone gives no bottom. -/
theorem not_isTowerBottom_arrow [_root_.IsDomain R] (he : 0 ≤ e) (hm : m ≠ 0) (hxy : x ≠ y)
    (hall : ∀ u, u = x ∨ u = y) (M : G → ℤ) (a d : ℚ) :
    ¬ IsLevelTowerBottom (arrowCoeff x y m e) M a d := by
  rintro ⟨⟨k, g, hg, hi, hne, -⟩, -⟩
  exact hne m hm (C_smul_eq_zero_of_mem he hm hxy M
    (fun u hux huy => absurd (hall u) (by tauto)) hg hi)

/-- An arrow through the basepoint leaves the class `[x, 0]` of `HF⁺`, which no scalar kills, in
its degree, and it is not in the image of `π`. -/
theorem exists_not_mem_infinityImage [_root_.IsDomain R] (he1 : e = 1) (hm : m ≠ 0) (hxy : x ≠ y)
    (hall : ∀ u, u = x ∨ u = y) (M : G → ℤ) :
    ∃ g ∈ levelPlusPiece (arrowCoeff x y m e) M (M x),
      (∀ r : R, r ≠ 0 → Polynomial.C r • g ≠ 0) ∧ g ∉ levelInfinityImage (arrowCoeff x y m e) := by
  classical
  let i₀ : Flavour.plus.levels := ⟨0, le_refl (0 : ℤ)⟩
  have hcP := commute_plus (c := arrowCoeff x y m e) (arrow_neg x y m he)
  have hz : levelDifferential (arrowCoeff x y m e) _ (Finsupp.single (x, i₀) (1 : R)) = 0 :=
    Finsupp.ext fun ⟨u, k⟩ => by
      rw [arrow_apply, Finsupp.coe_zero, Pi.zero_apply]
      split_ifs with h
      · rw [Finsupp.single_eq_of_ne, mul_zero]
        intro h'
        have h0 : (0 : ℤ) ≤ k := k.2
        have : (k : ℤ) + e = 0 :=
          congrArg (fun p : G × Flavour.plus.levels => (p.2 : ℤ)) h'
        omega
      · rfl
  have hfree : ∀ r : R, r ≠ 0 → Polynomial.C r • plusClass hcP _ hz ≠ 0 := by
    intro r hr h
    obtain ⟨u, hu⟩ := (C_smul_plusClass_eq_zero r).1 h
    have := congrArg (fun v : G × Flavour.plus.levels →₀ R => v (x, i₀)) hu
    simp only [arrow_apply, dif_neg (fun h : x = y ∧ _ => hxy h.1)] at this
    simp at this
    exact hr this.symm
  have hmem : plusClass hcP _ hz ∈ levelPlusPiece (arrowCoeff x y m e) M (M x) :=
    cycleClass_mem_piece hcP (Finsupp.single_mem_supported R 1 (by simp [levelDegree, i₀]))
  exact ⟨_, hmem, hfree, fun hi => hfree m hm (C_smul_eq_zero_of_mem he hm hxy M
    (fun u hux huy => absurd (hall u) (by tauto)) hmem hi)⟩

end Arrow

section Values

/-- Over `ℤ`: a tower in degree `0` shifted by `1/2`, over an arrow with coefficient `2` whose
target has the degree `-11`: the bottom is `1/2`, though the target gives a non-zero class of
`HF⁺` of lower degree in the image of `π`. -/
theorem isTowerBottom_torsion :
    IsLevelTowerBottom (arrowCoeff (0 : Fin 3) 1 (2 : ℤ) 0) ![-10, -11, 0] (1 / 2) (1 / 2) ∧
      ∃ g ∈ levelPlusPiece (arrowCoeff (0 : Fin 3) 1 (2 : ℤ) 0) ![-10, -11, 0] (-11),
        g ≠ 0 ∧ g ∈ levelInfinityImage (arrowCoeff (0 : Fin 3) 1 (2 : ℤ) 0) := by
  classical
  refine ⟨?_, ?_⟩
  · simpa using isTowerBottom_arrow (x := (0 : Fin 3)) (y := 1) (z := 2) (m := (2 : ℤ)) le_rfl
      two_ne_zero (by decide) (by decide) (by decide) ![-10, -11, 0] (by decide) (1 / 2)
  · let i₀ : Flavour.plus.levels := ⟨0, le_refl (0 : ℤ)⟩
    let j₀ : Flavour.infinity.levels := ⟨0, trivial⟩
    have hb : ∀ (L : Set ℤ) (i : L), levelDifferential (arrowCoeff (0 : Fin 3) 1 (2 : ℤ) 0) L
        (Finsupp.single ((1 : Fin 3), i) 1) = 0 := fun L i =>
      Finsupp.ext fun ⟨u, k⟩ => by
        rw [arrow_apply, Finsupp.coe_zero, Pi.zero_apply]
        split_ifs with h
        · rw [Finsupp.single_eq_of_ne (fun e => by simpa using congrArg Prod.fst e), mul_zero]
        · rfl
    have hcP := commute_plus (c := arrowCoeff (0 : Fin 3) 1 (2 : ℤ) 0) (arrow_neg _ _ _ le_rfl)
    refine ⟨plusClass hcP (Finsupp.single ((1 : Fin 3), i₀) 1) (hb _ _),
      cycleClass_mem_piece hcP (Finsupp.single_mem_supported ℤ 1 (by simp [levelDegree, i₀])),
      fun h => ?_, (mem_infinityImage_iff _).2
        ⟨_, mapsToPlus_of_projection (arrow_finite _ _ _ _) (arrow_neg _ _ _ le_rfl)
          (Finsupp.single ((1 : Fin 3), j₀) 1) (hb _ _) _ _ ?_⟩⟩
    · obtain ⟨u, hu⟩ := plusClass_eq_zero.1 h
      have := congrArg (fun v : Fin 3 × Flavour.plus.levels →₀ ℤ => v (1, i₀)) hu
      simp only [arrow_apply, Finsupp.single_eq_same] at this
      split_ifs at this <;> omega
    · refine Finsupp.ext fun ⟨u, k⟩ => ?_
      rw [plusProjection_apply, Finsupp.single_apply, Finsupp.single_apply]
      exact if_congr (by simp [j₀, i₀, Prod.ext_iff, Subtype.ext_iff]) rfl rfl

/-- Over the field with two elements: a class of `HF⁺` in degree `-10` outside the image of `π`
leaves the bottom at the degree `0` of the tower, and it is the only bottom. -/
theorem isTowerBottom_reduced (d : ℚ) :
    IsLevelTowerBottom (arrowCoeff (0 : Fin 3) 1 (1 : ZMod 2) 1) ![-10, -9, 0] 0 d ↔ d = 0 := by
  have h : IsLevelTowerBottom (arrowCoeff (0 : Fin 3) 1 (1 : ZMod 2) 1) ![-10, -9, 0] 0 0 := by
    simpa using isTowerBottom_arrow (x := (0 : Fin 3)) (y := 1) (z := 2) (m := (1 : ZMod 2))
      zero_le_one one_ne_zero (by decide) (by decide) (by decide) ![-10, -9, 0] (by decide) 0
  exact ⟨fun hd => hd.unique h, fun hd => hd ▸ h⟩

/-- When nothing is counted `π` kills the class of `[x, -1]` and keeps that of `[x, 0]`. -/
theorem mapsToPlus_of_zero {G : Type*} [Finite G] {c : G → G → ℤ → ℤ}
    (hc : ∀ x y n, c x y n = 0) (M : G → ℤ) (x : G) :
    (∃ h ∈ levelInfinityPiece c M (M x - 2), h ≠ 0 ∧ LevelMapsToPlus c h 0) ∧
      ∃ h ∈ levelInfinityPiece c M (M x), ∃ g ∈ levelPlusPiece c M (M x),
        g ≠ 0 ∧ LevelMapsToPlus c h g := by
  classical
  have hf : ∀ x y, {n | c x y n ≠ 0}.Finite := fun x y => by simp [hc]
  have hn : ∀ x y n, n < 0 → c x y n = 0 := fun x y n _ => hc x y n
  let p : G × infinityPairLevels := (x, ⟨-1, trivial⟩)
  have h0 : (0 : ℤ) ∈ plusPairLevels := le_refl (0 : ℤ)
  have h1 : (-1 : ℤ) ∉ plusPairLevels := fun h : (0 : ℤ) ≤ -1 => by omega
  refine ⟨⟨pairClass hc p, pairClass_mem_piece hc (by simp [levelDegree, p, sub_eq_add_neg]),
      pairClass_ne_zero hc p, (mapsToPlus_cycleClass_iff hf hn _ (levelDifferential_apply hc _)
        _).2 (plusClass_eq_zero.2 ?_).symm⟩,
    pairClass hc (x, ⟨0, trivial⟩), pairClass_mem_piece hc (by simp [levelDegree]),
    pairClass hc (x, ⟨0, h0⟩), pairClass_mem_piece hc (by simp [levelDegree]),
    pairClass_ne_zero hc _,
    mapsToPlus_of_projection hf hn _ (levelDifferential_apply hc _) _
      (levelDifferential_apply hc _) (by simp [plusProjection, h0])⟩
  rw [show plusProjection ℤ G (Finsupp.single p 1) = 0 by simp [plusProjection, p, h1]]
  exact zero_mem _

/-- When nothing is counted every class is a value of `π`. -/
theorem levelInfinityImage_of_zero {G : Type*} [Finite G] {c : G → G → ℤ → ℤ}
    (hc : ∀ x y n, c x y n = 0) : levelInfinityImage c = ⊤ := by
  have hf : ∀ x y, {n | c x y n ≠ 0}.Finite := fun x y => by simp [hc]
  have hn : ∀ x y n, n < 0 → c x y n = 0 := fun x y n _ => hc x y n
  refine Submodule.eq_top_iff'.2 fun g => ?_
  obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq (commute_plus hn) g
  refine (mem_infinityImage_iff _).2 ⟨_, mapsToPlus_of_projection hf hn
    (levelShift ℤ G 0 Flavour.plus.levels Flavour.infinity.levels v)
    (levelDifferential_apply hc _) v hv (Finsupp.ext fun ⟨x, k⟩ => ?_)⟩
  rw [plusProjection_apply, levelShift_apply,
    dif_pos (show (k : ℤ) - 0 ∈ Flavour.plus.levels by simp)]
  simp only [sub_zero]

end Values

section OneGenerator

variable {R : Type*} [CommRing R] {G : Type*} [Finite G] {c : G → G → ℤ → R}

/-- A non-zero class of `HF⁺` of degree `k` needs a pair `[x, i]` of that degree. -/
theorem exists_pair_of_mem_plusPiece (hneg : ∀ x y n, n < 0 → c x y n = 0) {M : G → ℤ} {k : ℤ}
    {g : (levelHomology c Flavour.plus.levels)} (hg : g ∈ levelPlusPiece c M k) (h0 : g ≠ 0) :
    ∃ (x : G) (i : ℕ), k = M x + 2 * (i : ℤ) := by
  by_contra hno
  refine h0 (eq_zero_of_mem_piece (commute_plus hneg) (fun p e => hno ?_) hg)
  have h' : (0 : ℤ) ≤ p.2 := p.2.2
  exact ⟨p.1, (p.2 : ℤ).toNat, by simp only [levelDegree] at e; omega⟩

/-- The bottom of a tower is the degree of a pair `[x, i]`. -/
theorem exists_pair_of_isTowerBottom [Nontrivial R] (hneg : ∀ x y n, n < 0 → c x y n = 0)
    {M : G → ℤ} {a d : ℚ} (h : IsLevelTowerBottom c M a d) :
    ∃ (x : G) (i : ℕ), d = M x + 2 * i + a := by
  obtain ⟨⟨k, g, hg, -, hne, rfl⟩, -⟩ := h
  obtain ⟨x, i, rfl⟩ := exists_pair_of_mem_plusPiece hneg hg fun h0 =>
    hne 1 one_ne_zero (by simp [h0])
  exact ⟨x, i, by push_cast; rfl⟩

/-- With one generator and nothing counted the bottom is the degree of the generator. -/
theorem isTowerBottom_iff_of_zero [_root_.IsDomain R] [Unique G] (hc : ∀ x y n, c x y n = 0)
    (M : G → ℤ) (a d : ℚ) : IsLevelTowerBottom c M a d ↔ d = M default + a := by
  classical
  obtain rfl : c = fun _ _ _ => 0 := funext fun x => funext fun y => funext (hc x y)
  have hf : ∀ _ _ : G, {n : ℤ | (0 : R) ≠ 0}.Finite := fun _ _ => by simp
  have hn : ∀ (_ _ : G) (n : ℤ), n < 0 → (0 : R) = 0 := fun _ _ _ _ => rfl
  have hd : ∀ (L : Set ℤ) (v : G × L →₀ R),
      levelDifferential (fun (_ _ : G) (_ : ℤ) => (0 : R)) L v = 0 := fun L v => by
    rw [FlavourSanity.levelDifferential_zero, LinearMap.zero_apply]
  let i₀ : Flavour.plus.levels := ⟨0, le_refl (0 : ℤ)⟩
  let j₀ : Flavour.infinity.levels := ⟨0, trivial⟩
  have h : IsLevelTowerBottom (fun (_ _ : G) (_ : ℤ) => (0 : R)) M a (M default + a) := by
    refine ⟨⟨M default, plusClass (commute_plus hn) (Finsupp.single (default, i₀) 1) (hd _ _),
      cycleClass_mem_piece (commute_plus hn)
        (Finsupp.single_mem_supported R 1 (by simp [levelDegree, i₀])),
      (mem_infinityImage_iff _).2 ⟨_, mapsToPlus_of_projection hf hn
        (Finsupp.single (default, j₀) 1) (hd _ _) _ _ (Finsupp.ext fun ⟨u, k⟩ => ?_)⟩,
      fun r hr h0 => ?_, rfl⟩, ?_⟩
    · rw [plusProjection_apply, Finsupp.single_apply, Finsupp.single_apply]
      exact if_congr (by simp [j₀, i₀, Prod.ext_iff, Subtype.ext_iff]) rfl rfl
    · obtain ⟨u, hu⟩ := (C_smul_plusClass_eq_zero r).1 h0
      rw [hd, Finsupp.smul_single, smul_eq_mul, mul_one] at hu
      exact hr (Finsupp.single_eq_zero.1 hu.symm)
    · rintro q ⟨k, g, hg, -, hne, rfl⟩
      obtain ⟨x, i, rfl⟩ := exists_pair_of_mem_plusPiece hn hg fun h0 =>
        hne 1 one_ne_zero (by simp [h0])
      rw [Unique.eq_default x]
      push_cast
      have : (0 : ℚ) ≤ i := Nat.cast_nonneg i
      linarith
  exact ⟨fun hd => hd.unique h, fun hd => hd ▸ h⟩

/-- Without a generator there is no bottom. -/
theorem not_isTowerBottom_of_isEmpty [Nontrivial R] [IsEmpty G]
    (hneg : ∀ x y n, n < 0 → c x y n = 0) (M : G → ℤ) (a d : ℚ) :
    ¬ IsLevelTowerBottom c M a d := fun h =>
  isEmptyElim (exists_pair_of_isTowerBottom hneg h).choose

variable {x y : G} {m : R}

/-- With an arrow through the basepoint alone, its source in degree zero, the lowest part of `HF⁺`
has a class that no scalar kills, which is not in the image of `π`, and there is no bottom. -/
theorem not_isTowerBottom_pair [_root_.IsDomain R] (hm : m ≠ 0) (hxy : x ≠ y)
    (hall : ∀ u, u = x ∨ u = y) (hc : c = arrowCoeff x y m 1) {M : G → ℤ} (hx : M x = 0)
    (hy : M y = 1) :
    (∃ g ∈ levelPlusPiece c M 0, (∀ r : R, r ≠ 0 → Polynomial.C r • g ≠ 0) ∧
      g ∉ levelInfinityImage c) ∧
    (∀ k < 0, levelPlusPiece c M k = ⊥) ∧ ∀ a d, ¬ IsLevelTowerBottom c M a d := by
  subst hc
  refine ⟨hx ▸ exists_not_mem_infinityImage zero_le_one rfl hm hxy hall M, fun k hk =>
    (AddSubgroup.eq_bot_iff_forall _).2 fun g hg => ?_,
    not_isTowerBottom_arrow zero_le_one hm hxy hall M⟩
  by_contra h0
  obtain ⟨u, i, rfl⟩ := exists_pair_of_mem_plusPiece (arrow_neg x y m zero_le_one) hg h0
  rcases hall u with rfl | rfl <;> omega

end OneGenerator

section GenusZero

open scoped Manifold ContDiff

variable (or : SphereDiagram.analyticDiagram.Orientations)
  (J : SphereDiagram.analyticDiagram.StructurePath)
  (M : {M : SphereDiagram.analyticDiagram.Generator → ℤ //
    SphereDiagram.analyticDiagram.IsRelativeGrading Set.univ M ∧
      SphereDiagram.analyticDiagram.gradingIndeterminacy Set.univ = 0})
  (x : SphereDiagram.analyticDiagram.Generator)

/-- Values on the diagram of genus zero: the parts of `HF⁺` that are not zero have the degree of the
generator or two, four and so on above it; in `HF^∞` they go down as well. -/
theorem pieces_sphereDiagram (k : ℤ) :
    ((∃ g ∈ plusPiece or J Set.univ M k, g ≠ 0) ↔ ∃ i : ℕ, k = M.1 x + 2 * i) ∧
      ((∃ h ∈ infinityPiece or J Set.univ M k, h ≠ 0) ↔ ∃ i : ℤ, k = M.1 x + 2 * i) := by
  obtain ⟨hU⟩ := nonempty_unique_generator
  have hc := integralCoefficients_eq_zero or J Set.univ
  have hM (y : (Set.univ : Set SphereDiagram.analyticDiagram.Generator)) : M.1 y = M.1 x :=
    congrArg M.1 (Subsingleton.elim _ _)
  refine ⟨(exists_ne_zero_iff hc).trans ⟨fun ⟨⟨y, i, hi⟩, h⟩ => ?_, fun ⟨i, h⟩ =>
      ⟨(⟨x, trivial⟩, ⟨i, Int.natCast_nonneg i⟩), h.symm⟩⟩,
    (exists_ne_zero_iff hc).trans ⟨fun ⟨⟨y, i, hi⟩, h⟩ => ⟨i, by rw [← h, ← hM y]; rfl⟩,
      fun ⟨i, h⟩ => ⟨(⟨x, trivial⟩, ⟨i, trivial⟩), h.symm⟩⟩⟩
  obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ i from hi)
  exact ⟨i, by rw [← h, ← hM y]; rfl⟩

/-- Values on the diagram of genus zero: two degrees below the generator `π` kills a class of
`HF^∞` that is not zero, and in the degree of the generator it has a value that is not zero, which
is in its image. -/
theorem mapsToPlus_sphereDiagram :
    (∃ h ∈ infinityPiece or J Set.univ M (M.1 x - 2), h ≠ 0 ∧ MapsToPlus or J Set.univ h 0) ∧
      ∃ h ∈ infinityPiece or J Set.univ M (M.1 x), ∃ g ∈ plusPiece or J Set.univ M (M.1 x),
        g ≠ 0 ∧ MapsToPlus or J Set.univ h g ∧ g ∈ infinityImage or J Set.univ := by
  obtain ⟨hU⟩ := nonempty_unique_generator
  obtain ⟨h₁, h, hh, g, hg, hne, hm⟩ := mapsToPlus_of_zero
    (integralCoefficients_eq_zero or J Set.univ) (fun y => M.1 y) ⟨x, trivial⟩
  exact ⟨h₁, h, hh, g, hg, hne, hm, (mem_infinityImage_diagram _ or J _ g).2 ⟨h, hm⟩⟩

/-- Value on the diagram of genus zero: every class of `HF⁺` is in the image of `π`. -/
theorem infinityImage_sphereDiagram : infinityImage or J Set.univ = ⊤ := by
  obtain ⟨hU⟩ := nonempty_unique_generator
  exact levelInfinityImage_of_zero (G := (Set.univ : Set SphereDiagram.analyticDiagram.Generator))
    (integralCoefficients_eq_zero or J Set.univ)

/-- On the diagram of genus zero the least degree of the definition of the bottom is that of the
generator plus the shift, and in degrees of constant value `a` the bottom of the tower is `a`. -/
theorem isTowerBottomIn_sphereDiagram (a d : ℚ) :
    (IsLeastFreeDegree (plusPiece or J Set.univ M) (infinityImage or J Set.univ) a d ↔
      d = M.1 x + a) ∧
    (IsTowerBottomIn (fun _ _ _ _ _ _ _ _ _ => a) or J (Manifold.VectorFieldClass.mk _
        Manifold3.isRelativeVectorField_quatFrame_single) d ↔ d = a) := by
  obtain ⟨⟨hU⟩, hG⟩ := InvarianceSanity.spinGenerators_sphereDiagram
  rw [Set.eq_univ_iff_forall] at hG
  have key (G : Set SphereDiagram.analyticDiagram.Generator) (hG : ∀ y, y ∈ G)
      (M : SphereDiagram.analyticDiagram.Generator → ℤ) (a d : ℚ) :
      IsLevelTowerBottom (integralCoefficients or J G) (fun y => M y) a d ↔ d = M default + a :=
    let _ : Unique G :=
      { default := ⟨default, hG _⟩, uniq := fun y => Subtype.ext (hU.uniq y.1) }
    isTowerBottom_iff_of_zero (integralCoefficients_eq_zero or J G) (fun y => M y) a d
  refine ⟨hU.uniq x ▸ key _ Set.mem_univ M.1 a d, fun ⟨M', a', hl, hb⟩ =>
    ((key _ hG _ _ _).1 hb).trans (hl.2 _ (hG _)).symm, ?_⟩
  rintro rfl
  exact ⟨⟨fun _ => 0, isRelativeGrading_const 0 _⟩, d, ⟨(isRelativeGrading_const 0 _).1, by simp,
    TorsionStructureSanity.hasTorsionChernClass_sphere _⟩, (key _ hG _ _ _).2 (by simp)⟩

/-- Non-example: with no generator of the structure nothing is the bottom, in any degrees. -/
theorem not_isTowerBottomIn_empty {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o} (deg : DegreeFamily)
    (or : D.Orientations) (J : D.StructurePath) (t : Manifold.VectorFieldClass (𝓡 3) Y)
    (h : D.spinGenerators t = ∅) (d : ℚ) : ¬ IsTowerBottomIn deg or J t d := by
  rintro ⟨M, a, -, hb⟩
  have : IsEmpty ↥(D.spinGenerators t) := Set.isEmpty_coe_sort.2 h
  exact not_isTowerBottom_of_isEmpty
    (fun x y n hn => integralCoefficients_of_neg or J _ x y hn) _ a d hb

end GenusZero

section ThreeGenerators

open scoped Manifold ContDiff LaurentPolynomial
open FloerTheory.GenusOneExample (analyticDiagram generator)

/-- Value: from the degree of the first generator up every second part of `HF⁺(S³)` is `ℤ`, and so
is every second part of `HF^∞(S³)`, up and down; all others are zero. -/
theorem pieces_threeGenerators (or : analyticDiagram.Orientations)
    (M : {M : analyticDiagram.Generator → ℤ // analyticDiagram.IsRelativeGrading Set.univ M ∧
      analyticDiagram.gradingIndeterminacy Set.univ = 0}) :
    ((∀ i : ℕ, Nonempty (plusPiece or TwoWaves.path Set.univ M (M.1 (generator 0) + 2 * i) ≃+ ℤ)) ∧
      ∀ k, (∀ i : ℕ, k ≠ M.1 (generator 0) + 2 * i) →
        plusPiece or TwoWaves.path Set.univ M k = ⊥) ∧
    (∀ i : ℤ, Nonempty
        (infinityPiece or TwoWaves.path Set.univ M (M.1 (generator 0) + 2 * i) ≃+ ℤ)) ∧
      ∀ k, (∀ i : ℤ, k ≠ M.1 (generator 0) + 2 * i) →
        infinityPiece or TwoWaves.path Set.univ M k = ⊥ :=
  TwoWaves.pieces or (fun _ => trivial) M

/-- Value: every class of `HF⁺(S³)` comes from `HF^∞(S³)`. -/
theorem infinityImage_threeGenerators (or : analyticDiagram.Orientations) :
    infinityImage or TwoWaves.path Set.univ = ⊤ :=
  TwoWaves.infinityImage_eq_top or fun _ => trivial

/-- Non-example: with the first two of these generators alone, joined by the disk through the
basepoint, the class of least degree of `HF⁺`, here zero, has infinite order and is not in the image
of `π`, and no degree is the least one of the definition of the bottom. -/
theorem not_isLeastFreeDegree_pair :
    ∃ (D : AnalyticDiagram (Manifold.sphereOrientation 3)) (or : D.Orientations)
      (J : D.StructurePath) (G : Set D.Generator)
      (M : {M : D.Generator → ℤ // D.IsRelativeGrading G M ∧ D.gradingIndeterminacy G = 0}),
      (∃ g ∈ plusPiece or J G M 0,
        (∀ r : ℤ, r ≠ 0 → Polynomial.C r • g ≠ 0) ∧ g ∉ infinityImage or J G) ∧
      (∀ k < 0, plusPiece or J G M k = ⊥) ∧
      ∀ a d, ¬ IsLeastFreeDegree (plusPiece or J G M) (infinityImage or J G) a d := by
  classical
  obtain ⟨or⟩ := analyticDiagram.nonempty_orientations
  obtain ⟨ε, δ, h⟩ := TwoWaves.exists_integralCoefficients or
  have h01 : generator 0 ≠ generator 1 := fun h =>
    absurd (FloerTheory.GenusOneExample.generator_bijective.1 h) (by decide)
  let G : Set analyticDiagram.Generator := {generator 0, generator 1}
  have : Finite G := Set.toFinite _
  refine ⟨analyticDiagram, or, TwoWaves.path, G, ⟨_, TwoWaves.isRelativeGrading_degree G⟩,
    not_isTowerBottom_pair (c := integralCoefficients or TwoWaves.path G)
      (x := ⟨generator 1, Or.inr rfl⟩) (y := ⟨generator 0, Or.inl rfl⟩) δ.ne_zero
      (fun h => h01 (congrArg Subtype.val h).symm)
      (by rintro ⟨u, rfl | rfl⟩; exacts [Or.inr rfl, Or.inl rfl]) ?_
      (M := fun x => TwoWaves.degree x.1) (TwoWaves.degree_generator 1)
      (TwoWaves.degree_generator 0)⟩
  funext ⟨x, hx⟩ ⟨y, hy⟩ n
  rcases id hx with rfl | rfl <;> rcases id hy with rfl | rfl
  · exact (h _ 0 0 hx hy n).trans (by simp [arrowCoeff, Subtype.ext_iff, h01])
  · exact (h _ 0 1 hx hy n).trans (by simp [arrowCoeff, Subtype.ext_iff, h01])
  · exact (h _ 1 0 hx hy n).trans (by simp [arrowCoeff])
  · exact (h _ 1 1 hx hy n).trans (by simp [arrowCoeff, Subtype.ext_iff, h01.symm])

/-- Value: the correction term of the three-sphere.  Given that there is an absolute grading, the
bottom on this diagram is zero for every system of orientations and structure. -/
theorem isTowerBottom_threeGenerators (hdeg : ∃ deg : DegreeFamily, IsAbsoluteGrading deg)
    (or : analyticDiagram.Orientations)
    (t : Manifold.VectorFieldClass (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (d : ℚ) :
    IsTowerBottom or TwoWaves.path t d ↔ d = 0 :=
  TwoWaves.isTowerBottom_iff hdeg or t d

/-- A bottom can be read from this diagram: the three-sphere is a rational homology sphere, the
diagram is admissible, of positive genus, and the path is generic.  Every class of `HF⁺` is a value
of `π` there. -/
theorem exists_isTowerDatum :
    ∃ (D : AnalyticDiagram (Manifold.sphereOrientation 3)) (J : D.StructurePath)
      (t : Manifold.VectorFieldClass (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      IsTowerDatum D J t ∧ ∀ or : D.Orientations, infinityImage or J (D.spinGenerators t) = ⊤ := by
  refine ⟨analyticDiagram, TwoWaves.path, Manifold.VectorFieldClass.mk _
      Manifold3.isRelativeVectorField_quatFrame_single,
    ⟨isRationalHomologySphere_of_homeomorph_sphere (Homeomorph.refl _), Nat.one_pos,
      FloerTheory.GenusOneExample.isAdmissibleFor _ _, TwoWaves.path_mem_genericPaths⟩, fun or =>
    TwoWaves.infinityImage_eq_top or fun x => ?_⟩
  rw [FloerTheory.GenusOneExample.spinGenerators_eq_univ]
  trivial

/-- Non-example: zero endomorphisms are no almost complex structures, so on no diagram the path of
them is one at which the bottom is read. -/
theorem not_isTowerDatum_zero {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y]
    {o : Manifold.Orientation (𝓡 3) Y} (D : AnalyticDiagram o)
    (t : Manifold.VectorFieldClass (𝓡 3) Y) : ¬ IsTowerDatum D (fun _ _ => 0) t := by
  rintro ⟨-, hg, -, ⟨⟨h, -⟩, -⟩, -⟩
  have h1 : (0 : ℂ) = -1 := congrFun (h 0 (Set.left_mem_Icc.2 zero_le_one)
    (SymmetricProductSpace.mk fun _ => D.basepoint) fun _ => (1 : ℂ))
      (⟨0, hg⟩ : Fin D.genus)
  exact neg_ne_zero.2 one_ne_zero h1.symm

end ThreeGenerators

section SphereCircle

open scoped Manifold ContDiff
open FloerTheory.SphereCircleVertex (torusDiagram)
open Manifold3.RationalHomologySphereSanity

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- On the diagram of `S² × S¹` the heights of the crossings are a relative grading, without
indeterminacy. -/
theorem isRelativeGrading_height (P : TwoBigons.BigonPair (Set.range ∘ torusDiagram.lower)
    (Set.range ∘ torusDiagram.upper) torusDiagram.basepoint) (G : Set torusDiagram.Generator) :
    torusDiagram.IsRelativeGrading G P.height ∧ torusDiagram.gradingIndeterminacy G = 0 := by
  refine And.symm (RelativeGradingSanity.isRelativeGradingModel_iff_exact.1 ?_)
  intro x _ y _ φ μ n hμ hn
  rw [(P.isMaslovIndex_iff x y φ μ).1 hμ, (P.multiplicity_iff x y φ n).1 hn, mul_zero, sub_zero]

/-- Value: with the first of these systems every part of `HF⁺(S² × S¹)` from the degree of one
crossing up is `ℤ`, and so is every part of `HF^∞(S² × S¹)`; with the second the parts are in turn
`ℤ/2` and zero. -/
theorem pieces_sphereCircle :
    ∃ (or or' : torusDiagram.Orientations) (y : torusDiagram.Generator),
      ∀ M : {M : torusDiagram.Generator → ℤ // torusDiagram.IsRelativeGrading Set.univ M ∧
          torusDiagram.gradingIndeterminacy Set.univ = 0},
        ((∀ i : ℕ, Nonempty (plusPiece or TwoBigons.path Set.univ M (M.1 y + i) ≃+ ℤ)) ∧
          ∀ i : ℤ, Nonempty (infinityPiece or TwoBigons.path Set.univ M (M.1 y + i) ≃+ ℤ)) ∧
        (∀ i : ℕ, Nonempty (plusPiece or' TwoBigons.path Set.univ M (M.1 y + 2 * i) ≃+ ZMod 2) ∧
          plusPiece or' TwoBigons.path Set.univ M (M.1 y + 2 * i + 1) = ⊥) ∧
        ∀ i : ℤ,
          Nonempty (infinityPiece or' TwoBigons.path Set.univ M (M.1 y + 2 * i) ≃+ ZMod 2) ∧
            infinityPiece or' TwoBigons.path Set.univ M (M.1 y + 2 * i + 1) = ⊥ := by
  obtain ⟨or, or', y, h⟩ := TwoBigons.exists_pieces
  exact ⟨or, or', y, fun M => h (fun _ => trivial) M⟩

/-- Value: for both systems every class of `HF⁺` is a value of `π`.  With the first of them the
bottom of the tower of the structure of the two crossings is the degree of the lower one, in any
degrees; with the second `HF^∞` is all torsion and no number is a bottom, for any structure. -/
theorem isTowerBottomIn_sphereCircle :
    ∃ (or or' : torusDiagram.Orientations)
      (t : Manifold.VectorFieldClass (𝓡 3) SphereCircleModel.Space) (y : torusDiagram.Generator),
      (infinityImage or TwoBigons.path (torusDiagram.spinGenerators t) = ⊤ ∧
        infinityImage or' TwoBigons.path (torusDiagram.spinGenerators t) = ⊤) ∧
      ∀ deg : DegreeFamily,
        (∀ d, IsTowerBottomIn deg or TwoBigons.path t d ↔
          (∃ M a, IsLiftedGrading deg torusDiagram t M a) ∧ d = deg torusDiagram y) ∧
        ∀ t' d, ¬ IsTowerBottomIn deg or' TwoBigons.path t' d := by
  obtain ⟨P⟩ := TwoBigons.nonempty_bigonPair_diagram
  obtain ⟨or, or', ε, h⟩ := TwoBigons.exists_orientations P
  obtain ⟨t, ht, ht'⟩ := TwoBigons.exists_spinGenerators
  have hP : P.height P.start = P.height P.finish + 1 := by
    rw [P.height_eq.1, P.height_eq.2]
    rfl
  refine ⟨or, or', t, P.finish, ⟨(h ht).1.levelInfinityImage_eq_top (M := fun x => P.height x.1) hP,
    (h ht).2.levelInfinityImage_eq_top (M := fun x => P.height x.1) hP⟩,
    fun deg => ⟨fun d => ?_, fun t' d => ?_⟩⟩
  · have h0 := (isRelativeGrading_height P (torusDiagram.spinGenerators t)).2
    constructor
    · rintro ⟨M, a, hl, hb⟩
      exact ⟨⟨M.1, a, hl⟩, ((TwoBigons.isLeastFreeDegree_iff P ht (h ht).1 M a d).1 hb).2.trans
        (hl.2 _ (ht _)).symm⟩
    · rintro ⟨⟨M, a, hl⟩, rfl⟩
      exact ⟨⟨M, hl.1, h0⟩, a, hl, (TwoBigons.isLeastFreeDegree_iff P ht (h ht).1 _ a _).2
        ⟨rfl, hl.2 _ (ht _)⟩⟩
  · by_cases hne : t' = t
    · subst hne
      rintro ⟨M, a, hl, hb⟩
      exact mul_ne_zero two_ne_zero ε.ne_zero
        ((TwoBigons.isLeastFreeDegree_iff P ht (h ht).2 M a d).1 hb).1
    · exact not_isTowerBottomIn_empty deg or' _ t' (ht' t' hne) d

/-- Non-example: `S² × S¹` is no rational homology sphere.  So no bottom is read from its diagram,
although this is admissible, of positive genus, and has a generic path. -/
theorem not_isTowerBottom_sphereCircle :
    ∃ (D : AnalyticDiagram SphereCircleModel.orientation) (J : D.StructurePath)
      (t : Manifold.VectorFieldClass (𝓡 3) SphereCircleModel.Space),
      (0 < D.genus ∧ D.IsAdmissibleFor .infinity t ∧ J ∈ GenericPaths D) ∧
        ¬ IsTowerDatum D J t ∧ ∀ (or : D.Orientations) (d : ℚ), ¬ IsTowerBottom or J t d := by
  obtain ⟨J, hJ⟩ := FloerTheory.SphereCircleVertex.genericPaths_nonempty
  have h {t} : ¬ IsTowerDatum torusDiagram J t := fun h => by
    have h1 := firstHomologyOrder_pos h.1
    rw [firstHomologyOrder_eq_of_homeomorph (Homeomorph.prodComm _ _),
      not_isRationalHomologySphere_circle_prod_sphere.1] at h1
    exact lt_irrefl 0 h1
  exact ⟨torusDiagram, J, SphereCircleModel.frameClass, ⟨Nat.one_pos,
    FloerTheory.SphereCircleVertex.isAdmissibleFor_frame .infinity, hJ⟩, h, fun _ _ hd => h hd.1⟩

/-- There the class of least degree of `HF⁺`, here zero, has order two and is in the image of `π`:
no degree is the least one of the definition of the bottom. -/
theorem not_isLeastFreeDegree_sphereCircle :
    ∃ (D : AnalyticDiagram SphereCircleModel.orientation) (or : D.Orientations)
      (J : D.StructurePath) (G : Set D.Generator)
      (M : {M : D.Generator → ℤ // D.IsRelativeGrading G M ∧ D.gradingIndeterminacy G = 0}),
      (∃ g ∈ plusPiece or J G M 0, g ≠ 0 ∧ (2 : ℤ) • g = 0 ∧ g ∈ infinityImage or J G) ∧
      (∀ k < 0, plusPiece or J G M k = ⊥) ∧
      ∀ a d, ¬ IsLeastFreeDegree (plusPiece or J G M) (infinityImage or J G) a d := by
  obtain ⟨P⟩ := TwoBigons.nonempty_bigonPair_diagram
  obtain ⟨_, or, ε, hP⟩ := TwoBigons.exists_orientations P
  have h := (hP Set.mem_univ).2.exists_torsion (M := fun x => P.height x.1) P.height_eq.2
    P.height_eq.1 (by rw [Int.natAbs_mul, Int.units_natAbs]; rfl)
  beta_reduce at h
  exact ⟨torusDiagram, or, TwoBigons.path, Set.univ, ⟨P.height, isRelativeGrading_height P _⟩, h⟩

end SphereCircle

end InfinityImageSanity

end FloerAnalysis

end
