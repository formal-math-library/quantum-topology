import Canon.DefectTQFT.FRS.TwoPointSheets
import Canon.Lemmas.CGP.UnitBall.Tube
import Canon.Lemmas.DefectTQFT.FRS.ArcBall.Example
import Canon.Lemmas.DefectTQFT.FRS.FlatDouble
import Canon.Lemmas.DefectTQFT.FRS.FlatSheets
import Canon.Lemmas.DefectTQFT.FRS.RoundCut
import Canon.Lemmas.DefectTQFT.FRS.RoundSheets
import Canon.Lemmas.DefectTQFT.FRS.RoundTwoPoint
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.SphereFrame
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Tests for the sheets of the two-point correlators

* Real examples: the round sphere with fields at its poles and the flat disc with fields at its
  top and bottom, with their coordinates in space and in the plane.
* What fails: the disc is no two-point sphere, the sphere no two-point disc; coordinates turned
  by half a turn about the axis, or read through a mirror, are not coordinates.
* Values: the coordinates fill what they should, the germs at the two poles point oppositely,
  both insertions are on the boundary of the disc; each ball has its coupon.
* Both sheets are connected, carry the given labels and fields and no others, and the germs of the
  disc cannot be turned round; the coordinates of a filled sphere carry its orientation to that by
  the outward normal.
* Real example: the unit ball with an arc and a coupon is one arc ball.
* Real examples and failures: the coordinates of the doubles of the two sheets.
-/

noncomputable section

universe w v u

namespace DefectTQFT.FRS.TwoPointSheetsTest

open CategoryTheory MonoidalCategory MonObj RibbonGraphB Set
open DefectTQFT.RoundSheets DefectTQFT.RoundSphere DefectTQFT.FlatDisc
open scoped Manifold ContDiff

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A]

section Sphere

variable {l r : Bool → C} (φ : ∀ b, (l b ⊗ A) ⊗ r b ⟶ A)
  (hφ : ∀ b, φ b ∈ bulkFields k A (l b) (r b))

/-- The round sphere with its coordinates is a two-point sphere. -/
theorem exists_twoPointSphere :
    ∃ T : TwoPointSphere A (l true) (r true) (l false) (r false)
        ⟨φ true, hφ true⟩ ⟨φ false, hφ false⟩,
      T.sheet = spherePair φ hφ ∧ HEq T.coord RoundSheets.coord :=
  ⟨sphereTwoPoint φ hφ, rfl, HEq.rfl⟩

theorem coord_pole (b : Bool) :
    RoundSheets.coord (toSheet (polePt b)) = (0, 0, heightSign b) := by
  rw [← spaceMap_pole]
  exact RoundSheets.coord_spaceMap (by cases b <;> norm_num [sqLength, heightSign])

/-- The germ at a pole in coordinates. -/
theorem mfderiv_coord_germ (b : Bool) :
    (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ × ℝ) RoundSheets.coord (toSheet (polePt b))
        (sheetVec b (-heightSign b, 0, 0)) : ℝ × ℝ × ℝ) =
      ((1 / 2 : ℝ) * -heightSign b, 0, 0) := by
  have hp : sqLength ((0, 0, heightSign b) : ℝ × ℝ × ℝ) = 1 := by
    cases b <;> norm_num [sqLength, heightSign]
  have h := mfderiv_coord_spaceMap (v := (-heightSign b, 0, 0)) hp (by simp)
  rw [spaceMap_pole] at h
  generalize hT : (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ × ℝ) RoundSheets.coord (toSheet (polePt b)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ × ℝ) = T at h ⊢
  refine (congrArg T (mfderiv_spaceMap_pole b _)).trans ((map_smul T _ _).trans ?_)
  refine (congrArg ((1 / 2 : ℝ) • ·) h).trans ?_
  show (1 / 2 : ℝ) • ((-heightSign b, 0, 0) : ℝ × ℝ × ℝ) = _
  simp

/-- The rotation by a half turn about the axis. -/
def halfTurn : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  (-ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((-((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))

/-- What fails: with the coordinates turned by half a turn about the axis the germs point
backwards, so the round sphere is then no two-point sphere. -/
theorem not_twoPointSphere_halfTurn :
    ¬ ∃ T : TwoPointSphere A (l true) (r true) (l false) (r false) ⟨φ true, hφ true⟩
      ⟨φ false, hφ false⟩,
      T.sheet = spherePair φ hφ ∧ HEq T.coord (halfTurn ∘ RoundSheets.coord) := by
  rintro ⟨T, hX, hf⟩
  obtain ⟨X, f, _, _, _, _, e, _, hpole, _, _⟩ := T
  dsimp only at hX hf
  subst hX
  obtain rfl := eq_of_heq hf
  obtain ⟨hpt, c, hc, hd⟩ := hpole true
  obtain ⟨b, hb⟩ : ∃ b : Bool, b = e true := ⟨_, rfl⟩
  rw [← hb] at hpt hd
  obtain rfl : b = true := by
    have h : (halfTurn (RoundSheets.coord (toSheet (polePt b)))).2.2 = 1 :=
      congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hpt
    rw [coord_pole] at h
    cases b <;> norm_num [halfTurn, heightSign] at h <;> rfl
  have e' := (mfderiv_comp_apply (toSheet (polePt true))
    halfTurn.differentiableAt.mdifferentiableAt
    (contMDiff_coord.mdifferentiable (by simp) _) _).symm.trans hd
  rw [mfderiv_eq_fderiv, halfTurn.fderiv] at e'
  have e3 := congrArg Prod.fst
    ((congrArg halfTurn (mfderiv_coord_germ true)).symm.trans e')
  simp [halfTurn, heightSign, side] at e3
  linarith

end Sphere

section SphereFields

/-- The round sphere with the field `φ` at both poles is a sheet for `φ` and `φ` alone. -/
theorem eq_of_twoPointSphere {i j : C} {φ φ₁ φ₂ : bulkFields k A i j}
    (T : TwoPointSphere A i j i j φ₁ φ₂)
    (h : T.sheet = spherePair (fun _ => φ.1) fun _ => φ.2) : φ₁ = φ ∧ φ₂ = φ := by
  obtain ⟨X, f, _, _, _, _, e, _, _, hu, hl⟩ := T
  dsimp only at h
  subst h
  exact ⟨Subtype.ext ((Arrow.mk_inj _ _).1 hu.2.2).symm,
    Subtype.ext ((Arrow.mk_inj _ _).1 hl.2.2).symm⟩

/-- The round sphere with a field at both poles is a sheet for the labels of this field alone. -/
theorem label_eq_of_twoPointSphere {i j i' j' i₀ j₀ : C} {φ₀ : bulkFields k A i₀ j₀}
    {φ : bulkFields k A i j} {φ' : bulkFields k A i' j'} (T : TwoPointSphere A i j i' j' φ φ')
    (h : T.sheet = spherePair (fun _ => φ₀.1) fun _ => φ₀.2) :
    i = i₀ ∧ j = j₀ ∧ i' = i₀ ∧ j' = j₀ := by
  obtain ⟨X, f, _, _, _, _, e, _, _, hu, hl⟩ := T
  dsimp only at h
  subst h
  exact ⟨hu.1.symm, hu.2.1.symm, hl.1.symm, hl.2.1.symm⟩

end SphereFields

section SphereLaws

variable {i j i' j' : C} {φ : bulkFields k A i j} {φ' : bulkFields k A i' j'}
  (T : TwoPointSphere A i j i' j' φ φ')

include T in
/-- A two-point sphere has two bulk and no boundary insertions. -/
theorem card_twoPointSphere :
    Fintype.card T.sheet.Bulk = 2 ∧ Fintype.card T.sheet.Bdry = 0 :=
  ⟨by rw [← Fintype.card_congr T.bulkEquiv, Fintype.card_bool],
    Fintype.card_eq_zero_iff.2 T.isEmpty_bdry⟩

include T in
/-- A point of the equator is a coordinate. -/
theorem equator_twoPointSphere : ((1, 0, 0) : ℝ × ℝ × ℝ) ∈ range T.coord := by
  rw [T.coord_range]
  simp [roundSphere]

include T in
/-- What fails: the disc with two boundary insertions is no two-point sphere. -/
theorem twoPointSphere_ne_disc {ms : Bool → Mod C A} {c : Bool → C}
    (ψ : ∀ b, (ms b).X ⊗ c b ⟶ (ms (!b)).X)
    (hψ : ∀ b, ψ b ∈ boundaryFields k (ms b) (ms (!b)) (c b)) :
    T.sheet ≠ discPair ms ψ hψ := fun h => by
  have h2 := (card_twoPointSphere T).2
  rw [h] at h2
  exact absurd h2 (@Fintype.card_ne_zero _ _ ⟨true⟩)

include T in
/-- A value: at the north pole the germ points to negative, at the south to positive `x`. -/
theorem germ_twoPointSphere :
    (∃ c > (0 : ℝ), (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ × ℝ) T.coord
        (T.sheet.bulkPt (T.bulkEquiv true)) (T.sheet.bulkVec (T.bulkEquiv true)) : ℝ × ℝ × ℝ) =
      (-c, 0, 0)) ∧
    ∃ c > (0 : ℝ), (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ × ℝ) T.coord
        (T.sheet.bulkPt (T.bulkEquiv false)) (T.sheet.bulkVec (T.bulkEquiv false)) : ℝ × ℝ × ℝ) =
      (c, 0, 0) := by
  obtain ⟨-, c, hc, h⟩ := T.bulk_pole true
  obtain ⟨-, d, hd, h'⟩ := T.bulk_pole false
  exact ⟨⟨c, hc, h.trans (by simp [side]; rfl)⟩, d, hd, h'.trans (by simp [side]; rfl)⟩

include T in
/-- The insertions are at different points, at height `1` and `-1`. -/
theorem height_twoPointSphere :
    (T.coord (T.sheet.bulkPt (T.bulkEquiv true))).2.2 = 1 ∧
      (T.coord (T.sheet.bulkPt (T.bulkEquiv false))).2.2 = -1 := by
  rw [(T.bulk_pole true).1, (T.bulk_pole false).1]
  simp [pole]

include T in
/-- The sheet of the two-point correlator on the sphere is connected. -/
theorem connectedSpace_twoPointSphere : ConnectedSpace T.sheet.carrier := by
  have h : _root_.IsConnected (range T.coord) := by
    have h := (isConnected_sphere (E := EuclideanSpace ℝ (Fin 3))
      (by rw [rank_eq_card_basis (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]; norm_num)
      0 zero_le_one).image (fun e => ((e 0, e 1, e 2) : ℝ × ℝ × ℝ)) (by fun_prop)
    convert h
    rw [T.coord_range]
    ext p
    constructor
    · intro hp
      refine ⟨toE3 p, ?_, rfl⟩
      rw [mem_sphere_zero_iff_norm, norm_toE3, Real.sqrt_eq_one]
      exact hp
    · rintro ⟨e, he, rfl⟩
      have := sqLength_spacePoint ⟨e, he⟩
      exact this
  have := isConnected_iff_connectedSpace.1 h
  have he := T.coord_smooth.continuous.isClosedEmbedding T.coord_injective
  exact he.isEmbedding.toHomeomorph.symm.surjective.connectedSpace
    he.isEmbedding.toHomeomorph.symm.continuous

end SphereLaws

section Disc

variable {ms : Bool → Mod C A} {c : Bool → C} (ψ : ∀ b, (ms b).X ⊗ c b ⟶ (ms (!b)).X)
  (hψ : ∀ b, ψ b ∈ boundaryFields k (ms b) (ms (!b)) (c b))

/-- Real example: the flat disc with the fields at its top and bottom. -/
def flatTwoPoint : TwoPointDisc A (ms true) (ms false) (c true) (c false)
    ⟨ψ true, hψ true⟩ ⟨ψ false, hψ false⟩ where
  sheet := discPair ms ψ hψ
  coord := flatCoord
  coord_smooth := contMDiff_flatCoord
  coord_injective := flatCoord_injective
  coord_range := range_flatCoord
  coord_positive _ u v h := (FlatDisc.isPositivePair_iff u v).1 h
  isEmpty_bulk := inferInstanceAs (IsEmpty Empty)
  bdryEquiv := Equiv.refl Bool
  bdry_pole b := ⟨flatCoord_end b, isBoundaryPositive_endVec b⟩
  upper_field := ⟨rfl, rfl, rfl, rfl⟩
  lower_field := ⟨rfl, rfl, rfl, rfl⟩

/-- The flat disc with its coordinates is a two-point disc. -/
theorem exists_twoPointDisc :
    ∃ T : TwoPointDisc A (ms true) (ms false) (c true) (c false)
        ⟨ψ true, hψ true⟩ ⟨ψ false, hψ false⟩,
      T.sheet = discPair ms ψ hψ ∧ HEq T.coord flatCoord :=
  ⟨flatTwoPoint ψ hψ, rfl, HEq.rfl⟩

/-- A value: the half `x < 0` of the boundary of the flat disc has the source of `ψ`, the half
`x > 0` its target. -/
theorem label_twoPointDisc (x) :
    ((flatCoord x.1).1 < 0 → (flatTwoPoint ψ hψ).sheet.segmentLabel x = ms true) ∧
      (0 < (flatCoord x.1).1 → (flatTwoPoint ψ hψ).sheet.segmentLabel x = ms false) :=
  ⟨fun h => if_pos h, fun h => if_neg h.not_gt⟩

/-- What fails: read through the mirror `(x, y) ↦ (-x, y)` the flat disc is no two-point disc. -/
theorem not_twoPointDisc_mirror :
    ¬ ∃ T : TwoPointDisc A (ms true) (ms false) (c true) (c false) ⟨ψ true, hψ true⟩
      ⟨ψ false, hψ false⟩, T.sheet = discPair ms ψ hψ ∧
        HEq T.coord fun x => ((-(flatCoord x).1, (flatCoord x).2) : ℝ × ℝ) := by
  rintro ⟨T, hX, hf⟩
  obtain ⟨X, f, _, _, _, h, _, _, _, _, _⟩ := T
  dsimp only at hX hf
  subst hX
  have hf := eq_of_heq hf
  let L : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
    (-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  obtain rfl : f = L ∘ flatCoord := hf.trans (funext fun x => rfl)
  have hp : ((0, 0) : ℝ × ℝ) ∈ FlatDisc.disc := by simp [FlatDisc.disc]
  have hv := isPositivePair_flatPt hp isOpen_univ trivial (v := (0, 1)) (w := (1, 0)) (by norm_num)
  have e : ∀ v : TangentSpace (𝓡∂ 2) (flatPt (0, 0)),
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) (L ∘ flatCoord) (flatPt (0, 0)) v : ℝ × ℝ) =
        L (flatDeriv v) := fun v => by
    refine (mfderiv_comp_apply _ L.differentiableAt.mdifferentiableAt
      (contMDiff_flatCoord.mdifferentiable (by simp) _) v).trans ?_
    rw [mfderiv_eq_fderiv, L.fderiv]
    rfl
  have h' := h _ _ _ hv
  have hl : ∀ w : ℝ × ℝ, (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) (L ∘ flatCoord) (flatPt (0, 0))
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) flatPt (FlatDisc.disc ∩ univ) (0, 0) w) : ℝ × ℝ) = L w :=
    fun w => (e _).trans (congrArg L (flatDeriv_mfderivWithin hp isOpen_univ (mem_univ _) w))
  dsimp only at h'
  have key : ∀ p q : ℝ × ℝ, L (0, 1) = p → L (1, 0) = q → p.1 * q.2 - p.2 * q.1 < 0 := by
    rintro _ _ rfl rfl
    have h1 := hl (0, 1)
    have h2 := hl (1, 0)
    exact lt_of_eq_of_lt (congrArg₂ (fun p q : ℝ × ℝ => p.1 * q.2 - p.2 * q.1) h1 h2).symm h'
  have := key (0, 1) (-1, 0) (by simp [L]) (by simp [L])
  norm_num at this

/-- The flat disc with its boundary germs turned round. -/
def turnedDisc : WorldSheet k A :=
  { discPair ms ψ hψ with
    bdryVec := fun b => -endVec b
    bdryVec_ne_zero := fun b => neg_ne_zero.2 (endVec_ne_zero b)
    bdryVec_tangent := fun b => neg_eq_zero.2 (endVec_zero b) }

/-- What fails: the disc with its germs turned round is no sheet of the two-point correlator. -/
theorem not_twoPointDisc_turned
    (T : TwoPointDisc A (ms true) (ms false) (c true) (c false) ⟨ψ true, hψ true⟩
      ⟨ψ false, hψ false⟩) : T.sheet ≠ turnedDisc ψ hψ := by
  obtain ⟨X, f, _, _, _, _, _, e, hpole, _, _⟩ := T
  rintro rfl
  obtain ⟨σ, -, hσ⟩ := exists_sign_isBoundaryPositive BordismB.planarDisc.orientation
    (rimPath (endAngle (e true)))
  have h1 := ((hσ _).1 (isBoundaryPositive_endVec (e true))).2
  have h2 : 0 < σ * -tangentCoord (endVec (e true)) 1 := ((hσ _).1 (hpole true).2).2
  linarith

end Disc

section DiscFields

/-- The flat disc with the field `ψ` at top and bottom is a sheet for `ψ` and `ψ` alone. -/
theorem eq_of_twoPointDisc {M : Mod C A} {U : C} {ψ ψ₁ ψ₂ : boundaryFields k M M U}
    (T : TwoPointDisc A M M U U ψ₁ ψ₂)
    (h : T.sheet = discPair (fun _ => M) (fun _ => ψ.1) fun _ => ψ.2) : ψ₁ = ψ ∧ ψ₂ = ψ := by
  obtain ⟨X, f, _, _, _, _, _, e, _, hu, hl⟩ := T
  dsimp only at h
  subst h
  exact ⟨Subtype.ext ((Arrow.mk_inj _ _).1 hu.2.2.2).symm,
    Subtype.ext ((Arrow.mk_inj _ _).1 hl.2.2.2).symm⟩

/-- The flat disc with a field at top and bottom is a sheet for the labels of this field alone. -/
theorem label_eq_of_twoPointDisc {M N M₀ : Mod C A} {U U' U₀ : C} {ψ₀ : boundaryFields k M₀ M₀ U₀}
    {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'}
    (T : TwoPointDisc A M N U U' ψ ψ')
    (h : T.sheet = discPair (fun _ => M₀) (fun _ => ψ₀.1) fun _ => ψ₀.2) :
    M = M₀ ∧ N = M₀ ∧ U = U₀ ∧ U' = U₀ := by
  obtain ⟨X, f, _, _, _, _, _, e, _, hu, hl⟩ := T
  dsimp only at h
  subst h
  exact ⟨hu.2.1.symm, hu.2.2.1.symm, hu.1.symm, hl.1.symm⟩

end DiscFields

section DiscLaws

variable {M N : Mod C A} {U U' : C} {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'}
  (T : TwoPointDisc A M N U U' ψ ψ')

include T in
/-- A two-point disc has two boundary and no bulk insertions. -/
theorem card_twoPointDisc :
    Fintype.card T.sheet.Bdry = 2 ∧ Fintype.card T.sheet.Bulk = 0 :=
  ⟨by rw [← Fintype.card_congr T.bdryEquiv, Fintype.card_bool],
    Fintype.card_eq_zero_iff.2 T.isEmpty_bulk⟩

include T in
/-- The right end of the horizontal diameter is a coordinate. -/
theorem right_twoPointDisc : ((1, 0) : ℝ × ℝ) ∈ range T.coord := by
  rw [T.coord_range]
  simp [unitDisc]

include T in
/-- What fails: the sphere with two bulk insertions is no two-point disc. -/
theorem twoPointDisc_ne_sphere {l r : Bool → C} (φ : ∀ b, (l b ⊗ A) ⊗ r b ⟶ A)
    (hφ : ∀ b, φ b ∈ bulkFields k A (l b) (r b)) : T.sheet ≠ spherePair φ hφ := fun h => by
  have h2 := (card_twoPointDisc T).2
  rw [h] at h2
  exact absurd h2 (@Fintype.card_ne_zero _ _ ⟨true⟩)

include T in
/-- The insertions are on the circle, at height `1` and `-1`. -/
theorem height_twoPointDisc :
    T.coord (T.sheet.bdryPt (T.bdryEquiv true)) = (0, 1) ∧
      T.coord (T.sheet.bdryPt (T.bdryEquiv false)) = (0, -1) := by
  rw [(T.bdry_pole true).1, (T.bdry_pole false).1]
  simp [side]

include T in
/-- The sheet of the two-point correlator on the disc is connected. -/
theorem connectedSpace_twoPointDisc : ConnectedSpace T.sheet.carrier := by
  have h : _root_.IsConnected (range T.coord) := by
    rw [T.coord_range]
    refine (StarConvex.isPathConnected (a := (0 : ℝ × ℝ)) (starConvex_zero_iff.2
      fun p hp a h0 h1 => ?_) (by simp [unitDisc])).isConnected
    have hp' : p.1 ^ 2 + p.2 ^ 2 ≤ 1 := hp
    show (a * p.1) ^ 2 + (a * p.2) ^ 2 ≤ 1
    nlinarith [mul_nonneg h0 h0, sq_nonneg p.1, sq_nonneg p.2]
  have := isConnected_iff_connectedSpace.1 h
  have he := T.coord_smooth.continuous.isClosedEmbedding T.coord_injective
  exact he.isEmbedding.toHomeomorph.symm.surjective.connectedSpace
    he.isEmbedding.toHomeomorph.symm.continuous

end DiscLaws

section BallFrames

open CGP.UnitBall

/-- A map that preserves orientation carries every positive frame to a positive frame. -/
private theorem exists_basis_of_preservesAt {E H M E' H' N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' 1 N]
    {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' N} {f : M → N} {x : M}
    (hf : o.PreservesAt o' f x) (h : Module.finrank ℝ E = Module.finrank ℝ E')
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x))
    (hb : b.orientation = o.toFun x) :
    ∃ c : Module.Basis (Fin (Module.finrank ℝ E')) ℝ (TangentSpace I' (f x)),
      c.orientation = o'.toFun (f x) ∧ ∀ i, mfderiv I I' f x (b i) = c (Fin.cast h i) := by
  obtain ⟨T, hT, ho⟩ := hf
  refine ⟨(b.map T).reindex (finCongr h), ?_, fun i => ?_⟩
  · rw [Module.Basis.orientation_reindex, Module.Basis.orientation_map, hb]
    exact ho
  · rw [Module.Basis.reindex_apply, Module.Basis.map_apply]
    exact (hT (b i)).symm

/-- A basis of the reversed orientation of space has negative determinant. -/
theorem det3_neg_of_orientation {c : Module.Basis (Fin (Module.finrank ℝ (ℝ × ℝ × ℝ))) ℝ
    (ℝ × ℝ × ℝ)} (hc : c.orientation = -spaceOrientation) :
    det3 (c (Fin.cast finrank_space.symm 0)) (c (Fin.cast finrank_space.symm 1))
      (c (Fin.cast finrank_space.symm 2)) < 0 := by
  let e := (Module.Basis.ofEquivFun spaceCoord).reindex (finCongr finrank_space.symm)
  have he : e.det c = det3 (c (Fin.cast finrank_space.symm 0)) (c (Fin.cast finrank_space.symm 1))
      (c (Fin.cast finrank_space.symm 2)) := by
    rw [Module.Basis.det_reindex, det_spaceCoord_eq_det3]
    rfl
  have hne : c.orientation ≠ e.orientation := (Module.Basis.orientation_ne_iff_eq_neg _ _).2 hc
  have h1 : ¬ 0 < e.det c := fun h => hne ((Module.Basis.orientation_eq_iff_det_pos e c).2 h).symm
  exact he ▸ lt_of_le_of_ne (not_lt.1 h1) (e.isUnit_det c).ne_zero

/-- At a maximum the differential is not positive on the vectors into the manifold. -/
theorem mfderiv_nonpos_of_forall_le {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {g : M → ℝ} {x : M} (hg : MDifferentiableAt I 𝓘(ℝ, ℝ) g x)
    (hmax : ∀ y, g y ≤ g x) {v : E} (hv : extChartAt I x x + v ∈ range I) :
    @id ℝ (mfderiv I 𝓘(ℝ, ℝ) g x v) ≤ 0 := by
  have hd := ((mdifferentiableAt_iff _ _).1 hg).2.hasFDerivWithinAt
  have h : IsLocalMaxOn (writtenInExtChartAt I 𝓘(ℝ, ℝ) x g) (range I) (extChartAt I x x) :=
    Filter.Eventually.of_forall fun y => by
      simpa only [writtenInExtChartAt, Function.comp_apply, extChartAt_to_inv,
        extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq] using hmax _
  rw [hg.mfderiv]
  exact h.hasFDerivWithinAt_nonpos hd (mem_posTangentConeAt_of_segment_subset
    (I.convex_range.segment_subset (mem_range_self _) hv))

/-- A vector of the unit sphere replaces one that does not point outwards there, in front of two
tangent vectors, with a change of the sign. -/
theorem det3_pos_of_inward {p n u v : ℝ × ℝ × ℝ} (hp : p ∈ roundSphere)
    (hn : p.1 * n.1 + p.2.1 * n.2.1 + p.2.2 * n.2.2 ≤ 0)
    (hu : p.1 * u.1 + p.2.1 * u.2.1 + p.2.2 * u.2.2 = 0)
    (hv : p.1 * v.1 + p.2.1 * v.2.1 + p.2.2 * v.2.2 = 0) (h : det3 n u v < 0) :
    0 < det3 p u v := by
  have hp' : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1 := hp
  have key : (p.1 * n.1 + p.2.1 * n.2.1 + p.2.2 * n.2.2) * det3 p u v = det3 n u v := by
    linear_combination (norm := (simp only [det3]; ring))
      det3 n u v * hp' + det3 p n v * hu + det3 p u n * hv
  by_contra hc
  nlinarith [mul_nonneg_of_nonpos_of_nonpos hn (not_lt.1 hc)]

end BallFrames

section Balls

variable [RightRigidCategory C] {S : DGGPR.DecoratedSurface C} {J : Type}
  {coord : S.surface.carrier → J × (ℝ × ℝ × ℝ)} {colour : J → Bool → C}
  {coupon : ∀ i, colour i true ⟶ (colour i false)ᘁ}
  {B : DGGPR.DecoratedCobordism DGGPR.DecoratedSurface.empty S}

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- Real example: for every pair of colours and every morphism, one round ball with its arc and
coupon. -/
theorem exists_isArcBalls (c : Bool → C) (f : c true ⟶ (c false)ᘁ) :
    ∃ (S : DGGPR.DecoratedSurface C) (coord : S.surface.carrier → Fin 1 × (ℝ × ℝ × ℝ))
      (M : DGGPR.DecoratedCobordism DGGPR.DecoratedSurface.empty S),
      IsArcBalls coord (fun _ => c) (fun _ => f) M :=
  DefectTQFT.ArcBall.exists_isArcBalls c f

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- Real example: the unit ball with the band of the colour `c true` from the north pole and that
of `c false` from the south pole, ending at the coupon `f`, read by its own points. -/
theorem isArcBalls_unitBall (B : CGP.UnitBall.Model) (c : Bool → C)
    (f : c true ⟶ (c false)ᘁ) :
    IsArcBalls (fun s => ((0 : Fin 1), DefectTQFT.ArcBall.ballPoint B (B.W.outEnd s)))
      (fun _ => c) (fun _ => f)
      (⟨B.W, DefectTQFT.ArcBall.arcInBall B ![c true, c false] f, 0⟩ :
        DGGPR.DecoratedCobordism DGGPR.DecoratedSurface.empty
          (DefectTQFT.ArcBall.arcSphere ![c true, c false])) :=
  DefectTQFT.ArcBall.isArcBalls_ball B c f

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- What fails: balls of a weight other than `0`. -/
theorem not_isArcBalls_weight (hw : B.weight ≠ 0) : ¬ IsArcBalls coord colour coupon B :=
  fun h => hw h.1

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- Each ball has its coupon, in the filling. -/
theorem exists_coupon_isArcBalls (h : IsArcBalls coord colour coupon B) (i : J) :
    ∃ w ∈ B.graph.figure.2, w.2 = Arrow.mk (coupon i) := by
  obtain ⟨-, Ψ, -, -, hr, -, -, -, -, δ, hδ, hc⟩ := h
  have hmem : ∀ q : unitSquare,
      ((i, (δ * ((q : ℝ × ℝ).1 - 1 / 2), (0 : ℝ), (1 / 4) * (1 - 2 * (q : ℝ × ℝ).2))) :
        J × (ℝ × ℝ × ℝ)) ∈ range Ψ := fun q => by
    rw [hr]
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := q.2
    refine ⟨mem_univ _, ?_⟩
    show (δ * ((q : ℝ × ℝ).1 - 1 / 2)) ^ 2 + (0 : ℝ) ^ 2 +
      ((1 / 4) * (1 - 2 * (q : ℝ × ℝ).2)) ^ 2 ≤ 1
    have a : (δ * ((q : ℝ × ℝ).1 - 1 / 2)) ^ 2 ≤ 1 / 4 := by
      have : |δ * ((q : ℝ × ℝ).1 - 1 / 2)| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_pos hδ.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hδ.2.le).trans
          (abs_le.2 ⟨by linarith, by linarith⟩)
      nlinarith [sq_abs (δ * ((q : ℝ × ℝ).1 - 1 / 2)), abs_nonneg (δ * ((q : ℝ × ℝ).1 - 1 / 2))]
    nlinarith
  choose w hw using hmem
  refine ⟨(w, Arrow.mk (coupon i)), hc.symm.subset ⟨i, rfl, Homeomorph.refl _, fun q => ?_,
    fun _ => ⟨Iff.rfl, Iff.rfl⟩, fun _ _ _ _ h => h⟩, rfl⟩
  exact hw q

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- What fails: fillings without coupons. -/
theorem not_isArcBalls_bare [Nonempty J] (h0 : B.graph.figure.2 = ∅) :
    ¬ IsArcBalls coord colour coupon B := fun h => by
  obtain ⟨w, hw, -⟩ := exists_coupon_isArcBalls h (Classical.arbitrary J)
  simp [h0] at hw

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- What fails: the unit ball with the coupon `f` is no arc ball with another coupon `g`. -/
theorem not_isArcBalls_unitBall_coupon (B : CGP.UnitBall.Model) (c : Bool → C)
    {f g : c true ⟶ (c false)ᘁ} (hne : f ≠ g) :
    ¬ IsArcBalls (fun s => ((0 : Fin 1), DefectTQFT.ArcBall.ballPoint B (B.W.outEnd s)))
      (fun _ => c) (fun _ => g)
      (⟨B.W, DefectTQFT.ArcBall.arcInBall B ![c true, c false] f, 0⟩ :
        DGGPR.DecoratedCobordism DGGPR.DecoratedSurface.empty
          (DefectTQFT.ArcBall.arcSphere ![c true, c false])) := fun h => by
  obtain ⟨w, hw, hg⟩ := exists_coupon_isArcBalls h 0
  obtain ⟨_, hf, -⟩ := (DefectTQFT.ArcBall.coupon_figure B ![c true, c false] f).subset hw
  exact hne ((Arrow.mk_inj _ _).1 (hf.symm.trans hg))

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- The coordinates carry the orientation of the filled surface to that of the round sphere by the
outward normal. -/
theorem det3_pos_of_isArcBalls (h : IsArcBalls coord colour coupon B)
    (hS : ∀ s, (coord s).2 ∈ roundSphere) (s : S.surface.carrier)
    (b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
      (TangentSpace (𝓡 2) s)) (hb : b.orientation = S.surface.orientation.toFun s) :
    0 < det3 (coord s).2
      (mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun s => (coord s).2) s
        (b (Fin.cast finrank_euclideanSpace_fin.symm 0)))
      (mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun s => (coord s).2) s
        (b (Fin.cast finrank_euclideanSpace_fin.symm 1))) := by
  obtain ⟨-, Ψ, -, -, hr, hsm, hP, hout, -⟩ := h
  let G : B.toBordismB.carrier → ℝ × ℝ × ℝ := fun x => (Ψ x).2
  let F : EuclideanHalfSpace 1 × S.surface.carrier → ℝ × ℝ × ℝ := G ∘ B.toBordismB.outCollar
  let p₀ : EuclideanHalfSpace 1 × S.surface.carrier := (Manifold.halfLineMk 0, s)
  have hcd : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) B.toBordismB.outCollar p₀ :=
    (B.toBordismB.isLocalDiffeomorph_outCollar p₀).mdifferentiableAt (by simp)
  have hGd : MDifferentiableAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) G (B.toBordismB.outCollar p₀) :=
    hsm.mdifferentiable (by simp) (B.toBordismB.outCollar p₀)
  have hFd : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ × ℝ) F p₀ := hGd.comp p₀ hcd
  have hF : (BordismB.halfLine.prod S.surface.orientation).PreservesAt
      (-Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) F p₀ :=
    Manifold.Orientation.PreservesAt.comp (g := G) (f := B.toBordismB.outCollar)
      (Manifold.Orientation.preserves_neg_neg_iff.2 hP (B.toBordismB.outCollar p₀))
      (B.toBordismB.reverses_outCollar p₀) hGd hcd
  obtain ⟨E, hdim, hE, h0, hi⟩ := Manifold.Orientation.exists_basis_halfLine_prod
    S.surface.orientation (Manifold.halfLineMk 0) s b hb
  have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) =
      Module.finrank ℝ (ℝ × ℝ × ℝ) := by
    rw [finrank_space, Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
  obtain ⟨c, hc, hcE⟩ := exists_basis_of_preservesAt hF hfr E hE
  have hneg := det3_neg_of_orientation (c := c) hc
  have hp : F p₀ = (coord s).2 := congrArg Prod.snd (hout s)
  -- the differential on the vectors of the surface
  have hu : ∀ w : TangentSpace (𝓡 2) s,
      (mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun s => (coord s).2) s w : ℝ × ℝ × ℝ) =
        mfderiv ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ × ℝ) F p₀ (0, w) := fun w => by
    have he : (fun s => (coord s).2) = F ∘ fun x => (Manifold.halfLineMk 0, x) :=
      funext fun x => (congrArg Prod.snd (hout x)).symm
    have h := mfderiv_comp_apply (I := 𝓡 2) (I' := (𝓡∂ 1).prod (𝓡 2)) (I'' := 𝓘(ℝ, ℝ × ℝ × ℝ))
      (f := fun x => (Manifold.halfLineMk 0, x)) s hFd
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id) w
    rw [mfderiv_prod_right] at h
    rw [he]
    exact h
  -- the product with the point is maximal there
  let ℓ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := (F p₀).1 • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
    (F p₀).2.1 • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
    (F p₀).2.2 • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hℓ : ∀ v : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2),
      extChartAt ((𝓡∂ 1).prod (𝓡 2)) p₀ p₀ + v ∈ range ((𝓡∂ 1).prod (𝓡 2)) →
        ℓ (mfderiv ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ × ℝ) F p₀ v) ≤ 0 := fun v hv => by
    have hball : ∀ y, sqLength (F y) ≤ 1 := fun y => by
      have h := hr.subset (mem_range_self (B.toBordismB.outCollar y))
      exact h.2
    have hone : sqLength (F p₀) = 1 := hp ▸ hS s
    have hmax : ∀ y, (ℓ ∘ F) y ≤ (ℓ ∘ F) p₀ := fun y => by
      have h1 := hball y
      simp only [sqLength] at h1 hone
      show (F p₀).1 * (F y).1 + (F p₀).2.1 * (F y).2.1 + (F p₀).2.2 * (F y).2.2 ≤
        (F p₀).1 * (F p₀).1 + (F p₀).2.1 * (F p₀).2.1 + (F p₀).2.2 * (F p₀).2.2
      nlinarith [sq_nonneg ((F p₀).1 - (F y).1), sq_nonneg ((F p₀).2.1 - (F y).2.1),
        sq_nonneg ((F p₀).2.2 - (F y).2.2)]
    have h := mfderiv_nonpos_of_forall_le
      (ℓ.differentiableAt.mdifferentiableAt.comp p₀ hFd) hmax hv
    have h' := mfderiv_comp_apply p₀ ℓ.differentiableAt.mdifferentiableAt hFd v
    rw [mfderiv_eq_fderiv, ℓ.fderiv] at h'
    exact le_of_eq_of_le h'.symm h
  have hx : extChartAt (𝓡∂ 1) (Manifold.halfLineMk 0) (Manifold.halfLineMk 0) ∈ range (𝓡∂ 1) :=
    mem_range_self _
  have hin := hℓ (EuclideanSpace.single 0 1, 0) (by
    rw [extChartAt_prod, ModelWithCorners.range_prod]
    refine ⟨?_, by simp⟩
    rw [range_modelWithCornersEuclideanHalfSpace] at hx ⊢
    show 0 ≤ _ + (1 : ℝ)
    exact add_nonneg hx zero_le_one)
  let D : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ × ℝ :=
    mfderiv ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ × ℝ) F p₀
  have hle : ∀ w : EuclideanSpace ℝ (Fin 2), ℓ (D (0, w)) ≤ 0 := fun w => hℓ _ (by
    rw [extChartAt_prod, ModelWithCorners.range_prod]
    exact ⟨by simp, by simp⟩)
  have htan : ∀ w : EuclideanSpace ℝ (Fin 2), ℓ (D (0, w)) = 0 := fun w => by
    have h : ℓ (D (0, -w)) = -ℓ (D (0, w)) := by
      rw [← map_neg, ← map_neg, Prod.neg_mk, neg_zero]
    exact le_antisymm (hle w) (neg_nonpos.1 (h ▸ hle (-w)))
  have hc0 : c (Fin.cast finrank_space.symm 0) = D (EuclideanSpace.single 0 1, 0) :=
    (hcE (Fin.cast hdim 0)).symm.trans (congrArg D h0)
  have hcs : ∀ i : Fin 2, c (Fin.cast finrank_space.symm i.succ) =
      D (0, b (Fin.cast finrank_euclideanSpace_fin.symm i)) := fun i =>
    (hcE (Fin.cast hdim (Fin.cast finrank_euclideanSpace_fin.symm i).succ)).symm.trans
      (congrArg D (hi _))
  have hneg' : det3 (D (EuclideanSpace.single 0 1, 0))
      (D (0, b (Fin.cast finrank_euclideanSpace_fin.symm 0)))
      (D (0, b (Fin.cast finrank_euclideanSpace_fin.symm 1))) < 0 := by
    rw [← hc0, ← hcs, ← hcs]
    exact hneg
  rw [hu, hu, ← hp]
  exact det3_pos_of_inward (hp ▸ hS s) hin (htan _) (htan _) hneg'

end Balls

section Doubles

variable {l r : Bool → C} (φ : ∀ b, (l b ⊗ A) ⊗ r b ⟶ A)
  (hφ : ∀ b, φ b ∈ bulkFields k A (l b) (r b))

/-- Real example: the two spheres of the double of the round sphere are read by their own points,
the lower one being the reflected sheet. -/
theorem isSphereDoubleCoord_round :
    IsSphereDoubleCoord (sphereTwoPoint φ hφ) (sphereDouble φ hφ)
      (Sum.elim (fun q => (0, spacePoint q)) fun q => (1, spacePoint q)) :=
  isSphereDoubleCoord_sphereTwoPoint φ hφ

/-- What fails: the numbers of the two spheres exchanged. -/
theorem not_isSphereDoubleCoord_swap :
    ¬ IsSphereDoubleCoord (sphereTwoPoint φ hφ) (sphereDouble φ hφ)
      (Sum.elim (fun q => (1, spacePoint q)) fun q => (0, spacePoint q)) := fun h => by
  have h1 := congrArg Prod.fst
    ((h (Sum.inl (polePt true))).trans (if_pos zero_lt_one))
  exact absurd (show (1 : Fin 2) = 0 from h1) one_ne_zero

variable {ms : Bool → Mod C A} {c : Bool → C} (ψ : ∀ b, (ms b).X ⊗ c b ⟶ (ms (!b)).X)
  (hψ : ∀ b, ψ b ∈ boundaryFields k (ms b) (ms (!b)) (c b))

/-- Real example: the round sphere over the flat disc is read by its points, the disc being the
plane `y = 0` and the upper sheet the half `y > 0`. -/
theorem isDiscDoubleCoord_flat :
    IsDiscDoubleCoord (flatTwoPoint ψ hψ) (flatDouble ms ψ hψ) fun s => (0, spacePoint s) := by
  intro s
  have hd : flatCoord (flatProj s) = planeLin (spacePoint s) := flatCoord_flatProj s
  have hs := sqLength_spacePoint s
  show ((0 : Fin 1), spacePoint s) = (0, ((flatCoord (flatProj s)).1,
    (if 0 ≤ flatSide s then (1 : ℝ) else -1) * Real.sqrt (1 - (flatCoord (flatProj s)).1 ^ 2 -
      (flatCoord (flatProj s)).2 ^ 2), (flatCoord (flatProj s)).2))
  rw [hd]
  have he : 1 - (spacePoint s).1 ^ 2 - (spacePoint s).2.2 ^ 2 = (spacePoint s).2.1 ^ 2 := by
    simp only [sqLength] at hs
    linarith
  simp only [planeLin, flatSide, sideLin]
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', he, Real.sqrt_sq_eq_abs]
  split_ifs with h0
  · rw [abs_of_nonneg h0]
    exact Prod.ext rfl (Prod.ext rfl (Prod.ext (by simp [h0]) rfl))
  · rw [abs_of_neg (not_le.1 h0)]
    exact Prod.ext rfl (Prod.ext rfl (Prod.ext (by simp [h0]) rfl))

/-- What fails: the sphere over the disc read in the mirror `y ↦ -y`, with the sheets exchanged. -/
theorem not_isDiscDoubleCoord_mirror :
    ¬ IsDiscDoubleCoord (flatTwoPoint ψ hψ) (flatDouble ms ψ hψ)
      fun s => (0, ((spacePoint s).1, -(spacePoint s).2.1, (spacePoint s).2.2)) := fun h => by
  have hq : sqLength ((0, 1, 0) : ℝ × ℝ × ℝ) = 1 := by norm_num [sqLength]
  have h1 := congrArg (fun z : Fin 1 × (ℝ × ℝ × ℝ) => z.2.2.1)
    ((h (ofSpace (0, 1, 0))).trans (isDiscDoubleCoord_flat ψ hψ (ofSpace (0, 1, 0))).symm)
  simp [spacePoint_ofSpace hq] at h1
  norm_num at h1

end Doubles

/-- The balls of the bases are the unit balls of Euclidean space. -/
theorem mem_roundBall_iff (p : ℝ × ℝ × ℝ) : p ∈ roundBall ↔ ‖toE3 p‖ ≤ 1 := by
  rw [norm_toE3, Real.sqrt_le_one]
  rfl

end DefectTQFT.FRS.TwoPointSheetsTest

end
