import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Basic
import Canon.RingTheory.HopfAlgebra.Points
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The filtration of a unipotent group by the level of its coordinates

Let `H` be a positively graded commutative Hopf algebra in characteristic zero with minimal
generators `x_i` of levels `deg (degree i)`. A point with values in `R` is then a family of
coordinates in `R`, and the level of a coordinate filters the group: the points whose coordinates
of level below `n` vanish form a normal subgroup, on which the coordinates of level `n` are
additive, and these layers are central. Scaling the homogeneous functions by a character of the
grading group is an automorphism of the group of points.

## Main results

* `Generators.pointsEquiv`: points are families of coordinates.
* `Generators.agree_mul`, `Generators.coord_mul_left`, `Generators.coord_mul_right`: the group law
  in coordinates.
* `Generators.level`, `Generators.agree_mul_comm`: the filtration and its centrality.
* `Generators.scale`: the action of the characters.
-/

noncomputable section

open scoped TensorProduct

universe w v u'

namespace PositiveGradedBialgebra

variable {k : Type*} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]
  {X : Type w} [AddCommGroup X] [DecidableEq X] {deg : X →+ ℤ} {𝒜 : X → Submodule k H}
  {R : Type u'} [CommRing R] [Algebra k R]

open HopfAlgebra

/-- The algebra map of a point. -/
abbrev pointHom (g : Points k H R) : H →ₐ[k] R :=
  (g : WithConv (H →ₐ[k] R)).ofConv

/-- The product of points on the image of a homogeneous element: their value through the
comultiplication. -/
theorem pointHom_mul (g g' : Points k H R) (h : H) :
    pointHom (g * g') h = Algebra.TensorProduct.lift (pointHom g) (pointHom g')
      (fun _ _ => Commute.all _ _) (Coalgebra.comul h) := by
  simp only [pointHom, Units.val_mul]
  exact AlgHom.convMul_apply _ _ h

omit [DecidableEq X] in
/-- The unit point is the counit. -/
theorem pointHom_one (h : H) :
    pointHom (1 : Points k H R) h = algebraMap k R (Coalgebra.counit h) := by
  simp [pointHom]

namespace Generators

variable {I : Type*} (G : Generators (k := k) 𝒜 I)

/-- The coordinates of a point. -/
def coord (g : Points k H R) (i : I) : R := pointHom g (G.elem i)

/-- Two points agree below level `n` if their coordinates of level less than `n` are equal. -/
def Agree (n : ℤ) (g g' : Points k H R) : Prop :=
  ∀ i, deg (G.degree i) < n → G.coord g i = G.coord g' i

theorem Agree.eq_of_mem (hA : IsPositiveGrading deg 𝒜) {n : ℤ} {g g' : Points k H R}
    (h : G.Agree (deg := deg) n g g') {x : X} (hx : deg x < n) {a : H} (ha : a ∈ 𝒜 x) :
    pointHom g a = pointHom g' a := by
  have hle : Algebra.adjoin k (G.elem '' {i | deg (G.degree i) ≤ deg x}) ≤
      AlgHom.equalizer (pointHom g) (pointHom g') :=
    Algebra.adjoin_le (by rintro _ ⟨i, hi, rfl⟩; exact h i (lt_of_le_of_lt hi hx))
  exact hle (G.mem_adjoin hA ha)

variable [GradedAlgebra 𝒜]

/-- Two points agreeing at every level are equal. -/
theorem ext_coord (hA : IsPositiveGrading deg 𝒜)
    {g g' : Points k H R} (h : ∀ i, G.coord g i = G.coord g' i) : g = g' := by
  refine Units.ext (WithConv.ofConv_injective (AlgHom.ext fun a => ?_))
  obtain ⟨P, rfl⟩ := G.aeval_surjective hA a
  exact congr($(MvPolynomial.algHom_ext (f := (pointHom g).comp (MvPolynomial.aeval G.elem))
    (g := (pointHom g').comp (MvPolynomial.aeval G.elem)) fun i => by simpa [coord] using h i) P)

/-- The part of a coordinate of a product coming from lower degrees depends only on the lower
coordinates. -/
theorem exists_coord_mul (hA : IsPositiveGrading deg 𝒜) (i : I) {g g' h h' : Points k H R}
    (hg : G.Agree (deg := deg) (deg (G.degree i)) g g')
    (hh : G.Agree (deg := deg) (deg (G.degree i)) h h') :
    G.coord (g * h) i - G.coord g i - G.coord h i =
      G.coord (g' * h') i - G.coord g' i - G.coord h' i := by
  have hr := hA.comul_sub_mem (G.degree_ne_zero i) (G.elem_mem i)
  let L := fun g h : Points k H R =>
    (Algebra.TensorProduct.lift (pointHom g) (pointHom h) fun _ _ => Commute.all _ _).toLinearMap
  have key : ∀ s ∈ reducedTensorSpan 𝒜 (G.degree i), L g h s = L g' h' s := by
    intro s hs
    induction hs using Submodule.span_induction with
    | mem s hs =>
      obtain ⟨y, z, hyz, hy, hz, a, ha, b, hb, rfl⟩ := hs
      by_cases ha0 : a = 0
      · simp [L, ha0]
      by_cases hb0 : b = 0
      · simp [L, hb0]
      have := hA.deg_pos hy ha ha0
      have := hA.deg_pos hz hb hb0
      have hdeg : deg (G.degree i) = deg y + deg z := by rw [← hyz, map_add]
      simp [L, hg.eq_of_mem G hA (show deg y < _ by omega) ha,
        hh.eq_of_mem G hA (show deg z < _ by omega) hb]
    | zero => simp
    | add s t _ _ hs ht => simp [map_add, hs, ht]
    | smul c s _ hs => simp [map_smul, hs]
  have := key _ hr
  simp only [L, map_sub, map_add, AlgHom.toLinearMap_apply, Algebra.TensorProduct.lift_tmul,
    map_one, one_mul, mul_one, ← pointHom_mul] at this
  simp only [coord]
  linear_combination this

omit [DecidableEq X] [GradedAlgebra 𝒜] in
theorem Agree.symm {n : ℤ} {g g' : Points k H R} (h : G.Agree (deg := deg) n g g') :
    G.Agree (deg := deg) n g' g := fun i hi => (h i hi).symm

omit [DecidableEq X] [GradedAlgebra 𝒜] in
theorem Agree.trans {n : ℤ} {g g' g'' : Points k H R} (h : G.Agree (deg := deg) n g g')
    (h' : G.Agree (deg := deg) n g' g'') : G.Agree (deg := deg) n g g'' :=
  fun i hi => (h i hi).trans (h' i hi)

omit [DecidableEq X] [GradedAlgebra 𝒜] in
theorem Agree.mono {n m : ℤ} (hnm : m ≤ n) {g g' : Points k H R}
    (h : G.Agree (deg := deg) n g g') : G.Agree (deg := deg) m g g' :=
  fun i hi => h i (lt_of_lt_of_le hi hnm)

/-- Agreement below a level is compatible with multiplication. -/
theorem agree_mul (hA : IsPositiveGrading deg 𝒜) {n : ℤ} {g g' h h' : Points k H R}
    (hg : G.Agree (deg := deg) n g g') (hh : G.Agree (deg := deg) n h h') :
    G.Agree (deg := deg) n (g * h) (g' * h') := by
  intro i hi
  have := G.exists_coord_mul hA i (hg.mono G hi.le) (hh.mono G hi.le)
  rw [hg i hi, hh i hi] at this
  linear_combination this

/-- The unit has all coordinates zero. -/
theorem coord_one (hA : IsPositiveGrading deg 𝒜) (i : I) :
    G.coord (1 : Points k H R) i = 0 := by
  rw [coord, pointHom_one, hA.counit_eq_zero (G.degree_ne_zero i) (G.elem_mem i), map_zero]

/-- The points whose coordinates of level below `n` vanish. -/
def level (hA : IsPositiveGrading deg 𝒜) (n : ℤ) : Subgroup (Points k H R) where
  carrier := {g | G.Agree (deg := deg) n g 1}
  one_mem' _ _ := rfl
  mul_mem' ha hb := by simpa using G.agree_mul hA ha hb
  inv_mem' {a} ha := by
    have := G.agree_mul hA (g := a⁻¹) (g' := a⁻¹) (fun _ _ => rfl) ha
    rw [inv_mul_cancel, mul_one] at this
    exact this.symm

theorem mem_level_iff (hA : IsPositiveGrading deg 𝒜) {n : ℤ} {g : Points k H R} :
    g ∈ G.level hA n ↔ ∀ i, deg (G.degree i) < n → G.coord g i = 0 := by
  simp only [level, Subgroup.mem_mk, Agree, G.coord_one hA]
  rfl

/-- Agreement below `n` is congruence modulo the level `n` subgroup. -/
theorem agree_iff_inv_mul_mem (hA : IsPositiveGrading deg 𝒜) {n : ℤ} {g g' : Points k H R} :
    G.Agree (deg := deg) n g g' ↔ g⁻¹ * g' ∈ G.level hA n := by
  constructor
  · intro h
    have := G.agree_mul hA (g := g⁻¹) (g' := g⁻¹) (fun _ _ => rfl) h.symm
    rwa [inv_mul_cancel] at this
  · intro h
    have := G.agree_mul hA (g := g) (g' := g) (fun _ _ => rfl) h
    rw [mul_inv_cancel_left, mul_one] at this
    exact this.symm

instance level_normal (hA : IsPositiveGrading deg 𝒜) (n : ℤ) :
    (G.level (R := R) hA n).Normal where
  conj_mem a ha g := by
    have := G.agree_mul hA (G.agree_mul hA (g := g) (g' := g) (fun _ _ => rfl) ha)
      (h := g⁻¹) (h' := g⁻¹) (fun _ _ => rfl)
    rwa [mul_one, mul_inv_cancel] at this

/-- On the left factor in level `n`, the coordinates of level `n` add. -/
theorem coord_mul_left (hA : IsPositiveGrading deg 𝒜) {n : ℤ} {g : Points k H R}
    (hg : g ∈ G.level hA n) (g' : Points k H R) {i : I} (hi : deg (G.degree i) ≤ n) :
    G.coord (g * g') i = G.coord g i + G.coord g' i := by
  have := G.exists_coord_mul hA i (Agree.mono G hi hg) (h := g') (h' := g') (fun _ _ => rfl)
  rw [one_mul, G.coord_one hA] at this
  linear_combination this

/-- On the right factor in level `n`, the coordinates of level `n` add. -/
theorem coord_mul_right (hA : IsPositiveGrading deg 𝒜) {n : ℤ} (g : Points k H R)
    {g' : Points k H R} (hg' : g' ∈ G.level hA n) {i : I} (hi : deg (G.degree i) ≤ n) :
    G.coord (g * g') i = G.coord g i + G.coord g' i := by
  have := G.exists_coord_mul hA i (g := g) (g' := g) (fun _ _ => rfl) (Agree.mono G hi hg')
  rw [mul_one, G.coord_one hA] at this
  linear_combination this

/-- The level `n` subgroup is central modulo level `n + 1`. -/
theorem agree_mul_comm (hA : IsPositiveGrading deg 𝒜) {n : ℤ} {g : Points k H R}
    (hg : g ∈ G.level hA n) (g' : Points k H R) :
    G.Agree (deg := deg) (n + 1) (g * g') (g' * g) := by
  intro i hi
  rw [G.coord_mul_left hA hg g' (by omega), G.coord_mul_right hA g' hg (by omega), add_comm]

/-- Levels up to one contain every point. -/
theorem level_eq_top (hA : IsPositiveGrading deg 𝒜) {n : ℤ} (hn : n ≤ 1) :
    G.level (R := R) hA n = ⊤ := by
  refine eq_top_iff.mpr fun g _ => (G.mem_level_iff hA).mpr fun i hi => ?_
  by_cases h0 : G.elem i = 0
  · simp [coord, h0]
  · have := hA.deg_pos (G.degree_ne_zero i) (G.elem_mem i) h0
    omega

/-- A level above those of all generators contains only the unit. -/
theorem level_eq_bot (hA : IsPositiveGrading deg 𝒜) {n : ℤ}
    (hn : ∀ i, deg (G.degree i) < n) : G.level (R := R) hA n = ⊥ :=
  eq_bot_iff.mpr fun g hg => Subgroup.mem_bot.mpr
    (G.ext_coord hA fun i => by rw [(G.mem_level_iff hA).mp hg i (hn i), G.coord_one hA])

omit [DecidableEq X] [GradedAlgebra 𝒜] in
/-- The coordinates are natural in the algebra. -/
theorem coord_pointsMap {S : Type*} [CommRing S] [Algebra k S] (φ : R →ₐ[k] S)
    (g : Points k H R) (i : I) : G.coord (pointsMap k H φ g) i = φ (G.coord g i) := rfl

section CharZero

variable [CharZero k]

/-- In characteristic zero a point is a family of coordinates. -/
def pointsEquiv (hA : IsPositiveGrading deg 𝒜) : Points k H R ≃ (I → R) where
  toFun g := G.coord g
  invFun c := Points.ofAlgHom k H ((MvPolynomial.aeval c).comp (G.aevalEquiv hA).symm.toAlgHom)
  left_inv g := by
    refine G.ext_coord hA fun i => ?_
    have : (G.aevalEquiv hA).symm (G.elem i) = MvPolynomial.X i :=
      (G.aevalEquiv hA).symm_apply_eq.mpr (MvPolynomial.aeval_X G.elem i).symm
    change MvPolynomial.aeval (G.coord g) ((G.aevalEquiv hA).symm (G.elem i)) = _
    rw [this, MvPolynomial.aeval_X]
  right_inv c := by
    funext i
    have : (G.aevalEquiv hA).symm (G.elem i) = MvPolynomial.X i :=
      (G.aevalEquiv hA).symm_apply_eq.mpr (MvPolynomial.aeval_X G.elem i).symm
    change MvPolynomial.aeval c ((G.aevalEquiv hA).symm (G.elem i)) = _
    rw [this, MvPolynomial.aeval_X]

@[simp]
theorem pointsEquiv_apply (hA : IsPositiveGrading deg 𝒜) (g : Points k H R) :
    G.pointsEquiv hA g = G.coord g := rfl

@[simp]
theorem coord_pointsEquiv_symm (hA : IsPositiveGrading deg 𝒜) (c : I → R) :
    G.coord ((G.pointsEquiv hA).symm c) = c :=
  (G.pointsEquiv hA).apply_symm_apply c

/-- Scaling by a character: the coordinate of degree `x` is multiplied by `t x`. -/
def scaleFun (hA : IsPositiveGrading deg 𝒜) (t : Multiplicative X →* R) (g : Points k H R) :
    Points k H R :=
  (G.pointsEquiv hA).symm fun i => t (Multiplicative.ofAdd (G.degree i)) * G.coord g i

/-- A scaled point multiplies every homogeneous function by the character of its degree. -/
theorem scaleFun_apply (hA : IsPositiveGrading deg 𝒜) (t : Multiplicative X →* R)
    (g : Points k H R) {x : X} {a : H} (ha : a ∈ 𝒜 x) :
    pointHom (G.scaleFun hA t g) a = t (Multiplicative.ofAdd x) * pointHom g a := by
  have := G.induction hA (fun y => LinearMap.ker ((pointHom (G.scaleFun hA t g)).toLinearMap -
      t (Multiplicative.ofAdd y) • (pointHom g).toLinearMap)) (by simp) (fun i => ?_)
    (fun y z b hb c hc => ?_) x ha
  · simpa [sub_eq_zero] using this
  · have h := congrFun (G.coord_pointsEquiv_symm hA
      fun i => t (Multiplicative.ofAdd (G.degree i)) * G.coord g i) i
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, sub_eq_zero,
      AlgHom.toLinearMap_apply, smul_eq_mul]
    exact h
  · simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, sub_eq_zero,
      AlgHom.toLinearMap_apply, smul_eq_mul] at hb hc ⊢
    rw [map_mul, map_mul, hb, hc, ofAdd_add, map_mul]
    ring

/-- Scaling by a character is an endomorphism of the group of points. -/
def scale (hA : IsPositiveGrading deg 𝒜) (t : Multiplicative X →* R) :
    Points k H R →* Points k H R :=
  MonoidHom.mk' (G.scaleFun hA t) fun g g' => G.ext_coord hA fun i => by
    simp only [coord, G.scaleFun_apply hA t _ (G.elem_mem i), pointHom_mul]
    let L := fun g h : Points k H R =>
      (Algebra.TensorProduct.lift (pointHom g) (pointHom h) fun _ _ => Commute.all _ _).toLinearMap
    suffices ∀ s ∈ tensorSpan 𝒜 (G.degree i), L (G.scaleFun hA t g) (G.scaleFun hA t g') s =
        t (Multiplicative.ofAdd (G.degree i)) * L g g' s from
      (this _ (hA.comul_mem _ _ (G.elem_mem i))).symm
    intro s hs
    induction hs using Submodule.span_induction with
    | mem s hs =>
      obtain ⟨y, z, hyz, a, ha, b, hb, rfl⟩ := hs
      simp only [L, AlgHom.toLinearMap_apply, Algebra.TensorProduct.lift_tmul,
        G.scaleFun_apply hA t g ha, G.scaleFun_apply hA t g' hb, ← hyz, ofAdd_add, map_mul]
      ring
    | zero => simp
    | add s s' _ _ hs hs' => simp [map_add, hs, hs', mul_add]
    | smul c s _ hs => simp [map_smul, hs]

@[simp]
theorem coord_scale (hA : IsPositiveGrading deg 𝒜) (t : Multiplicative X →* R)
    (g : Points k H R) (i : I) :
    G.coord (G.scale hA t g) i = t (Multiplicative.ofAdd (G.degree i)) * G.coord g i := by
  simp [scale, scaleFun]

/-- Scaling preserves the filtration. -/
theorem scale_mem_level (hA : IsPositiveGrading deg 𝒜) (t : Multiplicative X →* R) {n : ℤ}
    {g : Points k H R} (hg : g ∈ G.level hA n) : G.scale hA t g ∈ G.level hA n :=
  (G.mem_level_iff hA).mpr fun i hi => by
    rw [G.coord_scale, (G.mem_level_iff hA).mp hg i hi, mul_zero]

end CharZero

end Generators

end PositiveGradedBialgebra
