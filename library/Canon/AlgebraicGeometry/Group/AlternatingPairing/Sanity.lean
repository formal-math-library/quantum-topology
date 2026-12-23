import Canon.AlgebraicGeometry.Group.AlternatingPairing
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

universe u

open CategoryTheory AlgebraicGeometry.FunctorOfPoints

namespace AlgebraicGeometry.FunctorOfPoints.AlternatingPairingSanity

/-- The constant `ℚ`-functor with value the abelian group `M`. -/
abbrev constGroup (M : Type) [AddCommGroup M] : CommAlgCat.{0} ℚ ⥤ AddCommGrpCat.{0} :=
  (Functor.const _).obj (AddCommGrpCat.of M)

/-- `ℚ` as a `ℚ`-algebra. -/
abbrev Q : CommAlgCat.{0} ℚ := CommAlgCat.of ℚ ℚ

/-- The unit `2 ∈ ℚˣ`. -/
def two : ℚˣ := Units.mk0 2 two_ne_zero

/-- The image of a unit `t ∈ ℚˣ` in `Bˣ`. -/
def unitIn (t : ℚˣ) (B : CommAlgCat.{0} ℚ) : Bˣ := Units.map (algebraMap ℚ B : ℚ →* B) t

/-- The commutator pairing `t^{x₁ y₂ − x₂ y₁}` of the Heisenberg extension of `ℤ²`. -/
def heis (t : ℚˣ) (A : CommAlgCat.{0} ℚ) : GmFamily (power (constGroup (ℤ × ℤ)) 2) A :=
  fun B _ x => unitIn t B ^ ((x 0 : ℤ × ℤ).1 * (x 1 : ℤ × ℤ).2 - (x 0 : ℤ × ℤ).2 * (x 1 : ℤ × ℤ).1)

/-- The sign pairing `(−1)^{xy}` on `ℤ`. -/
def sign (A : CommAlgCat.{0} ℚ) : GmFamily (power (constGroup ℤ) 2) A :=
  fun B _ (x : Fin 2 → ℤ) => unitIn (-1) B ^ (x 0 * x 1)

/-- The sign pairing as a map `ℤ² × ℤ⁰ → G_m`. -/
def signMixed (A : CommAlgCat.{0} ℚ) :
    GmFamily (FunctorToTypes.prod (power (constGroup ℤ) 2) (power (constGroup ℤ) 0)) A :=
  fun B _ (p : (Fin 2 → ℤ) × (Fin 0 → ℤ)) => unitIn (-1) B ^ (p.1 0 * p.1 1)

/-- The Heisenberg pairing as a map `(ℤ²)² × ℤ⁰ → G_m`. -/
def heisMixed (t : ℚˣ) (A : CommAlgCat.{0} ℚ) :
    GmFamily (FunctorToTypes.prod (power (constGroup (ℤ × ℤ)) 2) (power (constGroup ℤ) 0)) A :=
  fun B s p => heis t A B s p.1

/-- The first inclusion `ℤ → ℤ²`. -/
def incl₀ : constGroup ℤ ⟶ constGroup (ℤ × ℤ) :=
  (Functor.const _).map (AddCommGrpCat.ofHom (AddMonoidHom.inl ℤ ℤ))

/-- The second inclusion `ℤ → ℤ²`. -/
def incl₁ : constGroup ℤ ⟶ constGroup (ℤ × ℤ) :=
  (Functor.const _).map (AddCommGrpCat.ofHom (AddMonoidHom.inr ℤ ℤ))

/-- A family `t^{e(x)}` on a constant group is natural. -/
theorem constFamily_mem_gmMaps {M : Type} [AddCommGroup M] {d : ℕ} (e : (Fin d → M) → ℤ)
    (t : ℚˣ) (A : CommAlgCat.{0} ℚ) :
    (fun B _ x => unitIn t B ^ e x : GmFamily (power (constGroup M) d) A) ∈ gmMaps _ A := by
  intro B B' s f x
  show unitIn t B' ^ e x = Units.map (f.hom : B →* B') (unitIn t B ^ e x)
  rw [map_zpow]; congr 1; exact Units.ext (f.hom.commutes _).symm

/-- The Heisenberg commutator pairing is a point of `Skew^(2)`. -/
theorem heis_mem_skew (t : ℚˣ) (A : CommAlgCat.{0} ℚ) :
    heis t A ∈ skewSubgroup (constGroup (ℤ × ℤ)) 2 A := by
  refine ⟨constFamily_mem_gmMaps
    (fun x : Fin 2 → ℤ × ℤ => (x 0).1 * (x 1).2 - (x 0).2 * (x 1).1) t A,
    fun B s x i y z => ?_, fun B s x i j hij => ?_⟩
  · simp only [heis]
    rw [← zpow_add]; congr 1
    fin_cases i <;> simp <;> ring
  · simp only [heis]
    rw [← zpow_neg]; congr 1
    fin_cases i <;> fin_cases j <;> simp_all
    all_goals ring

/-- The Heisenberg cocycle `t^{x₁ y₂}` as a point of `CoCyc_{ℤ²}`. -/
def heisCocycle (t : ℚˣ) (B : CommAlgCat.{0} ℚ) : (cocycles (constGroup (ℤ × ℤ))).obj B :=
  ⟨fun C _ (x : Fin 2 → ℤ × ℤ) => unitIn t C ^ ((x 0).1 * (x 1).2),
    constFamily_mem_gmMaps (fun x : Fin 2 → ℤ × ℤ => (x 0).1 * (x 1).2) t B, fun C s x y z => by
      show unitIn t C ^ _ * unitIn t C ^ _ = unitIn t C ^ _ * unitIn t C ^ _
      rw [← zpow_add, ← zpow_add]; congr 1; simp; ring⟩

/-- In an `𝔽₂`-algebra, `2 = 0`. -/
theorem two_eq_zero_of_zmod2 (A : CommAlgCat.{0} (ZMod 2)) : (2 : A) = 0 := by
  rw [show (2 : A) = algebraMap (ZMod 2) A 2 by simp only [map_ofNat],
    show (2 : ZMod 2) = 0 from rfl, map_zero]

/-- `α₂(A) = {x ∈ A | x² = 0}` for an `𝔽₂`-algebra `A`. -/
def alpha2Sub (A : CommAlgCat.{0} (ZMod 2)) : AddSubgroup A where
  carrier := {x | x * x = 0}
  add_mem' {x y} hx hy := by
    have hx' : x * x = 0 := hx
    have hy' : y * y = 0 := hy
    show (x + y) * (x + y) = 0
    linear_combination hx' + hy' + (x * y) * two_eq_zero_of_zmod2 A
  zero_mem' := mul_zero 0
  neg_mem' {x} hx := by show -x * -x = 0; rw [neg_mul_neg]; exact hx

/-- The group functor `α₂` over `𝔽₂`. -/
def alpha2 : CommAlgCat.{0} (ZMod 2) ⥤ AddCommGrpCat.{0} where
  obj A := AddCommGrpCat.of (alpha2Sub A)
  map {A B} f := AddCommGrpCat.ofHom
    { toFun := fun x => ⟨f.hom x.1, by
        show f.hom x.1 * f.hom x.1 = 0; rw [← map_mul, x.2, map_zero]⟩
      map_zero' := Subtype.ext (map_zero f.hom)
      map_add' := fun x y => Subtype.ext (map_add f.hom x.1 y.1) }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `B[X, Y]/(X², Y²) = (B[ε])[ε]`, the ring of the universal pair of points of `α₂`. -/
abbrev univRing (B : CommAlgCat.{0} (ZMod 2)) : CommAlgCat.{0} (ZMod 2) :=
  CommAlgCat.of (ZMod 2) (TrivSqZeroExt (TrivSqZeroExt B B) (TrivSqZeroExt B B))

/-- The structure map `B → B[X, Y]/(X², Y²)`. -/
def univRingι (B : CommAlgCat.{0} (ZMod 2)) : B ⟶ univRing B :=
  CommAlgCat.ofHom ((TrivSqZeroExt.inlAlgHom (ZMod 2) _ _).comp
    (TrivSqZeroExt.inlAlgHom (ZMod 2) B B))

/-- The `B`-algebra map `B[X, Y]/(X², Y²) → C`, `X ↦ x`, `Y ↦ y`, for `x² = y² = 0`. -/
def univEval {B C : CommAlgCat.{0} (ZMod 2)} (t : B ⟶ C) (x y : C) (hx : x * x = 0)
    (hy : y * y = 0) : univRing B ⟶ C :=
  CommAlgCat.ofHom
    { toFun := fun d => t.hom d.fst.fst + t.hom d.fst.snd * x + t.hom d.snd.fst * y +
        t.hom d.snd.snd * (x * y)
      map_one' := by simp
      map_mul' := fun d e => by
        simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, smul_eq_mul,
          MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, TrivSqZeroExt.fst_add,
          TrivSqZeroExt.snd_add, map_add, map_mul]
        linear_combination (-(t.hom d.fst.snd * t.hom e.fst.snd +
          (t.hom d.fst.snd * t.hom e.snd.snd + t.hom d.snd.snd * t.hom e.fst.snd) * y +
          t.hom d.snd.snd * t.hom e.snd.snd * y * y)) * hx +
          (-(t.hom d.snd.fst * t.hom e.snd.fst +
            (t.hom d.snd.fst * t.hom e.snd.snd + t.hom d.snd.snd * t.hom e.snd.fst) * x)) * hy
      map_zero' := by simp
      map_add' := fun d e => by
        simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, map_add]; ring
      commutes' := fun r => by simp [TrivSqZeroExt.algebraMap_eq_inl'] }

/-- `univEval t x y` is a map of `B`-algebras. -/
theorem univRingι_comp_univEval {B C : CommAlgCat.{0} (ZMod 2)} (t : B ⟶ C) (x y : C)
    (hx : x * x = 0) (hy : y * y = 0) : univRingι B ≫ univEval t x y hx hy = t := by
  ext b; simp [univRingι, univEval]

/-- `univEval t x y` sends `a₀ + a₁X + a₂Y + a₃XY` to `t(a₀) + t(a₁)x + t(a₂)y + t(a₃)xy`. -/
theorem univEval_apply {B C : CommAlgCat.{0} (ZMod 2)} (t : B ⟶ C) (x y : C) (hx : x * x = 0)
    (hy : y * y = 0) (d : univRing B) : (univEval t x y hx hy).hom d = t.hom d.fst.fst +
      t.hom d.fst.snd * x + t.hom d.snd.fst * y + t.hom d.snd.snd * (x * y) := rfl

/-- The universal point `X ∈ α₂(B[X, Y]/(X², Y²))`. -/
def univX (B : CommAlgCat.{0} (ZMod 2)) : alpha2.obj (univRing B) :=
  ⟨TrivSqZeroExt.inl (TrivSqZeroExt.inr 1), show TrivSqZeroExt.inl (TrivSqZeroExt.inr 1) *
    TrivSqZeroExt.inl (TrivSqZeroExt.inr 1) = (0 : univRing B) by ext <;> simp⟩

/-- The universal point `Y ∈ α₂(B[X, Y]/(X², Y²))`. -/
def univY (B : CommAlgCat.{0} (ZMod 2)) : alpha2.obj (univRing B) :=
  ⟨TrivSqZeroExt.inr 1,
    show TrivSqZeroExt.inr 1 * TrivSqZeroExt.inr 1 = (0 : univRing B) by ext <;> simp⟩

/-- Every 2-cocycle on `α₂` is symmetric, `c(x, y) = c(y, x)`: at the universal point,
`c(X, Y) = a₀ + a₁X + a₂Y + a₃XY`, and `c(X, 0) = c(0, Y) = c(0, 0)` force `a₁ = a₂ = 0`. -/
theorem cocycle_alpha2_symm {B : CommAlgCat.{0} (ZMod 2)} {c : GmFamily (power alpha2 2) B}
    (hc : c ∈ cocycleSubgroup alpha2 B) (x y : alpha2.obj B) :
    c B (𝟙 B) ![x, y] = c B (𝟙 B) ![y, x] := by
  have z0 : ∀ (C : CommAlgCat.{0} (ZMod 2)) (s : B ⟶ C) (v : alpha2.obj C),
      c C s ![v, 0] = c C s ![0, 0] ∧ c C s ![0, v] = c C s ![0, 0] := fun C s v => by
    have h1 := hc.2 C s 0 0 v
    have h2 := hc.2 C s v 0 0
    simp only [add_zero, zero_add] at h1 h2
    exact ⟨mul_left_cancel h2, (mul_right_cancel h1).symm⟩
  have ev : ∀ (C : CommAlgCat.{0} (ZMod 2)) (t : B ⟶ C) (a b : alpha2.obj C),
      c C t ![a, b] = Units.map ((univEval t a.1 b.1 a.2 b.2).hom : univRing B →* C)
        (c (univRing B) (univRingι B) ![univX B, univY B]) := fun C t a b => by
    have := hc.1 (univRing B) C (univRingι B) (univEval t a.1 b.1 a.2 b.2) ![univX B, univY B]
    rw [univRingι_comp_univEval t a.1 b.1 a.2 b.2] at this
    refine Eq.trans ?_ this
    congr 1; funext k; fin_cases k
    · refine Subtype.ext
        (?_ : a.1 = t.hom 0 + t.hom 1 * a.1 + t.hom 0 * b.1 + t.hom 0 * (a.1 * b.1))
      simp
    · refine Subtype.ext
        (?_ : b.1 = t.hom 0 + t.hom 0 * a.1 + t.hom 1 * b.1 + t.hom 0 * (a.1 * b.1))
      simp
  have k0 : c (univRing B) (univRingι B) ![0, 0] =
      Units.map ((univRingι B).hom : B →* univRing B) (c B (𝟙 B) ![0, 0]) := by
    have := hc.1 B (univRing B) (𝟙 B) (univRingι B) ![0, 0]
    rw [Category.id_comp] at this
    refine Eq.trans ?_ this
    congr 1; funext k; fin_cases k <;> exact Subtype.ext (map_zero (univRingι B).hom).symm
  set U : univRing B :=
    ((c (univRing B) (univRingι B) ![univX B, univY B] : (univRing B)ˣ) : univRing B) with hU
  have hX := congrArg Units.val (((ev (univRing B) (univRingι B) (univX B) 0).symm.trans
    (z0 _ _ _).1).trans k0)
  have hY := congrArg Units.val (((ev (univRing B) (univRingι B) 0 (univY B)).symm.trans
    (z0 _ _ _).2).trans k0)
  simp only [Units.coe_map, MonoidHom.coe_coe] at hX hY
  rw [← hU] at hX hY
  replace hX := (univEval_apply _ _ _ _ _ _).symm.trans hX
  replace hY := (univEval_apply _ _ _ _ _ _).symm.trans hY
  set k : B := ((c B (𝟙 B) ![0, 0] : Bˣ) : B)
  have a1 : U.fst.snd = 0 := by
    have := congrArg (fun d : univRing B => d.fst.snd) hX
    change (TrivSqZeroExt.inl (TrivSqZeroExt.inl U.fst.fst) +
      TrivSqZeroExt.inl (TrivSqZeroExt.inl U.fst.snd) * TrivSqZeroExt.inl (TrivSqZeroExt.inr 1) +
      TrivSqZeroExt.inl (TrivSqZeroExt.inl U.snd.fst) * 0 +
      TrivSqZeroExt.inl (TrivSqZeroExt.inl U.snd.snd) *
        (TrivSqZeroExt.inl (TrivSqZeroExt.inr 1) * 0) : univRing B).fst.snd =
      (TrivSqZeroExt.inl (TrivSqZeroExt.inl k) : univRing B).fst.snd at this
    simpa using this
  have a2 : U.snd.fst = 0 := by
    have := congrArg (fun d : univRing B => d.snd.fst) hY
    change (TrivSqZeroExt.inl (TrivSqZeroExt.inl U.fst.fst) +
      TrivSqZeroExt.inl (TrivSqZeroExt.inl U.fst.snd) * 0 +
      TrivSqZeroExt.inl (TrivSqZeroExt.inl U.snd.fst) * TrivSqZeroExt.inr 1 +
      TrivSqZeroExt.inl (TrivSqZeroExt.inl U.snd.snd) * (0 * TrivSqZeroExt.inr 1) :
        univRing B).snd.fst = (TrivSqZeroExt.inl (TrivSqZeroExt.inl k) : univRing B).snd.fst at this
    simpa using this
  apply Units.ext
  rw [ev B (𝟙 B) x y, ev B (𝟙 B) y x]
  simp only [Units.coe_map, MonoidHom.coe_coe]
  rw [← hU]
  refine (univEval_apply _ _ _ _ _ _).trans (Eq.trans ?_ (univEval_apply _ _ _ _ _ _).symm)
  rw [a1, a2]; ring

/-- `ℤ/2` as an `𝔽₂`-algebra. -/
abbrev F2 : CommAlgCat.{0} (ZMod 2) := CommAlgCat.of (ZMod 2) (ZMod 2)

/-- On `α₂`, `(1 + ab)² = 1`. -/
theorem oneAddMul_mul_self {B : CommAlgCat.{0} (ZMod 2)} (a b : alpha2.obj B) :
    (1 + a.1 * b.1) * (1 + a.1 * b.1) = 1 := by
  have ha : a.1 * a.1 = 0 := a.2
  linear_combination (a.1 * b.1) * two_eq_zero_of_zmod2 B + (b.1 * b.1) * ha

/-- The form `(x, y) ↦ 1 + xy` on `α₂`, a unit with inverse itself. -/
def oneAddMul (A : CommAlgCat.{0} (ZMod 2)) : GmFamily (power alpha2 2) A :=
  fun _ _ x => ⟨1 + (x 0).1 * (x 1).1, 1 + (x 0).1 * (x 1).1, oneAddMul_mul_self _ _,
    oneAddMul_mul_self _ _⟩

/-- `altTwoSubgroup` is the subgroup generated by the locally liftable skew pairings. -/
theorem altTwoSubgroup_eq_closure {S : Type u} [CommRing S]
    (G : CommAlgCat.{u} S ⥤ AddCommGrpCat.{u}) (A : CommAlgCat.{u} S) :
    altTwoSubgroup G A = Subgroup.closure {b | b ∈ skewSubgroup G 2 A ∧
      ∀ (A' : CommAlgCat.{u} S) (g : A ⟶ A'), ∃ (B : CommAlgCat.{u} S) (f : A' ⟶ B),
        (f.hom : A' →+* B).FaithfullyFlat ∧ (f.hom : A' →+* B).FinitePresentation ∧
          ∃ c : (cocycles G).obj B, ∀ (C : CommAlgCat.{u} S) (t : B ⟶ C) (x : Fin 2 → G.obj C),
            ((cocyclesToSkew G).app B c).1 C t x = b C (g ≫ f ≫ t) x} := rfl

/-- Every point of `Alt_G^(2)` is alternating: `b(x, x) = 1`. -/
theorem alternating_of_mem_altTwoSubgroup {S : Type u} [CommRing S]
    (G : CommAlgCat.{u} S ⥤ AddCommGrpCat.{u}) (A : CommAlgCat.{u} S) {b : GmFamily (power G 2) A}
    (hb : b ∈ altTwoSubgroup G A) (A' : CommAlgCat.{u} S) (g : A ⟶ A') (x : G.obj A') :
    b A' g ![x, x] = 1 := by
  let H : Subgroup (GmFamily (power G 2) A) :=
    { carrier := {φ | ∀ (A' : CommAlgCat.{u} S) (g : A ⟶ A') (x : G.obj A'), φ A' g ![x, x] = 1}
      mul_mem' := fun h h' A' g x => by simp only [Pi.mul_apply, h A' g x, h' A' g x, mul_one]
      one_mem' := fun _ _ _ => rfl
      inv_mem' := fun h A' g x => by simp only [Pi.inv_apply, h A' g x, inv_one] }
  have hle : altTwoSubgroup G A ≤ H := by
    refine (Subgroup.closure_le _).2 fun φ hφ A' g x => ?_
    obtain ⟨B, f, hf, -, c, hc⟩ := hφ.2 A' g
    have hv : (power G 2).map f ![x, x] ∘ Equiv.swap 0 1 = (power G 2).map f ![x, x] := by
      funext k; fin_cases k <;> rfl
    have h1 : φ B (g ≫ f) ((power G 2).map f ![x, x]) = 1 := by
      have := hc B (𝟙 B) ((power G 2).map f ![x, x])
      rw [Category.comp_id] at this
      rw [← this]
      show c.1 B (𝟙 B) _ * (c.1 B (𝟙 B) ((power G 2).map f ![x, x] ∘ Equiv.swap 0 1))⁻¹ = 1
      rw [hv, mul_inv_cancel]
    have h2 := hφ.1.1 A' B g f ![x, x]
    rw [h1] at h2
    exact Units.ext (hf.injective (by simpa using congrArg Units.val h2.symm))
  exact hle hb A' g x

/-- The sign pairing `(−1)^{xy}` on `ℤ` over `ℚ` is in `Skew^(2)` but not in `Alt^(2)`. -/
theorem sign_mem_skew_not_mem_altTwo :
    sign Q ∈ skewSubgroup (constGroup ℤ) 2 Q ∧ sign Q ∉ altTwoSubgroup (constGroup ℤ) Q := by
  refine ⟨⟨constFamily_mem_gmMaps (fun x : Fin 2 → ℤ => x 0 * x 1) (-1) Q, fun B s x i y z => ?_,
    fun B s x i j hij => ?_⟩, fun h => ?_⟩
  · simp only [sign]
    rw [← zpow_add]; congr 1
    fin_cases i <;> simp <;> ring
  · simp only [sign]
    rw [← inv_zpow, unitIn, ← map_inv, inv_neg_one]; congr 1
    fin_cases i <;> fin_cases j <;> simp_all
    all_goals ring
  · have := congrArg Units.val (alternating_of_mem_altTwoSubgroup _ Q h Q (𝟙 Q) (1 : ℤ))
    norm_num [sign, unitIn] at this

/-- The Heisenberg commutator pairing is a point of `Alt^(2)`: it is the antisymmetrisation of
the Heisenberg cocycle, already over `A'` itself. -/
theorem heis_mem_altTwoSubgroup (t : ℚˣ) (A : CommAlgCat.{0} ℚ) :
    heis t A ∈ altTwoSubgroup (constGroup (ℤ × ℤ)) A :=
  Subgroup.subset_closure ⟨heis_mem_skew t A, fun A' _ => ⟨A', 𝟙 A',
    RingHom.FaithfullyFlat.of_bijective ⟨fun _ _ e => e, fun b => ⟨b, rfl⟩⟩,
    RingHom.FinitePresentation.id _, heisCocycle t A', fun C s x => by
      show unitIn t C ^ _ * (unitIn t C ^ _)⁻¹ = unitIn t C ^ _
      rw [← zpow_neg, ← zpow_add]; congr 1; simp; ring⟩⟩

/-- Example 3.2.7, first half: `Alt_{α₂}^(2)` is trivial over every `𝔽₂`-algebra, since every
cocycle on `α₂` is symmetric and a faithfully flat map is injective. -/
theorem altTwoSubgroup_alpha2_eq_bot (A : CommAlgCat.{0} (ZMod 2)) :
    altTwoSubgroup alpha2 A = ⊥ := by
  refine eq_bot_iff.2 ((Subgroup.closure_le _).2 fun φ hφ => Subgroup.mem_bot.2
    (funext fun C => funext fun s => funext fun v => ?_))
  obtain ⟨B, f, hf, -, c, hc⟩ := hφ.2 C s
  set w := (power alpha2 2).map f v
  have h1 : φ B (s ≫ f) w = 1 := by
    have := hc B (𝟙 B) w
    rw [Category.comp_id] at this
    rw [← this]
    show c.1 B (𝟙 B) w * (c.1 B (𝟙 B) (w ∘ Equiv.swap 0 1))⁻¹ = 1
    have e1 : w = ![w 0, w 1] := by funext k; fin_cases k <;> rfl
    have e2 : w ∘ Equiv.swap 0 1 = ![w 1, w 0] := by funext k; fin_cases k <;> rfl
    rw [e2, e1, cocycle_alpha2_symm c.2 (w 0) (w 1)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_inv_cancel]
  have h2 := hφ.1.1 C B s f v
  rw [h1] at h2
  exact Units.ext (hf.injective (by simpa using congrArg Units.val h2.symm))

theorem oneAddMul_alternating_not_mem_altTwo :
    oneAddMul F2 ∈ skewSubgroup alpha2 2 F2 ∧
      (∀ (B : CommAlgCat.{0} (ZMod 2)) (s : F2 ⟶ B) (x : alpha2.obj B),
        oneAddMul F2 B s ![x, x] = 1) ∧
      oneAddMul F2 ∉ altTwoSubgroup alpha2 F2 := by
  refine ⟨⟨fun B B' s f x => Units.ext ?_, fun B s x i y z => Units.ext ?_,
    fun B s x i j hij => Units.ext ?_⟩, fun B s x => Units.ext ?_, fun h => ?_⟩
  · show 1 + f.hom (x 0).1 * f.hom (x 1).1 = f.hom (1 + (x 0).1 * (x 1).1)
    rw [map_add, map_one, map_mul]
  · have hx0 : (x 0).1 * (x 0).1 = 0 := (x 0).2
    have hx1 : (x 1).1 * (x 1).1 = 0 := (x 1).2
    fin_cases i
    · show 1 + (y.1 + z.1) * (x 1).1 = (1 + y.1 * (x 1).1) * (1 + z.1 * (x 1).1)
      linear_combination (-(y.1 * z.1)) * hx1
    · show 1 + (x 0).1 * (y.1 + z.1) = (1 + (x 0).1 * y.1) * (1 + (x 0).1 * z.1)
      linear_combination (-(y.1 * z.1)) * hx0
  · fin_cases i <;> fin_cases j <;> simp at hij
    show 1 + (x 1).1 * (x 0).1 = 1 + (x 0).1 * (x 1).1
    ring
  · show 1 + x.1 * x.1 = 1
    rw [show x.1 * x.1 = 0 from x.2, add_zero]
  · rw [altTwoSubgroup_alpha2_eq_bot, Subgroup.mem_bot] at h
    have := congrArg (fun φ : GmFamily (power alpha2 2) F2 =>
      ((φ (univRing F2) (univRingι F2) ![univX F2, univY F2] : (univRing F2)ˣ) :
        univRing F2).snd.snd) h
    change (1 + TrivSqZeroExt.inl (TrivSqZeroExt.inr 1) * TrivSqZeroExt.inr 1 :
      univRing F2).snd.snd = (1 : univRing F2).snd.snd at this
    simp at this

/-- `Alt^(2)` is functorial: restricting the Heisenberg pairing along `A → B` gives the Heisenberg
pairing over `B`. -/
theorem altTwo_map_heis (t : ℚˣ) {A B : CommAlgCat.{0} ℚ} (g : A ⟶ B) :
    ((altTwo (constGroup (ℤ × ℤ))).map g ⟨heis t A, heis_mem_altTwoSubgroup t A⟩).1 = heis t B :=
  rfl

/-- Remark 3.2.15: for `d = 2` the fiber-product `Alt_G^(d)` is `Alt_G^(2)`. -/
theorem altSubgroup_two {S : Type u} [CommRing S] (G : CommAlgCat.{u} S ⥤ AddCommGrpCat.{u})
    (A : CommAlgCat.{u} S) : altSubgroup G 2 A = altTwoSubgroup G A := by
  ext b
  constructor
  · rintro ⟨-, h⟩
    have := h A (𝟙 A) ![]
    convert this using 1
    funext C t y
    rw [Category.id_comp]; congr 1; funext k; fin_cases k <;> rfl
  · intro h
    have hle : altTwoSubgroup G A ≤ skewSubgroup G 2 A := (Subgroup.closure_le _).2 fun _ h => h.1
    refine ⟨hle h, fun B s x => ?_⟩
    have := ((altTwo G).map s ⟨b, h⟩).2
    have e : (fun C t y => b C (s ≫ t) (Matrix.vecCons (y 0) (Matrix.vecCons (y 1)
        fun i => G.map t (x i))) : GmFamily (power G 2) B) = GmFamily.restrict (power G 2) s b := by
      funext C t y
      show b C (s ≫ t) _ = b C (s ≫ t) y
      congr 1; funext k; fin_cases k <;> rfl
    rw [e]; exact this

/-- Remark 3.2.14: `Alt^(0) = Skew^(0)` and `Alt^(1) = Skew^(1)` (the Cartier dual). -/
theorem altSubgroup_zero_one {S : Type u} [CommRing S] (G : CommAlgCat.{u} S ⥤ AddCommGrpCat.{u})
    (A : CommAlgCat.{u} S) :
    altSubgroup G 0 A = skewSubgroup G 0 A ∧ altSubgroup G 1 A = skewSubgroup G 1 A :=
  ⟨rfl, rfl⟩

/-- The Heisenberg commutator pairing is a point of `Alt^(2)` of Construction 3.2.11. -/
theorem heis_mem_altSubgroup_two (t : ℚˣ) (A : CommAlgCat.{0} ℚ) :
    heis t A ∈ altSubgroup (constGroup (ℤ × ℤ)) 2 A := by
  rw [altSubgroup_two]; exact heis_mem_altTwoSubgroup t A

/-- `Alt^(d)` is functorial: restriction carries the Heisenberg pairing to itself. -/
theorem alt_map_heis (t : ℚˣ) {A B : CommAlgCat.{0} ℚ} (g : A ⟶ B) :
    ((alt (constGroup (ℤ × ℤ)) 2).map g ⟨heis t A, heis_mem_altSubgroup_two t A⟩).1 = heis t B :=
  rfl

/-- `Skew_{G₀,G₁}^(0,0) = G_m`: with no variables every natural map is a mixed skew pairing. -/
theorem mixedSubgroup_skew_zero_zero {S : Type u} [CommRing S]
    (G₀ G₁ : CommAlgCat.{u} S ⥤ AddCommGrpCat.{u}) (A : CommAlgCat.{u} S) :
    mixedSubgroup (skewSubgroup G₀ 0) (skewSubgroup G₁ 0) A = gmMaps _ A := by
  ext b
  refine ⟨fun h => h.1, fun h => ⟨h, fun B s y => ⟨fun C C' t f x => ?_, fun _ _ _ i => i.elim0,
    fun _ _ _ i => i.elim0⟩, fun B s x => ⟨fun C C' t f y' => ?_, fun _ _ _ i => i.elim0,
    fun _ _ _ i => i.elim0⟩⟩⟩
  · have := h C C' (s ≫ t) f (x, fun i => G₁.map t (y i))
    rw [Category.assoc] at this
    exact (congrArg (b C' (s ≫ t ≫ f))
      (Subsingleton.elim (α := (Fin 0 → G₀.obj C') × (Fin 0 → G₁.obj C')) _ _)).trans this
  · have := h C C' (s ≫ t) f (fun i => G₀.map t (x i), y')
    rw [Category.assoc] at this
    exact (congrArg (b C' (s ≫ t ≫ f))
      (Subsingleton.elim (α := (Fin 0 → G₀.obj C') × (Fin 0 → G₁.obj C')) _ _)).trans this

/-- No point of `Alt_{ℤ,ℤ}^(2,0)` is `(−1)^{x₁x₂}` on `ℤ² × ℤ⁰`: its slice is the sign pairing. -/
theorem signMixed_not_mem_altMixed (a : (altMixed (constGroup ℤ) (constGroup ℤ) 2 0).obj Q) :
    a.1 ≠ signMixed Q := by
  intro ha
  have h : signMixed Q ∈
      mixedSubgroup (altSubgroup (constGroup ℤ) 2) (altSubgroup (constGroup ℤ) 0) Q := ha ▸ a.2
  have h1 := h.2.1 Q (𝟙 Q) ![]
  rw [altSubgroup_two] at h1
  have := congrArg Units.val (alternating_of_mem_altTwoSubgroup _ Q h1 Q (𝟙 Q) (1 : ℤ))
  norm_num [signMixed, unitIn] at this

/-- The Heisenberg pairing on `(ℤ²)² × ℤ⁰` lies in `Alt_{ℤ²,ℤ}^(2,0)`: its `G₀`-slices are the
Heisenberg pairing, a point of `Alt^(2)`, and its `G₁`-slices are constants in `Skew^(0) = G_m`. -/
theorem heisMixed_mem_altMixed (t : ℚˣ) :
    heisMixed t Q ∈
      mixedSubgroup (altSubgroup (constGroup (ℤ × ℤ)) 2) (altSubgroup (constGroup ℤ) 0) Q := by
  refine ⟨fun B B' s f p => ?_, fun B s y => ?_, fun B s x => ?_⟩
  · show unitIn t B' ^ _ = Units.map (f.hom : B →* B') (unitIn t B ^ _)
    rw [map_zpow]; congr 1; exact Units.ext (f.hom.commutes _).symm
  · rw [altSubgroup_two]; exact heis_mem_altTwoSubgroup t B
  · exact ⟨constFamily_mem_gmMaps
      (fun _ : Fin 0 → ℤ => (x 0).1 * (x 1).2 - (x 0).2 * (x 1).1) t B,
      fun _ _ _ i => i.elim0, fun _ _ _ i => i.elim0⟩

/-- `Alt_{ℤ²,ℤ}^(2,0)(ℚ)` has a nontrivial point: the Heisenberg pairing `2^{x₁y₂ − x₂y₁}`, with
value `2 ≠ 1` at `((1, 0), (0, 1))`. -/
theorem altMixed_heis_ne_one :
    (⟨heisMixed two Q, heisMixed_mem_altMixed two⟩ :
      (altMixed (constGroup (ℤ × ℤ)) (constGroup ℤ) 2 0).obj Q) ≠ 1 := by
  intro h
  have := congrArg (fun a : (altMixed (constGroup (ℤ × ℤ)) (constGroup ℤ) 2 0).obj Q =>
    Units.val (a.1 Q (𝟙 Q) (![((1 : ℤ), (0 : ℤ)), (0, 1)], ![]))) h
  change Units.val (unitIn two Q ^ ((1 : ℤ) * 1 - 0 * 0)) = ((1 : ℚˣ) : ℚ) at this
  norm_num [unitIn, two] at this

/-- `γ_{1,1}` for `ℤ → ℤ² ← ℤ` sends the Heisenberg pairing `2^{x₁y₂ − x₂y₁}` to
`(x, y) ↦ 2^{xy}`: its value at `(1, 1)` is `2` (the reversed order would give `1/2`). -/
theorem comparison_heis_apply :
    Units.val (((comparison 1 1 incl₀ incl₁).app Q ⟨heis two Q, heis_mem_skew two Q⟩).1 Q (𝟙 Q)
      (![(1 : ℤ)], ![(1 : ℤ)])) = (2 : ℚ) := by
  have e : (Fin.append (fun i => incl₀.app Q (![(1 : ℤ)] i)) fun i => incl₁.app Q (![(1 : ℤ)] i)) =
      ![((1 : ℤ), (0 : ℤ)), (0, 1)] := by
    funext k; fin_cases k <;> rfl
  show Units.val (heis two Q Q (𝟙 Q)
    (Fin.append (fun i => incl₀.app Q (![(1 : ℤ)] i)) fun i => incl₁.app Q (![(1 : ℤ)] i))) = 2
  rw [e]; norm_num [heis, unitIn, two]

/-- `γ_{d,0}` with `i₀ = 𝟙` is the identity on values, `γ(b)(x, ()) = b(x)`: every `G₀`-variable
goes through `i₀`, in its place. -/
theorem comparison_id_zero {S : Type u} [CommRing S]
    {G G₁ : CommAlgCat.{u} S ⥤ AddCommGrpCat.{u}} (d : ℕ) (i₁ : G₁ ⟶ G) (A : CommAlgCat.{u} S)
    (b : (skew G (d + 0)).obj A) (B : CommAlgCat.{u} S) (s : A ⟶ B) (x : Fin d → G.obj B)
    (y : Fin 0 → G₁.obj B) :
    ((comparison d 0 (𝟙 G) i₁).app A b).1 B s (x, y) = b.1 B s x := by
  refine congrArg (fun v => b.1 B s v) (funext fun k => ?_)
  show Fin.append _ _ (Fin.castAdd 0 k) = _
  rw [Fin.append_left]; rfl

end AlgebraicGeometry.FunctorOfPoints.AlternatingPairingSanity
