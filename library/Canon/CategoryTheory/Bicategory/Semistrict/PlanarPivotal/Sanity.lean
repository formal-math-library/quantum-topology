import Canon.CategoryTheory.Bicategory.Semistrict.PlanarPivotal
import Canon.Lemmas.Bicategory.ActionDeloopPlanar
import Canon.Lemmas.Bicategory.GrayMonoidAdjunction
import Canon.Lemmas.Bicategory.Semistrict.PlanarTrace
import Canon.Lemmas.Bicategory.SemistrictPlanarModels
import Mathlib.Tactic.NormNum

/-!
# Tests for monoidal planar pivotal 2-categories

Two consequences of the definition hold in every model: tensoring with objects on both sides
commutes with taking the adjoint of a 1-morphism and with taking planar traces.

A Gray monoid is a semistrict monoidal 2-category and a monoidal bicategory, and for it the notion
is that of a monoidal planar pivotal structure on a monoidal bicategory, `MonoidalPlanarPivotal`.

The models are deloopings of actions, in which the 1-morphisms from an object to itself form a
commutative group and the 2-morphisms from a 1-morphism to itself are scalars.

* In `signMonoidal` the objects are the two signs, the 1-morphisms are the integers, a sign `u`
  tensored on the left sends `a` to `u * a`, and tensoring on the right keeps `a`.  The monoidal
  planar pivotal structures have exactly the units `s ^ a`, `s` one of `1` and `-1`, so every
  1-morphism has planar dimension `1`.  The units `2 ^ a` and `2 ^ (x * a)` at the sign `x` give
  planar pivotal structures which are not monoidal.
* In `monoidal fourData`, the 2-category of `ℤ/4`-graded complex lines with one object, the
  adjoint of `g` is `-g`, and the units are exactly the four characters of `ℤ/4`; for
  `g ↦ i ^ g` the generator has unit `i`, counit `-i` and planar dimension `-1`.
-/

namespace CategoryTheory.Bicategory.SemistrictPlanarPivotalSanity

open ActionDeloop

universe w v u

section Laws

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {M : SemistrictMonoidal B}
  (P : M.PlanarPivotal)

/-- The chosen adjoint of `A ⊠ f ⊠ A'` is `A ⊠ f* ⊠ A'`. -/
theorem dual_tensor_both (A A' : B) {X Y : B} (f : X ⟶ Y) :
    P.dual ((M.tensorLeft A).obj ((M.tensorRight A').obj f)) =
      (M.tensorLeft A).obj ((M.tensorRight A').obj (P.dual f)) := by
  rw [P.dual_tensorLeft, P.dual_tensorRight]

/-- The planar trace of `A ⊠ α` is `A` tensored with the planar trace of `α`. -/
theorem rightTrace_tensor_left (A : B) {X Y : B} {f : X ⟶ Y} (α : f ⟶ f) :
    P.rightTrace ((M.tensorLeft A).map α) =
      eqToHom (M.tensorLeft_id A Y).symm ≫ (M.tensorLeft A).map (P.rightTrace α) ≫
        eqToHom (M.tensorLeft_id A Y) :=
  P.rightTrace_tensorLeft A α

/-- The planar trace of `α ⊠ A` is the planar trace of `α` tensored with `A`. -/
theorem rightTrace_tensor_right (A : B) {X Y : B} {f : X ⟶ Y} (α : f ⟶ f) :
    P.rightTrace ((M.tensorRight A).map α) =
      eqToHom (M.tensorRight_id A Y).symm ≫ (M.tensorRight A).map (P.rightTrace α) ≫
        eqToHom (M.tensorRight_id A Y) :=
  P.rightTrace_tensorRight A α

end Laws

/-- The two forms of the notion. For the semistrict monoidal 2-category that a Gray monoid is, a
planar pivotal structure is monoidal exactly when it is so in the sense of
`MonoidalPlanarPivotal`, for the Gray monoid as a monoidal bicategory. -/
theorem exists_planarPivotal_iff_monoidalPlanarPivotal {B : Type u} [Bicategory.{w, v} B]
    [Bicategory.Strict B] {M : MonoidalBicategory B}
    (h : GrayTensorLaws M.toTensorAssociator M.tensorUnit) (V : Bicategory.PlanarPivotal B) :
    (∃ P : h.toSemistrictMonoidal.PlanarPivotal, P.toPlanarPivotal = V) ↔
      ∃ P : MonoidalPlanarPivotal B M, P.toPlanarPivotal = V := by
  constructor
  · rintro ⟨P, rfl⟩
    exact ⟨{ P.toPlanarPivotal with
      dual_tensorLeft := P.dual_tensorLeft
      dual_tensorRight := P.dual_tensorRight
      unit_tensorLeft := fun A _ _ f =>
        (P.unit_tensorLeft A f).trans (h.mapAdjunction_sectR_unit A (P.adj f)).symm
      counit_tensorLeft := fun A _ _ f =>
        (P.counit_tensorLeft A f).trans (h.mapAdjunction_sectR_counit A (P.adj f)).symm
      unit_tensorRight := fun A _ _ f =>
        (P.unit_tensorRight A f).trans (h.mapAdjunction_sectL_unit A (P.adj f)).symm
      counit_tensorRight := fun A _ _ f =>
        (P.counit_tensorRight A f).trans (h.mapAdjunction_sectL_counit A (P.adj f)).symm }, rfl⟩
  · rintro ⟨P, rfl⟩
    exact ⟨{ P.toPlanarPivotal with
      dual_tensorLeft := P.dual_tensorLeft
      dual_tensorRight := P.dual_tensorRight
      unit_tensorLeft := fun A _ _ f =>
        (P.unit_tensorLeft A f).trans (h.mapAdjunction_sectR_unit A (P.adj f))
      counit_tensorLeft := fun A _ _ f =>
        (P.counit_tensorLeft A f).trans (h.mapAdjunction_sectR_counit A (P.adj f))
      unit_tensorRight := fun A _ _ f =>
        (P.unit_tensorRight A f).trans (h.mapAdjunction_sectL_unit A (P.adj f))
      counit_tensorRight := fun A _ _ f =>
        (P.counit_tensorRight A f).trans (h.mapAdjunction_sectL_counit A (P.adj f)) }, rfl⟩

section Signs

/-- In a monoidal planar pivotal structure on `signMonoidal` the chosen unit of the 1-morphism
`a` is the same at the two objects. -/
theorem sign_unit_const (P : signMonoidal.PlanarPivotal) (x : ℤˣ) (a : ℤ) :
    Hom₂.elt (P.adj (hom (⟨x⟩ : Obj ℤˣ ℤ ℚ) a)).unit =
      Hom₂.elt (P.adj (hom (⟨1⟩ : Obj ℤˣ ℤ ℚ) a)).unit :=
  adj_unit_elt_eq_twist (D := signData) P (hom (⟨x⟩ : Obj ℤˣ ℤ ℚ) a)

/-- In a monoidal planar pivotal structure on `signMonoidal` a 1-morphism and its opposite have
the same chosen unit. -/
theorem sign_unit_neg (P : signMonoidal.PlanarPivotal) (a : ℤ) :
    Hom₂.elt (P.adj (hom (⟨1⟩ : Obj ℤˣ ℤ ℚ) (-a))).unit =
      Hom₂.elt (P.adj (hom (⟨1⟩ : Obj ℤˣ ℤ ℚ) a)).unit := by
  rw [← sign_unit_const P (-1) (-a),
    ← adj_unit_elt_tensorLeft (D := signData) P ⟨-1⟩ (hom ⟨1⟩ a)]
  exact adj_unit_elt_congr P.toPlanarPivotal (Obj.ext (mul_one (-1 : ℤˣ)).symm)
    (Obj.ext (mul_one (-1 : ℤˣ)).symm) (by simp [signData])

/-- In a monoidal planar pivotal structure on `signMonoidal` every chosen unit has square
`1`. -/
theorem sign_unit_sq (P : signMonoidal.PlanarPivotal) (x : ℤˣ) (a : ℤ) :
    Hom₂.elt (P.adj (hom (⟨x⟩ : Obj ℤˣ ℤ ℚ) a)).unit ^ 2 = 1 := by
  rw [sign_unit_const P x a, pow_two]
  nth_rewrite 2 [← sign_unit_neg P a]
  rw [← adj_unit_elt_comp P.toPlanarPivotal, ← adj_unit_elt_id P.toPlanarPivotal ⟨1⟩]
  exact adj_unit_elt_congr P.toPlanarPivotal rfl rfl (by simp)

/-- In a monoidal planar pivotal structure on `signMonoidal` every 1-morphism has planar
dimension `1`. -/
theorem sign_dimension (P : signMonoidal.PlanarPivotal) (x : ℤˣ) (a : ℤ) :
    Hom₂.elt (P.rightTrace (𝟙 (hom (⟨x⟩ : Obj ℤˣ ℤ ℚ) a))) = 1 := by
  have hd : Hom₂.elt (P.adj (P.dual (hom (⟨x⟩ : Obj ℤˣ ℤ ℚ) a))).unit =
      Hom₂.elt (P.adj (hom (⟨x⟩ : Obj ℤˣ ℤ ℚ) a)).unit := by
    rw [adj_unit_elt_congr P.toPlanarPivotal (f' := hom (⟨x⟩ : Obj ℤˣ ℤ ℚ) (-a)) rfl rfl
      (dual_elt _ _), sign_unit_const P x (-a), sign_unit_neg P a, sign_unit_const P x a]
  rw [rightTrace_elt, hd, id_elt, mul_one]
  exact adj_unit_elt_mul_adj_counit_elt P.toPlanarPivotal _

/-- The monoidal planar pivotal structures on `signMonoidal` have the chosen units `s ^ a`, for
`s` one of `1` and `-1`, at both objects. -/
theorem sign_unit_eq_pow (P : signMonoidal.PlanarPivotal) :
    ∃ s : ℚ, (s = 1 ∨ s = -1) ∧ ∀ (x : ℤˣ) (a : ℤ),
      Hom₂.elt (P.adj (hom (⟨x⟩ : Obj ℤˣ ℤ ℚ) a)).unit = s ^ a := by
  refine ⟨Hom₂.elt (P.adj (hom (⟨1⟩ : Obj ℤˣ ℤ ℚ) 1)).unit,
    sq_eq_one_iff.1 (sign_unit_sq P 1 1), fun x a => ?_⟩
  rw [sign_unit_const P x a]
  have hne : Hom₂.elt (P.adj (hom (⟨1⟩ : Obj ℤˣ ℤ ℚ) 1)).unit ≠ 0 := fun h0 => by
    simpa [h0] using sign_unit_sq P 1 1
  have hadd : ∀ m n : ℤ, Hom₂.elt (P.adj (hom (⟨1⟩ : Obj ℤˣ ℤ ℚ) (m + n))).unit =
      Hom₂.elt (P.adj (hom (⟨1⟩ : Obj ℤˣ ℤ ℚ) m)).unit *
        Hom₂.elt (P.adj (hom (⟨1⟩ : Obj ℤˣ ℤ ℚ) n)).unit := fun m n => by
    rw [← adj_unit_elt_comp P.toPlanarPivotal]
    exact adj_unit_elt_congr P.toPlanarPivotal rfl rfl (by simp)
  induction a using Int.induction_on with
  | zero =>
    rw [zpow_zero, ← adj_unit_elt_id P.toPlanarPivotal ⟨1⟩]
    exact adj_unit_elt_congr P.toPlanarPivotal rfl rfl (by simp)
  | succ n ih => rw [hadd, ih, zpow_add_one₀ hne]
  | pred n ih =>
    have h := hadd (-(n : ℤ) - 1) 1
    rw [sub_add_cancel, ih] at h
    rw [zpow_sub_one₀ hne]
    exact (mul_inv_eq_iff_eq_mul₀ hne).2 h |>.symm

/-- The planar pivotal structure with the units `2 ^ a` is not monoidal for `signMonoidal`. -/
theorem not_exists_twoPow :
    ¬ ∃ P : signMonoidal.PlanarPivotal,
      P.toPlanarPivotal = planar (fun _ a => twoPow a) (fun _ => twoPow_add) := by
  rintro ⟨P, hP⟩
  have h := sign_unit_sq P 1 1
  rw [hP, planar_adj_unit_elt] at h
  norm_num [twoPow] at h

/-- The planar pivotal structure with the units `2 ^ (x * a)` is not monoidal for
`signMonoidal`. -/
theorem not_exists_twistPow :
    ¬ ∃ P : signMonoidal.PlanarPivotal, P.toPlanarPivotal = planar twistPow twistPow_add := by
  rintro ⟨P, hP⟩
  have h := sign_unit_sq P 1 1
  rw [hP, planar_adj_unit_elt] at h
  norm_num [twistPow, twoPow] at h

/-- The unit `(-1) ^ a` of an integer `a`, as a non-zero rational number. -/
def signPow (a : ℤ) : ℚˣ :=
  (-1 : ℚˣ) ^ a

/-- The units `(-1) ^ a` are invariant under the action of the signs. -/
theorem signPow_units_mul (u : ℤˣ) (a : ℤ) : signPow ((u : ℤ) * a) = signPow a := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [Units.val_one, one_mul]
  · rw [Units.val_neg, Units.val_one, neg_one_mul, signPow, signPow, zpow_neg, ← inv_zpow,
      inv_neg_one]

/-- The monoidal planar pivotal structure on `signMonoidal` with the chosen units `(-1) ^ a`. -/
def signPlanar : signMonoidal.PlanarPivotal :=
  planarMonoidal signData (fun _ a => signPow a) (fun _ => zpow_add _)
    (fun x _ a => signPow_units_mul x a) (fun _ _ _ => Units.ext rfl)
-- inhabitant: PlanarPivotal signPlanar

/-- In `signPlanar` the 1-morphism `1` has the adjoint `-1`, the unit `-1` and the counit `-1`:
the unit is not an identity. -/
theorem signPlanar_values (x : ℤˣ) :
    Hom.elt (signPlanar.dual (hom (⟨x⟩ : Obj ℤˣ ℤ ℚ) 1)) = -1 ∧
      Hom₂.elt (signPlanar.adj (hom (⟨x⟩ : Obj ℤˣ ℤ ℚ) 1)).unit = -1 ∧
      Hom₂.elt (signPlanar.adj (hom (⟨x⟩ : Obj ℤˣ ℤ ℚ) 1)).counit = -1 := by
  refine ⟨rfl, ?_, ?_⟩
  · change ((signPow 1 : ℚˣ) : ℚ) = -1
    simp [signPow]
  · change (((signPow 1)⁻¹ : ℚˣ) : ℚ) = -1
    simp [signPow]

/-- Both signs occur: some monoidal planar pivotal structure on `signMonoidal` has all units
`1`, and another one has the unit `-1` at the 1-morphism `1`. -/
theorem sign_both_occur :
    (∃ P : signMonoidal.PlanarPivotal,
        Hom₂.elt (P.adj (hom (⟨1⟩ : Obj ℤˣ ℤ ℚ) 1)).unit = 1) ∧
      ∃ P : signMonoidal.PlanarPivotal,
        Hom₂.elt (P.adj (hom (⟨1⟩ : Obj ℤˣ ℤ ℚ) 1)).unit = -1 :=
  ⟨⟨onePlanar signData, rfl⟩, ⟨signPlanar, (signPlanar_values 1).2.1⟩⟩

end Signs

section Four

/-- The monoidal planar pivotal structure on `ℤ/4`-graded complex lines with the chosen units
`i ^ g`. -/
noncomputable def fourPlanar : (monoidal fourData).PlanarPivotal :=
  planarMonoidal fourData (fun _ g => fourPow g) (fun _ => fourPow_add) (fun _ _ _ => rfl)
    (fun _ _ _ => Units.ext rfl)
-- inhabitant: PlanarPivotal fourPlanar

/-- In `fourPlanar` the chosen adjoint of `g` is `-g`, the unit is `i ^ g` and the counit is its
inverse. -/
theorem fourPlanar_adj (g : ZMod 4) :
    Hom.elt (fourPlanar.dual (hom (⟨⟨⟩⟩ : Obj PUnit (ZMod 4) ℂ) g)) = -g ∧
      Hom₂.elt (fourPlanar.adj (hom (⟨⟨⟩⟩ : Obj PUnit (ZMod 4) ℂ) g)).unit = fourPow g ∧
      Hom₂.elt (fourPlanar.adj (hom (⟨⟨⟩⟩ : Obj PUnit (ZMod 4) ℂ) g)).counit =
        ((fourPow g)⁻¹ : ℂˣ) :=
  ⟨rfl, rfl, rfl⟩

/-- In `fourPlanar` the generator has the adjoint `3`, the unit `i` and the counit `-i`. -/
theorem fourPlanar_generator :
    Hom.elt (fourPlanar.dual (hom (⟨⟨⟩⟩ : Obj PUnit (ZMod 4) ℂ) 1)) = 3 ∧
      Hom₂.elt (fourPlanar.adj (hom (⟨⟨⟩⟩ : Obj PUnit (ZMod 4) ℂ) 1)).unit = Complex.I ∧
      Hom₂.elt (fourPlanar.adj (hom (⟨⟨⟩⟩ : Obj PUnit (ZMod 4) ℂ) 1)).counit = -Complex.I := by
  obtain ⟨hd, hu, hc⟩ := fourPlanar_adj 1
  refine ⟨hd.trans (by decide), hu.trans ?_, hc.trans ?_⟩
  · simp [fourPow, iUnit, show (1 : ZMod 4).val = 1 from rfl]
  · simp [fourPow, iUnit, show (1 : ZMod 4).val = 1 from rfl]

/-- In `fourPlanar` the generator has planar dimension `-1`. -/
theorem fourPlanar_dimension :
    Hom₂.elt (fourPlanar.rightTrace (𝟙 (hom (⟨⟨⟩⟩ : Obj PUnit (ZMod 4) ℂ) 1))) = -1 := by
  have hd : Hom₂.elt (fourPlanar.adj
      (fourPlanar.dual (hom (⟨⟨⟩⟩ : Obj PUnit (ZMod 4) ℂ) 1))).unit = -Complex.I := by
    change ((fourPow (-1) : ℂˣ) : ℂ) = -Complex.I
    simp [fourPow, iUnit, show (-1 : ZMod 4).val = 3 from rfl, pow_succ]
  rw [rightTrace_elt, hd, id_elt, fourPlanar_generator.2.2]
  simp

/-- In every monoidal planar pivotal structure on `ℤ/4`-graded complex lines the unit of the
generator is a fourth root of unity. -/
theorem four_unit_pow_four (P : (monoidal fourData).PlanarPivotal) :
    Hom₂.elt (P.adj (hom (⟨⟨⟩⟩ : Obj PUnit (ZMod 4) ℂ) 1)).unit ^ 4 = 1 := by
  let o : Obj PUnit (ZMod 4) ℂ := ⟨⟨⟩⟩
  have hadd : ∀ g h : ZMod 4, Hom₂.elt (P.adj (hom o (g + h))).unit =
      Hom₂.elt (P.adj (hom o g)).unit * Hom₂.elt (P.adj (hom o h)).unit := fun g h => by
    rw [← adj_unit_elt_comp P.toPlanarPivotal]
    exact adj_unit_elt_congr P.toPlanarPivotal rfl rfl (by simp)
  calc Hom₂.elt (P.adj (hom o 1)).unit ^ 4
      = Hom₂.elt (P.adj (hom o (1 + 1 + 1 + 1))).unit := by rw [hadd, hadd, hadd]; ring
    _ = Hom₂.elt (P.adj (𝟙 o)).unit :=
        adj_unit_elt_congr P.toPlanarPivotal rfl rfl (by simp; decide)
    _ = 1 := adj_unit_elt_id P.toPlanarPivotal o

/-- The units of a monoidal planar pivotal structure on `ℤ/4`-graded complex lines are the powers
of the unit of the generator. -/
theorem four_unit_eq_pow (P : (monoidal fourData).PlanarPivotal) (g : ZMod 4) :
    Hom₂.elt (P.adj (hom (⟨⟨⟩⟩ : Obj PUnit (ZMod 4) ℂ) g)).unit =
      Hom₂.elt (P.adj (hom (⟨⟨⟩⟩ : Obj PUnit (ZMod 4) ℂ) 1)).unit ^ g.val := by
  let o : Obj PUnit (ZMod 4) ℂ := ⟨⟨⟩⟩
  have key : ∀ n : ℕ, Hom₂.elt (P.adj (hom o (n : ZMod 4))).unit =
      Hom₂.elt (P.adj (hom o 1)).unit ^ n := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, ← adj_unit_elt_id P.toPlanarPivotal o]
      exact adj_unit_elt_congr P.toPlanarPivotal rfl rfl (by simp)
    | succ n ih =>
      rw [pow_succ, ← ih, ← adj_unit_elt_comp P.toPlanarPivotal]
      exact adj_unit_elt_congr P.toPlanarPivotal rfl rfl (by simp)
  have h := key g.val
  rwa [ZMod.natCast_zmod_val] at h

/-- Every fourth root of unity is the unit of the generator in some monoidal planar pivotal
structure on `ℤ/4`-graded complex lines. -/
theorem four_exists_of_pow_four (z : ℂˣ) (hz : z ^ 4 = 1) :
    ∃ P : (monoidal fourData).PlanarPivotal,
      Hom₂.elt (P.adj (hom (⟨⟨⟩⟩ : Obj PUnit (ZMod 4) ℂ) 1)).unit = z :=
  ⟨planarMonoidal fourData (fun _ g => z ^ g.val)
      (fun _ g h => by rw [ZMod.val_add, ← pow_eq_pow_mod _ hz, pow_add])
      (fun _ _ _ => rfl) (fun _ _ _ => Units.ext rfl),
    by change ((z ^ (1 : ZMod 4).val : ℂˣ) : ℂ) = z
       rw [show (1 : ZMod 4).val = 1 from rfl, pow_one]⟩

end Four

end CategoryTheory.Bicategory.SemistrictPlanarPivotalSanity
