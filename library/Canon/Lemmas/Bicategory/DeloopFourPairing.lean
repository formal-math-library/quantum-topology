/-
Braided monoidal homomorphism data from the discrete symmetric monoidal bicategory of the group
`ℤ/4` to the double delooping of `ℤ/4`, given by the bilinear pairings of `ℤ/4`.
-/
import Canon.Lemmas.Bicategory.DeloopFour
import Canon.Lemmas.Bicategory.ThinSymmetric

/-!
# Pairings: braided homomorphism data that are not sylleptic

`Disc` is the group `ℤ/4` with the discrete order, so that `LocallyDiscrete Disc` is the
symmetric monoidal bicategory with the elements of `ℤ/4` as objects, tensor product their sum,
and only identity 1-cells and 2-cells. `Deloop` has one object, one 1-cell and the elements of
`ℤ/4` as 2-cells.

* `pairingHomData`: the monoidal homomorphism data `LocallyDiscrete Disc → Deloop` with zero
  cells `χ`, `ι`, `ω`, `γ`, `δ`.
* `pairingData t`: the braided data over them with `u_{a,b} = t·a·b`, a bilinear pairing of
  `ℤ/4` with itself.
* (HTA1), (HTA2) hold (`pairing_hta1`, `pairing_hta2`), and (BHA1), (BHA2) hold for every `t`,
  since the pairing is additive in each variable (`pairing_bha1`, `pairing_bha2`).
* (SHA1) at `(a, b)` compares the full twist of `Deloop`, which is zero, with
  `u_{b,a} + u_{a,b} = 2t·a·b` (`pairing_sha1_iff`): it holds exactly when `2t = 0`.
* (BTA1) for transformation data from `pairingData t₁` to `pairingData t₂` forces `t₁ = t₂`
  (`pairing_eq_of_transformation`), although the monoidal homomorphism data do not depend on
  `t`.
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.DeloopFour

/-- The group `ℤ/4` with the discrete order: `a ≤ b` exactly when `a = b`. -/
def Disc : Type := ZMod 4

namespace Disc

/-- The additive commutative group structure of `Disc` is that of `ZMod 4`. -/
instance : AddCommGroup Disc := inferInstanceAs (AddCommGroup (ZMod 4))

/-- Equality in `Disc` is decidable. -/
instance : DecidableEq Disc := inferInstanceAs (DecidableEq (ZMod 4))

/-- The type `Disc` is finite. -/
instance : Fintype Disc := inferInstanceAs (Fintype (ZMod 4))

/-- The discrete order on `Disc`: `a ≤ b` exactly when `a = b`. -/
instance : PartialOrder Disc where
  le a b := a = b
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  le_antisymm _ _ h _ := h

/-- Addition in `Disc` is monotone for the discrete order. -/
instance : IsOrderedAddMonoid Disc where
  add_le_add_left _ _ h c := congrArg (· + c) h

/-- The element of `ℤ/4` under an element of `Disc`. -/
def toZMod (a : Disc) : ZMod 4 := a

/-- An element of `ℤ/4` as an element of `Disc`. -/
def of (a : ZMod 4) : Disc := a

end Disc

/-- The homomorphism `LocallyDiscrete Disc → Deloop`: every object goes to the object, every
1-cell to the 1-cell and every 2-cell to zero, with zero constraint cells. -/
def constPt : LocallyDiscrete Disc ⥤ᵖ Deloop where
  obj _ := pt
  map _ := ()
  map₂ _ := (0 : ZMod 4)
  map₂_id _ := rfl
  map₂_comp _ _ := (zero_add (0 : ZMod 4)).symm
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_whisker_left := by intros; exact (by decide : (0 : ZMod 4) = 0 + (0 + 0))
  map₂_whisker_right := by intros; exact (by decide : (0 : ZMod 4) = 0 + (0 + 0))
  map₂_associator := by intros; exact (by decide : (0 : ZMod 4) = 0 + (0 + (0 + (0 + 0))))
  map₂_left_unitor := by intros; exact (by decide : (0 : ZMod 4) = 0 + (0 + 0))
  map₂_right_unitor := by intros; exact (by decide : (0 : ZMod 4) = 0 + (0 + 0))

/-- Monoidal homomorphism data on `constPt`, with zero `χ`, `ι`, `ω`, `γ` and `δ`. -/
def pairingHomData : MonoidalHomomorphismData (ThinModel.tensorUnit Disc) tensorUnit where
  toPseudofunctor := constPt
  χ := trivEquiv _ _ (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl
  ι := Bicategory.Equivalence.id pt
  ω _ _ _ := isoOf 0
  ω_naturality _ _ _ := rfl
  γ _ := isoOf 0
  γ_naturality _ := rfl
  δ _ := isoOf 0
  δ_naturality _ := rfl

/-- Braided monoidal homomorphism data on `pairingHomData`, from the discrete symmetric
monoidal bicategory of `ℤ/4` to the double delooping with zero structure cells, with
`u_{a,b} = t·a·b`. -/
def pairingData (t : ZMod 4) :
    BraidedMonoidalHomomorphismData (ThinModel.symmetric Disc).toBraidedMonoidalBicategory
      (symmetricOver 0 0 0).toBraidedMonoidalBicategory where
  toMonoidalHomomorphismData := pairingHomData
  u A B := isoOf (t * A.as.toZMod * B.as.toZMod)
  u_naturality {A B A' B'} f g := by
    obtain ⟨a⟩ := A
    obtain ⟨b⟩ := B
    obtain ⟨a'⟩ := A'
    obtain ⟨b'⟩ := B'
    have ha : a = a' := ThinModel.le_of_hom f
    have hb : b = b' := ThinModel.le_of_hom g
    subst ha hb
    obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
    obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
    revert t a b
    decide +kernel

/-- The axiom (HTA1) holds for `pairingHomData`: every cell in it is zero. -/
theorem pairing_hta1 : pairingHomData.HTA1 (ThinModel.monoidal Disc) (monoidal 0 0) :=
  fun _ _ _ _ => rfl

/-- The axiom (HTA2) holds for `pairingHomData`: every cell in it is zero. -/
theorem pairing_hta2 : pairingHomData.HTA2 (ThinModel.monoidal Disc) (monoidal 0 0) :=
  fun _ _ => rfl

/-- The axiom (BHA1) holds for `pairingData t`: it is `t·a·(b + c) = t·a·b + t·a·c`. -/
theorem pairing_bha1 (t : ZMod 4) : (pairingData t).BHA1 := by
  rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
  revert t a b c
  decide +kernel

/-- The axiom (BHA2) holds for `pairingData t`: it is `t·(a + b)·c = t·a·c + t·b·c`. -/
theorem pairing_bha2 (t : ZMod 4) : (pairingData t).BHA2 := by
  rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
  revert t a b c
  decide +kernel

/-- (SHA1) for `pairingData t` at the objects `a`, `b`: the full twist of the double delooping,
which is zero, equals the pasting of `u_{b,a}`, `u_{a,b}` and the image of the full twist of
the discrete bicategory exactly when `2t·a·b = 0`. -/
theorem pairing_sha1_iff (t : ZMod 4) (a b : Disc) :
    ((symmetricOver 0 0 0).syllepsis.fullTwistIso ((pairingData t).obj ⟨a⟩)
          ((pairingData t).obj ⟨b⟩)).hom ▷ (pairingData t).χ.hom.app (⟨a⟩, ⟨b⟩) ≫ (λ_ _).hom =
        (α_ _ _ _).hom ≫ _ ◁ ((pairingData t).u ⟨b⟩ ⟨a⟩).hom ≫ (α_ _ _ _).inv ≫
          ((pairingData t).u ⟨a⟩ ⟨b⟩).hom ▷ _ ≫ (α_ _ _ _).hom ≫
          (pairingData t).χ.hom.app (⟨a⟩, ⟨b⟩) ◁ (((pairingData t).mapComp _ _).inv ≫
            (pairingData t).map₂ ((ThinModel.symmetric Disc).syllepsis.fullTwistIso ⟨a⟩ ⟨b⟩).hom ≫
            ((pairingData t).mapId _).hom) ≫ (ρ_ _).hom ↔
      2 * t * a.toZMod * b.toZMod = 0 := by
  revert t a b
  decide +kernel

/-- Sylleptic monoidal homomorphism data on `pairingData t` when `2t = 0`. -/
def pairingSyllepticData (t : ZMod 4) (h : 2 * t = 0) :
    SyllepticMonoidalHomomorphismData (ThinModel.symmetric Disc).toSyllepticMonoidalBicategory
      (symmetricOver 0 0 0).toSyllepticMonoidalBicategory where
  toBraidedMonoidalHomomorphismData := pairingData t
  sha1 A B := by
    obtain ⟨a⟩ := A
    obtain ⟨b⟩ := B
    exact (pairing_sha1_iff t a b).2 (by rw [h, zero_mul, zero_mul])

/-- Every naturality 2-cell of a transformation from `constPt` to itself is zero: the 1-cells of
`LocallyDiscrete Disc` are identities. -/
theorem val_naturality_constPt (θ : Pseudofunctor.StrongTrans constPt constPt)
    {a : LocallyDiscrete Disc} (f : a ⟶ a) : val (θ.naturality f).hom = 0 := by
  obtain rfl : f = 𝟙 a := Subsingleton.elim _ _
  have h : val (θ.naturality (𝟙 a)).hom + 0 = 0 + (0 + 0) := θ.naturality_id a
  rw [add_zero] at h
  exact h

/-- (BTA1) between pairings: braided monoidal transformation data from `pairingData t₁` to
`pairingData t₂` exist only if `t₁ = t₂`. At the objects `(1, 1)` the cell `Π_{1,1}` occurs on
both sides of (BTA1), which therefore compares `u_{1,1} = t₂` with `u_{1,1} = t₁`. -/
theorem pairing_eq_of_transformation (t₁ t₂ : ZMod 4)
    (θ : BraidedMonoidalTransformationData (pairingData t₁) (pairingData t₂)) : t₁ = t₂ := by
  have n := val_naturality_constPt θ.toStrongTrans
    ((ThinModel.symmetric Disc).braiding.bApp ⟨Disc.of 1⟩ ⟨Disc.of 1⟩)
  have n' : val (θ.naturality
        ((ThinModel.symmetric Disc).braiding.bApp ⟨Disc.of 1⟩ ⟨Disc.of 1⟩)).hom +
      val (θ.naturality
        ((ThinModel.symmetric Disc).braiding.bApp ⟨Disc.of 1⟩ ⟨Disc.of 1⟩)).inv = 0 :=
    congrArg val (θ.naturality
      ((ThinModel.symmetric Disc).braiding.bApp ⟨Disc.of 1⟩ ⟨Disc.of 1⟩)).hom_inv_id
  have y0 : val (θ.naturality
      ((ThinModel.symmetric Disc).braiding.bApp ⟨Disc.of 1⟩ ⟨Disc.of 1⟩)).inv = 0 :=
    (by decide : ∀ a b : ZMod 4, a = 0 → a + b = 0 → b = 0) _ _ n n'
  have key : ∀ t₁ t₂ x y : ZMod 4, y = 0 →
      t₂ * 1 * 1 + (0 + (x + (0 + y))) = 0 + (0 + (0 + (x + (0 + (t₁ * 1 * 1 + 0))))) →
        t₁ = t₂ := by
    decide
  exact key t₁ t₂ _ _ y0 (θ.bta1 ⟨Disc.of 1⟩ ⟨Disc.of 1⟩)

end CategoryTheory.Bicategory.DeloopFour
