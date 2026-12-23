import Canon.HigherFusion.FusionTwo.Classification.Superspace
import Canon.TensorCat.SuperVec
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# The parity automorphism of super vector spaces

The parity automorphism multiplies the even part of a super vector space by `1` and the odd part
by `-1`.  It is a monoidal involutive automorphism of the identity functor: the generator of the
automorphisms of the identity in `Aut^br(sVect)`.

## Main definitions

* `HigherFusion.MonoidalInvolution E`: monoidal involutive automorphisms of the identity of `E`.
* `HigherFusion.parity k`: the parity automorphism of `sVect`.
-/

universe w v u

open CategoryTheory MonoidalCategory

namespace HigherFusion

/-- An involutive automorphism of the identity functor of a monoidal category that is monoidal.

See more: standard textbooks -/
structure MonoidalInvolution (E : Type u) [Category.{v} E] [MonoidalCategory E] where
  /-- The underlying automorphism. -/
  toIdInvolution : IdInvolution E
  /-- It is monoidal. -/
  tensor (X Y : E) :
    toIdInvolution.app (X ⊗ Y) = (toIdInvolution.app X ⊗ₘ toIdInvolution.app Y)
  /-- It is the identity at the unit. -/
  unit : toIdInvolution.app (𝟙_ E) = 𝟙 (𝟙_ E)

namespace MonoidalInvolution

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] (θ : MonoidalInvolution E)

/-- The automorphism as a natural isomorphism of the identity functor. -/
def natIso : 𝟭 E ≅ 𝟭 E :=
  NatIso.ofComponents
    (fun X => ⟨θ.toIdInvolution.app X, θ.toIdInvolution.app X, θ.toIdInvolution.square X,
      θ.toIdInvolution.square X⟩)
    (fun f => θ.toIdInvolution.naturality f)

instance natIso_isMonoidal : NatTrans.IsMonoidal θ.natIso.hom where
  unit := by simp [natIso, θ.unit]
  tensor X Y := by simp [natIso, θ.tensor]

end MonoidalInvolution

open TensorCat TensorCat.VecG

variable (k : Type w) [Field k]

/-- The sign of a degree in `ℤ/2`. -/
def paritySign (g : Multiplicative (ZMod 2)) : k := (zsign k g.toAdd : k)

theorem paritySign_mul (g h : Multiplicative (ZMod 2)) :
    paritySign k (g * h) = paritySign k g * paritySign k h := by
  simp [paritySign, zsign_add]

theorem paritySign_one : paritySign k 1 = 1 := by simp [paritySign, zsign_zero]

theorem paritySign_mul_self (g : Multiplicative (ZMod 2)) :
    paritySign k g * paritySign k g = 1 := by
  rw [← paritySign_mul, show g * g = 1 from ?_, paritySign_one]
  revert g; unfold Multiplicative; decide

/-- The signs of the degrees on the matrix model of `ℤ/2`-graded vector spaces. -/
def signInvolution : IdInvolution
    (VecG k (groupCohomology.mulAbelianCocycles₃.toCocycle (sVecCocycle k))) where
  app X := mono (Equiv.refl X.ι) (Obj.DegPreserving.refl X) (fun i => paritySign k (X.deg i))
  naturality {X Y} f := by
    apply hom_ext
    intro i j
    rw [mat_comp_mono, mat_mono_comp]
    simp only [Equiv.refl_symm, Equiv.refl_apply]
    by_cases h : X.deg i = Y.deg j
    · rw [h]; ring
    · simp [mat_eq_zero f h]
  square X := by
    rw [mono_comp_mono, VecG.id_eq_mono]
    exact mono_congr (fun _ => rfl) fun i => paritySign_mul_self k _

theorem signInvolution_tensor (X Y : VecG k
    (groupCohomology.mulAbelianCocycles₃.toCocycle (sVecCocycle k))) :
    (signInvolution k).app (X ⊗ Y) =
      ((signInvolution k).app X ⊗ₘ (signInvolution k).app Y) := by
  dsimp only [signInvolution]
  rw [show (mono (Equiv.refl X.ι) (Obj.DegPreserving.refl X)
      (fun i => paritySign k (X.deg i)) ⊗ₘ mono (Equiv.refl Y.ι) (Obj.DegPreserving.refl Y)
      (fun i => paritySign k (Y.deg i))) = _ from tensorHom_mono_mono _ _ _ _ _ _]
  exact mono_congr (he := Obj.DegPreserving.refl (X ⊗ Y)) (fun _ => rfl)
    fun p => paritySign_mul k _ _

theorem signInvolution_unit : (signInvolution k).app (𝟙_ _) =
    𝟙 (𝟙_ (VecG k (groupCohomology.mulAbelianCocycles₃.toCocycle (sVecCocycle k)))) := by
  dsimp only [signInvolution]
  rw [VecG.id_eq_mono]
  exact mono_congr (fun _ => rfl) fun _ => paritySign_one k

/-- The parity automorphism on the matrix model of `ℤ/2`-graded vector spaces. -/
def parityVec : MonoidalInvolution
    (VecG k (groupCohomology.mulAbelianCocycles₃.toCocycle (sVecCocycle k))) where
  toIdInvolution := signInvolution k
  tensor := signInvolution_tensor k
  unit := signInvolution_unit k

/-- The parity automorphism `(-1)^f` of the category of super vector spaces: multiplication of
each homogeneous basis vector of degree `a` by `(-1)^a`.

See more: dhjnppry-classification-fusion-2 p.8 -/
def parity : MonoidalInvolution (SuperVec k).1 := parityVec k

end HigherFusion
