import Canon.AlgebraicGeometry.Group.Kernel
import Canon.CategoryTheory.Monoidal.Cartesian.GrpKernel.Sanity
import Canon.Lemmas.GroupScheme.KernelPoints
import Canon.Lemmas.GrpObject.Pullback
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

/-!
# Tests for the kernel of a homomorphism of group schemes
-/

namespace CategoryTheory.Grp.KernelSanity

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open scoped MonObj

noncomputable section

section General

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [HasPullbacks C]
  {G H : Grp C} (f : G ⟶ H)

/-- The inclusion of the kernel: the first projection of the fibre product. -/
def incl : kernel f ⟶ G := pullback.fst f (unitHom H)

/-- The underlying object of the kernel is the fibre product `G ×_H 𝟙` in `C` of the underlying
morphism of `f` and the unit `η` of `H`, and the inclusion is its first projection. -/
theorem exists_iso_pullback : ∃ e : (kernel f).X ≅ pullback f.hom.hom η[H.X],
    e.hom ≫ pullback.fst _ _ = (incl f).hom.hom :=
  ⟨pullbackXIso f (unitHom H), pullbackXIso_hom_fst f (unitHom H)⟩

/-- The inclusion followed by `f` is trivial: it factors through the unit section of `H`. -/
theorem incl_comp : ∃ s : kernel f ⟶ Grp.mk (𝟙_ C), incl f ≫ f = s ≫ Grp.ofHom η[H.X] :=
  ⟨pullback.snd f (unitHom H), pullback.condition⟩

/-- The inclusion of the kernel is a monomorphism of `C`. -/
theorem mono_incl : Mono (incl f).hom.hom :=
  mono_fst_unitHom f

/-- On points: for every object `T`, the inclusion maps the group of `T`-points of the kernel
injectively into `G(T)`. -/
theorem injective_incl_points (T : C) :
    Function.Injective (IsMonHom.monoidHom (incl f).hom.hom T) :=
  injective_fst_unitHom_points f T

/-- On points: for every object `T`, the image of the `T`-points of the kernel in `G(T)` is the
kernel of the homomorphism of groups `G(T) → H(T)` induced by `f`. -/
theorem range_incl_points (T : C) :
    (IsMonHom.monoidHom (incl f).hom.hom T).range = (IsMonHom.monoidHom f.hom.hom T).ker :=
  range_fst_unitHom_points f T

/-- The kernel of the identity of `G` is the trivial group object. -/
theorem isZero_kernel_id (G : Grp C) : IsZero (kernel (𝟙 G)) :=
  isZero_pullback_id_unitHom G

/-- The kernel of a trivial homomorphism, one that factors through the trivial group object, is
all of `G`: its inclusion is an isomorphism. -/
theorem isIso_incl_of_trivial (z : G ⟶ Grp.mk (𝟙_ C)) :
    IsIso (incl (z ≫ (Grp.ofHom η[H.X] : Grp.mk (𝟙_ C) ⟶ H))) :=
  isIso_fst_unitHom_of_trivial z

end General

section Types

/-- In `Type`, the kernel of `sign : S₃ → {±1}` has `3` points: it is the alternating group
`A₃`, not `S₃` (`6` points), nor the pairs of permutations of equal sign (`18` points), nor the
trivial group. -/
theorem natCard_kernel_sign : Nat.card (kernel SignExample.sign).X = 3 :=
  SignExample.natCard_pullback_sign_unit

end Types

section Scheme

open AlgebraicGeometry

variable {S : Scheme.{u}} {G H : Grp (Over S)} (f : G ⟶ H)

/-- For group schemes over a scheme `S`: the underlying scheme of the kernel of `f : G ⟶ H` is
the fibre product `G ×_H S` of `f` and the identity section `e_H : S ⟶ H`; the inclusion into
`G` is the first projection, and the structure morphism to `S` is the second projection. -/
theorem exists_iso_pullback_scheme :
    ∃ e : (kernel f).X.left ≅ pullback f.hom.hom.left η[H.X].left,
      e.hom ≫ pullback.fst _ _ = (incl f).hom.hom.left ∧
      e.hom ≫ pullback.snd _ _ = (kernel f).X.hom := by
  obtain ⟨e, h1, h2⟩ := exists_iso_left_pullback_unitHom f
  refine ⟨e, h1, h2.trans ?_⟩
  have hw := Over.w (pullback.snd f (unitHom H)).hom.hom
  exact (Category.comp_id _).symm.trans hw

/-- For group schemes over `S` and every scheme `T` over `S`: the `T`-points of the kernel form
the kernel of the homomorphism of groups `G(T) → H(T)` induced by `f`. -/
theorem range_incl_points_scheme (T : Over S) :
    (IsMonHom.monoidHom (incl f).hom.hom T).range = (IsMonHom.monoidHom f.hom.hom T).ker :=
  range_incl_points f T

end Scheme

section RootsOfUnity

open AlgebraicGeometry AlgebraicGeometry.GroupScheme

/-- The group scheme `μ_n` of `n`-th roots of unity over a field `K` is the kernel of the `n`-th
power map of the multiplicative group `𝔾_m = Spec K[T, T⁻¹]`: for every `K`-algebra `B`, the
points of that kernel with values in `B` are the units `u` of `B` with `uⁿ = 1`. -/
theorem nonempty_points_kernel_pow_equiv (K : Type u) [Field K] (n : ℤ) (B : Type u) [CommRing B]
    [Algebra K B] :
    Nonempty (((Spec (.of B)).asOver (Spec (.of K)) ⟶
      (kernel (multiplicativeGroupPow K n)).X) ≃ {u : Bˣ // u ^ n = 1}) :=
  ⟨pointsPullbackPowEquiv K n B⟩

/-- The kernel `μ₂` of squaring on the multiplicative group over `ℚ` has `2` rational points,
`1` and `-1`. -/
theorem natCard_points_kernel_pow_two_rat :
    Nat.card ((Spec (.of ℚ)).asOver (Spec (.of ℚ)) ⟶
      (kernel (multiplicativeGroupPow ℚ 2)).X) = 2 :=
  (Nat.card_congr (pointsPullbackPowEquiv ℚ 2 ℚ)).trans Rat.natCard_units_zpow_two

/-- The kernel `μ₃` of cubing on the multiplicative group over `ℚ` has only `1` rational
point. -/
theorem natCard_points_kernel_pow_three_rat :
    Nat.card ((Spec (.of ℚ)).asOver (Spec (.of ℚ)) ⟶
      (kernel (multiplicativeGroupPow ℚ 3)).X) = 1 :=
  (Nat.card_congr (pointsPullbackPowEquiv ℚ 3 ℚ)).trans Rat.natCard_units_zpow_three

/-- The kernel `μ₃` of cubing on the multiplicative group over `ℚ` has `3` complex points, so
it is not the trivial group scheme although its only rational point is the unit. -/
theorem natCard_points_kernel_pow_three_complex :
    Nat.card ((Spec (.of ℂ)).asOver (Spec (.of ℚ)) ⟶
      (kernel (multiplicativeGroupPow ℚ 3)).X) = 3 :=
  (Nat.card_congr (pointsPullbackPowEquiv ℚ 3 ℂ)).trans Complex.natCard_units_zpow_three

end RootsOfUnity

end

end CategoryTheory.Grp.KernelSanity
