import Canon.AlgebraicGeometry.AffineGrassmannian.Basic
import Canon.RingTheory.LaurentSeries.Derivation
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.Grp.Basic

/-!
# The loop group, the arc group and the presheaf of cosets

For an affine group scheme `G = Spec H` over `k`, the loop group `LG : R ↦ G(R((t)))`, the arc
group `L⁺G : R ↦ G(R⟦t⟧)` and the presheaf of cosets `R ↦ LG(R)/L⁺G(R)` as functors of the
`k`-algebra `R`.  The quotient `LG/L⁺G` in the sense of sheaves is the sheafification of the last.

## Main definitions

* `AlgebraicGeometry.loopGroupPresheaf`, `AlgebraicGeometry.arcGroupFunctor`.
* `AlgebraicGeometry.loopCosetFunctor`: the presheaf `R ↦ LG(R)/L⁺G(R)`.
-/

noncomputable section

universe u

open CategoryTheory HopfAlgebra

namespace AlgebraicGeometry

variable (k H : Type u) [CommRing k] [CommRing H] [HopfAlgebra k H]

theorem pointsMap_comp {R S T : Type*} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    [CommRing T] [Algebra k T] (g : S →ₐ[k] T) (f : R →ₐ[k] S) (p : Points k H R) :
    pointsMap k H (g.comp f) p = pointsMap k H g (pointsMap k H f p) :=
  rfl

/-- The **loop group** `LG` of `G = Spec H` as a presheaf of groups on affine `k`-schemes:
`R ↦ G(R((t)))`, functorial through the coefficients.  Here `k` may be any commutative ring, where
the source has a field, and `G` is an affine group scheme over `k`, where the source takes any
presheaf over `k((t))`.

See more: zhu-intro-affine-grassmannians p.13 -/
def loopGroupPresheaf : CommAlgCat.{u} k ⥤ GrpCat.{u} where
  obj R := GrpCat.of (LoopGroup k H R)
  map φ := GrpCat.ofHom (pointsMap k H (LaurentSeries.mapCoeffAlgHom φ.hom))
  map_id R := by ext g; rfl
  map_comp f g := by ext p; rfl

/-- The **arc group** `L⁺G` of `G = Spec H` as a presheaf of groups on affine `k`-schemes:
`R ↦ G(R⟦t⟧)`, functorial through the coefficients.  Here `k` may be any commutative ring, where
the source has a field, and `G` is an affine group scheme over `k`, where the source takes any
presheaf over `k⟦t⟧`.

See more: zhu-intro-affine-grassmannians p.13 -/
def arcGroupFunctor : CommAlgCat.{u} k ⥤ GrpCat.{u} where
  obj R := GrpCat.of (ArcGroup k H R)
  map φ := GrpCat.ofHom (pointsMap k H (PowerSeries.mapAlgHom φ.hom))
  map_id R := by
    have h : PowerSeries.mapAlgHom (AlgHom.id k R) = AlgHom.id k (PowerSeries R) :=
      AlgHom.ext fun f => PowerSeries.ext fun n => by simp [PowerSeries.mapAlgHom_apply]
    ext g : 2
    rw [CommAlgCat.hom_id, h]
    rfl
  map_comp {R S T} f g := by
    have h : PowerSeries.mapAlgHom (g.hom.comp f.hom) =
        (PowerSeries.mapAlgHom g.hom).comp (PowerSeries.mapAlgHom f.hom) :=
      AlgHom.ext fun x => PowerSeries.ext fun n => by simp [PowerSeries.mapAlgHom_apply]
    ext p : 2
    rw [CommAlgCat.hom_comp, h]
    rfl

theorem ofPowerSeriesAlgHom_mapAlgHom {R R' : CommAlgCat.{u} k} (φ : R ⟶ R') :
    (LaurentSeries.mapCoeffAlgHom φ.hom).comp (LaurentSeries.ofPowerSeriesAlgHom k R) =
      (LaurentSeries.ofPowerSeriesAlgHom k R').comp (PowerSeries.mapAlgHom φ.hom) := by
  refine AlgHom.ext fun f => HahnSeries.ext (funext fun n => ?_)
  change φ.hom ((HahnSeries.ofPowerSeries ℤ R f).coeff n) =
    (HahnSeries.ofPowerSeries ℤ R' (PowerSeries.mapAlgHom φ.hom f)).coeff n
  rw [PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  split_ifs <;> simp [PowerSeries.mapAlgHom_apply]

/-- The inclusion `L⁺G → LG`, natural in the algebra. -/
def arcGroupToLoopGroup : arcGroupFunctor k H ⟶ loopGroupPresheaf k H where
  app R := GrpCat.ofHom (ArcGroup.toLoopGroup k H R)
  naturality R R' φ := by
    ext p
    change ArcGroup.toLoopGroup k H R' (pointsMap k H _ p) =
      pointsMap k H _ (ArcGroup.toLoopGroup k H R p)
    exact (pointsMap_comp k H _ _ p).symm.trans
      ((congrArg (fun f => pointsMap k H f p) (ofPowerSeriesAlgHom_mapAlgHom k φ).symm).trans
        (pointsMap_comp k H _ _ p))

/-- The **presheaf quotient** of the loop group by the arc group: `R ↦ LG(R)/L⁺G(R)`, the left
cosets, with the map induced on coefficients; the quotient `LG/L⁺G` of sheaves is the sheaf
associated with it.

See more: ben-zvi-nadler-betti p.23
Convention: the functor of points `R ↦ G(R((t)))/G(R⟦t⟧)` on `k`-algebras, not sheafified, in place of the set `G(K)/G(O)`, its value at `ℂ`. For connected reductive `G` over `ℂ`, as in the source, it is already a sheaf: the ind-scheme `Gr_G`. `G` may be any affine group scheme over any commutative ring `k`. -/
def loopCosetFunctor : CommAlgCat.{u} k ⥤ Type u where
  obj R := AffineGrassmannian k H R
  map {R R'} φ := TypeCat.ofHom
    (Quotient.map' (pointsMap k H (LaurentSeries.mapCoeffAlgHom φ.hom)) fun a b hab => by
      obtain ⟨g, hg⟩ := QuotientGroup.leftRel_apply.mp hab
      refine QuotientGroup.leftRel_apply.mpr ⟨pointsMap k H (PowerSeries.mapAlgHom φ.hom) g, ?_⟩
      refine Eq.trans ?_ ((congrArg (pointsMap k H (LaurentSeries.mapCoeffAlgHom φ.hom)) hg).trans
        ((map_mul _ _ _).trans (congrArg (· * _) (map_inv _ a))))
      exact (pointsMap_comp k H _ _ g).symm.trans
        ((congrArg (fun f => pointsMap k H f g) (ofPowerSeriesAlgHom_mapAlgHom k φ).symm).trans
          (pointsMap_comp k H _ _ g)))
  map_id R := ConcreteCategory.hom_ext _ _ fun a => by
    induction a using Quotient.inductionOn' with
    | h g => exact congrArg Quotient.mk'' (by ext; rfl)
  map_comp f f' := ConcreteCategory.hom_ext _ _ fun a => by
    induction a using Quotient.inductionOn' with
    | h g => exact congrArg Quotient.mk'' (by ext; rfl)

end AlgebraicGeometry
