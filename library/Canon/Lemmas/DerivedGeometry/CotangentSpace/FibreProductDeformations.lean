import Canon.DerivedGeometry.PrestackFibreProduct
import Canon.Lemmas.FurtherTheory.RelativeMapping.Gluing
import Canon.Lemmas.InfinityCat.PathFibreProduct.RigidifiedFibreMap
import Canon.Lemmas.InfinityCat.PathFibreProductMapFirst
import Canon.Lemmas.InfinityCat.PathReplacementFibration
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.DeformationFibration
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.DeformationGluing
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.FibrewiseInverse
import Canon.Lemmas.LanglandsSpectral.LS.RelativeFibreEquivalence

/-!
# Deformations of a fibre product of prestacks

The deformations of a fibre product of prestacks at a point are the fibre product by paths of the
deformations of its factors.

## Main results

* `MainEquivalence.isWeakEquivalence_deformationsMap`: equivalent prestacks.
* `MainEquivalence.exists_deformations_fibreProduct`: fibre products.
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat DerivedGeometry LanglandsSpectral
open SSet (overFibreMap)
open DerivedGeometry.CotangentSpacePoint (pointVertex)
open DerivedGeometry.Prestack (fibreProduct)

noncomputable section

namespace MainEquivalence

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k} {T X U V : Prestack k}

/-- An equivalence of prestacks is one of deformations. -/
theorem isWeakEquivalence_deformationsMap {σ : X.points _⦋0⦌} {σ' : V.points _⦋0⦌}
    (f : X.obj ⟶ V.obj) (hf : ∀ s, HigherCat.IsWeakEquivalence (overFibreMap f s))
    (hσ : X.proj.app _ σ = pointVertex K) (h : f.left.app _ σ = σ')
    (M : (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1}) _⦋0⦌) :
    HigherCat.IsWeakEquivalence (overFibreMap (deformationsMap (K := K) f h) M) := by
  obtain ⟨M, rfl⟩ := ComposableArrows.mk₀_surjective M
  have hσ' := proj_app_map h hσ
  refine HigherCat.IsWeakEquivalence.of_comp_right
    (HigherCat.isWeakEquivalence_of_isIso (deformationFibreIso M hσ').hom) ?_
  refine (overFibreMap_deformationsMap_comp_iso M f h hσ hσ') ▸
    (HigherCat.isWeakEquivalence_of_isIso _).comp
      (isWeakEquivalence_relFibre_mapTo _ X.property V.property f hf _)

/-- A trivial fibration over the base is a weak equivalence on fibres. -/
theorem isWeakEquivalence_overFibreMap_of_rlp {B : SSet.{u}} {P Q : Over B} (f : P ⟶ Q)
    (hf : (MorphismProperty.monomorphisms SSet.{u}).rlp f.left) (b : B _⦋0⦌) :
    HigherCat.IsWeakEquivalence (overFibreMap f b) := by
  have h : IsPullback (overFibreMap f b) (pullback.fst P.hom (SSet.const (X := Δ[0]) b))
      (pullback.fst Q.hom (SSet.const (X := Δ[0]) b)) f.left := by
    refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback Q.hom _).flip
    rw [show overFibreMap f b ≫ pullback.snd _ _ = pullback.snd _ _ from
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _, Over.w f]
    exact (IsPullback.of_hasPullback P.hom _).flip
  exact HigherCat.isWeakEquivalence_of_rlp_monomorphisms
    (MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u}).rlp) h.flip hf)

/-- Fibrewise weak equivalences compose. -/
theorem isWeakEquivalence_overFibreMap_comp {B : SSet.{u}} {P Q R : Over B} {f : P ⟶ Q} {g : Q ⟶ R}
    {b : B _⦋0⦌} (hf : HigherCat.IsWeakEquivalence (overFibreMap f b))
    (hg : HigherCat.IsWeakEquivalence (overFibreMap g b)) :
    HigherCat.IsWeakEquivalence (overFibreMap (f ≫ g) b) :=
  (pathFibreProduct.overFibreMap_comp_eq f g (s := b)).symm ▸ hf.comp hg

/-- The identity is a weak equivalence on fibres. -/
theorem isWeakEquivalence_overFibreMap_id {B : SSet.{u}} (P : Over B) (b : B _⦋0⦌) :
    HigherCat.IsWeakEquivalence (overFibreMap (𝟙 P) b) := by
  have : IsIso (𝟙 P : P ⟶ P).left := inferInstanceAs (IsIso (𝟙 P.left))
  exact HigherCat.isWeakEquivalence_of_isIso _

/-- The inclusion of the constant paths in the path replacement is a weak equivalence on fibres. -/
theorem isWeakEquivalence_overFibreMap_constantPaths {B : SSet.{u}} {U V : Over B} (g : U ⟶ V)
    (hV : SSet.leftFibrations V.hom) (w : g ≫ 𝟙 V = 𝟙 U ≫ g) (b : B _⦋0⦌) :
    HigherCat.IsWeakEquivalence (overFibreMap (pathFibreProduct.lift g (𝟙 U) w) b) := by
  refine HigherCat.IsWeakEquivalence.of_comp_right (isWeakEquivalence_overFibreMap_of_rlp _
    (pathFibreProduct.trivialFibrations_snd_id g hV) b) ?_
  rw [← pathFibreProduct.overFibreMap_comp_eq, show pathFibreProduct.lift g (𝟙 U) w ≫
    pathFibreProduct.snd (𝟙 V) g = 𝟙 U from
      Over.OverMorphism.ext (pathFibreProduct.lift_projections _ _ w).2.1]
  exact isWeakEquivalence_overFibreMap_id U b

/-- A strict cone and the path replacement. -/
theorem lift_mapFirst {B : SSet.{u}} {T X U V : Over B} {f : X ⟶ V} {g : U ⟶ V} (a : T ⟶ X)
    (b : T ⟶ U) (w : a ≫ f = b ≫ g) (w' : g ≫ 𝟙 V = 𝟙 U ≫ g) :
    pathFibreProduct.lift a b w ≫ pathFibreProduct.mapFirst f g =
      b ≫ pathFibreProduct.lift g (𝟙 U) w' := by
  obtain ⟨h₁, h₂, h₃⟩ := pathFibreProduct.lift_projections a b w
  obtain ⟨k₁, k₂, k₃⟩ := pathFibreProduct.lift_projections g (𝟙 U) w'
  refine Over.OverMorphism.ext (pathFibreProduct.hom_ext ?_ ?_ ?_)
  · rw [Over.comp_left, Over.comp_left, Category.assoc, Category.assoc, k₁, ← Over.comp_left,
      pathFibreProduct.mapFirst_fst, Over.comp_left, reassoc_of% h₁, ← Over.comp_left, w,
      Over.comp_left]
  · rw [Over.comp_left, Over.comp_left, Category.assoc, Category.assoc, k₂, ← Over.comp_left,
      pathFibreProduct.mapFirst_snd, h₂, Over.id_left, Category.comp_id]
  · rw [Over.comp_left, Over.comp_left, MonoidalCategory.comp_whiskerRight_assoc,
      MonoidalCategory.comp_whiskerRight_assoc, pathFibreProduct.mapFirst_homotopy, h₃, k₃,
      CartesianMonoidalCategory.whiskerRight_fst_assoc, ← Over.comp_left, w]
    simp

variable {f : X ⟶ V} {g : U ⟶ V} (a : T.obj ⟶ X.obj) (b : T.obj ⟶ U.obj)
  (w : a ≫ f.hom = b ≫ g.hom) {τ : T.points _⦋0⦌} (hτ : T.proj.app _ τ = pointVertex K)
  {x : X.points _⦋0⦌} {y : U.points _⦋0⦌} {v : V.points _⦋0⦌} (hx : a.left.app _ τ = x)
  (hy : b.left.app _ τ = y) (hf : f.hom.left.app _ x = v) (hg : g.hom.left.app _ y = v)

include hτ hx hy in
/-- **Deformations of a fibre product.** The deformations of `X ×_V U` at the point given by a
commutative square are those of `U` and of `X` with a path between them in those of `V`. -/
theorem exists_deformations_fibreProduct :
    ∃ e : deformationsOver K (fibreProduct f g)
        ((pathFibreProduct.lift a b w).left.app _ τ) ⟶
        pathFibreProduct (deformationsMap (K := K) g.hom hg) (deformationsMap f.hom hf),
      ∀ s, HigherCat.IsWeakEquivalence (overFibreMap e s) := by
  let P : Prestack k := fibreProduct (𝟙 V) g
  let d := pathFibreProduct.lift a b w
  let p : P.obj ⟶ V.obj := pathFibreProduct.fst (𝟙 V.obj) g.hom
  let m : (fibreProduct f g).obj ⟶ P.obj := pathFibreProduct.mapFirst f.hom g.hom
  have wc : g.hom ≫ 𝟙 V.obj = 𝟙 U.obj ≫ g.hom :=
    (Category.comp_id _).trans (Category.id_comp _).symm
  let c : U.obj ⟶ P.obj := pathFibreProduct.lift g.hom (𝟙 U.obj) wc
  have lc := pathFibreProduct.lift_projections g.hom (𝟙 U.obj) wc
  have ld := pathFibreProduct.lift_projections a b w
  have hcp : c ≫ p = g.hom := Over.OverMorphism.ext lc.1
  have hdm : d ≫ m = b ≫ c := lift_mapFirst a b w wc
  have hc := isWeakEquivalence_overFibreMap_constantPaths g.hom V.property wc
  have hσ : (fibreProduct f g).proj.app _ (d.left.app _ τ) = pointVertex K :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w d) (op ⦋0⦌)) τ).trans hτ
  have hmc : m.left.app _ (d.left.app _ τ) = c.left.app _ y := by
    rw [← hy]
    exact congrArg (fun r : T.obj ⟶ P.obj => r.left.app _ τ) hdm
  have hpc : p.left.app _ (c.left.app _ y) = v :=
    (congrArg (fun r : U.obj ⟶ V.obj => r.left.app _ y) hcp).trans hg
  have hfx : (pathFibreProduct.fst f.hom g.hom).left.app _ (d.left.app _ τ) = x :=
    (congrArg (fun r => r.app _ τ) ld.1).trans hx
  have h := isWeakEquivalence_overFibreMap_deformationsGluing (K := K) (Y := fibreProduct f g)
    (a := m) (c := pathFibreProduct.fst f.hom g.hom) (f := p) (g := f.hom)
    (pathFibreProduct.mapFirst_fst f.hom g.hom)
    (fun s => pathFibreProduct.isWeakEquivalence_fibre_lift_mapFirst f.hom g.hom U.property
      V.property s) hmc hfx hpc hf hσ
  have hx' : X.proj.app _ x = pointVertex K := proj_app_map hx hτ
  have hy' : U.proj.app _ y = pointVertex K := proj_app_map hy hτ
  have hv' : V.proj.app _ v = pointVertex K := proj_app_map hf hx'
  have hP : P.proj.app _ (c.left.app _ y) = pointVertex K := proj_app_map rfl hy'
  have lX := leftFibrations_deformationsOver hx'
  have lU := leftFibrations_deformationsOver hy'
  have lV := leftFibrations_deformationsOver hv'
  have lP := leftFibrations_deformationsOver hP
  have hcomp : deformationsMap (K := K) g.hom hg ≫ 𝟙 _ =
      deformationsMap (K := K) (Y := U) (Y' := P) c rfl ≫ deformationsMap p hpc := by
    rw [Category.comp_id, deformationsMap_comp]
    congr 1
    exact hcp.symm
  have hid : deformationsMap (K := K) f.hom hf ≫ 𝟙 _ = 𝟙 _ ≫ deformationsMap (K := K) f.hom hf :=
    (Category.comp_id _).trans (Category.id_comp _).symm
  obtain ⟨r, hr⟩ := exists_fibrewiseInverse (pathFibreProduct.leftFibrations_hom _ _ lU lX lV)
    (pathFibreProduct.leftFibrations_hom _ _ lP lX lV)
    (pathFibreProduct.mapTerms _ (𝟙 _) (𝟙 _) hcomp hid) fun s =>
      FurtherTheory.RelativeMapping.isWeakEquivalence_mapTerms lU lX lV lP lX lV _ _ _ hcomp hid s
        (isWeakEquivalence_deformationsMap c hc hy' rfl s) (isWeakEquivalence_overFibreMap_id _ s)
        (isWeakEquivalence_overFibreMap_id _ s)
  refine ⟨pathFibreProduct.lift (deformationsMap (K := K) m hmc)
    (deformationsMap (pathFibreProduct.fst f.hom g.hom) hfx)
    (deformationsMap_square (pathFibreProduct.mapFirst_fst f.hom g.hom) hmc hfx hpc hf) ≫ r,
    fun s => ?_⟩
  obtain ⟨M, rfl⟩ := ComposableArrows.mk₀_surjective s
  exact isWeakEquivalence_overFibreMap_comp (h M) (hr _)

end MainEquivalence
end
