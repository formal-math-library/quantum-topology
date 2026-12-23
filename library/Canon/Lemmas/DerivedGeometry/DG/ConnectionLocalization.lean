import Canon.Lemmas.CategoryTheory.FiberedCategory.LiftHoms
import Canon.Lemmas.DerivedGeometry.DG.ConnectionQuasiIsos
import Canon.Lemmas.InfinityCat.CodiscreteNerveProduct
import Canon.Lemmas.InfinityCat.NerveClassClosure
import Canon.Lemmas.InfinityCat.RelativeLocalization.Opfibration

/-!
# The vertical quasi-isomorphisms of tuples of connections

The quasi-isomorphisms of tuples over identities of pointed finite sets are kept by transport along
the opfibration of the tuples, and inverting them inverts all quasi-isomorphisms.

## Main results

* `DerivedGeometry.ConnectionTuples.isStableVertical_liftedQuasiIsos`.
* `DerivedGeometry.ConnectionTuples.isInvertibleEdge_of_vertical`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat InfinityCat.RelativeLocalization

namespace DerivedGeometry.ConnectionTuples

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} (δ : DGDerivation R)

/-- The vertical quasi-isomorphisms, among lifted morphisms. -/
def liftedQuasiIsos : MorphismProperty (ULiftHom.{u + 1} (ConnectionTuples δ)) := fun _ _ f =>
  verticalQuasiIsos δ (ULiftHom.down.map f)

/-- The vertical quasi-isomorphisms are stable. -/
theorem isStableVertical_liftedQuasiIsos :
    IsStableVertical ((positions δ).liftHoms : ULiftHom.{u + 1} (ConnectionTuples δ) ⥤
      ULiftHom.{u + 1} FinPtd.{u + 1}) (liftedQuasiIsos δ) where
  vertical a b f hf := (Functor.isHomLift_liftHoms_iff (positions δ) _ f).2 hf.1
  iso a b f hf hlift := by
    refine ⟨(Functor.isHomLift_liftHoms_iff (positions δ) _ f).1 hlift, ?_⟩
    exact isQuasiIso_of_isIso _
  comp a b d f g hf hg := by
    have h₁ := hf.1
    have h₂ := hg.1
    refine ⟨?_, isQuasiIso_comp hf.2 hg.2⟩
    have hb : (positions δ).obj (ULiftHom.down.obj b) = (positions δ).obj (ULiftHom.down.obj a) :=
      IsHomLift.codomain_eq (positions δ) (𝟙 ((positions δ).obj (ULiftHom.down.obj a)))
        (ULiftHom.down.map f)
    have : (positions δ).IsHomLift (𝟙 ((positions δ).obj (ULiftHom.down.obj a)))
        (ULiftHom.down.map g) := hb ▸ h₂
    rw [Functor.map_comp]
    infer_instance
  transport a a' b b' i j f φ φ' w w' hφ hφ' hw' hcomm hw := by
    have hφ₀ := Functor.isStronglyCocartesian_of_liftHoms (positions δ) f φ hφ
    have hφ'₀ := Functor.isStronglyCocartesian_of_liftHoms (positions δ) f φ' hφ'
    have hw'₀ := (Functor.isHomLift_liftHoms_iff (positions δ) _ w').1 hw'
    have ha : (positions δ).obj (ULiftHom.down.obj a) = ULiftHom.down.obj i :=
      have := hφ₀.toIsHomLift
      IsHomLift.domain_eq (positions δ) (ULiftHom.down.map f) (ULiftHom.down.map φ)
    have ha' : (positions δ).obj (ULiftHom.down.obj a') = ULiftHom.down.obj j :=
      have := hφ₀.toIsHomLift
      IsHomLift.codomain_eq (positions δ) (ULiftHom.down.map f) (ULiftHom.down.map φ)
    have hcomm' : ULiftHom.down.map φ ≫ ULiftHom.down.map w' =
        ULiftHom.down.map w ≫ ULiftHom.down.map φ' := congrArg ULift.down hcomm
    refine ⟨?_, isQuasiIso_of_transport (ULiftHom.down.map f) _ _ _ _ hφ₀ hφ'₀ hw'₀ hcomm'
      (ha ▸ hw.1) hw.2⟩
    exact ha'.symm ▸ hw'₀

/-- Every map out of the nerve of the tuples that inverts the vertical quasi-isomorphisms inverts
all quasi-isomorphisms. -/
theorem isInvertibleEdge_of_vertical {E : SSet.{u + 1}} [Quasicategory E]
    (G : nerve (ConnectionTuples δ) ⟶ E)
    (hG : ∀ {X Y : ConnectionTuples δ} (f : X ⟶ Y), verticalQuasiIsos δ f →
      E.IsInvertibleEdge (G.app _ (ComposableArrows.mk₁ f)))
    {X Y : ConnectionTuples δ} (f : X ⟶ Y) (hf : ModuleTuple.IsQuasiIso f.1.1) :
    E.IsInvertibleEdge (G.app _ (ComposableArrows.mk₁ f)) := by
  let α : X.index ⟶ FinPtd.of.{u} Y.index.card := f.1.1.indexHom
  have hα : IsIso α := hf.1
  let α' : (positions δ).obj X ⟶ FinPtd.of.{u + 1} Y.index.card := α
  have hα' : IsIso α' := ⟨(inv α : FinPtd.of.{u} Y.index.card ⟶ X.index),
    IsIso.hom_inv_id α, IsIso.inv_hom_id α⟩
  have hc := isStronglyCocartesian_toTensor X α
  let φ := toTensor X α
  have hφiso : IsIso φ := by
    have : (positions δ).IsStronglyCocartesian α' φ := hc
    exact Functor.IsStronglyCocartesian.isIso_of_base_isIso (positions δ) α' φ
  have hiso : ∀ {U V : ConnectionTuples δ} (e : U ⟶ V) [IsIso e],
      E.IsInvertibleEdge (G.app _ (ComposableArrows.mk₁ e)) := by
    intro U V e he
    exact InfinityCat.LocalizationExistence.isInvertibleEdge_app G (isInvertibleEdge_nerve_mk₁ e)
  obtain ⟨w, ⟨hwI, hw⟩, -⟩ := existsUnique_toTensor_comp X α (Z := Y)
    (show FinPtd.of.{u} Y.index.card ⟶ Y.index from 𝟙 Y.index) f (Category.comp_id α).symm
  have hwv : (positions δ).IsHomLift (𝟙 ((positions δ).obj (tensorTuple X α))) w := by
    rw [show 𝟙 ((positions δ).obj (tensorTuple X α)) = (positions δ).map w from hwI.symm]
    exact IsHomLift.map (positions δ) w
  have hwq : ModuleTuple.IsQuasiIso w.1.1 := by
    rw [show w = inv φ ≫ f by rw [← hw, IsIso.inv_hom_id_assoc]]
    exact isQuasiIso_comp (isQuasiIso_of_isIso _) hf
  exact hw ▸ isInvertibleEdge_app_comp G (hiso φ) (hG w ⟨hwv, hwq⟩)

end DerivedGeometry.ConnectionTuples
