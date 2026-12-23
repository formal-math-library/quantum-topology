/-
`SL₂` is simply connected over every field.
-/
import Canon.Lemmas.AlgebraicGroup.SL2SimplyConnected
import Canon.Lemmas.ComplementaryLemmas.Shimura.GeometricallyConnected
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-!
# Simply connected groups and extensions of the base field

Smooth groups, connected groups and central isogenies stay so after an algebraic extension of the
base field, and a homomorphism that becomes an isomorphism over an extension is one. So a group that
is simply connected over the algebraic closure has no central cover over the base field either.

* `ComplementaryLemmas.FieldExtension.isSmooth_restrictBase`, `isConnected_restrictBase`,
  `isCentralIsogeny_whiskerLeft`: the three properties after an algebraic extension.
* `ComplementaryLemmas.FieldExtension.isIso_of_isIso_whiskerLeft`: isomorphisms descend.
* `ComplementaryLemmas.FieldExtension.isSimplyConnected_sl2`: `SL₂` is simply connected over every field.
-/

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AffineGroupScheme
  AlgebraicGeometry.FunctorOfPoints TensorProduct

noncomputable section

namespace ComplementaryLemmas.FieldExtension

variable {K : Type u} [Field K] (L : Type u) [Field L] [Algebra K L]
  {G H : CommAlgCat.{u} K ⥤ GrpCat.{u}} [(G ⋙ forget GrpCat).IsCorepresentable]
  [(H ⋙ forget GrpCat).IsCorepresentable]

/-- The ring of functions of a group after a field extension. -/
def functionsEquiv (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) [(G ⋙ forget GrpCat).IsCorepresentable] :
    L ⊗[K] ringOfFunctions (C := CommAlgCat.{u} K) (G ⋙ forget GrpCat) ≃ₐ[L]
      ringOfFunctions (C := CommAlgCat.{u} L) (restrictBase L G ⋙ forget GrpCat) :=
  CommAlgCat.algEquivOfIso
    (CommAlgCat.corepresentableByBaseChange K L (G ⋙ forget GrpCat).corepresentableBy).isoCoreprX

/-- A smooth group stays smooth after an algebraic extension of the base field. -/
theorem isSmooth_restrictBase [Algebra.IsAlgebraic K L] (hG : IsSmooth G) :
    IsSmooth (restrictBase L G) := by
  have h1 : Algebra.FiniteType K (ringOfFunctions (C := CommAlgCat.{u} K) (G ⋙ forget GrpCat)) :=
    hG.1
  have h2 : Algebra.IsGeometricallyReduced K
    (ringOfFunctions (C := CommAlgCat.{u} K) (G ⋙ forget GrpCat)) := hG.2
  refine ⟨Algebra.FiniteType.equiv inferInstance (functionsEquiv L G), ?_⟩
  have : Algebra.IsGeometricallyReduced L
      (L ⊗[K] ringOfFunctions (C := CommAlgCat.{u} K) (G ⋙ forget GrpCat)) := by
    rw [Algebra.isGeometricallyReduced_field_iff]
    have : Algebra.IsAlgebraic K (AlgebraicClosure L) := Algebra.IsAlgebraic.trans K L _
    exact isReduced_of_injective _
      (Algebra.TensorProduct.cancelBaseChange K L L (AlgebraicClosure L) _).injective
  exact Algebra.IsGeometricallyReduced.of_injective (functionsEquiv L G).symm.toAlgHom
    (functionsEquiv L G).symm.injective

/-- A connected group stays connected after an algebraic extension of the base field. -/
theorem isConnected_restrictBase [Algebra.IsAlgebraic K L]
    (hG : AffineGroupScheme.IsConnected G) : AffineGroupScheme.IsConnected (restrictBase L G) := by
  have : ConnectedSpace (PrimeSpectrum
    (ringOfFunctions (C := CommAlgCat.{u} K) (G ⋙ forget GrpCat))) := hG
  have := GeometricallyConnected.connectedSpace_tensorProduct (L := L)
    ((G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm (1 : G.obj (.of K K))).hom
  let e := PrimeSpectrum.homeomorphOfRingEquiv (functionsEquiv L G).toRingEquiv
  exact e.surjective.connectedSpace e.continuous

/-- A homomorphism of affine group schemes that becomes an isomorphism over an extension of the
base field is an isomorphism. -/
theorem isIso_of_isIso_whiskerLeft (φ : H ⟶ G)
    (h : IsIso (Functor.whiskerLeft (CommAlgCat.restrictScalarsAlgebraMap K L) φ)) : IsIso φ := by
  let eG := (G ⋙ forget GrpCat).corepresentableBy
  let eH := (H ⋙ forget GrpCat).corepresentableBy
  let A := ringOfFunctions (C := CommAlgCat.{u} K) (G ⋙ forget GrpCat)
  let B := ringOfFunctions (C := CommAlgCat.{u} K) (H ⋙ forget GrpCat)
  let c : A ⟶ B := eG.homEquiv.symm ((φ.app B).hom (eH.homEquiv (𝟙 B)))
  have hc : ∀ {R : CommAlgCat.{u} K} (f : B ⟶ R),
      (φ.app R).hom (eH.homEquiv f) = eG.homEquiv (c ≫ f) := fun {R} f => by
    rw [eG.homEquiv_comp, Equiv.apply_symm_apply]
    refine Eq.trans ?_ (congrArg (fun ψ => ψ.hom (eH.homEquiv (𝟙 B))) (φ.naturality f))
    refine congrArg (φ.app R).hom ?_
    exact (congrArg eH.homEquiv (Category.id_comp f).symm).trans (eH.homEquiv_comp f (𝟙 B))
  let c' : CommAlgCat.of L (L ⊗[K] A) ⟶ CommAlgCat.of L (L ⊗[K] B) :=
    CommAlgCat.ofHom (Algebra.TensorProduct.map (AlgHom.id L L) c.hom)
  have hc' : IsIso c' := by
    rw [isIso_iff_coyoneda_map_bijective]
    intro T
    let eG' := CommAlgCat.corepresentableByBaseChange K L eG
    let eH' := CommAlgCat.corepresentableByBaseChange K L eH
    have hcomp : ∀ x : CommAlgCat.of L (L ⊗[K] B) ⟶ T, eG'.homEquiv (c' ≫ x) =
        ((Functor.whiskerLeft (CommAlgCat.restrictScalarsAlgebraMap K L) φ).app T).hom
          (eH'.homEquiv x) := fun x => by
      refine Eq.trans ?_ (hc _).symm
      refine congrArg eG.homEquiv (CommAlgCat.hom_ext (AlgHom.ext fun a => ?_))
      refine congrArg x.hom ?_
      change Algebra.TensorProduct.map (AlgHom.id L L) c.hom (1 ⊗ₜ a) = 1 ⊗ₜ c.hom a
      rw [Algebra.TensorProduct.map_tmul, map_one]
    have hbij : Function.Bijective
        ((Functor.whiskerLeft (CommAlgCat.restrictScalarsAlgebraMap K L) φ).app T).hom :=
      ConcreteCategory.bijective_of_isIso
        ((Functor.whiskerLeft (CommAlgCat.restrictScalarsAlgebraMap K L) φ).app T)
    have h2 : (fun x : CommAlgCat.of L (L ⊗[K] B) ⟶ T => c' ≫ x) = eG'.homEquiv.symm ∘
        ((Functor.whiskerLeft (CommAlgCat.restrictScalarsAlgebraMap K L) φ).app T).hom ∘
          eH'.homEquiv := funext fun x => by
      rw [Function.comp_apply, Function.comp_apply, ← hcomp, Equiv.symm_apply_apply]
    rw [h2]
    exact eG'.homEquiv.symm.bijective.comp (hbij.comp eH'.homEquiv.bijective)
  have hbij : Function.Bijective c.hom.toLinearMap :=
    (Module.FaithfullyFlat.lTensor_bijective_iff_bijective K L c.hom.toLinearMap).1
      (ConcreteCategory.bijective_of_isIso c')
  have hc'' : IsIso c := (ConcreteCategory.isIso_iff_bijective c).2 hbij
  have : ∀ R, IsIso (φ.app R) := fun R => by
    have h2 : ((φ.app R).hom : H.obj R → G.obj R) = eG.homEquiv ∘ (c ≫ ·) ∘ eH.homEquiv.symm :=
      funext fun y => by
        obtain ⟨f, rfl⟩ := eH.homEquiv.surjective y
        rw [hc, Function.comp_apply, Function.comp_apply, Equiv.symm_apply_apply]
    have : IsIso ((forget GrpCat).map (φ.app R)) := (isIso_iff_bijective _).mpr (by
      change Function.Bijective ((φ.app R).hom : H.obj R → G.obj R)
      rw [h2]
      exact eG.homEquiv.bijective.comp
        (((isIso_iff_coyoneda_map_bijective c).1 hc'' R).comp eH.homEquiv.symm.bijective))
    exact isIso_of_reflects_iso _ (forget GrpCat)
  exact NatIso.isIso_of_isIso_app φ

variable (K) in
/-- An algebraic closure of an algebraic extension of `K` is the algebraic closure of `K`. -/
def closureIso [Algebra.IsAlgebraic K L] (Ω : Type u) [Field Ω] [Algebra L Ω] [IsAlgClosure L Ω] :
    CommAlgCat.of K (AlgebraicClosure K) ≅
      (CommAlgCat.restrictScalarsAlgebraMap K L).obj (.of L Ω) :=
  let _ : Algebra K Ω := Algebra.compHom _ (algebraMap K L)
  have : IsScalarTower K L Ω := .of_algebraMap_eq' rfl
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed L
  have : Algebra.IsAlgebraic L Ω := IsAlgClosure.isAlgebraic
  have : IsAlgClosure K Ω := ⟨inferInstance, Algebra.IsAlgebraic.trans K L Ω⟩
  CommAlgCat.isoMk (IsAlgClosure.equiv K (AlgebraicClosure K) Ω)

omit [(G ⋙ forget GrpCat).IsCorepresentable] [(H ⋙ forget GrpCat).IsCorepresentable] in
/-- A central isogeny stays one after an algebraic extension of the base field. -/
theorem isCentralIsogeny_whiskerLeft [Algebra.IsAlgebraic K L] {φ : H ⟶ G}
    (h : IsCentralIsogeny φ) :
    IsCentralIsogeny (G' := restrictBase L H) (G := restrictBase L G)
      (Functor.whiskerLeft (CommAlgCat.restrictScalarsAlgebraMap K L) φ) := by
  let L' := (CommAlgCat.restrictScalarsAlgebraMap K L).obj (.of L (AlgebraicClosure L))
  let e := closureIso K L (AlgebraicClosure L)
  have hnat : ∀ x, (φ.app L').hom ((H.map e.hom).hom x) = (G.map e.hom).hom ((φ.app _).hom x) :=
    fun x => congrArg (fun ψ => ψ.hom x) (φ.naturality e.hom)
  have hH : Function.Bijective (H.map e.hom).hom :=
    ConcreteCategory.bijective_of_isIso (H.map e.hom)
  have hG : Function.Bijective (G.map e.hom).hom :=
    ConcreteCategory.bijective_of_isIso (G.map e.hom)
  refine ⟨fun g => ?_, ?_, fun R x hx => ⟨trivial, fun S f y _ => ?_⟩⟩
  · obtain ⟨g, rfl⟩ := hG.2 g
    obtain ⟨x, rfl⟩ := h.1 g
    exact ⟨_, hnat x⟩
  · have := h.2.1
    refine Finite.of_surjective (fun x : (φ.app (.of K (AlgebraicClosure K))).hom.ker =>
      (⟨(H.map e.hom).hom x.1, (hnat _).trans ((congrArg _ x.2).trans (map_one _))⟩ :
        (φ.app L').hom.ker)) ?_
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := hH.2 y
    exact ⟨⟨x, hG.1 ((hnat x).symm.trans (hy.trans (map_one _).symm))⟩, rfl⟩
  · exact (h.2.2 _ hx).2 _ ((CommAlgCat.restrictScalarsAlgebraMap K L).map f) y trivial

variable (K) in
/-- `SL₂` is simply connected over every field. -/
theorem isSimplyConnected_sl2 : AlgebraicGroup.IsSimplyConnected (AlgebraicGroup.SL2.functor K) :=
  ⟨⟨AlgebraicGroup.SL2.isSmooth_functor K, AlgebraicGroup.SL2.range_eq_bot_of_isSolvable K⟩,
    AlgebraicGroup.SL2.isConnected_functor K, fun _ _ φ hs hc hφ =>
      isIso_of_isIso_whiskerLeft (AlgebraicClosure K) φ
        (AlgebraicGroup.SL2.isIso_of_isCentralIsogeny
          (isCentralIsogeny_whiskerLeft (AlgebraicClosure K) hφ)
          (isSmooth_restrictBase (AlgebraicClosure K) hs)
          (isConnected_restrictBase (AlgebraicClosure K) hc))⟩

end ComplementaryLemmas.FieldExtension
