import Canon.DerivedGeometry.Representation.CohomologyConditions
import Canon.Lemmas.Comodule.Grothendieck
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.ComplexBridge.Localisation
import Canon.Lemmas.InfinityCat.DerivedCategory.Proofs.LocalizationValue
import Canon.Lemmas.InfinityCat.LocalizationInverse

/-!
# The derived category of representations as a derived infinity-category

Complexes of comodules are cochain complexes of comodules and so chain complexes of comodules, so
an infinity-category that is the derived category of representations is equivalent to the derived
infinity-category of the Grothendieck abelian category of comodules, with cohomology read on
presenting complexes.  Every object is presented by a complex.

## Main results

* `DerivedGeometry.IsDerivedRepresentationCategory.exists_derivedModel`;
* `DerivedGeometry.IsDerivedRepresentationCategory.exists_isPresentedBy`.
-/

universe u

open CategoryTheory SSet Simplicial InfinityCat Opposite EnrichedDGCategory

noncomputable section

namespace DerivedGeometry.IsDerivedRepresentationCategory

open ComoduleTuple CobordismGeneral.Localisation

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]
  {L : SSet.{u + 1}} {p : L ⟶ NFin.{u + 1}} {l : nerve (ComoduleTuple k H) ⟶ L}

/-- The complex of an object of the derived category of representations. -/
theorem exists_isPresentedBy (h : IsDerivedRepresentationCategory k H p l)
    (y : (underlying p : SSet.{u + 1}) _⦋0⦌) : ∃ M, IsPresentedBy p l y M := by
  obtain ⟨l₀, h₀, -⟩ := id h
  obtain ⟨G, hG, hloc⟩ := h.exists_isLocalization l₀ h₀
  obtain ⟨X, ⟨i⟩⟩ := (Localization.essSurj G
    ((HomologicalComplex.quasiIso (Comod.{u, u, u} k H) (ComplexShape.up ℤ)).inverseImage
      (toCochainFunctor k H))).mem_essImage (Truncated.HomotopyCategory.mk y)
  obtain ⟨M, rfl⟩ := exists_eq_point X
  let z := l₀.app (op ⦋0⦌) (objectVertex M)
  have hz : z.1 = l.app (op ⦋0⦌) (objectVertex M).1 :=
    congrArg (fun φ : (underlying (ComoduleTuple.proj k H) : SSet.{u + 1}) ⟶ L =>
      φ.app (op ⦋0⦌) (objectVertex M)) h₀
  have hX : G.obj (point M) = Truncated.HomotopyCategory.mk z :=
    congrArg (fun a => a.left) (hG (𝟙 (point M)))
  exact ⟨M, h, z, hz, ⟨i.symm ≪≫ eqToIso hX⟩⟩

/-- An infinity-category that is the derived category of representations is equivalent to the
derived infinity-category of comodules, cohomology being that of presenting complexes. -/
theorem exists_derivedModel (h : IsDerivedRepresentationCategory k H p l) :
    ∃ e : (underlying p : SSet.{u + 1}) ⟶ derivedInfinityCategory (Comod.{u, u, u} k H),
      IsEquivalence e ∧ ∀ y M, IsPresentedBy p l y M → ∀ i,
        Nonempty ((DerivedHo.complexOf (e.app (op ⦋0⦌) y)).homology i ≅
          M.toCochain.homology i) := by
  obtain ⟨l₀, h₀, hl⟩ := h
  have : Quasicategory (underlying p : SSet.{u + 1}) := hl.1
  have : Quasicategory (underlying (ComoduleTuple.proj k H) : SSet.{u + 1}) :=
    quasicategory_of_iso (underlyingIso k H)
  let W := HomologicalComplex.quasiIso (Comod.{u, u, u} k H) (ComplexShape.up ℤ)
  let T : MorphismProperty (Point k H) := W.inverseImage (toCochainFunctor k H)
  have hi : IsLocalizationAt (nerveEdges T) ((underlyingIso k H).hom ≫ l₀) :=
    isLocalizationAt_iso_comp (underlyingIso k H) (fun e => mem_quasiIsoEdges_iff e)
      (isLocalizationAt_mem_of_isLocalization hl)
  obtain ⟨q, hq, hqh⟩ := exists_isLocalizationAt_homology_iso.{u} (Comod.{u, u, u} k H)
  let E := ChainComplex.cochainComplexEquivalence (Comod.{u, u, u} k H)
  let e₀ : Point k H ≌ ChainComplex (Comod.{u, u, u} k H) ℤ :=
    (toCochainFunctor k H).asEquivalence.trans E.symm
  have hT : ∀ ⦃X Y : Point k H⦄ (f : X ⟶ Y), T f ↔
      HomologicalComplex.quasiIso _ (ComplexShape.down ℤ) (e₀.functor.map f) := fun X Y f => by
    change W _ ↔ QuasiIso (E.inverse.map ((toCochainFunctor k H).map f))
    rw [← quasiIso_cochainComplexEquivalence_functor_map_iff]
    exact (W.arrow_mk_iso_iff (((Functor.mapArrowFunctor _ _).mapIso E.counitIso).app
      (Arrow.mk ((toCochainFunctor k H).map f)))).symm
  have hs : ∀ ⦃X Y : ChainComplex (Comod.{u, u, u} k H) ℤ⦄ (f : X ⟶ Y),
      HomologicalComplex.quasiIso _ (ComplexShape.down ℤ) f → T (e₀.inverse.map f) :=
    fun X Y f hf => (hT _).2 (((HomologicalComplex.quasiIso _ _).arrow_mk_iso_iff
      (((Functor.mapArrowFunctor _ _).mapIso e₀.counitIso).app (Arrow.mk f))).2 hf)
  have hA := natEquiv_nerveMap_comp_of_app hi.1 e₀.unitIso.inv fun X =>
    (hT _).2 (by
      change QuasiIso _
      infer_instance)
  have hB := natEquiv_nerveMap_comp_of_app hq.1 e₀.counitIso.hom fun X => by
    change QuasiIso _
    infer_instance
  obtain ⟨e, he, heq⟩ := exists_isEquivalence_of_inverse_functors hi hq e₀.functor e₀.inverse
    (fun X Y f hf => (hT f).1 hf) hs hA hB
  refine ⟨e, he, fun y M ⟨_, z, hz, ⟨a⟩⟩ i => ?_⟩
  let X₀ : (nerve (Point k H)) _⦋0⦌ := ComposableArrows.mk₀ (point M)
  have hz' : ((underlyingIso k H).hom ≫ l₀).app (op ⦋0⦌) X₀ = z := by
    refine Subtype.ext ((congrArg (fun φ : (underlying (ComoduleTuple.proj k H) : SSet.{u + 1}) ⟶ L
      => φ.app (op ⦋0⦌) ((underlyingIso k H).hom.app (op ⦋0⦌) X₀)) h₀).trans ?_)
    exact (congrArg (l.app (op ⦋0⦌)) (nerveMap_app_mk₀ _ (point M))).trans hz.symm
  obtain ⟨b⟩ := nonempty_iso_app_of_natEquiv heq X₀
  have hb₀ : (((underlyingIso k H).hom ≫ l₀) ≫ e).app (op ⦋0⦌) X₀ = e.app (op ⦋0⦌) z :=
    congrArg (e.app (op ⦋0⦌)) hz'
  have hb₁ : (nerveMap e₀.functor ≫ q).app (op ⦋0⦌) X₀ =
      q.app (op ⦋0⦌) (ComposableArrows.mk₀ (E.inverse.obj M.toCochain)) :=
    congrArg (q.app (op ⦋0⦌)) (nerveMap_app_mk₀ _ (point M))
  obtain ⟨c⟩ := DerivedHo.nonempty_homology_iso (y := q.app (op ⦋0⦌)
    (ComposableArrows.mk₀ (E.inverse.obj M.toCochain)))
    ⟨(hoFunctor.map e).toFunctor.mapIso a ≪≫ eqToIso (congrArg hoObj hb₀).symm ≪≫ b ≪≫
      eqToIso (congrArg hoObj hb₁)⟩ (-i)
  obtain ⟨d⟩ := hqh (E.inverse.obj M.toCochain) i
  exact ⟨homologyReindexIso _ i (-i) rfl ≪≫ c ≪≫ (homologyReindexIso _ i (-i) rfl).symm ≪≫ d ≪≫
    (HomologicalComplex.homologyFunctor _ _ i).mapIso (E.counitIso.app M.toCochain)⟩

end DerivedGeometry.IsDerivedRepresentationCategory

end
