import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.Comparison.CoreIdentification
import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.FullyDualizable.Membership
import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.Model.Setting
import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.Rectification.SpecialObjects
import Canon.CobordismLurie.DualizablePart.Proofs.AnyDimension

/-!
# The universal part with duals in a model of (∞,n)-categories

In every model, in any dimension, a symmetric monoidal (∞,n)-category `D` has a universal part with
duals: a symmetric monoidal functor to `D` from a category with duals, through which all such
functors factor, uniquely up to homotopy. Its objects are the fully dualizable objects of `D`.

The symmetric monoidal object `D` is rectified by a symmetric monoidal complete `n`-fold Segal
space, whose universal part with duals is known. Its universal property is a weak equivalence of
spaces of symmetric monoidal functors, whose path components are the morphisms in the homotopy
category of diagrams in the model.

## Main results

* `HigherCat.SymmMonoidalObject.exists_universalPart_of_isModel`: the universal part exists.
* `HigherCat.SymmMonoidalObject.mem_fullyDualizableSpace_iff_of_factor`: the fully dualizable
  objects are the essential image of every universal part.
-/

universe v u w

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.SymmMonoidalObject HigherCat.InftyNCat
open CobordismGeneral.Localisation SSet.Truncated

namespace CobordismGeneral.Models

variable {n : ℕ}

/-- A natural transformation that induces a weak equivalence on spaces of symmetric monoidal
functors out of `A` induces a bijection on morphisms out of `A` in every localisation at the
levelwise weak equivalences. -/
theorem bijective_comp_map_of_isWeakEquivalence {H : Type w} [Category.{v} H]
    (G : (SegalGamma ⥤ InftyNCat.{u} n) ⥤ H)
    [G.IsLocalization ((levelwiseWeakEquivalences.{u} n).functorCategory SegalGamma)]
    {A E D : SegalGamma ⥤ InftyNCat.{u} n} (g : E ⟶ D)
    (h : IsWeakEquivalence ((CobordismLurie.funPostcomp (A ⋙ ObjectProperty.ι _)
      (Functor.whiskerRight g (ObjectProperty.ι _))).app (op fun _ => ⦋0⦌))) :
    Function.Bijective fun f : G.obj A ⟶ G.obj E => f ≫ G.map g := by
  let U := indexFunctor (segalValue n) SegalGamma
  have hU : IsKanSaturated U := (isKanSaturated_inftyNCat n).index
  have e : diagramEquivalences U =
      (levelwiseWeakEquivalences.{u} n).functorCategory SegalGamma := by
    rw [diagramEquivalences_index, diagramEquivalences_inftyNCat]
  have : G.IsLocalization (diagramEquivalences U) := e.symm ▸ inferInstance
  let W := diagramEquivalences U
  have hpost : IsWeakEquivalence (coherentNat.postcomp (U.obj A) (U.map g)) := by
    have hsq : (coreIso A E).inv ≫ (CobordismLurie.funPostcomp (A ⋙ ObjectProperty.ι _)
        (Functor.whiskerRight g (ObjectProperty.ι _))).app (op fun _ => ⦋0⦌) ≫
          (coreIso A D).hom = coherentNat.postcomp (U.obj A) (U.map g) := by
      rw [Iso.inv_comp_eq]
      exact (coherentNat.precomp_postcomp (pointCellIso (A ⋙ ObjectProperty.ι _)).hom
        (U.map g)).symm
    rw [← hsq]
    exact (@isWeakEquivalence_of_isIso _ _ _ (coreIso A E).isIso_inv).comp
      (h.comp (@isWeakEquivalence_of_isIso _ _ _ (coreIso A D).isIso_hom))
  have hb : Function.Bijective fun f : W.Q.obj A ⟶ W.Q.obj E => f ≫ W.Q.map g := by
    have hcoh : homEquivCoherent hU A D ∘ (fun f => f ≫ W.Q.map g) =
        SSet.mapπ₀ (coherentNat.postcomp (U.obj A) (U.map g)) ∘ homEquivCoherent hU A E :=
      funext fun f => homEquivCoherent_comp_map hU f g
    rw [← Function.Bijective.of_comp_iff' (homEquivCoherent hU A D).bijective, hcoh]
    exact hpost.bijective_mapπ₀.comp (homEquivCoherent hU A E).bijective
  let φ := Localization.homEquiv W W.Q G (X := A) (Y := E)
  let φ' := Localization.homEquiv W W.Q G (X := A) (Y := D)
  have hcomm : (fun f : G.obj A ⟶ G.obj E => f ≫ G.map g) ∘ φ =
      φ' ∘ fun f => f ≫ W.Q.map g := by
    funext f
    simp [φ, φ', Localization.homEquiv_comp, Localization.homEquiv_map]
  rw [← Function.Bijective.of_comp_iff _ φ.bijective, hcomm]
  exact φ'.bijective.comp hb

/-- The universal part with duals of a symmetric monoidal complete `n`-fold Segal space, which
contains the fully dualizable objects. -/
theorem exists_part_with_duals (D : SegalGamma ⥤ InftyNCat.{u} n)
    (hD : IsSymmetricMonoidalComplete (D ⋙ ObjectProperty.ι _)) :
    ∃ (E : SegalGamma ⥤ InftyNCat.{u} n) (g : E ⟶ D),
      IsSymmetricMonoidalComplete (E ⋙ ObjectProperty.ι _) ∧ HasDuals (E ⋙ ObjectProperty.ι _) ∧
      (∀ A : SegalGamma ⥤ InftyNCat.{u} n,
        IsSymmetricMonoidalComplete (A ⋙ ObjectProperty.ι _) → HasDuals (A ⋙ ObjectProperty.ι _) →
          IsWeakEquivalence ((CobordismLurie.funPostcomp (A ⋙ ObjectProperty.ι _)
            (Functor.whiskerRight g (ObjectProperty.ι _))).app (op fun _ => ⦋0⦌))) ∧
      ∀ x : (D.obj (1 : ℕ)).obj.Obj, IsFullyDualizable (D ⋙ ObjectProperty.ι _) x →
        ∃ e : (E.obj (1 : ℕ)).obj.Obj,
          ((g.app (1 : ℕ)).hom.app (op (zeroIndex n))).app (op ⦋0⦌) e = x := by
  obtain ⟨E, i, hE, hd, h, hx⟩ := CobordismLurie.DualizablePart.exists_universalPart hD
  exact ⟨ObjectProperty.lift _ E hE.2,
    { app := fun m => ObjectProperty.homMk (i.app m)
      naturality := fun _ _ f => ObjectProperty.hom_ext _ (i.naturality f) }, hE, hd,
    fun A hA hAd => h _ hA hAd, hx⟩

/-- A morphism of diagrams in a model sends arrows that pick objects to arrows that pick
objects. -/
theorem exists_pickClass_comp_eq {C : SSet.{u + 1}} (L : nerve (InftyNCat.{u} n) ⟶ C)
    [(diagramFunctor SegalGamma L).IsLocalization
      ((levelwiseWeakEquivalences.{u} n).functorCategory SegalGamma)]
    {A E : SegalGamma ⥤ InftyNCat.{u} n}
    (m : (diagramFunctor SegalGamma L).obj A ⟶ (diagramFunctor SegalGamma L).obj E)
    (a : (A.obj (1 : ℕ)).obj.Obj) :
    ∃ x : (E.obj (1 : ℕ)).obj.Obj,
      pickClass L A (pick a) ≫ (valueFunctor C).map m = pickClass L E (pick x) := by
  have hW := Localization.inverts (diagramFunctor SegalGamma L)
    ((levelwiseWeakEquivalences.{u} n).functorCategory SegalGamma)
  obtain ⟨R, f, s, hs, hfs⟩ := exists_fraction_gamma (diagramFunctor SegalGamma L) m
  obtain ⟨c, hc⟩ := (IsWeakEquivalence.bijective_mapπ₀ (hs (1 : ℕ) (zeroIndex n))).2
    (SSet.π₀.mk (((f.app (1 : ℕ)).hom.app (op (zeroIndex n))).app (op ⦋0⦌) a))
  obtain ⟨x, rfl⟩ := c.mk_surjective
  have hQ : (levelwiseWeakEquivalences.{u} n).Q.map (pick a ≫ f.app (1 : ℕ)) =
      (levelwiseWeakEquivalences.{u} n).Q.map (pick x ≫ s.app (1 : ℕ)) := by
    rw [pick_comp_eq, pick_comp_eq, Q_map_eq_iff_π₀_of_point, pointValue_pick_eq,
      pointValue_pick_eq]
    exact hc.symm
  have : IsIso ((diagramFunctor SegalGamma L).map s) := hW s hs
  refine ⟨x, (cancel_mono ((valueFunctor C).map ((diagramFunctor SegalGamma L).map s))).1
    ((Category.assoc _ _ _).trans ?_)⟩
  refine (congrArg (pickClass L A (pick a) ≫ ·)
    (((valueFunctor C).map_comp _ _).symm.trans (congrArg (valueFunctor C).map hfs))).trans ?_
  exact (homMk_pickEdge_comp L f _).trans ((homMk_pickEdge_eq L hW _ hQ).trans
    (homMk_pickEdge_comp L s _).symm)

end CobordismGeneral.Models

open CobordismGeneral.Models

namespace HigherCat.SymmMonoidalObject

variable {n : ℕ} {C : SSet.{u + 1}} {L : nerve (InftyNCat.{u} n) ⟶ C}

/-- The fully dualizable objects of `D` are the essential image of every symmetric monoidal
functor `i` to `D` from a category `E` with duals through which all such functors factor. -/
theorem mem_fullyDualizableSpace_iff_of_factor (hL : IsModel L)
    {D : SymmMonoidalObject C} {E : SegalGamma ⥤ InftyNCat.{u} n}
    (hE : IsSymmetricMonoidalComplete (E ⋙ ObjectProperty.ι _))
    (hd : HasDuals (E ⋙ ObjectProperty.ι _))
    (i : SSet.Edge (X := SSet.Fun SegalGamma.liftedNerve.{u + 1} C)
      (SSet.diagramVertex (imageDiagram L E)) (SSet.diagramVertex D.diagram))
    (hi : ∀ A : SegalGamma ⥤ InftyNCat.{u} n,
      IsSymmetricMonoidalComplete (A ⋙ ObjectProperty.ι _) → HasDuals (A ⋙ ObjectProperty.ι _) →
        ∀ F : SSet.Edge (X := SSet.Fun SegalGamma.liftedNerve.{u + 1} C)
          (SSet.diagramVertex (imageDiagram L A)) (SSet.diagramVertex D.diagram),
          ∃ f, Nonempty (SSet.Edge.CompStruct f i F))
    (v : (objectSpace L D) _⦋0⦌) :
    v ∈ (fullyDualizableSpace L hL D).obj (op ⦋0⦌) ↔
      ∃ (x : (E.obj (1 : ℕ)).obj.Obj) (σ : C _⦋2⦌),
        C.δ 2 σ = ((nerve.edgeMk (pick x)).map L).edge ∧
          C.δ 0 σ = (SSet.evalAt C (SegalGamma.vertex (1 : ℕ))).app _ i.edge ∧
          C.δ 1 σ = (SSet.mapSpace.edge (SSet.yonedaEquiv.symm v)).edge := by
  have := quasicategory_of_isModel hL
  have := isLocalization_diagramFunctor_inftyNCat (isLocalizationAt_of_isModel hL) SegalGamma
  let i' : SSet.Edge (diagramObj SegalGamma L E) (SSet.diagramVertex D.diagram) :=
    i.ofEq (diagramObj_eq SegalGamma L E).symm rfl
  refine ⟨fun hv => ?_, fun ⟨x, σ, h₂, h₀, h₁⟩ => mem_fullyDualizableSpace_of_rectification i' hE
    ⟨_, 𝟙 _, x, hE.1, hd, (isEquivalentObj_iff_of_isCompleteNFoldSegal (hE.2 _) _ _).2 rfl⟩
      h₂ h₀ h₁⟩
  obtain ⟨D', H, x', σ, hD', hH₀, hH₁, hx', hσ₂, hσ₀, hσ₁⟩ :=
    (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 hv
  obtain ⟨h, hh⟩ := exists_edge_of_transformation H hH₀ hH₁
  let h' : SSet.Edge (diagramObj SegalGamma L D') (SSet.diagramVertex D.diagram) :=
    h.ofEq (diagramObj_eq SegalGamma L D').symm rfl
  let V := valueFunctor C
  -- `x'` is the image of an object `a` of a category with duals, whose functor factors through `i`
  obtain ⟨A, g, hA, hAd, -, hAx⟩ := exists_part_with_duals D' hD'
  obtain ⟨a, ha⟩ := hAx x' hx'
  obtain ⟨F, hF⟩ := InfinityCat.TwoCells.exists_homMk_eq
    ((diagramFunctor SegalGamma L).map g ≫ HomotopyCategory.homMk h'.toTruncated)
  obtain ⟨f, ⟨s⟩⟩ := hi A hA hAd (F.ofEq (diagramObj_eq SegalGamma L A) rfl)
  let f' : SSet.Edge (diagramObj SegalGamma L A) (diagramObj SegalGamma L E) :=
    f.ofEq (diagramObj_eq SegalGamma L A).symm (diagramObj_eq SegalGamma L E).symm
  have hf : HomotopyCategory.homMk f'.toTruncated ≫ HomotopyCategory.homMk i'.toTruncated =
      (diagramFunctor SegalGamma L).map g ≫ HomotopyCategory.homMk h'.toTruncated :=
    ((InfinityCat.TwoCells.nonempty_compStruct_iff f' i' F).1 ⟨s.ofEq rfl rfl rfl⟩).trans hF
  obtain ⟨x, hx⟩ := exists_pickClass_comp_eq L (HomotopyCategory.homMk f'.toTruncated) a
  have hQ : (levelwiseWeakEquivalences.{u} n).Q.map (pick a ≫ g.app (1 : ℕ)) =
      (levelwiseWeakEquivalences.{u} n).Q.map (pick x') := by
    rw [pick_comp_eq, Q_map_eq_iff_π₀_of_point, pointValue_pick_eq, pointValue_pick_eq]
    exact congrArg SSet.π₀.mk ha
  let ev : SSet.Edge (imagePoint L)
      ((SSet.evalAt C oneVertex).app _ (SSet.diagramVertex D.diagram)) :=
    (SSet.mapSpace.edge (SSet.yonedaEquiv.symm v)).ofEq rfl
      (SSet.evalAt_app_diagramVertex D.diagram oneVertex).symm
  have hev : pickClass L D' (pick x') ≫ V.map (HomotopyCategory.homMk h'.toTruncated) =
      HomotopyCategory.homMk ev.toTruncated :=
    (InfinityCat.TwoCells.nonempty_compStruct_iff
      (pickEdge L (evalAt_diagramObj L D').symm (pick x')) (h'.map (SSet.evalAt C oneVertex)) ev).1
        ⟨SSet.Edge.CompStruct.mk σ hσ₂ (hσ₀.trans (hh _).symm) hσ₁⟩
  have key : pickClass L E (pick x) ≫ V.map (HomotopyCategory.homMk i'.toTruncated) =
      HomotopyCategory.homMk ev.toTruncated := by
    refine (congrArg (· ≫ _) hx.symm).trans ((Category.assoc _ _ _).trans ?_)
    refine (congrArg (pickClass L A (pick a) ≫ ·) ((V.map_comp _ _).symm.trans
      ((congrArg V.map hf).trans (V.map_comp _ _)))).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ?_).trans hev)
    exact (homMk_pickEdge_comp L g (pick a)).trans (homMk_pickEdge_eq L
      (Localization.inverts (diagramFunctor SegalGamma L)
        ((levelwiseWeakEquivalences.{u} n).functorCategory SegalGamma)) _ hQ)
  obtain ⟨τ⟩ := (InfinityCat.TwoCells.nonempty_compStruct_iff
    (pickEdge L (evalAt_diagramObj L E).symm (pick x)) (i'.map (SSet.evalAt C oneVertex)) ev).2 key
  exact ⟨x, τ.simplex, τ.d₂, τ.d₀, τ.d₁⟩

/-- **The universal part with duals in a model of (∞,n)-categories.** A symmetric monoidal object
`D` of a model receives a symmetric monoidal functor `i` from the image of a category `E` with
duals such that every symmetric monoidal functor to `D` from the image of a category with duals is
a composite of `i` with a functor to `E`, unique up to homotopy. The fully dualizable objects of
`D` are the objects in the essential image of `i`.

These are Claim 2.3.19 and Definition 2.3.21 of Lurie's paper on topological field theories. -/
theorem exists_universalPart_of_isModel (hL : IsModel L) (D : SymmMonoidalObject C) :
    ∃ (E : SegalGamma ⥤ InftyNCat.{u} n)
      (i : SSet.Edge (X := SSet.Fun SegalGamma.liftedNerve.{u + 1} C)
        (SSet.diagramVertex (imageDiagram L E)) (SSet.diagramVertex D.diagram)),
      IsSymmetricMonoidalComplete (E ⋙ ObjectProperty.ι _) ∧ HasDuals (E ⋙ ObjectProperty.ι _) ∧
      (∀ A : SegalGamma ⥤ InftyNCat.{u} n,
        IsSymmetricMonoidalComplete (A ⋙ ObjectProperty.ι _) → HasDuals (A ⋙ ObjectProperty.ι _) →
          ∀ F : SSet.Edge (X := SSet.Fun SegalGamma.liftedNerve.{u + 1} C)
            (SSet.diagramVertex (imageDiagram L A)) (SSet.diagramVertex D.diagram),
            (∃ f, Nonempty (SSet.Edge.CompStruct f i F)) ∧
              ∀ f f', Nonempty (SSet.Edge.CompStruct f i F) →
                Nonempty (SSet.Edge.CompStruct f' i F) →
                  Nonempty (SSet.Edge.CompStruct f (SSet.Edge.id _) f')) ∧
      ∀ v : (objectSpace L D) _⦋0⦌, v ∈ (fullyDualizableSpace L hL D).obj (op ⦋0⦌) ↔
        ∃ (x : (E.obj (1 : ℕ)).obj.Obj) (σ : C _⦋2⦌),
          C.δ 2 σ = ((nerve.edgeMk (pick x)).map L).edge ∧
            C.δ 0 σ = (SSet.evalAt C (SegalGamma.vertex (1 : ℕ))).app _ i.edge ∧
            C.δ 1 σ = (SSet.mapSpace.edge (SSet.yonedaEquiv.symm v)).edge := by
  have := quasicategory_of_isModel hL
  have hL' := isLocalizationAt_of_isModel hL
  have := isLocalization_diagramFunctor_inftyNCat hL' SegalGamma
  obtain ⟨D₀, hD₀, ⟨η⟩⟩ := exists_rectification hL' D
  obtain ⟨E, g, hE, hd, huniv, -⟩ := exists_part_with_duals D₀ hD₀
  obtain ⟨i, hi⟩ := InfinityCat.TwoCells.exists_homMk_eq
    ((diagramFunctor SegalGamma L).map g ≫ η.hom)
  have hE' := diagramObj_eq SegalGamma L E
  suffices huniq : ∀ A : SegalGamma ⥤ InftyNCat.{u} n,
      IsSymmetricMonoidalComplete (A ⋙ ObjectProperty.ι _) → HasDuals (A ⋙ ObjectProperty.ι _) →
        ∀ F : SSet.Edge (X := SSet.Fun SegalGamma.liftedNerve.{u + 1} C)
          (SSet.diagramVertex (imageDiagram L A)) (SSet.diagramVertex D.diagram),
          (∃ f, Nonempty (SSet.Edge.CompStruct f (i.ofEq hE' rfl) F)) ∧
            ∀ f f', Nonempty (SSet.Edge.CompStruct f (i.ofEq hE' rfl) F) →
              Nonempty (SSet.Edge.CompStruct f' (i.ofEq hE' rfl) F) →
                Nonempty (SSet.Edge.CompStruct f (SSet.Edge.id _) f') from
    ⟨E, i.ofEq hE' rfl, hE, hd, huniq,
      mem_fullyDualizableSpace_iff_of_factor hL hE hd _ fun A hA hAd F => (huniq A hA hAd F).1⟩
  intro A hA hAd F
  have hA' := diagramObj_eq SegalGamma L A
  have hb : Function.Bijective fun f : (diagramFunctor SegalGamma L).obj A ⟶
      (diagramFunctor SegalGamma L).obj E => f ≫ HomotopyCategory.homMk i.toTruncated := by
    have e : (fun f : (diagramFunctor SegalGamma L).obj A ⟶ (diagramFunctor SegalGamma L).obj E =>
        f ≫ HomotopyCategory.homMk i.toTruncated) =
        η.homToEquiv ∘ fun f => f ≫ (diagramFunctor SegalGamma L).map g :=
      funext fun f => (congrArg (f ≫ ·) hi).trans (Category.assoc _ _ _).symm
    exact e ▸ η.homToEquiv.bijective.comp
      (bijective_comp_map_of_isWeakEquivalence _ g (huniv A hA hAd))
  refine ⟨?_, fun f f' ⟨s⟩ ⟨s'⟩ => ?_⟩
  · obtain ⟨m, hm⟩ := hb.2 (HomotopyCategory.homMk (F.ofEq hA'.symm rfl).toTruncated)
    obtain ⟨f, rfl⟩ := InfinityCat.TwoCells.exists_homMk_eq m
    obtain ⟨s⟩ := (InfinityCat.TwoCells.nonempty_compStruct_iff f i _).2 hm
    exact ⟨f.ofEq hA' hE', ⟨s.ofEq rfl rfl rfl⟩⟩
  · have h := (InfinityCat.TwoCells.nonempty_compStruct_iff (f.ofEq hA'.symm hE'.symm) i
      (F.ofEq hA'.symm rfl)).1 ⟨s.ofEq rfl rfl rfl⟩
    have h' := (InfinityCat.TwoCells.nonempty_compStruct_iff (f'.ofEq hA'.symm hE'.symm) i
      (F.ofEq hA'.symm rfl)).1 ⟨s'.ofEq rfl rfl rfl⟩
    obtain ⟨t⟩ := (InfinityCat.TwoCells.nonempty_compStruct_iff (f.ofEq hA'.symm hE'.symm)
      (SSet.Edge.id _) (f'.ofEq hA'.symm hE'.symm)).2
        ((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans
          ((Category.comp_id _).trans (hb.1 (h.trans h'.symm))))
    exact ⟨t.ofEq rfl (congrArg (fun x => (SSet.Edge.id x).edge) hE') rfl⟩

end HigherCat.SymmMonoidalObject
