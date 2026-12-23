import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.FullyDualizable.Fractions
import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.FullyDualizable.Transformations
import Canon.Lemmas.CobordismGeneral.Localisation.DiagramFunctor
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.InfinityCat.InvertibleEdge
import Canon.Lemmas.InfinityCat.TwoCells

/-!
# The fully dualizable objects of a rectified symmetric monoidal object

Let `L` be a map from the nerve of the category of complete `n`-fold Segal spaces to a
quasicategory `C`, such that the `Γ`-objects map by a localisation to the homotopy category of
diagrams in `C`, and let a symmetric monoidal object `D` of `C` be rectified by `D₀`, by an
invertible edge `η` from the image of `D₀`. If full dualizability is reflected along levelwise
weak equivalences, the fully dualizable objects of `D` are the composites of the fully dualizable
objects of `D₀` with the component of `η` at `⟨1⟩`.

A witness of membership is a morphism in the homotopy category of diagrams, hence a natural
transformation followed by the inverse of a levelwise weak equivalence. The first keeps and the
second reflects full dualizability.

## Main results

* `CobordismGeneral.Models.mem_fullyDualizableSpace_of_rectification`
* `CobordismGeneral.Models.mem_fullyDualizableSpace_iff_of_rectification`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
open HigherCat HigherCat.SymmMonoidalObject HigherCat.InftyNCat
open CobordismGeneral.Localisation SSet.Truncated

namespace CobordismGeneral.Models

/-- The vertex `⟨1⟩` of the nerve of `Γ`. -/
abbrev oneVertex : (bigNerve.{u} SegalGamma) _⦋0⦌ :=
  SegalGamma.vertex (1 : ℕ)

variable {n : ℕ} {C : SSet.{u + 1}} (L : nerve (InftyNCat.{u} n) ⟶ C)

/-- The value at `⟨1⟩` of diagrams, on homotopy categories. -/
noncomputable abbrev valueFunctor (C : SSet.{u + 1}) :
    ((SSet.truncation 2).obj ((ihom (bigNerve.{u} SegalGamma)).obj C)).HomotopyCategory ⥤
      ((SSet.truncation 2).obj C).HomotopyCategory :=
  mapHomotopyCategory ((SSet.truncation 2).map (SSet.evalAt C oneVertex))

/-- The value at `⟨1⟩` of the diagram of a `Γ`-object is the image of its value there. -/
theorem evalAt_diagramObj (G : SegalGamma ⥤ InftyNCat.{u} n) :
    (SSet.evalAt C oneVertex).app _ (diagramObj SegalGamma L G) =
      L.app (op ⦋0⦌) (nerveEquiv.symm (G.obj (1 : ℕ))) := by
  rw [diagramObj_eq, SSet.evalAt_app_diagramVertex]
  exact congrArg (L.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)

/-- The value at `⟨1⟩` of the edge of a natural transformation is the image of its component
there. -/
theorem evalAt_diagramMap_edgeMk {A B : SegalGamma ⥤ InftyNCat.{u} n} (f : A ⟶ B) :
    (SSet.evalAt C oneVertex).app _ ((nerve.edgeMk f).map (diagramMap SegalGamma L)).edge =
      ((nerve.edgeMk (f.app (1 : ℕ))).map L).edge := by
  change (SSet.evalAt C oneVertex).app _ (((ihom (bigNerve.{u} SegalGamma)).map L).app _
    (SSet.yonedaEquiv (curry (chainFamily (q := ⦋1⦌) (nerve.edgeMk f).edge)))) = _
  rw [← SSet.yonedaEquiv_comp, ← curry_natural_right, ← SSet.yonedaEquiv_comp, SSet.evalAt,
    ← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id,
    show lift (SSet.const oneVertex)
        (curry (chainFamily (q := ⦋1⦌) (nerve.edgeMk f).edge ≫ L)) =
      lift (SSet.const oneVertex) (𝟙 _) ≫
        ((bigNerve.{u} SegalGamma) ◁ curry (chainFamily (q := ⦋1⦌) (nerve.edgeMk f).edge ≫ L)) by
      rw [lift_whiskerLeft, Category.id_comp],
    Category.assoc, whiskerLeft_curry_ihom_ev_app]
  refine congrArg (L.app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl ?_)
  change f.app (1 : ℕ) ≫ B.map (𝟙 _) = 𝟙 _ ≫ f.app (1 : ℕ) ≫ 𝟙 _
  simp

/-- The edge from the image of the point that picks an object, with a given target. -/
noncomputable abbrev pickEdge {A : InftyNCat.{u} n} {y : C _⦋0⦌}
    (hy : L.app (op ⦋0⦌) (nerveEquiv.symm A) = y) (p : point n ⟶ A) : SSet.Edge (imagePoint L) y :=
  ((nerve.edgeMk p).map L).ofEq rfl hy

/-- The class of the arrow that picks an object of the value at `⟨1⟩` of a `Γ`-object. -/
noncomputable abbrev pickClass (A : SegalGamma ⥤ InftyNCat.{u} n) (p : point n ⟶ A.obj (1 : ℕ)) :
    HomotopyCategory.mk (V := (SSet.truncation 2).obj C) (imagePoint L) ⟶
      (valueFunctor C).obj ((diagramFunctor SegalGamma L).obj A) :=
  HomotopyCategory.homMk (pickEdge L (evalAt_diagramObj L A).symm p).toTruncated

/-- Composition with the value of a natural transformation follows the picked object. -/
theorem homMk_pickEdge_comp {A B : SegalGamma ⥤ InftyNCat.{u} n} (f : A ⟶ B)
    (p : point n ⟶ A.obj (1 : ℕ)) :
    pickClass L A p ≫ (valueFunctor C).map ((diagramFunctor SegalGamma L).map f) =
      pickClass L B (p ≫ f.app (1 : ℕ)) := by
  obtain ⟨s⟩ := (nerve.nonempty_compStruct_iff _ _ _).2
    (rfl : p ≫ f.app (1 : ℕ) = p ≫ f.app (1 : ℕ))
  exact HomotopyCategory.homMk_comp_homMk (SSet.Edge.CompStruct.toTruncated
    (SSet.Edge.CompStruct.mk (e₀₁ := pickEdge L (evalAt_diagramObj L A).symm p)
      (e₁₂ := ((nerve.edgeMk f).map (diagramMap SegalGamma L)).map (SSet.evalAt C oneVertex))
      (e₀₂ := pickEdge L (evalAt_diagramObj L B).symm (p ≫ f.app (1 : ℕ)))
      (s.map L).simplex (s.map L).d₂ ((s.map L).d₀.trans (evalAt_diagramMap_edgeMk L f).symm)
      (s.map L).d₁))

/-- Equal classes in the homotopy category of complete `n`-fold Segal spaces give equal picked
arrows in `C`, as the diagrams are sent there by a functor that inverts the levelwise weak
equivalences. -/
theorem homMk_pickEdge_eq
    (hW : ((levelwiseWeakEquivalences.{u} n).functorCategory SegalGamma).IsInvertedBy
      (diagramFunctor SegalGamma L))
    {A : InftyNCat.{u} n} {y : C _⦋0⦌} (hy : L.app (op ⦋0⦌) (nerveEquiv.symm A) = y)
    {p q : point n ⟶ A}
    (h : (levelwiseWeakEquivalences.{u} n).Q.map p = (levelwiseWeakEquivalences.{u} n).Q.map q) :
    HomotopyCategory.homMk (pickEdge L hy p).toTruncated =
      HomotopyCategory.homMk (pickEdge L hy q).toTruncated := by
  obtain rfl : (SSet.evalAt C oneVertex).app _
      (diagramObj SegalGamma L ((Functor.const SegalGamma).obj A)) = y :=
    (evalAt_diagramObj L _).trans hy
  let Θ := Functor.const SegalGamma ⋙ diagramFunctor SegalGamma L ⋙ valueFunctor C
  have hΘ : (levelwiseWeakEquivalences.{u} n).IsInvertedBy Θ := fun P P' g hg => by
    have := hW ((Functor.const SegalGamma).map g) fun _ => hg
    exact (inferInstance : IsIso ((valueFunctor C).map
      ((diagramFunctor SegalGamma L).map ((Functor.const SegalGamma).map g))))
  have e : Θ.map p = Θ.map q := by
    have hl := congrArg (fun z => (Localization.Construction.lift Θ hΘ).map z) h
    have hp := Functor.congr_hom (Localization.Construction.fac Θ hΘ) p
    have hq := Functor.congr_hom (Localization.Construction.fac Θ hΘ) q
    exact (cancel_mono (eqToHom _)).1 ((cancel_epi (eqToHom _)).1 ((hp.symm.trans hl).trans hq))
  have key := congrArg (HomotopyCategory.homMk (pickEdge L (evalAt_diagramObj L
    ((Functor.const SegalGamma).obj (point n))).symm (𝟙 _)).toTruncated ≫ ·) e
  have hp := homMk_pickEdge_comp L ((Functor.const SegalGamma).map p) (𝟙 _)
  have hq := homMk_pickEdge_comp L ((Functor.const SegalGamma).map q) (𝟙 _)
  simp only [Category.id_comp, Functor.const_map_app] at hp hq
  exact hp.symm.trans (key.trans hq)

variable {L} {hM : IsModel L} {D : SymmMonoidalObject C} {D₀ : SegalGamma ⥤ InftyNCat.{u} n}
  (η : SSet.Edge (diagramObj SegalGamma L D₀) (SSet.diagramVertex D.diagram))

/-- A composite of a fully dualizable object of `D₀` with the component at `⟨1⟩` of an edge from
the image of `D₀` to `D` is fully dualizable in `D`. -/
theorem mem_fullyDualizableSpace_of_rectification
    (hD₀ : IsSymmetricMonoidalComplete (D₀ ⋙ ObjectProperty.ι _))
    {x : (D₀.obj (1 : ℕ)).obj.Obj} (hx : IsFullyDualizable (D₀ ⋙ ObjectProperty.ι _) x)
    {σ : C _⦋2⦌} (h₂ : C.δ 2 σ = ((nerve.edgeMk (pick x)).map L).edge)
    (h₀ : C.δ 0 σ = (SSet.evalAt C oneVertex).app _ η.edge) {v : (objectSpace L D) _⦋0⦌}
    (h₁ : C.δ 1 σ = (SSet.mapSpace.edge (SSet.yonedaEquiv.symm v)).edge) :
    v ∈ (fullyDualizableSpace L hM D).obj (op ⦋0⦌) := by
  obtain ⟨H, hH₀, hH₁, hH⟩ := exists_transformation_of_edge (p := imageDiagram L D₀)
    (η.ofEq (diagramObj_eq SegalGamma L D₀) rfl)
  refine (InfinityCat.vertex_mem_fullSubcomplex_iff _).2
    ⟨D₀, H, x, σ, hD₀, hH₀, hH₁, hx, h₂, h₀.trans ?_, h₁⟩
  exact hH _

/-- If the diagrams form a localisation of the `Γ`-objects and full dualizability is reflected
along levelwise weak equivalences, the fully dualizable objects of a rectified `D` are the
composites of those of `D₀` with the component at `⟨1⟩` of the rectification. -/
theorem mem_fullyDualizableSpace_iff_of_rectification [SSet.Quasicategory C]
    [(diagramFunctor SegalGamma L).IsLocalization
      ((levelwiseWeakEquivalences.{u} n).functorCategory SegalGamma)]
    (hrefl : ∀ (A R : SegalGamma ⥤ InftyNCat.{u} n) (s : A ⟶ R),
      (∀ p, levelwiseWeakEquivalences.{u} n (s.app p)) →
        IsSymmetricMonoidalComplete (A ⋙ ObjectProperty.ι _) →
        ∀ (x : (A.obj (1 : ℕ)).obj.Obj) (y : (R.obj (1 : ℕ)).obj.Obj),
          SSet.π₀.mk (X := (R.obj (1 : ℕ)).obj.obj (op (zeroIndex n)))
              (((s.app (1 : ℕ)).hom.app (op (zeroIndex n))).app (op ⦋0⦌) x) = SSet.π₀.mk y →
            IsFullyDualizable (R ⋙ ObjectProperty.ι _) y →
              IsFullyDualizable (A ⋙ ObjectProperty.ι _) x)
    (hD₀ : IsSymmetricMonoidalComplete (D₀ ⋙ ObjectProperty.ι _))
    (hη : ((ihom (bigNerve.{u} SegalGamma)).obj C).IsInvertibleEdge η.edge)
    (v : (objectSpace L D) _⦋0⦌) :
    v ∈ (fullyDualizableSpace L hM D).obj (op ⦋0⦌) ↔
      ∃ (x : (D₀.obj (1 : ℕ)).obj.Obj) (σ : C _⦋2⦌),
        IsFullyDualizable (D₀ ⋙ ObjectProperty.ι _) x ∧
          C.δ 2 σ = ((nerve.edgeMk (pick x)).map L).edge ∧
          C.δ 0 σ = (SSet.evalAt C oneVertex).app _ η.edge ∧
          C.δ 1 σ = (SSet.mapSpace.edge (SSet.yonedaEquiv.symm v)).edge := by
  refine ⟨fun hv => ?_, fun ⟨x, σ, hx, h₂, h₀, h₁⟩ =>
    mem_fullyDualizableSpace_of_rectification η hD₀ hx h₂ h₀ h₁⟩
  obtain ⟨D', H, x', σ, -, hH₀, hH₁, hx', hσ₂, hσ₀, hσ₁⟩ :=
    (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 hv
  obtain ⟨g, hg⟩ := exists_edge_of_transformation H hH₀ hH₁
  let e : SSet.Edge (diagramObj SegalGamma L D') (SSet.diagramVertex D.diagram) :=
    g.ofEq (diagramObj_eq SegalGamma L D').symm rfl
  let V := valueFunctor C
  have hW := Localization.inverts (diagramFunctor SegalGamma L)
    ((levelwiseWeakEquivalences.{u} n).functorCategory SegalGamma)
  let iη := @asIso _ _ _ _ (HomotopyCategory.homMk η.toTruncated)
    ((SSet.isInvertibleEdge_iff_isIso_homMk η).1 hη)
  let m : (diagramFunctor SegalGamma L).obj D' ⟶ (diagramFunctor SegalGamma L).obj D₀ :=
    HomotopyCategory.homMk e.toTruncated ≫ iη.inv
  -- The witness is a natural transformation followed by the inverse of an equivalence.
  obtain ⟨R, f, s, hs, hfs⟩ := exists_fraction_gamma (diagramFunctor SegalGamma L) m
  let y := ((f.app (1 : ℕ)).hom.app (op (zeroIndex n))).app (op ⦋0⦌) x'
  obtain ⟨c, hc⟩ := (IsWeakEquivalence.bijective_mapπ₀ (hs (1 : ℕ) (zeroIndex n))).2
    (SSet.π₀.mk y)
  obtain ⟨x, rfl⟩ := c.mk_surjective
  have hx : IsFullyDualizable (D₀ ⋙ ObjectProperty.ι _) x :=
    hrefl D₀ R s hs hD₀ x y hc
      (isFullyDualizable_app (Functor.whiskerRight f (ObjectProperty.ι _)) hx')
  have hQ : (levelwiseWeakEquivalences.{u} n).Q.map (pick x' ≫ f.app (1 : ℕ)) =
      (levelwiseWeakEquivalences.{u} n).Q.map (pick x ≫ s.app (1 : ℕ)) := by
    rw [pick_comp_eq, pick_comp_eq, Q_map_eq_iff_π₀_of_point, pointValue_pick_eq,
      pointValue_pick_eq]
    exact hc.symm
  let qx := pickClass L D₀ (pick x)
  let qx' := pickClass L D' (pick x')
  have hm : qx' ≫ V.map m = qx := by
    have : IsIso ((diagramFunctor SegalGamma L).map s) := hW s hs
    refine (cancel_mono (V.map ((diagramFunctor SegalGamma L).map s))).1
      ((Category.assoc _ _ _).trans ?_)
    refine (congrArg (qx' ≫ ·) ((V.map_comp _ _).symm.trans (congrArg V.map hfs))).trans ?_
    exact (homMk_pickEdge_comp L f _).trans ((homMk_pickEdge_eq L hW _ hQ).trans
      (homMk_pickEdge_comp L s _).symm)
  have hu : D.underlying = (SSet.evalAt C oneVertex).app _ (SSet.diagramVertex D.diagram) :=
    (SSet.evalAt_app_diagramVertex D.diagram oneVertex).symm
  let ev : SSet.Edge (imagePoint L)
      ((SSet.evalAt C oneVertex).app _ (SSet.diagramVertex D.diagram)) :=
    (SSet.mapSpace.edge (SSet.yonedaEquiv.symm v)).ofEq rfl hu
  have h' := (InfinityCat.TwoCells.nonempty_compStruct_iff
    (pickEdge L (evalAt_diagramObj L D').symm (pick x')) (e.map (SSet.evalAt C oneVertex)) ev).1
      ⟨SSet.Edge.CompStruct.mk σ hσ₂ (hσ₀.trans (hg _).symm) hσ₁⟩
  have h : qx ≫ V.map (HomotopyCategory.homMk η.toTruncated) =
      HomotopyCategory.homMk ev.toTruncated := by
    refine (congrArg (· ≫ _) hm.symm).trans ((Category.assoc _ _ _).trans ?_)
    exact (congrArg (qx' ≫ ·) ((V.map_comp _ _).symm.trans (congrArg V.map
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) iη.inv_hom_id).trans
        (Category.comp_id _)))))).trans h'
  obtain ⟨τ⟩ := (InfinityCat.TwoCells.nonempty_compStruct_iff
    (pickEdge L (evalAt_diagramObj L D₀).symm (pick x)) (η.map (SSet.evalAt C oneVertex)) ev).2 h
  exact ⟨x, τ.simplex, hx, τ.d₂, τ.d₀, τ.d₁⟩

end CobordismGeneral.Models
