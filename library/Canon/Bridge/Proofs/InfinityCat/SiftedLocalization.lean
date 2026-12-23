import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.Link.BarPreservation
import Canon.Bridge.Proofs.InfinityCat.ChainColimit.Colimit
import Canon.Bridge.Proofs.InfinityCat.KanExtensions.CofinalDetection
import Canon.Bridge.Proofs.InfinityCat.SiftedShapes
import Canon.Lemmas.InfinityCat.LocalizationExistence
import Canon.Lemmas.InfinityCat.Proofs.SmallFinalCofinal
import Canon.Lemmas.SatakeTheory.QuasicategoryFacts.Proofs.Equivalences

/-!
# Sifted localizations

A map to a quasicategory along which all colimit cocones restrict is cofinal.  So localizations are
cofinal, and the localization of a category `P` at a class is sifted if the diagonal of `P` is, up
to a functor that does not change the localization, one with weakly contractible categories of
structured arrows.  Diagrams that invert the class factor through the localization, and so their
colimits are sifted colimits.

See more: Lurie, *Higher topos theory*, 4.1.3.1 and 5.5.8.1.

## Main results

* `InfinityCat.isCofinal_of_restricts`
* `InfinityCat.isCofinal_of_isLocalizationAt`
* `InfinityCat.isSifted_of_levels`
* `InfinityCat.LocalizationExistence.LiftsInverting.exists_comp_eq`
* `SSet.PreservesColimitOf.precomp_cofinal`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite Limits SSet
open CartesianMonoidalCategory (fst snd lift)
open CobordismGeneral.Localisation

namespace SSet

variable {A B X Y : SSet.{u}} [Quasicategory X] {p : A ⟶ B} (hp : IsCofinal p) {d : B ⟶ X}
  (hd : ∃ k z, ι₀ ≫ k = d ∧ IsColimitCylinder k z)

include hp hd

/-- Colimits restrict along cofinal maps. -/
theorem IsCofinal.exists_isColimitCylinder_comp :
    ∃ k z, ι₀ ≫ k = p ≫ d ∧ IsColimitCylinder k z := by
  obtain ⟨k, z, rfl, hk⟩ := hd
  exact ⟨p ▷ Δ[1] ≫ k, z, ι₀_comp_assoc _ _, (hp.isColimitCylinder_precomp_iff
    (InfinityCat.isColimitCocone_iff_isColimitCylinder.2 hk).1).2 hk⟩

/-- A map that preserves the colimits of a diagram preserves those of its restrictions along cofinal
maps. -/
theorem PreservesColimitOf.precomp_cofinal [Quasicategory Y] {g : X ⟶ Y}
    (hg : PreservesColimitOf g d) : PreservesColimitOf g (p ≫ d) := by
  obtain ⟨k, z, rfl, hk⟩ := hd
  have hk₁ := (InfinityCat.isColimitCocone_iff_isColimitCylinder.2 hk).1
  refine .of_isColimitCylinder (ι₀_comp_assoc _ _) ((hp.isColimitCylinder_precomp_iff hk₁).2 hk) ?_
  rw [Category.assoc]
  exact (hp.isColimitCylinder_precomp_iff (by rw [← Category.assoc, hk₁, const_comp])).2
    (hg k z rfl hk)

end SSet

namespace InfinityCat

open MonoidalClosed (pre) in
/-- A map that inverts a class of edges factors through a localization at the class. -/
theorem LocalizationExistence.LiftsInverting.exists_comp_eq {X L E : SSet.{u}} [Quasicategory E]
    {S : X _⦋1⦌ → Prop} {i : X ⟶ L} (hi : LiftsInverting S i) {G : X ⟶ E}
    (hG : InvertsEdges S G) : ∃ G' : L ⟶ E, i ≫ G' = G := by
  have hempty : IsEmpty ((∂Δ[0] : SSet.{u}) _⦋0⦌) := ⟨fun z => by
    exact z.2 fun i => ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩⟩
  obtain ⟨u⟩ := nonempty_hom_of_isEmpty (X := (∂Δ[0] : SSet.{u})) ((ihom L).obj E)
  obtain ⟨g, -, hg⟩ := hi E 0 u (SSet.yonedaEquiv.symm (diagramVertex G)) (by ext) fun k => by
    rw [SSet.yonedaEquiv_symm_zero, const_app_vertex, homOfVertex_diagramVertex_eq]
    exact hG
  refine ⟨homOfVertex (SSet.yonedaEquiv g), ?_⟩
  rw [← homOfVertex_pre_app_vertex, ← SSet.yonedaEquiv_comp, hg, Equiv.apply_symm_apply,
    homOfVertex_diagramVertex_eq]

variable {C D : SSet.{u}} [Quasicategory D]

/-- A map to a quasicategory along which colimit cylinders restrict is cofinal. -/
theorem isCofinal_of_restricts {f : C ⟶ D}
    (h : ∀ (E : SSet.{u}) [Quasicategory E] (k : D ⊗ Δ[1] ⟶ E) (z : E _⦋0⦌),
      IsColimitCylinder k z → IsColimitCylinder (f ▷ Δ[1] ≫ k) z) : SSet.IsCofinal f := by
  obtain ⟨Z, i, q, -, hi, hq, hiq⟩ := exists_rightAnodyne_comp_isRightFibration f
  have : Mono i := rightAnodyne_le_monomorphisms _ hi
  obtain ⟨t, -, ht, htq⟩ := exists_rightAnodyne_section
    (hq.rlp_of_isWeakEquivalence_vertexFibre fun σ => by
      obtain ⟨d, rfl⟩ := yonedaEquiv.symm.surjective σ
      have := isIso_of_isTerminal stdSimplex.isTerminalObj₀ terminalIsTerminal
        (terminal.from (Δ[0] : SSet.{u}))
      rw [← terminal.comp_from (toPt_o _)]
      refine (KanExtensions.isWeakEquivalence_toPt_vertexFibre_of_invariance hq
        (fun E _ k z hk => ?_) d).comp (Canon.IsWeakEquivalence.of_isIso _)
      have hk₁ := (isColimitCocone_iff_isColimitCylinder.2 hk).1
      refine (IsColimitCylinder.precomp_iff_rightAnodyne
        (by rw [ι₁_comp_assoc, hk₁, comp_const]) i hi).1 ?_
      rw [← comp_whiskerRight_assoc, hiq]
      exact h E k z hk)
  exact isCofinal_of_factorisation hi ht htq hiq

/-- A localization is cofinal. -/
theorem isCofinal_of_isLocalizationAt {S : C _⦋1⦌ → Prop} {g : C ⟶ D}
    (hg : IsLocalizationAt S g) : SSet.IsCofinal g :=
  isCofinal_of_restricts fun _ _ _ _ hk =>
    have hk := isColimitCocone_iff_isColimitCylinder.2 hk
    isColimitCocone_iff_isColimitCylinder.1
      ((FurtherNotions.GluedExcision.isColimitCocone_whiskerRight_iff_of_isLocalizationAt hg hk.1).2 hk)

/-- A product of multiplicative classes of arrows is multiplicative. -/
instance {P P' : Type*} [Category* P] [Category* P'] (W : MorphismProperty P)
    (W' : MorphismProperty P') [W.IsMultiplicative] [W'.IsMultiplicative] :
    (W.prod W').IsMultiplicative where
  id_mem _ := ⟨W.id_mem _, W'.id_mem _⟩
  comp_mem _ _ h h' := ⟨W.comp_mem _ _ h.1 h'.1, W'.comp_mem _ _ h.2 h'.2⟩

variable {P T : Type} [SmallCategory P] [SmallCategory T] {W : MorphismProperty P}
  [W.IsMultiplicative] {W' : MorphismProperty T} [W'.IsMultiplicative] [Nonempty P]

/-- **A cofinal map from the nerve of a category `P` that inverts a class has a sifted target** if
the diagonal of `P` is a functor with weakly contractible categories of structured arrows followed
by one that is a weak equivalence of levels. -/
theorem isSifted_of_levels {j : T ⥤ P × P}
    {hj : ∀ ⦃a b : T⦄ (f : a ⟶ b), W' f → W.prod W (j.map f)}
    (hweq : ∀ k, Canon.IsWeakEquivalence (nerveMap (Canon.ChainLevel.map j hj k))) {δ : P ⥤ T}
    (hδ : δ ⋙ j = Functor.diag P)
    (hfin : ∀ t, Canon.IsWeakEquivalence (terminal.from (nerve (StructuredArrow t δ))))
    {L : SSet.uliftFunctor.{u, 0}.obj (nerve P) ⟶ D} (hL : SSet.IsCofinal L)
    (hW : ∀ ⦃a b : P⦄ (f : a ⟶ b), W f → IsEquivalenceEdge_o
      (Edge.mk' (L.app (op ⦋1⦌) ⟨ComposableArrows.mk₁ f⟩))) : IsSifted_o D := by
  refine ⟨‹Nonempty P›.map fun p => L.app _ ⟨ComposableArrows.mk₀ p⟩,
    isCofinal_of_restricts fun E _ k z hk => ?_⟩
  have hk₁ := (isColimitCocone_iff_isColimitCylinder.2 hk).1
  have hpre {A B : SSet.{u}} (f : A ⟶ B) {k : B ⊗ Δ[1] ⟶ E} (hk : ι₁ ≫ k = const z) :
      ι₁ ≫ f ▷ Δ[1] ≫ k = const z := by rw [ι₁_comp_assoc, hk, comp_const]
  refine (hL.isColimitCylinder_precomp_iff (hpre _ hk₁)).1 ?_
  let M := nerveProdHom.{u} P P ≫ (L ⊗ₘ L)
  have hM : SSet.IsCofinal M :=
    (isCofinal_of_rightAnodyne (rightAnodyne.of_isIso _)).comp (hL.tensorHom hL)
  have e : L ≫ lift (𝟙 D) (𝟙 D) = SSet.uliftFunctor.{u, 0}.map (nerveMap δ) ≫
      SSet.uliftFunctor.{u, 0}.map (nerveMap j) ≫ M := by
    have h : nerveMap δ ≫ nerveMap j = nerveMap (Functor.diag P) :=
      (rfl : _ = nerveMap (δ ⋙ j)).trans (congrArg nerveMap hδ)
    rw [← Functor.map_comp_assoc, h]
    exact CartesianMonoidalCategory.hom_ext _ _ rfl rfl
  rw [← comp_whiskerRight_assoc, e, comp_whiskerRight_assoc, comp_whiskerRight_assoc]
  have hδ' : SSet.IsCofinal (SSet.uliftFunctor.{u, 0}.map (nerveMap δ)) := by
    simpa using isCofinal_uliftFunctor_nerveMap_comp.{u} δ hfin (𝟙 _)
  refine (hδ'.isColimitCylinder_precomp_iff (hpre _ (hpre _ hk₁))).2
    ((Canon.ChainLevel.isColimitCylinder_iff_of_isWeakEquivalence hweq (hpre _ hk₁)
      fun a b f hf => ?_).2 ((hM.isColimitCylinder_precomp_iff hk₁).2 hk))
  rw [ι₀_comp_assoc]
  have key {a b : P} (f : a ⟶ b) (hf : W f) {x : ComposableArrows P 1}
      (hx : x = ComposableArrows.mk₁ f) :
      IsEquivalenceEdge_o (Edge.mk' (L.app (op ⦋1⦌) ⟨x⟩)) := hx ▸ hW f hf
  obtain ⟨I⟩ := SatakeTheory.QuasicategoryFacts.isEquivalenceEdge_prod
    (e := M.app (op ⦋1⦌) ⟨ComposableArrows.mk₁ f⟩)
    (key f.1 hf.1 (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm))
    (key f.2 hf.2 (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm))
  exact ⟨(I.map (ι₀ ≫ k)).ofEq rfl⟩

end InfinityCat
