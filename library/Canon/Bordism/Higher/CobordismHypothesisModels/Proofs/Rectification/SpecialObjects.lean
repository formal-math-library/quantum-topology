import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.Rectification.DiscreteProducts
import Canon.HigherCat.ModelObject
import Canon.Lemmas.CobordismGeneral.Localisation.DiagramFunctor
import Canon.Lemmas.CobordismGeneral.Localisation.HomotopyFunctor
import Canon.Lemmas.HigherCat.InftyNCatFiniteProducts
import Canon.Lemmas.HigherCat.NUplePi
import Mathlib.CategoryTheory.Localization.FiniteProducts

/-!
# Symmetric monoidal objects of a model are special `Γ`-objects

Let `L : N(InftyNCat n) ⟶ C` be a localisation at the levelwise weak equivalences and suppose that
the `Γ`-objects of complete n-fold Segal spaces map by a localisation to the homotopy category of
diagrams in `C`.  Then a symmetric monoidal object of `C` is the image of a symmetric monoidal
complete n-fold Segal space, up to isomorphism in that homotopy category: its Segal maps are
projections of products in the homotopy category of `C`, localisation keeps finite products, and a
map that becomes invertible there is a levelwise weak equivalence.

## Main results

* `CobordismGeneral.Localisation.homMk_map_evalAt_comp`: an edge of diagrams is natural along the
  edges of the shape.
* `CobordismGeneral.Models.exists_rectification`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

noncomputable section

namespace CobordismGeneral.Localisation

/-- A constant map sends every edge to a degenerate edge. -/
theorem const_app_edge {K X : SSet.{u}} (x : X _⦋0⦌) (z : K _⦋1⦌) :
    (SSet.const x : K ⟶ X).app (op ⦋1⦌) z = (SSet.Edge.id x).edge := by
  change X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x =
    X.map (SimplexCategory.σ (0 : Fin 1)).op x
  rw [Subsingleton.elim (SimplexCategory.σ (0 : Fin 1)) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)]

open SSet.Truncated in
/-- The components of an edge between diagrams commute with the values of the diagrams on an edge
of the shape. -/
theorem homMk_map_evalAt_comp {K X : SSet.{u}} [SSet.Quasicategory X] {p q : K ⟶ X}
    (h : SSet.Edge (SSet.diagramVertex p) (SSet.diagramVertex q)) {k k' : K _⦋0⦌}
    (e : SSet.Edge k k') :
    HomotopyCategory.homMk ((h.map (SSet.evalAt X k)).ofEq (SSet.evalAt_app_diagramVertex p k)
        (SSet.evalAt_app_diagramVertex q k)).toTruncated ≫
        HomotopyCategory.homMk (e.map q).toTruncated =
      HomotopyCategory.homMk (e.map p).toTruncated ≫
        HomotopyCategory.homMk ((h.map (SSet.evalAt X k')).ofEq (SSet.evalAt_app_diagramVertex p k')
          (SSet.evalAt_app_diagramVertex q k')).toTruncated := by
  obtain ⟨H, h₀, h₁, hH⟩ := InfinityCat.exists_homotopy_of_edge h
  rw [SSet.homOfVertex_diagramVertex_eq] at h₀ h₁
  refine InfinityCat.LocalizationExistence.comp_eq_of_edge_eq ?_ ?_ ?_ ?_
    (InfinityCat.LocalizationExistence.homMk_square H e intervalEdge).symm
  · refine (hH k).trans ?_
    rw [InfinityCat.component_eq_app_σ]
    rfl
  · rw [← h₁]
    refine congrArg (H.app (op ⦋1⦌)) (Prod.ext rfl ?_)
    exact const_app_edge (SSet.stdSimplex.obj₀Equiv.symm 1) e.edge
  · rw [← h₀]
    refine congrArg (H.app (op ⦋1⦌)) (Prod.ext rfl ?_)
    exact const_app_edge (SSet.stdSimplex.obj₀Equiv.symm 0) e.edge
  · refine (hH k').trans ?_
    rw [InfinityCat.component_eq_app_σ]
    rfl

end CobordismGeneral.Localisation

namespace CobordismGeneral.Models

open HigherCat CobordismGeneral.Localisation SSet.Truncated

variable {n : ℕ} {C : SSet.{u + 1}} [SSet.Quasicategory C] {L : nerve (InftyNCat.{u} n) ⟶ C}

omit [SSet.Quasicategory C] in
/-- The value at a vertex of `Γ` of the diagram of a `Γ`-object. -/
theorem evalAt_vertex_diagramObj (G : SegalGamma ⥤ InftyNCat.{u} n) (m : SegalGamma) :
    (plainMap SegalGamma G ≫ L).app _ (SegalGamma.vertex.{u + 1} m) =
      L.app (op ⦋0⦌) (nerveEquiv.symm (G.obj m)) :=
  congrArg (L.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)

/-- A map after which composition with a family of projections is bijective, as that with the
family of all the composites is, is invertible. -/
theorem isIso_of_bijective_comp {E : Type*} [Category E] {ι : Type*} {M P : E} {Z : ι → E}
    (u : M ⟶ P) (π : ∀ i, P ⟶ Z i)
    (hP : ∀ Y, Function.Bijective fun (g : Y ⟶ P) => fun i => g ≫ π i)
    (hM : ∀ Y, Function.Bijective fun (g : Y ⟶ M) => fun i => g ≫ u ≫ π i) : IsIso u := by
  obtain ⟨v, hv⟩ := (hM P).2 π
  refine ⟨v, (hM M).1 (funext fun i => ?_), (hP P).1 (funext fun i => ?_)⟩
  · simpa using congrArg (u ≫ ·) (congrFun hv i)
  · simpa using congrFun hv i

/-- A map whose image in a localisation at the levelwise weak equivalences is invertible is a
levelwise weak equivalence. -/
theorem mem_levelwiseWeakEquivalences_of_isIso_map {H : Type*} [Category H]
    (G : InftyNCat.{u} n ⥤ H) [G.IsLocalization (levelwiseWeakEquivalences n)]
    {a b : InftyNCat.{u} n} (g : a ⟶ b) [IsIso (G.map g)] :
    levelwiseWeakEquivalences n g := by
  let W := levelwiseWeakEquivalences.{u} n
  have : IsIso ((CategoryTheory.Localization.uniq W.Q G W).functor.map (W.Q.map g)) :=
    ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff (Arrow.isoMk
      ((CategoryTheory.Localization.compUniqFunctor W.Q G W).app _)
      ((CategoryTheory.Localization.compUniqFunctor W.Q G W).app _)
      ((CategoryTheory.Localization.compUniqFunctor W.Q G W).hom.naturality _).symm)).2
        (MorphismProperty.isomorphisms.infer_property _)
  have : IsIso (W.Q.map g) :=
    isIso_of_reflects_iso _ (CategoryTheory.Localization.uniq W.Q G W).functor
  exact InftyNCat.mem_levelwiseWeakEquivalences_of_isIso_Q_map _

/-- A functor that preserves finite products sends the projections of a power to the projections
of a product. -/
theorem bijective_comp_map_pi_π {H : Type*} [Category H] (G : InftyNCat.{u} n ⥤ H)
    [PreservesFiniteProducts G] {m : ℕ} (A : InftyNCat.{u} n) (Y : H) :
    Function.Bijective fun (g : Y ⟶ G.obj (∏ᶜ fun _ : Fin m => A)) =>
      fun β => g ≫ G.map (Pi.π (fun _ : Fin m => A) β) := by
  have hl := isLimitFanMkObjOfIsLimit G (fun _ : Fin m => A)
    (fun β => Pi.π (fun _ : Fin m => A) β) (productIsProduct _)
  exact ⟨fun g g' hg => Fan.IsLimit.hom_ext hl _ _ fun β => congrFun hg β,
    fun t => ⟨hl.lift (Fan.mk Y t), funext fun β => hl.fac (Fan.mk Y t) ⟨β⟩⟩⟩

/-- The edges of a symmetric monoidal object over the Segal maps of `m` are the projections of a
product in the homotopy category. -/
theorem bijective_comp_segalEdge (D : SymmMonoidalObject C) (m : ℕ)
    (Y : ((SSet.truncation 2).obj C).HomotopyCategory) :
    Function.Bijective fun (g : Y ⟶ HomotopyCategory.mk (V := (SSet.truncation 2).obj C)
        (D.diagram.app _ (SegalGamma.vertex.{u + 1} m))) => fun β =>
      g ≫ HomotopyCategory.homMk ((SegalGamma.segalEdge m β).map D.diagram).toTruncated := by
  obtain ⟨y, rfl⟩ := HomotopyCategory.mk_surjective Y
  obtain ⟨cone, hcone, hapex, hlegs⟩ := D.segal m
  have hb := bijective_comp_legs cone hcone hapex
    (fun β : ULift.{u + 1} (Fin m) => (SegalGamma.segalEdge m β.down).map D.diagram)
    (fun β => hlegs β.down) y
  exact ((Equiv.piCongrLeft' (fun _ : ULift.{u + 1} (Fin m) => _) Equiv.ulift).bijective).comp hb

/-- A `Γ`-object whose image is isomorphic, in the homotopy category of diagrams, to a symmetric
monoidal object has levelwise weak equivalences as Segal maps. -/
theorem isSymmetricMonoidalComplete_of_iso
    (hL : SSet.IsLocalizationAt
      (fun t => levelwiseWeakEquivalences n (t : ComposableArrows (InftyNCat.{u} n) 1).hom) L)
    (D : SymmMonoidalObject C) (D₀ : SegalGamma ⥤ InftyNCat.{u} n)
    (η : (diagramFunctor SegalGamma L).obj D₀ ≅
      HomotopyCategory.mk (SSet.diagramVertex D.diagram)) :
    IsSymmetricMonoidalComplete (D₀ ⋙ ObjectProperty.ι _) := by
  let G : InftyNCat.{u} n ⥤ ((SSet.truncation 2).obj C).HomotopyCategory :=
    { obj := fun a => HomotopyCategory.mk (L.app _ (nerveEquiv.symm a))
      map := fun f => HomotopyCategory.homMk ((nerve.edgeMk f).map L).toTruncated
      map_id := fun a => by
        refine (congrArg (fun e => HomotopyCategory.homMk (SSet.Edge.toTruncated e))
          (SSet.Edge.ext (congrArg SSet.Edge.edge ((congrArg (·.map L) (nerve.edgeMk_id a)).trans
            (SSet.Edge.map_id (X := nerve _) _ L))))).trans ?_
        exact HomotopyCategory.homMk_id (V := (SSet.truncation 2).obj C) _
      map_comp := fun f g => (HomotopyCategory.homMk_comp_homMk
        (((nerve.nonempty_compStruct_iff _ _ _).2
          (rfl : f ≫ g = f ≫ g)).some.map L).toTruncated).symm }
  have : G.IsLocalization (levelwiseWeakEquivalences n) :=
    isLocalization_of_isLocalizationAt _ L hL G fun _ => rfl
  have : PreservesFiniteProducts G :=
    CategoryTheory.Localization.preservesFiniteProducts G (levelwiseWeakEquivalences n)
  refine ⟨⟨fun m => (D₀.obj m).property.1, fun m k => ?_⟩, fun m => (D₀.obj m).property⟩
  let f : ∀ β : Fin m, D₀.obj m ⟶ D₀.obj (1 : ℕ) :=
    fun β => D₀.map (SegalGamma.segalMorphism m β)
  suffices hs : levelwiseWeakEquivalences n (Pi.lift f) by
    have h : IsWeakEquivalence
        (((ObjectProperty.ι _).map (Pi.lift f) ≫ piComparison _ _).app k) := by
      rw [NatTrans.comp_app]
      exact (hs k.unop).comp (isWeakEquivalence_of_isIso _)
    rw [map_lift_piComparison] at h
    exact (isWeakEquivalence_pi_lift_app_iff _ _ k).1 h
  obtain ⟨h, hh⟩ := InfinityCat.TwoCells.exists_homMk_eq η.hom
  let h' : SSet.Edge (SSet.diagramVertex (plainMap SegalGamma D₀ ≫ L))
      (SSet.diagramVertex D.diagram) := h.ofEq (diagramObj_eq SegalGamma L D₀) rfl
  let value := fun x : (bigNerve.{u} SegalGamma) _⦋0⦌ =>
    mapHomotopyCategory ((SSet.truncation 2).map (SSet.evalAt C x))
  -- the components of the rectification
  let c : ∀ j : SegalGamma, G.obj (D₀.obj j) ⟶
      HomotopyCategory.mk (D.diagram.app _ (SegalGamma.vertex.{u + 1} j)) := fun j =>
    HomotopyCategory.homMk (((h'.map (SSet.evalAt C (SegalGamma.vertex j))).ofEq
      (SSet.evalAt_app_diagramVertex _ _) (SSet.evalAt_app_diagramVertex _ _)).ofEq
        (evalAt_vertex_diagramObj D₀ j) rfl).toTruncated
  have hc : ∀ j, IsIso (c j) := fun j => by
    have hi : IsIso ((value (SegalGamma.vertex j)).map
        (HomotopyCategory.homMk h.toTruncated)) := by
      rw [hh]
      exact ((value (SegalGamma.vertex j)).mapIso η).isIso_hom
    rw [← SSet.isInvertibleEdge_iff_isIso_homMk]
    exact (SSet.isInvertibleEdge_iff_isIso_homMk (h.map (SSet.evalAt C _))).2 hi
  let P : ∀ β : Fin m, HomotopyCategory.mk (V := (SSet.truncation 2).obj C)
      (D.diagram.app _ (SegalGamma.vertex.{u + 1} m)) ⟶
        HomotopyCategory.mk (D.diagram.app _ (SegalGamma.vertex.{u + 1} (1 : ℕ))) := fun β =>
    HomotopyCategory.homMk ((SegalGamma.segalEdge m β).map D.diagram).toTruncated
  have hsq : ∀ β, G.map (f β) ≫ c (1 : ℕ) = c m ≫ P β := fun β => by
    have hs := homMk_map_evalAt_comp h' (SegalGamma.segalEdge m β)
    refine InfinityCat.LocalizationExistence.comp_eq_of_edge_eq ?_ ?_ ?_ ?_ hs.symm
    · exact congrArg (L.app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl (by simp [f]; rfl))
    all_goals rfl
  have hM : ∀ Y, Function.Bijective
      fun (g : Y ⟶ G.obj (D₀.obj m)) => fun β => g ≫ G.map (f β) := by
    intro Y
    have hcomp : (fun (g : Y ⟶ G.obj (D₀.obj m)) => fun β => g ≫ G.map (f β)) =
        (fun t β => t β ≫ inv (c (1 : ℕ))) ∘ (fun g => fun β => g ≫ P β) ∘
          (· ≫ c m) := by
      funext g β
      simp [← reassoc_of% (hsq β)]
    rw [hcomp]
    exact (Function.Bijective.piMap fun _ => ((asIso (c (1 : ℕ))).symm.homToEquiv).bijective).comp
      ((bijective_comp_segalEdge D m Y).comp ((asIso (c m)).homToEquiv).bijective)
  have : IsIso (G.map (Pi.lift f)) :=
    isIso_of_bijective_comp _ _ (bijective_comp_map_pi_π G _) fun Y => by
    simp only [← G.map_comp, Pi.lift_π]
    exact hM Y
  exact mem_levelwiseWeakEquivalences_of_isIso_map G _

/-- **Rectification**: every symmetric monoidal object of a model is isomorphic, in the homotopy
category of diagrams, to the image of a symmetric monoidal complete n-fold Segal space. -/
theorem exists_rectification
    [(diagramFunctor SegalGamma L).IsLocalization
      ((levelwiseWeakEquivalences n).functorCategory SegalGamma)]
    (hL : SSet.IsLocalizationAt
      (fun t => levelwiseWeakEquivalences n (t : ComposableArrows (InftyNCat.{u} n) 1).hom) L)
    (D : SymmMonoidalObject C) :
    ∃ D₀ : SegalGamma ⥤ InftyNCat.{u} n,
      IsSymmetricMonoidalComplete (D₀ ⋙ ObjectProperty.ι _) ∧
        Nonempty ((diagramFunctor SegalGamma L).obj D₀ ≅
          HomotopyCategory.mk (SSet.diagramVertex D.diagram)) := by
  have := CategoryTheory.Localization.essSurj (diagramFunctor SegalGamma L)
    ((levelwiseWeakEquivalences n).functorCategory SegalGamma)
  let η := (diagramFunctor SegalGamma L).objObjPreimageIso
    (HomotopyCategory.mk (SSet.diagramVertex D.diagram))
  exact ⟨_, isSymmetricMonoidalComplete_of_iso hL D _ η, ⟨η⟩⟩

end CobordismGeneral.Models

end
