import Canon.CobordismProgram.Powers.Proofs.ComponentDiagrams
import Canon.CobordismProgram.Powers.Proofs.HomSpacesExp
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.StageComplete

/-!
# Families of arrows between maps

An arrow of the spaces of maps into a symmetric monoidal complete space is a map into a power.
It is invertible as soon as its values at the points of the source are: the degenerate arrows are,
at every index, a weak equivalence onto the components of the invertible ones.

## Main definitions and results

* `CobordismProgram.Powers.powerMaps`
* `CobordismProgram.Powers.isInvertibleEdge_of_π₀_eq_degeneracy`
* `CobordismProgram.Powers.isInvertibleEdge_homSpaces`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite

namespace CobordismProgram.Powers

open Canon Canon.GammaSpace
open Canon.MultiSimplicialSpace (directionFunctor)

attribute [local instance] Functor.functorCategoryMonoidalClosed

universe u

section Edges

variable {L : SimplicialSpace.{u}}

/-- Invertibility of an edge only depends on its component. -/
theorem isInvertibleEdge_congr {f g : (L _⦋1⦌) _⦋0⦌} (e : SSet.π₀.mk f = SSet.π₀.mk g)
    (h : L.IsInvertibleEdge f) : L.IsInvertibleEdge g := by
  obtain ⟨⟨s, z, hs, hz⟩, t, z', ht, hz'⟩ := h
  exact ⟨⟨s, z, hs.trans e, hz⟩, t, z', ht.trans e, hz'⟩

/-- An edge in the component of a degenerate one is invertible. -/
theorem isInvertibleEdge_of_π₀_eq_degeneracy {f : (L _⦋1⦌) _⦋0⦌} {z : (L _⦋0⦌) _⦋0⦌}
    (e : SSet.π₀.mk ((L.degeneracy ⦋1⦌).app _ z) = SSet.π₀.mk f) : L.IsInvertibleEdge f := by
  refine isInvertibleEdge_congr e ?_
  rw [show (L.degeneracy ⦋1⦌) = L.σ 0 from
    congrArg (fun g => L.map (Quiver.Hom.op g)) (Subsingleton.elim _ _)]
  exact L.isInvertibleEdge_σ z

/-- In a complete Segal space every invertible edge is in the component of a degenerate one. -/
theorem exists_π₀_eq_degeneracy (hL : L.IsCompleteSegalSpace) {f : (L _⦋1⦌) _⦋0⦌}
    (h : L.IsInvertibleEdge f) :
    SSet.π₀.mk f ∈ Set.range (SSet.mapπ₀ (L.degeneracy ⦋1⦌)) := by
  let x : (L.invertibleEdges : SSet) _⦋0⦌ := ⟨f, fun v => by
    rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ _ v) (𝟙 ⦋0⦌), op_id, Functor.map_id_apply]
    exact ⟨f, rfl, h⟩⟩
  obtain ⟨c, hc⟩ := hL.complete.bijective_mapπ₀.2 (SSet.π₀.mk x)
  refine ⟨c, ?_⟩
  have := congrArg (SSet.mapπ₀ L.invertibleEdges.ι) hc
  rw [← SSet.mapπ₀_comp_apply, SSet.mapπ₀_mk] at this
  refine Eq.trans (congrArg (fun g => SSet.mapπ₀ g c) ?_) this
  exact (congrArg (fun g => L.map (Quiver.Hom.op g)) (Subsingleton.elim _ _)).trans
    (SSet.Subcomplex.lift_ι _ _).symm

/-- In a complete Segal space the degenerate edges are a weak equivalence onto the components
they meet. -/
theorem isWeakEquivalence_componentsLift_range (hL : L.IsCompleteSegalSpace) :
    IsWeakEquivalence (componentsLift (Set.range (SSet.mapπ₀ (L.degeneracy ⦋1⦌)))
      (L.degeneracy ⦋1⦌) fun z => ⟨SSet.π₀.mk z, SSet.mapπ₀_mk _ z⟩) := by
  have hS : Set.range (SSet.mapπ₀ (L.degeneracy ⦋1⦌)) = L.invertibleSimplices ⦋1⦌ := by
    refine Set.Subset.antisymm ?_ fun c hc => ?_
    · rintro _ ⟨c, rfl⟩
      obtain ⟨z, rfl⟩ := c.mk_surjective
      rw [SSet.mapπ₀_mk]
      exact L.π₀_mk_degeneracy_mem _ z
    · obtain ⟨f, rfl, h⟩ : c ∈ L.invertibleClasses := by
        have := hc (𝟙 _)
        rwa [op_id, L.map_id, SSet.mapπ₀_id_apply] at this
      exact exists_π₀_eq_degeneracy hL h
  have key : ∀ (S : Set (SSet.π₀ (L _⦋1⦌))), S = L.invertibleSimplices ⦋1⦌ →
      ∀ h, IsWeakEquivalence (componentsLift S (L.degeneracy ⦋1⦌) h) := by
    rintro S rfl h
    exact hL.isWeakEquivalence_componentsLift_degeneracy ⦋1⦌
  exact key _ hS _

end Edges

variable {n : ℕ} (Z : GammaSpace.{0} n)

/-- The power of a diagram by a shape. -/
noncomputable abbrev shapePower (κ : MultiSimplex n) : GammaSpace.{0} n :=
  diagramExp (shape κ) Z

/-- The restriction of powers by shapes. -/
noncomputable abbrev shapePowerMap {κ' κ : MultiSimplex n} (g : κ' ⟶ κ) :
    shapePower Z κ ⟶ shapePower Z κ' :=
  (MonoidalClosed.pre (shapeMap g)).app Z

/-- Maps into a power by a shape are the spaces of maps out of the product. -/
noncomputable def powerMaps (X : GammaSpace.{0} n) (κ : MultiSimplex n) :
    mapSpace X (shapePower Z κ) ≅ (homSpaces X Z).obj (op κ) :=
  mapSpace.diagramExpIso (shape κ) X Z ≪≫ mapSpace.isoOfIso (β_ _ _) Z

/-- The correspondence respects restriction of the shapes. -/
theorem postcomp_comp_powerMaps (X : GammaSpace.{0} n) {κ' κ : MultiSimplex n} (g : κ' ⟶ κ) :
    mapSpace.postcomp X (shapePowerMap Z g) ≫ (powerMaps Z X κ').hom =
      (powerMaps Z X κ).hom ≫ (homSpaces X Z).map g.op := by
  change mapSpace.postcomp X (shapePowerMap Z g) ≫ (mapSpace.diagramExpIso (shape κ') X Z).hom ≫
      mapSpace.precomp (β_ (shape κ') X).inv Z =
    ((mapSpace.diagramExpIso (shape κ) X Z).hom ≫ mapSpace.precomp (β_ (shape κ) X).inv Z) ≫
      mapSpace.precomp (X ◁ shapeMap g) Z
  rw [reassoc_of% mapSpace.diagramExpIso_postcomp, Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  rw [← mapSpace.precomp_comp, ← mapSpace.precomp_comp]
  exact congrArg (mapSpace.precomp · Z) (BraidedCategory.braiding_inv_naturality_right _ _).symm

/-- The correspondence respects restriction of the source. -/
theorem precomp_comp_powerMaps {X' X : GammaSpace.{0} n} (x : X' ⟶ X) (κ : MultiSimplex n) :
    mapSpace.precomp x (shapePower Z κ) ≫ (powerMaps Z X' κ).hom =
      (powerMaps Z X κ).hom ≫ (homSpacesMap x Z).app (op κ) := by
  change mapSpace.precomp x (shapePower Z κ) ≫ (mapSpace.diagramExpIso (shape κ) X' Z).hom ≫
      mapSpace.precomp (β_ (shape κ) X').inv Z =
    ((mapSpace.diagramExpIso (shape κ) X Z).hom ≫ mapSpace.precomp (β_ (shape κ) X).inv Z) ≫
      mapSpace.precomp (x ▷ shape κ) Z
  rw [reassoc_of% mapSpace.diagramExpIso_precomp, Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  rw [← mapSpace.precomp_comp, ← mapSpace.precomp_comp]
  exact congrArg (mapSpace.precomp · Z) (BraidedCategory.braiding_inv_naturality_left _ _).symm

/-- The values of a power by a shape, as spaces of maps out of corepresentable diagrams. -/
noncomputable def powerLevel (p : SegalGamma × (MultiSimplex n)ᵒᵖ) (κ : MultiSimplex n) :
    (shapePower Z κ).obj p ≅ (homSpaces (mapSpace.corep p) Z).obj (op κ) :=
  (mapSpace.evalCorep p _).symm ≪≫ powerMaps Z _ κ

/-- The identification of the values respects restriction of the shapes. -/
theorem app_comp_powerLevel (p : SegalGamma × (MultiSimplex n)ᵒᵖ) {κ' κ : MultiSimplex n}
    (g : κ' ⟶ κ) :
    (shapePowerMap Z g).app p ≫ (powerLevel Z p κ').hom =
      (powerLevel Z p κ).hom ≫ (homSpaces (mapSpace.corep p) Z).map g.op := by
  rw [← cancel_epi (mapSpace.evalCorep p (shapePower Z κ)).hom, powerLevel, powerLevel]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [← reassoc_of% mapSpace.postcomp_evalCorep, Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc,
    postcomp_comp_powerMaps]

variable {Z}

/-- The degenerate arrows of a power by shapes are, at every index, a weak equivalence onto the
components they meet. -/
theorem isWeakEquivalence_componentsLift_shapePowerMap
    (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace) (hZ' : IsInjectivelyFibrant Z) (i : Fin n)
    (k : MultiSimplex n) (p : SegalGamma × (MultiSimplex n)ᵒᵖ) :
    IsWeakEquivalence (componentsLift
      (imageComponents
        (shapePowerMap Z ((directionFunctor i k).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))) p)
      ((shapePowerMap Z ((directionFunctor i k).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))).app p)
      (π₀_mk_mem_imageComponents _ p)) := by
  let κ₀ := (directionFunctor i k).obj ⦋0⦌
  let κ₁ := (directionFunctor i k).obj ⦋1⦌
  let g : κ₁ ⟶ κ₀ := (directionFunctor i k).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
  let d := shapePowerMap Z g
  let L := (homSpaces (mapSpace.corep p) Z).direction i k
  have hL : L.IsCompleteSegalSpace :=
    isCompleteSegalSpace_direction_homSpaces hZ hZ' (mapSpace.corep p) i k
  have : SSet.KanComplex ((shapePower Z κ₁).obj p) :=
    (isInjectivelyFibrant_diagramExp (shape κ₁) hZ').kanComplex_obj p
  have : SSet.KanComplex (L _⦋1⦌) := hL.isKan _
  let e₁ : (shapePower Z κ₁).obj p ⟶ L _⦋1⦌ := (powerLevel Z p κ₁).hom
  let e₀ : (shapePower Z κ₀).obj p ⟶ L _⦋0⦌ := (powerLevel Z p κ₀).hom
  have he : d.app p ≫ e₁ = e₀ ≫ L.degeneracy ⦋1⦌ := app_comp_powerLevel Z p g
  have he₁ : IsWeakEquivalence e₁ := IsWeakEquivalence.of_isIso (powerLevel Z p κ₁).hom
  have he₀ : IsWeakEquivalence e₀ := IsWeakEquivalence.of_isIso (powerLevel Z p κ₀).hom
  have mem : ∀ c, c ∈ imageComponents d p ↔
      SSet.mapπ₀ e₁ c ∈ Set.range (SSet.mapπ₀ (L.degeneracy ⦋1⦌)) := fun c => by
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨SSet.mapπ₀ e₀ b, by
        rw [← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply, he]⟩
    · rintro ⟨b, hb⟩
      obtain ⟨b', rfl⟩ := he₀.bijective_mapπ₀.2 b
      refine ⟨b', he₁.bijective_mapπ₀.1 (Eq.trans ?_ hb)⟩
      rw [← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply, he]
  let a : (componentsSubcomplex ((shapePower Z κ₁).obj p) (imageComponents d p) : SSet) ⟶
      (componentsSubcomplex (L _⦋1⦌) (Set.range (SSet.mapπ₀ (L.degeneracy ⦋1⦌))) : SSet) :=
    componentsLift _ ((componentsSubcomplex _ (imageComponents d p)).ι ≫ e₁) fun x => by
      have := (mem _).1 (π₀_mk_mem_of_componentsSubcomplex (imageComponents d p) x)
      rw [SSet.mapπ₀_mk] at this
      exact this
  refine (IsWeakEquivalence.comp_iff_left
    (isWeakEquivalence_componentsLift he₁ mem (componentsLift_ι _ _ _) (a := a))).1 ?_
  have e : componentsLift (imageComponents d p) (d.app p) (π₀_mk_mem_imageComponents d p) ≫ a =
      e₀ ≫ componentsLift (Set.range (SSet.mapπ₀ (L.degeneracy ⦋1⦌))) (L.degeneracy ⦋1⦌)
        fun z => ⟨SSet.π₀.mk z, SSet.mapπ₀_mk _ z⟩ :=
    (cancel_mono (componentsSubcomplex (L _⦋1⦌)
      (Set.range (SSet.mapπ₀ (L.degeneracy ⦋1⦌)))).ι).1 (by
        simp only [a, Category.assoc]
        exact he)
  rw [e]
  exact he₀.comp (isWeakEquivalence_componentsLift_range hL)

/-- The value at a point of the map into a power that corresponds to an arrow is the restriction
of the arrow along the point. -/
theorem powerLevel_hom_app (X : GammaSpace.{0} n) (κ : MultiSimplex n) (u : X ⟶ shapePower Z κ)
    (p : SegalGamma × (MultiSimplex n)ᵒᵖ) (x : (X.obj p) _⦋0⦌) (xh : mapSpace.corep p ⟶ X)
    (hx : mapSpace.ofHom xh = (mapSpace.evalCorep p X).inv.app (op ⦋0⦌) x) :
    (powerLevel Z p κ).hom.app (op ⦋0⦌) ((u.app p).app _ x) =
      ((homSpacesMap xh Z).app (op κ)).app (op ⦋0⦌)
        ((powerMaps Z X κ).hom.app (op ⦋0⦌) (mapSpace.ofHom u)) := by
  have sq : u.app p ≫ (mapSpace.evalCorep p (shapePower Z κ)).inv =
      (mapSpace.evalCorep p X).inv ≫ mapSpace.postcomp (mapSpace.corep p) u := by
    rw [Iso.comp_inv_eq, Category.assoc, mapSpace.postcomp_evalCorep, Iso.inv_hom_id_assoc]
  have e₁ : (mapSpace.evalCorep p (shapePower Z κ)).inv.app (op ⦋0⦌) ((u.app p).app _ x) =
      mapSpace.ofHom (xh ≫ u) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app sq (op ⦋0⦌)) x).trans
      ((congrArg ((mapSpace.postcomp (mapSpace.corep p) u).app (op ⦋0⦌)) hx.symm).trans
        (mapSpace.postcomp_ofHom xh u))
  have e₂ := congrArg ((powerMaps Z (mapSpace.corep p) κ).hom.app (op ⦋0⦌))
    (mapSpace.precomp_ofHom xh u)
  have e₃ := ConcreteCategory.congr_hom
    (NatTrans.congr_app (precomp_comp_powerMaps Z xh κ) (op ⦋0⦌)) (mapSpace.ofHom u)
  rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply, mapSpace.precomp_ofHom, ← e₁] at e₃
  exact e₃

/-- A point of the components met, from an arrow of the spaces of maps out of a corepresentable
diagram in the component of a degenerate one. -/
theorem mem_imageComponents_of_powerLevel (i : Fin n) (k : MultiSimplex n)
    (p : SegalGamma × (MultiSimplex n)ᵒᵖ)
    (y : ((shapePower Z ((directionFunctor i k).obj ⦋1⦌)).obj p) _⦋0⦌)
    (h : SSet.π₀.mk (((powerLevel Z p _).hom).app (op ⦋0⦌) y) ∈ Set.range (SSet.mapπ₀
      (((homSpaces (mapSpace.corep p) Z).direction i k).degeneracy ⦋1⦌))) :
    SSet.π₀.mk y ∈ imageComponents
      (shapePowerMap Z ((directionFunctor i k).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))) p := by
  let L := (homSpaces (mapSpace.corep p) Z).direction i k
  let d := shapePowerMap Z ((directionFunctor i k).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))
  let e₁ : (shapePower Z ((directionFunctor i k).obj ⦋1⦌)).obj p ⟶ L _⦋1⦌ :=
    (powerLevel Z p _).hom
  let e₀ : (shapePower Z ((directionFunctor i k).obj ⦋0⦌)).obj p ⟶ L _⦋0⦌ :=
    (powerLevel Z p _).hom
  have he : d.app p ≫ e₁ = e₀ ≫ L.degeneracy ⦋1⦌ := app_comp_powerLevel Z p _
  have he₁ : IsWeakEquivalence e₁ := IsWeakEquivalence.of_isIso (powerLevel Z p _).hom
  have he₀ : IsWeakEquivalence e₀ := IsWeakEquivalence.of_isIso (powerLevel Z p _).hom
  obtain ⟨b, hb⟩ := h
  obtain ⟨b', rfl⟩ := he₀.bijective_mapπ₀.2 b
  have hb' : SSet.mapπ₀ e₁ (SSet.mapπ₀ (d.app p) b') = SSet.π₀.mk (e₁.app (op ⦋0⦌) y) := by
    rw [← SSet.mapπ₀_comp_apply, he, SSet.mapπ₀_comp_apply]
    exact hb
  exact ⟨b', he₁.bijective_mapπ₀.1 (hb'.trans (SSet.mapπ₀_mk e₁ y).symm)⟩

/-- Every arrow of the spaces of maps is given by a map into the power by its shape. -/
theorem exists_ofHom_powerMaps (X : GammaSpace.{0} n) (κ : MultiSimplex n)
    (η : ((homSpaces X Z).obj (op κ)) _⦋0⦌) :
    ∃ u : X ⟶ shapePower Z κ,
      (powerMaps Z X κ).hom.app (op ⦋0⦌) (mapSpace.ofHom u) = η := by
  obtain ⟨x, rfl⟩ :=
    ((isIso_iff_bijective ((powerMaps Z X κ).hom.app (op ⦋0⦌))).1 inferInstance).2 η
  obtain ⟨u, rfl⟩ := mapSpace.ofHom_surjective x
  exact ⟨u, rfl⟩

/-- A family of arrows between maps is invertible as soon as its values at the points of the
source are. -/
theorem isInvertibleEdge_homSpaces (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
    (hZ' : IsInjectivelyFibrant Z) (X : GammaSpace.{0} n) (i : Fin n) (k : MultiSimplex n)
    (η : (((homSpaces X Z).direction i k) _⦋1⦌) _⦋0⦌)
    (h : ∀ p (x : mapSpace.corep p ⟶ X),
      ((homSpaces (mapSpace.corep p) Z).direction i k).IsInvertibleEdge
        (((homSpacesMap x Z).app (op ((directionFunctor i k).obj ⦋1⦌))).app (op ⦋0⦌) η)) :
    ((homSpaces X Z).direction i k).IsInvertibleEdge η := by
  let κ₀ := (directionFunctor i k).obj ⦋0⦌
  let κ₁ := (directionFunctor i k).obj ⦋1⦌
  let g : κ₁ ⟶ κ₀ := (directionFunctor i k).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
  let d := shapePowerMap Z g
  have hM : ∀ κ, IsInjectivelyFibrant (shapePower Z κ) := fun κ =>
    isInjectivelyFibrant_diagramExp (shape κ) hZ'
  have hd := isWeakEquivalence_componentsLift_shapePowerMap hZ hZ' i k
  obtain ⟨u, hη⟩ := exists_ofHom_powerMaps (Z := Z) X κ₁ η
  have hv : ∀ p (x : (X.obj p) _⦋0⦌),
      SSet.π₀.mk ((u.app p).app _ x) ∈ imageComponents d p := fun p x => by
    obtain ⟨xh, hx⟩ := mapSpace.ofHom_surjective ((mapSpace.evalCorep p X).inv.app (op ⦋0⦌) x)
    refine mem_imageComponents_of_powerLevel i k p _ ?_
    rw [powerLevel_hom_app X κ₁ u p x xh hx, hη]
    exact exists_π₀_eq_degeneracy
      (isCompleteSegalSpace_direction_homSpaces hZ hZ' (mapSpace.corep p) i k) (h p xh)
  obtain ⟨c, hc⟩ := exists_π₀_eq_postcomp d (hM κ₀) (hM κ₁) hd u hv
  obtain ⟨φ, rfl⟩ := c.mk_surjective
  refine isInvertibleEdge_of_π₀_eq_degeneracy
    (z := (powerMaps Z X κ₀).hom.app (op ⦋0⦌) φ) ?_
  have := congrArg (SSet.mapπ₀ (powerMaps Z X κ₁).hom) hc
  rw [← SSet.mapπ₀_comp_apply, postcomp_comp_powerMaps, SSet.mapπ₀_mk, SSet.mapπ₀_mk, hη] at this
  exact this

end CobordismProgram.Powers
