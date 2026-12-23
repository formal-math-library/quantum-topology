import Canon.AlgebraicTopology.Quasicategory.FullyFaithful
import Canon.InfinityCat.FullyFaithful
import Canon.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.CoreflectionRestrictionAdjoint
import Canon.Lemmas.InfinityCat.FullyFaithfulMapSpaces
import Canon.Lemmas.InfinityCat.FullyFaithfulPostcomp
import Canon.Lemmas.InfinityCat.InnerFactorisation
import Canon.Lemmas.InfinityCat.LeftAdjointImageTransfer
import Canon.Lemmas.InfinityCat.RepresentableExamples
import Canon.Lemmas.InfinityCat.UniversalArrowInitial
import Canon.Lemmas.Quasicategory.ChainColimit
import Canon.Lemmas.Quasicategory.MapSpace
import Canon.Lemmas.SSet.ComponentSubcomplex
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.CategoryTheory.SingleObj
import Mathlib.GroupTheory.Perm.Basic

/-!
# Tests for fully faithful functors between infinity-categories

* Between infinity-categories a functor is fully faithful exactly when its maps of mapping spaces
  are homotopy equivalences, or weak homotopy equivalences, as in the definition by the homotopy
  category enriched in spaces.
* Every map of simplicial sets extends to a functor between infinity-categories along inner anodyne
  maps, and whether it is fully faithful does not depend on the extension.  So inner anodyne maps
  are fully faithful; the inclusion of an inner horn is one, though the horn has no arrow between
  its outer vertices.
* Fully faithful functors compose.  A functor between infinity-categories is an equivalence exactly
  when it is fully faithful and essentially surjective, and fully faithful exactly when it is an
  equivalence onto the full subcategory of its values.
* Between nerves of categories a functor is fully faithful exactly when the functor of categories
  is full and faithful.
* Inclusions of full subcategories are fully faithful.
* Non-examples: collapsing an interval to a point, collapsing a group, and including the point
  into a group.
* The Kan complex of two-cocycles of `ℤ/2` has one morphism between any two objects up to
  homotopy, but its map to the point is not fully faithful: the higher homotopy counts.
-/

namespace InfinityCat.FullyFaithfulSanity

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite

attribute [local instance] SSet.ChainColimit.quasicategory_stdSimplex

variable {C D : SSet.{u}}

/-- An isomorphism is a homotopy equivalence. -/
theorem isHomotopyEquivalence_of_isIso {A B : SSet.{u}} (f : A ⟶ B) [IsIso f] :
    InfinityFoundations.IsHomotopyEquivalence f :=
  ⟨inv f, ⟨by rw [IsIso.hom_inv_id]; exact SSet.RelativeMorphism.Homotopy.refl _⟩,
    ⟨by rw [IsIso.inv_hom_id]; exact SSet.RelativeMorphism.Homotopy.refl _⟩⟩

/-- A map that is bijective on maps from every simplicial set is an isomorphism. -/
theorem isIso_of_bijective {A B : SSet.{u}} (f : A ⟶ B)
    (h : ∀ Z : SSet.{u}, Function.Bijective fun g : Z ⟶ A => g ≫ f) : IsIso f := by
  obtain ⟨g, hg⟩ := (h B).2 (𝟙 B)
  refine ⟨g, (h A).1 ?_, hg⟩
  change (f ≫ g) ≫ f = 𝟙 A ≫ f
  exact (Category.assoc _ _ _).trans
    ((congrArg (f ≫ ·) hg).trans ((Category.comp_id f).trans (Category.id_comp f).symm))

/-- Between infinity-categories a functor is fully faithful exactly when it induces homotopy
equivalences of their own mapping spaces. -/
theorem isFullyFaithful_iff_isHomotopyEquivalence [Quasicategory C] [Quasicategory D] (F : C ⟶ D) :
    IsFullyFaithful F ↔
      ∀ x y : C _⦋0⦌, InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap F x y) :=
  isFullyFaithful_iff

/-- Between infinity-categories a functor is fully faithful exactly when all its maps of mapping
spaces are weak homotopy equivalences. -/
theorem isFullyFaithful_iff_isWeakEquivalence [Quasicategory C] [Quasicategory D] (F : C ⟶ D) :
    IsFullyFaithful F ↔
      ∀ x y : C _⦋0⦌, HigherCat.IsWeakEquivalence (mapSpaceMap F x y) :=
  isFullyFaithful_iff.trans (forall₂_congr fun x y =>
    haveI := underObjects.kanComplex_mapSpace (C := C) x y
    haveI := underObjects.kanComplex_mapSpace (C := D) (F.app _ x) (F.app _ y)
    ⟨fun h => InfinityCat.IsHomotopyEquivalence.isWeakEquivalence h,
      fun h => isHomotopyEquivalence_of_isWeakEquivalence h⟩)

/-- Between infinity-categories the notion is that of quasicategories stated with the spaces of
maps `SSet.homSpace`. -/
theorem isFullyFaithful_iff_quasicategory [Quasicategory C] [Quasicategory D] (F : C ⟶ D) :
    IsFullyFaithful F ↔ SSet.Quasicategory.IsFullyFaithful F :=
  isFullyFaithful_iff

/-- Every map of simplicial sets extends, along inner anodyne maps, to a functor between
infinity-categories. -/
theorem exists_extension (F : C ⟶ D) :
    ∃ (C' D' : SSet.{u}) (i : C ⟶ C') (j : D ⟶ D') (F' : C' ⟶ D'), Quasicategory C' ∧
      Quasicategory D' ∧ innerAnodyneExtensions i ∧ innerAnodyneExtensions j ∧
        i ≫ F' = F ≫ j := by
  let φ := MorphismProperty.factorizationData innerHornInclusions.{u}.rlp.llp
    innerHornInclusions.{u}.rlp (terminal.from D)
  have hD : Quasicategory φ.Z := (quasicategory_iff_of_isTerminal φ.p terminalIsTerminal).2 ⟨φ.hp⟩
  let ψ := MorphismProperty.factorizationData innerHornInclusions.{u}.rlp.llp
    innerHornInclusions.{u}.rlp (F ≫ φ.i)
  have : InnerFibration ψ.p := ⟨ψ.hp⟩
  exact ⟨ψ.Z, φ.Z, ψ.i, φ.i, ψ.p, quasicategory_of_innerFibration ψ.p, hD, ψ.hi, φ.hi, ψ.fac⟩

/-- Extending a map along inner anodyne maps does not change whether it is fully faithful, so it
does not matter which infinity-categories one takes. -/
theorem isFullyFaithful_iff_of_extension {A B : SSet.{u}} {F : C ⟶ D} {F' : A ⟶ B} {i : C ⟶ A}
    {j : D ⟶ B} (hi : innerAnodyneExtensions i) (hj : innerAnodyneExtensions j)
    (e : i ≫ F' = F ≫ j) : IsFullyFaithful F ↔ IsFullyFaithful F' := by
  obtain ⟨A', B', i', j', G, _, _, hi', hj', e'⟩ := exists_extension F'
  rw [isFullyFaithful_iff_of_innerAnodyne hi' hj' e',
    isFullyFaithful_iff_of_innerAnodyne (innerAnodyneExtensions.comp_mem _ _ hi hi')
      (innerAnodyneExtensions.comp_mem _ _ hj hj') (F' := G) (by
        rw [Category.assoc, e', reassoc_of% e])]
  refine ⟨fun h x y => ?_, fun h x y => h _ _⟩
  obtain ⟨x, rfl⟩ := exists_vertex_of_innerAnodyne hi x
  obtain ⟨y, rfl⟩ := exists_vertex_of_innerAnodyne hi y
  exact h x y

/-- The identity is fully faithful. -/
theorem isFullyFaithful_id (C : SSet.{u}) : IsFullyFaithful (𝟙 C) := by
  obtain ⟨C', -, i, -, -, _, -, hi, -, -⟩ := exists_extension (𝟙 C)
  refine ⟨C', C', i, i, 𝟙 C', ‹_›, ‹_›, hi, hi,
    (Category.comp_id i).trans (Category.id_comp i).symm, fun x y => ?_⟩
  have : IsIso (mapSpaceMap (𝟙 C') (i.app _ x) (i.app _ y)) := by
    rw [mapSpaceMap_id]
    exact inferInstanceAs (IsIso (𝟙 (C'.mapSpace _ _)))
  exact isHomotopyEquivalence_of_isIso _

/-- An inner anodyne map is fully faithful. -/
theorem isFullyFaithful_of_innerAnodyne {i : C ⟶ D} (hi : innerAnodyneExtensions i) :
    IsFullyFaithful i :=
  (isFullyFaithful_iff_of_extension hi (.of_isIso (𝟙 D)) rfl).2 (isFullyFaithful_id D)

/-- The inclusion of the inner horn in the triangle is fully faithful. -/
theorem isFullyFaithful_horn : IsFullyFaithful (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).ι :=
  isFullyFaithful_of_innerAnodyne (.horn_ι (by decide) (by decide))

/-- The simplicial sets of arrows of the horn and of the triangle, from the first vertex to the
last, are not homotopy equivalent: the horn has no such arrow. -/
theorem not_isHomotopyEquivalence_horn : ∃ x y, ¬ InfinityFoundations.IsHomotopyEquivalence
    (mapSpaceMap (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).ι x y) := by
  let v (a : Fin 3) : (Λ[2, 1] : SSet.{u}) _⦋0⦌ :=
    ⟨stdSimplex.obj₀Equiv.symm a, by rw [horn_obj_zero]; trivial⟩
  refine ⟨v 0, v 2, fun ⟨g, _⟩ => ?_⟩
  let e := mapSpace.edge ((mapSpace.isTerminalStdSimplex (n := 2) (a := 0) (b := 2)
    (by decide)).from Δ[0] ≫ g)
  obtain ⟨j, hj, hr⟩ := (mem_horn_iff_notMem_range e.edge.1 1).1 e.edge.2
  have h₀ := congrArg (fun s : (Λ[2, 1] : SSet.{u}) _⦋0⦌ => s.1 0) e.src_eq
  have h₁ := congrArg (fun s : (Λ[2, 1] : SSet.{u}) _⦋0⦌ => s.1 0) e.tgt_eq
  refine hr ?_
  fin_cases j
  · exact ⟨0, h₀⟩
  · exact absurd rfl hj
  · exact ⟨1, h₁⟩

/-- Fully faithful maps compose. -/
theorem isFullyFaithful_comp {E : SSet.{u}} {F : C ⟶ D} {G : D ⟶ E} (hF : IsFullyFaithful F)
    (hG : IsFullyFaithful G) : IsFullyFaithful (F ≫ G) := by
  obtain ⟨D₁, E₁, j₁, k, G₁, _, _, hj₁, hk, eG⟩ := exists_extension G
  obtain ⟨C', D', i, j', F', _, _, hi, hj', eF⟩ := exists_extension (F ≫ j₁)
  have := hj' _ (mem_innerFibrations (terminal.from E₁))
  have sq : CommSq G₁ j' (terminal.from E₁) (terminal.from D') := ⟨terminal.hom_ext _ _⟩
  have hj := innerAnodyneExtensions.comp_mem _ _ hj₁ hj'
  have eF' : i ≫ F' = F ≫ j₁ ≫ j' := by rw [eF, Category.assoc]
  have eG' : (j₁ ≫ j') ≫ sq.lift = G ≫ k := by rw [Category.assoc, sq.fac_left, eG]
  exact (isFullyFaithful_iff_of_extension hi hk (by
    rw [reassoc_of% eF', ← Category.assoc j₁, eG', Category.assoc])).2
      (isFullyFaithful_comp_of_quasicategory ((isFullyFaithful_iff_of_extension hi hj eF').1 hF)
        ((isFullyFaithful_iff_of_extension hj hk eG').1 hG))

/-- The inclusion of a full subcategory is fully faithful. -/
theorem isFullyFaithful_fullSubcomplex (X : SSet.{u}) [Quasicategory X] (P : Set (X _⦋0⦌)) :
    IsFullyFaithful (fullSubcomplex X P).ι := isFullyFaithful_iff.2 fun x y => by
  have h : IsIso (mapSpaceMap (fullSubcomplex X P).ι x y) := isIso_of_bijective _ fun Z =>
    ⟨fun g g' h => mapSpace.hom_ext ((cancel_mono (fullSubcomplex X P).ι).1
      ((arrows_comp_mapSpaceMap _ g).symm.trans
        ((congrArg mapSpace.arrows h).trans (arrows_comp_mapSpaceMap _ g')))),
    fun g => by
      have h₀ := mapSpace.lift_const_zero_comp_arrows g
      have h₁ := mapSpace.lift_const_one_comp_arrows g
      have hr : Subcomplex.range (mapSpace.arrows g) ≤ fullSubcomplex X P := by
        rintro Δ _ ⟨⟨t, z⟩, rfl⟩ v
        refine Set.mem_of_eq_of_mem (NatTrans.naturality_apply (mapSpace.arrows g) v.op
          (show (Δ[1] ⊗ Z : SSet.{u}).obj Δ from (t, z))).symm ?_
        obtain ⟨i, hi⟩ := stdSimplex.obj₀Equiv.symm.surjective ((Δ[1] : SSet.{u}).map v.op t)
        change (mapSpace.arrows g).app _ ((Δ[1] : SSet.{u}).map v.op t, Z.map v.op z) ∈ P
        rw [← hi]
        fin_cases i
        · exact Set.mem_of_eq_of_mem (congrArg (fun φ => φ.app _ (Z.map v.op z)) h₀)
            (by simpa using x.2 (𝟙 _))
        · exact Set.mem_of_eq_of_mem (congrArg (fun φ => φ.app _ (Z.map v.op z)) h₁)
            (by simpa using y.2 (𝟙 _))
      refine ⟨mapSpace.ofArrows (Subcomplex.lift (mapSpace.arrows g) hr) ?_ ?_,
        mapSpace.hom_ext ?_⟩
      · exact (cancel_mono (fullSubcomplex X P).ι).1 (by
          rw [Category.assoc, Subcomplex.lift_ι, h₀, const_comp])
      · exact (cancel_mono (fullSubcomplex X P).ι).1 (by
          rw [Category.assoc, Subcomplex.lift_ι, h₁, const_comp])
      · exact (arrows_comp_mapSpaceMap _ _).trans ((congrArg (· ≫ _)
          (mapSpace.arrows_ofArrows _ _ _)).trans (Subcomplex.lift_ι _ _))⟩
  exact isHomotopyEquivalence_of_isIso _

/-- A functor between infinity-categories is an equivalence exactly when it is fully faithful and
every object of its target is equivalent to the image of an object. -/
theorem isEquivalence_iff_isFullyFaithful [Quasicategory C] [Quasicategory D] (F : C ⟶ D) :
    IsEquivalence F ↔ IsFullyFaithful F ∧
      ∀ d : D _⦋0⦌, ∃ (c : C _⦋0⦌) (e : Edge (F.app _ c) d), IsInvertibleEdge e :=
  ⟨fun h => ⟨h.isFullyFaithful_mapSpace, fun d =>
    have ⟨_, _, G, _, H, h₀, h₁, hH⟩ := h
    ⟨G.app _ d, MapEdge.component H h₀ h₁ d, isInvertibleEdge_of_edge_eq
      (f := Edge.mk' (SSet.yonedaEquiv (lift (const d) (𝟙 Δ[1]) ≫ H))) rfl (hH d)⟩⟩,
    fun h => isEquivalence_of_isFullyFaithful h.1.toQuasicategory fun d =>
      have ⟨c, _, he⟩ := h.2 d
      ⟨c, exists_isInvertibleEdge_symm he⟩⟩

/-- A functor between infinity-categories is fully faithful exactly when it is an equivalence onto
the full subcategory of its values. -/
theorem isFullyFaithful_iff_isEquivalence_lift [Quasicategory C] [Quasicategory D] (F : C ⟶ D) :
    IsFullyFaithful F ↔ IsEquivalence (Subcomplex.lift F (range_le_fullSubcomplex F
      (P := Set.range (F.app _)) Set.mem_range_self)) := by
  have hι := isFullInclusion_infinityCat_fullSubcomplex (Set.range (F.app (op ⦋0⦌)))
  have : Quasicategory (fullSubcomplex D (Set.range (F.app (op ⦋0⦌)))) :=
    quasicategory_fullSubcomplex _
  refine ⟨fun h => (isEquivalence_iff_isFullyFaithful _).2
    ⟨(isFullyFaithful_of_comp_fullInclusion hι ?_).toInfinityCat, fun d => ?_⟩, fun h => ?_⟩
  · rw [Subcomplex.lift_ι]
    exact h.toQuasicategory
  · obtain ⟨c, hc⟩ := (vertex_mem_fullSubcomplex_iff _).1 d.2
    obtain rfl : (Subcomplex.lift F (range_le_fullSubcomplex F
      (P := Set.range (F.app _)) Set.mem_range_self)).app _ c = d := Subtype.ext hc
    exact ⟨c, Edge.id _, isInvertibleEdge_id _⟩
  · rw [← Subcomplex.lift_ι F (range_le_fullSubcomplex F Set.mem_range_self)]
    exact isFullyFaithful_comp ((isEquivalence_iff_isFullyFaithful _).1 h).1
      (isFullyFaithful_fullSubcomplex D _)

section Nerve

variable {A B : Type u} [Category.{u} A] [Category.{u} B] (F : A ⥤ B)

/-- On vertices of mapping spaces the map of nerves is the action of the functor on arrows. -/
theorem edge_comp_mapSpaceMap {x y : (nerve A) _⦋0⦌} (g : Δ[0] ⟶ (nerve A).mapSpace x y) :
    mapSpace.edge (g ≫ mapSpaceMap (nerveMap F) x y) = (mapSpace.edge g).map (nerveMap F) := by
  refine Edge.ext ?_
  change yonedaEquiv (lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from _) ≫
    mapSpace.arrows (g ≫ mapSpaceMap (nerveMap F) x y)) = _
  rw [arrows_comp_mapSpaceMap, ← Category.assoc, yonedaEquiv_comp]
  rfl

/-- On morphisms the map of nerves is the functor. -/
theorem homEquiv_map_nerveMap {x y : (nerve A) _⦋0⦌} (e : (nerve A).Edge x y) :
    nerve.homEquiv (e.map (nerveMap F)) = F.map (nerve.homEquiv e) := by
  obtain ⟨f, rfl⟩ := nerve.homEquiv.symm.surjective e
  rw [Equiv.apply_symm_apply]
  refine nerve.homEquiv.symm.injective ?_
  rw [Equiv.symm_apply_apply]
  exact Edge.ext (nerveMap_app_mk₁ F f)

/-- The map of edges between two objects that a functor induces on nerves is bijective exactly
when the functor is bijective on morphisms between them. -/
theorem bijective_map_edge_iff (x y : (nerve A) _⦋0⦌) :
    Function.Bijective (fun e : (nerve A).Edge x y => e.map (nerveMap F)) ↔
      Function.Bijective (fun f : nerveEquiv x ⟶ nerveEquiv y => F.map f) := by
  have he : (fun e : (nerve A).Edge x y => nerve.homEquiv (e.map (nerveMap F))) =
      (fun f : nerveEquiv x ⟶ nerveEquiv y => F.map f) ∘ nerve.homEquiv :=
    funext fun e => homEquiv_map_nerveMap F e
  have h₁ := Function.Bijective.of_comp_iff (fun f : nerveEquiv x ⟶ nerveEquiv y => F.map f)
    (nerve.homEquiv (x := x) (y := y)).bijective
  constructor
  · intro h
    exact h₁.1 (he ▸ nerve.homEquiv.bijective.comp h)
  · intro h
    refine ⟨fun e e' hee => ?_, fun d => ?_⟩
    · exact (h₁.2 h).1 ((congrFun he e).symm.trans
        ((congrArg nerve.homEquiv hee).trans (congrFun he e')))
    · obtain ⟨e, hed⟩ := (h₁.2 h).2 (nerve.homEquiv d)
      exact ⟨e, nerve.homEquiv.injective ((congrFun he e).trans hed)⟩

/-- A homotopy between maps into a mapping space of a nerve does not move vertices. -/
theorem comp_eq_of_homotopy {x y : (nerve B) _⦋0⦌} {Z : SSet.{u}}
    {f g : Z ⟶ (nerve B).mapSpace x y} (H : Homotopy f g) (v : Δ[0] ⟶ Z) : v ≫ f = v ≫ g := by
  let e : Δ[1] ⟶ (nerve B).mapSpace x y :=
    lift (stdSimplex.isTerminalObj₀.from _ ≫ v) (𝟙 _) ≫ H.h
  have h := mapSpace.nerve_eq_from_comp e (stdSimplex.obj₀Equiv.symm 0)
  have hv : ∀ i : Fin 2, (const (stdSimplex.obj₀Equiv.symm i) : Δ[0] ⟶ Δ[1]) ≫ e =
      lift v (const (stdSimplex.obj₀Equiv.symm i)) ≫ H.h := fun i => by
    simp only [e, ← Category.assoc, comp_lift, Category.comp_id]
    rw [show (const (stdSimplex.obj₀Equiv.symm i) : Δ[0] ⟶ Δ[1]) ≫
      stdSimplex.isTerminalObj₀.from _ = 𝟙 _ from stdSimplex.isTerminalObj₀.hom_ext _ _,
      Category.id_comp]
  have h₀ : lift v (const (stdSimplex.obj₀Equiv.symm 0)) ≫ H.h = v ≫ f := by
    conv_rhs => rw [← Homotopy.h₀ H, ← Category.assoc]
    rfl
  have h₁ : lift v (const (stdSimplex.obj₀Equiv.symm 1)) ≫ H.h = v ≫ g := by
    conv_rhs => rw [← Homotopy.h₁ H, ← Category.assoc]
    rfl
  rw [← h₀, ← h₁, ← hv, ← hv]
  conv_rhs => rw [h]
  rw [← Category.assoc _ (stdSimplex.isTerminalObj₀.from _),
    show (const (stdSimplex.obj₀Equiv.symm 1) : Δ[0] ⟶ Δ[1]) ≫
      stdSimplex.isTerminalObj₀.from _ = 𝟙 _ from stdSimplex.isTerminalObj₀.hom_ext _ _,
    Category.id_comp]

/-- A map of nerves is fully faithful exactly when the functor is bijective on each set of
morphisms. -/
theorem isFullyFaithful_nerveMap_iff :
    IsFullyFaithful (nerveMap F) ↔ ∀ a b : A, Function.Bijective (fun f : a ⟶ b => F.map f) := by
  constructor
  · intro h a b
    let x : (nerve A) _⦋0⦌ := nerveEquiv.symm a
    let y : (nerve A) _⦋0⦌ := nerveEquiv.symm b
    obtain ⟨g, ⟨H⟩, ⟨K⟩⟩ := isFullyFaithful_iff.1 h x y
    have key : Function.Bijective (fun e : (nerve A).Edge x y => e.map (nerveMap F)) := by
      refine ⟨fun e e' he => ?_, fun d => ?_⟩
      · obtain ⟨v, rfl⟩ := mapSpace.edge_bijective.2 e
        obtain ⟨v', rfl⟩ := mapSpace.edge_bijective.2 e'
        have hv : v ≫ mapSpaceMap (nerveMap F) x y = v' ≫ mapSpaceMap (nerveMap F) x y :=
          mapSpace.edge_bijective.1
            ((edge_comp_mapSpaceMap F v).trans (he.trans (edge_comp_mapSpaceMap F v').symm))
        have hg := congrArg (· ≫ g) hv
        simp only [Category.assoc] at hg
        rw [comp_eq_of_homotopy H v, comp_eq_of_homotopy H v', Category.comp_id,
          Category.comp_id] at hg
        rw [hg]
      · obtain ⟨w, rfl⟩ := mapSpace.edge_bijective.2 d
        exact ⟨mapSpace.edge (w ≫ g), (edge_comp_mapSpaceMap F (w ≫ g)).symm.trans
          (congrArg mapSpace.edge ((Category.assoc _ _ _).trans
            ((comp_eq_of_homotopy K w).trans (Category.comp_id w))))⟩
    exact (bijective_map_edge_iff F x y).1 key
  · refine fun h => isFullyFaithful_iff.2 fun x y => ?_
    have hb := (bijective_map_edge_iff F x y).2 (h _ _)
    have hv : Function.Bijective fun v : Δ[0] ⟶ (nerve A).mapSpace x y =>
        v ≫ mapSpaceMap (nerveMap F) x y := by
      refine ⟨fun v v' hvv => mapSpace.edge_bijective.1 (hb.1 ?_), fun w => ?_⟩
      · exact ((edge_comp_mapSpaceMap F v).symm.trans (congrArg mapSpace.edge hvv)).trans
          (edge_comp_mapSpaceMap F v')
      · obtain ⟨e, he⟩ := hb.2 (mapSpace.edge w)
        obtain ⟨v, rfl⟩ := mapSpace.edge_bijective.2 e
        exact ⟨v, mapSpace.edge_bijective.1 ((edge_comp_mapSpaceMap F v).trans he)⟩
    have hm : ∀ m : ℕ, Function.Bijective fun g : Δ[m] ⟶ (nerve A).mapSpace x y =>
        g ≫ mapSpaceMap (nerveMap F) x y := by
      intro m
      let v₀ : (Δ[m] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
      refine ⟨fun g g' hgg => ?_, fun w => ?_⟩
      · rw [mapSpace.nerve_eq_from_comp g v₀, mapSpace.nerve_eq_from_comp g' v₀]
        refine congrArg _ (hv.1 ?_)
        exact (Category.assoc _ _ _).trans
          ((congrArg ((const v₀ : Δ[0] ⟶ Δ[m]) ≫ ·) hgg).trans (Category.assoc _ _ _).symm)
      · obtain ⟨v, hvw⟩ := hv.2 ((const v₀ : Δ[0] ⟶ Δ[m]) ≫ w)
        refine ⟨stdSimplex.isTerminalObj₀.from _ ≫ v, ?_⟩
        refine (Category.assoc _ _ _).trans ((congrArg _ hvw).trans ?_)
        exact (mapSpace.nerve_eq_from_comp w v₀).symm
    have : IsIso (mapSpaceMap (nerveMap F) x y) := by
      refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun Δ => ?_
      rw [isIso_iff_bijective]
      obtain ⟨⟨m⟩⟩ := Δ
      refine ⟨fun g g' hgg => yonedaEquiv.symm.injective ((hm m).1 ?_), fun w => ?_⟩
      · exact yonedaEquiv.injective (by
          rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          exact hgg)
      · obtain ⟨g, hg⟩ := (hm m).2 (yonedaEquiv.symm w)
        exact ⟨yonedaEquiv g, by
          rw [← yonedaEquiv_comp]
          exact (congrArg yonedaEquiv hg).trans (Equiv.apply_symm_apply _ _)⟩
    exact isHomotopyEquivalence_of_isIso _

/-- A map of nerves is fully faithful exactly when the functor is full and faithful. -/
theorem isFullyFaithful_nerveMap_iff_full_faithful :
    IsFullyFaithful (nerveMap F) ↔ F.Full ∧ F.Faithful := by
  rw [isFullyFaithful_nerveMap_iff]
  exact ⟨fun h => ⟨⟨(h _ _).2⟩, ⟨fun hfg => (h _ _).1 hfg⟩⟩,
    fun ⟨_, _⟩ a b => ⟨F.map_injective, F.map_surjective⟩⟩

end Nerve

/-- The mapping space of the one object of the nerve of a group with two elements has two
different vertices. -/
theorem exists_ne_vertex (x : (nerve (SingleObj (Equiv.Perm Bool))) _⦋0⦌) :
    ∃ v v' : Δ[0] ⟶ (nerve (SingleObj (Equiv.Perm Bool))).mapSpace x x, v ≠ v' := by
  obtain ⟨v, hv⟩ := mapSpace.edge_bijective.2
    ((nerve.homEquiv (x := x) (y := x)).symm (𝟙 _))
  obtain ⟨v', hv'⟩ := mapSpace.edge_bijective.2
    ((nerve.homEquiv (x := x) (y := x)).symm (Equiv.swap true false : Equiv.Perm Bool))
  refine ⟨v, v', fun h => ?_⟩
  have e := nerve.homEquiv.symm.injective (hv.symm.trans ((congrArg mapSpace.edge h).trans hv'))
  have e' : (1 : Equiv.Perm Bool) = Equiv.swap true false := e
  simpa using congrArg (fun m : Equiv.Perm Bool => m true) e'

/-- The map from the nerve of a group with two elements to the point is surjective on arrows but
not fully faithful. -/
theorem not_isFullyFaithful_collapse :
    ¬ IsFullyFaithful (stdSimplex.isTerminalObj₀.from (nerve (SingleObj (Equiv.Perm Bool)))) :=
  fun h => by
    let x : (nerve (SingleObj (Equiv.Perm Bool))) _⦋0⦌ := nerveEquiv.symm (SingleObj.star _)
    obtain ⟨g, ⟨H⟩, -⟩ := isFullyFaithful_iff.1 h x x
    obtain ⟨v, v', hne⟩ := exists_ne_vertex x
    refine hne ?_
    rw [← Category.comp_id v, ← Category.comp_id v', ← comp_eq_of_homotopy H v,
      ← comp_eq_of_homotopy H v', ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ g) ((mapSpace.isTerminalStdSimplex (n := 0) (le_refl 0)).hom_ext _ _)

/-- The inclusion of the one object of the nerve of a group with two elements is injective on
arrows but not fully faithful. -/
theorem not_isFullyFaithful_point :
    ¬ IsFullyFaithful (const (nerveEquiv.symm (SingleObj.star (Equiv.Perm Bool))) :
      Δ[0] ⟶ nerve (SingleObj (Equiv.Perm Bool))) := fun h => by
  let o : (Δ[0] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  obtain ⟨g, -, ⟨K⟩⟩ := isFullyFaithful_iff.1 h o o
  obtain ⟨v, v', hne⟩ := exists_ne_vertex _
  refine hne ?_
  rw [← Category.comp_id v, ← Category.comp_id v', ← comp_eq_of_homotopy K v,
    ← comp_eq_of_homotopy K v', ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) ((mapSpace.isTerminalStdSimplex (n := 0) (le_refl 0)).hom_ext _ _)

/-- The map from the interval to the point is bijective on arrows from a vertex to itself but not
fully faithful: no arrow goes back. -/
theorem not_isFullyFaithful_interval :
    ¬ IsFullyFaithful (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) := fun h => by
  obtain ⟨g, -, -⟩ :=
    isFullyFaithful_iff.1 h (stdSimplex.obj₀Equiv.symm 1) (stdSimplex.obj₀Equiv.symm 0)
  exact (mapSpace.isEmpty_hom_stdSimplex (n := 1) (a := 1) (b := 0) (by decide) 0).false
    ((mapSpace.isTerminalStdSimplex (n := 0) (le_refl 0)).from _ ≫ g)

universe w

/-- The map to the point of the Kan complex of two-cocycles of `ℤ/2` is bijective on homotopy
classes of arrows but not fully faithful: an object has a loop of endomorphisms. -/
theorem not_isFullyFaithful_loop :
    ¬ IsFullyFaithful
      (stdSimplex.isTerminalObj₀.from RepresentableExamples.K.{w}.op.op) := fun h => by
  have : RepresentableExamples.K.{w}.op.Quasicategory :=
    have := cocycleSpace.kanComplex (A := RepresentableExamples.Coeff.{w}) (n := 2)
    JoyalHorn.quasicategory_op
  have : RepresentableExamples.K.{w}.op.op.Quasicategory := JoyalHorn.quasicategory_op
  let o : RepresentableExamples.K.{w}.op.op _⦋0⦌ := RepresentableExamples.toK.inv.app _ 0
  obtain ⟨g, hg, -⟩ := isFullyFaithful_iff.1 h o o
  let v := (mapSpaceMap (stdSimplex.isTerminalObj₀.from RepresentableExamples.K.{w}.op.op) o o)
  obtain ⟨e, -⟩ := MapSpace.exists_vertexEdge_eq (Edge.id o)
  have hv : v = SSet.const (v.app _ e) :=
    RepresentableExamples.eq_of_family_eq (stdSimplex.isTerminalObj₀.hom_ext _ _)
  obtain ⟨H⟩ := (MapSpace.nonempty_homotopy_iff (𝟙 _) (SSet.const (g.app _ (v.app _ e)))).2 <|
    ((MapSpace.nonempty_homotopy_iff _ _).1 hg).symm.trans <| congrArg MapSpace.cls
      ((congrArg (· ≫ g) hv).trans (const_comp ..))
  exact (RepresentableExamples.isEmpty_homotopy_id_const o _).false H

end InfinityCat.FullyFaithfulSanity
