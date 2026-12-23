import Canon.InfinityCat.AdjointableFamily
import Canon.Lemmas.InfinityCat.CoCartesianTransformationUnique
import Canon.Lemmas.InfinityCat.OrderedElementsAdjunction
import Canon.Lemmas.InfinityCat.NerveFibration
import Canon.Lemmas.InfinityCat.HomotopyIndexFibre
import Canon.Lemmas.InfinityCat.NerveQCat
import Canon.Lemmas.InfinityCat.PrLLimits.SliceFibration
import Canon.Lemmas.InfinityCat.TwoCellComponents
import Mathlib.CategoryTheory.SingleObj

/-!
# Tests for adjointable squares in families

A transport is the same as an associated functor with its transformation, and every coCartesian
fibration has one over every morphism.  For the family of partial orders of a functor `F` on a
thin category the transport along `f` is `F f` on elements, and the square of fibres over a
commutative square is left adjointable exactly when the monotone maps along the top and the
bottom have left adjoints with the Beck–Chevalley equality, and dually.  Families over
`{0 < 1}` and `{0 < 1 < 2}` show squares with and without these properties.  On the fibre
`B(ℤ/2)` over a point an automorphism of the identity is not a compatible transformation.
-/

namespace InfinityCat.AdjointableFamilySanity

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

attribute [local instance] TwoCells.homCategoryQCat

section General

variable {P : Type u} [Category.{v} P] {X : SSet.{max u v}} (p : X ⟶ nerve P) [InnerFibration p]

/-- A functor is the functor of a transport exactly when it is associated to the morphism. -/
theorem exists_transport_iff {a b : P} (f : a ⟶ b) (G : fibreQCat p a ⟶ fibreQCat p b) :
    (∃ t : Transport p f, t.functor = G) ↔ IsAssociatedFunctor p (nerve.edgeMk f) G.hom :=
  ⟨fun ⟨t, ht⟩ => ht ▸ ⟨t.homotopy, t.isCoCartesian, t.ι₀_homotopy, t.ι₁_homotopy⟩,
    fun ⟨h, h₁, h₂, h₃⟩ => ⟨⟨G, h, h₁, h₂, h₃⟩, rfl⟩⟩

/-- A coCartesian fibration has a transport along every morphism. -/
theorem nonempty_transport (hp : IsCoCartesianFibration p) {a b : P} (f : a ⟶ b) :
    Nonempty (Transport p f) := by
  obtain ⟨G, h, h₁, h₂, h₃⟩ := hp.exists_isAssociatedFunctor (nerve.edgeMk f)
  exact ⟨⟨ObjectProperty.homMk G, h, h₁, h₂, h₃⟩⟩

/-- For an index category with small hom-sets two transports along a morphism have naturally
equivalent functors. -/
theorem transport_unique {B : Type u} [Category.{0} B] {Y : SSet.{u}} (q : Y ⟶ nerve B)
    [InnerFibration q] (hq : IsCoCartesianFibration q) {a b : B} {f : a ⟶ b}
    (t t' : Transport q f) : AreNaturallyEquivalent t.functor.hom t'.functor.hom :=
  hq.areNaturallyEquivalent_transport (nerve.edgeMk f) t.isCoCartesian t'.isCoCartesian
    (t.ι₀_homotopy.trans t'.ι₀_homotopy.symm) t.ι₁_homotopy t'.ι₁_homotopy

end General

section Posets

open OrderedElements

variable {B : Type} [Category.{0} B] [Quiver.IsThin B] {F : B ⥤ PartOrd.{0}}

local instance innerFibration_π : InnerFibration (nerveMap (π F)) :=
  (OrderedElements.isCoCartesianFibration_nerveMap_π F).1

/-- The transport along `f` is `F f` on elements. -/
theorem elementMap_transport {a b : B} {f : a ⟶ b} (t : Transport (nerveMap (π F)) f)
    (x : F.obj a) :
    elementMap (F := F) (a := a) (b := b) t.functor x = F.map f x :=
  elementMap_of_isAssociatedFunctor
    ⟨t.homotopy, t.isCoCartesian, t.ι₀_homotopy, t.ι₁_homotopy⟩ x

/-- The two composites around a commutative square are isomorphic by a compatible
transformation. -/
theorem exists_compatible {i j k l : B} {top : i ⟶ j} {left : i ⟶ k} {right : j ⟶ l}
    {bottom : k ⟶ l} (G : Transport (nerveMap (π F)) top) (U : Transport (nerveMap (π F)) left)
    (V : Transport (nerveMap (π F)) right) (G' : Transport (nerveMap (π F)) bottom) :
    ∃ α : G.functor ≫ V.functor ≅ U.functor ≫ G'.functor,
      IsCompatibleTransformation G U V G' α := by
  have h : ∀ x, elementMap (F := F) (a := i) (b := l) (G.functor ≫ V.functor) x =
      elementMap (F := F) (a := i) (b := l) (U.functor ≫ G'.functor) x := fun x => by
    refine (elementMap_comp (F := F) _ _ x).trans (Eq.trans ?_
      (elementMap_comp (F := F) _ _ x).symm)
    rw [elementMap_transport G, elementMap_transport V, elementMap_transport U,
      elementMap_transport G', map_map_apply, map_map_apply,
      Subsingleton.elim (top ≫ right) (left ≫ bottom)]
  obtain ⟨α⟩ := nonempty_iso_of_elementMap_eq (F := F) (a := i) (b := l) (G.functor ≫ V.functor)
    (U.functor ≫ G'.functor) h
  exact ⟨α, (subsingleton_hom_totalNerve (F := F) _ _).elim _ _⟩

/-- The square of fibres of a family of partial orders is left adjointable exactly when the
Beck–Chevalley equality holds for left adjoints of the top and the bottom maps. -/
theorem isLeftAdjointableAlong_iff {i j k l : B} (top : i ⟶ j) (left : i ⟶ k) (right : j ⟶ l)
    (bottom : k ⟶ l) :
    IsLeftAdjointableAlong (nerveMap (π F)) top left right bottom ↔
      ∃ (L : F.obj j → F.obj i) (L' : F.obj l → F.obj k), GaloisConnection L (F.map top) ∧
        GaloisConnection L' (F.map bottom) ∧ ∀ d, L' (F.map right d) = F.map left (L d) := by
  constructor
  · rintro ⟨G, U, V, G', α, -, L, L', adj, adj', hi⟩
    have hg := galoisConnection_of_adjunction (F := F) (a := i) (b := j) adj
    have hg' := galoisConnection_of_adjunction (F := F) (a := k) (b := l) adj'
    rw [funext (elementMap_transport G)] at hg
    rw [funext (elementMap_transport G')] at hg'
    refine ⟨_, _, hg, hg', fun d => ?_⟩
    have h := (isIso_iff_fibreElement (F := F) (a := j) (b := k) _).1 hi d
    rw [← elementMap_transport V, ← elementMap_transport U]
    exact ((elementMap_comp (F := F) _ _ d).symm.trans h).trans (elementMap_comp (F := F) _ _ d)
  · rintro ⟨L, L', hg, hg', heq⟩
    obtain ⟨G⟩ := nonempty_transport _ (OrderedElements.isCoCartesianFibration_nerveMap_π F) top
    obtain ⟨U⟩ := nonempty_transport _ (OrderedElements.isCoCartesianFibration_nerveMap_π F) left
    obtain ⟨V⟩ := nonempty_transport _ (OrderedElements.isCoCartesianFibration_nerveMap_π F) right
    obtain ⟨G'⟩ := nonempty_transport _ (OrderedElements.isCoCartesianFibration_nerveMap_π F) bottom
    obtain ⟨α, hα⟩ := exists_compatible G U V G'
    let L₁ : orderedFibre F j ⟶ orderedFibre F i := OrderedElements.fibreMap ⟨L, hg.monotone_l⟩
    let L₂ : orderedFibre F l ⟶ orderedFibre F k := OrderedElements.fibreMap ⟨L', hg'.monotone_l⟩
    have g₁ : GaloisConnection (elementMap L₁) (elementMap (F := F) (a := i) (b := j) G.functor) :=
      by rw [funext (elementMap_fibreMap _), funext (elementMap_transport G)]; exact hg
    have g₂ : GaloisConnection (elementMap L₂) (elementMap (F := F) (a := k) (b := l) G'.functor) :=
      by rw [funext (elementMap_fibreMap _), funext (elementMap_transport G')]; exact hg'
    refine ⟨G, U, V, G', α, hα, L₁, L₂, adjunctionOfGaloisConnection g₁,
      adjunctionOfGaloisConnection g₂,
      (isIso_iff_fibreElement (F := F) (a := j) (b := k) _).2 fun d => ?_⟩
    refine (elementMap_comp (F := F) _ _ d).trans (Eq.trans ?_
      (elementMap_comp (F := F) _ _ d).symm)
    rw [elementMap_transport V, elementMap_transport U, elementMap_fibreMap, elementMap_fibreMap]
    exact heq d

/-- The square of fibres of a family of partial orders is right adjointable exactly when the
Beck–Chevalley equality holds for right adjoints of the top and the bottom maps. -/
theorem isRightAdjointableAlong_iff {i j k l : B} (top : i ⟶ j) (left : i ⟶ k) (right : j ⟶ l)
    (bottom : k ⟶ l) :
    IsRightAdjointableAlong (nerveMap (π F)) top left right bottom ↔
      ∃ (R : F.obj j → F.obj i) (R' : F.obj l → F.obj k), GaloisConnection (F.map top) R ∧
        GaloisConnection (F.map bottom) R' ∧ ∀ d, F.map left (R d) = R' (F.map right d) := by
  constructor
  · rintro ⟨G, U, V, G', α, -, R, R', adj, adj', hi⟩
    have hg := galoisConnection_of_adjunction (F := F) (a := j) (b := i) adj
    have hg' := galoisConnection_of_adjunction (F := F) (a := l) (b := k) adj'
    rw [funext (elementMap_transport G)] at hg
    rw [funext (elementMap_transport G')] at hg'
    refine ⟨_, _, hg, hg', fun d => ?_⟩
    have h := (isIso_iff_fibreElement (F := F) (a := j) (b := k) _).1 hi d
    rw [← elementMap_transport V, ← elementMap_transport U]
    exact ((elementMap_comp (F := F) _ _ d).symm.trans h).trans (elementMap_comp (F := F) _ _ d)
  · rintro ⟨R, R', hg, hg', heq⟩
    obtain ⟨G⟩ := nonempty_transport _ (OrderedElements.isCoCartesianFibration_nerveMap_π F) top
    obtain ⟨U⟩ := nonempty_transport _ (OrderedElements.isCoCartesianFibration_nerveMap_π F) left
    obtain ⟨V⟩ := nonempty_transport _ (OrderedElements.isCoCartesianFibration_nerveMap_π F) right
    obtain ⟨G'⟩ := nonempty_transport _ (OrderedElements.isCoCartesianFibration_nerveMap_π F) bottom
    obtain ⟨α, hα⟩ := exists_compatible G U V G'
    let R₁ : orderedFibre F j ⟶ orderedFibre F i := OrderedElements.fibreMap ⟨R, hg.monotone_u⟩
    let R₂ : orderedFibre F l ⟶ orderedFibre F k := OrderedElements.fibreMap ⟨R', hg'.monotone_u⟩
    have g₁ : GaloisConnection (elementMap (F := F) (a := i) (b := j) G.functor) (elementMap R₁) :=
      by rw [funext (elementMap_fibreMap _), funext (elementMap_transport G)]; exact hg
    have g₂ : GaloisConnection (elementMap (F := F) (a := k) (b := l) G'.functor) (elementMap R₂) :=
      by rw [funext (elementMap_fibreMap _), funext (elementMap_transport G')]; exact hg'
    refine ⟨G, U, V, G', α, hα, R₁, R₂, adjunctionOfGaloisConnection g₁,
      adjunctionOfGaloisConnection g₂,
      (isIso_iff_fibreElement (F := F) (a := j) (b := k) _).2 fun d => ?_⟩
    refine (elementMap_comp (F := F) _ _ d).trans (Eq.trans ?_
      (elementMap_comp (F := F) _ _ d).symm)
    rw [elementMap_transport V, elementMap_transport U, elementMap_fibreMap, elementMap_fibreMap]
    exact heq d

end Posets

section Examples

open OrderedElements MonotoneNerve

/-- The family over `{0 < 1}` of the inclusion of the top element of `{0 < 1}`. -/
abbrev topFamily : Fin 2 ⥤ PartOrd.{0} :=
  ComposableArrows.mk₁ (PartOrd.ofHom pickTop)

/-- The family over `{0 < 1}` of the inclusion of the bottom element of `{0 < 1}`. -/
abbrev botFamily : Fin 2 ⥤ PartOrd.{0} :=
  ComposableArrows.mk₁ (PartOrd.ofHom pickBot)

/-- The family over `{0 < 1 < 2}` of the inclusion of the top element and the projection to a
point. -/
abbrev collapseFamily : Fin 3 ⥤ PartOrd.{0} :=
  ComposableArrows.mk₂ (PartOrd.ofHom pickTop) (PartOrd.ofHom collapse)

local instance innerFibration_π' {n : ℕ} {F : Fin n ⥤ PartOrd.{0}} :
    InnerFibration (nerveMap (π F)) :=
  (OrderedElements.isCoCartesianFibration_nerveMap_π F).1

/-- The square with sides `0 ⟶ 1`, `0 ⟶ 1` and identities commutes and the maps along its top and
bottom have left adjoints, but it is not left adjointable in the family of the top element. -/
theorem not_isLeftAdjointableAlong_topFamily :
    ¬ IsLeftAdjointableAlong (nerveMap (π topFamily)) (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
      (homOfLE (show (0 : Fin 2) ≤ 1 by decide)) (𝟙 1) (𝟙 1) := by
  intro h
  obtain ⟨L, L', -, hL', heq⟩ := (isLeftAdjointableAlong_iff _ _ _ _).1 h
  have h₀ : L' (0 : Fin 2) ≤ (0 : Fin 2) := (hL' (0 : Fin 2) (0 : Fin 2)).2 (le_refl (0 : Fin 2))
  exact absurd (le_of_eq_of_le (heq (0 : Fin 2)).symm h₀)
    (show ¬ (1 : Fin 2) ≤ 0 by decide)

/-- Followed by the projection to a point, it is left adjointable. -/
theorem isLeftAdjointableAlong_collapseFamily :
    IsLeftAdjointableAlong (nerveMap (π collapseFamily))
      (homOfLE (show (0 : Fin 3) ≤ 1 by decide)) (homOfLE (show (0 : Fin 3) ≤ 2 by decide))
      (homOfLE (show (1 : Fin 3) ≤ 2 by decide)) (𝟙 2) :=
  (isLeftAdjointableAlong_iff _ _ _ _).2 ⟨collapse, id, collapse_pickTop, fun _ _ => Iff.rfl,
    fun _ => Subsingleton.elim (α := PUnit.{1}) _ _⟩

/-- The identity square of the inclusion of the bottom element is right adjointable. -/
theorem isRightAdjointableAlong_botFamily :
    IsRightAdjointableAlong (nerveMap (π botFamily)) (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
      (𝟙 0) (𝟙 1) (homOfLE (show (0 : Fin 2) ≤ 1 by decide)) :=
  (isRightAdjointableAlong_iff _ _ _ _).2 ⟨collapse, collapse, pickBot_collapse, pickBot_collapse,
    fun _ => Subsingleton.elim (α := PUnit.{1}) _ _⟩

/-- It is not left adjointable: the inclusion of the bottom element has no left adjoint. -/
theorem not_isLeftAdjointableAlong_botFamily :
    ¬ IsLeftAdjointableAlong (nerveMap (π botFamily)) (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
      (𝟙 0) (𝟙 1) (homOfLE (show (0 : Fin 2) ≤ 1 by decide)) := by
  intro h
  obtain ⟨L, -, hL, -, -⟩ := (isLeftAdjointableAlong_iff _ _ _ _).1 h
  exact absurd ((hL (1 : Fin 2) PUnit.unit).1 le_rfl) (show ¬ (1 : Fin 2) ≤ 0 by decide)

/-- The square with sides `0 ⟶ 1`, `0 ⟶ 1` and identities is not right adjointable in the family
of the bottom element. -/
theorem not_isRightAdjointableAlong_botFamily :
    ¬ IsRightAdjointableAlong (nerveMap (π botFamily)) (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
      (homOfLE (show (0 : Fin 2) ≤ 1 by decide)) (𝟙 1) (𝟙 1) := by
  intro h
  obtain ⟨R, R', -, hR', heq⟩ := (isRightAdjointableAlong_iff _ _ _ _).1 h
  have h₀ : (1 : Fin 2) ≤ R' (1 : Fin 2) := (hR' (1 : Fin 2) (1 : Fin 2)).1 (le_refl (1 : Fin 2))
  exact absurd (le_of_le_of_eq h₀ (heq (1 : Fin 2)).symm)
    (show ¬ (1 : Fin 2) ≤ 0 by decide)

end Examples

section Twist

/-- The group of order two as a category with one object. -/
abbrev Involution : Type := SingleObj (Multiplicative (ZMod 2))

/-- The projection of the nerve of the group of order two to a point. -/
noncomputable def toPoint : nerve Involution ⟶ nerve (Discrete PUnit.{1}) :=
  nerveMap ((Functor.const Involution).obj ⟨PUnit.unit⟩)

local instance : InnerFibration toPoint := innerFibration_nerveMap _

/-- The automorphism of the identity given by the involution. -/
def twist : 𝟭 Involution ⟶ 𝟭 Involution where
  app _ := (Multiplicative.ofAdd (1 : ZMod 2) : Multiplicative (ZMod 2))
  naturality _ _ m := mul_comm (Multiplicative.ofAdd (1 : ZMod 2)) (show Multiplicative (ZMod 2) from m)

/-- The point. -/
abbrev star : Discrete PUnit.{1} := ⟨PUnit.unit⟩

/-- Invertibility of an edge only depends on its `1`-simplex. -/
theorem isInvertibleEdge_of_simplex_eq {X : SSet.{0}} {x y x' y' : X _⦋0⦌} {f : Edge x y}
    {f' : Edge x' y'} (h : f.edge = f'.edge) (hf : IsInvertibleEdge f) : IsInvertibleEdge f' := by
  obtain rfl : x = x' := by rw [← f.src_eq, h, f'.src_eq]
  obtain rfl : y = y' := by rw [← f.tgt_eq, h, f'.tgt_eq]
  obtain rfl : f = f' := Edge.ext h
  exact hf

/-- A component of a restricted homotopy. -/
theorem lift_whiskerRight_const {K L X : SSet.{0}} (g : K ⟶ L) (k : K _⦋0⦌) (H : L ⊗ Δ[1] ⟶ X) :
    lift (SSet.const k) (𝟙 Δ[1]) ≫ g ▷ Δ[1] ≫ H =
      lift (SSet.const (g.app _ k)) (𝟙 Δ[1]) ≫ H := by
  rw [← Category.assoc, lift_whiskerRight, SSet.const_comp]

/-- The fibre over the point is everything. -/
noncomputable def fill : nerve Involution ⟶
    (fibre toPoint (nerveEquiv.symm star) : SSet.{0}) :=
  Subcomplex.lift (𝟙 _) (by
    rintro ⟨n⟩ _ ⟨σ, rfl⟩
    refine (Subcomplex.mem_ofSimplex_obj_iff (nerveEquiv.symm star)
      (m := op n) (toPoint.app (op n) σ)).2 ⟨SimplexCategory.const _ ⦋0⦌ 0, ?_⟩
    exact CategoryTheory.Functor.ext (fun i => Subsingleton.elim (α := Discrete PUnit.{1}) _ _)
      fun _ _ _ => Subsingleton.elim _ _)

/-- The constant transport along the identity of the point. -/
noncomputable def stay : Transport toPoint (𝟙 star) where
  functor := 𝟙 _
  homotopy := fst _ _ ≫ (fibreInclusion toPoint star).hom
  isCoCartesian := ⟨hom_ext_of_app_one fun e => CategoryTheory.Functor.ext
      (fun i => Subsingleton.elim (α := Discrete PUnit.{1}) _ _) fun _ _ _ => Subsingleton.elim _ _,
    fun k => (congrArg (IsCoCartesianEdge toPoint)
      (component_fst_comp (fibreInclusion toPoint star).hom k)).mpr
        (isCoCartesianEdge_degenerate _)⟩
  ι₀_homotopy := ι₀_fst_assoc _ _
  ι₁_homotopy := (ι₁_fst_assoc _ _).trans (by rfl)

/-- Not every invertible transformation between the composites is compatible: on the fibre
`B(ℤ/2)` over a point the involution gives a natural automorphism of the identity that is not. -/
theorem exists_not_isCompatibleTransformation :
    ∃ (G U V G' : Transport toPoint (𝟙 star))
      (α : G.functor ≫ V.functor ≅ U.functor ≫ G'.functor),
      ¬ IsCompatibleTransformation G U V G' α := by
  let ι := (fibre toPoint (nerveEquiv.symm star)).ι
  let h : (fibreQCat toPoint star).obj ⊗ Δ[1] ⟶ (fibreQCat toPoint star).obj :=
    (ι ▷ Δ[1] ≫ nerveHomotopy twist) ≫ fill
  have hι : ι ≫ fill = 𝟙 _ := (cancel_mono ι).1 (by rw [Category.assoc]; rfl)
  have hN : nerveMap (𝟭 Involution) = 𝟙 (nerve Involution) := rfl
  have h₀ : ι₀ ≫ h = (stay.functor ≫ stay.functor).hom := by
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ fill) ?_)).trans
      (hι.trans (Category.id_comp _).symm)
    exact (ι₀_comp_assoc ι (nerveHomotopy twist)).symm.trans
      ((congrArg (ι ≫ ·) ((ι₀_nerveHomotopy twist).trans hN)).trans (Category.comp_id _))
  have h₁ : ι₁ ≫ h = (stay.functor ≫ stay.functor).hom := by
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ fill) ?_)).trans
      (hι.trans (Category.id_comp _).symm)
    exact (ι₁_comp_assoc ι (nerveHomotopy twist)).symm.trans
      ((congrArg (ι ≫ ·) ((ι₁_nerveHomotopy twist).trans hN)).trans (Category.comp_id _))
  have hinv : IsInvertibleTransformation h := fun k => by
    refine isInvertibleEdge_of_simplex_eq ?_ (((isInvertibleTransformation_nerveHomotopy_iff twist).2
      (fun _ => inferInstance) (ι.app _ k)).map fill)
    exact ((congrArg SSet.yonedaEquiv (Category.assoc _ _ _).symm).trans
      (SSet.yonedaEquiv_comp _ _)).trans (congrArg (fill.app _)
        (congrArg SSet.yonedaEquiv (lift_whiskerRight_const ι k (nerveHomotopy twist)))) |>.symm
  have := TwoCells.isIso_twoCell (f := stay.functor ≫ stay.functor)
    (g := stay.functor ≫ stay.functor) h h₀ h₁ hinv
  refine ⟨stay, stay, stay, stay, @asIso _ _ _ _ (TwoCells.twoCell h h₀ h₁) this, fun hc => ?_⟩
  let k : (fibreQCat toPoint star).obj _⦋0⦌ := fill.app _ (nerveEquiv.symm (SingleObj.star _))
  have hk := congrArg (TwoCells.app · k) hc
  let F : ((truncation 2).obj (nerve Involution)).HomotopyCategory ⥤ Involution :=
    indexFunctor (𝟙 _)
  have hl := (TwoCells.app_comp stay.cell _ k).trans (congrArg (TwoCells.app stay.cell k ≫ ·)
    ((TwoCells.app_comp (Bicategory.whiskerLeft stay.functor stay.cell) _ k).trans
      (congrArg (TwoCells.app (Bicategory.whiskerLeft stay.functor stay.cell) k ≫ ·)
        ((TwoCells.app_comp
            (Bicategory.associator stay.functor stay.functor (fibreInclusion toPoint star)).inv
            (Bicategory.whiskerRight (TwoCells.twoCell h h₀ h₁) (fibreInclusion toPoint star))
            k).trans
          (congrArg (_ ≫ ·) ((TwoCells.app_whiskerRight _ (fibreInclusion toPoint star) k).trans
            (congrArg (HoCat.functor (fibreInclusion toPoint star)).map
              (TwoCells.app_twoCell h h₀ h₁ k))))))))
  have hr := (TwoCells.app_comp stay.cell _ k).trans (congrArg (TwoCells.app stay.cell k ≫ ·)
    (TwoCells.app_comp (Bicategory.whiskerLeft stay.functor stay.cell)
      (Bicategory.associator stay.functor stay.functor (fibreInclusion toPoint star)).inv k))
  have key := congrArg F.map ((hl.symm.trans hk).trans hr)
  erw [F.map_comp, F.map_comp, F.map_comp, F.map_comp, F.map_comp] at key
  have key' : F.map ((HoCat.functor (fibreInclusion toPoint star)).map
      (HoCat.component h h₀ h₁ k)) = 𝟙 _ := by
    refine (cancel_epi (F.map (TwoCells.app (Bicategory.associator stay.functor stay.functor
      (fibreInclusion toPoint star)).inv k))).1 (Eq.trans ?_ (Category.comp_id _).symm)
    exact (cancel_epi (F.map (TwoCells.app (Bicategory.whiskerLeft stay.functor stay.cell) k))).1
      ((cancel_epi (F.map (TwoCells.app stay.cell k))).1 key)
  let e : Edge _ _ := (TwoCells.componentEdge h h₀ h₁ k).map (fibreInclusion toPoint star).hom
  have he : arrowBelow (𝟙 (nerve Involution)) e = 𝟙 _ :=
    (indexFunctor_map (𝟙 (nerve Involution)) e).symm.trans
      ((congrArg F.map (Truncated.mapHomotopyCategory_homMk _ _).symm).trans key')
  have hedge : e.edge = ComposableArrows.mk₁ (twist.app (SingleObj.star _)) :=
    ((congrArg (fun f => (fill ≫ (fibreInclusion toPoint star).hom).app _ f)
      ((congrArg SSet.yonedaEquiv (lift_whiskerRight_const ι k (nerveHomotopy twist))).trans
        (component_nerveHomotopy twist (SingleObj.star _)))))
  have h2 := (mk₁_arrowBelow (𝟙 (nerve Involution)) e).trans hedge
  obtain ⟨_, _, h3⟩ := (mk₁_eq_mk₁_iff _ _).1 h2
  rw [he] at h3
  have h4 : (1 : Multiplicative (ZMod 2)) = (1 * Multiplicative.ofAdd 1) * 1 := h3
  exact absurd h4 (by decide)

end Twist

end InfinityCat.AdjointableFamilySanity
