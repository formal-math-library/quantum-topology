import Canon.Bridge.Proofs.HigherCat.InvertibleEdge
import Canon.FusionFieldTheory.Proofs.Core.Endpoints
import Canon.FusionFieldTheory.Proofs.Extension.ComponentHoms
import Canon.HigherFusion.GappedBoundary.BoundaryTheory
import Canon.HigherFusion.GappedBoundary.Proofs.RegularBoundary.RegularArrow
import Canon.Lemmas.HigherCat.HomSpaceFst
import Canon.Lemmas.HigherCat.LoopActionUnit
import Canon.TensorCat.TC.Presentation.Proofs.ZeroUniverse.CellArrows

/-!
# Nonzero 2-morphisms along maps of 3-uple simplicial spaces

A 2-morphism with a lift that has an endomorphism other than the identity has one over any
choice of equivalent ends.  So being nonzero is reflected by levelwise weak equivalences of
complete threefold Segal spaces and by inclusions of components which contain the 3-morphisms
between their 2-morphisms, and it is preserved by maps injective on the classes of these
endomorphisms.

## Main results

* `HigherFusion.isNonzeroTwoMorphism_of_map_weakEquivalence`
* `HigherFusion.isNonzeroTwoMorphism_of_map_componentInclusion`
* `HigherFusion.isNonzeroTwoMorphism_map`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open TensorCat TensorCat.TCPresentation FusionFieldTheory FusionFieldTheory.Core
open HigherCat.Bridge (π₀_mk_app_eq)
open FusionFieldTheory.ZeroUniverse (isCompleteNFoldSegal_curry_obj)
open CobordismLow.DualLink (IsComponentInclusion)

noncomputable section

namespace HigherFusion

section Arrows

variable {n : ℕ} {X Y : NUpleSimplicialSpace.{0} (n + 1)}

/-- A map sends the arrow underneath a point to the arrow underneath its image. -/
theorem homSpaceMapOfEq_comp_homSpaceArrow (f : X ⟶ Y) {x y : X.Obj} {x' y' : Y.Obj}
    (hx : objMap f x = x') (hy : objMap f y = y') :
    homSpaceMapOfEq f hx hy ≫ homSpaceArrow Y x' y' =
      homSpaceArrow X x y ≫ (curryMap f).app (op ⦋1⦌) := by
  subst hx hy
  exact NatTrans.ext (funext fun k => homSpaceMap_app_comp_fst f x y k)

/-- At a vertex of a level. -/
theorem homSpaceArrow_app_homSpaceMapOfEq (f : X ⟶ Y) {x y : X.Obj} {x' y' : Y.Obj}
    (hx : objMap f x = x') (hy : objMap f y = y') (K : (Fin n → SimplexCategory)ᵒᵖ)
    (v : ((X.homSpace x y).obj K) _⦋0⦌) :
    ((homSpaceArrow Y x' y').app K).app (op ⦋0⦌)
        (((homSpaceMapOfEq f hx hy).app K).app (op ⦋0⦌) v) =
      (((curryMap f).app (op ⦋1⦌)).app K).app (op ⦋0⦌)
        (((homSpaceArrow X x y).app K).app (op ⦋0⦌) v) :=
  congrArg (fun t => (t.app K).app (op ⦋0⦌) v) (homSpaceMapOfEq_comp_homSpaceArrow f hx hy)

/-- The two ends of a path lie in one component. -/
theorem π₀_mk_pathSpace_ev (Z : SSet.{0}) (d : (pathSpace Z) _⦋0⦌) :
    SSet.π₀.mk ((pathSpace.ev Z 0).app (op ⦋0⦌) d) =
      SSet.π₀.mk ((pathSpace.ev Z 1).app (op ⦋0⦌) d) := by
  have he : ∀ i, SSet.yonedaEquiv.symm d ≫ pathSpace.ev Z i =
      SSet.const ((pathSpace.ev Z i).app (op ⦋0⦌) d) := fun i => by
    rw [SSet.yonedaEquiv_symm_zero, SSet.const_comp]
  obtain ⟨e⟩ := (pathSpace.exists_hom_iff_nonempty_edge _ _).1 ⟨_, he 0, he 1⟩
  exact SSet.π₀.sound e

/-- **Lifting points of spaces of arrows.** Along a levelwise weak equivalence a point of the
space of arrows between two objects of the target, with arrow in the component of the image of an
arrow of the source, comes from a point of the space of arrows between two objects of the source
with arrow in the component of that arrow, after moving its ends along paths. -/
theorem exists_span_lift (φ : X ⟶ Y) (hX : IsCompleteNFoldSegal X) (hY : IsCompleteNFoldSegal Y)
    (hφ : ∀ M, IsWeakEquivalence (φ.app M)) (K : (Fin n → SimplexCategory)ᵒᵖ)
    (p : ((X.curry _⦋1⦌).obj K) _⦋0⦌) (x' y' : Y.Obj) (v' : ((Y.homSpace x' y').obj K) _⦋0⦌)
    (hv' : SSet.π₀.mk (((homSpaceArrow Y x' y').app K).app (op ⦋0⦌) v') =
      SSet.π₀.mk ((((curryMap φ).app (op ⦋1⦌)).app K).app (op ⦋0⦌) p)) :
    ∃ (x y : X.Obj) (v : ((X.homSpace x y).obj K) _⦋0⦌) (W : NUpleSimplicialSpace.{0} n)
      (h₀ : W ⟶ Y.homSpace (objMap φ x) (objMap φ y)) (h₁ : W ⟶ Y.homSpace x' y')
      (w : (W.obj K) _⦋0⦌),
      IsCompleteNFoldSegal W ∧ (∀ M, IsWeakEquivalence (h₀.app M)) ∧
      (∀ M, IsWeakEquivalence (h₁.app M)) ∧
      SSet.π₀.mk ((h₁.app K).app (op ⦋0⦌) w) = SSet.π₀.mk v' ∧
      SSet.π₀.mk (((homSpaceMap φ x y).app K).app (op ⦋0⦌) v) =
        SSet.π₀.mk ((h₀.app K).app (op ⦋0⦌) w) ∧
      SSet.π₀.mk (((homSpaceArrow X x y).app K).app (op ⦋0⦌) v) = SSet.π₀.mk p := by
  obtain ⟨-, hs⟩ := objMap_bijective_of_isWeakEquivalence hX hY φ (hφ _)
  obtain ⟨x, hx⟩ := hs x'
  obtain ⟨y, hy⟩ := hs y'
  obtain ⟨γ, hγ₀, hγ₁⟩ := exists_pathUple_obj hY hx
  obtain ⟨δ, hδ₀, hδ₁⟩ := exists_pathUple_obj hY hy
  let h₀ := homSpaceMapOfEq (pathUple.ev Y 0) hγ₀ hδ₀
  let h₁ := homSpaceMapOfEq (pathUple.ev Y 1) hγ₁ hδ₁
  have w₀ := isWeakEquivalence_homSpaceMapOfEq_ev hY 0 hγ₀ hδ₀
  have w₁ := isWeakEquivalence_homSpaceMapOfEq_ev hY 1 hγ₁ hδ₁
  obtain ⟨c, hc⟩ := (w₁ K).bijective_mapπ₀.2 (SSet.π₀.mk v')
  induction c with | _ w
  have wφ := isWeakEquivalence_homSpaceMapOfEq_app φ (rfl : objMap φ x = objMap φ x)
    (rfl : objMap φ y = objMap φ y) (fun M => hX.2.1 M.unop) (fun M => hY.2.1 M.unop) hφ K
  obtain ⟨c, hc'⟩ := wφ.bijective_mapπ₀.2 (SSet.π₀.mk ((h₀.app K).app (op ⦋0⦌) w))
  induction c with | _ v
  refine ⟨x, y, v, _, h₀, h₁, w,
    isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_pathUple hY) γ δ, w₀, w₁, hc, hc', ?_⟩
  refine (hφ (op ((consFunctor n).obj (⦋1⦌, K.unop)))).bijective_mapπ₀.1 ?_
  refine Eq.trans ?_ hv'
  refine (congrArg SSet.π₀.mk (homSpaceArrow_app_homSpaceMapOfEq φ rfl rfl K v)).symm.trans ?_
  refine (π₀_mk_app_eq ((homSpaceArrow Y _ _).app K) hc').trans ?_
  refine (congrArg SSet.π₀.mk (homSpaceArrow_app_homSpaceMapOfEq _ hγ₀ hδ₀ K w)).trans
    ((π₀_mk_pathSpace_ev (Y.obj (op ((consFunctor n).obj (⦋1⦌, K.unop)))) _).trans ?_)
  refine (congrArg SSet.π₀.mk (homSpaceArrow_app_homSpaceMapOfEq _ hγ₁ hδ₁ K w)).symm.trans ?_
  exact π₀_mk_app_eq ((homSpaceArrow Y x' y').app K) hc

end Arrows

/-- The object `θ` has an endomorphism that is not its identity. -/
def HasEndo (Z : NUpleSimplicialSpace.{0} 1) (θ : Z.Obj) : Prop :=
  ∃ η : (Z.homSpace θ θ).Obj, ¬ IsEquivalentObj (Z.homSpace θ θ) η (Z.idHom θ)

/-- Along a levelwise weak equivalence an object has a nonidentity endomorphism exactly when its
image has one. -/
theorem hasEndo_iff_of_weakEquivalence {Z Z' : NUpleSimplicialSpace.{0} 1}
    (hZ : IsCompleteNFoldSegal Z) (hZ' : IsCompleteNFoldSegal Z') (φ : Z ⟶ Z')
    (hφ : ∀ M, IsWeakEquivalence (φ.app M)) {θ : Z.Obj} {θ' : Z'.Obj} (h : objMap φ θ = θ') :
    HasEndo Z θ ↔ HasEndo Z' θ' := by
  obtain ⟨hiff, hsurj⟩ := objMap_bijective_of_isWeakEquivalence
    (isCompleteNFoldSegal_homSpace hZ θ θ) (isCompleteNFoldSegal_homSpace hZ' θ' θ')
    (homSpaceMapOfEq φ h h)
    (isWeakEquivalence_homSpaceMapOfEq_app φ h h (fun M => hZ.2.1 M.unop)
      (fun M => hZ'.2.1 M.unop) hφ _)
  have hid := objMap_homSpaceMapOfEq_idHom φ h
  refine ⟨fun ⟨η, hη⟩ => ⟨_, fun e => hη ((hiff η _).1 (hid.symm ▸ e))⟩, fun ⟨η, hη⟩ => ?_⟩
  obtain ⟨η₀, h₀⟩ := hsurj η
  refine ⟨η₀, fun e => hη ?_⟩
  exact isEquivalentObj_trans_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace hZ' θ' θ')
    (isEquivalentObj_symm h₀) (hid ▸ (hiff η₀ _).2 e)

/-- Objects in one component have nonidentity endomorphisms together. -/
theorem hasEndo_congr {Z : NUpleSimplicialSpace.{0} 1} (hZ : IsCompleteNFoldSegal Z)
    {θ θ' : Z.Obj} (h : SSet.π₀.mk (X := Z.core) θ = SSet.π₀.mk θ') :
    HasEndo Z θ ↔ HasEndo Z θ' := by
  obtain ⟨γ, h₀, h₁⟩ :=
    exists_pathUple_obj hZ ((isEquivalentObj_iff_of_isCompleteNFoldSegal hZ θ θ').2 h)
  have hP := isCompleteNFoldSegal_pathUple hZ
  exact (hasEndo_iff_of_weakEquivalence hP hZ _
    (fun M => isWeakEquivalence_pathSpace_ev (Z.obj M) 0) h₀).symm.trans
      (hasEndo_iff_of_weakEquivalence hP hZ _
        (fun M => isWeakEquivalence_pathSpace_ev (Z.obj M) 1) h₁)

/-- A map injective on classes of endomorphisms of an object keeps nonidentity endomorphisms. -/
theorem HasEndo.map {Z Z' : NUpleSimplicialSpace.{0} 1} (hZ : IsCompleteNFoldSegal Z)
    (hZ' : IsCompleteNFoldSegal Z') (ψ : Z ⟶ Z') {θ : Z.Obj}
    (hinj : Function.Injective (SSet.mapπ₀ ((homSpaceMap ψ θ θ).app (op (zeroIndex 0)))))
    (h : HasEndo Z θ) : HasEndo Z' (objMap ψ θ) := by
  obtain ⟨η, hη⟩ := h
  refine ⟨objMap (homSpaceMap ψ θ θ) η, fun e => hη ?_⟩
  rw [← objMap_homSpaceMap_idHom] at e
  exact (isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace hZ θ θ) _ _).2
    (hinj ((isEquivalentObj_iff_of_isCompleteNFoldSegal
      (isCompleteNFoldSegal_homSpace hZ' _ _) _ _).1 e))

/-- The 1-morphism `p` is, up to a path, a morphism `θ` that has an endomorphism other than the
identity. -/
def HasEndoOver (Y : NUpleSimplicialSpace.{0} 2) (p : (Y.curry _⦋1⦌).Obj) : Prop :=
  ∃ (f g : Y.Obj) (θ : (Y.homSpace f g).Obj),
    SSet.π₀.mk (X := (Y.curry _⦋1⦌).core) (objMap (homSpaceArrow Y f g) θ) = SSet.π₀.mk p ∧
      HasEndo _ θ

/-- It depends on the component only. -/
theorem HasEndoOver.congr {Y : NUpleSimplicialSpace.{0} 2} {p q : (Y.curry _⦋1⦌).Obj}
    (h : HasEndoOver Y p)
    (e : SSet.π₀.mk (X := (Y.curry _⦋1⦌).core) p = SSet.π₀.mk q) : HasEndoOver Y q :=
  let ⟨f, g, θ, hp, hθ⟩ := h
  ⟨f, g, θ, hp.trans e, hθ⟩

/-- It is reflected by levelwise weak equivalences. -/
theorem HasEndoOver.of_weakEquivalence {Y Y' : NUpleSimplicialSpace.{0} 2}
    (hY : IsCompleteNFoldSegal Y) (hY' : IsCompleteNFoldSegal Y') (φ : Y ⟶ Y')
    (hφ : ∀ M, IsWeakEquivalence (φ.app M)) {p : (Y.curry _⦋1⦌).Obj}
    (h : HasEndoOver Y' (objMap ((curryMap φ).app (op ⦋1⦌)) p)) : HasEndoOver Y p := by
  obtain ⟨f', g', θ', hp, hθ⟩ := h
  obtain ⟨f, g, θ, W, h₀, h₁, w, hW, w₀, w₁, hw₁, hw₀, hθp⟩ :=
    exists_span_lift φ hY hY' hφ (op (zeroIndex 1)) p f' g' θ' hp
  have c' := isCompleteNFoldSegal_homSpace hY' f' g'
  have c₀ := isCompleteNFoldSegal_homSpace hY' (objMap φ f) (objMap φ g)
  refine ⟨f, g, θ, hθp, (hasEndo_iff_of_weakEquivalence (isCompleteNFoldSegal_homSpace hY f g) c₀
    (homSpaceMap φ f g) ?_ rfl).2 ((hasEndo_congr c₀ hw₀).2 ?_)⟩
  · exact isWeakEquivalence_homSpaceMapOfEq_app φ (rfl : objMap φ f = objMap φ f)
      (rfl : objMap φ g = objMap φ g) (fun M => hY.2.1 M.unop) (fun M => hY'.2.1 M.unop) hφ
  · exact (hasEndo_iff_of_weakEquivalence hW c₀ h₀ w₀ rfl).1
      ((hasEndo_iff_of_weakEquivalence hW c' h₁ w₁ rfl).2 ((hasEndo_congr c' hw₁).2 hθ))

/-- It is preserved by levelwise weak equivalences. -/
theorem HasEndoOver.map_weakEquivalence {Y Y' : NUpleSimplicialSpace.{0} 2}
    (hY : IsCompleteNFoldSegal Y) (hY' : IsCompleteNFoldSegal Y') (φ : Y ⟶ Y')
    (hφ : ∀ M, IsWeakEquivalence (φ.app M)) {p : (Y.curry _⦋1⦌).Obj}
    (h : HasEndoOver Y p) : HasEndoOver Y' (objMap ((curryMap φ).app (op ⦋1⦌)) p) := by
  obtain ⟨f, g, θ, hp, hθ⟩ := h
  refine ⟨objMap φ f, objMap φ g, objMap (homSpaceMap φ f g) θ, ?_, ?_⟩
  · exact (congrArg SSet.π₀.mk (homSpaceArrow_app_homSpaceMapOfEq φ rfl rfl _ θ)).trans
      (π₀_mk_app_eq (((curryMap φ).app (op ⦋1⦌)).app (op (zeroIndex 1))) hp)
  · exact (hasEndo_iff_of_weakEquivalence (isCompleteNFoldSegal_homSpace hY f g)
      (isCompleteNFoldSegal_homSpace hY' _ _) (homSpaceMap φ f g)
      (isWeakEquivalence_homSpaceMapOfEq_app φ (rfl : objMap φ f = objMap φ f)
        (rfl : objMap φ g = objMap φ g) (fun M => hY.2.1 M.unop) (fun M => hY'.2.1 M.unop) hφ)
      rfl).1 hθ

section Threefold

variable {X Y : NUpleSimplicialSpace.{0} 3} {p : ((X.curry _⦋1⦌).curry _⦋1⦌).Obj}

/-- A 2-morphism is nonzero exactly when it is, up to a path, a morphism with a nonidentity
endomorphism in a space of arrows. -/
theorem isNonzeroTwoMorphism_iff (hX : IsCompleteNFoldSegal X) :
    IsNonzeroTwoMorphism X p ↔ ∃ (a b : X.Obj) (u : ((oneHom X a b).curry _⦋1⦌).Obj),
      SSet.π₀.mk (X := ((X.curry _⦋1⦌).curry _⦋1⦌).core)
          (objMap ((curryMap (homSpaceArrow X a b)).app (op ⦋1⦌)) u) = SSet.π₀.mk p ∧
        HasEndoOver (oneHom X a b) u := by
  have hc : IsCompleteNFoldSegal ((X.curry _⦋1⦌).curry _⦋1⦌) :=
    isCompleteNFoldSegal_curry_obj (isCompleteNFoldSegal_curry_obj hX _) _
  constructor
  · rintro ⟨a, b, f, g, θ, hp, hθ⟩
    exact ⟨a, b, _, (isEquivalentObj_iff_of_isCompleteNFoldSegal hc _ _).1 hp, f, g, θ, rfl, hθ⟩
  · rintro ⟨a, b, u, hp, f, g, θ, hu, hθ⟩
    exact ⟨a, b, f, g, θ, (isEquivalentObj_iff_of_isCompleteNFoldSegal hc _ _).2
      ((π₀_mk_app_eq (((curryMap (homSpaceArrow X a b)).app (op ⦋1⦌)).app _) hu).trans hp), hθ⟩

/-- **Levelwise weak equivalences reflect nonzero 2-morphisms.** -/
theorem isNonzeroTwoMorphism_of_map_weakEquivalence (hX : IsCompleteNFoldSegal X)
    (hY : IsCompleteNFoldSegal Y) (φ : X ⟶ Y) (hφ : ∀ M, IsWeakEquivalence (φ.app M))
    (h : IsNonzeroTwoMorphism Y
      (objMap ((curryMap ((curryMap φ).app (op ⦋1⦌))).app (op ⦋1⦌)) p)) :
    IsNonzeroTwoMorphism X p := by
  obtain ⟨a', b', u', hp, hu⟩ := (isNonzeroTwoMorphism_iff hY).1 h
  obtain ⟨a, b, u, W, h₀, h₁, w, hW, w₀, w₁, hw₁, hw₀, hup⟩ :=
    exists_span_lift φ hX hY hφ (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1))) p a' b' u' hp
  have c := isCompleteNFoldSegal_homSpace hY (objMap φ a) (objMap φ b)
  refine (isNonzeroTwoMorphism_iff hX).2 ⟨a, b, u, hup,
    HasEndoOver.of_weakEquivalence (isCompleteNFoldSegal_homSpace hX a b) c
      (homSpaceMap φ a b) ?_ ?_⟩
  · exact isWeakEquivalence_homSpaceMapOfEq_app φ (rfl : objMap φ a = objMap φ a)
      (rfl : objMap φ b = objMap φ b) (fun M => hX.2.1 M.unop) (fun M => hY.2.1 M.unop) hφ
  · exact ((HasEndoOver.of_weakEquivalence hW (isCompleteNFoldSegal_homSpace hY a' b') h₁ w₁
      (hu.congr hw₁.symm)).map_weakEquivalence hW c h₀ w₀).congr hw₀.symm

/-- The ends of a point of a space of arrows whose arrow lies in components lie there. -/
theorem mem_range_ends {n : ℕ} {F X : NUpleSimplicialSpace.{0} (n + 1)} {ι : F ⟶ X}
    (hι : ∀ K, IsComponentInclusion (ι.app K)) (x y : X.Obj) (K : Fin n → SimplexCategory)
    (v : ((X.homSpace x y).obj (op K)) _⦋0⦌)
    (hv : (X.homSpaceFst x y K).app (op ⦋0⦌) v ∈ Set.range ((ι.app _).app (op ⦋0⦌))) :
    x ∈ Set.range ((ι.app (op (zeroIndex (n + 1)))).app (op ⦋0⦌)) ∧
      y ∈ Set.range ((ι.app (op (zeroIndex (n + 1)))).app (op ⦋0⦌)) := by
  have hmap : ∀ {L L' : (Fin (n + 1) → SimplexCategory)ᵒᵖ} (g : L ⟶ L') (z : (X.obj L) _⦋0⦌),
      z ∈ Set.range ((ι.app L).app (op ⦋0⦌)) →
        (X.map g).app (op ⦋0⦌) z ∈ Set.range ((ι.app L').app (op ⦋0⦌)) := by
    rintro L L' g _ ⟨z, rfl⟩
    exact ⟨(F.map g).app (op ⦋0⦌) z, congrArg (fun t => t.app (op ⦋0⦌) z) (ι.naturality g)⟩
  let w : zeroIndex (n + 1) ⟶ (consFunctor n).obj (⦋0⦌, K) := fun _ => SimplexCategory.const _ _ 0
  have hback : ∀ z : X.Obj, (X.map w.op).app (op ⦋0⦌)
      ((X.map (toZero ((consFunctor n).obj (⦋0⦌, K))).op).app (op ⦋0⦌) z) = z := fun z => by
    refine (congrArg (fun t => t.app (op ⦋0⦌) z) (X.map_comp (toZero _).op w.op)).symm.trans ?_
    rw [← op_comp, hom_zeroIndex_ext (w ≫ toZero _) (𝟙 _), op_id, X.map_id]
    rfl
  constructor
  · exact hback x ▸ hmap w.op _
      (((hι _).mem_range_of_π₀_eq (π₀_mk_source_homSpaceFst X x y K v)).1 (hmap _ _ hv))
  · exact hback y ▸ hmap w.op _
      (((hι _).mem_range_of_π₀_eq (π₀_mk_target_homSpaceFst X x y K v)).1 (hmap _ _ hv))

/-- **Inclusions of components with all 3-morphisms reflect nonzero 2-morphisms.** -/
theorem isNonzeroTwoMorphism_of_map_componentInclusion (hY : IsCompleteNFoldSegal Y)
    (hX : IsCompleteNFoldSegal X) (ι : X ⟶ Y) (hι : ∀ K, IsComponentInclusion (ι.app K))
    (hcart : ∀ (K : (Fin 1 → SimplexCategory)ᵒᵖ)
      (z : (((Y.curry.obj (op ⦋1⦌)).curry.obj (op ⦋1⦌)).obj K) _⦋0⦌),
      (∀ r : Fin 2, (((Y.curry.obj (op ⦋1⦌)).curry.map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ r).op).app K).app (op ⦋0⦌) z ∈
        Set.range ((((curryMap ((curryMap ι).app (op ⦋1⦌))).app (op ⦋0⦌)).app K).app (op ⦋0⦌))) →
      z ∈ Set.range ((((curryMap ((curryMap ι).app (op ⦋1⦌))).app (op ⦋1⦌)).app K).app (op ⦋0⦌)))
    (h : IsNonzeroTwoMorphism Y
      (objMap ((curryMap ((curryMap ι).app (op ⦋1⦌))).app (op ⦋1⦌)) p)) :
    IsNonzeroTwoMorphism X p := by
  obtain ⟨a', b', u', hp, f', g', θ', hu, η', hη⟩ := (isNonzeroTwoMorphism_iff hY).1 h
  let K₁ := (consFunctor 1).obj (⦋1⦌, zeroIndex 1)
  let t : ((oneHom Y a' b').curry _⦋1⦌).Obj := objMap (homSpaceArrow (oneHom Y a' b') f' g') θ'
  have hu' : (Y.homSpaceFst a' b' K₁).app (op ⦋0⦌) t ∈ Set.range
        ((ι.app (op ((consFunctor 2).obj (⦋1⦌, K₁)))).app (op ⦋0⦌)) :=
    ((hι _).mem_range_of_π₀_eq
      ((π₀_mk_app_eq ((homSpaceArrow Y a' b').app _) hu).trans hp)).2 ⟨p, rfl⟩
  obtain ⟨⟨a, rfl : objMap ι a = a'⟩, ⟨b, rfl : objMap ι b = b'⟩⟩ :=
    mem_range_ends hι a' b' _ _ hu'
  let ψ : oneHom X a b ⟶ oneHom Y (objMap ι a) (objMap ι b) := homSpaceMapOfEq ι rfl rfl
  have hψ := isComponentInclusion_homSpaceMapOfEq hι (rfl : objMap ι a = objMap ι a)
    (rfl : objMap ι b = objMap ι b)
  obtain ⟨⟨f, rfl : objMap ψ f = f'⟩, ⟨g, rfl : objMap ψ g = g'⟩⟩ :=
    mem_range_ends hψ f' g' (zeroIndex 1) θ'
      (mem_range_homSpaceMapOfEq hι rfl rfl _ _ hu')
  let χ : twoHom X f g ⟶ twoHom Y (objMap ψ f) (objMap ψ g) := homSpaceMapOfEq ψ rfl rfl
  have : IsIso χ := isIso_homSpaceMapOfEq_homSpaceMapOfEq hι hcart rfl rfl rfl rfl
  obtain ⟨θ, rfl⟩ : ∃ θ, objMap χ θ = θ' :=
    ⟨objMap (inv χ) θ', congrArg (fun t => objMap t θ') (IsIso.inv_hom_id χ)⟩
  refine (isNonzeroTwoMorphism_iff hX).2 ⟨a, b, objMap (homSpaceArrow (oneHom X a b) f g) θ,
    ?_, f, g, θ, rfl, (hasEndo_iff_of_weakEquivalence (isCompleteNFoldSegal_homSpace
      (isCompleteNFoldSegal_homSpace hX a b) f g) (isCompleteNFoldSegal_homSpace
      (isCompleteNFoldSegal_homSpace hY _ _) _ _) χ (fun M => isWeakEquivalence_of_isIso _) rfl).2
      ⟨η', hη⟩⟩
  have : SSet.KanComplex (Y.obj
      (op ((consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋1⦌, zeroIndex 1))))) := hY.2.1 _
  refine π₀_mk_eq_of_componentInclusion
    (hι (op ((consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋1⦌, zeroIndex 1))))) ?_
  refine Eq.trans ?_ ((π₀_mk_app_eq ((homSpaceArrow Y _ _).app _) hu).trans hp)
  refine congrArg SSet.π₀.mk ((homSpaceArrow_app_homSpaceMapOfEq ι rfl rfl _ _).symm.trans ?_)
  exact congrArg (((homSpaceArrow Y _ _).app _).app (op ⦋0⦌))
    (homSpaceArrow_app_homSpaceMapOfEq ψ rfl rfl _ θ).symm

/-- **Maps injective on endomorphisms of 2-morphisms preserve nonzero 2-morphisms.** -/
theorem isNonzeroTwoMorphism_map (hY : IsCompleteNFoldSegal Y) (φ : X ⟶ Y)
    (hinj : ∀ (a b : X.Obj) (f g : (oneHom X a b).Obj) (θ : (twoHom X f g).Obj),
      Function.Injective (SSet.mapπ₀ ((homSpaceMap (homSpaceMap (homSpaceMap φ a b) f g) θ θ).app
        (op (zeroIndex 0)))))
    (hX : IsCompleteNFoldSegal X) (h : IsNonzeroTwoMorphism X p) :
    IsNonzeroTwoMorphism Y (objMap ((curryMap ((curryMap φ).app (op ⦋1⦌))).app (op ⦋1⦌)) p) := by
  obtain ⟨a, b, u, hp, f, g, θ, hu, hθ⟩ := (isNonzeroTwoMorphism_iff hX).1 h
  refine (isNonzeroTwoMorphism_iff hY).2 ⟨objMap φ a, objMap φ b,
    objMap ((curryMap (homSpaceMap φ a b)).app (op ⦋1⦌))
      (objMap (homSpaceArrow (oneHom X a b) f g) θ), ?_,
    objMap (homSpaceMap φ a b) f, objMap (homSpaceMap φ a b) g,
    objMap (homSpaceMap (homSpaceMap φ a b) f g) θ, ?_, ?_⟩
  · refine (congrArg SSet.π₀.mk (homSpaceArrow_app_homSpaceMapOfEq φ rfl rfl _ _)).trans ?_
    exact π₀_mk_app_eq (((curryMap φ).app (op ⦋1⦌)).app _)
      ((π₀_mk_app_eq (((curryMap (homSpaceArrow X a b)).app (op ⦋1⦌)).app _) hu).trans hp)
  · exact congrArg SSet.π₀.mk (homSpaceArrow_app_homSpaceMapOfEq (homSpaceMap φ a b)
      (x := f) (y := g) rfl rfl (op (zeroIndex 1)) θ)
  · exact hθ.map (isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace hX a b) f g)
      (isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace hY (objMap φ a) (objMap φ b))
        (objMap (homSpaceMap φ a b) f) (objMap (homSpaceMap φ a b) g))
      (homSpaceMap (homSpaceMap φ a b) f g) (hinj a b f g θ)

end Threefold

end HigherFusion
