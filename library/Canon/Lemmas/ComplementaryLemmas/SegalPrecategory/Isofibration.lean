import Canon.AlgebraicTopology.Quasicategory.InnerFibration
import Canon.Lemmas.ComplementaryLemmas.SegalPrecategory.CoherentEquivalence
import Canon.Lemmas.ComplementaryLemmas.SegalPrecategory.Lifting

/-!
# Weak equivalences of Segal precategories and functors to a category

Maps from a simplicial space `X` to the levelwise discrete nerve of a category `C` are maps from the
row of vertices of `X` to the nerve of `C` (`rowMap`), that is functors to `C` from the homotopy
category of this row (`toCat`).  Suppose that `i : A ⟶ B` induces a coherent equivalence of the
simplicial sets of such maps.  Then

* `exists_extension`: every map from `A` is the restriction of a map from `B`, up to a natural
  isomorphism;
* `exists_iso`: two maps from `B` that agree on `A` are naturally isomorphic, by an isomorphism that
  is an identity on the objects of `A`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial SSet
  Opposite SSet.DiscreteBisimplicial SimplicialObject
open SSet.Truncated.HomotopyCategory (mk homMk descOfTruncation)

namespace ComplementaryLemmas.SegalPrecategory

section HomotopyCategory

variable {C D : Type} [SmallCategory C] [SmallCategory D] {E K : SSet.{0}}

/-- The functor from the homotopy category of `K` given by a map from `K` to a nerve. -/
def toCat (φ : K ⟶ nerve C) : ((truncation 2).obj K).HomotopyCategory ⥤ C :=
  descOfTruncation ((truncation 2).map φ)

/-- The image of an edge under the nerve of a functor is the edge of the image of its morphism. -/
theorem homEquiv_map_nerveMap (F : C ⥤ D) {x y : (nerve C) _⦋0⦌} (e : Edge x y) :
    nerve.homEquiv (e.map (nerveMap F)) = F.map (nerve.homEquiv e) := by
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
  exact (nerve.homEquiv_edgeMk_map_nerveMap f F).trans
    (congrArg F.map (nerve.homEquiv_edgeMk f)).symm

/-- Composition with the nerve of a functor is composition with the functor. -/
theorem toCat_comp (φ : K ⟶ nerve C) (F : C ⥤ D) : toCat (φ ≫ nerveMap F) = toCat φ ⋙ F := by
  refine Truncated.HomotopyCategory.functor_ext (fun _ ↦ rfl) fun x y e ↦ ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine (Truncated.HomotopyCategory.descOfTruncation_map_homMk _ e).trans ?_
  exact (homEquiv_map_nerveMap F ((Edge.ofTruncated e).map φ)).trans (congrArg F.map
    (Truncated.HomotopyCategory.descOfTruncation_map_homMk ((truncation 2).map φ) e)).symm

/-- A map to a nerve is determined by its functor on the homotopy category. -/
theorem toCat_injective : Function.Injective (toCat : (K ⟶ nerve C) → _) := by
  intro φ ψ h
  have h2 := (Truncated.HomotopyCategory.functorEquiv (X := (truncation 2).obj K)
    (C := C)).symm.injective h
  have h1 : ∀ x : K _⦋1⦌, φ.app _ x = ψ.app _ x := fun x ↦
    congrArg (fun χ ↦ χ.app (op ⟨⦋1⦌, by decide⟩) x) h2
  have h0 : ∀ x : K _⦋0⦌, φ.app _ x = ψ.app _ x := fun x ↦
    congrArg (fun χ ↦ χ.app (op ⟨⦋0⦌, by decide⟩) x) h2
  refine SSet.hom_ext fun m ↦ ?_
  induction m using Opposite.rec with | op m
  induction m using SimplexCategory.rec with | _ m
  ext x
  cases m with
  | zero => exact h0 x
  | succ m =>
    apply (IsStrictSegal.segal (X := nerve C) (m + 1)).injective
    apply Path.ext'
    intro a
    rw [spine_arrow, spine_arrow]
    refine (NatTrans.naturality_apply φ _ x).symm.trans (Eq.trans (h1 _) ?_)
    exact NatTrans.naturality_apply ψ _ x

/-- The bifunctor of homotopy categories given by a map from a product to a nerve. -/
def bifunctor (ev : E ⊗ K ⟶ nerve C) : ((truncation 2).obj E).HomotopyCategory ⥤
    ((truncation 2).obj K).HomotopyCategory ⥤ C :=
  Truncated.HomotopyCategory.BinaryProduct.curriedInverse _ _ ⋙ (Functor.whiskeringRight _ _ _).obj
    (descOfTruncation (X := (truncation 2).obj E ⊗ (truncation 2).obj K) ((truncation 2).map ev))

end HomotopyCategory

section Evaluation

variable (X : SimplicialObject SSet.{0}) (N : SSet.{0})

/-- Evaluation of maps to a levelwise discrete simplicial space at the row of vertices. -/
def evalRow : (X ⟶[SSet] discreteSimplicial N) ⊗ row0.obj X ⟶ N where
  app m := TypeCat.ofHom fun p ↦
    ((p.1 : (Functor.functorHom X (discreteSimplicial N)).obj m).app m (𝟙 m)).app (op ⦋0⦌) p.2
  naturality m m' f := by
    ext p
    obtain ⟨h, x⟩ := p
    have h1 := (h : (Functor.functorHom X (discreteSimplicial N)).obj m).naturality f (𝟙 m)
    refine Eq.trans ?_ (congrArg (fun φ ↦ φ.app (op ⦋0⦌) x) h1)
    exact congrArg (fun g : m ⟶ m' ↦ ((h : (Functor.functorHom X (discreteSimplicial N)).obj m).app
      m' g).app (op ⦋0⦌) ((X.map f).app (op ⦋0⦌) x))
      ((Category.comp_id f).trans (Category.id_comp f).symm)

variable {X N}

/-- A map as a vertex of the simplicial set of maps. -/
def mapVertex (h : X ⟶ discreteSimplicial N) : (X ⟶[SSet] discreteSimplicial N) _⦋0⦌ :=
  (Functor.HomObj.ofNatTrans h : Functor.HomObj X (discreteSimplicial N) _)

/-- Every vertex of the simplicial set of maps is a map. -/
theorem mapVertex_surjective (v : (X ⟶[SSet] discreteSimplicial N) _⦋0⦌) :
    ∃ h, mapVertex h = v := by
  let v' : (Functor.functorHom X (discreteSimplicial N)).obj (op ⦋0⦌) := v
  have hu : ∀ {c : SimplexCategoryᵒᵖ} (f g : op ⦋0⦌ ⟶ c), f = g := fun f g ↦
    Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)
  refine ⟨{ app c := v'.app c (SimplexCategory.isTerminalZero.from c.unop).op
            naturality c c' f := ?_ }, ?_⟩
  · exact (congrArg (fun g ↦ X.map f ≫ v'.app c' g) (hu _ _)).trans (v'.naturality f _)
  · exact Functor.functorHom_ext fun c f ↦ congrArg (v'.app c) (hu _ _)

/-- The restriction of a map to a levelwise discrete simplicial space to the row of vertices. -/
def rowMap (h : X ⟶ discreteSimplicial N) : row0.obj X ⟶ N where
  app m := (h.app m).app (op ⦋0⦌)
  naturality m m' f := by
    ext x
    exact congrArg (fun φ ↦ φ.app (op ⦋0⦌) x) (h.naturality f)

/-- A map to a levelwise discrete simplicial space is determined by its values at vertices. -/
theorem rowMap_injective : Function.Injective (rowMap : (X ⟶ discreteSimplicial N) → _) := by
  intro h h' hh
  refine NatTrans.ext (funext fun m ↦ SSet.hom_ext fun l ↦ ?_)
  ext x
  let g : l ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ l.unop 0).op
  refine (NatTrans.naturality_apply (h.app m) g x).symm.trans (Eq.trans ?_
    (NatTrans.naturality_apply (h'.app m) g x))
  exact congrArg (fun φ ↦ φ.app m ((X.obj m).map g x)) hh

end Evaluation

section Transformations

variable {C : Type} [SmallCategory C] {E K : SSet.{0}}

open Truncated.HomotopyCategory.BinaryProduct in
set_option backward.isDefEq.respectTransparency.types false in
/-- The bifunctor of a map from a product, at a vertex and the class of an edge. -/
theorem bifunctor_obj_map (ev : E ⊗ K ⟶ nerve C) (v : E _⦋0⦌) {x y : K _⦋0⦌} (e : Edge x y) :
    ((bifunctor ev).obj (mk v)).map (homMk e.toTruncated) =
      nerve.homEquiv (Edge.ofTruncated (((Truncated.Edge.id (X := (truncation 2).obj E) v).tensor
        e.toTruncated).map ((truncation 2).map ev))) := by
  have h : ((curriedInverse ((truncation 2).obj E) ((truncation 2).obj K)).obj (mk v)).map
      (homMk e.toTruncated) = homMk ((Truncated.Edge.id (X := (truncation 2).obj E) v).tensor
        e.toTruncated) := rfl
  exact (congrArg (descOfTruncation (X := (truncation 2).obj E ⊗ (truncation 2).obj K)
    ((truncation 2).map ev)).map h).trans
      (Truncated.HomotopyCategory.descOfTruncation_map_homMk _ _)

open Truncated.HomotopyCategory.BinaryProduct in
set_option backward.isDefEq.respectTransparency.types false in
/-- The bifunctor of a map from a product, at the class of an edge and a vertex. -/
theorem bifunctor_map_app (ev : E ⊗ K ⟶ nerve C) {v w : E _⦋0⦌} (e : Edge v w) (x : K _⦋0⦌) :
    ((bifunctor ev).map (homMk e.toTruncated)).app (mk x) =
      nerve.homEquiv (Edge.ofTruncated ((e.toTruncated.tensor (Truncated.Edge.id
        (X := (truncation 2).obj K) x)).map ((truncation 2).map ev))) := by
  have h : ((curriedInverse ((truncation 2).obj E) ((truncation 2).obj K)).map
      (homMk e.toTruncated)).app (mk x) = homMk (e.toTruncated.tensor
        (Truncated.Edge.id (X := (truncation 2).obj K) x)) := rfl
  exact (congrArg (descOfTruncation (X := (truncation 2).obj E ⊗ (truncation 2).obj K)
    ((truncation 2).map ev)).map h).trans
      (Truncated.HomotopyCategory.descOfTruncation_map_homMk _ _)

variable {X Y : SimplicialObject SSet.{0}}

/-- The functor of a map to a nerve on the class of an edge. -/
theorem toCat_map (φ : K ⟶ nerve C) {x y : K _⦋0⦌} (e : Edge x y) :
    (toCat φ).map (homMk e.toTruncated) = nerve.homEquiv (e.map φ) :=
  Truncated.HomotopyCategory.descOfTruncation_map_homMk _ _

/-- At a vertex, the bifunctor given by evaluation is the functor given by the restriction to the
row of vertices. -/
def bifunctorObjIso (h : X ⟶ discreteSimplicial (nerve C)) :
    (bifunctor (evalRow X (nerve C))).obj (mk (mapVertex h)) ≅ toCat (rowMap h) :=
  Truncated.HomotopyCategory.mkNatIso (fun _ ↦ Iso.refl _) fun x y e ↦ by
    have h1 := bifunctor_obj_map (evalRow X (nerve C)) (mapVertex h) (Edge.ofTruncated e)
    have h2 := toCat_map (rowMap h) (Edge.ofTruncated e)
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    refine h1.trans (Eq.trans ?_ h2.symm)
    exact congrArg nerve.homEquiv (Edge.ext rfl)

/-- Evaluation at an object of the source of `i` is restriction along `i`, then evaluation. -/
theorem flip_naturality (i : Y ⟶ X) (y : (row0.obj Y) _⦋0⦌) :
    (bifunctor (evalRow X (nerve C))).flip.obj (mk ((row0.map i).app _ y)) =
      (hoFunctor.map (eHomWhiskerRight SSet i (discreteSimplicial (nerve C)))).toFunctor ⋙
        (bifunctor (evalRow Y (nerve C))).flip.obj (mk y) := by
  refine Truncated.HomotopyCategory.functor_ext (fun _ ↦ rfl) fun v w e ↦ ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  have h1 := bifunctor_map_app (evalRow X (nerve C)) (Edge.ofTruncated e) ((row0.map i).app _ y)
  have h2 := bifunctor_map_app (evalRow Y (nerve C)) ((Edge.ofTruncated e).map
    (eHomWhiskerRight SSet i (discreteSimplicial (nerve C)))) y
  refine Eq.trans h1 (Eq.trans ?_ h2.symm)
  refine congrArg nerve.homEquiv (Edge.ext ?_)
  exact congrArg (fun z ↦ (evalRow X (nerve C)).app (op ⦋1⦌) (e.edge, z))
    (σ_naturality_apply (row0.map i) 0 y).symm

universe u₁ u₂ u₃ v₁ v₂ v₃ in
/-- A functor that factors through `G` takes to an identity each morphism that `G` takes to one. -/
theorem exists_map_eq_eqToHom {𝒜 : Type u₁} [Category.{v₁} 𝒜] {ℬ : Type u₂} [Category.{v₂} ℬ]
    {𝒞 : Type u₃} [Category.{v₃} 𝒞] {F : 𝒜 ⥤ 𝒞} {G : 𝒜 ⥤ ℬ} {H : ℬ ⥤ 𝒞} (h : F = G ⋙ H) {x y : 𝒜}
    (w : x ⟶ y) (e : G.obj x = G.obj y) (hw : G.map w = eqToHom e) :
    ∃ e', F.map w = eqToHom e' := by
  subst h
  exact ⟨congrArg H.obj e, by rw [Functor.comp_map, hw, eqToHom_map]⟩

variable {A B : SimplicialObject SSet.{0}} (i : A ⟶ B)
  (hi : IsCoherentEquivalence (eHomWhiskerRight SSet i (discreteSimplicial (nerve C))))

include hi

/-- Every map from the source of a weak equivalence to a nerve is the restriction of a map from its
target, up to a natural isomorphism. -/
theorem exists_extension (t : A ⟶ discreteSimplicial (nerve C)) :
    ∃ b : B ⟶ discreteSimplicial (nerve C),
      Nonempty (toCat (rowMap (i ≫ b)) ≅ toCat (rowMap t)) := by
  have hE := isEquivalence_hoFunctor_map hi
  let G := (hoFunctor.map (eHomWhiskerRight SSet i (discreteSimplicial (nerve C)))).toFunctor
  obtain ⟨y, ⟨w⟩⟩ := hE.essSurj.mem_essImage (mk (mapVertex t))
  obtain ⟨v, rfl⟩ := Truncated.HomotopyCategory.mk_surjective y
  obtain ⟨b, rfl⟩ := mapVertex_surjective v
  have w' : mk (V := (truncation 2).obj (A ⟶[SSet] discreteSimplicial (nerve C)))
    (mapVertex (i ≫ b)) ≅ mk (mapVertex t) := w
  exact ⟨b, ⟨(bifunctorObjIso (i ≫ b)).symm ≪≫ (bifunctor (evalRow A (nerve C))).mapIso w' ≪≫
    bifunctorObjIso t⟩⟩

/-- Two maps to a nerve that agree on the source of a weak equivalence are naturally isomorphic,
by an isomorphism that is trivial there. -/
theorem exists_iso (b b' : B ⟶ discreteSimplicial (nerve C)) (h : i ≫ b = i ≫ b') :
    ∃ v : toCat (rowMap b) ≅ toCat (rowMap b'), ∀ a : (row0.obj A) _⦋0⦌,
      ∃ e, v.hom.app (mk ((row0.map i).app _ a)) = eqToHom e := by
  have hE := isEquivalence_hoFunctor_map hi
  let G := (hoFunctor.map (eHomWhiskerRight SSet i (discreteSimplicial (nerve C)))).toFunctor
  have hG : G.obj (mk (mapVertex b)) = G.obj (mk (mapVertex b')) :=
    congrArg (fun c ↦ mk (V := (truncation 2).obj (A ⟶[SSet] discreteSimplicial (nerve C)))
      (mapVertex c)) h
  let w : mk (V := (truncation 2).obj (B ⟶[SSet] discreteSimplicial (nerve C))) (mapVertex b) ≅
    mk (mapVertex b') := G.preimageIso (eqToIso hG)
  refine ⟨(bifunctorObjIso b).symm ≪≫ (bifunctor (evalRow B (nerve C))).mapIso w ≪≫
    bifunctorObjIso b', fun a ↦ ?_⟩
  obtain ⟨e, he⟩ := exists_map_eq_eqToHom (flip_naturality (C := C) i a) w.hom hG
    (G.map_preimage _)
  exact ⟨e, ((Category.id_comp _).trans (Category.comp_id _)).trans he⟩

end Transformations

end ComplementaryLemmas.SegalPrecategory
