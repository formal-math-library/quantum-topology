import Canon.AlgebraicTopology.Quasicategory.Operad.Cartesian.Structure
import Canon.Lemmas.ComplementaryLemmas.CategoricalEquivalence
import Canon.Lemmas.ComplementaryLemmas.Quasicategory.ProductCone
import Canon.Lemmas.FoundationalLemmas.UnderlyingRetraction
import Canon.Lemmas.InfinityCat.Stable.HomotopyEvaluation

/-!
# Cartesian structures: the tensor product is the product

Let `π : O → D` be a Cartesian structure on a symmetric monoidal ∞-category. Then `π` sends the
tensor product of a family of objects to their product, and `D` has finite products. The
projections are natural in the factors, so that `O` is a Cartesian symmetric monoidal ∞-category.

See more: Lurie, *Higher algebra*, Section 2.4.1.

## Main results

* `ComplementaryLemmas.CartesianStructure.exists_isProductCone_of_isCocartesianEdge`: the tensor product is
  the product.
* `ComplementaryLemmas.CartesianStructure.exists_isProductCone`: finite products exist.
* `ComplementaryLemmas.CartesianStructure.isCartesianSymmetricMonoidal`: the symmetric monoidal ∞-category
  is Cartesian.
-/

universe u

open CategoryTheory SSet Simplicial Limits MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace ComplementaryLemmas.CartesianStructure

variable {X Y : SSet.{u}} {ι ι' : Type}

/-- A cone isomorphic to a product cone, up to a bijection of the index sets, is a product cone. -/
theorem isProductCone_of_iso {F : Discrete ι ⥤ hoFunctor.obj X} {F' : Discrete ι' ⥤ hoFunctor.obj X}
    {c : Cone F} {c' : Cone F'} (σ : ι ≃ ι') (s : c.pt ≅ c'.pt)
    (t : ∀ i, F'.obj ⟨σ i⟩ ≅ F.obj ⟨i⟩)
    (h : ∀ i, c.π.app ⟨i⟩ = s.hom ≫ c'.π.app ⟨σ i⟩ ≫ (t i).hom) (hc : IsProductCone c') :
    IsProductCone c := by
  rw [isProductCone_iff_bijective] at hc ⊢
  intro K z
  let G := (hoFunctor.map (constFunctor K X)).toFunctor
  have h' : (fun (f : z ⟶ G.obj c.pt) (i : ι) => f ≫ G.map (c.π.app ⟨i⟩)) =
      (σ.piCongr fun i => (G.mapIso (t i).symm).homToEquiv).symm ∘
        (fun (f : z ⟶ G.obj c'.pt) (i : ι') => f ≫ G.map (c'.π.app ⟨i⟩)) ∘
          (G.mapIso s).homToEquiv := by
    funext f i
    change f ≫ G.map (c.π.app ⟨i⟩) =
      ((f ≫ G.map s.hom) ≫ G.map (c'.π.app ⟨σ i⟩)) ≫ G.map (t i).hom
    rw [h i, G.map_comp, G.map_comp]
    simp only [Category.assoc]
  exact h' ▸ (Equiv.bijective _).comp ((hc K z).comp (Equiv.bijective _))

/-- A family of morphisms isomorphic to a product cone is a product cone. -/
theorem isProductCone_fan_of_iso {x x' : hoFunctor.obj X} {y y' : ι → hoFunctor.obj X}
    {g : ∀ i, x ⟶ y i} {g' : ∀ i, x' ⟶ y' i} (s : x' ≅ x) (t : ∀ i, y i ≅ y' i)
    (h : ∀ i, g' i = s.hom ≫ g i ≫ (t i).hom) (hg : IsProductCone (Fan.mk x g)) :
    IsProductCone (Fan.mk x' g') :=
  isProductCone_of_iso (c := Fan.mk x' g') (c' := Fan.mk x g) (Equiv.refl _) s t h hg

/-- An equivalence of quasicategories reflects product cones. -/
theorem isProductCone_of_isEquivalence {φ : X ⟶ Y} (hφ : InfinityCat.IsEquivalence φ)
    {D : Discrete ι ⥤ hoFunctor.obj X} {c : Cone D}
    (h : IsProductCone ((hoFunctor.map φ).toFunctor.mapCone c)) : IsProductCone c := by
  intro K
  obtain ⟨hl⟩ := h K
  have := isEquivalence_hoFunctor_map (hφ.ihom_map K)
  let GX := (hoFunctor.map (constFunctor K X)).toFunctor
  let GY := (hoFunctor.map (constFunctor K Y)).toFunctor
  let Φ := (hoFunctor.map ((ihom K).map φ)).toFunctor
  have hsq : φ ≫ constFunctor K Y = constFunctor K X ≫ (ihom K).map φ := by
    rw [constFunctor, constFunctor, ← MonoidalClosed.curry_natural_left, whiskerLeft_snd,
      MonoidalClosed.curry_natural_right]
  have key : (hoFunctor.map φ).toFunctor ⋙ GY = GX ⋙ Φ :=
    congrArg Cat.Hom.toFunctor ((hoFunctor.map_comp _ _).symm.trans
      ((congrArg hoFunctor.map hsq).trans (hoFunctor.map_comp _ _)))
  have h₁ : IsLimit (((hoFunctor.map φ).toFunctor ⋙ GY).mapCone c) :=
    hl.ofIsoLimit (Functor.mapConeMapCone _)
  have h₂ : IsLimit ((GX ⋙ Φ).mapCone c) := key ▸ h₁
  exact ⟨isLimitOfReflects Φ (h₂.ofIsoLimit (Functor.mapConeMapCone c).symm)⟩

/-- Morphisms into the apex of a product cone are families of morphisms to its members. -/
theorem bijective_of_isProductCone [Quasicategory X] {F : Discrete ι ⥤ hoFunctor.obj X}
    {c : Cone F} (hc : IsProductCone c) (z : hoFunctor.obj X) :
    Function.Bijective fun (f : z ⟶ c.pt) (i : ι) => f ≫ c.π.app ⟨i⟩ := by
  refine cone_induction (motive := fun c => IsProductCone c → ∀ z : hoFunctor.obj X,
    Function.Bijective fun (f : z ⟶ c.pt) (i : ι) => f ≫ c.π.app ⟨i⟩) (fun e he z => ?_) c hc z
  obtain ⟨w, rfl⟩ := HomotopyCategory.mk_surjective z
  exact (EquivLike.comp_bijective _ (Equiv.piCongrLeft' _ Equiv.ulift)).2
    (isHomotopyProduct_of_map_constFunctor ((isProductCone_edgeFan_iff_forall e).1 he _) w)

/-- A projection from a product is invertible when the other members are final. -/
theorem isIso_of_isProductCone [Quasicategory X] {x : hoFunctor.obj X} {y : ι → hoFunctor.obj X}
    {g : ∀ i, x ⟶ y i} (hg : IsProductCone (Fan.mk x g)) (i : ι)
    (hy : ∀ j, j ≠ i → ∀ z : hoFunctor.obj X, Nonempty (Unique (z ⟶ y j))) : IsIso (g i) := by
  classical
  refine isIso_of_yoneda_map_bijective (g i) fun z => ⟨fun f f' h => ?_, fun m => ?_⟩
  · refine (bijective_of_isProductCone hg z).1 (funext fun j => ?_)
    by_cases hj : j = i
    · subst hj
      exact h
    · obtain ⟨u⟩ := hy j hj z
      exact (u.uniq _).trans (u.uniq _).symm
  · have hn : ∀ j, Nonempty (z ⟶ y j) := fun j =>
      if hj : j = i then ⟨hj ▸ m⟩ else (hy j hj z).map fun u => u.default
    obtain ⟨f, hf⟩ := (bijective_of_isProductCone hg z).2
      (Function.update (fun j => (hn j).some) i m)
    exact ⟨f, (congrFun hf i).trans (Function.update_self _ _ _)⟩

/-- The class of an edge that is an equivalence is an isomorphism. -/
theorem isIso_homMk {a b : X _⦋0⦌} (e : Edge a b) (h : IsEquivalenceEdge e.edge) :
    IsIso (HomotopyCategory.homMk e.toTruncated) := by
  obtain ⟨e, rfl, rfl⟩ := e
  exact h

variable {O D : SSet.{u}} {p : O ⟶ finPointedNerve.{u}} {π : O ⟶ D} {n : ℕ} {x z : O _⦋0⦌}
  {c : Fin n → O _⦋0⦌}

/-- **The tensor product is the product.** Let `x` be a family with members `c i`, and let `t` be
a coCartesian edge from `x` to `z` over an active map `⟨n⟩ → ⟨1⟩`, so that `z` is the tensor
product of the `c i`. A Cartesian structure `π` sends `z` to a product of the `π (c i)`. -/
theorem exists_isProductCone_of_isCocartesianEdge (h : IsCartesianStructure p π)
    (e : ∀ i, Edge x (c i)) (hx : p.app _ x = finStarVertex n)
    (he : ∀ i, p.app _ (e i).edge = finStarEdge (FinPointed.proj n i) ∧
      IsCocartesianEdge p (e i).edge)
    (t : Edge x z) (α : FinPointed.of n ⟶ FinPointed.of 1) (hα : FinPointed.IsActive α)
    (ht : p.app _ t.edge = finStarEdge α) (hc : IsCocartesianEdge p t.edge) :
    ∃ g : ∀ i, hoObj (π.app _ z) ⟶ hoObj (π.app _ (c i)),
      (∀ i, HomotopyCategory.homMk (t.map π).toTruncated ≫ g i =
        HomotopyCategory.homMk ((e i).map π).toTruncated) ∧
      IsProductCone (Fan.mk (hoObj (π.app _ z)) g) := by
  have := isIso_homMk (t.map π) (h.1.2.2 n α hα t.edge ht hc)
  let T := asIso (HomotopyCategory.homMk (t.map π).toTruncated)
  refine ⟨fun i => T.inv ≫ HomotopyCategory.homMk ((e i).map π).toTruncated,
    fun i => T.hom_inv_id_assoc _, ?_⟩
  exact isProductCone_fan_of_iso T.symm (fun i => Iso.refl _)
    (fun i => congrArg (T.inv ≫ ·) (Category.comp_id _).symm) (h.1.1.2.2 n x c e hx he)

/-- An ∞-category with a Cartesian structure has finite products. -/
theorem exists_isProductCone (h : IsCartesianStructure p π) (a : Fin n → D _⦋0⦌) :
    ∃ (v : D _⦋0⦌) (g : ∀ i, hoObj v ⟶ hoObj (a i)), IsProductCone (Fan.mk (hoObj v) g) := by
  have := h.1.1.2.1
  have := FoundationalLemmas.quasicategory_underlying_of_innerFibrations h.1.1.1.1
  have := isEquivalence_hoFunctor_map (isCategoricalEquivalence_iff_isEquivalence.1 h.2)
  let F := (hoFunctor.map (underlyingι p ≫ π)).toFunctor
  choose b hb using fun i => HomotopyCategory.mk_surjective (F.objPreimage (hoObj (a i)))
  have s : ∀ i, hoObj (π.app _ ((underlyingι p).app _ (b i))) ≅ hoObj (a i) := fun i =>
    F.mapIso (eqToIso (hb i)) ≪≫ F.objObjPreimageIso (hoObj (a i))
  have hv : ∀ i, p.app _ ((underlyingι p).app _ (b i)) = finStarVertex 1 := fun i =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (FoundationalLemmas.underlyingι_comp_eq p) _) (b i)).trans (SSet.const_app_vertex _ _)
  obtain ⟨x, e, hx, he⟩ := h.1.1.1.2.2.2 n (fun i => (underlyingι p).app _ (b i)) hv
  refine ⟨π.app _ x, fun i => HomotopyCategory.homMk
    ((Edge.mk (e i) (he i).1 (he i).2.1).map π).toTruncated ≫ (s i).hom, ?_⟩
  exact isProductCone_fan_of_iso (Iso.refl _) s (fun i => (Category.id_comp _).symm)
    (h.1.1.2.2 n x _ (fun i => Edge.mk (e i) (he i).1 (he i).2.1) hx fun i => (he i).2.2)

/-- The fold map `⟨n⟩ → ⟨1⟩` is active. -/
theorem isActive_fold (n : ℕ) : FinPointed.IsActive (FinPointed.fold n) := fun i hi => by
  cases i with
  | none => rfl
  | some i => exact absurd hi (by simp [FinPointed.fold, FinPointed.ofPartial])

/-- A Cartesian structure sends the unit object to a final object. -/
theorem isProductCone_unit (h : IsCartesianStructure p π) {one : Color p}
    (hone : IsMonoidalUnitObject p ((underlyingι p).app _ one)) :
    IsProductCone (Fan.mk (f := (Fin.elim0 : Fin 0 → hoFunctor.obj D))
      (hoObj (π.app _ ((underlyingι p).app _ one))) fun i => i.elim0) := by
  obtain ⟨e, hc, he, ht⟩ := hone
  obtain ⟨g, -, hg⟩ := exists_isProductCone_of_isCocartesianEdge h (n := 0) (x := O.δ 1 e)
    (c := Fin.elim0) (fun i => i.elim0) ((SSet.δ_naturality_apply p 1 e).trans
      ((congrArg (finPointedNerve.δ 1) he).trans (ULift.ext _ _ (ComposableArrows.ext₀ rfl))))
    (fun i => i.elim0) (Edge.mk e rfl ht) _ (isActive_fold 0) he hc
  exact isProductCone_fan_of_iso (Iso.refl _) (fun i => i.elim0) (fun i => i.elim0) hg

/-- The two projections of the square of a simplicial set. -/
abbrev squareProj (B : SSet.{u}) : Fin 2 → (B ⊗ B ⟶ B) := ![fst _ _, snd _ _]

/-- The components of a coCartesian transport lie over the given edge. -/
theorem app_component {A : SSet.{u}} {g : finPointedNerve.{u} _⦋1⦌} {F₀ F₁ : A ⟶ O}
    {H : A ⊗ Δ[1] ⟶ O} (hH : IsCocartesianTransport p g F₀ F₁ H) (a : A _⦋0⦌) :
    p.app _ (MapEdge.component H hH.1 hH.2.1 a).edge = g := by
  refine (component_comp H p a).symm.trans ?_
  rw [hH.2.2.1]
  exact component_snd_yonedaEquiv_symm g a

/-- The family of two objects lies over `⟨2⟩`. -/
theorem app_pair (T : TensorFunctor p)
    (a : (underlyingCategory p ⊗ underlyingCategory p : SSet.{u}) _⦋0⦌) :
    p.app _ (T.pair.app _ a) = finStarVertex 2 := by
  obtain ⟨K, hK⟩ := T.transport_tensor
  rw [← (MapEdge.component K hK.1 hK.2.1 a).src_eq]
  exact (SSet.δ_naturality_apply p 1 _).trans ((congrArg (finPointedNerve.δ 1)
    (app_component hK a)).trans (ULift.ext _ _ (ComposableArrows.ext₀ rfl)))

/-- **The projections of the tensor product.** A Cartesian structure gives projections of the
tensor product of two objects to its factors. They are natural and make it the product. -/
theorem exists_projections (h : IsCartesianStructure p π) (T : TensorFunctor p) :
    ∃ g : ∀ (a : (underlyingCategory p ⊗ underlyingCategory p : SSet.{u}) _⦋0⦌) (i : Fin 2),
      hoObj ((underlyingι p ≫ π).app _ (T.tensor.app _ a)) ⟶
        hoObj ((underlyingι p ≫ π).app _ ((squareProj _ i).app _ a)),
      (∀ a, IsProductCone (Fan.mk _ (g a))) ∧ ∀ {a b} (e : Edge a b) (i : Fin 2),
        HomotopyCategory.homMk ((e.map T.tensor).map (underlyingι p ≫ π)).toTruncated ≫ g b i =
          g a i ≫ HomotopyCategory.homMk
            ((e.map (squareProj _ i)).map (underlyingι p ≫ π)).toTruncated := by
  have := h.1.1.2.1
  choose H hH using (show ∀ i : Fin 2, ∃ H, IsCocartesianTransport p
    (finStarEdge (FinPointed.proj 2 i)) T.pair (squareProj _ i ≫ underlyingι p) H from
      Fin.forall_fin_two.2 ⟨T.transport_fst, T.transport_snd⟩)
  obtain ⟨K, hK⟩ := T.transport_tensor
  choose g hg hg' using fun a => exists_isProductCone_of_isCocartesianEdge h
    (fun i => MapEdge.component (H i) (hH i).1 (hH i).2.1 a) (app_pair T a)
    (fun i => ⟨app_component (hH i) a, (hH i).2.2.2 a⟩)
    (MapEdge.component K hK.1 hK.2.1 a) _ (isActive_fold 2) (app_component hK a) (hK.2.2.2 a)
  refine ⟨g, hg', fun {a b} e i => ?_⟩
  have := isIso_homMk ((MapEdge.component K hK.1 hK.2.1 a).map π)
    (h.1.2.2 2 _ (isActive_fold 2) _ (app_component hK a) (hK.2.2.2 a))
  have s₁ := homMk_component_square (F := T.pair ≫ π) (G := (T.tensor ≫ underlyingι p) ≫ π)
    (K ≫ π) (congrArg (· ≫ π) hK.1) (congrArg (· ≫ π) hK.2.1) e
  have s₂ := homMk_component_square (F := T.pair ≫ π) (G := (squareProj _ i ≫ underlyingι p) ≫ π)
    (H i ≫ π) (congrArg (· ≫ π) (hH i).1) (congrArg (· ≫ π) (hH i).2.1) e
  refine (cancel_epi (HomotopyCategory.homMk
    ((MapEdge.component K hK.1 hK.2.1 a).map π).toTruncated)).1 ?_
  refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g b i) s₁).trans
    ((Category.assoc _ _ _).trans ((congrArg _ (hg b i)).trans ?_))))
  exact s₂.symm.trans ((congrArg (· ≫ _) (hg a i).symm).trans (Category.assoc _ _ _))

/-- The class of an edge that is the image of a degenerate edge is the identity. -/
theorem homMk_map_id (φ : X ⟶ Y) (x : X _⦋0⦌) (e : Edge (φ.app _ x) (φ.app _ x))
    (he : e.edge = φ.app _ (X.σ 0 x)) : HomotopyCategory.homMk e.toTruncated = 𝟙 _ :=
  (congrArg (fun e => HomotopyCategory.homMk (Edge.toTruncated e))
    (Edge.ext (he.trans (SSet.σ_naturality_apply _ 0 x)) : e = Edge.id _)).trans
      (HomotopyCategory.homMk_id _)

/-- **An ∞-category with a Cartesian structure is a Cartesian symmetric monoidal ∞-category**: the
unit object is final, and the tensor product with the maps to its factors is the product. -/
theorem isCartesianSymmetricMonoidal (h : IsCartesianStructure p π) :
    IsCartesianSymmetricMonoidal p := by
  have := h.1.1.2.1
  have := FoundationalLemmas.quasicategory_underlying_of_innerFibrations h.1.1.1.1
  have hF := isCategoricalEquivalence_iff_isEquivalence.1 h.2
  refine ⟨h.1.2.1, fun T one hone => ?_⟩
  have hu := isProductCone_unit h hone
  have hfin : ∀ z : hoFunctor.obj D,
      Nonempty (Unique (z ⟶ hoObj ((underlyingι p ≫ π).app _ one))) := fun z =>
    ⟨⟨⟨((bijective_of_isProductCone hu z).2 fun i => i.elim0).choose⟩, fun f =>
      (bijective_of_isProductCone hu z).1 (funext fun i => i.elim0)⟩⟩
  refine ⟨isProductCone_of_isEquivalence hF (isProductCone_of_iso (c' := Fan.mk
    (f := (Fin.elim0 : Fin 0 → hoFunctor.obj D)) _ _) (Equiv.refl _) (Iso.refl _)
      (fun i => i.elim0) (fun i => i.elim0) hu), fun c d t t' l r hl hr => ?_⟩
  obtain ⟨g, hg, hn⟩ := exists_projections h T
  let E₀ := @asIso _ _ _ _ (g (c, one) 0) <| isIso_of_isProductCone (hg (c, one)) 0 fun j hj => by
    obtain rfl : j = 1 := by omega
    exact hfin
  let E₁ := @asIso _ _ _ _ (g (one, d) 1) <| isIso_of_isProductCone (hg (one, d)) 1 fun j hj => by
    obtain rfl : j = 0 := by omega
    exact hfin
  let L := @asIso _ _ _ _ (HomotopyCategory.homMk l.toTruncated) (isIso_homMk l hl)
  let R := @asIso _ _ _ _ (HomotopyCategory.homMk r.toTruncated) (isIso_homMk r hr)
  let G := (hoFunctor.map (underlyingι p ≫ π)).toFunctor
  let σ : WalkingPair ≃ Fin 2 := ⟨fun i => WalkingPair.casesOn i 0 1, ![.left, .right],
    fun i => by cases i <;> rfl, Fin.forall_fin_two.2 ⟨rfl, rfl⟩⟩
  have key : ∀ {x y y' z : hoFunctor.obj D} {w : x ⟶ y} {v : x ⟶ z} {i : z ⟶ z} (e : y ≅ z)
      (m : y ⟶ y'), w ≫ e.hom = v ≫ i → i = 𝟙 z → w ≫ m = 𝟙 x ≫ v ≫ e.inv ≫ m := by
    rintro x y y' z w v - e m h rfl
    rw [Category.id_comp, ← Category.assoc v, e.comp_inv_eq.2 (h.trans (Category.comp_id v)).symm]
  let u : Edge (X := underlyingCategory p ⊗ underlyingCategory p) (c, d) (c, one) :=
    Edge.ofTruncated ((Edge.id c).toTruncated.tensor t.toTruncated)
  let v : Edge (X := underlyingCategory p ⊗ underlyingCategory p) (c, d) (one, d) :=
    Edge.ofTruncated (t'.toTruncated.tensor (Edge.id d).toTruncated)
  refine isProductCone_of_isEquivalence hF (isProductCone_of_iso (c' := Fan.mk _ (g (c, d))) σ
    (Iso.refl _) (fun i => WalkingPair.casesOn i (E₀.symm ≪≫ G.mapIso L) (E₁.symm ≪≫ G.mapIso R))
    (fun i => ?_) (hg (c, d)))
  cases i
  · exact (G.map_comp (HomotopyCategory.homMk (u.map T.tensor).toTruncated) L.hom).trans
      (key E₀ (G.map L.hom) (hn u 0) (homMk_map_id _ c _ rfl))
  · exact (G.map_comp (HomotopyCategory.homMk (v.map T.tensor).toTruncated) R.hom).trans
      (key E₁ (G.map R.hom) (hn v 1) (homMk_map_id _ d _ rfl))

end ComplementaryLemmas.CartesianStructure
