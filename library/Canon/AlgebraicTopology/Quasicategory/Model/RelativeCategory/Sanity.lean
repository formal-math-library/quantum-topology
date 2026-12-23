import Canon.AlgebraicTopology.Quasicategory.Model.RelativeCategory
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction

universe v u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  SimplicialCategory SSet

namespace CategoryTheory.MorphismProperty

/-- An edge of a quasi-category with an inverse and the two witnessing 2-simplices is an
isomorphism. -/
theorem edge_isIso_of_invStruct {X : SSet.{u}} [X.Quasicategory] {x y : X _⦋0⦌} {f : Edge x y}
    (I : f.InvStruct) : f.IsEquivalence := by
  unfold Edge.IsEquivalence
  exact ⟨⟨Truncated.HomotopyCategory.homMk I.inv.toTruncated,
    (Truncated.HomotopyCategory.homMk_comp_homMk I.homInvId.toTruncated).trans
      (Truncated.HomotopyCategory.homMk_id _),
    (Truncated.HomotopyCategory.homMk_comp_homMk I.invHomId.toTruncated).trans
      (Truncated.HomotopyCategory.homMk_id _)⟩⟩

/-- A diagram is determined by its vertex of `Fun(K, X)`. -/
theorem diagramVertex_injective {K X : SSet.{u}} :
    Function.Injective (SSet.diagramVertex : (K ⟶ X) → _) := by
  intro g g' h
  have h1 := MonoidalClosed.curry_injective (SSet.yonedaEquiv.injective h)
  have h2 := congrArg (lift (𝟙 K) (SSet.const (SSet.yonedaEquiv (𝟙 Δ[0]))) ≫ ·) h1
  simpa only [lift_fst_assoc, Category.id_comp] using h2

/-- `p^* : Fun(A, B) ⟶ Fun(K, B)` sends the vertex of `g` to the vertex of `p ≫ g`. -/
theorem pre_app_diagramVertex {K A B : SSet.{u}} (p : K ⟶ A) (g : A ⟶ B) :
    ((MonoidalClosed.pre p).app B).app _ (SSet.diagramVertex g) = SSet.diagramVertex (p ≫ g) := by
  simp only [SSet.diagramVertex]
  rw [← SSet.yonedaEquiv_comp, MonoidalClosed.curry_pre_app, whiskerRight_fst_assoc]

variable {C : Type u} [Category.{v} C] (W : MorphismProperty C)

/-- `(C, iso C)`, the isomorphisms as weak equivalences, is a relative category.
Catalogue: ht-def-category-with-weak-equivalences. -/
theorem isomorphisms_isMultiplicative : (isomorphisms C).IsMultiplicative := inferInstance

/-- Non-instance: on a nonempty category the empty class `⊥` is not a relative category (it
misses the identities).
Catalogue: ht-def-category-with-weak-equivalences. -/
theorem not_isMultiplicative_bot [Nonempty C] : ¬ (⊥ : MorphismProperty C).IsMultiplicative :=
  fun _ => (⊥ : MorphismProperty C).id_mem (Classical.arbitrary C)

/-- Every functor is a relative functor `(C, iso C) → (D, iso D)`.
Catalogue: ht-def-relative-functor. -/
theorem exists_localizerMorphism_isomorphisms {D : Type*} [Category D] (F : C ⥤ D) :
    ∃ Φ : LocalizerMorphism (isomorphisms C) (isomorphisms D), Φ.functor = F :=
  ⟨⟨F, fun _ _ f (_ : IsIso f) => (inferInstance : IsIso (F.map f))⟩, rfl⟩

/-- Non-instance: no functor out of a nonempty category carries `⊤` into `⊥`.
Catalogue: ht-def-relative-functor. -/
theorem isEmpty_localizerMorphism_top_bot {D : Type*} [Category D] [Nonempty C] :
    IsEmpty (LocalizerMorphism (⊤ : MorphismProperty C) (⊥ : MorphismProperty D)) :=
  ⟨fun Φ => Φ.map (𝟙 (Classical.arbitrary C)) trivial⟩

/-- A relative nerve `p : NC ⟶ A` carries every weak equivalence to an isomorphism of `A`.
Catalogue: ht-def-relative-nerve-of-a-relative-category. -/
theorem IsRelativeNerve.isInvertedOnNerve {A : SSet.{max u v}} {p : nerve C ⟶ A}
    (hp : W.IsRelativeNerve p) : haveI := hp.quasicategory; W.IsInvertedOnNerve p := by
  have := hp.quasicategory
  obtain ⟨h, -⟩ := hp.universal A
  obtain ⟨g, hg, hv⟩ := h (Opposite.op ⦋0⦌) ⟨SSet.diagramVertex (𝟙 A), rfl⟩ 0
  have e : ∀ (x : ((ihom (nerve C)).obj A) _⦋0⦌) (θ : ⦋0⦌ ⟶ ⦋0⦌),
      ((ihom (nerve C)).obj A).map θ.op x = x := by
    intro x θ
    rw [Subsingleton.elim θ (𝟙 _)]
    simp
  have key := diagramVertex_injective ((pre_app_diagramVertex p (𝟙 A)).symm.trans
    ((e _ _).symm.trans hv))
  rw [Category.comp_id] at key
  exact key ▸ hg

/-- The identity of `NC` inverts the isomorphisms of `C`: an isomorphism of `C` is an
isomorphism edge of `NC` (not a degenerate one).
Catalogue: ht-def-relative-nerve-of-a-relative-category. -/
theorem isomorphisms_isInvertedOnNerve_id :
    (isomorphisms C).IsInvertedOnNerve (𝟙 (nerve C)) := by
  intro X Y f (hf : IsIso f)
  have c₁ : Edge.CompStruct (nerve.edgeMk f) (nerve.edgeMk (inv f)) (Edge.id _) := by
    rw [← nerve.edgeMk_id]
    exact ((nerve.nonempty_compStruct_iff _ _ _).2 (IsIso.hom_inv_id f)).some
  have c₂ : Edge.CompStruct (nerve.edgeMk (inv f)) (nerve.edgeMk f) (Edge.id _) := by
    rw [← nerve.edgeMk_id]
    exact ((nerve.nonempty_compStruct_iff _ _ _).2 (IsIso.inv_hom_id f)).some
  exact edge_isIso_of_invStruct ((⟨nerve.edgeMk (inv f), c₁, c₂⟩ : Edge.InvStruct _).map _)

/-- Every vertex of `Fun(K, X)` is the vertex of a diagram `K ⟶ X`. -/
theorem diagramVertex_surjective {K X : SSet.{u}} :
    Function.Surjective (SSet.diagramVertex : (K ⟶ X) → _) := by
  intro x
  refine ⟨lift (𝟙 K) (SSet.const (SSet.yonedaEquiv (𝟙 Δ[0]))) ≫
    MonoidalClosed.uncurry (SSet.yonedaEquiv.symm x), ?_⟩
  have h : fst K Δ[0] ≫ lift (𝟙 K) (SSet.const (SSet.yonedaEquiv (𝟙 Δ[0]))) = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  simp only [diagramVertex, ← Category.assoc, h, Category.id_comp,
    MonoidalClosed.curry_uncurry, Equiv.apply_symm_apply]

/-- Degenerate case: with no weak equivalences, `Fun^⊥(NC, B)` is all of `Fun(NC, B)`.
Catalogue: ht-def-relative-nerve-of-a-relative-category. -/
theorem bot_invertingFunctors (B : SSet.{max u v}) [B.Quasicategory] :
    (⊥ : MorphismProperty C).invertingFunctors B = ⊤ := by
  refine eq_top_iff.2 fun k σ _ i => ?_
  obtain ⟨g, hg⟩ := diagramVertex_surjective
    (((ihom (nerve C)).obj B).map (SimplexCategory.const ⦋0⦌ k.unop i).op σ)
  exact ⟨g, fun _ _ _ h => h.elim, hg.symm⟩

/-- In the nerve of a small category, the edge of `f` is an isomorphism edge iff `f` is
an isomorphism. -/
theorem edgeMk_isIso_iff {E : Type u} [SmallCategory E] {X Y : E} (f : X ⟶ Y) :
    (nerve.edgeMk f).IsEquivalence ↔ IsIso f := by
  refine ⟨fun h => ?_, fun hf => ?_⟩
  · unfold Edge.IsEquivalence at h
    have := (Truncated.HomotopyCategory.descOfTruncation
      (𝟙 ((SSet.truncation 2).obj (nerve E)))).map_isIso
      (Truncated.HomotopyCategory.homMk (nerve.edgeMk f).toTruncated)
    erw [Truncated.HomotopyCategory.descOfTruncation_map_homMk] at this
    have e : nerve.homEquiv ((nerve.edgeMk f).toTruncated.map (𝟙 ((SSet.truncation 2).obj
        (nerve E)))) = f := nerve.homEquiv_edgeMk f
    rwa [e] at this
  · exact isomorphisms_isInvertedOnNerve_id (C := E) f hf

/-- Non-instance: for `C = [1]` and `W = ⊤` the identity of `N[1]` is not a relative nerve (it
does not invert `0 ⟶ 1`).
Catalogue: ht-def-relative-nerve-of-a-relative-category. -/
theorem not_top_isRelativeNerve_id_fin_two :
    ¬ (⊤ : MorphismProperty (Fin 2)).IsRelativeNerve (𝟙 (nerve (Fin 2))) := by
  intro hp
  have h := IsRelativeNerve.isInvertedOnNerve _ hp
    (homOfLE (show (0 : Fin 2) ≤ 1 by decide)) trivial
  have h' : (nerve.edgeMk (homOfLE (show (0 : Fin 2) ≤ 1 by decide))).IsEquivalence := h
  have := (edgeMk_isIso_iff _).1 h'
  exact absurd (leOfHom (inv (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))) (by decide)

/-- In the pushout `NC ⊔_{⊔ Δ¹} ⊔ J` the edge of every weak equivalence has an inverse edge, with
the two `2`-simplices that witness it.
Catalogue: ht-con-relative-nerve-via-homotopy-pushout-in-the-joyal-model-struc. -/
theorem nonempty_invStruct_toNerveInvertingPushout {X Y : C} (f : X ⟶ Y) (hf : W f) :
    Nonempty ((nerve.edgeMk f).map W.toNerveInvertingPushout).InvStruct := by
  refine ⟨coherentIso.invStructOfEqMapHom
    (g := Limits.Sigma.ι (fun _ : {f : Arrow C // W f.hom} => coherentIso.{max u v})
      ⟨Arrow.mk f, hf⟩ ≫ pushout.inr _ _) ?_⟩
  have h := congrArg (Limits.Sigma.ι (fun _ : {f : Arrow C // W f.hom} => (Δ[1] : SSet.{max u v}))
    ⟨Arrow.mk f, hf⟩ ≫ ·) (pushout.condition (f := W.weakEquivalenceEdges)
      (g := W.weakEquivalenceIsos))
  simp only [weakEquivalenceEdges, weakEquivalenceIsos, Limits.Sigma.ι_desc_assoc,
    Limits.Sigma.ι_map_assoc] at h
  have h' := congrArg SSet.yonedaEquiv h
  simp only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h'
  exact h'

/-- Degenerate case: with no weak equivalences, `NC ⟶ NC ⊔_{⊔ Δ¹} ⊔ J` is an isomorphism.
Catalogue: ht-con-relative-nerve-via-homotopy-pushout-in-the-joyal-model-struc. -/
theorem bot_toNerveInvertingPushout_isIso :
    IsIso (⊥ : MorphismProperty C).toNerveInvertingPushout := by
  have : IsEmpty {f : Arrow C // (⊥ : MorphismProperty C) f.hom} := ⟨fun f => (f.2 : False)⟩
  have : IsIso (⊥ : MorphismProperty C).weakEquivalenceIsos :=
    ⟨⟨Limits.Sigma.desc fun b => isEmptyElim b, Limits.Sigma.hom_ext _ _ fun b => isEmptyElim b,
      Limits.Sigma.hom_ext _ _ fun b => isEmptyElim b⟩⟩
  show IsIso (pushout.inl _ _)
  infer_instance

/-- `W = ⊤`: the marked nerve marks every edge (it is `(NC)♯`).
Catalogue: ht-con-relative-nerve-via-marked-simplicial-sets. -/
theorem markedNerve_top_marked : (⊤ : MorphismProperty C).markedNerve.marked = Set.univ :=
  Set.eq_univ_of_forall fun _ => trivial

/-- Non-instance: for `W = iso` the edge `0 ⟶ 1` of `N[1]` is not marked.
Catalogue: ht-con-relative-nerve-via-marked-simplicial-sets. -/
theorem markedNerve_isomorphisms_not_marked :
    ComposableArrows.mk₁ (homOfLE (show (0 : Fin 2) ≤ 1 by decide)) ∉
      (isomorphisms (Fin 2)).markedNerve.marked := by
  intro h
  have h' : IsIso (ComposableArrows.mk₁ (homOfLE (show (0 : Fin 2) ≤ 1 by decide))).hom := h
  exact absurd (leOfHom h'.out.choose : (1 : Fin 2) ≤ 0) (by decide)

/-- The simplicial nerve of `τ` sends the edge `f : X ⟶ Y` to a simplicial functor
`C[Δ¹] ⟶ D` whose vertex `1` goes to `τY`.
Catalogue: ht-con-relative-nerve-via-hammock-localization. -/
theorem simplicialNerveMap_obj_one {D : Type u} [Category.{max u v} D] [SimplicialCategory D]
    (τ : C ⥤ D) {X Y : C} (f : X ⟶ Y) :
    EnrichedFunctor.obj (τ.simplicialNerveMap.app (Opposite.op ⦋1⦌) (ComposableArrows.mk₁ f))
      ⟨⟨1⟩⟩ = τ.obj Y := rfl

/-- The morphism part: the simplicial functor `C[Δ¹] ⟶ D` of the edge `f : X ⟶ Y` sends the
mapping space `0 ⟶ 1` of `C[Δ¹]` to the point `τ f` of `D(τX, τY)`.
Catalogue: ht-con-relative-nerve-via-hammock-localization. -/
theorem thickeningMap_map_zero_one {D : Type u} [Category.{max u v} D] [SimplicialCategory D]
    (τ : C ⥤ D) {X Y : C} (f : X ⟶ Y) :
    EnrichedFunctor.map (τ.thickeningMap (n := Opposite.op ⦋1⦌) (ComposableArrows.mk₁ f))
      ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ = toUnit _ ≫ eHomEquiv SSet (τ.map f) := by
  simp only [Functor.thickeningMap]
  rw [dif_pos (show (⟨0⟩ : ULift (Fin 2)) ≤ ⟨1⟩ from
    show (0 : Fin 2) ≤ 1 by decide)]
  rfl

/-- Degenerate case: `N_Δ` of the identity simplicial functor is the identity of `N_Δ(D)`.
Catalogue: ht-con-relative-nerve-via-hammock-localization. -/
theorem enrichedFunctor_simplicialNerveMap_id {D : Type u} [Category.{max u v} D]
    [SimplicialCategory D] :
    (EnrichedFunctor.id SSet.{max u v} D).simplicialNerveMap = 𝟙 (SimplicialNerve D) := rfl

/-- The candidate relative nerve (1.6.1) sends the vertex `X` of `NC` to `j(X)`.
Catalogue: ht-con-relative-nerve-via-hammock-localization. -/
theorem HammockFibrantReplacement.nerveMap_obj_vertex [W.ContainsIdentities]
    (R : W.HammockFibrantReplacement) (X : C) :
    EnrichedFunctor.obj (R.nerveMap.app (Opposite.op ⦋0⦌) (nerveEquiv.symm X)) ⟨⟨0⟩⟩ =
      R.functor.obj ⟨X⟩ :=
  rfl

/-- A Bergner fibrant replacement has Kan complexes as mapping spaces.
Catalogue: ht-con-relative-nerve-via-hammock-localization. -/
theorem HammockFibrantReplacement.kanComplex_sHom [W.ContainsIdentities]
    (R : W.HammockFibrantReplacement) (X Y : R.carrier) : (sHom X Y).KanComplex :=
  R.kanComplex X Y

end CategoryTheory.MorphismProperty

namespace RelativeCategorySanity

open CategoryTheory MorphismProperty Localization.Construction

/-- An isomorphism of simplicial sets is a categorical equivalence. -/
theorem isCategoricalEquivalence_of_isIso {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] :
    IsCategoricalEquivalence f := fun A => by
  have : IsIso (eHomWhiskerLeft SSet A f) :=
    ⟨⟨eHomWhiskerLeft SSet A (inv f), by simp [← eHomWhiskerLeft_comp],
      by simp [← eHomWhiskerLeft_comp]⟩⟩
  exact (Cat.equivOfIso (asIso (hoFunctor.map (eHomWhiskerLeft SSet A f)))).isEquivalence_functor

/-- Every map from `NC` to a quasi-category carries the edge of an isomorphism to an isomorphism
edge. -/
theorem isInvertedOnNerve_isomorphisms {C : Type u} [Category.{v} C] {B : SSet.{max u v}}
    [B.Quasicategory] (g : nerve C ⟶ B) : (isomorphisms C).IsInvertedOnNerve g := by
  intro X Y f (hf : IsIso f)
  have c₁ : Edge.CompStruct (nerve.edgeMk f) (nerve.edgeMk (inv f)) (Edge.id _) := by
    rw [← nerve.edgeMk_id]
    exact ((nerve.nonempty_compStruct_iff _ _ _).2 (IsIso.hom_inv_id f)).some
  have c₂ : Edge.CompStruct (nerve.edgeMk (inv f)) (nerve.edgeMk f) (Edge.id _) := by
    rw [← nerve.edgeMk_id]
    exact ((nerve.nonempty_compStruct_iff _ _ _).2 (IsIso.inv_hom_id f)).some
  exact edge_isIso_of_invStruct ((⟨nerve.edgeMk (inv f), c₁, c₂⟩ : Edge.InvStruct _).map g)

/-- Degenerate instance of `IsRelativeNerve`: `W = iso [1]` is only the identities of
`[1]` and `p = 𝟙 N[1]`, so nothing is localised. -/
theorem isRelativeNerve_finTwo :
    (isomorphisms (Fin 2)).IsRelativeNerve (𝟙 (nerve (Fin 2))) where
  quasicategory := inferInstance
  universal B _ := by
    have h : Subcomplex.range ((MonoidalClosed.pre (𝟙 (nerve (Fin 2)))).app B) ≤
        (isomorphisms (Fin 2)).invertingFunctors B := by
      intro k σ _ i
      obtain ⟨g, hg⟩ := diagramVertex_surjective
        (((ihom (nerve (Fin 2))).obj B).map (SimplexCategory.const ⦋0⦌ k.unop i).op σ)
      exact ⟨g, isInvertedOnNerve_isomorphisms g, hg.symm⟩
    refine ⟨h, ?_⟩
    have : IsIso (Subcomplex.lift _ h) := by
      have e : Subcomplex.lift _ h ≫ Subcomplex.ι _ = 𝟙 _ := by
        rw [Subcomplex.lift_ι, MonoidalClosed.pre_id, NatTrans.id_app]
      refine ⟨⟨Subcomplex.ι _, e, ?_⟩⟩
      rw [← cancel_mono (Subcomplex.ι _), Category.assoc, e, Category.comp_id, Category.id_comp]
    exact isCategoricalEquivalence_of_isIso _

section Hammock

variable {D : Type u} [Category.{v} D] [Quiver.IsThin D] (W : MorphismProperty D)

/-- In a thin category whose weak equivalences are endomorphisms, every reduced zigzag is a
single forward map. -/
theorem zigzags_eq_forward (hW : ∀ ⦃a b : D⦄ (w : a ⟶ b), W w → a = b) {x y : W.Zigzags}
    (σ : x ⟶ y) : ∃ f : x.as.obj ⟶ y.as.obj,
      σ = (CategoryTheory.Quotient.functor (ZigzagRel W)).map (ψ₁ W f) := by
  induction σ using CategoryTheory.Quotient.induction with
  | h p => ?_
  induction p using Paths.induction with
  | id =>
    exact ⟨𝟙 _, (CategoryTheory.Quotient.sound _ (ZigzagRel.id _)).symm⟩
  | @comp a b c p q ih =>
    obtain ⟨f, hf⟩ := ih
    rcases q with g | ⟨w, hw⟩
    · refine ⟨f ≫ g, ?_⟩
      rw [Functor.map_comp, hf]
      exact ((CategoryTheory.Quotient.sound _ (ZigzagRel.comp f g)).trans
        (Functor.map_comp _ _ _)).symm
    · obtain ⟨b⟩ := b
      obtain ⟨c⟩ := c
      obtain rfl : c = b := hW w hw
      obtain rfl : w = 𝟙 _ := Subsingleton.elim _ _
      refine ⟨f, ?_⟩
      rw [Functor.map_comp, hf]
      refine (congrArg (_ ≫ ·) (CategoryTheory.Quotient.sound _ (ZigzagRel.invId _ hw))).trans ?_
      exact Category.comp_id _

/-- Two parallel reduced zigzags in a thin category with endomorphic weak equivalences agree. -/
theorem zigzags_subsingleton (hW : ∀ ⦃a b : D⦄ (w : a ⟶ b), W w → a = b)
    (x y : W.Zigzags) : Subsingleton (x ⟶ y) := by
  refine ⟨fun σ τ => ?_⟩
  obtain ⟨f, hf⟩ := zigzags_eq_forward W hW σ
  obtain ⟨g, hg⟩ := zigzags_eq_forward W hW τ
  rw [hf, hg, Subsingleton.elim f g]

/-- Diagrams in a thin category, and their full subcategories, are thin. -/
theorem hammockDiagrams_isThin (J : Type) [SmallCategory J] :
    Quiver.IsThin (W.hammockDiagrams J).FullSubcategory := fun _ _ =>
  ⟨fun _ _ => ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ => Subsingleton.elim _ _))⟩

/-- For `W = identities`, a pointwise weak equivalence of `W`-diagrams in a thin category is an
identity of objects. -/
theorem hammockWeq_identities_eq (J : Type) [SmallCategory J]
    ⦃a b : ((identities D).hammockDiagrams J).FullSubcategory⦄ (w : a ⟶ b)
    (hw : (identities D).hammockWeq J w) : a = b := by
  have hobj : ∀ j, a.obj.obj j = b.obj.obj j := fun j => by
    obtain ⟨i, hi⟩ := (ofHoms_iff _ _).1 (hw j)
    exact (congrArg Arrow.left hi).trans (congrArg Arrow.right hi).symm
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  obtain rfl : a = b := CategoryTheory.Functor.ext hobj (fun _ _ _ => Subsingleton.elim _ _)
  rfl

/-- `L^H(D, ob D)(X, Y)` has at most one simplex in each degree when `D` is thin. -/
theorem hammockLocalization_identities_subsingleton (X Y : D) (k : SimplexCategoryᵒᵖ) :
    Subsingleton (((identities D).hammockLocalization X Y).obj k) := by
  have := hammockDiagrams_isThin (identities D) (SimplexCategory.toCat.obj k.unop)
  exact zigzags_subsingleton _ (hammockWeq_identities_eq _) _ _

end Hammock

/-- A simplicial set with at most one simplex in each degree is a Kan complex. -/
theorem kanComplex_of_subsingleton (Z : SSet.{u}) (hZ : ∀ k, Subsingleton (Z.obj k)) :
    KanComplex Z := by
  rw [KanComplex.iff]
  intro n i f _
  obtain ⟨j, hj⟩ : ∃ j : Fin (n + 2), j ≠ i := by
    by_cases h : i = 0
    exacts [⟨1, h ▸ by simp⟩, ⟨0, Ne.symm h⟩]
  refine ⟨yonedaEquiv.symm (Z.map (SimplexCategory.σ (Fin.last n)).op (yonedaEquiv (f j hj))),
    fun j' hj' => yonedaEquiv.injective (Subsingleton.elim _ _)⟩

/-- The identity of a simplicial set is a weak equivalence. -/
theorem isWeakEquivalence_id (X : SSet.{u}) : SSet.IsWeakEquivalence (𝟙 X) := fun _ _ =>
  ⟨fun g => ⟨g, by rw [Category.id_comp]; exact .refl g⟩,
    fun h h' hh => by simpa only [Category.id_comp] using hh⟩

/-- Degenerate instance of `HammockFibrantReplacement`: for `([1], ob [1])` (no
weak equivalence besides the identities) `L^H` already has Kan mapping spaces (each a point or
empty), and `j` is the identity. -/
def fibrantRepl_finTwo : (identities (Fin 2)).HammockFibrantReplacement where
  carrier := (identities (Fin 2)).HammockLocalization
  functor := EnrichedFunctor.id SSet _
  isDwyerKanEquivalence :=
    { essSurj := ⟨fun Y => ⟨Y, ⟨Iso.refl _⟩⟩⟩
      isWeakEquivalence _ _ := isWeakEquivalence_id _ }
  kanComplex X Y :=
    kanComplex_of_subsingleton _ (hammockLocalization_identities_subsingleton X.obj Y.obj)

end RelativeCategorySanity

