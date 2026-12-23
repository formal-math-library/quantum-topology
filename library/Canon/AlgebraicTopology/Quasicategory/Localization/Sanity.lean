import Canon.AlgebraicTopology.Quasicategory.Localization

universe v u

open CategoryTheory MonoidalCategory Simplicial

namespace SSet.QCat

variable {C : QCat.{u}}

/-- If every edge of `W` is already an equivalence, the identity `C ⟶ C` exhibits `C` as
`C[W⁻¹]`.
Catalogue: ht-def-localization-of-an-category-at-a-class-of-morphisms. -/
theorem isLocalization_id_of_isIso (W : Set (C.obj _⦋1⦌))
    (hW : ∀ ⦃x y : C.obj _⦋0⦌⦄ (e : Edge x y), e.edge ∈ W →
      IsIso (Truncated.HomotopyCategory.homMk e.toTruncated)) :
    IsLocalization (𝟙 C) W := by
  intro E
  let α := NatIso.ofComponents (F := 𝟭 _) (G := (Bicategory.precomposing C C E).obj (𝟙 C))
    (fun G => (Bicategory.leftUnitor G).symm) (fun η => Bicategory.leftUnitor_inv_naturality η)
  refine ⟨Functor.Full.of_iso α, Functor.Faithful.of_iso α,
    fun G => ⟨fun _ => ?_, fun _ => ⟨G, ⟨Bicategory.leftUnitor G⟩⟩⟩⟩
  intro x y e he
  exact Iso.isIso_hom ((hoFunctor.map G.hom).toFunctor.mapIso (@asIso _ _ _ _ _ (hW e he)))

/-- Conversely, if the identity `C ⟶ C` exhibits `C` as `C[W⁻¹]`, every edge of `W` is an
equivalence: the identity is a localization exactly at classes of equivalences.
Catalogue: ht-def-localization-of-an-category-at-a-class-of-morphisms. -/
theorem isIso_of_isLocalization_id {W : Set (C.obj _⦋1⦌)} (h : IsLocalization (𝟙 C) W)
    ⦃x y : C.obj _⦋0⦌⦄ (e : Edge x y) (he : e.edge ∈ W) :
    IsIso (Truncated.HomotopyCategory.homMk e.toTruncated) := by
  have := ((h C).2.2 (𝟙 C)).1 ⟨𝟙 C, ⟨Bicategory.leftUnitor _⟩⟩ e he
  have e1 : hoFunctor.map (𝟙 C.obj) = 𝟙 (hoFunctor.obj C.obj) := hoFunctor.map_id C.obj
  exact (congrArg (fun F : hoFunctor.obj C.obj ⟶ hoFunctor.obj C.obj => IsIso (F.toFunctor.map
    (Truncated.HomotopyCategory.homMk e.toTruncated))) e1).mp this

/-- A localization `f : C ⟶ C[W⁻¹]` inverts `W`.
Catalogue: ht-def-localization-of-an-category-at-a-class-of-morphisms. -/
theorem IsLocalization.inverts {D : QCat.{u}} {f : C ⟶ D} {W : Set (C.obj _⦋1⦌)}
    (h : IsLocalization f W) : Inverts W f :=
  ((h D).2.2 f).1 ⟨𝟙 D, ⟨Bicategory.rightUnitor f⟩⟩

end SSet.QCat

namespace SSet

variable {X : SSet.{u}} {S : Set (X _⦋1⦌)}

/-- A quasisaturated collection contains every identity (degenerate) edge.
Catalogue: ht-def-quasisaturated-collection-of-morphisms. -/
theorem IsQuasisaturated.id_mem (hS : IsQuasisaturated X S) (y : X _⦋0⦌) :
    (Edge.id y).edge ∈ S :=
  hS.1 (Edge.id y) (by
    have h := Truncated.HomotopyCategory.homMk_id (V := (truncation 2).obj X) y
    exact (congrArg IsIso h).mpr inferInstance)

/-- A quasisaturated collection is closed under homotopy of edges (in each of the four forms).
Catalogue: ht-def-quasisaturated-collection-of-morphisms. -/
theorem IsQuasisaturated.mem_of_homotopic (hS : IsQuasisaturated X S) {x y : X _⦋0⦌}
    {f g : Edge x y} (hf : f.edge ∈ S) (hfg : Edge.Homotopic f g) : g.edge ∈ S := by
  rcases hfg with τ | τ | τ | τ
  · exact (hS.2.1 τ).1 hf (hS.id_mem y)
  · exact (hS.2.1 τ).2.2 (hS.id_mem y) hf
  · exact (hS.2.1 τ).1 (hS.id_mem x) hf
  · exact (hS.2.1 τ).2.1 (hS.id_mem x) hf

/-- The empty collection of edges of a nonempty simplicial set is not quasisaturated.
Catalogue: ht-def-quasisaturated-collection-of-morphisms. -/
theorem not_isQuasisaturated_empty (x : X _⦋0⦌) : ¬ IsQuasisaturated X ∅ :=
  fun h => by simpa using h.id_mem x

/-- The collection of all edges is quasisaturated.
Catalogue: ht-def-quasisaturated-collection-of-morphisms. -/
theorem isQuasisaturated_univ : IsQuasisaturated X Set.univ := by
  refine ⟨?_, ?_, ?_⟩ <;> intros <;> simp

section CobaseChange

open CartesianMonoidalCategory MonoidalClosed Limits SimplicialCategory

/-- The span `cobaseChangeSpan g f` sends the horn edge `{0, 1}` to `g`.
Catalogue: ht-def-quasisaturated-collection-of-morphisms. -/
theorem cobaseChangeSpan_ι₀₁ {x y x'' : X _⦋0⦌} (g : Edge x x'') (f : Edge x y) :
    horn₂₀.ι₀₁ ≫ cobaseChangeSpan g f = yonedaEquiv.symm g.edge :=
  horn₂₀.isPushout.inl_desc _ _ _

/-- The span `cobaseChangeSpan g f` sends the horn edge `{0, 2}` to `f`.
Catalogue: ht-def-quasisaturated-collection-of-morphisms. -/
theorem cobaseChangeSpan_ι₀₂ {x y x'' : X _⦋0⦌} (g : Edge x x'') (f : Edge x y) :
    horn₂₀.ι₀₂ ≫ cobaseChangeSpan g f = yonedaEquiv.symm f.edge :=
  horn₂₀.isPushout.inr_desc _ _ _

namespace LocalizationSanity

/-- Restriction of exponentials is precomposition. -/
theorem curry_eHomWhiskerRight {A A' W B : SSet.{u}} (f : A' ⟶ A) (k : A ⊗ W ⟶ B) :
    curry k ≫ eHomWhiskerRight SSet f B = curry (f ▷ W ≫ k) := by
  ext n x
  apply Functor.functorHom_ext
  intro m g
  ext y
  rfl

/-- The constant map `B ⟶ B^{Δ⁰}` is `curry snd`. -/
theorem toEHomStdSimplexZero_eq (B : SSet.{u}) :
    B.toEHomStdSimplexZero = curry (snd _ _) := by
  ext n x
  rfl

/-- The endpoint `i` of a transformation `ℓ : K ⟶ X^{Δ¹}`, uncurried, given as `q`. -/
theorem evVertex_cond {K W : SSet.{u}} (ℓ : W ⟶ (ihom K).obj (sHom Δ[1] X))
    (q : K ⊗ W ⟶ X) (i : Fin 2)
    (h : ℓ ≫ (ihom K).map (X.evVertex i) = curry (q ≫ X.toEHomStdSimplexZero)) :
    (const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ W) ≫
      uncurry (uncurry ℓ) = snd Δ[0] (K ⊗ W) ≫ q := by
  apply curry_injective
  rw [← curry_eHomWhiskerRight, curry_uncurry]
  change uncurry ℓ ≫ X.evVertex i = _
  rw [← uncurry_natural_right, h, uncurry_curry, toEHomStdSimplexZero_eq]
  exact (curry_natural_left _ _).symm.trans (congrArg curry (whiskerLeft_snd _ _))

/-- The legs of a cocone are the first projection of the pullback. -/
theorem coconeLegs_eq {K : SSet.{u}} {p : K ⟶ X} (c : (coconeSpace p) _⦋0⦌) :
    yonedaEquiv.symm (coconeLegs c) = yonedaEquiv.symm c ≫ pullback.fst _ _ := by
  apply yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, yonedaEquiv_comp, Equiv.apply_symm_apply]
  rfl

/-- The legs of a cocone at `{0} × K` are the diagram. -/
theorem coconeLegs_cond_zero {K : SSet.{u}} {p : K ⟶ X} (c : (coconeSpace p) _⦋0⦌) :
    (const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ Δ[0]) ≫
      uncurry (uncurry (yonedaEquiv.symm (coconeLegs c))) = snd Δ[0] _ ≫ fst K Δ[0] ≫ p := by
  refine evVertex_cond _ _ 0 ?_
  have := congrArg (fun t ↦ yonedaEquiv.symm c ≫ t ≫ fst _ _) (pullback.condition
    (f := lift ((ihom K).map (X.evVertex 0)) ((ihom K).map (X.evVertex 1)))
    (g := lift (const (diagramVertex (p ≫ X.toEHomStdSimplexZero)))
      (curry (snd K X ≫ X.toEHomStdSimplexZero))))
  simp only [Category.assoc, lift_fst, comp_const] at this
  refine (congrArg (· ≫ (ihom K).map (X.evVertex 0)) (coconeLegs_eq c)).trans ?_
  rw [Category.assoc, this, ← yonedaEquiv_symm_zero, diagramVertex,
    Equiv.symm_apply_apply, Category.assoc]

/-- The legs of a cocone at `{1} × K` are constant at the apex. -/
theorem coconeLegs_cond_one {K : SSet.{u}} {p : K ⟶ X} (c : (coconeSpace p) _⦋0⦌) :
    (const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ Δ[0]) ≫
      uncurry (uncurry (yonedaEquiv.symm (coconeLegs c))) =
        snd Δ[0] _ ≫ snd K Δ[0] ≫ yonedaEquiv.symm c ≫ pullback.snd _ _ := by
  refine evVertex_cond _ _ 1 ?_
  have := congrArg (fun t ↦ yonedaEquiv.symm c ≫ t ≫ snd _ _) (pullback.condition
    (f := lift ((ihom K).map (X.evVertex 0)) ((ihom K).map (X.evVertex 1)))
    (g := lift (const (diagramVertex (p ≫ X.toEHomStdSimplexZero)))
      (curry (snd K X ≫ X.toEHomStdSimplexZero))))
  simp only [Category.assoc, lift_snd] at this
  refine (congrArg (· ≫ (ihom K).map (X.evVertex 1)) (coconeLegs_eq c)).trans ?_
  rw [Category.assoc, this, ← Category.assoc (yonedaEquiv.symm c),
    ← curry_natural_left (yonedaEquiv.symm c ≫ pullback.snd _ _)
      (snd K X ≫ X.toEHomStdSimplexZero), whiskerLeft_snd_assoc]
  simp only [Category.assoc]

/-- The vertex `0` of `Δ¹` is the face `δ 1`. -/
theorem const_obj₀_zero :
    (const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) = stdSimplex.δ 1 := by
  apply yonedaEquiv.injective
  decide

/-- The vertex `1` of `Δ¹` is the face `δ 0`. -/
theorem const_obj₀_one :
    (const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) = stdSimplex.δ 0 := by
  apply yonedaEquiv.injective
  decide

/-- The vertex `i` of `cobaseChangeEdge c` is the value of the legs at `(i, 1)`. -/
theorem cobaseChangeEdge_restrict {x y x'' : X _⦋0⦌} {g : Edge x x''} {f : Edge x y}
    (c : (coconeSpace (cobaseChangeSpan g f)) _⦋0⦌) (i : Fin 2) :
    yonedaEquiv ((const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
      lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm 1)) ≫
        uncurry (lift horn₂₀.ι₀₁ (stdSimplex.isTerminalObj₀.from _) ≫
          uncurry (yonedaEquiv.symm (coconeLegs c)))) =
    yonedaEquiv (lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 1) ≫
      lift horn₂₀.ι₀₁ (stdSimplex.isTerminalObj₀.from _)) ≫
        (const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ _ ≫
          uncurry (uncurry (yonedaEquiv.symm (coconeLegs c)))) := by
  rw [uncurry_natural_left]
  rfl

end LocalizationSanity

open LocalizationSanity in
/-- The cobase change `f'' = cobaseChangeEdge c` starts at `x''`, the target of `g`.
Catalogue: ht-def-quasisaturated-collection-of-morphisms. -/
theorem δ_one_cobaseChangeEdge {x y x'' : X _⦋0⦌} {g : Edge x x''} {f : Edge x y}
    (c : (coconeSpace (cobaseChangeSpan g f)) _⦋0⦌) : X.δ 1 (cobaseChangeEdge c) = x'' := by
  rw [cobaseChangeEdge, ← stdSimplex.yonedaEquiv_δ_comp, ← const_obj₀_zero,
    cobaseChangeEdge_restrict, coconeLegs_cond_zero, lift_snd_assoc, Category.assoc,
    lift_fst_assoc, cobaseChangeSpan_ι₀₁, const_obj₀_one, stdSimplex.δ_comp_yonedaEquiv_symm,
    g.tgt_eq, Equiv.apply_symm_apply]

open LocalizationSanity in
/-- The cobase change `f'' = cobaseChangeEdge c` ends at the apex of the cocone `c`.
Catalogue: ht-def-quasisaturated-collection-of-morphisms. -/
theorem δ_zero_cobaseChangeEdge {x y x'' : X _⦋0⦌} {g : Edge x x''} {f : Edge x y}
    (c : (coconeSpace (cobaseChangeSpan g f)) _⦋0⦌) :
    X.δ 0 (cobaseChangeEdge c) = coconeApex c := by
  rw [cobaseChangeEdge, ← stdSimplex.yonedaEquiv_δ_comp, ← const_obj₀_one,
    cobaseChangeEdge_restrict, coconeLegs_cond_one, lift_snd_assoc, Category.assoc,
    lift_snd_assoc, ← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (𝟙 _),
    Category.id_comp, yonedaEquiv_comp, Equiv.apply_symm_apply]
  rfl

end CobaseChange

/-- `S` is contained in the quasisaturated collection it generates.
Catalogue: ht-def-quasisaturated-collection-generated-by-s. -/
theorem subset_quasisaturation (S : Set (X _⦋1⦌)) : S ⊆ quasisaturation X S :=
  fun _ he => Set.mem_sInter.2 fun _ hT => hT.1 he

/-- The quasisaturated collection generated by `S` contains every cobase change of an edge of
`S` along a pushout.
Catalogue: ht-def-quasisaturated-collection-generated-by-s. -/
theorem cobaseChangeEdge_mem_quasisaturation {x y x'' : X _⦋0⦌} (f : Edge x y)
    (g : Edge x x'') (c : (coconeSpace (cobaseChangeSpan g f)) _⦋0⦌) (hc : IsColimitCocone c)
    (hf : f.edge ∈ S) : cobaseChangeEdge c ∈ quasisaturation X S :=
  Set.mem_sInter.2 fun _ hT => hT.2.2.2 f g c hc (hT.1 hf)

/-- A quasisaturated collection generates itself.
Catalogue: ht-def-quasisaturated-collection-generated-by-s. -/
theorem quasisaturation_eq_self (hS : IsQuasisaturated X S) : quasisaturation X S = S :=
  Set.Subset.antisymm (fun _ he => Set.mem_sInter.1 he S ⟨subset_rfl, hS⟩)
    (subset_quasisaturation S)

/-- The explicit description of Mathlib's 0-skeleton `K.skeleton 1`, the discrete part
`vertexDegenerations K`: a simplex lies in it iff it is a total degeneracy of a vertex.
Catalogue: ht-not-convention-that-ac-is-regarded-as-a-discrete-simplicial-cate. -/
theorem mem_skeleton_one_iff (K : SSet.{u}) {m : SimplexCategoryᵒᵖ} (σ : K.obj m) :
    σ ∈ (K.skeleton 1).obj m ↔
      ∃ v : K _⦋0⦌, K.map (SimplexCategory.const m.unop ⦋0⦌ 0).op v = σ := by
  constructor
  · intro hσ
    change σ ∈ (⨆ (i : Fin 1) (y : K.nonDegenerate i), Subcomplex.ofSimplex y.1).obj m at hσ
    simp only [Subfunctor.iSup_obj, Set.mem_iUnion] at hσ
    obtain ⟨⟨i, hi⟩, y, hy⟩ := hσ
    obtain rfl : i = 0 := by omega
    obtain ⟨f, rfl⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hy
    exact ⟨y.1, congrArg (fun g => K.map g y.1) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))⟩
  · rintro ⟨v, rfl⟩
    exact (K.skeleton 1).map _ (K.mem_skeleton v)

/-- Every vertex lies in the discrete part `K.skeleton 1`: it is its own (trivial) total
degeneracy.
Catalogue: ht-not-convention-that-ac-is-regarded-as-a-discrete-simplicial-cate. -/
theorem vertexDegenerations_zero (K : SSet.{u}) :
    K.vertexDegenerations.obj (Opposite.op ⦋0⦌) = Set.univ :=
  Set.eq_univ_of_forall fun x => K.mem_skeleton x

/-- An edge of the discrete part `K.skeleton 1` has equal source and target; so the
non-degenerate edge of `Δ[1]` is not in it.
Catalogue: ht-not-convention-that-ac-is-regarded-as-a-discrete-simplicial-cate. -/
theorem vertexDegenerations_one_faces (K : SSet.{u}) (σ : K _⦋1⦌)
    (hσ : σ ∈ K.vertexDegenerations.obj (Opposite.op ⦋1⦌)) : K.δ 0 σ = K.δ 1 σ := by
  obtain ⟨v, rfl⟩ := (mem_skeleton_one_iff K σ).1 hσ
  simp only [SimplicialObject.δ, ← Functor.map_comp_apply, ← op_comp]
  rw [Subsingleton.elim (SimplexCategory.δ 0 ≫ _) (SimplexCategory.δ 1 ≫ _)]

end SSet

namespace HomotopicalAlgebra

variable {A : Type u} [Category.{v} A] [ModelCategory A]

/-- A map exhibiting the underlying ∞-category of `A` sends every weak equivalence between
cofibrant objects to an equivalence.
Catalogue: ht-def-underlying-category-of-a-model-category. -/
theorem IsUnderlyingInfinityCategory.inverts {C : SSet.QCat.{max u v}}
    {f : cofibrantNerve A ⟶ C} (h : IsUnderlyingInfinityCategory f) :
    SSet.QCat.Inverts (cofibrantWeakEquivalences A) f :=
  SSet.QCat.IsLocalization.inverts h

/-- If the weak equivalences between cofibrant objects are already equivalences of `N(Ac)`,
then `N(Ac)` is its own underlying ∞-category, through the identity.
Catalogue: ht-def-underlying-category-of-a-model-category. -/
theorem isUnderlyingInfinityCategory_id
    (hW : ∀ ⦃x y : (cofibrantNerve A).obj _⦋0⦌⦄ (e : SSet.Edge x y),
      e.edge ∈ cofibrantWeakEquivalences A →
        IsIso (SSet.Truncated.HomotopyCategory.homMk e.toTruncated)) :
    IsUnderlyingInfinityCategory (𝟙 (cofibrantNerve A)) :=
  SSet.QCat.isLocalization_id_of_isIso _ hW

/-- The identity edge of a cofibrant object lies in `W`.
Catalogue: ht-def-underlying-category-of-a-model-category. -/
theorem id_mem_cofibrantWeakEquivalences (X : A) [IsCofibrant X] :
    (ComposableArrows.mk₁ (𝟙 (CofibrantObject.mk X)) : (cofibrantNerve A).obj _⦋1⦌) ∈
      cofibrantWeakEquivalences A :=
  (weakEquivalences A).id_mem _

namespace TrivialModelType

open MorphismProperty

/-- The weak equivalences of `Type`: the bijections. -/
abbrev categoryWithWeakEquivalences : CategoryWithWeakEquivalences Type := ⟨isomorphisms Type⟩

/-- Every map of `Type` is a cofibration. -/
abbrev categoryWithCofibrations : CategoryWithCofibrations Type := ⟨⊤⟩

/-- Every map of `Type` is a fibration. -/
abbrev categoryWithFibrations : CategoryWithFibrations Type := ⟨⊤⟩

attribute [local instance] categoryWithWeakEquivalences categoryWithCofibrations
  categoryWithFibrations

/-- `f = 𝟙 ≫ f`: a trivial cofibration followed by a fibration. -/
def factTrivCof {X Y : Type} (f : X ⟶ Y) :
    (trivialCofibrations Type).MapFactorizationData (fibrations Type) f where
  Z := X
  i := 𝟙 X
  p := f
  hi := ⟨trivial, (isomorphisms Type).id_mem X⟩
  hp := trivial

/-- `f = f ≫ 𝟙`: a cofibration followed by a trivial fibration. -/
def factCof {X Y : Type} (f : X ⟶ Y) :
    (cofibrations Type).MapFactorizationData (trivialFibrations Type) f where
  Z := Y
  i := f
  p := 𝟙 Y
  hi := trivial
  hp := ⟨trivial, (isomorphisms Type).id_mem Y⟩

/-- The trivial model structure on `Type`. -/
abbrev modelCategory : ModelCategory Type where
  cm2 := by change (isomorphisms Type).HasTwoOutOfThreeProperty; infer_instance
  cm3a := by change (isomorphisms Type).IsStableUnderRetracts; infer_instance
  cm3b := ⟨fun _ _ ↦ by constructor⟩
  cm3c := ⟨fun _ _ ↦ by constructor⟩
  cm4a i p _ hi _ := by
    have : IsIso i := hi.1
    infer_instance
  cm4b i p _ _ hp := by
    have : IsIso p := hp.1
    infer_instance
  cm5a := ⟨fun f ↦ ⟨factTrivCof f⟩⟩
  cm5b := ⟨fun f ↦ ⟨factCof f⟩⟩

attribute [local instance] modelCategory

/-- Every set is cofibrant in the trivial model structure. -/
theorem isCofibrant (X : Type) : IsCofibrant X := ⟨trivial⟩

attribute [local instance] isCofibrant

/-- Exclusion: in the trivial model structure on `Type`, the edge `Bool ⟶ Unit` of `N(Ac)` is not
in `W`, since it is not a bijection.
Catalogue: ht-def-underlying-category-of-a-model-category. -/
theorem not_mem_cofibrantWeakEquivalences :
    (ComposableArrows.mk₁ (CofibrantObject.homMk (TypeCat.ofHom (fun _ => ()) : Bool ⟶ Unit)) :
      (cofibrantNerve Type).obj _⦋1⦌) ∉ cofibrantWeakEquivalences Type := by
  intro h
  have h' : IsIso (TypeCat.ofHom (fun _ => ()) : Bool ⟶ Unit) := h
  exact absurd (((isIso_iff_bijective _).1 h').1 (a₁ := true) (a₂ := false) rfl) (by decide)

end TrivialModelType

variable [SimplicialCategory A]

namespace CofibrantFibrantCorrespondence

/-- Between objects over `0`, every simplex of `Map_M` is a total degeneracy of a vertex:
`Map_M((0, X), (0, Y))` is the discrete simplicial set `Hom_A(X, Y)`.
Catalogue: ht-not-convention-that-ac-is-regarded-as-a-discrete-simplicial-cate. -/
theorem exists_vertex_of_idx_eq_zero {x y : CofibrantFibrantCorrespondence A} (hy : y.idx = 0)
    {m : SimplexCategoryᵒᵖ} (σ : (x ⟶[SSet.{v}] y).obj m) :
    ∃ w : (x.obj ⟶[SSet.{v}] y.obj) _⦋0⦌,
      (x.obj ⟶[SSet.{v}] y.obj).map (SimplexCategory.const m.unop ⦋0⦌ 0).op w = σ.1 := by
  rcases σ.2 with h | ⟨_, h⟩
  · exact absurd (hy.symm.trans h) (by decide)
  · exact (SSet.mem_skeleton_one_iff _ _).1 h

/-- There are no simplices from an object over `1` to an object over `0`.
Catalogue: ht-con-correspondence-m-between-cofibrant-objects-and-fibrant-cofib. -/
theorem isEmpty_of_idx {x y : CofibrantFibrantCorrespondence A} (hx : x.idx = 1)
    (hy : y.idx = 0) (m : SimplexCategoryᵒᵖ) : IsEmpty ((x ⟶[SSet.{v}] y).obj m) := by
  refine ⟨fun σ => ?_⟩
  rcases σ.2 with h | ⟨h, _⟩
  · exact absurd (hy.symm.trans h) (by decide)
  · exact absurd (hx.symm.trans h) (by decide)

/-- Into an object over `1`, `Map_M` is all of `Map_A`.
Catalogue: ht-con-correspondence-m-between-cofibrant-objects-and-fibrant-cofib. -/
theorem mem_mapping_of_idx_eq_one {x y : CofibrantFibrantCorrespondence A} (hy : y.idx = 1)
    {m : SimplexCategoryᵒᵖ} (σ : (x.obj ⟶[SSet.{v}] y.obj).obj m) :
    σ ∈ (mapping x y).obj m :=
  Or.inl hy

end CofibrantFibrantCorrespondence

end HomotopicalAlgebra

namespace CategoryTheory.SimplicialCategory

variable {C : Type u} [EnrichedCategory SSet.{v} C] {X : C}

/-- For an interval object `Δ¹ ⊗ X`, maps `Δ¹ ⊗ X ⟶ Y` (vertices of `Map(Δ¹ ⊗ X, Y)`) correspond
to maps `Δ¹ ⟶ Map(X, Y)`.
Catalogue: ht-def-cylinder-object-4. -/
theorem IntervalObject.nonempty_vertexEquiv (T : IntervalObject X) (Y : C) :
    Nonempty ((T.obj ⟶[SSet.{v}] Y) _⦋0⦌ ≃ (Δ[1] ⟶ (X ⟶[SSet.{v}] Y))) :=
  ⟨(SSet.unitHomEquiv _).symm.trans <| (Iso.homCongr (Iso.refl _) (T.homIso Y)).trans <|
    ((ihom.adjunction (Δ[1] : SSet.{v})).homEquiv _ _).symm.trans <|
      Iso.homCongr (ρ_ Δ[1]) (Iso.refl _)⟩

/-- For an interval object `Δ¹ ⊗ X`, maps `Δ¹ ⊗ X ⟶ Y` correspond to edges of `Map(X, Y)`,
i.e. to homotopies of maps `X ⟶ Y`.
Catalogue: ht-def-cylinder-object-4. -/
theorem IntervalObject.nonempty_edgeEquiv (T : IntervalObject X) (Y : C) :
    Nonempty ((T.obj ⟶[SSet.{v}] Y) _⦋0⦌ ≃ (X ⟶[SSet.{v}] Y) _⦋1⦌) :=
  (T.nonempty_vertexEquiv Y).map fun e => e.trans SSet.yonedaEquiv

/-- The unit `h : Δ¹ ⟶ Map(X, Δ¹ ⊗ X)` is recovered from the defining isomorphism: `homIso` sends
the identity of `Δ¹ ⊗ X` to the transpose of `h`.
Catalogue: ht-def-cylinder-object-4. -/
theorem IntervalObject.eId_comp_homIso (T : IntervalObject X) :
    eId SSet.{v} T.obj ≫ (T.homIso T.obj).hom =
      MonoidalClosed.curry ((ρ_ Δ[1]).hom ≫ T.unit) := by
  change eId SSet.{v} T.obj ≫ tensorComparison SSet.{v} T.unit T.obj = _
  rw [tensorComparison, ← MonoidalClosed.curry_natural_left, whisker_exchange_assoc]
  congr 1
  have h : (X ⟶[SSet.{v}] T.obj) ◁ eId SSet.{v} T.obj ≫ eComp SSet.{v} X T.obj T.obj =
      (ρ_ _).hom := by
    rw [← cancel_epi (ρ_ _).inv, Iso.inv_hom_id, ← Category.assoc]
    exact e_comp_id SSet.{v} X T.obj
  rw [h, rightUnitor_naturality]

end CategoryTheory.SimplicialCategory

