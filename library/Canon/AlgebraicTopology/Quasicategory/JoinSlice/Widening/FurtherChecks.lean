import Canon.AlgebraicTopology.Quasicategory.JoinSlice
import Canon.AlgebraicTopology.Quasicategory.JoinSlice.Widening.Agreement
import Canon.AlgebraicTopology.Quasicategory.Slice

universe u

namespace SSet.JoinSliceFurtherChecks

open CategoryTheory MonoidalCategory Limits Simplicial Opposite
open AugmentedSimplexCategory (equivAugmentedSimplicialObject inclusion inl)

/-- `X` trivially augmented, as a presheaf on `Δ₊`. -/
local notation "⟪" X "⟫" => JoinSliceAgreement.aug X

/-- `p` on trivial augmentations. -/
local notation "⟪" p "⟫ₘ" => JoinSliceAgreement.augMap p

/-- In `Δ₊`, `f₁ ⊗ f₂` with `f₁` out of `[m]` and `f₂` out of `∅` is `f₁` followed by the
inclusion. -/
lemma of_tensorHom_star {m : SimplexCategory} {a x : AugmentedSimplexCategory}
    (f₁ : WithInitial.of m ⟶ a) (f₂ : WithInitial.star ⟶ x) : f₁ ⊗ₘ f₂ = f₁ ≫ inl a x :=
  (Category.id_comp (f₁ ⊗ₘ f₂)).symm.trans (AugmentedSimplexCategory.inl_comp_tensorHom f₁ f₂)

/-- Maps `L ⋆ K ⟶ C` are the natural families `L₊(a) × K₊(b) → C₊(a ⊗ b)`: the
drop/trivial-augmentation adjunction and the left Kan extension along `⊗`. -/
noncomputable def joinHomEquivLeft (L K C : SSet.{u}) :
    (join.obj (L, K) ⟶ C) ≃ ((externalProductBifunctor _ _ (Type u)).obj (⟪L⟫, ⟪K⟫) ⟶
      tensor AugmentedSimplexCategoryᵒᵖ ⋙ ⟪C⟫) :=
  (JoinSliceAgreement.dropHomEquiv (Augmented.presheafJoin.obj (⟪L⟫, ⟪K⟫)) C).trans
    (Functor.homEquivOfIsLeftKanExtension _
      ((tensor AugmentedSimplexCategoryᵒᵖ).lanUnit.app
        ((externalProductBifunctor _ _ (Type u)).obj (⟪L⟫, ⟪K⟫))) ⟪C⟫)

/-- Under `joinHomEquivLeft`, restricting to `p` on `L` says that the components at `b = ∅`
are `p` (at `a = [m]`; at `a = ∅` both sides lie in the point). -/
lemma joinHomEquivLeft_cond_iff {L K C : SSet.{u}} (p : L ⟶ C) (g : join.obj (L, K) ⟶ C) :
    (joinInl L).app K ≫ g = p ↔ ∀ (m : SimplexCategory) (y : L.obj (op m)),
      (joinHomEquivLeft L K C g).app (op (.of m), op .star)
        (JoinSliceAgreement.extPair (P := ⟪L⟫) y JoinSliceAgreement.termPt) =
          (⟪p⟫ₘ).app (op (.of m)) y := by
  constructor
  · intro h m y
    exact congrArg (fun q ↦ q.app (op m) y) h
  · intro h
    ext m y
    exact h m.unop y

/-- Naturality of the inverse of `familyEquivHomLeft` at components out of `K₊([b])`. -/
lemma familyEquivHomLeft_symm_naturality {K L C : SSet.{u}} {p : L ⟶ C} (f : K ⟶ sliceUnder p)
    {A A' : AugmentedSimplexCategoryᵒᵖ} (fa : A ⟶ A') {b b' : SimplexCategory} (θ : b' ⟶ b)
    (y : ⟪L⟫.obj A) (k : K.obj (op b)) :
    (f.app (op b') (K.map θ.op k)).1.app A' (⟪L⟫.map fa y) =
      ⟪C⟫.map (fa.unop ⊗ₘ inclusion.map θ).op ((f.app (op b) k).1.app A y) := by
  let v := f.app (op b) k
  have h1 := congrArg (fun w ↦ w.1.app A' (⟪L⟫.map fa y)) (NatTrans.naturality_apply f θ.op k)
  have h2 := congrArg (⟪C⟫.map (A'.unop ◁ inclusion.map θ).op)
    (NatTrans.naturality_apply v.1 fa y)
  have h3 := (Functor.map_comp_apply ⟪C⟫ (fa.unop ▷ inclusion.obj b).op
    (A'.unop ◁ inclusion.map θ).op (v.1.app A y)).symm
  have h4 := congrArg (fun g ↦ ⟪C⟫.map (Quiver.Hom.op g) (v.1.app A y))
    (tensorHom_def' fa.unop (inclusion.map θ)).symm
  exact h1.trans (h2.trans (h3.trans h4))

/-- The two sides of the universal property of `C_{p/}`: natural families
`L₊(a) × K₊(b) → C₊(a ⊗ b)` that are `p` at `b = ∅` are the maps `K ⟶ C_{p/}`. -/
noncomputable def familyEquivHomLeft {K L C : SSet.{u}} (p : L ⟶ C) :
    {φ : (externalProductBifunctor _ _ (Type u)).obj (⟪L⟫, ⟪K⟫) ⟶
        tensor AugmentedSimplexCategoryᵒᵖ ⋙ ⟪C⟫ //
      ∀ (m : SimplexCategory) (y : L.obj (op m)),
        φ.app (op (.of m), op .star)
          (JoinSliceAgreement.extPair (P := ⟪L⟫) y JoinSliceAgreement.termPt) =
            (⟪p⟫ₘ).app (op (.of m)) y} ≃ (K ⟶ sliceUnder p) where
  toFun φ :=
    { app n := ↾fun k ↦
        ⟨{ app a := ↾fun y ↦ φ.1.app (a, op (.of n.unop)) (JoinSliceAgreement.extPair y k)
           naturality a a' g := by
             ext y
             refine Eq.trans ?_ (NatTrans.naturality_apply φ.1
               ((g, 𝟙 _) : (a, op (WithInitial.of n.unop)) ⟶ (a', op (WithInitial.of n.unop)))
               (JoinSliceAgreement.extPair y k))
             exact congrArg (φ.1.app _)
               (Prod.ext rfl (by exact (Functor.map_id_apply K n k).symm)) },
          fun a σ ↦ by
            rcases a with ⟨a | a⟩
            · let f : (op (WithInitial.of a), op (WithInitial.of n.unop)) ⟶
                  (op (WithInitial.of a), op WithInitial.star) :=
                (𝟙 _, (WithInitial.starInitial.to (WithInitial.of n.unop)).op)
              have h := NatTrans.naturality_apply φ.1 f (JoinSliceAgreement.extPair σ k)
              have e : (inl (WithInitial.of a) (inclusion.obj n.unop)).op =
                  (tensor AugmentedSimplexCategoryᵒᵖ).map f :=
                congrArg Quiver.Hom.op
                  ((of_tensorHom_star (𝟙 _) _).trans (Category.id_comp _)).symm
              have h3 : ⟪C⟫.map (inl (WithInitial.of a) (inclusion.obj n.unop)).op
                  (φ.1.app (op (WithInitial.of a), op (WithInitial.of n.unop))
                    (JoinSliceAgreement.extPair σ k)) =
                  ⟪C⟫.map ((tensor AugmentedSimplexCategoryᵒᵖ).map f)
                    (φ.1.app (op (WithInitial.of a), op (WithInitial.of n.unop))
                      (JoinSliceAgreement.extPair σ k)) := by
                rw [e]
                rfl
              have h4 : ((externalProductBifunctor _ _ (Type u)).obj (⟪L⟫, ⟪K⟫)).map f
                  (JoinSliceAgreement.extPair σ k) =
                    JoinSliceAgreement.extPair σ JoinSliceAgreement.termPt :=
                Prod.ext (by exact Functor.map_id_apply ⟪L⟫ _ σ)
                  (Subsingleton.elim (α := ⊤_ (Type u)) _ _)
              exact (h3.trans h.symm).trans ((congrArg (φ.1.app _) h4).trans (φ.2 _ σ))
            · exact Subsingleton.elim (α := ⊤_ (Type u)) _ _⟩
      naturality n m θ := by
        ext k
        refine Subtype.ext (NatTrans.ext (funext fun a ↦ ?_))
        ext y
        refine Eq.trans ?_ (NatTrans.naturality_apply φ.1
          ((𝟙 a, (inclusion.map θ.unop).op) :
            (a, op (WithInitial.of n.unop)) ⟶ (a, op (WithInitial.of m.unop)))
          (JoinSliceAgreement.extPair y k))
        exact congrArg (φ.1.app _) (Prod.ext (Functor.map_id_apply ⟪L⟫ _ y).symm rfl) }
  invFun f :=
    ⟨{ app ab := ↾fun yk ↦ match ab, yk with
          | (op (.of m), op (.of n)), (y, k) => (f.app (op n) k).1.app (op (.of m)) y
          | (op .star, op (.of n)), (y, k) => (f.app (op n) k).1.app (op .star) y
          | (op (.of m), op .star), (y, _) => (⟪p⟫ₘ).app (op (.of m)) y
          | (op .star, op .star), (y, _) => (⟪p⟫ₘ).app (op .star) y
       naturality := by
         rintro ⟨⟨a | a⟩, ⟨b | b⟩⟩ ⟨⟨a' | a'⟩, ⟨b' | b'⟩⟩ ⟨fa, fb⟩
         all_goals first
           | exact (show PEmpty from fa.unop).elim
           | exact (show PEmpty from fb.unop).elim
           | (ext ⟨y, k⟩; exact Subsingleton.elim (α := ⊤_ (Type u)) _ _)
           | (ext ⟨y, k⟩; exact NatTrans.naturality_apply (⟪p⟫ₘ) fa y)
           | (ext ⟨y, k⟩; exact familyEquivHomLeft_symm_naturality f fa fb.unop y k)
           | (ext ⟨y, k⟩
              let v := f.app (op b) k
              have h1 := NatTrans.naturality_apply (⟪p⟫ₘ) fa y
              have h2 := congrArg (⟪C⟫.map fa) (v.2 _ y).symm
              have h3 := (Functor.map_comp_apply ⟪C⟫ (inl _ (inclusion.obj b)).op fa
                (v.1.app _ y)).symm
              have h4 := congrArg (fun g ↦ ⟪C⟫.map (Quiver.Hom.op g) (v.1.app _ y))
                (of_tensorHom_star fa.unop fb.unop).symm
              exact h1.trans (h2.trans (h3.trans h4))) },
      fun _ _ ↦ rfl⟩
  left_inv φ := by
    refine Subtype.ext ?_
    ext ⟨⟨a | a⟩, ⟨b | b⟩⟩ ⟨y, k⟩
    · rfl
    · refine (φ.2 a y).symm.trans ?_
      exact congrArg (φ.1.app _) (Prod.ext rfl (Subsingleton.elim (α := ⊤_ (Type u)) _ _))
    · rfl
    · exact Subsingleton.elim (α := ⊤_ (Type u)) _ _
  right_inv f := by
    ext n k
    refine Subtype.ext (NatTrans.ext (funext fun a ↦ ?_))
    rcases a with ⟨a | a⟩ <;> rfl

/-- The universal property of `C_{p/}`, this module's side: maps `K ⟶ C_{p/}` are the maps
`L ⋆ K ⟶ C` under `L`. -/
noncomputable def underHomLeftEquivHom {L C : SSet.{u}} (p : L ⟶ C) (K : SSet.{u}) :
    {g : join.obj (L, K) ⟶ C // (joinInl L).app K ≫ g = p} ≃ (K ⟶ sliceUnder p) :=
  ((joinHomEquivLeft L K C).subtypeEquiv (joinHomEquivLeft_cond_iff p)).trans
    (familyEquivHomLeft p)

/-- Precomposition with `L ⋆ k : L ⋆ K' ⟶ L ⋆ K` on maps under `L`. -/
noncomputable def underHomLeftPrecomp {L C : SSet.{u}} (p : L ⟶ C) {K' K : SSet.{u}}
    (k : K' ⟶ K) (g : {g : join.obj (L, K) ⟶ C // (joinInl L).app K ≫ g = p}) :
    {g : join.obj (L, K') ⟶ C // (joinInl L).app K' ≫ g = p} :=
  ⟨join.map ((𝟙 L, k) : (L, K') ⟶ (L, K)) ≫ g.1, by
    have h : (joinInl L).app K' ≫ join.map ((𝟙 L, k) : (L, K') ⟶ (L, K)) = (joinInl L).app K :=
      ((joinInl L).naturality k).symm.trans (Category.id_comp _)
    have h2 : ((joinInl L).app K' ≫ join.map ((𝟙 L, k) : (L, K') ⟶ (L, K))) ≫ g.1 = p := by
      rw [h]
      exact g.2
    exact (Category.assoc _ _ _).symm.trans h2⟩

/-- `underHomLeftEquivHom` is natural in `K`. -/
lemma underHomLeftEquivHom_naturality {L C : SSet.{u}} (p : L ⟶ C) {K' K : SSet.{u}}
    (k : K' ⟶ K) (g : {g : join.obj (L, K) ⟶ C // (joinInl L).app K ≫ g = p}) :
    underHomLeftEquivHom p K' (underHomLeftPrecomp p k g) = k ≫ underHomLeftEquivHom p K g := by
  ext n x
  refine Subtype.ext (NatTrans.ext (funext fun a ↦ ?_))
  ext y
  let φ := (externalProductBifunctor _ _ (Type u)).map
    ((⟪𝟙 L⟫ₘ, ⟪k⟫ₘ) : (⟪L⟫, ⟪K'⟫) ⟶ (⟪L⟫, ⟪K⟫))
  have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app
    ((tensor AugmentedSimplexCategoryᵒᵖ).lanUnit.naturality φ) (a, op (WithInitial.of n.unop)))
      (JoinSliceAgreement.extPair y x)
  have hp : φ.app (a, op (WithInitial.of n.unop)) (JoinSliceAgreement.extPair y x) =
      JoinSliceAgreement.extPair y (k.app n x) := by
    refine Prod.ext ?_ rfl
    change (⟪𝟙 L⟫ₘ).app a y = y
    have e : (⟪𝟙 L⟫ₘ) = 𝟙 _ := by
      simp only [JoinSliceAgreement.augMap, CategoryTheory.Functor.map_id]
    rw [e]
    rfl
  change (JoinSliceAgreement.dropHomEquiv _ C (SimplicialObject.Augmented.drop.map
      (equivAugmentedSimplicialObject.functor.map ((tensor AugmentedSimplexCategoryᵒᵖ).lan.map φ)) ≫
        g.1)).app (op (a.unop ⊗ WithInitial.of n.unop))
      (Augmented.presheafJoinι ⟪L⟫ ⟪K'⟫ a (op (.of n.unop)) (JoinSliceAgreement.extPair y x)) =
    (JoinSliceAgreement.dropHomEquiv _ C g.1).app (op (a.unop ⊗ WithInitial.of n.unop))
      (Augmented.presheafJoinι ⟪L⟫ ⟪K⟫ a (op (.of n.unop))
        (JoinSliceAgreement.extPair y (k.app n x)))
  refine Eq.trans (congrArg (fun q ↦ q.app (op (a.unop ⊗ WithInitial.of n.unop))
    (Augmented.presheafJoinι ⟪L⟫ ⟪K'⟫ a (op (.of n.unop)) (JoinSliceAgreement.extPair y x)))
      (JoinSliceAgreement.dropHomEquiv_comp ((tensor AugmentedSimplexCategoryᵒᵖ).lan.map φ) g.1)) ?_
  exact congrArg (fun z ↦ (JoinSliceAgreement.dropHomEquiv _ C g.1).app
    (op (a.unop ⊗ WithInitial.of n.unop)) z)
      (h1.symm.trans (congrArg (Augmented.presheafJoinι _ _ _ _) hp))

end SSet.JoinSliceFurtherChecks

namespace SSet

open CategoryTheory Simplicial Opposite JoinSliceFurtherChecks

/-- The universal property of the slice `C_{p/}` (the dual of Groth's Proposition 2.17, Remark
2.19(ii)): for every simplicial set `K`, the maps `K ⟶ sliceUnder p` are in bijection with the
maps `g : L ⋆ K ⟶ C` (`SSet.join`) whose restriction along `joinInl : L ⟶ L ⋆ K` is `p`,
naturally in `K` (precomposition with `k : K' ⟶ K` on the left, with `L ⋆ k` on the right); for
every map `p : L ⟶ C`, with no hypothesis on `C`.
See more: Groth, A short course on ∞-categories, Proposition 2.17 and Remark 2.19(ii).
Catalogue: ht-def-slice-category-at-an-object. -/
theorem sliceUnder_universalProperty {L C : SSet.{u}} (p : L ⟶ C) :
    ∃ e : ∀ K : SSet.{u}, {g : join.obj (L, K) ⟶ C // (joinInl L).app K ≫ g = p} ≃
        (K ⟶ sliceUnder p),
      ∀ {K' K : SSet.{u}} (k : K' ⟶ K)
        (g : {g : join.obj (L, K) ⟶ C // (joinInl L).app K ≫ g = p}),
        e K' (underHomLeftPrecomp p k g) = k ≫ e K g :=
  ⟨underHomLeftEquivHom p, underHomLeftEquivHom_naturality p⟩

/-- The universal property of `C_{x/}` (Groth, Example 2.21, dual of Proposition 2.17): for every
simplicial set `K`, the maps `K ⟶ sliceUnderVertex x` are in bijection with the maps
`g : Δ⁰ ⋆ K ⟶ C` whose restriction along `joinInl : Δ⁰ ⟶ Δ⁰ ⋆ K` is `κ_x`, naturally in `K`;
with no hypothesis on `C`.
See more: Groth, A short course on ∞-categories, Example 2.21.
Catalogue: ht-def-slice-category-at-an-object. -/
theorem sliceUnderVertex_universalProperty {C : SSet.{u}} (x : C _⦋0⦌) :
    ∃ e : ∀ K : SSet.{u},
        {g : join.obj (Δ[0], K) ⟶ C // (joinInl Δ[0]).app K ≫ g = const x} ≃
          (K ⟶ sliceUnderVertex x),
      ∀ {K' K : SSet.{u}} (k : K' ⟶ K)
        (g : {g : join.obj (Δ[0], K) ⟶ C // (joinInl Δ[0]).app K ≫ g = const x}),
        e K' (underHomLeftPrecomp (const x) k g) = k ≫ e K g :=
  sliceUnder_universalProperty (const x)

end SSet
