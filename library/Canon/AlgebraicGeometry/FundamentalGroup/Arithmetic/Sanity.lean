import Canon.AlgebraicGeometry.FundamentalGroup.Arithmetic

open CategoryTheory Opposite Limits

universe u

namespace AlgebraicGeometry.Sanity

open Scheme Scheme.EtaleFundamentalGroup

variable {X S : Scheme.{u}}

/-- On fibres, `f_*σ` acts on `Hom_S(f(x̄), Y)` as `σ` acts on `Hom_X(x̄, Y ×_S X)`, transported
along the adjunction bijection `Hom_X(x̄, Y ×_S X) ≃ Hom_S(f(x̄), Y)`. -/
theorem etaleFundamentalGroup_map_hom_app (f : X ⟶ S) (x : X.GeometricPoint)
    (σ : EtaleFundamentalGroup X x) (Y : S.FiniteEtale)
    (c : CategoryTheory.Over.mk x.hom ⟶
      (CategoryTheory.Over.pullback f).obj ((MorphismProperty.Over.forget _ ⊤ S).obj Y)) :
    (map f x σ).hom.app Y (((CategoryTheory.Over.mapPullbackAdj f).homEquiv _ _).symm c) =
      ((CategoryTheory.Over.mapPullbackAdj f).homEquiv _ _).symm
        (σ.hom.app ((MorphismProperty.Over.pullback (@IsFinite ⊓ @Etale) ⊤ f).obj Y) c) := by
  conv_rhs => rw [← Equiv.apply_symm_apply ((CategoryTheory.Over.mapPullbackAdj f).homEquiv _ _) c]
  rfl

/-- The homomorphism `π₁(X, x̄) → π₁(X, x̄)` induced by the identity of `X` is injective. -/
theorem etaleFundamentalGroup_map_id_injective (x : X.GeometricPoint) :
    Function.Injective (map (𝟙 X) x) := by
  intro σ τ hστ
  apply Iso.ext
  refine NatTrans.ext (funext fun Y => ConcreteCategory.hom_ext _ _ fun b => ?_)
  let P := MorphismProperty.Over.pullback (@IsFinite ⊓ @Etale) ⊤ (𝟙 X)
  let φ : P.obj Y ⟶ Y := MorphismProperty.Over.homMk (pullback.fst Y.hom (𝟙 X))
    (by
      have h := pullback.condition (f := Y.hom) (g := 𝟙 X)
      rw [Category.comp_id] at h
      exact h) trivial
  let c : (FiniteEtale.fiberFunctor x).obj (P.obj Y) :=
    CategoryTheory.Over.homMk (pullback.lift b.left x.hom
      (by rw [Category.comp_id]; exact CategoryTheory.Over.w b))
      (pullback.lift_snd _ _ _)
  have h1 : (FiniteEtale.fiberFunctor x).map φ c = b := by
    apply CategoryTheory.Over.OverMorphism.ext
    exact pullback.lift_fst _ _ _
  have h2 : σ.hom.app (P.obj Y) c = τ.hom.app (P.obj Y) c := by
    have h := etaleFundamentalGroup_map_hom_app (𝟙 X) x σ Y c
    rw [hστ] at h
    exact Equiv.injective _ (h.symm.trans (etaleFundamentalGroup_map_hom_app (𝟙 X) x τ Y c))
  rw [← h1, NatTrans.naturality_apply, NatTrans.naturality_apply, h2]

/-- The identity of `X` induces the identity of `π₁(X, x̄)`, with no transport: the base point
`x̄.map (𝟙 X)` is `x̄` on the nose. -/
theorem etaleFundamentalGroup_map_id_apply (x : X.GeometricPoint)
    (σ : EtaleFundamentalGroup X x) : map (𝟙 X) x σ = σ := by
  apply Iso.ext
  ext Y y
  let e : (MorphismProperty.Over.pullback _ ⊤ (𝟙 X)).obj Y ⟶ Y :=
    MorphismProperty.Over.homMk (pullback.fst _ _)
      (pullback.condition.trans (Category.comp_id _))
  have h0 : (map (𝟙 X) x σ).hom.app Y y =
      ((CategoryTheory.Over.mapPullbackAdj (𝟙 X)).homEquiv _ _).symm
        (σ.hom.app ((MorphismProperty.Over.pullback _ ⊤ (𝟙 X)).obj Y)
          ((CategoryTheory.Over.mapPullbackAdj (𝟙 X)).homEquiv _ _ y)) := rfl
  have h1 : ∀ w : CategoryTheory.Over.mk x.hom ⟶ (MorphismProperty.Over.forget _ ⊤ X).obj
      ((MorphismProperty.Over.pullback _ ⊤ (𝟙 X)).obj Y),
      ((CategoryTheory.Over.mapPullbackAdj (𝟙 X)).homEquiv _ _).symm w =
        (FiniteEtale.fiberFunctor x).map e w := by
    intro w; ext; rfl
  have hnat := ConcreteCategory.congr_hom (σ.hom.naturality e)
    ((CategoryTheory.Over.mapPullbackAdj (𝟙 X)).homEquiv (CategoryTheory.Over.mk x.hom)
      ((MorphismProperty.Over.forget _ ⊤ X).obj Y) y)
  refine h0.trans ?_
  refine (h1 _).trans ?_
  refine hnat.symm.trans ?_
  exact congrArg (σ.hom.app Y) ((h1 _).symm.trans (Equiv.symm_apply_apply _ _))

set_option backward.isDefEq.respectTransparency false in
/-- Functoriality: `π₁(f ≫ g) = π₁(g) ∘ π₁(f)`, with no transport: the base point
`x̄.map (f ≫ g)` is `(x̄.map f).map g` on the nose. -/
theorem etaleFundamentalGroup_map_comp_apply {Z : Scheme.{u}} (f : X ⟶ S) (g : S ⟶ Z)
    (x : X.GeometricPoint) (σ : EtaleFundamentalGroup X x) :
    map (f ≫ g) x σ = map g (x.map f) (map f x σ) := by
  apply Iso.ext
  ext W w
  let φ : (MorphismProperty.Over.pullback _ ⊤ f).obj ((MorphismProperty.Over.pullback _ ⊤ g).obj W)
      ⟶ (MorphismProperty.Over.pullback _ ⊤ (f ≫ g)).obj W :=
    MorphismProperty.Over.homMk
      (pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _) (pullback.snd _ _) (by
          simp only [Category.assoc, pullback.condition]
          exact pullback.condition_assoc _))
      (pullback.lift_snd _ _ _) trivial
  have h0 : (map (f ≫ g) x σ).hom.app W w =
      ((CategoryTheory.Over.mapPullbackAdj (f ≫ g)).homEquiv _ _).symm
        (σ.hom.app ((MorphismProperty.Over.pullback _ ⊤ (f ≫ g)).obj W)
          ((CategoryTheory.Over.mapPullbackAdj (f ≫ g)).homEquiv _ _ w)) := rfl
  have hb : ∀ v : CategoryTheory.Over.mk x.hom ⟶ (MorphismProperty.Over.forget _ ⊤ X).obj
      ((MorphismProperty.Over.pullback _ ⊤ f).obj ((MorphismProperty.Over.pullback _ ⊤ g).obj W)),
      ((CategoryTheory.Over.mapPullbackAdj (f ≫ g)).homEquiv _ _).symm
        ((FiniteEtale.fiberFunctor x).map φ v) =
      ((CategoryTheory.Over.mapPullbackAdj g).homEquiv _ _).symm
        (((CategoryTheory.Over.mapPullbackAdj f).homEquiv _ _).symm v) := by
    intro v
    ext
    exact ((Category.assoc _ _ _).trans
      (congrArg (v.left ≫ ·) (pullback.lift_fst _ _ _))).trans (Category.assoc _ _ _).symm
  have ha : (CategoryTheory.Over.mapPullbackAdj (f ≫ g)).homEquiv (CategoryTheory.Over.mk x.hom)
      ((MorphismProperty.Over.forget _ ⊤ Z).obj W) w =
      (FiniteEtale.fiberFunctor x).map φ
        ((CategoryTheory.Over.mapPullbackAdj f).homEquiv (CategoryTheory.Over.mk x.hom) _
          ((CategoryTheory.Over.mapPullbackAdj g).homEquiv (CategoryTheory.Over.mk (x.map f).hom)
            ((MorphismProperty.Over.forget _ ⊤ Z).obj W) w)) := by
    exact (Equiv.eq_symm_apply _).mp ((hb _).trans ((congrArg _ (Equiv.symm_apply_apply _ _)).trans
      (Equiv.symm_apply_apply _ _))).symm
  have hnat := ConcreteCategory.congr_hom (σ.hom.naturality φ)
    ((CategoryTheory.Over.mapPullbackAdj f).homEquiv (CategoryTheory.Over.mk x.hom) _
      ((CategoryTheory.Over.mapPullbackAdj g).homEquiv (CategoryTheory.Over.mk (x.map f).hom)
        ((MorphismProperty.Over.forget _ ⊤ Z).obj W) w))
  refine h0.trans ?_
  refine (congrArg _ ((congrArg _ ha).trans hnat)).trans ?_
  exact hb _

/-- Splitting: for a section `s` of `p : X ⟶ Spec K` (`s ≫ p = 𝟙`), `π₁(p) ∘ π₁(s)` is the
identity of `π₁(Spec K, t̄)`, up to the propositional equation of base points
`(t̄.map s).map p = t̄` (hence `HEq`). -/
theorem etaleFundamentalGroup_map_section_heq {K : Type u} [Field K] (p : X ⟶ Spec (.of K))
    (s : Spec (.of K) ⟶ X) (hs : s ≫ p = 𝟙 _) (t : (Spec (.of K)).GeometricPoint)
    (σ : EtaleFundamentalGroup (Spec (.of K)) t) :
    HEq (map p (t.map s) (map s t σ)) σ := by
  have key : ∀ q : Spec (.of K) ⟶ Spec (.of K), q = 𝟙 _ → HEq (map q t σ) σ := by
    rintro q rfl
    exact heq_of_eq (etaleFundamentalGroup_map_id_apply t σ)
  exact HEq.trans (heq_of_eq (etaleFundamentalGroup_map_comp_apply s p t σ).symm) (key _ hs)

/-- For `X = Spec K` with `p` and the section `s` both the identity, the kernel of
`π₁(p)` is trivial, so `Gal(K̄/K) = π₁(Spec K, t̄)` acts trivially on it. -/
theorem galoisAction_spec_trivial {K : Type u} [Field K] (t : (Spec (.of K)).GeometricPoint)
    (σ : EtaleFundamentalGroup (Spec (.of K)) t)
    (k : (map (𝟙 (Spec (.of K))) (t.map (𝟙 _))).ker) :
    galoisAction (𝟙 _) (𝟙 _) (Category.id_comp _) t σ k = k := by
  have hk : ∀ k' : (map (𝟙 (Spec (.of K))) (t.map (𝟙 _))).ker, k' = 1 := fun k' =>
    Subtype.ext (etaleFundamentalGroup_map_id_injective _
      ((MonoidHom.mem_ker.mp k'.2).trans (map_one _).symm))
  exact (hk _).trans (hk _).symm

/-- The Galois action is conjugation through the section: `σ • k = s_*(σ) k s_*(σ)⁻¹`. -/
theorem galoisAction_apply_coe {K : Type u} [Field K] (p : X ⟶ Spec (.of K))
    (s : Spec (.of K) ⟶ X) (hs : s ≫ p = 𝟙 _) (t : (Spec (.of K)).GeometricPoint)
    (σ : EtaleFundamentalGroup (Spec (.of K)) t) (k : (map p (t.map s)).ker) :
    ((galoisAction p s hs t σ k : (map p (t.map s)).ker) : EtaleFundamentalGroup X (t.map s)) =
      map s t σ * k * (map s t σ)⁻¹ :=
  MulAut.conjNormal_apply _ _

end AlgebraicGeometry.Sanity
