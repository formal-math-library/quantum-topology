import Canon.Lemmas.ComplementaryLemmas.EtalePush.Derived
import Mathlib.Algebra.Homology.Refinements
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# The edge maps of a composite functor

Let `Q` be left exact and preserve injective objects. It maps an injective resolution of `X` to a
complex of injective objects, and an injective resolution of `Q X` maps to this complex, uniquely up
to homotopy. This gives the edge maps `(R^n P)(Q X) ⟶ R^n (Q ⋙ P) X`.

## Main definitions

* `ComplementaryLemmas.rightDerivedEdge`: the edge maps, natural in `X`.

## Main results

* `ComplementaryLemmas.rightDerivedEdge_eq_rightDerivedCompIso`: if `Q` is exact, they are the isomorphisms
  `ComplementaryLemmas.rightDerivedCompIso`.
* `ComplementaryLemmas.mono_rightDerivedEdge_app_one`: they are monomorphisms for `n = 1`.
-/

open CategoryTheory Limits

noncomputable section

namespace ComplementaryLemmas

section Resolution

variable {B : Type*} [Category* B] [Abelian B] {Y : B} (K : InjectiveResolution Y)
  (L : CochainComplex B ℕ) [∀ n, Injective (L.X n)]

set_option backward.isDefEq.respectTransparency false in
/-- A map from `Y` to the cycles in degree zero of a complex of injective objects extends to an
injective resolution of `Y`. -/
lemma exists_cocomplexHom (f : Y ⟶ L.X 0) (hf : f ≫ L.d 0 1 = 0) :
    ∃ φ : K.cocomplex ⟶ L, K.ι.f 0 ≫ φ.f 0 = f := by
  obtain ⟨φ₀, h₀⟩ : ∃ φ₀ : K.cocomplex.X 0 ⟶ L.X 0, K.ι.f 0 ≫ φ₀ = f :=
    ⟨Injective.factorThru f (K.ι.f 0), Injective.comp_factorThru _ _⟩
  obtain ⟨φ₁, h₁⟩ : ∃ φ₁ : K.cocomplex.X 1 ⟶ L.X 1, K.cocomplex.d 0 1 ≫ φ₁ = φ₀ ≫ L.d 0 1 :=
    ⟨K.exact₀.descToInjective (φ₀ ≫ L.d 0 1) (by
      change K.ι.f 0 ≫ φ₀ ≫ L.d 0 1 = 0
      rw [← Category.assoc, h₀, hf]), K.exact₀.comp_descToInjective _ _⟩
  refine ⟨CochainComplex.mkHom _ _ φ₀ φ₁ h₁.symm fun n p ↦
    ⟨(K.exact_succ n).descToInjective (p.2.1 ≫ L.d (n + 1) (n + 2)) ?_,
      ((K.exact_succ n).comp_descToInjective _ _).symm⟩, ?_⟩
  · change K.cocomplex.d n (n + 1) ≫ p.2.1 ≫ L.d (n + 1) (n + 2) = 0
    rw [← Category.assoc, ← p.2.2, Category.assoc, L.d_comp_d, comp_zero]
  · rw [CochainComplex.mkHom_f_0, h₀]

variable {K L}

/-- Two such extensions are homotopic. -/
lemma nonempty_homotopy_of_comp_eq {φ ψ : K.cocomplex ⟶ L}
    (h : K.ι.f 0 ≫ φ.f 0 = K.ι.f 0 ≫ ψ.f 0) : Nonempty (Homotopy φ ψ) := by
  obtain ⟨e, he⟩ : ∃ e, e = φ - ψ := ⟨_, rfl⟩
  have h : K.ι.f 0 ≫ e.f 0 = 0 := by
    rw [he, HomologicalComplex.sub_f_apply, Preadditive.comp_sub, h, sub_self]
  obtain ⟨s₀, h₀⟩ : ∃ s₀ : K.cocomplex.X 1 ⟶ L.X 0, K.cocomplex.d 0 1 ≫ s₀ = e.f 0 :=
    ⟨K.exact₀.descToInjective (e.f 0) h, K.exact₀.comp_descToInjective _ _⟩
  obtain ⟨s₁, h₁⟩ : ∃ s₁ : K.cocomplex.X 2 ⟶ L.X 1,
      K.cocomplex.d 1 2 ≫ s₁ = e.f 1 - s₀ ≫ L.d 0 1 :=
    ⟨(K.exact_succ 0).descToInjective _ (by
      change K.cocomplex.d 0 1 ≫ (e.f 1 - s₀ ≫ L.d 0 1) = 0
      rw [Preadditive.comp_sub, ← Category.assoc, h₀, e.comm, sub_self]),
      (K.exact_succ 0).comp_descToInjective _ _⟩
  refine ⟨Homotopy.equivSubZero.symm (he ▸ Homotopy.mkCoinductive e s₀ h₀.symm s₁
    (by rw [h₁, add_sub_cancel]) fun n ⟨g, g', w⟩ ↦
      ⟨(K.exact_succ (n + 1)).descToInjective (e.f (n + 2) - g' ≫ L.d _ _) ?_,
        (sub_eq_iff_eq_add'.1 ((K.exact_succ (n + 1)).comp_descToInjective _ _).symm)⟩)⟩
  change K.cocomplex.d (n + 1) (n + 2) ≫ (e.f (n + 2) - g' ≫ L.d (n + 1) (n + 2)) = 0
  rw [Preadditive.comp_sub, ← e.comm, w, Preadditive.add_comp, Category.assoc, L.d_comp_d,
    comp_zero, zero_add, Category.assoc, sub_self]

end Resolution

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B]
  [Abelian C] (Q : A ⥤ B) [Q.Additive] (P : B ⥤ C) [P.Additive]

variable {Q P} in
set_option backward.isDefEq.respectTransparency false in
/-- Let `φ` be a map from an injective resolution of `Q X` to the image of an injective resolution
of `X`, compatible with the augmentations. Then `P φ` is a monomorphism on homology in degree one.
-/
lemma mono_homologyMap_edgeMap [PreservesFiniteLimits Q] {X : A} {J : InjectiveResolution X}
    {K : InjectiveResolution (Q.obj X)}
    {φ : K.cocomplex ⟶ (Q.mapHomologicalComplex _).obj J.cocomplex}
    (h : K.ι.f 0 ≫ φ.f 0 = Q.map (J.ι.f 0)) :
    Mono ((HomologicalComplex.homologyFunctor C _ 1).map ((P.mapHomologicalComplex _).map φ)) := by
  change Mono (HomologicalComplex.homologyMap _ 1)
  rw [HomologicalComplex.mono_homologyMap_iff_up_to_refinements _ 0 1 2 (by simp) (by simp)]
  intro T (x : T ⟶ P.obj (K.cocomplex.X 1)) hx (y : T ⟶ P.obj (Q.obj (J.cocomplex.X 0))) hy
  have hQ := (Functor.preservesFiniteLimits_tfae Q).out 3 1
  have hJ : ((ShortComplex.mk _ _ J.ι_f_zero_comp_complex_d).map Q).Exact ∧
      Mono (Q.map (J.ι.f 0)) := hQ.1 ‹_› _ ⟨J.exact₀, inferInstanceAs (Mono (J.ι.f 0))⟩
  have := hJ.2
  obtain ⟨ψ₀, h₀⟩ : ∃ ψ₀ : Q.obj (J.cocomplex.X 0) ⟶ K.cocomplex.X 0,
      Q.map (J.ι.f 0) ≫ ψ₀ = K.ι.f 0 :=
    ⟨Injective.factorThru (K.ι.f 0) _, Injective.comp_factorThru _ _⟩
  obtain ⟨ψ₁, h₁⟩ : ∃ ψ₁ : Q.obj (J.cocomplex.X 1) ⟶ K.cocomplex.X 1,
      Q.map (J.cocomplex.d 0 1) ≫ ψ₁ = ψ₀ ≫ K.cocomplex.d 0 1 :=
    ⟨hJ.1.descToInjective (ψ₀ ≫ K.cocomplex.d 0 1) (by
      change Q.map (J.ι.f 0) ≫ ψ₀ ≫ K.cocomplex.d 0 1 = 0
      rw [reassoc_of% h₀, K.ι_f_zero_comp_complex_d]), hJ.1.comp_descToInjective _ _⟩
  obtain ⟨s₀, h₂⟩ : ∃ s₀ : K.cocomplex.X 1 ⟶ K.cocomplex.X 0,
      K.cocomplex.d 0 1 ≫ s₀ = φ.f 0 ≫ ψ₀ - 𝟙 _ :=
    ⟨K.exact₀.descToInjective _ (by
      change K.ι.f 0 ≫ (φ.f 0 ≫ ψ₀ - 𝟙 _) = 0
      rw [Preadditive.comp_sub, reassoc_of% h, h₀, Category.comp_id, sub_self]),
      K.exact₀.comp_descToInjective _ _⟩
  obtain ⟨s₁, h₃⟩ : ∃ s₁ : K.cocomplex.X 2 ⟶ K.cocomplex.X 1,
      K.cocomplex.d 1 2 ≫ s₁ = φ.f 1 ≫ ψ₁ - 𝟙 _ - s₀ ≫ K.cocomplex.d 0 1 :=
    ⟨(K.exact_succ 0).descToInjective _ (by
      change K.cocomplex.d 0 1 ≫ (φ.f 1 ≫ ψ₁ - 𝟙 _ - s₀ ≫ K.cocomplex.d 0 1) = 0
      have hc : φ.f 0 ≫ Q.map (J.cocomplex.d 0 1) = K.cocomplex.d 0 1 ≫ φ.f 1 := φ.comm 0 1
      rw [Preadditive.comp_sub, Preadditive.comp_sub, ← reassoc_of% hc, h₁, reassoc_of% h₂,
        Preadditive.sub_comp, Category.comp_id, Category.id_comp, Category.assoc, sub_self]),
      (K.exact_succ 0).comp_descToInjective _ _⟩
  refine ⟨T, 𝟙 T, inferInstance, y ≫ P.map ψ₀ - x ≫ P.map s₀, ?_⟩
  change x ≫ P.map (K.cocomplex.d 1 2) = 0 at hx
  change x ≫ P.map (φ.f 1) = y ≫ P.map (Q.map (J.cocomplex.d 0 1)) at hy
  change _ = _ ≫ P.map (K.cocomplex.d 0 1)
  have h₄ : x ≫ P.map (K.cocomplex.d 1 2 ≫ s₁) =
      x ≫ P.map (φ.f 1 ≫ ψ₁ - 𝟙 _ - s₀ ≫ K.cocomplex.d 0 1) := by rw [h₃]
  rw [P.map_comp, reassoc_of% hx, zero_comp, P.map_sub, P.map_sub, P.map_comp, Preadditive.comp_sub,
    Preadditive.comp_sub, reassoc_of% hy, ← P.map_comp, h₁, P.map_id, Category.comp_id,
    sub_right_comm, eq_comm, sub_eq_zero] at h₄
  rw [Category.id_comp, Preadditive.sub_comp, Category.assoc, Category.assoc, ← P.map_comp,
    ← P.map_comp, h₄]

variable [Q.PreservesInjectiveObjects]

instance injective_map_cocomplex_X {X : A} (J : InjectiveResolution X) (n : ℕ) :
    Injective (((Q.mapHomologicalComplex (ComplexShape.up ℕ)).obj J.cocomplex).X n) :=
  Q.injective_obj (J.cocomplex.X n)

/-- A map from an injective resolution `K` of `Q X` to the image of an injective resolution `J` of
`X`. -/
lemma exists_edgeMap {X : A} (J : InjectiveResolution X) (K : InjectiveResolution (Q.obj X)) :
    ∃ φ : K.cocomplex ⟶ (Q.mapHomologicalComplex _).obj J.cocomplex,
      K.ι.f 0 ≫ φ.f 0 = Q.map (J.ι.f 0) :=
  exists_cocomplexHom K ((Q.mapHomologicalComplex _).obj J.cocomplex)
    (show Q.obj X ⟶ Q.obj (J.cocomplex.X 0) from Q.map (J.ι.f 0)) (by
      change Q.map (J.ι.f 0) ≫ Q.map (J.cocomplex.d 0 1) = 0
      rw [← Q.map_comp, J.ι_f_zero_comp_complex_d, Q.map_zero])

variable {Q} in
/-- These maps are natural up to homotopy. -/
lemma edgeMap_naturality {X X' : A} (f : X ⟶ X') {J : InjectiveResolution X}
    {J' : InjectiveResolution X'} {K : InjectiveResolution (Q.obj X)}
    {K' : InjectiveResolution (Q.obj X')}
    {φ : K.cocomplex ⟶ (Q.mapHomologicalComplex _).obj J.cocomplex}
    {φ' : K'.cocomplex ⟶ (Q.mapHomologicalComplex _).obj J'.cocomplex}
    (h : K.ι.f 0 ≫ φ.f 0 = Q.map (J.ι.f 0)) (h' : K'.ι.f 0 ≫ φ'.f 0 = Q.map (J'.ι.f 0))
    {j : J.cocomplex ⟶ J'.cocomplex} (hj : J.ι.f 0 ≫ j.f 0 = f ≫ J'.ι.f 0)
    {k : K.cocomplex ⟶ K'.cocomplex} (hk : K.ι.f 0 ≫ k.f 0 = Q.map f ≫ K'.ι.f 0) :
    Nonempty (Homotopy (k ≫ φ') (φ ≫ (Q.mapHomologicalComplex _).map j)) := by
  apply nonempty_homotopy_of_comp_eq
  have h1 : K.ι.f 0 ≫ (k ≫ φ').f 0 = Q.map f ≫ Q.map (J'.ι.f 0) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ'.f 0) hk).trans
      ((Category.assoc _ _ _).trans (congrArg (Q.map f ≫ ·) h')))
  have h2 : K.ι.f 0 ≫ (φ ≫ (Q.mapHomologicalComplex _).map j).f 0 =
      Q.map (J.ι.f 0) ≫ Q.map (j.f 0) :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ Q.map (j.f 0)) h)
  exact h1.trans ((Q.map_comp _ _).symm.trans ((congrArg Q.map hj.symm).trans
    ((Q.map_comp _ _).trans h2.symm)))

variable [HasInjectiveResolutions A] [HasInjectiveResolutions B]

/-- The edge maps `(R^n P)(Q X) ⟶ R^n (Q ⋙ P) X`. -/
def rightDerivedEdge (n : ℕ) : Q ⋙ P.rightDerived n ⟶ (Q ⋙ P).rightDerived n where
  app X := ((injectiveResolution (Q.obj X)).isoRightDerivedObj P n).hom ≫
    (HomologicalComplex.homologyFunctor C _ n).map ((P.mapHomologicalComplex _).map
      (exists_edgeMap Q (injectiveResolution X) (injectiveResolution (Q.obj X))).choose) ≫
    (HomologicalComplex.homologyFunctor C _ n).map
      ((Functor.mapHomologicalComplexCompIso (Iso.refl (Q ⋙ P)) (ComplexShape.up ℕ)).hom.app
        (injectiveResolution X).cocomplex) ≫
    ((injectiveResolution X).isoRightDerivedObj (Q ⋙ P) n).inv
  naturality X Y f := by
    have h1 := InjectiveResolution.isoRightDerivedObj_hom_naturality (Q.map f)
      (injectiveResolution (Q.obj X)) (injectiveResolution (Q.obj Y))
      (InjectiveResolution.desc (Q.map f) _ _)
        (InjectiveResolution.desc_commutes_zero (Q.map f) _ _) P n
    have h2 := InjectiveResolution.isoRightDerivedObj_inv_naturality f
      (injectiveResolution X) (injectiveResolution Y) (InjectiveResolution.desc f _ _)
        (InjectiveResolution.desc_commutes_zero f _ _) (Q ⋙ P) n
    have h3 := (HomologicalComplex.homologyFunctor C _ n).congr_map
      ((Functor.mapHomologicalComplexCompIso (Iso.refl (Q ⋙ P)) (ComplexShape.up ℕ)).hom.naturality
        (InjectiveResolution.desc f (injectiveResolution Y) (injectiveResolution X)))
    obtain ⟨s⟩ := edgeMap_naturality f (exists_edgeMap Q _ _).choose_spec
      (exists_edgeMap Q _ _).choose_spec (InjectiveResolution.desc_commutes_zero f
        (injectiveResolution Y) (injectiveResolution X))
        (InjectiveResolution.desc_commutes_zero (Q.map f) (injectiveResolution (Q.obj Y))
          (injectiveResolution (Q.obj X)))
    have h4 := (P.mapHomotopy s).homologyMap_eq n
    rw [Functor.map_comp, Functor.map_comp] at h3
    rw [Functor.map_comp, Functor.map_comp, HomologicalComplex.homologyMap_comp,
      HomologicalComplex.homologyMap_comp] at h4
    simp only [Category.assoc, h2]
    rw [Functor.comp_map, reassoc_of% h1]
    congr 1
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h4).trans ?_)
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h3).trans (Category.assoc _ _ _))

/-- If `Q` is exact, the edge maps are the isomorphisms `(R^n P)(Q X) ≅ R^n (Q ⋙ P) X`. -/
theorem rightDerivedEdge_eq_rightDerivedCompIso [PreservesFiniteLimits Q]
    [PreservesFiniteColimits Q] (n : ℕ) :
    rightDerivedEdge Q P n = (rightDerivedCompIso Q P n).hom := by
  ext X
  have h := InjectiveResolution.isoRightDerivedObj_hom_naturality (𝟙 (Q.obj X))
    (injectiveResolution (Q.obj X)) (mapInjectiveResolution Q (injectiveResolution X))
    (exists_edgeMap Q (injectiveResolution X) (injectiveResolution (Q.obj X))).choose (by
      rw [mapInjectiveResolution_ι_f_zero]
      exact (exists_edgeMap Q _ _).choose_spec.trans (Category.id_comp _).symm) P n
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at h
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h.symm)

/-- The edge map `(R^1 P)(Q X) ⟶ R^1 (Q ⋙ P) X` is a monomorphism. -/
instance mono_rightDerivedEdge_app_one [PreservesFiniteLimits Q] (X : A) :
    Mono ((rightDerivedEdge Q P 1).app X) := by
  have := mono_homologyMap_edgeMap (P := P)
    (exists_edgeMap Q (injectiveResolution X) (injectiveResolution (Q.obj X))).choose_spec
  exact mono_comp _ _

end ComplementaryLemmas
