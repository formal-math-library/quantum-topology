/-
Algebras in the powers of a symmetric monoidal infinity-category, as maps of three variables.
-/
import Canon.InfinityCat.AlgebraObjects
import Canon.Lemmas.HigherCat.DeltaPowerMap
import Canon.Lemmas.InfinityCat.SectionConservative

/-!
# Families of algebras

A map from `K` to the algebras of shape `I` in the `k`-th power of a symmetric monoidal
infinity-category `q : V ⟶ N(Fin_*)` is the same as a family of maps from `K` to `V`, with
parameters that belong to the power and to the shape.

## Main definitions and results

* `ComparisonTheorems.TCPresentation.StrongArrows.family`,
  `ComparisonTheorems.TCPresentation.StrongArrows.ofFamily`: the family of a map, and back.
* `ComparisonTheorems.TCPresentation.StrongArrows.powerMaps`: the algebras in a power, as maps to the
  simplicial set containing it.
* `ComparisonTheorems.TCPresentation.StrongArrows.exists_comp_powerMaps_eq`: a map with algebras as its
  values at the vertices is a map to the algebras.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite Limits
open CartesianMonoidalCategory (fst snd lift)
open SSet
open InfinityCat HigherCat

namespace ComparisonTheorems.TCPresentation.StrongArrows

section Families

variable {A O K N V : SSet.{u}}

/-- The family of maps from `K` to `V`, with parameters in `A` and `O`, that a map from `K` to the
maps from `O` to the families with parameter in `A` gives. -/
noncomputable def family (g : K ⟶ (ihom O).obj ((ihom A).obj V ⊗ N)) : A ⊗ O ⟶ (ihom K).obj V :=
  MonoidalClosed.curry (lift (snd _ _ ≫ fst _ _) (lift (snd _ _ ≫ snd _ _) (fst _ _)) ≫
    MonoidalClosed.uncurry (MonoidalClosed.uncurry g ≫ fst _ _))

/-- The map from `K` to the maps from `O` to the families with parameter in `A` that a family of
maps gives. -/
noncomputable def ofFamily (M : A ⊗ O ⟶ (ihom K).obj V) (t : O ⟶ N) :
    K ⟶ (ihom O).obj ((ihom A).obj V ⊗ N) :=
  MonoidalClosed.curry (lift (MonoidalClosed.curry
    (lift (snd _ _ ≫ snd _ _) (lift (fst _ _) (snd _ _ ≫ fst _ _)) ≫ MonoidalClosed.uncurry M))
      (fst _ _ ≫ t))

/-- A family of maps is the family of the map that it gives. -/
theorem family_ofFamily (M : A ⊗ O ⟶ (ihom K).obj V) (t : O ⟶ N) : family (ofFamily M t) = M := by
  rw [family, ofFamily, MonoidalClosed.uncurry_curry, CartesianMonoidalCategory.lift_fst,
    MonoidalClosed.uncurry_curry, ← Category.assoc]
  refine Eq.trans (congrArg MonoidalClosed.curry ?_) (MonoidalClosed.curry_uncurry M)
  refine (congrArg (· ≫ _) ?_).trans (Category.id_comp _)
  exact CartesianMonoidalCategory.hom_ext _ _ (by simp)
    (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))

/-- The map that a family of maps and `t` give lies over `t`. -/
theorem uncurry_ofFamily_snd (M : A ⊗ O ⟶ (ihom K).obj V) (t : O ⟶ N) :
    MonoidalClosed.uncurry (ofFamily M t) ≫ snd _ _ = fst _ _ ≫ t := by
  rw [ofFamily, MonoidalClosed.uncurry_curry, CartesianMonoidalCategory.lift_snd]

/-- A map from `K` to maps that lie over `t` is determined by its family. -/
theorem ofFamily_family (g : K ⟶ (ihom O).obj ((ihom A).obj V ⊗ N)) (t : O ⟶ N)
    (h : MonoidalClosed.uncurry g ≫ snd _ _ = fst _ _ ≫ t) : ofFamily (family g) t = g := by
  refine Eq.trans (congrArg MonoidalClosed.curry ?_) (MonoidalClosed.curry_uncurry g)
  refine CartesianMonoidalCategory.hom_ext _ _ ?_
    ((CartesianMonoidalCategory.lift_snd _ _).trans h.symm)
  refine (CartesianMonoidalCategory.lift_fst _ _).trans ?_
  refine Eq.trans (congrArg MonoidalClosed.curry ?_) (MonoidalClosed.curry_uncurry _)
  rw [family, MonoidalClosed.uncurry_curry, ← Category.assoc]
  refine (congrArg (· ≫ _) ?_).trans (Category.id_comp _)
  exact CartesianMonoidalCategory.hom_ext _ _ (by simp)
    (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))

/-- The value of a map into the maps from `K` at a vertex of `K`, in uncurried form. -/
theorem comp_evalVertex {T X : SSet.{u}} (h : T ⟶ (ihom K).obj X) (v : K _⦋0⦌) :
    h ≫ evalVertex X v = lift (SSet.const v) (𝟙 T) ≫ MonoidalClosed.uncurry h := by
  rw [evalVertex, MonoidalClosed.uncurry_eq, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))

/-- The map from `O` that a map into the maps from `O` takes at a vertex, in uncurried form. -/
theorem homVertexEquiv_symm_app_eq {X : SSet.{u}} (g : K ⟶ (ihom O).obj X) (v : K _⦋0⦌) :
    (homVertexEquiv O X).symm (g.app _ v) =
      lift (𝟙 O) (SSet.const v) ≫ MonoidalClosed.uncurry g := by
  rw [homVertexEquiv_symm_eq_lift_ev, MonoidalClosed.uncurry_eq, ← const_comp,
    ← CartesianMonoidalCategory.lift_whiskerLeft_assoc]

/-- The value of a family at a vertex. -/
theorem family_evalVertex (g : K ⟶ (ihom O).obj ((ihom A).obj V ⊗ N)) (v : K _⦋0⦌) :
    family g ≫ evalVertex V v =
      MonoidalClosed.uncurry ((homVertexEquiv O _).symm (g.app _ v) ≫ fst _ _) := by
  refine (comp_evalVertex (family g) v).trans ?_
  refine Eq.trans ?_ (congrArg (fun z => MonoidalClosed.uncurry (z ≫ fst _ _))
    (homVertexEquiv_symm_app_eq g v).symm)
  refine (congrArg (_ ≫ ·) (MonoidalClosed.uncurry_curry _)).trans ?_
  refine Eq.trans ?_ (congrArg MonoidalClosed.uncurry (Category.assoc _ _ _).symm)
  refine Eq.trans ?_ (MonoidalClosed.uncurry_natural_left _ _).symm
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  exact CartesianMonoidalCategory.hom_ext _ _ (by simp)
    (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))

/-- The value at a vertex of the map that a family of maps gives. -/
theorem homVertexEquiv_symm_ofFamily (M : A ⊗ O ⟶ (ihom K).obj V) (t : O ⟶ N) (v : K _⦋0⦌) :
    (homVertexEquiv O _).symm ((ofFamily M t).app _ v) =
      lift (MonoidalClosed.curry (M ≫ evalVertex V v)) t := by
  rw [homVertexEquiv_symm_app_eq, ofFamily, MonoidalClosed.uncurry_curry,
    CartesianMonoidalCategory.comp_lift, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp,
    ← MonoidalClosed.curry_natural_left, comp_evalVertex, ← Category.assoc]
  refine congrArg (fun z => lift (MonoidalClosed.curry (z ≫ _)) t) ?_
  exact CartesianMonoidalCategory.hom_ext _ _ (by simp)
    (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))

/-- A family whose image is constant along `K` gives maps over this image. -/
theorem uncurry_ofFamily_fst_map {W : SSet.{u}} {M : A ⊗ O ⟶ (ihom K).obj V} (t : O ⟶ N)
    {q : V ⟶ W} (h : A ⊗ O ⟶ W)
    (e : M ≫ (ihom K).map q = h ≫ MonoidalClosed.curry (snd K W)) :
    MonoidalClosed.uncurry (ofFamily M t) ≫ fst _ _ ≫ (ihom A).map q =
      fst _ _ ≫ MonoidalClosed.curry h := by
  rw [ofFamily, MonoidalClosed.uncurry_curry, CartesianMonoidalCategory.lift_fst_assoc,
    ← MonoidalClosed.curry_natural_right, ← MonoidalClosed.curry_natural_left, Category.assoc,
    ← MonoidalClosed.uncurry_natural_right, e, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_curry, CartesianMonoidalCategory.whiskerLeft_snd, ← Category.assoc]
  refine congrArg (fun z => MonoidalClosed.curry (z ≫ h)) ?_
  exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)

/-- Maps that lie over `h` give a family whose image is constant along `K`. -/
theorem family_comp_map {W : SSet.{u}} {g : K ⟶ (ihom O).obj ((ihom A).obj V ⊗ N)}
    {q : V ⟶ W} (h : A ⊗ O ⟶ W)
    (e : MonoidalClosed.uncurry g ≫ fst _ _ ≫ (ihom A).map q = fst _ _ ≫ MonoidalClosed.curry h) :
    family g ≫ (ihom K).map q = h ≫ MonoidalClosed.curry (snd K W) := by
  rw [family, ← MonoidalClosed.curry_natural_right, ← MonoidalClosed.curry_natural_left,
    Category.assoc, ← MonoidalClosed.uncurry_natural_right, Category.assoc, e,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    CartesianMonoidalCategory.whiskerLeft_snd, ← Category.assoc]
  refine congrArg (fun z => MonoidalClosed.curry (z ≫ h)) ?_
  exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)

/-- The constant map with a map `t` from `O` as its value, in curried form. -/
theorem const_homVertexEquiv {X : SSet.{u}} (t : O ⟶ X) :
    (SSet.const (homVertexEquiv O X t) : K ⟶ _) = MonoidalClosed.curry (fst O K ≫ t) := by
  refine SSet.hom_ext fun a => ConcreteCategory.hom_ext _ _ fun z => ?_
  apply Functor.functorHom_ext
  intro Y g
  rfl

end Families

section Natural

variable {A A' O O' K K' V V' N : SSet.{u}}

/-- The algebras of a family, as a map of two variables. -/
theorem uncurry_ofFamily_curry (w : K ⊗ (A ⊗ O) ⟶ V) (t : O ⟶ N) :
    MonoidalClosed.uncurry (ofFamily (MonoidalClosed.curry w) t) = lift (MonoidalClosed.curry
      (lift (snd _ _ ≫ snd _ _) (lift (fst _ _) (snd _ _ ≫ fst _ _)) ≫ w)) (fst _ _ ≫ t) := by
  rw [ofFamily, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]

/-- The algebras of a family are natural in all the variables. -/
theorem ofFamily_curry_natural (w : K ⊗ (A ⊗ O) ⟶ V) (t : O ⟶ N) (κ : K' ⟶ K) (α : A' ⟶ A)
    (θ : O' ⟶ O) (φ : V ⟶ V') :
    κ ≫ ofFamily (MonoidalClosed.curry w) t ≫
        (ihom O).map (((MonoidalClosed.pre α).app V ≫ (ihom A').map φ) ▷ N) ≫
          (MonoidalClosed.pre θ).app _ =
      ofFamily (MonoidalClosed.curry ((κ ⊗ₘ (α ⊗ₘ θ)) ≫ w ≫ φ)) (θ ≫ t) := by
  refine MonoidalClosed.uncurry_injective ?_
  rw [uncurry_ofFamily_curry, MonoidalClosed.uncurry_natural_left, ← Category.assoc (ofFamily _ _),
    MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_natural_right, uncurry_ofFamily_curry]
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst,
      CartesianMonoidalCategory.whiskerRight_fst, CartesianMonoidalCategory.lift_fst_assoc]
    refine MonoidalClosed.uncurry_injective ?_
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_curry, ← Category.assoc (MonoidalClosed.curry _),
      MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_pre_app,
      MonoidalClosed.uncurry_curry]
    simp only [← Category.assoc]
    refine congrArg (fun z => (z ≫ w) ≫ φ) ?_
    exact CartesianMonoidalCategory.hom_ext _ _ (by simp)
      (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
  · simp

/-- The algebras of a family are natural in the maps. -/
theorem comp_ofFamily_curry (w : K ⊗ (A ⊗ O) ⟶ V) (t : O ⟶ N) (κ : K' ⟶ K) :
    κ ≫ ofFamily (MonoidalClosed.curry w) t = ofFamily (MonoidalClosed.curry (κ ▷ _ ≫ w)) t := by
  have h := ofFamily_curry_natural w t κ (𝟙 A) (𝟙 O) (𝟙 V)
  simp only [MonoidalClosed.pre_id, NatTrans.id_app, Category.id_comp, Category.comp_id,
    CategoryTheory.Functor.map_id, MonoidalCategory.id_whiskerRight] at h
  exact h

/-- The algebras of a family are natural in the values. -/
theorem ofFamily_curry_comp (w : K ⊗ (A ⊗ O) ⟶ V) (t : O ⟶ N) (φ : V ⟶ V') :
    ofFamily (MonoidalClosed.curry (w ≫ φ)) t =
      ofFamily (MonoidalClosed.curry w) t ≫ (ihom O).map ((ihom A).map φ ▷ N) := by
  have h := ofFamily_curry_natural w t (𝟙 K) (𝟙 A) (𝟙 O) φ
  simp only [MonoidalClosed.pre_id, NatTrans.id_app, Category.id_comp, Category.comp_id] at h
  exact h.symm

/-- The family of a composite. -/
theorem uncurry_family_comp (κ : K' ⟶ K) (g : K ⟶ (ihom O).obj ((ihom A).obj V ⊗ N)) :
    MonoidalClosed.uncurry (family (κ ≫ g)) =
      κ ▷ (A ⊗ O) ≫ MonoidalClosed.uncurry (family g) := by
  rw [family, family, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_natural_left κ g, Category.assoc, MonoidalClosed.uncurry_natural_left]
  simp only [← Category.assoc]
  refine congrArg (· ≫ _) ?_
  exact CartesianMonoidalCategory.hom_ext _ _ (by simp)
    (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))

/-- The family of a map followed by a map of the values. -/
theorem uncurry_family_comp_map (g : K ⟶ (ihom O).obj ((ihom A).obj V ⊗ N)) (φ : V ⟶ V') :
    MonoidalClosed.uncurry (family (g ≫ (ihom O).map ((ihom A).map φ ▷ N))) =
      MonoidalClosed.uncurry (family g) ≫ φ := by
  rw [family, family, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_natural_right, Category.assoc,
    CartesianMonoidalCategory.whiskerRight_fst, ← Category.assoc (MonoidalClosed.uncurry g),
    MonoidalClosed.uncurry_natural_right, Category.assoc]

end Natural

section Powers

variable {K V : SSet.{u}} {q : V ⟶ NFin.{u}} {n : ℕ} {k : SegalGamma} {I : Fin n → SimplexCategory}

/-- The maps from the nerve of the opposite of `Δⁿ_{/I}` to the `k`-th power of `q` that belong to
`R`, as maps to the simplicial set containing the power. -/
noncomputable abbrev powerMaps
    (R : ((ihom (NDelta.over.{u} I)).obj (deltaPower q n k : SSet.{u})).Subcomplex) :
    (R : SSet.{u}) ⟶ (ihom (NDelta.over.{u} I)).obj
      ((ihom (gammaUnder.{u}.obj (op k))).obj V ⊗ NDelta.{u} n) :=
  R.ι ≫ (ihom (NDelta.over.{u} I)).map (deltaPower q n k).ι

variable {R : ((ihom (NDelta.over.{u} I)).obj (deltaPower q n k : SSet.{u})).Subcomplex}
  (hR : R ≤ DeltaAlg (NDelta.overProj.{u} I) (deltaPower.proj q n k))
include hR

/-- The algebras in a power lie over the base. -/
theorem uncurry_comp_powerMaps (G : K ⟶ (R : SSet.{u})) :
    MonoidalClosed.uncurry (G ≫ powerMaps R) ≫ snd _ _ = fst _ _ ≫ NDelta.overProj.{u} I := by
  have h : Subcomplex.range (G ≫ R.ι) ≤ fibre ((ihom (NDelta.over.{u} I)).map
      (deltaPower.proj q n k)) (homVertexEquiv _ _ (NDelta.overProj.{u} I)) := by
    rintro Δ _ ⟨x, rfl⟩
    exact (hR _ (G.app Δ x).2).1
  refine (MonoidalClosed.uncurry_natural_right _ _).symm.trans ?_
  refine Eq.trans (congrArg MonoidalClosed.uncurry ?_) (MonoidalClosed.uncurry_curry _)
  refine Eq.trans ?_ (const_homVertexEquiv _)
  have e := congrArg (Subcomplex.lift _ h ≫ ·) (fibre_ι_comp
    ((ihom (NDelta.over.{u} I)).map (deltaPower.proj q n k))
      (homVertexEquiv _ _ (NDelta.overProj.{u} I)))
  refine Eq.trans ?_ (e.trans (comp_const _ _))
  refine Eq.trans ?_ ((congrArg (· ≫ _) (Subcomplex.lift_ι _ h)).symm.trans (Category.assoc _ _ _))
  simp only [Category.assoc, deltaPower.proj, Functor.map_comp]

/-- The algebras in a power lie over the power of the base. -/
theorem uncurry_comp_powerMaps_fst_map (G : K ⟶ (R : SSet.{u})) :
    MonoidalClosed.uncurry (G ≫ powerMaps R) ≫ fst _ _ ≫
        (ihom (gammaUnder.{u}.obj (op k))).map q = fst _ _ ≫ MonoidalClosed.curry
          (gammaUnder.{u}.obj (op k) ◁ NDelta.overProj.{u} I ≫ gammaBase.{u} n k) := by
  rw [MonoidalClosed.curry_natural_left, ← Category.assoc (fst _ _), ← uncurry_comp_powerMaps hR G,
    Category.assoc, ← Category.assoc G, MonoidalClosed.uncurry_natural_right, Category.assoc,
    Category.assoc]
  exact congrArg (_ ≫ ·) (deltaPower_ι_fst_comp q n k)

/-- The family of a map to the algebras lies over the power of the base. -/
theorem family_comp_powerMaps_map (G : K ⟶ (R : SSet.{u})) :
    family (G ≫ powerMaps R) ≫ (ihom K).map q =
      (gammaUnder.{u}.obj (op k) ◁ NDelta.overProj.{u} I ≫ gammaBase.{u} n k) ≫
        MonoidalClosed.curry (snd K NFin.{u}) :=
  family_comp_map _ (uncurry_comp_powerMaps_fst_map hR G)

/-- An algebra in a power, as a map to the simplicial set containing it, lies over the base. -/
theorem powerMaps_snd (b : (R : SSet.{u}) _⦋0⦌) :
    (homVertexEquiv _ _).symm ((powerMaps R).app _ b) ≫ snd _ _ = NDelta.overProj.{u} I := by
  refine (homVertexEquiv_symm_map_app _ _).symm.trans ((Equiv.symm_apply_eq _).2 ?_)
  refine Eq.trans ?_ ((vertex_mem_fibre_iff _ _ b.1).1 (hR _ b.2).1)
  rw [deltaPower.proj, Functor.map_comp]
  rfl

/-- The members of an algebra in a power lie over the power of the base. -/
theorem uncurry_powerMaps_comp (b : (R : SSet.{u}) _⦋0⦌) :
    MonoidalClosed.uncurry ((homVertexEquiv _ _).symm ((powerMaps R).app _ b) ≫ fst _ _) ≫ q =
      gammaUnder.{u}.obj (op k) ◁ NDelta.overProj.{u} I ≫ gammaBase.{u} n k := by
  have e : (homVertexEquiv _ _).symm ((powerMaps R).app _ b) =
      (homVertexEquiv _ _).symm b.1 ≫ (deltaPower q n k).ι := homVertexEquiv_symm_map_app _ _
  rw [← MonoidalClosed.uncurry_natural_right, ← MonoidalClosed.uncurry_curry (gammaBase.{u} n k),
    ← MonoidalClosed.uncurry_natural_left, ← powerMaps_snd hR b, e]
  simp only [Category.assoc]
  exact congrArg (fun z => MonoidalClosed.uncurry (_ ≫ z)) (deltaPower_ι_fst_comp q n k)

/-- The value at a vertex of a map to the algebras, in terms of its family. -/
theorem value_eq_lift (G : K ⟶ (R : SSet.{u})) (v : K _⦋0⦌) :
    (homVertexEquiv _ _).symm (G.app _ v).1 ≫ (deltaPower q n k).ι = lift (MonoidalClosed.curry
      (lift (SSet.const v) (𝟙 _) ≫ MonoidalClosed.uncurry (family (G ≫ powerMaps R))))
        (NDelta.overProj.{u} I) := by
  have e := ofFamily_family (G ≫ powerMaps R) (NDelta.overProj.{u} I) (uncurry_comp_powerMaps hR G)
  refine (homVertexEquiv_symm_map_app _ _).symm.trans ?_
  refine (congrArg (fun φ => (homVertexEquiv _ _).symm (φ.app _ v)) e).symm.trans ?_
  rw [homVertexEquiv_symm_ofFamily, comp_evalVertex]

end Powers

/-- A map of two variables over the power of the base, with coCartesian edges as its values, is a
map to the power. -/
theorem exists_hom_deltaPower {O V : SSet.{u}} {q : V ⟶ NFin.{u}} {n : ℕ} {k : SegalGamma}
    {F : gammaUnder.{u}.obj (op k) ⊗ O ⟶ V} {t : O ⟶ NDelta.{u} n}
    (hF : F ≫ q = gammaUnder.{u}.obj (op k) ◁ t ≫ gammaBase.{u} n k)
    (h : ∀ o e, IsCoCartesianEdge q ((lift (𝟙 _) (SSet.const o) ≫ F).app _ e)) :
    ∃ M, M ≫ (deltaPower q n k).ι = lift (MonoidalClosed.curry F) t := by
  have hr : Subcomplex.range (lift (MonoidalClosed.curry F) t) ≤ deltaPower q n k := by
    refine le_inf ?_ ?_
    · have e : MonoidalClosed.curry F ≫ (ihom _).map q =
          t ≫ MonoidalClosed.curry (gammaBase.{u} n k) := by
        rw [← MonoidalClosed.curry_natural_right, hF, MonoidalClosed.curry_natural_left]
      rintro Δ _ ⟨x, rfl⟩
      exact congrArg (fun φ => φ.app Δ x) e
    · have e := range_le_fullSubcomplex (P := {x | ∀ e : (gammaUnder.{u}.obj (op k)) _⦋1⦌,
        IsCoCartesianEdge q (((homVertexEquiv _ V).symm x).app _ e)}) (MonoidalClosed.curry F)
          fun o e => by
        rw [homVertexEquiv_symm_app_eq, MonoidalClosed.uncurry_curry]
        exact h o e
      rintro Δ _ ⟨x, rfl⟩
      exact e _ ⟨x, rfl⟩
  exact ⟨Subcomplex.lift _ hr, Subcomplex.lift_ι _ hr⟩

/-- The values of a map to the power are coCartesian edges. -/
theorem isCoCartesianEdge_of_comp_ι {O V : SSet.{u}} {q : V ⟶ NFin.{u}} {n : ℕ} {k : SegalGamma}
    {F : gammaUnder.{u}.obj (op k) ⊗ O ⟶ V} {t : O ⟶ NDelta.{u} n}
    {M : O ⟶ (deltaPower q n k : SSet.{u})}
    (hM : M ≫ (deltaPower q n k).ι = lift (MonoidalClosed.curry F) t) (o : O _⦋0⦌)
    (e : (gammaUnder.{u}.obj (op k)) _⦋1⦌) :
    IsCoCartesianEdge q ((lift (𝟙 _) (SSet.const o) ≫ F).app _ e) := by
  have h := (vertex_mem_fullSubcomplex_iff _).1 (M.app _ o).2.2 e
  have hx : (M.app _ o).1 = (lift (MonoidalClosed.curry F) t).app _ o :=
    congrArg (fun φ => φ.app _ o) hM
  rw [hx] at h
  have e' : (homVertexEquiv _ V).symm ((MonoidalClosed.curry F).app _ o) =
      lift (𝟙 _) (SSet.const o) ≫ F := by
    rw [homVertexEquiv_symm_app_eq, MonoidalClosed.uncurry_curry]
  rw [← e']
  exact h

section Algebras

variable {K V : SSet.{u}} {q : V ⟶ NFin.{u}} {n : ℕ} {k : SegalGamma} {I : Fin n → SimplexCategory}
  {S : Set (((ihom (NDelta.over.{u} I)).obj (deltaPower q n k : SSet.{u})) _⦋0⦌)}

/-- **A map over the base with algebras as its values at the vertices is a map to the algebras.** -/
theorem exists_comp_powerMaps_eq {g : K ⟶ (ihom (NDelta.over.{u} I)).obj
      ((ihom (gammaUnder.{u}.obj (op k))).obj V ⊗ NDelta.{u} n)}
    (hg : MonoidalClosed.uncurry g ≫ snd _ _ = fst _ _ ≫ NDelta.overProj.{u} I)
    (hg' : MonoidalClosed.uncurry g ≫ fst _ _ ≫ (ihom (gammaUnder.{u}.obj (op k))).map q =
      fst _ _ ≫ MonoidalClosed.curry
        (gammaUnder.{u}.obj (op k) ◁ NDelta.overProj.{u} I ≫ gammaBase.{u} n k))
    (hv : ∀ v : K _⦋0⦌, ∃ b, (powerMaps (DeltaAlg (NDelta.overProj.{u} I)
      (deltaPower.proj q n k) ⊓ InfinityCat.fullSubcomplex _ S)).app _ b = g.app _ v) :
    ∃ G, G ≫ powerMaps (DeltaAlg (NDelta.overProj.{u} I) (deltaPower.proj q n k) ⊓
      InfinityCat.fullSubcomplex _ S) = g := by
  let A := gammaUnder.{u}.obj (op k)
  let O := NDelta.over.{u} I
  let R := DeltaAlg (NDelta.overProj.{u} I) (deltaPower.proj q n k) ⊓
    InfinityCat.fullSubcomplex _ S
  obtain ⟨G₀, hG₀⟩ : ∃ G₀, G₀ ≫ (deltaPower q n k).ι = MonoidalClosed.uncurry g := by
    have eg : MonoidalClosed.uncurry g = lift (MonoidalClosed.curry (MonoidalClosed.uncurry
        (MonoidalClosed.uncurry g ≫ fst _ _))) (fst _ _ ≫ NDelta.overProj.{u} I) :=
      CartesianMonoidalCategory.hom_ext _ _ (by
        rw [CartesianMonoidalCategory.lift_fst, MonoidalClosed.curry_uncurry]) (by
        rw [CartesianMonoidalCategory.lift_snd, hg])
    rw [eg]
    refine exists_hom_deltaPower ?_ fun x => ?_
    · rw [← MonoidalClosed.uncurry_natural_right, Category.assoc, hg',
        MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
        MonoidalCategory.whiskerLeft_comp_assoc]
    · obtain ⟨b, hb⟩ := hv x.2
      let b' := (homVertexEquiv O _).symm b.1
      have hb' : b' ≫ (deltaPower q n k).ι =
          lift (𝟙 O) (SSet.const x.2) ≫ MonoidalClosed.uncurry g := by
        rw [← homVertexEquiv_symm_app_eq, ← hb]
        exact (homVertexEquiv_symm_map_app _ _).symm
      have hx : (MonoidalClosed.uncurry g).app _ x = (b'.app _ x.1).1 := by
        refine Eq.trans ?_ (congrArg (fun φ => φ.app _ x.1) hb').symm
        exact congrArg ((MonoidalClosed.uncurry g).app _)
          (Prod.ext rfl (InfinityCat.const_app_vertex x.2 x.1).symm)
      rw [← homVertexEquiv_symm_app_eq]
      refine Eq.mpr (congrArg (fun z => ∀ e, IsCoCartesianEdge q (((homVertexEquiv _ V).symm
        ((fst _ _ : (ihom A).obj V ⊗ _ ⟶ _).app _ z)).app _ e)) hx) ?_
      exact (vertex_mem_fullSubcomplex_iff _).1 (b'.app _ x.1).2.2
  let G₁ : K ⟶ (ihom O).obj (deltaPower q n k : SSet.{u}) := MonoidalClosed.curry G₀
  have hG₁ : G₁ ≫ (ihom O).map (deltaPower q n k).ι = g := by
    refine (MonoidalClosed.curry_natural_right _ _).symm.trans ?_
    exact (congrArg MonoidalClosed.curry hG₀).trans (MonoidalClosed.curry_uncurry g)
  have hr : Subcomplex.range G₁ ≤ R := by
    have hG : ∀ v : K _⦋0⦌, G₁.app _ v ∈ R.obj (op ⦋0⦌) := fun v => by
      obtain ⟨b, hb⟩ := hv v
      convert b.2 using 1
      have hm : Function.Injective (((ihom O).map (deltaPower q n k).ι).app (op ⦋0⦌)) :=
        (mono_iff_injective _).1 inferInstance
      exact hm ((congrArg (fun φ => φ.app _ v) hG₁).trans hb.symm)
    refine le_inf (le_inf (range_le_fibre _ _ G₁ ?_) ?_) ?_
    · refine (MonoidalClosed.curry_natural_right _ _).symm.trans
        (Eq.trans (congrArg MonoidalClosed.curry ?_) (const_homVertexEquiv _).symm)
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hG₀).trans hg)
    · exact range_le_fullSubcomplex G₁ fun v => (vertex_mem_fullSubcomplex_iff _).1 (hG v).1.2
    · exact range_le_fullSubcomplex G₁ fun v => (vertex_mem_fullSubcomplex_iff _).1 (hG v).2
  exact ⟨Subcomplex.lift G₁ hr, (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (Subcomplex.lift_ι _ hr)).trans hG₁)⟩

/-- A family over the base with algebras as its values is a map to the algebras. -/
theorem exists_hom_of_family {F : gammaUnder.{u}.obj (op k) ⊗ NDelta.over.{u} I ⟶ (ihom K).obj V}
    (hF : F ≫ (ihom K).map q =
      (gammaUnder.{u}.obj (op k) ◁ NDelta.overProj.{u} I ≫ gammaBase.{u} n k) ≫
        MonoidalClosed.curry (snd K NFin.{u}))
    (h : ∀ v : K _⦋0⦌, ∃ b, F ≫ evalVertex V v = MonoidalClosed.uncurry
      ((homVertexEquiv _ _).symm ((powerMaps (DeltaAlg (NDelta.overProj.{u} I)
        (deltaPower.proj q n k) ⊓ InfinityCat.fullSubcomplex _ S)).app _ b) ≫ fst _ _)) :
    ∃ G, G ≫ powerMaps (DeltaAlg (NDelta.overProj.{u} I) (deltaPower.proj q n k) ⊓
      InfinityCat.fullSubcomplex _ S) = ofFamily F (NDelta.overProj.{u} I) := by
  refine exists_comp_powerMaps_eq (uncurry_ofFamily_snd _ _)
    (uncurry_ofFamily_fst_map _ _ hF) fun v => ?_
  obtain ⟨b, hb⟩ := h v
  refine ⟨b, (homVertexEquiv _ _).symm.injective (Eq.trans ?_
    (homVertexEquiv_symm_ofFamily F _ v).symm)⟩
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · refine Eq.trans ?_ (CartesianMonoidalCategory.lift_fst _ _).symm
    exact ((congrArg MonoidalClosed.curry hb).trans (MonoidalClosed.curry_uncurry _)).symm
  · exact (powerMaps_snd inf_le_left b).trans (CartesianMonoidalCategory.lift_snd _ _).symm

end Algebras

end ComparisonTheorems.TCPresentation.StrongArrows
