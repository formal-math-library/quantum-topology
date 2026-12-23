import Canon.InfinityCat.CartesianOperad
import Canon.InfinityCat.PrL
import Canon.InfinityCat.SimplicialSubcategory

/-!
# The operad of presentable infinity-categories

The presentable infinity-categories and the functors out of finite products of them that
preserve small colimits separately in each variable form a suboperad of the Cartesian operad of
infinity-categories.  In arity `0` such a functor is an object of the target.

## Main definitions

* `InfinityCat.PreservesColimitsSeparately f`: the functor `f` out of a product of a family
  preserves small colimits in each variable when the others are fixed.
* `InfinityCat.PrLTensor`: the operad of presentable infinity-categories, with its maps
  `InfinityCat.PrLTensor.inclusion` to the Cartesian operad and `InfinityCat.PrLTensor.proj` to
  `N(Fin_*)`.
* `InfinityCat.PrLTensor.object C`, `InfinityCat.PrLTensor.edge f`: the object given by a family
  and the edge given by a morphism of families.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet

namespace InfinityCat

/-- The map from the member `X i` of a family to the product that is the identity in the variable
`i` and constant at the objects `x` in the other ones. -/
def piSSetInsert {ι : Type} [DecidableEq ι] {X : ι → SSet.{u}} (i : ι)
    (x : ∀ i', i' ≠ i → (X i') _⦋0⦌) : X i ⟶ piSSet X :=
  piSSetLift fun i' => if h : i' = i then eqToHom (congrArg X h.symm) else SSet.const (x i' h)

/-- A map `f` from the product of a family to `Y` preserves small colimits separately in each
variable: for every index `i` and every choice of objects of the other members, the map
`X i ⟶ Y` got by fixing them preserves small colimits.  For the empty family there is no
condition, and `f` is an object of `Y`.

See more: lurie-ha p.708
Convention: small means w-small; the index set is any type with decidable equality, finite in the source, and the members are any simplicial sets, infinity-categories in the source. -/
def PreservesColimitsSeparately {ι : Type} [DecidableEq ι] {X : ι → SSet.{u}} {Y : SSet.{u}}
    (f : piSSet X ⟶ Y) : Prop :=
  ∀ (i : ι) (x : ∀ i', i' ≠ i → (X i') _⦋0⦌),
    SSet.PreservesSmallColimits.{w} (piSSetInsert i x ≫ f)

section Separately

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {X : ι → SSet.{u}} {Y : κ → SSet.{u}}

theorem piSSetInsert_proj_self (i : ι) (x : ∀ i', i' ≠ i → (X i') _⦋0⦌) :
    piSSetInsert i x ≫ piSSetProj i = 𝟙 (X i) := by
  rw [piSSetInsert, piSSetLift_proj, dif_pos rfl]
  rfl

theorem piSSetInsert_proj_of_ne (i : ι) (x : ∀ i', i' ≠ i → (X i') _⦋0⦌) {i' : ι}
    (h : i' ≠ i) : piSSetInsert i x ≫ piSSetProj i' = SSet.const (x i' h) := by
  rw [piSSetInsert, piSSetLift_proj, dif_neg h]

omit [DecidableEq κ] in
/-- The insertion of a variable that a reindexing map misses, followed by the projection to the
members with the indices of that map, is constant. -/
theorem piSSetInsert_comp_reindex_of_ne (σ : κ → ι) (i : ι) (h : ∀ q, σ q ≠ i)
    (x : ∀ i', i' ≠ i → (X i') _⦋0⦌) :
    piSSetInsert i x ≫ piSSetLift (fun q => piSSetProj (σ q)) =
      SSet.const (show (piSSet fun q => X (σ q)) _⦋0⦌ from fun q => x (σ q) (h q)) := by
  refine piSSet_hom_ext fun q => ?_
  rw [Category.assoc, piSSetLift_proj, piSSetInsert_proj_of_ne i x (h q), SSet.const_comp]
  rfl

/-- Insertion of a variable in the image of an injective map, followed by the projection to the
members with indices in the image, is an insertion. -/
theorem piSSetInsert_comp_reindex (σ : κ → ι) (hσ : Function.Injective σ) (q₀ : κ)
    (x : ∀ i', i' ≠ σ q₀ → (X i') _⦋0⦌) :
    piSSetInsert (σ q₀) x ≫ piSSetLift (fun q => piSSetProj (σ q)) =
      piSSetInsert (X := fun q => X (σ q)) q₀ fun q hq => x (σ q) fun h => hq (hσ h) := by
  refine piSSet_hom_ext fun q => ?_
  rw [Category.assoc, piSSetLift_proj]
  rcases eq_or_ne q q₀ with rfl | h
  · exact (piSSetInsert_proj_self _ _).trans
      (piSSetInsert_proj_self (X := fun q => X (σ q)) q _).symm
  · exact (piSSetInsert_proj_of_ne _ _ fun e => h (hσ e)).trans
      (piSSetInsert_proj_of_ne (X := fun q => X (σ q)) q₀
        (fun q hq => x (σ q) fun h => hq (hσ h)) h).symm

/-- Substitution: if, on varying one variable, one of the functors `r p` preserves small
colimits and the others are constant, then followed by a functor that preserves them
separately they give one that does. -/
theorem preservesColimitsSeparately_lift_comp {Z : SSet.{u}} (r : ∀ p, piSSet X ⟶ Y p)
    {g : piSSet Y ⟶ Z} (hg : PreservesColimitsSeparately.{w} g) (π : ι → κ)
    (h₁ : ∀ i x, SSet.PreservesSmallColimits.{w} (piSSetInsert i x ≫ r (π i)))
    (h₂ : ∀ i x p, p ≠ π i → ∃ y, piSSetInsert i x ≫ r p = SSet.const y) :
    PreservesColimitsSeparately.{w} (piSSetLift r ≫ g) := by
  intro i x
  choose y hy using h₂ i x
  have key : piSSetInsert i x ≫ piSSetLift r =
      (piSSetInsert i x ≫ r (π i)) ≫ piSSetInsert (π i) y := by
    refine piSSet_hom_ext fun p => ?_
    rw [Category.assoc, piSSetLift_proj, Category.assoc]
    rcases eq_or_ne p (π i) with rfl | h
    · rw [piSSetInsert_proj_self]
      exact (Category.comp_id _).symm
    · rw [piSSetInsert_proj_of_ne _ _ h, SSet.comp_const]
      exact hy p h
  rw [← Category.assoc, key, Category.assoc]
  exact PresentableObj.preservesSmallColimits_comp (h₁ i x) (hg (π i) y)

end Separately

/-- A finite family of presentable infinity-categories. -/
abbrev PresentableFamily : Type (u + 1) :=
  Σ n : ℕ, (Fin n → PresentableObj.{w, u})

namespace PresentableFamily

/-- The family of infinity-categories underlying a family of presentable ones. -/
def toCatFamily (X : PresentableFamily.{w, u}) : CatFamily.{u} :=
  ⟨X.1, fun i => (⟨(X.2 i).carrier, inferInstance⟩ : SSet.QCat.{u})⟩

/-- A morphism of families all of whose operations preserve small colimits separately in each
variable. -/
def IsMultilinear {X Y : CatFamily.{u}} (f : X ⟶ Y) : Prop :=
  ∀ j, PreservesColimitsSeparately.{w} (CatFamily.operation f j)

theorem isMultilinear_id (X : CatFamily.{u}) : IsMultilinear.{w} (𝟙 X) := by
  intro j
  rw [CatFamily.operation_id]
  rintro ⟨i, hi⟩ x
  obtain rfl : i = j := Option.some.inj hi
  exact (congrArg SSet.PreservesSmallColimits.{w}
    (piSSetInsert_proj_self (X := fun i' : {i' : Fin X.card // some i' = some i} => X.member i'.1)
      ⟨i, rfl⟩ x)).mpr (PresentableObj.preservesSmallColimits_id _)

theorem isMultilinear_comp {X Y Z : CatFamily.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsMultilinear.{w} f) (hg : IsMultilinear.{w} g) : IsMultilinear.{w} (f ≫ g) := by
  intro k
  rw [CatFamily.operation_comp]
  have hex : ∀ i : {i // CatFamily.compIndex (CatFamily.index f) (CatFamily.index g) i = some k},
      ∃ j, CatFamily.index f i.1 = some j ∧ CatFamily.index g j = some k :=
    fun i => Option.bind_eq_some_iff.1 i.2
  choose π hπ hπ' using hex
  let σ : ∀ p : {j : Fin Y.card // CatFamily.index g j = some k},
      {i // CatFamily.index f i = some p.1} →
        {i // CatFamily.compIndex (CatFamily.index f) (CatFamily.index g) i = some k} :=
    fun p q => ⟨q.1, by
      change (CatFamily.index f q.1).bind (CatFamily.index g) = some k
      rw [q.2]
      exact p.2⟩
  have hσ : ∀ p, Function.Injective (σ p) := fun p a b h =>
    Subtype.ext (show a.1 = b.1 from congrArg (fun t => t.1) h)
  refine preservesColimitsSeparately_lift_comp _ (hg k) (fun i => ⟨π i, hπ' i⟩)
    (fun i x => ?_) (fun i x p hp => ?_)
  · refine (congrArg SSet.PreservesSmallColimits.{w} ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ CatFamily.operation f (π i)) (piSSetInsert_comp_reindex
        (X := fun i' : {i // CatFamily.compIndex (CatFamily.index f) (CatFamily.index g) i =
          some k} => X.member i'.1) (σ ⟨π i, hπ' i⟩) (hσ _) ⟨i.1, hπ i⟩ x)))).mpr ?_
    exact hf (π i) _ _
  · refine ⟨(CatFamily.operation f p.1).app _ fun q => x (σ p q) fun h => ?_, ?_⟩
    · refine hp (Subtype.ext (Option.some.inj ?_))
      exact q.2.symm.trans ((congrArg (CatFamily.index f) (congrArg (fun t => t.1) h)).trans (hπ i))
    · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ CatFamily.operation f p.1)
        (piSSetInsert_comp_reindex_of_ne (X := fun i' : {i // CatFamily.compIndex
          (CatFamily.index f) (CatFamily.index g) i = some k} => X.member i'.1) (σ p) i
          (fun q h => hp (Subtype.ext (Option.some.inj (q.2.symm.trans
            ((congrArg (CatFamily.index f) (congrArg (fun t => t.1) h)).trans (hπ i)))))) x)).trans
        ?_)
      exact SSet.const_comp _ _

/-- The simplicial subcategory of the category of operators on the families of presentable
infinity-categories and the morphisms whose operations preserve small colimits separately in
each variable. -/
noncomputable def subcategory :
    SimplicialSubcategory CatFamily.{u} PresentableFamily.{w, u} where
  obj := toCatFamily
  hom X Y := fullSubcomplex (sHom (toCatFamily X) (toCatFamily Y))
    {v | IsMultilinear.{w} ((homEquiv' _ _).symm v)}
  id_mem X v := by
    obtain rfl : v = 𝟙 _ := Subsingleton.elim _ _
    simp only [op_id, CategoryTheory.Functor.map_id, id_apply, Set.mem_ofPred_eq,
      Equiv.symm_apply_apply]
    exact isMultilinear_id _
  comp_mem {X Y Z d a b} ha hb v := by
    change IsMultilinear.{w} ((homEquiv' _ _).symm _)
    rw [CoherentNerve.map_sHomComp]
    have h := isMultilinear_comp (ha v) (hb v)
    rwa [← (homEquiv' (toCatFamily X) (toCatFamily Z)).symm_apply_apply
      ((homEquiv' _ _).symm _ ≫ (homEquiv' _ _).symm _), CoherentNerve.homEquiv'_comp,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h

end PresentableFamily

/-- The infinity-operad of presentable infinity-categories: the homotopy coherent nerve of the
simplicial category whose objects are the finite families of presentable infinity-categories and
in which a morphism over a map `α` of pointed finite sets is given, for every `j`, by a functor
to `Y_j` from the product of the `X_i` with `α i = j` that preserves small colimits separately in
each variable; the spaces of morphisms are the unions of the components of those of the
Cartesian operad at these morphisms.

See more: lurie-ha p.708 ; lurie-ha p.712
Convention: quasicategories in SSet.{u}, u any universe (the source's large is u = w + 1); small means w-small; presentable as in IsPresentable. -/
noncomputable def PrLTensor : SSet.{u + 1} :=
  SimplicialNerve PresentableFamily.subcategory.{w, u}.Obj

namespace PrLTensor

/-- The inclusion of the operad of presentable infinity-categories in the Cartesian operad of
infinity-categories.

See more: lurie-ha p.708 -/
noncomputable def inclusion : PrLTensor.{w, u} ⟶ CatInftyTimes.{u} where
  app _ := ↾fun S => EnrichedFunctor.comp SSet S PresentableFamily.subcategory.{w, u}.inclusion
  naturality _ _ _ := rfl

/-- The map from the operad of presentable infinity-categories to `N(Fin_*)`.

See more: lurie-ha p.708 ; lurie-ha p.712 -/
noncomputable def proj : PrLTensor.{w, u} ⟶ NFin.{u + 1} :=
  inclusion ≫ CatInftyTimes.proj

/-- The object of the operad given by a finite family of presentable infinity-categories.

See more: lurie-ha p.708 -/
noncomputable def object {n : ℕ} (C : Fin n → PresentableObj.{w, u}) :
    PrLTensor.{w, u} _⦋0⦌ :=
  (CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj).app _
    (nerveEquiv.symm (show PresentableFamily.subcategory.{w, u}.Obj from ⟨n, C⟩))

/-- The morphism of families of presentable infinity-categories given by a map `α` of pointed
finite sets and, for every `j`, a functor out of the product of the members that `α` sends to
`j` that preserves small colimits separately in each variable. -/
noncomputable def familyHom {m n : ℕ} (C : Fin m → PresentableObj.{w, u})
    (D : Fin n → PresentableObj.{w, u}) (α : Fin m → Option (Fin n))
    (f : ∀ j, piSSet (fun i : {i // α i = some j} => (C i.1).carrier) ⟶ (D j).carrier)
    (hf : ∀ j, PreservesColimitsSeparately.{w} (f j)) :
    (show PresentableFamily.subcategory.{w, u}.Obj from ⟨m, C⟩) ⟶
      (show PresentableFamily.subcategory.{w, u}.Obj from ⟨n, D⟩) :=
  ⟨CatFamily.homMk (PresentableFamily.toCatFamily ⟨m, C⟩)
    (PresentableFamily.toCatFamily ⟨n, D⟩) α f, fun v => by
      obtain rfl : v = 𝟙 _ := Subsingleton.elim _ _
      have h : PresentableFamily.IsMultilinear.{w} (CatFamily.homMk
          (PresentableFamily.toCatFamily ⟨m, C⟩) (PresentableFamily.toCatFamily ⟨n, D⟩) α f) :=
        fun j => by
          exact (congrArg PreservesColimitsSeparately.{w} (CatFamily.operation_homMk
            (X := PresentableFamily.toCatFamily ⟨m, C⟩) (Y := PresentableFamily.toCatFamily ⟨n, D⟩)
            α f j)).mpr (hf j)
      simp only [op_id, CategoryTheory.Functor.map_id, Set.mem_ofPred_eq]
      exact (congrArg PresentableFamily.IsMultilinear.{w}
        ((homEquiv' (PresentableFamily.toCatFamily ⟨m, C⟩)
          (PresentableFamily.toCatFamily ⟨n, D⟩)).symm_apply_apply _)).mpr h⟩

/-- The edge of the operad given by a map `α` of pointed finite sets and, for every `j`, a
functor out of the product of the members that `α` sends to `j` that preserves small colimits
separately in each variable.  Over the map to `{*, 1}` from a single point it is a functor
preserving small colimits, and from the base point alone it is an object of the target.

See more: lurie-ha p.708 -/
noncomputable def edge {m n : ℕ} (C : Fin m → PresentableObj.{w, u})
    (D : Fin n → PresentableObj.{w, u}) (α : Fin m → Option (Fin n))
    (f : ∀ j, piSSet (fun i : {i // α i = some j} => (C i.1).carrier) ⟶ (D j).carrier)
    (hf : ∀ j, PreservesColimitsSeparately.{w} (f j)) :
    PrLTensor.{w, u} _⦋1⦌ :=
  (CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj).app _
    (ComposableArrows.mk₁ (familyHom C D α f hf))

end PrLTensor

end InfinityCat
