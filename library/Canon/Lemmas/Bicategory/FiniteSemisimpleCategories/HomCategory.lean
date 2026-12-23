/-
Linear functors between finite semisimple categories form a finite semisimple category.
-/
import Canon.CategoryTheory.Bicategory.Linear.Basic
import Canon.CategoryTheory.Linear.FiniteSemisimple
import Canon.Lemmas.Semisimple.AdditiveExtension
import Canon.Lemmas.Semisimple.RegularGenerators

/-!
# The categories of linear functors between finite semisimple categories

Over an algebraically closed field the linear functors between two finite semisimple categories
`C` and `D` form a finite semisimple category: a natural transformation is a family of morphisms
indexed by the simple objects of `C`, so morphisms are regular, and the functors that send one
simple object of `C` to one of `D`, and the others to zero, map non-trivially to every non-zero
functor.  So the bicategory of finite semisimple categories is locally linear and its categories
of 1-morphisms are finite semisimple.

## Main results

* `CategoryTheory.FinSemisimpleLinCat.locallyLinear`
* `CategoryTheory.FinSemisimpleLinCat.isFiniteSemisimpleCategory_hom`
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Semisimple

universe w v u

namespace CategoryTheory.FinSemisimpleLinCat

variable {k : Type w} [Field k] {C D : FinSemisimpleLinCat.{w, v, u} k}

/-- A natural transformation of linear functors as a 2-morphism. -/
abbrev ofNatTrans {F G : C ⟶ D} (α : F.functor ⟶ G.functor) : F ⟶ G := α

/-- The component of a sum of 2-morphisms is the sum of the components. -/
theorem sum_app {J : Type*} (s : Finset J) {F G : C ⟶ D} (α : J → (F ⟶ G)) (X : C) :
    NatTrans.app ((∑ j ∈ s, α j : F ⟶ G)) X = ∑ j ∈ s, NatTrans.app (α j) X := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    rfl

section Family

variable {I : Type*} {X : I → C}

/-- Every family of morphisms at a Hom-orthogonal family with scalar endomorphisms is natural
for linear functors. -/
theorem natural_of_scalar (o : HomOrthogonal X)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) (F G : C ⟶ D)
    (t : ∀ i, F.functor.obj (X i) ⟶ G.functor.obj (X i)) {i i' : I} (u : X i ⟶ X i') :
    F.functor.map u ≫ t i' = t i ≫ G.functor.map u := by
  by_cases h : i = i'
  · subst h
    obtain ⟨c, rfl⟩ := hs i u
    simp [Functor.map_smul]
  · simp [o.eq_zero h u]

end Family

/-- The spaces of natural transformations between linear functors of finite semisimple
categories are finite-dimensional. -/
theorem finite_hom [IsAlgClosed k] (F G : C ⟶ D) : Module.Finite k (F ⟶ G) := by
  obtain ⟨I, _, X, -, -, -, hd⟩ :=
    IsFiniteSemisimpleCategory.exists_homOrthogonal_family (C := C) k
  have : ∀ i, Module.Finite k (F.functor.obj (X i) ⟶ G.functor.obj (X i)) := fun i =>
    IsFiniteSemisimpleCategory.finiteDimensional_hom _ _
  let φ : (F ⟶ G) →ₗ[k] ∀ i, F.functor.obj (X i) ⟶ G.functor.obj (X i) :=
    { toFun := fun α i => NatTrans.app α (X i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_injective φ fun α β h =>
    natTrans_ext_of_additive (P := F.functor) (Q := G.functor) hd (congrFun h)

/-- The bicategory of finite semisimple categories is locally linear. -/
theorem locallyLinear (k : Type w) [Field k] [IsAlgClosed k] :
    Bicategory.LocallyLinear k (FinSemisimpleLinCat.{w, v, u} k) where
  homFinite _ _ := ⟨finite_hom⟩
  whiskerLeft_add _ _ _ _ _ := hom₂_ext fun _ => rfl
  whiskerLeft_smul _ _ _ _ _ := hom₂_ext fun _ => rfl
  add_whiskerRight _ _ h := hom₂_ext fun _ => h.functor.map_add
  smul_whiskerRight _ _ h := hom₂_ext fun _ => h.functor.map_smul _ _

/-- The pointwise biproduct of finitely many linear functors. -/
noncomputable def sumHom {J : Type} [Finite J] (F : J → (C ⟶ D)) : C ⟶ D where
  functor :=
    { obj := fun X => ⨁ fun j => (F j).functor.obj X
      map := fun f => biproduct.map fun j => (F j).functor.map f }
  additive := ⟨by intros; ext; simp⟩
  linear := ⟨by intros; ext; simp⟩

/-- The bicone of the pointwise biproduct. -/
noncomputable def sumBicone {J : Type} [Finite J] (F : J → (C ⟶ D)) : Bicone F where
  pt := sumHom F
  π j := ofNatTrans
    { app := fun X => biproduct.π (fun j => (F j).functor.obj X) j
      naturality := fun _ _ f => biproduct.map_π (fun j => (F j).functor.map f) j }
  ι j := ofNatTrans
    { app := fun X => biproduct.ι (fun j => (F j).functor.obj X) j
      naturality := fun _ _ f => (biproduct.ι_map (fun j => (F j).functor.map f) j).symm }
  ι_π j j' := hom₂_ext fun X => by
    by_cases h : j = j'
    · subst h
      rw [dif_pos rfl]
      exact biproduct.ι_π_self _ _
    · rw [dif_neg h]
      exact biproduct.ι_π_ne _ h

/-- The categories of linear functors have finite biproducts. -/
theorem hasFiniteBiproducts_hom (C D : FinSemisimpleLinCat.{w, v, u} k) :
    HasFiniteBiproducts (C ⟶ D) :=
  ⟨fun n => ⟨fun F => HasBiproduct.mk ⟨sumBicone F,
    isBilimitOfTotal _ (hom₂_ext fun X => by
      rw [sum_app]
      exact biproduct.total (f := fun j => (F j).functor.obj X))⟩⟩⟩

/-- Idempotents split in the categories of linear functors. -/
theorem isIdempotentComplete_hom (C D : FinSemisimpleLinCat.{w, v, u} k) :
    IsIdempotentComplete (C ⟶ D) := ⟨fun F e he => by
  choose Z i p hip hpi using fun X => IsIdempotentComplete.idempotents_split
    (F.functor.obj X) (NatTrans.app e X)
    (congrArg (fun t : F ⟶ F => NatTrans.app t X) he)
  have hie : ∀ X, i X ≫ NatTrans.app e X = i X := fun X => by
    rw [← hpi X, ← Category.assoc, hip, Category.id_comp]
  let E : C.carrier ⥤ D.carrier :=
    { obj := Z
      map := fun {X Y} f => i X ≫ F.functor.map f ≫ p Y
      map_id := fun X => by rw [F.functor.map_id, Category.id_comp, hip]
      map_comp := fun {X Y W} f g => by
        simp only [Category.assoc, reassoc_of% (hpi Y)]
        have hn : F.functor.map f ≫ NatTrans.app e Y = NatTrans.app e X ≫ F.functor.map f :=
          NatTrans.naturality e f
        rw [reassoc_of% hn, reassoc_of% (hie X), F.functor.map_comp, Category.assoc] }
  have : E.Additive := ⟨by intros; simp [E]⟩
  have : E.Linear k := ⟨by intros; simp [E]⟩
  refine ⟨{ functor := E }, ofNatTrans { app := i, naturality := fun X Y f => ?_ },
    ofNatTrans { app := p, naturality := fun X Y f => ?_ }, hom₂_ext hip, hom₂_ext hpi⟩
  · change (i X ≫ F.functor.map f ≫ p Y) ≫ i Y = i X ≫ F.functor.map f
    simp only [Category.assoc, hpi]
    have hn : F.functor.map f ≫ NatTrans.app e Y = NatTrans.app e X ≫ F.functor.map f :=
      NatTrans.naturality e f
    rw [hn, reassoc_of% (hie X)]
  · change F.functor.map f ≫ p Y = p X ≫ i X ≫ F.functor.map f ≫ p Y
    rw [reassoc_of% (hpi X)]
    have hn : F.functor.map f ≫ NatTrans.app e Y = NatTrans.app e X ≫ F.functor.map f :=
      NatTrans.naturality e f
    have hep : NatTrans.app e Y ≫ p Y = p Y := by rw [← hpi Y, Category.assoc, hip, Category.comp_id]
    rw [← reassoc_of% hn, hep]⟩

/-- Over an algebraically closed field the natural transformations between linear functors of
finite semisimple categories are regular. -/
theorem exists_regular_hom [IsAlgClosed k] {F G : C ⟶ D} (α : F ⟶ G) :
    ∃ β : G ⟶ F, α ≫ β ≫ α = α := by
  obtain ⟨I, _, X, o, -, hs, hd⟩ :=
    IsFiniteSemisimpleCategory.exists_homOrthogonal_family (C := C) k
  choose g hg using fun i =>
    IsFiniteSemisimpleCategory.exists_regular (C := D) k (NatTrans.app α (X i))
  obtain ⟨β, hβ⟩ := exists_natTrans_of_additive hd G.functor F.functor g
    fun u => natural_of_scalar o hs G F g u
  refine ⟨ofNatTrans β, natTrans_ext_of_additive (P := F.functor) (Q := G.functor) hd fun i => ?_⟩
  change NatTrans.app α (X i) ≫ β.app (X i) ≫ NatTrans.app α (X i) = _
  rw [hβ]
  exact hg i

open ZeroObject in
/-- The category of linear functors between two finite semisimple categories over an
algebraically closed field is finite semisimple. -/
theorem isFiniteSemisimpleCategory_hom [IsAlgClosed k] (C D : FinSemisimpleLinCat.{w, v, u} k) :
    IsFiniteSemisimpleCategory (C ⟶ D) k := by
  classical
  have := hasFiniteBiproducts_hom C D
  have := isIdempotentComplete_hom C D
  have : HasZeroObject D := hasZeroObject_of_hasFiniteBiproducts D
  obtain ⟨I, _, X, oX, hX0, hXs, hdX⟩ :=
    IsFiniteSemisimpleCategory.exists_homOrthogonal_family (C := C) k
  obtain ⟨J, _, Y, oY, hY0, hYs, hdY⟩ :=
    IsFiniteSemisimpleCategory.exists_homOrthogonal_family (C := D) k
  choose E hA hL hE using fun p : I × J =>
    exists_linearFunctor_of_family (k := k) oX hX0 hXs hdX
      (fun i => if i = p.1 then Y p.2 else (0 : D))
  refine isFiniteSemisimpleCategory_of_regular k exists_regular_hom finite_hom
    (fun p : I × J => ({ functor := E p, additive := hA p, linear := hL p } : C ⟶ D))
    fun F hF => ?_
  obtain ⟨i, hi⟩ : ∃ i, 𝟙 (F.functor.obj (X i)) ≠ 0 := by
    by_contra! h
    exact hF (natTrans_ext_of_additive (P := F.functor) (Q := F.functor) hdX h)
  obtain ⟨d⟩ := hdY (F.functor.obj (X i))
  obtain ⟨a, ha⟩ : ∃ a, d.ι a ≠ 0 := by
    by_contra! h
    apply hi
    rw [← d.total]
    exact Finset.sum_eq_zero fun a _ => by rw [h, comp_zero]
  let G : C ⟶ D := { functor := E (i, d.idx a), additive := hA _, linear := hL _ }
  let t : ∀ i', G.functor.obj (X i') ⟶ F.functor.obj (X i') := fun i' =>
    (hE (i, d.idx a) i').some.hom ≫
      if h : i' = i then eqToHom (if_pos h) ≫ d.ι a ≫ eqToHom (by rw [h]) else 0
  obtain ⟨τ, hτ⟩ := exists_natTrans_of_additive hdX G.functor F.functor t
    fun u => natural_of_scalar oX hXs G F t u
  refine ⟨(i, d.idx a), ofNatTrans τ, fun h0 => ha ?_⟩
  have h1 : τ.app (X i) = 0 := congrArg (fun s : G ⟶ F => NatTrans.app s (X i)) h0
  rw [hτ] at h1
  simpa [t, cancel_epi, Preadditive.IsIso.comp_left_eq_zero] using h1

/-- A finite semisimple category is finite semisimple in the sense of
`CategoryTheory.Linear.IsFiniteSemisimple`. -/
theorem linearIsFiniteSemisimple_of_isFiniteSemisimpleCategory (E : Type*) [Category E]
    [Preadditive E] [Linear k E] [IsFiniteSemisimpleCategory E k] :
    Linear.IsFiniteSemisimple k E := by
  classical
  refine ⟨inferInstance, IsFiniteSemisimpleCategory.finiteDimensional_hom, ?_⟩
  have := IsFiniteSemisimpleCategory.finite_simpleClasses (C := E) k
  have := Fintype.ofFinite {x : Quotient (isIsomorphicSetoid E) // Simple x.out}
  refine ⟨Finset.univ.image fun x : {x : Quotient (isIsomorphicSetoid E) // Simple x.out} =>
    x.1.out, fun T hT => ⟨_, Finset.mem_image.2 ⟨⟨⟦T⟧, ?_⟩, Finset.mem_univ _, rfl⟩, ?_⟩⟩
  · exact Simple.of_iso (Quotient.mk_out (s := isIsomorphicSetoid E) T).some
  · exact ⟨(Quotient.mk_out (s := isIsomorphicSetoid E) T).some.symm⟩

end CategoryTheory.FinSemisimpleLinCat
