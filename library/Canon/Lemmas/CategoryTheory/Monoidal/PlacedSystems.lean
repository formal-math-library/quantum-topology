import Canon.Lemmas.CategoryTheory.Monoidal.GradedSystems
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# Represented graded systems

An object over `E`, with a degree `E ⟶ U`, gives a graded system: its indices are the morphisms to
`E`, with the pullbacks as objects.  These are the systems with a universal index, and a morphism
from such a system to an object over `U` is determined by its value at a universal index.  So the
objects over `U` are a full subcategory, and the tensor product of represented systems is
represented by the exterior product.

## Main definitions and results

* `CategoryTheory.GradedSystem.placed F d c`: the system of an object with a degree.
* `CategoryTheory.GradedSystem.bijective_value`: Yoneda's lemma.
* `CategoryTheory.GradedSystem.bijective_comp`: morphisms of represented systems are seen by the
  objects over `U` as their values.
* `CategoryTheory.GradedSystem.represented F U`: the represented systems, with the fully faithful
  inclusion `CategoryTheory.GradedSystem.overBase F U`.
-/

universe v₁ v₂ u₁ u₂

noncomputable section

namespace CategoryTheory

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

variable {S : Type u₁} [Category.{v₁} S] {𝒜 : S → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] (F : TensorPullback 𝒜) {U : S}

/-- The pullbacks of an arrow to a pullback are natural. -/
theorem TensorPullback.map_arrow {A B E V : S} {d : E ⟶ V} {c : 𝒜 E} {c' : 𝒜 V}
    (a : c ⟶ (F.map d).obj c') {f : A ⟶ B} {s : B ⟶ E} {t : A ⟶ E} {sd : B ⟶ V} {td : A ⟶ V}
    (h : f ≫ s = t) (w₁ : s ≫ d = sd) (w₂ : t ≫ d = td) (w : f ≫ sd = td) :
    (F.map f).map ((F.map s).map a ≫ (F.comp w₁).hom.app c') ≫ (F.comp w).hom.app c' =
      (F.comp h).hom.app c ≫ (F.map t).map a ≫ (F.comp w₂).hom.app c' := by
  have h₁ := (F.comp h).hom.naturality a
  dsimp at h₁
  rw [Functor.map_comp, Category.assoc, F.comp_assoc h w₁ w w₂, reassoc_of% h₁]

namespace GradedSystem

/-- The graded system of an object with a degree. -/
def placed {E : S} (d : E ⟶ U) (c : 𝒜 E) : GradedSystem.{v₁} F U where
  index A := A ⟶ E
  restrict f s := f ≫ s
  restrict_comp f g s := Category.assoc f g s
  degree s := s ≫ d
  degree_restrict f s := Category.assoc f s d
  obj s := (F.map s).obj c
  iso _ _ _ h := (F.comp h).app c
  iso_comp w _ _ _ h₁ h₂ h₃ := F.comp_assoc w h₁ h₂ h₃ c

theorem comp_eqToHom {A B : S} (f : A ⟶ B) {s s' : B ⟶ U} {t t' : A ⟶ U} (hs : s = s') (ht : t = t')
    (w : f ≫ s = t) (w' : f ≫ s' = t') (e : 𝒜 U) :
    (F.map f).map (eqToHom (congrArg (fun s => (F.map s).obj e) hs)) ≫ (F.comp w').hom.app e =
      (F.comp w).hom.app e ≫ eqToHom (congrArg (fun s => (F.map s).obj e) ht) := by
  subst hs ht
  simp

variable {F} {X Y : GradedSystem.{v₁} F U} {e : 𝒜 U}

theorem index_eq (φ : X ⟶ placed F (𝟙 U) e) {A : S} (i : X.index A) : φ.index i = X.degree i :=
  (Category.comp_id _).symm.trans (φ.degree_index i)

/-- The values of a morphism to an object over `U`. -/
def value (φ : X ⟶ placed F (𝟙 U) e) {A : S} (i : X.index A) :
    X.obj i ⟶ (F.map (X.degree i)).obj e :=
  φ.app i ≫ eqToHom (congrArg (fun s => (F.map s).obj e) (index_eq φ i))

theorem value_natural (φ : X ⟶ placed F (𝟙 U) e) {A B : S} (f : A ⟶ B) {i : X.index B}
    {j : X.index A} (h : X.restrict f i = j) (w : f ≫ X.degree i = X.degree j) :
    (F.map f).map (value φ i) ≫ (F.comp w).hom.app e = (X.iso f h).hom ≫ value φ j := by
  have h' : f ≫ φ.index i = φ.index j := (φ.restrict_index f i).trans (by rw [h])
  rw [value, Functor.map_comp, Category.assoc]
  exact (congrArg ((F.map f).map (φ.app i) ≫ ·) (comp_eqToHom F f (index_eq φ i) (index_eq φ j) h' w
    e)).trans (φ.naturality_assoc f h h' _)

theorem hom_ext_value {φ ψ : X ⟶ placed F (𝟙 U) e} (h : ∀ {A : S} (i : X.index A),
    value φ i = value ψ i) : φ = ψ :=
  hom_ext (fun i => (index_eq φ i).trans (index_eq ψ i).symm) fun i => by
    have hφ : value φ i ≍ φ.app i := comp_eqToHom_heq _ _
    have hψ : value ψ i ≍ ψ.app i := comp_eqToHom_heq _ _
    exact hφ.symm.trans ((heq_of_eq (h i)).trans hψ)

/-- A morphism to an object over `U` from its values. -/
def ofValues (v : ∀ {A : S} (i : X.index A), X.obj i ⟶ (F.map (X.degree i)).obj e)
    (hv : ∀ {A B : S} (f : A ⟶ B) {i : X.index B} {j : X.index A} (h : X.restrict f i = j)
      (w : f ≫ X.degree i = X.degree j),
        (F.map f).map (v i) ≫ (F.comp w).hom.app e = (X.iso f h).hom ≫ v j) :
    X ⟶ placed F (𝟙 U) e where
  index i := X.degree i
  restrict_index f i := (X.degree_restrict f i).symm
  degree_index _ := Category.comp_id _
  app := v
  naturality f _ _ h h' := hv f h h'

/-- An index is universal if every index is the restriction of it along exactly one morphism. -/
def IsUniversal (X : GradedSystem.{v₁} F U) {E : S} (i : X.index E) : Prop :=
  ∀ ⦃A : S⦄ (j : X.index A), ∃! f : A ⟶ E, X.restrict f i = j

section Extend

variable {E : S} {i : X.index E} (a : X.obj i ⟶ (F.map (X.degree i)).obj e)

theorem comp_degree {A : S} {f : A ⟶ E} {j : X.index A} (h : X.restrict f i = j) :
    f ≫ X.degree i = X.degree j :=
  (X.degree_restrict f i).symm.trans (congrArg X.degree h)

/-- The restriction of a value. -/
def restrictValue {A : S} {f : A ⟶ E} {j : X.index A} (h : X.restrict f i = j) :
    X.obj j ⟶ (F.map (X.degree j)).obj e :=
  (X.iso f h).inv ≫ (F.map f).map a ≫ (F.comp (comp_degree h)).hom.app e

theorem restrictValue_natural {A B : S} {f : A ⟶ E} {j : X.index A} (h : X.restrict f i = j)
    (g : B ⟶ A) {l : X.index B} (h' : X.restrict g j = l) {gf : B ⟶ E} (hgf : g ≫ f = gf)
    (h'' : X.restrict gf i = l) :
    (F.map g).map (restrictValue a h) ≫ (F.comp (comp_degree h')).hom.app e =
      (X.iso g h').hom ≫ restrictValue a h'' := by
  have h₁ : (F.map g).map (X.iso f h).inv ≫ (F.comp hgf).hom.app (X.obj i) =
      (X.iso g h').hom ≫ (X.iso gf h'').inv := by
    rw [Iso.eq_comp_inv, Category.assoc, ← X.iso_comp hgf h h' h'', ← Functor.map_comp_assoc,
      Iso.inv_hom_id, Functor.map_id, Category.id_comp]
  rw [restrictValue, restrictValue, Functor.map_comp, Category.assoc,
    F.map_arrow a hgf (comp_degree h) (comp_degree h'') (comp_degree h'), reassoc_of% h₁]

theorem restrictValue_id (h : X.restrict (𝟙 E) i = i) : restrictValue a h = a := by
  have w := Category.id_comp (𝟙 E)
  have h₁ : (F.map (𝟙 E)).map (X.iso (𝟙 E) h).hom = (F.comp w).hom.app (X.obj i) := by
    rw [← cancel_mono (X.iso (𝟙 E) h).hom]
    exact X.iso_comp w h h h
  have h₂ : (F.map (𝟙 E)).map ((F.comp (comp_degree h)).hom.app e) =
      (F.comp w).hom.app ((F.map (X.degree i)).obj e) := by
    rw [← cancel_mono ((F.comp (comp_degree h)).hom.app e)]
    exact F.comp_assoc w _ _ _ e
  rw [restrictValue, Iso.inv_comp_eq]
  refine (F.map (𝟙 E)).map_injective ?_
  rw [Functor.map_comp, Functor.map_comp, h₁, h₂]
  exact (F.comp w).hom.naturality a

end Extend

/-- **Yoneda's lemma**: a morphism to an object over `U` is its value at a universal index. -/
theorem bijective_value {E : S} {i : X.index E} (hi : X.IsUniversal i) (e : 𝒜 U) :
    Function.Bijective fun φ : X ⟶ placed F (𝟙 U) e => value φ i := by
  refine ⟨fun φ ψ h => hom_ext_value fun {A} j => ?_, fun a => ?_⟩
  · obtain ⟨f, hf, -⟩ := hi j
    rw [← cancel_epi (X.iso f hf).hom, ← value_natural φ f hf (comp_degree hf),
      ← value_natural ψ f hf (comp_degree hf)]
    exact congrArg (fun b => (F.map f).map b ≫ _) h
  · choose f hf hf' using hi
    refine ⟨ofValues (fun j => restrictValue a (hf j)) fun g j l h _ => ?_, ?_⟩
    · exact restrictValue_natural a (hf j) g h (hf' l _ ((X.restrict_comp _ _ _).trans
        ((congrArg _ (hf j)).trans h))) (hf l)
    · have h₁ : 𝟙 E = f i := (hf' (X.restrict (𝟙 E) i) (𝟙 E) rfl).trans (Eq.trans (hf' _ (𝟙 E ≫ f i)
        ((X.restrict_comp _ _ _).trans (congrArg _ (hf i)))).symm (Category.id_comp _))
      have h₂ (g : E ⟶ E) (hg : 𝟙 E = g) (h : X.restrict g i = i) : restrictValue a h = a := by
        subst hg
        exact restrictValue_id a h
      exact (Category.comp_id _).trans (h₂ _ h₁ (hf i))

section Comparison

variable (φ : X ⟶ Y) {E E' : S} {i : X.index E} {j : Y.index E'} {r : E ⟶ E'}
  (h : Y.restrict r j = φ.index i)

include h in
theorem comp_degree_index : r ≫ Y.degree j = X.degree i :=
  (comp_degree h).trans (φ.degree_index i)

theorem value_comp (ψ : Y ⟶ placed F (𝟙 U) e) :
    value (φ ≫ ψ) i = φ.app i ≫ (Y.iso r h).inv ≫ (F.map r).map (value ψ j) ≫
      (F.comp (comp_degree_index φ h)).hom.app e := by
  have h₁ : (F.comp (comp_degree_index φ h)).hom.app e = (F.comp (comp_degree h)).hom.app e ≫
      eqToHom (congrArg (fun s => (F.map s).obj e) (φ.degree_index i)) := by
    rw [← comp_eqToHom F r rfl (φ.degree_index i) (comp_degree h) (comp_degree_index φ h), eqToHom_refl,
      Functor.map_id, Category.id_comp]
  rw [h₁, reassoc_of% (value_natural ψ r h (comp_degree h)), Iso.inv_hom_id_assoc, value, value,
    Category.assoc]
  exact (Category.assoc _ _ _).trans (congrArg (φ.app i ≫ ·) (congrArg (ψ.app _ ≫ ·)
    (eqToHom_trans _ _).symm))

/-- A morphism of represented systems is seen by the objects over `U` as its value at a universal
index. -/
theorem bijective_comp (hi : X.IsUniversal i) (hj : Y.IsUniversal j)
    (H : Function.Bijective fun g : Y.obj j ⟶ (F.map (Y.degree j)).obj e =>
      (φ.app i ≫ (Y.iso r h).inv) ≫ (F.map r).map g) :
    Function.Bijective fun ψ : Y ⟶ placed F (𝟙 U) e => φ ≫ ψ := by
  refine ((bijective_value hi e).of_comp_iff' _).1 ?_
  convert! (((F.comp (comp_degree_index φ h)).app e).homToEquiv.bijective.comp H).comp
    (bijective_value hj e) using 1
  funext ψ
  exact (value_comp φ h ψ).trans (by simp)

end Comparison

/-- The graded systems with a universal index. -/
def represented (F : TensorPullback 𝒜) (U : S) : ObjectProperty (GradedSystem.{v₁} F U) :=
  fun X => ∃ (E : S) (i : X.index E), X.IsUniversal i

theorem isUniversal_placed {E : S} (d : E ⟶ U) (c : 𝒜 E) :
    (placed F d c).IsUniversal (𝟙 E) := fun A (j : A ⟶ E) =>
  ⟨j, Category.comp_id j, fun f hf => (Category.comp_id f).symm.trans hf⟩

/-- **A represented system is the system of its object at a universal index.** -/
def ofIsUniversal {E : S} {i : X.index E} (hi : X.IsUniversal i) :
    placed F (X.degree i) (X.obj i) ≅ X :=
  isoMk (fun A => Equiv.ofBijective (fun s : A ⟶ E => X.restrict s i)
      ⟨fun _ _ h => (hi _).unique rfl h.symm, fun j => (hi j).exists⟩)
    (fun f s => (X.restrict_comp f s i).symm) (fun s => X.degree_restrict s i)
    (fun s => X.iso s rfl) fun _ _ _ h h' => X.iso_comp h rfl h' rfl

/-- The morphism of graded systems of an arrow to a pullback. -/
def ofArrow {E : S} {d : E ⟶ U} {c : 𝒜 E} {c' : 𝒜 U} (a : c ⟶ (F.map d).obj c') :
    placed F d c ⟶ placed F (𝟙 U) c' :=
  ofValues (fun s => (F.map s).map a ≫ (F.comp rfl).hom.app c') fun _ _ _ h w =>
    F.map_arrow a h rfl rfl w

variable (F U) in
/-- The graded systems of the objects over `U`. -/
def overBase : 𝒜 U ⥤ (represented F U).FullSubcategory where
  obj c := ⟨placed F (𝟙 U) c, U, 𝟙 U, isUniversal_placed (𝟙 U) c⟩
  map g := ObjectProperty.homMk
    { index s := s
      restrict_index _ _ := rfl
      degree_index _ := rfl
      app s := (F.map s).map g
      naturality _ _ _ h _ := (F.comp h).hom.naturality g }
  map_id c := ObjectProperty.hom_ext _ (hom_ext (fun _ => rfl) fun s =>
    heq_of_eq ((F.map s).map_id c))
  map_comp g g' := ObjectProperty.hom_ext _ (hom_ext (fun _ => rfl) fun s =>
    heq_of_eq ((F.map s).map_comp g g'))

theorem bijective_overBase_map (c c' : 𝒜 U) :
    Function.Bijective fun g : c ⟶ c' => ((overBase F U).map g).hom := by
  refine ((bijective_value (isUniversal_placed (𝟙 U) c) c').of_comp_iff' _).1 ?_
  have h : (F.map (𝟙 U)).obj c' = (F.map (𝟙 U ≫ 𝟙 U)).obj c' := by rw [Category.comp_id]
  exact (eqToIso h).homToEquiv.bijective.comp
    (Functor.FullyFaithful.ofFullyFaithful (F.map (𝟙 U))).homEquiv.bijective

instance : (overBase F U).Full where
  map_surjective {c c'} f := by
    obtain ⟨g, hg⟩ := (bijective_overBase_map c c').2 f.hom
    exact ⟨g, ObjectProperty.hom_ext _ hg⟩

instance : (overBase F U).Faithful where
  map_injective {c c'} _ _ h := (bijective_overBase_map c c').1 (congrArg (·.hom) h)

section Tensor

attribute [local instance] Hom.monoid Hom.commMonoid

variable [CartesianMonoidalCategory S] [MonObj U]

open CartesianMonoidalCategory

theorem IsUniversal.tensor {E E' : S} {i : X.index E} (hi : X.IsUniversal i) {j : Y.index E'}
    (hj : Y.IsUniversal j) : (X ⊗ Y).IsUniversal (E := E ⊗ E')
      (X.restrict (fst E E') i, Y.restrict (snd E E') j) := fun A l => by
  obtain ⟨f, hf, hf'⟩ := hi l.1
  obtain ⟨g, hg, hg'⟩ := hj l.2
  refine ⟨lift f g, Prod.ext ?_ ?_, fun h hh => ?_⟩
  · exact (X.restrict_comp _ _ _).symm.trans ((congrArg (X.restrict · i) (lift_fst f g)).trans hf)
  · exact (Y.restrict_comp _ _ _).symm.trans ((congrArg (Y.restrict · j) (lift_snd f g)).trans hg)
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [lift_fst]
      exact hf' _ ((X.restrict_comp _ _ _).trans (congrArg (·.1) hh))
    · rw [lift_snd]
      exact hg' _ ((Y.restrict_comp _ _ _).trans (congrArg (·.2) hh))

instance : (represented F U).IsMonoidal where
  prop_unit := ⟨𝟙_ S, PUnit.unit, fun _ _ => ⟨toUnit _, rfl, fun _ _ => toUnit_unique _ _⟩⟩
  prop_tensor _ _ := fun ⟨_, _, hi⟩ ⟨_, _, hj⟩ => ⟨_, _, hi.tensor hj⟩

end Tensor

end GradedSystem

end CategoryTheory

end
