/-
Comparisons of two actions determined at the objects acted on a distinguished one.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.ActedObjects

/-!
# Comparisons of two actions from a distinguished object

Let a monoidal action be carried by a functor to attachments, naturally.  If the objects acted on
one object generate, then the functor carries products, the unit and loops of the two to each other
everywhere as soon as it does so at that object and the products of the attachments are coherent
there.

* `FactorizationHomology.Bridge.actedComparison_tensor`
* `FactorizationHomology.Bridge.actedComparison_unit`
* `FactorizationHomology.Bridge.actedComparison_loop`
-/

open CategoryTheory Limits MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace FactorizationHomology.Bridge

universe v u uE vE' uE'

attribute [local instance] endofunctorMonoidalCategory

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] {E : Type uE} [Category.{v} E]
  [HasCoequalizers E] {act : A ⥤ E ⥤ E} [act.Monoidal] {O : E} {G : E ⥤ A}
  [G.ReflectsIsomorphisms] [PreservesColimitsOfShape WalkingParallelPair G]
  [∀ a : A, PreservesColimitsOfShape WalkingParallelPair (act.obj a)]
  (adj : act.flip.obj O ⊣ G) {E' : Type uE'} [Category.{vE'} E'] {T : A ⥤ E' ⥤ E'} (F : E ⥤ E')
  [PreservesColimitsOfShape WalkingParallelPair F]
  (χ : ∀ (P : E) (a : A), F.obj ((act.obj a).obj P) ≅ (T.obj a).obj (F.obj P))
  (hχ : ∀ {P P' : E} (g : P ⟶ P') (a : A),
    F.map ((act.obj a).map g) ≫ (χ P' a).hom = (χ P a).hom ≫ (T.obj a).map (F.map g))
  (hχ' : ∀ {a a' : A} (h : a ⟶ a'),
    F.map ((act.map h).app O) ≫ (χ O a').hom = (χ O a).hom ≫ (T.map h).app (F.obj O))
  (s : ∀ (X : E') (a b : A), (T.obj b).obj ((T.obj a).obj X) ≅ (T.obj (a ⊗ b)).obj X)
  (hs : ∀ {X Y : E'} (g : X ⟶ Y) (a b : A),
    (T.obj b).map ((T.obj a).map g) ≫ (s Y a b).hom = (s X a b).hom ≫ (T.obj (a ⊗ b)).map g)
  (h₀ : ∀ a b : A, F.map ((μ act a b).app O) ≫ (χ O (a ⊗ b)).hom =
    (χ ((act.obj a).obj O) b).hom ≫ (T.obj b).map (χ O a).hom ≫ (s (F.obj O) a b).hom)

include adj hχ hχ' hs h₀ in
/-- Products are carried to products everywhere, from the object and the coherence there. -/
theorem actedComparison_tensor
    (hpent : ∀ c a b : A, (T.obj b).map (s (F.obj O) c a).hom ≫ (s (F.obj O) (c ⊗ a) b).hom ≫
        (T.map (α_ c a b).hom).app (F.obj O) =
      (s ((T.obj c).obj (F.obj O)) a b).hom ≫ (s (F.obj O) c (a ⊗ b)).hom)
    (P : E) (a b : A) :
    F.map ((μ act a b).app P) ≫ (χ P (a ⊗ b)).hom =
      (χ ((act.obj a).obj P) b).hom ≫ (T.obj b).map (χ P a).hom ≫ (s (F.obj P) a b).hom := by
  let η : (act.obj a ⋙ act.obj b) ⋙ F ⟶ F ⋙ T.obj (a ⊗ b) :=
    { app := fun P => F.map ((μ act a b).app P) ≫ (χ P (a ⊗ b)).hom
      naturality := fun P Q g => by
        simp only [Functor.comp_map, Category.assoc]
        rw [← Functor.map_comp_assoc, μ_naturality, Functor.map_comp_assoc, hχ] }
  let θ : (act.obj a ⋙ act.obj b) ⋙ F ⟶ F ⋙ T.obj (a ⊗ b) :=
    { app := fun P =>
        (χ ((act.obj a).obj P) b).hom ≫ (T.obj b).map (χ P a).hom ≫ (s (F.obj P) a b).hom
      naturality := fun P Q g => by
        simp only [Functor.comp_map, Category.assoc]
        rw [reassoc_of% (hχ ((act.obj a).map g) b), ← Functor.map_comp_assoc, hχ,
          Functor.map_comp_assoc, hs] }
  suffices h : η = θ from congr_app h P
  refine natTrans_ext_act adj fun c => ?_
  change F.map _ ≫ _ = _ ≫ _ ≫ _
  rw [← cancel_mono ((T.obj (a ⊗ b)).map (χ O c).hom ≫ (s (F.obj O) c (a ⊗ b)).hom)]
  simp only [Category.assoc]
  rw [← reassoc_of% (hs (χ O c).hom a b), ← hpent, ← h₀, ← Functor.map_comp_assoc,
    ← associativity_app, Functor.map_comp_assoc, Functor.map_comp_assoc, hχ',
    reassoc_of% (h₀ (c ⊗ a) b), reassoc_of% (hχ ((μ act c a).app O) b)]
  simp only [← Functor.map_comp_assoc]
  rw [h₀ c a]
  rfl

include adj hχ hχ' h₀ in
/-- No disc is carried to no disc everywhere, from the object and the coherence there. -/
theorem actedComparison_unit (u : ∀ X : E', (T.obj (𝟙_ A)).obj X ⟶ X)
    (hu : ∀ {X Y : E'} (g : X ⟶ Y), (T.obj (𝟙_ A)).map g ≫ u Y = u X ≫ g)
    (htri : ∀ c : A, (s (F.obj O) c (𝟙_ A)).hom ≫ (T.map (ρ_ c).hom).app (F.obj O) =
      u ((T.obj c).obj (F.obj O))) (P : E) :
    F.map ((η act).app P) = (χ P (𝟙_ A)).hom ≫ u (F.obj P) := by
  let ν : act.obj (𝟙_ A) ⋙ F ⟶ F :=
    { app := fun P => F.map ((η act).app P)
      naturality := fun P Q g => by
        simp only [Functor.comp_map]
        rw [← Functor.map_comp, ← Functor.map_comp]
        exact congrArg F.map ((η act).naturality g) }
  let θ : act.obj (𝟙_ A) ⋙ F ⟶ F :=
    { app := fun P => (χ P (𝟙_ A)).hom ≫ u (F.obj P)
      naturality := fun P Q g => by
        simp only [Functor.comp_map, Category.assoc]
        rw [reassoc_of% (hχ g (𝟙_ A)), hu] }
  suffices h : ν = θ from congr_app h P
  refine natTrans_ext_act adj fun c => ?_
  change F.map _ = _ ≫ _
  rw [← cancel_mono (χ O c).hom, η_app_obj, Functor.map_comp, Category.assoc, hχ',
    reassoc_of% (h₀ c (𝟙_ A)), htri, Category.assoc, ← hu]

omit [MonoidalCategory A] [act.Monoidal] in
include adj hχ in
/-- A loop is carried to a loop everywhere, from the objects acted on the object. -/
theorem actedComparison_loop (a : A) (l : act.obj a ⟶ act.obj a)
    (l' : ∀ X : E', (T.obj a).obj X ⟶ (T.obj a).obj X)
    (hl' : ∀ {X Y : E'} (g : X ⟶ Y), (T.obj a).map g ≫ l' Y = l' X ≫ (T.obj a).map g)
    (hl₀ : ∀ c : A, F.map (l.app ((act.obj c).obj O)) ≫
        (χ ((act.obj c).obj O) a).hom ≫ (T.obj a).map (χ O c).hom =
      ((χ ((act.obj c).obj O) a).hom ≫ (T.obj a).map (χ O c).hom) ≫
        l' ((T.obj c).obj (F.obj O))) (P : E) :
    F.map (l.app P) ≫ (χ P a).hom = (χ P a).hom ≫ l' (F.obj P) := by
  let ν : act.obj a ⋙ F ⟶ F ⋙ T.obj a :=
    { app := fun P => F.map (l.app P) ≫ (χ P a).hom
      naturality := fun P Q g => by
        simp only [Functor.comp_map, Category.assoc]
        rw [← Functor.map_comp_assoc, l.naturality, Functor.map_comp_assoc, hχ] }
  let θ : act.obj a ⋙ F ⟶ F ⋙ T.obj a :=
    { app := fun P => (χ P a).hom ≫ l' (F.obj P)
      naturality := fun P Q g => by
        simp only [Functor.comp_map, Category.assoc]
        rw [reassoc_of% (hχ g a), hl'] }
  suffices h : ν = θ from congr_app h P
  refine natTrans_ext_act adj fun c => ?_
  change F.map _ ≫ _ = _ ≫ _
  rw [← cancel_mono ((T.obj a).map (χ O c).hom), Category.assoc, hl₀, Category.assoc,
    Category.assoc, hl']

end FactorizationHomology.Bridge

end
