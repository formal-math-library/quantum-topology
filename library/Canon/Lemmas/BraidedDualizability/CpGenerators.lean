/-
Recognising generators and equivalences through compact projective objects.
-/
import Canon.Lemmas.CategoryTheory.Presentable.AdjointFunctor
import Canon.Lemmas.PrTensor.InternalHomAction

/-!
# Compact projective generators: recognition

* `BraidedDualizability.colimitsClosure_eq_top_of_detection`: in a cocomplete linear category a
  small family of compact projective objects whose Hom functors jointly detect isomorphisms
  generates everything under colimits.
* `BraidedDualizability.isEquivalence_of_generators`: a cocontinuous linear functor that sends
  compact projective generators to compact projective generators and is bijective on the
  morphisms between them is an equivalence.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 2.
-/

universe u

namespace BraidedDualizability

open CategoryTheory CategoryTheory.Limits Opposite PrTensor PrTensorLemmas

variable (k : Type u) [Field k]
variable {A : Type (u + 1)} [Category.{u} A]
variable {B : Type (u + 1)} [Category.{u} B]

/-- A morphism is invertible when composition with it is bijective on the morphisms out of a
family generating the category under colimits. -/
theorem isIso_of_bijective_comp {ι : Type u} (G : ι → A)
    (hgen : (ObjectProperty.ofObj G).colimitsClosure (fun J : Cat.{u, u} => (J : Type u)) = ⊤)
    {X Y : A} (f : X ⟶ Y) (h : ∀ i, Function.Bijective fun g : G i ⟶ X => g ≫ f) : IsIso f := by
  have hsg := isStrongGenerator_of_colimitsClosure_eq_top _ hgen
  have : Mono f := ⟨fun {Z} a b hab => hsg.1 a b <| by
    rintro _ ⟨i⟩ x
    exact (h i).1 (by simp only [Category.assoc, hab])⟩
  refine (ObjectProperty.isStrongGenerator_iff.1 hsg).2 f fun {Z} hZ g => ?_
  obtain ⟨i⟩ := hZ
  exact (h i).2 g

/-- In a cocomplete linear category, a small family of compact projective objects whose Hom
functors jointly detect isomorphisms generates the category under colimits: the coreflection
into what it generates is an isomorphism. -/
theorem colimitsClosure_eq_top_of_detection [Preadditive A] [Linear k A]
    [HasColimitsOfSize.{u, u} A] {ι : Type u} (G : ι → A)
    (hG : ∀ i, IsCompactProjective k (G i))
    (hdet : ∀ {X Y : A} (f : X ⟶ Y), (∀ i, Function.Bijective fun g : G i ⟶ X => g ≫ f) →
      IsIso f) :
    (ObjectProperty.ofObj G).colimitsClosure (fun J : Cat.{u, u} => (J : Type u)) = ⊤ := by
  let P := (ObjectProperty.ofObj G).colimitsClosure (fun J : Cat.{u, u} => (J : Type u))
  have := isLocallyPresentable_colimitsClosure k G hG
  have := preservesColimits_colimitsClosure_ι G
  have : P.ι.IsLeftAdjoint := P.ι.isLeftAdjoint_of_isLocallyPresentable
  let adj := Adjunction.ofIsLeftAdjoint P.ι
  refine top_unique fun X _ => ?_
  have : IsIso (adj.counit.app X) := hdet _ fun i => by
    let g : P.FullSubcategory :=
      ⟨G i, ObjectProperty.colimitsClosure.of_mem _ (ObjectProperty.ofObj_apply _ i)⟩
    let Y : P.FullSubcategory := P.ι.rightAdjoint.obj X
    have hb : Function.Bijective fun f : g ⟶ Y => P.ι.map f ≫ adj.counit.app X :=
      (funext fun f => adj.homEquiv_counit g X f : ⇑(adj.homEquiv g X).symm =
        fun f : g ⟶ Y => P.ι.map f ≫ adj.counit.app X) ▸ (adj.homEquiv g X).symm.bijective
    refine ⟨fun a b hab => ?_, fun b => ?_⟩
    · exact congrArg InducedCategory.Hom.hom
        (hb.1 (a₁ := ObjectProperty.homMk a) (a₂ := ObjectProperty.homMk b) hab)
    · obtain ⟨a, ha⟩ := hb.2 b
      exact ⟨a.hom, ha⟩
  exact ObjectProperty.prop_of_iso P (asIso (adj.counit.app X)) (P.ι.rightAdjoint.obj X).2

variable [Preadditive A] [Linear k A] [Preadditive B] [Linear k B]

/-- A cocontinuous linear functor that sends a family of compact projective generators to a
family of compact projective generators, bijectively on the morphisms between them, is an
equivalence. -/
theorem isEquivalence_of_generators [IsLocallyPresentable.{u} A] [HasColimitsOfSize.{u, u} B]
    (F : A ⥤ B) (hF : IsCocontinuousLinear k F) {ι : Type u} (G : ι → A)
    (hgen : (ObjectProperty.ofObj G).colimitsClosure (fun J : Cat.{u, u} => (J : Type u)) = ⊤)
    (hG : ∀ i, IsCompactProjective k (G i))
    (hFG : ∀ i, IsCompactProjective k (F.obj (G i)))
    (hFgen : (ObjectProperty.ofObj fun i => F.obj (G i)).colimitsClosure
      (fun J : Cat.{u, u} => (J : Type u)) = ⊤)
    (hbij : ∀ i j, Function.Bijective (F.map : (G i ⟶ G j) → _)) : F.IsEquivalence := by
  obtain ⟨ha, hl, hp⟩ := hF
  have := hasColimits_of_isLocallyPresentable (A := A) inferInstance
  have : F.IsLeftAdjoint := F.isLeftAdjoint_of_isLocallyPresentable
  let R := F.rightAdjoint
  let adj : F ⊣ R := Adjunction.ofIsLeftAdjoint F
  have : R.Additive := adj.right_adjoint_additive
  have : R.Linear k := ⟨fun {x y} f r => (adj.homEquiv _ _).symm.injective
    (by simp [Adjunction.homEquiv_counit])⟩
  have : PreservesColimitsOfSize.{u, u} R :=
    preservesColimits_of_comp_linearCoyoneda k R G hG hgen fun i => by
      obtain ⟨e⟩ := nonempty_linearCoyoneda_adjunction k adj (G i)
      have : PreservesColimitsOfSize.{u, u} ((linearCoyoneda k B).obj (op (F.obj (G i)))) := hFG i
      exact preservesColimits_of_natIso e
  have hη : ∀ j, IsIso (adj.unit.app (G j)) := fun j =>
    isIso_of_bijective_comp G hgen _ fun i =>
      (funext fun g => (adj.homEquiv_unit _ _ _).trans (adj.unit.naturality g).symm :
        ⇑(adj.homEquiv (G i) (F.obj (G j))) ∘ F.map = fun g => g ≫ adj.unit.app (G j)) ▸
        (adj.homEquiv (G i) (F.obj (G j))).bijective.comp (hbij i j)
  have hη' : ∀ a, IsIso (adj.unit.app a) := fun a =>
    isIso_app_of_colimitsClosure adj.unit (fun b hb => by obtain ⟨i⟩ := hb; exact hη i)
      (by rw [hgen]; trivial :
        (ObjectProperty.ofObj G).colimitsClosure (fun J : Cat.{u, u} => (J : Type u)) a)
  have hε' : ∀ b, IsIso (adj.counit.app b) := fun b =>
    isIso_app_of_colimitsClosure adj.counit (fun c hc => by
      obtain ⟨i⟩ := hc
      have := hη i
      exact IsIso.of_isIso_fac_left (adj.left_triangle_components (G i)))
      (by rw [hFgen]; trivial : (ObjectProperty.ofObj fun i => F.obj (G i)).colimitsClosure
        (fun J : Cat.{u, u} => (J : Type u)) b)
  have : IsIso adj.unit := NatIso.isIso_of_isIso_app _
  have : IsIso adj.counit := NatIso.isIso_of_isIso_app _
  exact adj.toEquivalence.isEquivalence_functor

end BraidedDualizability
