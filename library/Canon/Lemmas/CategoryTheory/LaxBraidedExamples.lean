import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Two lax symmetric monoidal functors that are not strong

* `zeroModuleFunctor`: the zero endofunctor of rational vector spaces. Its binary comparison maps
  `0 ⊗ 0 ⟶ 0` are isomorphisms, its unit comparison `ℚ ⟶ 0` is not.
* `nonemptySetFunctor`: the endofunctor of types sending a type to its nonempty subsets, with the
  product of subsets as binary comparison map. Its unit comparison is a bijection, while the
  product map from pairs of subsets of `Bool` to subsets of `Bool × Bool` is not surjective.

They separate the two conditions in the definition of a strong (split) monoidal functor.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

namespace CategoryTheory

/-! ### The zero endofunctor of rational vector spaces -/

/-- The zero endofunctor of `ModuleCat ℚ`: the constant functor at the zero vector space. -/
def zeroModuleFunctor : ModuleCat.{0} ℚ ⥤ ModuleCat.{0} ℚ :=
  (Functor.const _).obj (ModuleCat.of ℚ PUnit)

/-- Every value of the zero endofunctor is a zero object. -/
lemma isZero_zeroModuleFunctor_obj (X : ModuleCat.{0} ℚ) :
    Limits.IsZero (zeroModuleFunctor.obj X) :=
  ModuleCat.isZero_of_subsingleton (ModuleCat.of ℚ PUnit)

/-- The zero endofunctor is lax symmetric monoidal: every comparison map is the zero map. -/
instance zeroModuleFunctor.laxBraided : zeroModuleFunctor.LaxBraided where
  ε := 0
  μ _ _ := 0
  μ_natural_left _ _ := (isZero_zeroModuleFunctor_obj _).eq_of_tgt _ _
  μ_natural_right _ _ := (isZero_zeroModuleFunctor_obj _).eq_of_tgt _ _
  associativity _ _ _ := (isZero_zeroModuleFunctor_obj _).eq_of_tgt _ _
  left_unitality _ := (isZero_zeroModuleFunctor_obj _).eq_of_tgt _ _
  right_unitality _ := (isZero_zeroModuleFunctor_obj _).eq_of_tgt _ _
  braided _ _ := (isZero_zeroModuleFunctor_obj _).eq_of_tgt _ _

/-- Every binary comparison map `0 ⊗ 0 ⟶ 0` of the zero endofunctor is an isomorphism. -/
lemma isIso_μ_zeroModuleFunctor (X Y : ModuleCat.{0} ℚ) : IsIso (μ zeroModuleFunctor X Y) := by
  have hs : Limits.IsZero (zeroModuleFunctor.obj X ⊗ zeroModuleFunctor.obj Y) := by
    have : Subsingleton (zeroModuleFunctor.obj X ⊗ zeroModuleFunctor.obj Y : ModuleCat.{0} ℚ) :=
      inferInstanceAs (Subsingleton (TensorProduct ℚ PUnit PUnit))
    exact ModuleCat.isZero_of_subsingleton _
  exact ⟨⟨0, hs.eq_of_src _ _, (isZero_zeroModuleFunctor_obj _).eq_of_src _ _⟩⟩

/-- The unit comparison map `ℚ ⟶ 0` of the zero endofunctor is not an isomorphism. -/
lemma not_isIso_ε_zeroModuleFunctor : ¬IsIso (ε zeroModuleFunctor) := by
  intro h
  have hz : Limits.IsZero (𝟙_ (ModuleCat.{0} ℚ)) :=
    (isZero_zeroModuleFunctor_obj _).of_iso (asIso (ε zeroModuleFunctor))
  have : Subsingleton (𝟙_ (ModuleCat.{0} ℚ) : ModuleCat.{0} ℚ) :=
    ModuleCat.subsingleton_of_isZero hz
  exact one_ne_zero (Subsingleton.elim (1 : ℚ) 0)

/-- The unit comparison map `ℚ ⟶ 0` of the zero endofunctor is an epimorphism. -/
lemma epi_ε_zeroModuleFunctor : Epi (ε zeroModuleFunctor) :=
  ⟨fun _ _ _ => (isZero_zeroModuleFunctor_obj _).eq_of_src _ _⟩

/-! ### Nonempty subsets -/

/-- The endofunctor of types sending `X` to the type of nonempty subsets of `X` and a map to the
direct image along it. -/
def nonemptySetFunctor : Type ⥤ Type where
  obj X := {s : Set X // s.Nonempty}
  map f := TypeCat.ofHom fun s => ⟨f '' s.1, s.2.image f⟩
  map_id X := ConcreteCategory.hom_ext _ _ fun s => Subtype.ext (by simp)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun s => Subtype.ext (by simp [Set.image_image])

/-- The nonempty-subsets functor is lax symmetric monoidal: the unit comparison picks the whole
one-point type, the binary comparison sends a pair of subsets to their product. -/
instance nonemptySetFunctor.laxBraided : nonemptySetFunctor.LaxBraided where
  ε := TypeCat.ofHom fun _ => ⟨(Set.univ : Set PUnit), ⟨PUnit.unit, trivial⟩⟩
  μ X Y := TypeCat.ofHom fun p => ⟨p.1.1 ×ˢ p.2.1, p.1.2.prod p.2.2⟩
  μ_natural_left {X Y} f X' := ConcreteCategory.hom_ext _ _ fun p => Subtype.ext (by
    obtain ⟨s, t⟩ := p
    change (f '' s.1) ×ˢ t.1 = (fun q : X × X' => (f q.1, q.2)) '' (s.1 ×ˢ t.1)
    ext ⟨a, b⟩
    simp only [Set.mem_prod, Set.mem_image, Prod.mk.injEq, Prod.exists]
    aesop)
  μ_natural_right {X Y} X' f := ConcreteCategory.hom_ext _ _ fun p => Subtype.ext (by
    obtain ⟨t, s⟩ := p
    change t.1 ×ˢ (f '' s.1) = (fun q : X' × X => (q.1, f q.2)) '' (t.1 ×ˢ s.1)
    ext ⟨a, b⟩
    simp only [Set.mem_prod, Set.mem_image, Prod.mk.injEq, Prod.exists]
    aesop)
  associativity X Y Z := ConcreteCategory.hom_ext _ _ fun p => Subtype.ext (by
    obtain ⟨⟨s, t⟩, u⟩ := p
    change (fun q : (X × Y) × Z => (q.1.1, q.1.2, q.2)) '' ((s.1 ×ˢ t.1) ×ˢ u.1) =
      s.1 ×ˢ (t.1 ×ˢ u.1)
    ext ⟨a, b, c⟩
    simp only [Set.mem_prod, Set.mem_image, Prod.mk.injEq, Prod.exists]
    aesop)
  left_unitality X := ConcreteCategory.hom_ext _ _ fun p => Subtype.ext (by
    obtain ⟨x, s⟩ := p
    change s.1 = (fun q : PUnit × X => q.2) '' ((Set.univ : Set PUnit) ×ˢ s.1)
    ext a
    simp)
  right_unitality X := ConcreteCategory.hom_ext _ _ fun p => Subtype.ext (by
    obtain ⟨s, x⟩ := p
    change s.1 = (fun q : X × PUnit => q.1) '' (s.1 ×ˢ (Set.univ : Set PUnit))
    ext a
    simp)
  braided X Y := ConcreteCategory.hom_ext _ _ fun p => Subtype.ext (by
    obtain ⟨s, t⟩ := p
    change (fun q : X × Y => (q.2, q.1)) '' (s.1 ×ˢ t.1) = t.1 ×ˢ s.1
    ext ⟨a, b⟩
    simp only [Set.mem_prod, Set.mem_image, Prod.mk.injEq, Prod.exists]
    aesop)

/-- The binary comparison map of the nonempty-subsets functor is the product of subsets. -/
lemma coe_μ_nonemptySetFunctor (X Y : Type) (s : nonemptySetFunctor.obj X)
    (t : nonemptySetFunctor.obj Y) :
    (μ nonemptySetFunctor X Y (s, t)).1 = s.1 ×ˢ t.1 :=
  rfl

/-- The unit comparison map of the nonempty-subsets functor is a bijection: the one-point type
has a single nonempty subset. -/
lemma isIso_ε_nonemptySetFunctor : IsIso (ε nonemptySetFunctor) := by
  rw [isIso_iff_bijective]
  refine ⟨fun a b _ => Subsingleton.elim (α := PUnit) a b, fun s => ⟨PUnit.unit, Subtype.ext ?_⟩⟩
  change (Set.univ : Set PUnit) = s.1
  obtain ⟨x, hx⟩ := s.2
  ext y
  have hxy : x = y := Subsingleton.elim (α := PUnit) x y
  simpa [← hxy] using hx

/-- The product map from pairs of nonempty subsets of `Bool` to nonempty subsets of
`Bool × Bool` is not an isomorphism: the diagonal is not a product of two subsets. -/
lemma not_isIso_μ_nonemptySetFunctor : ¬IsIso (μ nonemptySetFunctor Bool Bool) := by
  intro h
  obtain ⟨⟨s, t⟩, hst⟩ := ((isIso_iff_bijective _).1 h).2
    (⟨{q : Bool × Bool | q.1 = q.2}, ⟨(true, true), rfl⟩⟩ : nonemptySetFunctor.obj (Bool × Bool))
  have h1 : s.1 ×ˢ t.1 = {q : Bool × Bool | q.1 = q.2} := congrArg Subtype.val hst
  have ht : ((true, true) : Bool × Bool) ∈ s.1 ×ˢ t.1 := by rw [h1]; rfl
  have hf : ((false, false) : Bool × Bool) ∈ s.1 ×ˢ t.1 := by rw [h1]; rfl
  have hm : ((true, false) : Bool × Bool) ∈ s.1 ×ˢ t.1 := ⟨ht.1, hf.2⟩
  rw [h1] at hm
  exact Bool.noConfusion hm

/-- A type with at most one element has at most one nonempty subset. -/
lemma subsingleton_nonemptySetFunctor_obj (X : Type) [Subsingleton X] :
    Subsingleton (nonemptySetFunctor.obj X) := by
  refine ⟨fun s t => Subtype.ext (Set.ext fun x => ?_)⟩
  obtain ⟨y, hy⟩ := s.2
  obtain ⟨z, hz⟩ := t.2
  rw [Subsingleton.elim x y, iff_true_left hy, Subsingleton.elim y z]
  exact hz

/-- On the one-point type the product map of the nonempty-subsets functor is an isomorphism. -/
lemma isIso_μ_nonemptySetFunctor_punit : IsIso (μ nonemptySetFunctor PUnit PUnit) := by
  have h₁ : Subsingleton (nonemptySetFunctor.obj PUnit) := subsingleton_nonemptySetFunctor_obj _
  have h₂ : Subsingleton (nonemptySetFunctor.obj (PUnit × PUnit)) :=
    subsingleton_nonemptySetFunctor_obj _
  rw [isIso_iff_bijective]
  refine ⟨fun a b _ => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _), fun s =>
    ⟨((⟨Set.univ, ⟨PUnit.unit, trivial⟩⟩ : nonemptySetFunctor.obj PUnit),
      (⟨Set.univ, ⟨PUnit.unit, trivial⟩⟩ : nonemptySetFunctor.obj PUnit)), h₂.elim _ _⟩⟩

/-- The product map of the nonempty-subsets functor is injective: a product of nonempty subsets
determines its factors. -/
lemma mono_μ_nonemptySetFunctor (X Y : Type) : Mono (μ nonemptySetFunctor X Y) := by
  rw [mono_iff_injective]
  rintro ⟨s, t⟩ ⟨s', t'⟩ h
  have h₁ : s.1 ×ˢ t.1 = s'.1 ×ˢ t'.1 := congrArg Subtype.val h
  obtain ⟨hs, ht⟩ := (Set.prod_eq_prod_iff_of_nonempty (s.2.prod t.2)).1 h₁
  exact Prod.ext (Subtype.ext hs) (Subtype.ext ht)

end CategoryTheory
