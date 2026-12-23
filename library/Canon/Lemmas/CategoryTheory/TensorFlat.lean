/-
Flatness in an abelian monoidal category with enough projectives: if projective objects and
simple objects are flat, so is every object of finite length.
-/
import Canon.TensorCat.Basic
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Abelian.Refinements
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Flat objects of an abelian monoidal category

Let `P` be an abelian monoidal category whose tensor product is additive and right exact in
each variable, and call an object `p` *flat on the left* when `p ⊗ -` preserves
monomorphisms and *flat on the right* when `- ⊗ p` does. This file proves that flatness
passes along extensions, under the one assumption that makes the first derived functor of the
tensor product balanced: `P` has enough projectives and projective objects are flat.

For a monomorphism `i : X ⟶ Y` with cokernel `π : Y ⟶ Z` and an object `q`, choose a
projective presentation `r ⟶ Q ⟶ q`. In the diagram with rows `- ⊗ r`, `- ⊗ Q`, `- ⊗ q` and
columns `X ⊗ -`, `Y ⊗ -`, `Z ⊗ -`, all rows and columns are right exact, the row of `Q` is
left exact because `Q` is flat on the right, and `Z ⊗ r ⟶ Z ⊗ Q` is a monomorphism when `Z` is
flat on the left. A diagram chase then shows that `X ⊗ q ⟶ Y ⊗ q` is a monomorphism. With
this, `Y` is flat on the left as soon as `X` and `Z` are.

## Main results

* `CategoryTheory.mono_whiskerRight_of_isColimit`,
  `CategoryTheory.mono_whiskerLeft_of_isColimit`: tensoring a short exact sequence whose
  third term is flat with any object keeps its first map a monomorphism.
* `CategoryTheory.preservesMonomorphisms_tensorLeft_of_isColimit`,
  `CategoryTheory.preservesMonomorphisms_tensorRight_of_isColimit`: an extension of flat
  objects is flat.
* `CategoryTheory.preservesMonomorphisms_tensor_of_simple`: if every object has finite length
  and projective objects and simple objects are flat on both sides, every object is flat on
  both sides.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u

namespace CategoryTheory

variable {P : Type u} [Category.{v} P] [Abelian P]

/-- An additive functor that preserves finite colimits sends an exact sequence ending in an
epimorphism to such a sequence. -/
theorem exact_map_of_preservesFiniteColimits (F : P ⥤ P) [F.Additive]
    (hF : PreservesFiniteColimits F) (S : ShortComplex P) (hS : S.Exact) (hg : Epi S.g) :
    (S.map F).Exact ∧ Epi (F.map S.g) := by
  have h : PreservesFiniteColimits F → ∀ S : ShortComplex P, S.Exact ∧ Epi S.g →
      (S.map F).Exact ∧ Epi (F.map S.g) :=
    ((Functor.preservesFiniteColimits_tfae F).out 3 1).1
  exact h hF S ⟨hS, hg⟩

variable [MonoidalCategory P] [MonoidalPreadditive P]

/-- If `Y ⊗ -` preserves finite colimits and `K ⟶ Q ⟶ q` is exact with `Q ⟶ q` an
epimorphism, then a morphism to `Y ⊗ Q` that vanishes in `Y ⊗ q` lifts to `Y ⊗ K` after
precomposition with an epimorphism. -/
theorem exists_refinement_whiskerLeft {Y : P} (hY : PreservesFiniteColimits (tensorLeft Y))
    {K Q q : P} (f : K ⟶ Q) (g : Q ⟶ q) (w : f ≫ g = 0) (hS : (ShortComplex.mk f g w).Exact)
    [Epi g] {A : P} (a : A ⟶ Y ⊗ Q) (ha : a ≫ Y ◁ g = 0) :
    ∃ (A' : P) (π : A' ⟶ A) (_ : Epi π) (z : A' ⟶ Y ⊗ K), π ≫ a = z ≫ Y ◁ f :=
  (exact_map_of_preservesFiniteColimits (tensorLeft Y) hY _ hS
    (inferInstanceAs (Epi g))).1.exact_up_to_refinements a ha

/-- If `- ⊗ Y` preserves finite colimits and `K ⟶ Q ⟶ q` is exact with `Q ⟶ q` an
epimorphism, then a morphism to `Q ⊗ Y` that vanishes in `q ⊗ Y` lifts to `K ⊗ Y` after
precomposition with an epimorphism. -/
theorem exists_refinement_whiskerRight {Y : P} (hY : PreservesFiniteColimits (tensorRight Y))
    {K Q q : P} (f : K ⟶ Q) (g : Q ⟶ q) (w : f ≫ g = 0) (hS : (ShortComplex.mk f g w).Exact)
    [Epi g] {A : P} (a : A ⟶ Q ⊗ Y) (ha : a ≫ g ▷ Y = 0) :
    ∃ (A' : P) (π : A' ⟶ A) (_ : Epi π) (z : A' ⟶ K ⊗ Y), π ≫ a = z ≫ f ▷ Y :=
  (exact_map_of_preservesFiniteColimits (tensorRight Y) hY _ hS
    (inferInstanceAs (Epi g))).1.exact_up_to_refinements a ha

/-- Let the tensor product be right exact in each variable and let `- ⊗ Q` preserve
monomorphisms for projective `Q`. If `i : X ⟶ Y` is a monomorphism with cokernel
`π : Y ⟶ Z` and `Z ⊗ -` preserves monomorphisms, then `i ▷ q : X ⊗ q ⟶ Y ⊗ q` is a
monomorphism for every object `q`. -/
theorem mono_whiskerRight_of_isColimit [EnoughProjectives P]
    (hl : ∀ p : P, PreservesFiniteColimits (tensorLeft p))
    (hr : ∀ p : P, PreservesFiniteColimits (tensorRight p))
    (hproj : ∀ p : P, Projective p → (tensorRight p).PreservesMonomorphisms)
    {X Y Z : P} (i : X ⟶ Y) (π : Y ⟶ Z) (w : i ≫ π = 0) [Mono i]
    (hπ : IsColimit (CokernelCofork.ofπ π w)) [(tensorLeft Z).PreservesMonomorphisms] (q : P) :
    Mono (i ▷ q) := by
  have hS₀ : (ShortComplex.mk (kernel.ι (Projective.π q)) (Projective.π q) (by simp)).Exact :=
    ShortComplex.exact_kernel _
  have hS₁ : (ShortComplex.mk i π w).Exact := ShortComplex.exact_of_g_is_cokernel _ hπ
  have hπe : Epi π := epi_of_isColimit_cofork hπ
  have hQ : Mono (i ▷ Projective.over q) := (hproj _ inferInstance).preserves i
  have hZ : Mono (Z ◁ kernel.ι (Projective.π q)) :=
    Functor.PreservesMonomorphisms.preserves (F := tensorLeft Z) _
  have hXe : Epi (X ◁ Projective.π q) := haveI := hl X; (tensorLeft X).map_epi _
  apply Preadditive.mono_of_cancel_zero
  intro A x hx
  -- lift `x` to `y : A₁ ⟶ X ⊗ Q`; its image in `Y ⊗ Q` comes from `z : A₂ ⟶ Y ⊗ r`
  obtain ⟨A₁, π₁, _, y, hy⟩ := surjective_up_to_refinements_of_epi (X ◁ Projective.π q) x
  obtain ⟨A₂, π₂, _, z, hz⟩ := exists_refinement_whiskerLeft (hl Y) _ _ _ hS₀
    (y ≫ i ▷ Projective.over q) (by
      rw [Category.assoc, ← whisker_exchange, ← Category.assoc, ← hy, Category.assoc, hx,
        comp_zero])
  -- `z` dies in `Z ⊗ r` because `Z ⊗ r ⟶ Z ⊗ Q` is a monomorphism, so it comes from `X ⊗ r`
  have hz' : z ≫ π ▷ kernel (Projective.π q) = 0 := by
    rw [← cancel_mono (Z ◁ kernel.ι (Projective.π q)), Category.assoc, ← whisker_exchange,
      ← Category.assoc, ← hz, Category.assoc, Category.assoc, ← comp_whiskerRight, w,
      MonoidalPreadditive.zero_whiskerRight, comp_zero, comp_zero, zero_comp]
  obtain ⟨A₃, π₃, _, t, ht⟩ := exists_refinement_whiskerRight (hr _) _ _ _ hS₁ z hz'
  -- as `X ⊗ Q ⟶ Y ⊗ Q` is a monomorphism, `y` itself comes from `X ⊗ r`, so `x = 0`
  have h5 : π₃ ≫ π₂ ≫ y = t ≫ X ◁ kernel.ι (Projective.π q) := by
    rw [← cancel_mono (i ▷ Projective.over q), Category.assoc, Category.assoc, hz,
      ← Category.assoc, ht, Category.assoc, Category.assoc, whisker_exchange]
  rw [← cancel_epi π₁, ← cancel_epi π₂, ← cancel_epi π₃, comp_zero, comp_zero, comp_zero, hy,
    ← Category.assoc, ← Category.assoc, Category.assoc π₃, h5, Category.assoc,
    ← whiskerLeft_comp, kernel.condition, MonoidalPreadditive.whiskerLeft_zero, comp_zero]

/-- Let the tensor product be right exact in each variable and let `Q ⊗ -` preserve
monomorphisms for projective `Q`. If `i : X ⟶ Y` is a monomorphism with cokernel
`π : Y ⟶ Z` and `- ⊗ Z` preserves monomorphisms, then `q ◁ i : q ⊗ X ⟶ q ⊗ Y` is a
monomorphism for every object `q`. -/
theorem mono_whiskerLeft_of_isColimit [EnoughProjectives P]
    (hl : ∀ p : P, PreservesFiniteColimits (tensorLeft p))
    (hr : ∀ p : P, PreservesFiniteColimits (tensorRight p))
    (hproj : ∀ p : P, Projective p → (tensorLeft p).PreservesMonomorphisms)
    {X Y Z : P} (i : X ⟶ Y) (π : Y ⟶ Z) (w : i ≫ π = 0) [Mono i]
    (hπ : IsColimit (CokernelCofork.ofπ π w)) [(tensorRight Z).PreservesMonomorphisms] (q : P) :
    Mono (q ◁ i) := by
  have hS₀ : (ShortComplex.mk (kernel.ι (Projective.π q)) (Projective.π q) (by simp)).Exact :=
    ShortComplex.exact_kernel _
  have hS₁ : (ShortComplex.mk i π w).Exact := ShortComplex.exact_of_g_is_cokernel _ hπ
  have hπe : Epi π := epi_of_isColimit_cofork hπ
  have hQ : Mono (Projective.over q ◁ i) := (hproj _ inferInstance).preserves i
  have hZ : Mono (kernel.ι (Projective.π q) ▷ Z) :=
    Functor.PreservesMonomorphisms.preserves (F := tensorRight Z) _
  have hXe : Epi (Projective.π q ▷ X) := haveI := hr X; (tensorRight X).map_epi _
  apply Preadditive.mono_of_cancel_zero
  intro A x hx
  obtain ⟨A₁, π₁, _, y, hy⟩ := surjective_up_to_refinements_of_epi (Projective.π q ▷ X) x
  obtain ⟨A₂, π₂, _, z, hz⟩ := exists_refinement_whiskerRight (hr Y) _ _ _ hS₀
    (y ≫ Projective.over q ◁ i) (by
      rw [Category.assoc, whisker_exchange, ← Category.assoc, ← hy, Category.assoc, hx,
        comp_zero])
  have hz' : z ≫ kernel (Projective.π q) ◁ π = 0 := by
    rw [← cancel_mono (kernel.ι (Projective.π q) ▷ Z), Category.assoc, whisker_exchange,
      ← Category.assoc, ← hz, Category.assoc, Category.assoc, ← whiskerLeft_comp, w,
      MonoidalPreadditive.whiskerLeft_zero, comp_zero, comp_zero, zero_comp]
  obtain ⟨A₃, π₃, _, t, ht⟩ := exists_refinement_whiskerLeft (hl _) _ _ _ hS₁ z hz'
  have h5 : π₃ ≫ π₂ ≫ y = t ≫ kernel.ι (Projective.π q) ▷ X := by
    rw [← cancel_mono (Projective.over q ◁ i), Category.assoc, Category.assoc, hz,
      ← Category.assoc, ht, Category.assoc, Category.assoc, ← whisker_exchange]
  rw [← cancel_epi π₁, ← cancel_epi π₂, ← cancel_epi π₃, comp_zero, comp_zero, comp_zero, hy,
    ← Category.assoc, ← Category.assoc, Category.assoc π₃, h5, Category.assoc,
    ← comp_whiskerRight, kernel.condition, MonoidalPreadditive.zero_whiskerRight, comp_zero]

/-- Let `- ⊗ q` preserve finite colimits for every `q`, and let `π : Y ⟶ Z` be a cokernel of
`i : X ⟶ Y` such that `i ▷ q` is a monomorphism for every `q`. If `X ⊗ -` and `Z ⊗ -`
preserve monomorphisms, so does `Y ⊗ -`. -/
theorem preservesMonomorphisms_tensorLeft_of_isColimit
    (hr : ∀ p : P, PreservesFiniteColimits (tensorRight p))
    {X Y Z : P} (i : X ⟶ Y) (π : Y ⟶ Z) (w : i ≫ π = 0)
    (hπ : IsColimit (CokernelCofork.ofπ π w)) (hi : ∀ q : P, Mono (i ▷ q))
    [(tensorLeft X).PreservesMonomorphisms] [(tensorLeft Z).PreservesMonomorphisms] :
    (tensorLeft Y).PreservesMonomorphisms := by
  refine ⟨fun {q' q} m _ => ?_⟩
  have hS₁ : (ShortComplex.mk i π w).Exact := ShortComplex.exact_of_g_is_cokernel _ hπ
  have hπe : Epi π := epi_of_isColimit_cofork hπ
  have hX : Mono (X ◁ m) := Functor.PreservesMonomorphisms.preserves (F := tensorLeft X) m
  have hZ : Mono (Z ◁ m) := Functor.PreservesMonomorphisms.preserves (F := tensorLeft Z) m
  have := hi q
  change Mono (Y ◁ m)
  apply Preadditive.mono_of_cancel_zero
  intro A x hx
  have hx' : x ≫ π ▷ q' = 0 := by
    rw [← cancel_mono (Z ◁ m), Category.assoc, ← whisker_exchange, ← Category.assoc, hx,
      zero_comp, zero_comp]
  obtain ⟨A₁, π₁, _, u, hu⟩ := exists_refinement_whiskerRight (hr q') _ _ _ hS₁ x hx'
  have hu' : u = 0 := by
    rw [← cancel_mono (X ◁ m), ← cancel_mono (i ▷ q), Category.assoc, whisker_exchange,
      ← Category.assoc, ← hu, Category.assoc, hx, comp_zero, zero_comp, zero_comp]
  rw [← cancel_epi π₁, hu, hu', zero_comp, comp_zero]

/-- Let `q ⊗ -` preserve finite colimits for every `q`, and let `π : Y ⟶ Z` be a cokernel of
`i : X ⟶ Y` such that `q ◁ i` is a monomorphism for every `q`. If `- ⊗ X` and `- ⊗ Z`
preserve monomorphisms, so does `- ⊗ Y`. -/
theorem preservesMonomorphisms_tensorRight_of_isColimit
    (hl : ∀ p : P, PreservesFiniteColimits (tensorLeft p))
    {X Y Z : P} (i : X ⟶ Y) (π : Y ⟶ Z) (w : i ≫ π = 0)
    (hπ : IsColimit (CokernelCofork.ofπ π w)) (hi : ∀ q : P, Mono (q ◁ i))
    [(tensorRight X).PreservesMonomorphisms] [(tensorRight Z).PreservesMonomorphisms] :
    (tensorRight Y).PreservesMonomorphisms := by
  refine ⟨fun {q' q} m _ => ?_⟩
  have hS₁ : (ShortComplex.mk i π w).Exact := ShortComplex.exact_of_g_is_cokernel _ hπ
  have hπe : Epi π := epi_of_isColimit_cofork hπ
  have hX : Mono (m ▷ X) := Functor.PreservesMonomorphisms.preserves (F := tensorRight X) m
  have hZ : Mono (m ▷ Z) := Functor.PreservesMonomorphisms.preserves (F := tensorRight Z) m
  have := hi q
  change Mono (m ▷ Y)
  apply Preadditive.mono_of_cancel_zero
  intro A x hx
  have hx' : x ≫ q' ◁ π = 0 := by
    rw [← cancel_mono (m ▷ Z), Category.assoc, whisker_exchange, ← Category.assoc, hx,
      zero_comp, zero_comp]
  obtain ⟨A₁, π₁, _, u, hu⟩ := exists_refinement_whiskerLeft (hl q') _ _ _ hS₁ x hx'
  have hu' : u = 0 := by
    rw [← cancel_mono (m ▷ X), ← cancel_mono (q ◁ i), Category.assoc, ← whisker_exchange,
      ← Category.assoc, ← hu, Category.assoc, hx, comp_zero, zero_comp, zero_comp]
  rw [← cancel_epi π₁, hu, hu', zero_comp, comp_zero]

/-- Tensoring on the left with a zero object preserves monomorphisms. -/
theorem preservesMonomorphisms_tensorLeft_of_isZero {X : P} (h : IsZero X) :
    (tensorLeft X).PreservesMonomorphisms := by
  refine ⟨fun {q' q} m _ => IsZero.mono ?_ _⟩
  change IsZero (X ⊗ q')
  rw [IsZero.iff_id_eq_zero, ← id_whiskerRight, h.eq_of_src (𝟙 X) 0,
    MonoidalPreadditive.zero_whiskerRight]

/-- Tensoring on the right with a zero object preserves monomorphisms. -/
theorem preservesMonomorphisms_tensorRight_of_isZero {X : P} (h : IsZero X) :
    (tensorRight X).PreservesMonomorphisms := by
  refine ⟨fun {q' q} m _ => IsZero.mono ?_ _⟩
  change IsZero (q' ⊗ X)
  rw [IsZero.iff_id_eq_zero, ← whiskerLeft_id, h.eq_of_src (𝟙 X) 0,
    MonoidalPreadditive.whiskerLeft_zero]

/-- In an abelian monoidal category with enough projectives whose tensor product is additive
and right exact in each variable and whose objects have finite length, if tensoring on either
side with a projective object and with a simple object preserves monomorphisms, then
tensoring on either side with any object preserves monomorphisms. -/
theorem preservesMonomorphisms_tensor_of_simple [EnoughProjectives P]
    (hlen : ∀ p : P, TensorCat.HasFiniteLength p)
    (hl : ∀ p : P, PreservesFiniteColimits (tensorLeft p))
    (hr : ∀ p : P, PreservesFiniteColimits (tensorRight p))
    (hproj : ∀ p : P, Projective p →
      (tensorLeft p).PreservesMonomorphisms ∧ (tensorRight p).PreservesMonomorphisms)
    (hsimple : ∀ p : P, Simple p →
      (tensorLeft p).PreservesMonomorphisms ∧ (tensorRight p).PreservesMonomorphisms) (p : P) :
    (tensorLeft p).PreservesMonomorphisms ∧ (tensorRight p).PreservesMonomorphisms := by
  induction hlen p with
  | zero X h =>
    exact ⟨preservesMonomorphisms_tensorLeft_of_isZero h,
      preservesMonomorphisms_tensorRight_of_isZero h⟩
  | step i π w hi hπ hX hZ ih =>
    obtain ⟨hπ⟩ := hπ
    obtain ⟨hXl, hXr⟩ := ih
    obtain ⟨hZl, hZr⟩ := hsimple _ hZ
    exact ⟨preservesMonomorphisms_tensorLeft_of_isColimit hr i π w hπ
        (mono_whiskerRight_of_isColimit hl hr (fun p hp => (hproj p hp).2) i π w hπ),
      preservesMonomorphisms_tensorRight_of_isColimit hl i π w hπ
        (mono_whiskerLeft_of_isColimit hl hr (fun p hp => (hproj p hp).1) i π w hπ)⟩

end CategoryTheory
