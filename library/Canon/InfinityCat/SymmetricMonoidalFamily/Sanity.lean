import Canon.InfinityCat.SymmetricMonoidalFamily
import Canon.InfinityCat.SymmetricMonoidal.Sanity
import Canon.Lemmas.InfinityCat.FamilyFibres
import Canon.Lemmas.InfinityCat.NerveFibration

/-!
# Tests for coCartesian families of symmetric monoidal infinity-categories

* The fibre of a family over a vertex is the base change of the family along the slice there.
* A family over the point is the same as a symmetric monoidal infinity-category.
* The product of a symmetric monoidal infinity-category with any simplicial set is a constant
  family, and a base change of a family along a map of parameters is a family.
* A functor of pointed finite sets depending on a parameter gives a family exactly when it
  satisfies Segal's condition for every value of the parameter; a homomorphism of commutative
  monoids gives a family over the 1-simplex with these two monoids as fibres.
* For a family, the underlying infinity-categories form a coCartesian fibration over the
  parameters, and the fibres are symmetric monoidal infinity-categories.
* Non-examples: a coCartesian fibration over the point that fails the Segal condition, one over
  the 1-simplex only one of whose two fibres is symmetric monoidal, and a map all of whose
  fibres are symmetric monoidal that is not a coCartesian fibration.
-/

namespace InfinityCat

namespace SymmetricMonoidalFamilySanity

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

variable {X S S' : SSet.{u}}

/-- The fibre of `q` over `s` is the base change of `q` along the slice at `s`, so that any base
change along the slice tells whether the fibre is symmetric monoidal. -/
theorem isSymmetricMonoidal_familyFibreProj_iff {q : X ⟶ S ⊗ NFin.{u}} (s : S _⦋0⦌)
    {C : SSet.{u}} {t : C ⟶ X} {p : C ⟶ NFin.{u}}
    (sq : IsPullback t p q (lift (const s) (𝟙 NFin.{u}))) :
    IsSymmetricMonoidal (familyFibreProj q s) ↔ IsSymmetricMonoidal p :=
  isSymmetricMonoidal_of_isPullback_iff (isPullback_fibre_slice q s) sq

/-- A family over the point is a symmetric monoidal infinity-category. -/
theorem isCoCartesianFamily_point_iff (p : X ⟶ NFin.{u}) :
    IsCoCartesianFamily (lift (const (stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{u}) _⦋0⦌)) p) ↔
      IsSymmetricMonoidal p := by
  set d : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have hpt : ∀ {K : SSet.{u}} (a b : K ⟶ Δ[0]), a = b :=
    fun a b => SSet.stdSimplex.isTerminalObj₀.hom_ext a b
  have : IsIso (lift (const d) (𝟙 NFin.{u})) := ⟨snd _ _, lift_snd _ _,
    CartesianMonoidalCategory.hom_ext _ _ (hpt _ _) (by simp)⟩
  have sq : IsPullback (𝟙 X) p (lift (const d) p) (lift (const d) (𝟙 NFin.{u})) :=
    IsPullback.of_horiz_isIso ⟨by
      refine CartesianMonoidalCategory.hom_ext _ _ (hpt _ _) ?_
      simp⟩
  have key : ∀ s, IsSymmetricMonoidal (familyFibreProj (lift (const d) p) s) ↔
      IsSymmetricMonoidal p := fun s => by
    obtain rfl : s = d := stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
    exact isSymmetricMonoidal_familyFibreProj_iff d sq
  refine ⟨fun h => (key d).1 (h.2 d), fun h => ⟨?_, fun s => (key s).2 h⟩⟩
  refine IsCoCartesianFibration.of_isPullback
    (t := 𝟙 X) (g := snd Δ[0] NFin.{u}) ?_ h.isCoCartesianFibration
  have : IsIso (snd Δ[0] NFin.{u}) := ⟨lift (const d) (𝟙 _),
    CartesianMonoidalCategory.hom_ext _ _ (hpt _ _) (by simp), lift_snd _ _⟩
  exact IsPullback.of_horiz_isIso ⟨by simp⟩

/-- The product with a symmetric monoidal infinity-category is a constant family. -/
theorem isCoCartesianFamily_whiskerLeft (S : SSet.{u}) {C : SSet.{u}} (p : C ⟶ NFin.{u})
    (h : IsSymmetricMonoidal p) : IsCoCartesianFamily (S ◁ p) := by
  refine ⟨IsCoCartesianFibration.of_isPullback (isPullback_snd_whiskerLeft S p)
    h.isCoCartesianFibration, fun s => ?_⟩
  have sq := (isPullback_fibre_slice (S ◁ p) s).paste_horiz (isPullback_snd_whiskerLeft S p)
  rw [lift_snd] at sq
  exact h.of_isPullback sq

/-- The identity is the constant family at the trivial symmetric monoidal infinity-category. -/
theorem isCoCartesianFamily_id (S : SSet.{u}) : IsCoCartesianFamily (𝟙 (S ⊗ NFin.{u})) := by
  rw [← whiskerLeft_id]
  exact isCoCartesianFamily_whiskerLeft S _ SymmetricMonoidalSanity.isSymmetricMonoidal_id

/-- A base change of a family along a map of parameters is a family. -/
theorem isCoCartesianFamily_of_isPullback {X' : SSet.{u}} {q : X ⟶ S ⊗ NFin.{u}}
    {q' : X' ⟶ S' ⊗ NFin.{u}} {t : X' ⟶ X} (φ : S' ⟶ S)
    (sq : IsPullback t q' q (φ ▷ NFin.{u})) (h : IsCoCartesianFamily q) :
    IsCoCartesianFamily q' := by
  refine ⟨IsCoCartesianFibration.of_isPullback sq h.1, fun s => ?_⟩
  have sq' := (isPullback_fibre_slice q' s).paste_horiz sq
  rw [lift_whiskerRight, const_comp] at sq'
  exact (isSymmetricMonoidal_familyFibreProj_iff _ sq').1 (h.2 (φ.app _ s))

/-- The underlying infinity-categories of a family form a coCartesian fibration over the
parameters. -/
theorem isCoCartesianFibration_underlying {U : SSet.{u}} {t : U ⟶ X} {π : U ⟶ S}
    {q : X ⟶ S ⊗ NFin.{u}} (h : IsCoCartesianFamily q)
    (sq : IsPullback t π q (lift (𝟙 S) (const (NFin.pt 1)))) : IsCoCartesianFibration π :=
  IsCoCartesianFibration.of_isPullback sq h.1

/-! ### Families of functors of pointed finite sets -/

/-- The map to the product of the nerves given by a functor on a product with pointed finite
sets. -/
abbrev elementsFamily {J : Type u} [Category.{0} J] (F : J × FinPtd.{u} ⥤ Type u) :
    nerve F.Elements ⟶ nerve J ⊗ NFin.{u} :=
  nerveMap (CategoryOfElements.π F) ≫ lift (nerveMap (CategoryTheory.Prod.fst J FinPtd.{u}))
    (nerveMap (CategoryTheory.Prod.snd J FinPtd.{u}))

/-- It is always a coCartesian fibration. -/
theorem isCoCartesianFibration_elementsFamily {J : Type u} [Category.{0} J]
    (F : J × FinPtd.{u} ⥤ Type u) : IsCoCartesianFibration (elementsFamily F) := by
  obtain ⟨g, h₁, h₂⟩ := (isIso_nerveMap_pairing J FinPtd.{u}).out
  refine IsCoCartesianFibration.of_isPullback (t := 𝟙 _) (g := g)
    (@IsPullback.of_horiz_isIso _ _ _ _ _ _ _ _ _ _ inferInstance ⟨⟨_, h₂, h₁⟩⟩ ⟨?_⟩)
    (isCoCartesianFibration_nerveMap_π F)
  exact (Category.id_comp _).trans (((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) h₁).trans (Category.comp_id _))).symm)

/-- It is a family exactly when Segal's condition holds for every value of the parameter. -/
theorem isCoCartesianFamily_elementsFamily_iff {J : Type u} [Category.{0} J]
    (F : J × FinPtd.{u} ⥤ Type u) :
    IsCoCartesianFamily (elementsFamily F) ↔
      ∀ (j : J) (n : ℕ), Function.Bijective
        fun (a : F.obj (j, FinPtd.of n)) (i : Fin n) =>
          (Functor.prod' ((Functor.const FinPtd.{u}).obj j) (𝟭 _) ⋙ F).map (FinPtd.rho n i) a := by
  have key : ∀ j : J,
      IsSymmetricMonoidal (familyFibreProj (elementsFamily F) (nerveEquiv.symm j)) ↔
        ∀ n : ℕ, Function.Bijective fun (a : F.obj (j, FinPtd.of n)) (i : Fin n) =>
          (Functor.prod' ((Functor.const FinPtd.{u}).obj j) (𝟭 _) ⋙ F).map (FinPtd.rho n i) a :=
    fun j => (isSymmetricMonoidal_familyFibreProj_iff _ (isPullback_elements_slice F j)).trans
      (SymmetricMonoidalSanity.isSymmetricMonoidal_nerveMap_π_iff _)
  refine ⟨fun h j => (key j).1 (h.2 _),
    fun h => ⟨isCoCartesianFibration_elementsFamily F, fun s => ?_⟩⟩
  obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective s
  exact (key j).2 (h j)

/-- The functor on `Fin 2 × FinPtd` of a natural transformation of functors of pointed finite
sets. -/
abbrev arrowFunctor {F G : FinPtd.{0} ⥤ Type} (α : F ⟶ G) : Fin 2 × FinPtd.{0} ⥤ Type :=
  Functor.uncurry.obj (ComposableArrows.mk₁ α)

/-- **Example.** A homomorphism of commutative monoids gives a family over the 1-simplex; its
fibres have the elements of the two monoids as objects. -/
theorem isCoCartesianFamily_monoidHom {M N : Type} [CommMonoid M] [CommMonoid N] (f : M →* N) :
    IsCoCartesianFamily
      (elementsFamily (arrowFunctor (SymmetricMonoidalSanity.monoidFunctorMap f))) := by
  refine (isCoCartesianFamily_elementsFamily_iff _).2 fun j n => ?_
  have hM := (SymmetricMonoidalSanity.isSymmetricMonoidal_nerveMap_π_iff _).1
    (SymmetricMonoidalSanity.isSymmetricMonoidal_monoid M) n
  have hN := (SymmetricMonoidalSanity.isSymmetricMonoidal_nerveMap_π_iff _).1
    (SymmetricMonoidalSanity.isSymmetricMonoidal_monoid N) n
  fin_cases j
  · exact hM
  · exact hN

/-! ### Non-examples -/

/-- **Non-example.** A coCartesian fibration over the point failing the Segal condition. -/
theorem isCoCartesianFibration_and_not_isCoCartesianFamily_const :
    IsCoCartesianFibration
        (nerveMap (CategoryOfElements.π ((Functor.const FinPtd.{u}).obj (ULift.{u} Bool)))) ∧
      ¬ IsCoCartesianFamily (lift (const (stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{u}) _⦋0⦌))
        (nerveMap (CategoryOfElements.π ((Functor.const FinPtd.{u}).obj (ULift.{u} Bool))))) :=
  ⟨SymmetricMonoidalSanity.isCoCartesianFibration_and_not_isSymmetricMonoidal_const.1,
    fun h => SymmetricMonoidalSanity.isCoCartesianFibration_and_not_isSymmetricMonoidal_const.2
      ((isCoCartesianFamily_point_iff _).1 h)⟩

/-- The transformation from the constant functor at the empty set to the one at the point. -/
abbrev emptyToPoint :
    (Functor.const FinPtd.{0}).obj PEmpty ⟶ (Functor.const FinPtd.{0}).obj PUnit :=
  (Functor.const FinPtd.{0}).map (↾fun _ => PUnit.unit)

/-- **Non-example.** A coCartesian fibration over the 1-simplex whose fibre over the end is the
trivial symmetric monoidal infinity-category and whose fibre over the start is empty. -/
theorem not_isCoCartesianFamily_emptyToPoint :
    IsCoCartesianFibration (elementsFamily (arrowFunctor emptyToPoint)) ∧
      IsSymmetricMonoidal
        (familyFibreProj (elementsFamily (arrowFunctor emptyToPoint)) (nerveEquiv.symm 1)) ∧
      ¬ IsCoCartesianFamily (elementsFamily (arrowFunctor emptyToPoint)) := by
  refine ⟨isCoCartesianFibration_elementsFamily _,
    (isSymmetricMonoidal_familyFibreProj_iff _ (isPullback_elements_slice _ 1)).2
      (SymmetricMonoidalSanity.isSymmetricMonoidal_nerveMap_π _ fun n => ?_), fun h => ?_⟩
  · exact ⟨fun a b _ => @Subsingleton.elim PUnit _ a b,
      fun g => ⟨PUnit.unit, funext fun _ => @Subsingleton.elim PUnit _ _ _⟩⟩
  · obtain ⟨a, -⟩ := ((isCoCartesianFamily_elementsFamily_iff _).1 h 0 0).2 fun i => i.elim0
    exact PEmpty.elim a

/-- The inclusion of the two ends of the 1-simplex, as a map of nerves. -/
abbrev endsMap : nerve (Discrete (Fin 2)) ⟶ nerve (Fin 2) :=
  nerveMap (Discrete.functor id)

/-- **Non-example.** The product of the two ends of the 1-simplex with `N(Fin_*)`: every fibre
is the trivial symmetric monoidal infinity-category, and the map is no coCartesian fibration,
the edge of parameters having no lift. -/
theorem not_isCoCartesianFamily_ends :
    (∀ s, IsSymmetricMonoidal (familyFibreProj (endsMap ▷ NFin.{0}) s)) ∧
      InnerFibration (endsMap ▷ NFin.{0}) ∧ ¬ IsCoCartesianFamily (endsMap ▷ NFin.{0}) := by
  have hmono : Mono endsMap := by
    have : ∀ n, Mono (endsMap.app n) := fun n => (mono_iff_injective _).2 fun a b h => by
      exact CategoryTheory.Functor.ext
        (fun i => Discrete.ext (congrArg (fun G : ComposableArrows (Fin 2) _ => G.obj i) h))
        fun _ _ _ => Subsingleton.elim _ _
    exact NatTrans.mono_of_mono_app _
  refine ⟨fun s => ?_, ?_, fun h => ?_⟩
  · obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective s
    have sq := isPullback_slice_whiskerRight endsMap NFin.{0} (nerveEquiv.symm ⟨j⟩)
    exact (isSymmetricMonoidal_familyFibreProj_iff _ sq).2
      SymmetricMonoidalSanity.isSymmetricMonoidal_id
  · have := innerFibration_nerveMap (Discrete.functor (id : Fin 2 → Fin 2))
    exact ⟨MorphismProperty.of_isPullback (isPullback_fst_whiskerRight endsMap NFin.{0})
      (mem_innerFibrations endsMap)⟩
  · obtain ⟨e, he, hq, -⟩ := h.1.2 (nerveEquiv.symm ⟨0⟩, NFin.pt 0)
      (ComposableArrows.mk₁ (homOfLE (Fin.zero_le 1)), NFin.{0}.σ 0 (NFin.pt 0))
      (Prod.ext (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl))
    have h1 : ((e.1 : ComposableArrows (Discrete (Fin 2)) 1).obj 1).as = 1 :=
      congrArg (fun z => (z.1 : ComposableArrows (Fin 2) 1).obj 1) hq
    have h0 : ((e.1 : ComposableArrows (Discrete (Fin 2)) 1).obj 0).as = 0 :=
      congrArg (fun z => (z.1 : ComposableArrows (Fin 2) 1).obj 0) hq
    have h01 := Discrete.eq_of_hom ((e.1 : ComposableArrows (Discrete (Fin 2)) 1).map' 0 1)
    exact absurd (h0.symm.trans (h01.trans h1)) (by decide)

end SymmetricMonoidalFamilySanity

end InfinityCat
