/-
Braids span the Homfly skein algebra of oriented tangles over a commutative ring.
-/
import Canon.Lemmas.ComparisonTheorems.TangleSkein.Basic
import Canon.Lemmas.ComparisonTheorems.TangleSkein.Category
import Canon.Lemmas.Homfly.SkeinCategory.Spanning
import Canon.Lemmas.MixedLemmas.HomflyTangle.UniversalProperty

/-!
# Braids span the skein algebra of tangles

Over a commutative ring in which `z` divides `v⁻¹ - v`, every oriented `n`-tangle is a combination
of braids modulo the Homfly relations.

## Main definitions

* `ComparisonTheorems.TangleSkein.classFunctor`: framed tangles in their skein category over the ring.

## Main results

* `ComparisonTheorems.TangleSkein.exists_linearMap_class`: the morphisms of the skein category map to the
  skein algebra.
* `ComparisonTheorems.TangleSkein.span_ofBraid`: the classes of braids span the skein algebra.
-/

open CategoryTheory MonoidalCategory TangleB FurtherTheory.HomflySkein MixedLemmas.Homfly

universe w

noncomputable section

namespace ComparisonTheorems.TangleSkein

variable {R : Type w} [CommRing R] (x v : Rˣ) (z d : R)

/-- The three local relations, with the value `d` of a trivial circle. -/
inductive Relator : ∀ {X Y : FreeLinear R FT}, (X ⟶ Y) → Prop
  | crossing : Relator (X := ⟨up ⊗ up⟩) (Y := ⟨up ⊗ up⟩)
      ((↑x⁻¹ : R) • FreeLinear.single (β_ up up).hom -
        (x : R) • FreeLinear.single (β_ up up).inv - z • 𝟙 _)
  | kink : Relator (X := ⟨up⟩) (Y := ⟨up⟩)
      (FreeLinear.single (FT.twist.hom.app up) - ((x : R) * (↑v⁻¹ : R)) • 𝟙 _)
  | circle : Relator (X := ⟨FT.of []⟩) (Y := ⟨FT.of []⟩)
      (FreeLinear.single Homfly.circle - d • 𝟙 _)

/-- The framed tangles modulo the three local relations, as a linear braided category. -/
abbrev SkeinQuotient : Type :=
  PlacedQuotient R fun X Y : FreeLinear R FT => {f : X ⟶ Y | Relator x v z d f}

/-- The class of a framed tangle. -/
abbrev classFunctor : FT ⥤ SkeinQuotient x v z d :=
  singleFunctor R FT ⋙ Quotient.functor _

/-- Each of the three relators is zero in the quotient category. -/
theorem map_relator {X Y : FreeLinear R FT} {f : X ⟶ Y} (hf : Relator x v z d f) :
    (Quotient.functor (placedRel R fun X Y : FreeLinear R FT =>
      {f : X ⟶ Y | Relator x v z d f})).map f = 0 := by
  refine (functor_map_eq_zero_iff f).2 (Submodule.subset_span ?_)
  have := Placed.mk (S := fun X Y : FreeLinear R FT => {f : X ⟶ Y | Relator x v z d f}) hf
    (λ_ X).inv (λ_ Y).hom
  convert this using 1
  simp

/-- The crossing relation holds in the quotient category. -/
theorem map_crossing : (↑x⁻¹ : R) • (classFunctor x v z d).map (β_ up up).hom -
    (x : R) • (classFunctor x v z d).map (β_ up up).inv =
      z • 𝟙 ((classFunctor x v z d).obj (up ⊗ up)) := by
  have h := map_relator x v z d .crossing
  rw [Functor.map_sub, Functor.map_sub, Functor.map_smul, Functor.map_smul, Functor.map_smul,
    CategoryTheory.Functor.map_id, sub_eq_zero] at h
  exact h

/-- In the quotient category a full twist of one strand is a multiple of the identity. -/
theorem map_kink : (classFunctor x v z d).map (FT.twist.hom.app up) =
    ((x : R) * (↑v⁻¹ : R)) • 𝟙 ((classFunctor x v z d).obj up) := by
  have h := map_relator x v z d .kink
  rw [Functor.map_sub, Functor.map_smul, sub_eq_zero] at h
  exact h.trans (congrArg (_ • ·) ((Quotient.functor _).map_id _))

/-- In the quotient category a trivial circle has the value `d`. -/
theorem map_circle : (classFunctor x v z d).map Homfly.circle =
    d • 𝟙 ((classFunctor x v z d).obj (FT.of [])) := by
  have h := map_relator x v z d .circle
  rw [Functor.map_sub, Functor.map_smul, CategoryTheory.Functor.map_id, sub_eq_zero] at h
  exact h

variable {n : ℕ}

/-- The class of a combination of tangles in the skein algebra. -/
def classMap : ((⟨upRow n⟩ : FreeLinear R FT) ⟶ ⟨upRow n⟩) →ₗ[R]
    MixedLemmas.Homfly.TangleAlgebra R x v z n :=
  Finsupp.linearCombination R (MixedLemmas.Homfly.TangleAlgebra.ofTangle x v z)

/-- The class of one tangle. -/
theorem classMap_single (T : upRow n ⟶ upRow n) :
    classMap x v z (FreeLinear.single T) = MixedLemmas.Homfly.TangleAlgebra.ofTangle x v z T :=
  (Finsupp.linearCombination_single R 1 _).trans (one_smul R _)

variable {x v z d}

/-- The placed relations vanish in the skein algebra. -/
theorem classMap_eq_zero (hz : IsUnit z) (hd : z * d = (↑v⁻¹ : R) - v)
    {h : (⟨upRow n⟩ : FreeLinear R FT) ⟶ ⟨upRow n⟩}
    (H : Placed (fun X Y : FreeLinear R FT => {f : X ⟶ Y | Relator x v z d f}) h) :
    classMap x v z h = 0 := by
  have hone {X A : FreeLinear R FT} (f : upRow n ⟶ A.obj ⊗ X.obj) (g : A.obj ⊗ X.obj ⟶ upRow n) :
      MixedLemmas.placedMap (classMap x v z) (FreeLinear.single f) (FreeLinear.single g) (𝟙 X) =
        MixedLemmas.Homfly.TangleAlgebra.ofTangle x v z (f ≫ g) := by
    rw [← FreeLinear.single_id, MixedLemmas.placedMap_single, MonoidalCategory.whiskerLeft_id]
    exact (classMap_single x v z _).trans
      (congrArg (MixedLemmas.Homfly.TangleAlgebra.ofTangle x v z)
        (congrArg (f ≫ ·) (Category.id_comp g)))
  obtain ⟨hs, f, g⟩ := H
  refine MixedLemmas.placedMap_eq_zero (classMap x v z) (fun f g => ?_) f g
  cases hs with
  | crossing =>
    rw [map_sub, map_sub, map_smul, map_smul, map_smul, MixedLemmas.placedMap_single,
      MixedLemmas.placedMap_single, hone, classMap_single, classMap_single]
    exact sub_eq_zero.2 (TangleAlgebra.ofTangle_crossing_left x v z f g)
  | kink =>
    rw [map_sub, map_smul, MixedLemmas.placedMap_single]
    exact sub_eq_zero.2 ((classMap_single x v z _).trans
      ((TangleAlgebra.ofTangle_kink_left x v z f g).trans (congrArg (_ • ·) (hone f g).symm)))
  | circle =>
    rw [map_sub, map_smul, MixedLemmas.placedMap_single, hone, classMap_single, sub_eq_zero]
    refine hz.smul_left_cancel.1 ((TangleAlgebra.ofTangle_circle_left x v z f g).trans ?_)
    rw [← hd, mul_smul]

/-- The morphisms of the skein category between rows of upward points map to the skein algebra. -/
theorem exists_linearMap_class (hz : IsUnit z) (hd : z * d = (↑v⁻¹ : R) - v) (n : ℕ) :
    ∃ L : ((classFunctor x v z d).obj (upRow n) ⟶ (classFunctor x v z d).obj (upRow n)) →ₗ[R]
        MixedLemmas.Homfly.TangleAlgebra R x v z n, ∀ T : upRow n ⟶ upRow n,
      L ((classFunctor x v z d).map T) = MixedLemmas.Homfly.TangleAlgebra.ofTangle x v z T := by
  let S := fun X Y : FreeLinear R FT => {f : X ⟶ Y | Relator x v z d f}
  let G : ((⟨upRow n⟩ : FreeLinear R FT) ⟶ ⟨upRow n⟩) →ₗ[R]
      ((classFunctor x v z d).obj (upRow n) ⟶ (classFunctor x v z d).obj (upRow n)) :=
    (Quotient.functor (placedRel R S)).mapLinearMap R
  have hG : Function.Surjective G := (Quotient.functor (placedRel R S)).map_surjective
  have h : LinearMap.ker G ≤ LinearMap.ker (classMap x v z) := fun f hf =>
    (Submodule.span_le.2 fun _ H => classMap_eq_zero hz hd H) ((functor_map_eq_zero_iff f).1 hf)
  refine ⟨(LinearMap.ker G).liftQ (classMap x v z) h ∘ₗ (G.quotKerEquivOfSurjective hG).symm,
    fun T => ?_⟩
  have e : (G.quotKerEquivOfSurjective hG).symm ((classFunctor x v z d).map T) =
      Submodule.Quotient.mk (FreeLinear.single T) := (LinearEquiv.symm_apply_eq _).2 rfl
  exact (congrArg _ e).trans (classMap_single x v z T)

/-- **Braids span the skein algebra of tangles.** -/
theorem span_ofBraid (hz : IsUnit z) (n : ℕ) :
    Submodule.span R (Set.range (MixedLemmas.Homfly.TangleAlgebra.ofBraid x v z :
      Braid.BraidGroup n → MixedLemmas.Homfly.TangleAlgebra R x v z n)) = ⊤ := by
  obtain ⟨d, hd⟩ := hz.dvd (a := (↑v⁻¹ : R) - v)
  obtain ⟨L, hL⟩ := exists_linearMap_class (x := x) hz hd.symm n
  rw [eq_top_iff, ← TangleAlgebra.span_range_ofTangle, Submodule.span_le]
  rintro _ ⟨T, rfl⟩
  have h := Submodule.apply_mem_span_image_of_mem_span L
    (Homfly.map_mem_span_braid (classFunctor x v z d) (map_crossing x v z d) (map_kink x v z d)
      (map_circle x v z d) n T)
  rw [← Set.range_comp] at h
  rw [SetLike.mem_coe]
  refine (congrArg₂ (· ∈ ·) (hL T) ?_).mp h
  exact congrArg (Submodule.span R) (congrArg Set.range (funext fun b => hL _))

end ComparisonTheorems.TangleSkein

end
