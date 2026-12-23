import Canon.Lemmas.CategoryTheory.SameArrows
import Canon.Lemmas.CategoryTheory.Triangulated.CoefficientsAbove
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Finitely generated values of exact functors

Let `O` be an object of a triangulated category that is linear over a noetherian ring `R`, without
maps to its other shifts, such that the endomorphisms of its shifts are given by `R`.  Let `G` be an
exact functor and `y` an object.  If the maps from `y` to `G O` are finitely generated over `R` in
the degrees from `n` on, then so are those to `G M`, for all `M` with finitely generated maps from
`O` in degree zero and none in the other degrees.  This needs that there are no maps from `y` to
such `G M` in high degrees.

## Main definition and results

* `CategoryTheory.hasFiniteArrows_iff`: modules of maps.
* `CategoryTheory.Triangulated.valueModules`: maps to the values of a functor, as modules.
* `CategoryTheory.Triangulated.finite_obj_shift`: values of homological functors.
* `CategoryTheory.Triangulated.hasFiniteArrows_shift`: values of exact functors.
-/

universe v

namespace CategoryTheory

open Limits Pretriangulated

section Arrows

variable {D : Type*} [Category* D] [Preadditive D] {X Y : D}

theorem HasFiniteArrows.mono {K K' : Type*} {ν : K → (Y ⟶ Y)} {ν' : K' → (Y ⟶ Y)}
    (hν : HasFiniteArrows X ν) (h : ∀ a, ∃ b, ν' b = ν a) : HasFiniteArrows X ν' := by
  obtain ⟨n, g, hg⟩ := hν
  choose t ht using h
  refine ⟨n, g, fun φ => ?_⟩
  obtain ⟨r, hr⟩ := hg φ
  exact ⟨t ∘ r, by simp [hr, ht]⟩

/-- Finitely many maps generate all of them if these form a finitely generated module. -/
theorem hasFiniteArrows_iff {R : Type*} [Ring R] [Module R (X ⟶ Y)] {ν : R → (Y ⟶ Y)}
    (hν : ∀ (r : R) (φ : X ⟶ Y), φ ≫ ν r = r • φ) :
    HasFiniteArrows X ν ↔ Module.Finite R (X ⟶ Y) := by
  refine ⟨fun ⟨n, g, hg⟩ => Module.Finite.of_surjective (Fintype.linearCombination R g) fun φ =>
    (hg φ).imp fun r hr => ?_, fun _ => ?_⟩
  · rw [hr, Fintype.linearCombination_apply]
    simp [hν]
  · obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin (R := R) (M := X ⟶ Y)
    refine ⟨n, g, fun φ => ?_⟩
    obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun R).1
      (hg ▸ Submodule.mem_top (x := φ))
    exact ⟨r, by simp [hν, hr]⟩

end Arrows

namespace Triangulated

section Values

variable {C : Type*} [Category* C] [Preadditive C] {D : Type*} [Category.{v} D] [Preadditive D]
  (R : Type*) [Ring R] [Linear R C] (G : C ⥤ D) [G.Additive] (y : D)

/-- Scalars act on the maps from `y` to the values of a functor. -/
abbrev valueModule (M : C) : Module R (y ⟶ G.obj M) where
  smul r a := a ≫ G.map (r • 𝟙 M)
  one_smul a := show a ≫ G.map ((1 : R) • 𝟙 M) = a by simp
  mul_smul r s a := show a ≫ G.map ((r * s) • 𝟙 M) = (a ≫ G.map (s • 𝟙 M)) ≫ G.map (r • 𝟙 M) by
    simp [← Functor.map_comp, mul_smul]
  smul_zero _ := zero_comp
  smul_add _ _ _ := Preadditive.add_comp _ _ _ _ _ _
  add_smul r s a := show a ≫ G.map ((r + s) • 𝟙 M) = a ≫ G.map (r • 𝟙 M) + a ≫ G.map (s • 𝟙 M) by
    rw [add_smul, G.map_add, Preadditive.comp_add]
  zero_smul a := show a ≫ G.map ((0 : R) • 𝟙 M) = 0 by simp

attribute [local instance] valueModule

/-- The maps from `y` to the values of a functor on a linear category, as modules. -/
def valueModules : C ⥤ ModuleCat.{v} R where
  obj M := ModuleCat.of R (y ⟶ G.obj M)
  map {M N} f := ModuleCat.ofHom
    { toFun a := a ≫ G.map f
      map_add' _ _ := Preadditive.add_comp _ _ _ _ _ _
      map_smul' r a := show (a ≫ G.map (r • 𝟙 M)) ≫ G.map f = (a ≫ G.map f) ≫ G.map (r • 𝟙 N) by
        simp [← Functor.map_comp] }
  map_id M := by
    ext a
    exact (congrArg (a ≫ ·) (G.map_id M)).trans (Category.comp_id a)
  map_comp f g := by
    ext a
    exact (congrArg (a ≫ ·) (G.map_comp f g)).trans (Category.assoc _ _ _).symm

instance : (valueModules R G y).Additive where
  map_add {M N f g} := by
    ext a
    exact (congrArg (a ≫ ·) G.map_add).trans (Preadditive.comp_add _ _ _ _ _ _)

theorem hasFiniteArrows_iff_valueModules {M : C} :
    HasFiniteArrows y (fun r : R => G.map (r • 𝟙 M)) ↔
      Module.Finite R ((valueModules R G y).obj M) :=
  hasFiniteArrows_iff fun _ _ => rfl

end Values

/-- The maps to the value of a right adjoint are finitely generated if they are so before it. -/
theorem finite_hom_rightAdjoint {C C' : Type*} [Category* C] [Category* C'] [Preadditive C]
    [Preadditive C'] {R : Type*} [Ring R] [Linear R C] [Linear R C'] {G : C ⥤ C'} {p : C' ⥤ C}
    [p.Additive] [p.Linear R] (P : G ⊣ p) {O : C} {O' : C'} (j : G.obj O ≅ O')
    [Module.Finite R (O' ⟶ O')] : Module.Finite R (O ⟶ p.obj O') :=
  let φ : (O' ⟶ O') →ₗ[R] (O ⟶ p.obj O') :=
    { toFun a := P.homEquiv _ _ (j.hom ≫ a)
      map_add' a b := by
        simp_rw [P.homEquiv_unit, Preadditive.comp_add, Functor.map_add, Preadditive.comp_add]
      map_smul' r a := by
        rw [P.homEquiv_unit, P.homEquiv_unit, Linear.comp_smul, Functor.map_smul, Linear.comp_smul]
        rfl }
  Module.Finite.of_surjective φ fun t => ⟨j.inv ≫ (P.homEquiv _ _).symm t, by simp [φ]⟩

/-- Additive functors take finitely generated values at finite sums. -/
theorem finite_obj_biproduct {C : Type*} [Category* C] [Preadditive C] [HasFiniteBiproducts C]
    {O : C} {A : Type*} [Ring A] (H : C ⥤ ModuleCat.{v} A) [H.Additive] [Module.Finite A (H.obj O)]
    (n : ℕ) : Module.Finite A (H.obj (⨁ fun _ : Fin n => O)) :=
  Module.Finite.equiv (M := Fin n → H.obj O)
    (H.mapBiproduct _ ≪≫ ModuleCat.biproductIsoPi _).symm.toLinearEquiv

variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C] {O : C}
  (hO : ∀ i : ℤ, i ≠ 0 → Subsingleton (O ⟶ O⟦i⟧))

include hO

section Covers

variable [IsNoetherianRing (End O)ᵐᵒᵖ] {M : C} (hM : ∀ i : ℤ, i ≠ 0 → Subsingleton (O ⟶ M⟦i⟧))
  [Module.Finite (End O)ᵐᵒᵖ (O ⟶ M)]

include hM

/-- **Finite free covers.** -/
theorem exists_finite_cover :
    ∃ (n : ℕ) (K : C) (f : K ⟶ ⨁ fun _ : Fin n => O) (q : (⨁ fun _ : Fin n => O) ⟶ M)
      (δ : M ⟶ K⟦(1 : ℤ)⟧), Triangle.mk f q δ ∈ distTriang C ∧
        (∀ i : ℤ, i ≠ 0 → Subsingleton (O ⟶ K⟦i⟧)) ∧ Module.Finite (End O)ᵐᵒᵖ (O ⟶ K) := by
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := (End O)ᵐᵒᵖ) (M := O ⟶ M)
  let P := ⨁ fun _ : Fin n => O
  let q : P ⟶ M := biproduct.desc s
  have hq (a : O ⟶ M) : ∃ b, b ≫ q = a := by
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1
      (hs ▸ Submodule.mem_top (x := a))
    exact ⟨biproduct.lift fun j => (c j).unop, biproduct.lift_desc⟩
  obtain ⟨K, f, δ, hT⟩ := distinguished_cocone_triangle₁ q
  have hP (i : ℤ) (hi : i ≠ 0) : Subsingleton (O ⟶ P⟦i⟧) :=
    ⟨fun a b => (cancel_mono ((shiftFunctor C i).mapBiproduct _).hom).1 <|
      biproduct.hom_ext _ _ fun j => (hO i hi).elim _ _⟩
  refine ⟨n, K, f, q, δ, hT, fun i hi => subsingleton_hom_kernel hT hM hP hq hi, ?_⟩
  let H := preadditiveCoyonedaObj O
  have : Module.Finite (End O)ᵐᵒᵖ (H.obj O) :=
    Module.Finite.of_surjective (LinearMap.toSpanSingleton (End O)ᵐᵒᵖ _ (𝟙 O : O ⟶ O))
      fun a : O ⟶ O => ⟨.op a, Category.comp_id a⟩
  have : Module.Finite (End O)ᵐᵒᵖ (H.obj P) := finite_obj_biproduct H n
  have : IsNoetherian (End O)ᵐᵒᵖ (H.obj P) := isNoetherian_of_isNoetherianRing_of_finite _ _
  have : IsNoetherian (End O)ᵐᵒᵖ (H.obj K) :=
    isNoetherian_of_injective (H.map f).hom fun a b h => eq_of_comp_kernel hT hM h
  exact inferInstanceAs (Module.Finite (End O)ᵐᵒᵖ (H.obj K))

/-- **Finitely generated values of homological functors**, degree by degree. -/
theorem finite_obj_shift {A : Type*} [Ring A] [IsNoetherianRing A] (H : C ⥤ ModuleCat.{v} A)
    [H.IsHomological] {m n : ℤ} (hm : ∀ M : C, (∀ i : ℤ, i ≠ 0 → Subsingleton (O ⟶ M⟦i⟧)) →
      ∀ i > m, IsZero (H.obj (M⟦i⟧))) (hn : ∀ i ≥ n, Module.Finite A (H.obj (O⟦i⟧))) {i : ℤ}
    (hi : n ≤ i) : Module.Finite A (H.obj (M⟦i⟧)) := by
  obtain ⟨j, hj⟩ : ∃ j : ℕ, m < i + j := ⟨(m - i + 1).toNat, by omega⟩
  induction j generalizing i M with
  | zero =>
    have := ModuleCat.subsingleton_of_isZero (hm M hM i (by simpa using hj))
    infer_instance
  | succ j ih =>
    obtain ⟨r, K, f, q, δ, hT, hK, _⟩ := exists_finite_cover hO hM
    have : Module.Finite A ((shiftFunctor C i ⋙ H).obj O) := hn i hi
    have : Module.Finite A (H.obj ((⨁ fun _ : Fin r => O)⟦i⟧)) :=
      finite_obj_biproduct (shiftFunctor C i ⋙ H) r
    have h₁ : IsNoetherian A (H.obj ((⨁ fun _ : Fin r => O)⟦i⟧)) :=
      isNoetherian_of_isNoetherianRing_of_finite _ _
    have := ih hK (i := i + 1) (by omega) (by push_cast at hj; omega)
    have h₃ : IsNoetherian A (H.obj (K⟦i + 1⟧)) := isNoetherian_of_isNoetherianRing_of_finite _ _
    let := Functor.ShiftSequence.tautological H ℤ
    have h := (H.homologySequence_exact₃ _ hT i (i + 1) rfl).moduleCat_range_eq_ker
    have : IsNoetherian A (H.obj (M⟦i⟧)) :=
      @isNoetherian_of_range_eq_ker _ _ _ _ _ _ _ _ _ _ _ h₁ h₃ _ _ h
    infer_instance

end Covers

variable {D : Type*} [Category.{v} D] [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [HasZeroObject D] [Pretriangulated D] {R : Type*}
  {G : C ⥤ D} [G.CommShift ℤ] [G.IsTriangulated] {y : D}

omit hO in
instance [Ring R] [Linear R C] : (valueModules R G y).IsHomological where
  exact T hT := (ShortComplex.moduleCat_exact_iff _).2
    fun (f : y ⟶ G.obj T.obj₂) (hf : f ≫ G.map T.mor₂ = 0) =>
      let ⟨g, hg⟩ := (G.mapTriangle.obj T).coyoneda_exact₂ (G.map_distinguished T hT) f hf
      ⟨g, hg.symm⟩

/-- **Finitely generated values of exact functors**, degree by degree. -/
theorem hasFiniteArrows_shift [CommRing R] [IsNoetherianRing R] [Linear R C]
    (hR : ∀ j : ℤ, Function.Surjective fun r : R => r • 𝟙 (O⟦j⟧)) {m n : ℤ}
    (hm : ∀ M : C, (∀ i : ℤ, i ≠ 0 → Subsingleton (O ⟶ M⟦i⟧)) →
      ∀ i > m, Subsingleton (y ⟶ (G.obj M)⟦i⟧))
    (hn : ∀ i ≥ n, HasFiniteArrows y fun r : R => (G.map (r • 𝟙 O))⟦i⟧' ) {M : C}
    (hM : ∀ i : ℤ, i ≠ 0 → Subsingleton (O ⟶ M⟦i⟧)) [Module.Finite R (O ⟶ M)] {i : ℤ}
    (hi : n ≤ i) : HasFiniteArrows y fun r : R => (G.map (r • 𝟙 M))⟦i⟧' := by
  have : IsScalarTower R (End O)ᵐᵒᵖ (O ⟶ M) := ⟨fun r a φ => Linear.smul_comp _ _ _ _ _ _⟩
  have := Module.Finite.of_restrictScalars_finite R (End O)ᵐᵒᵖ (O ⟶ M)
  have : IsNoetherianRing (End O)ᵐᵒᵖ := by
    let e := (shiftFunctorZero C ℤ).app O
    refine isNoetherianRing_of_surjective R _ (algebraMap R (End O)ᵐᵒᵖ) fun a => ?_
    obtain ⟨r, hr⟩ := hR 0 (e.hom ≫ a.unop ≫ e.inv)
    have h : e.inv ≫ (r • 𝟙 (O⟦(0 : ℤ)⟧)) ≫ e.hom = a.unop := by
      rw [show r • 𝟙 (O⟦(0 : ℤ)⟧) = _ from hr]
      simp
    exact ⟨r, MulOpposite.unop_injective
      ((Algebra.algebraMap_eq_smul_one (A := End O) r).trans (by simpa using h))⟩
  let H := valueModules R G (y⟦-i⟧)
  have hH (j : ℤ) : HaveSameArrows (G ⋙ shiftFunctor D (i + j)) y (shiftFunctor C j ⋙ G)
      (y⟦-i⟧) :=
    ((HaveSameArrows.of_iso (F' := (G ⋙ shiftFunctor D j) ⋙ shiftFunctor D i)
      (Functor.isoWhiskerLeft G (shiftFunctorAdd' D j i (i + j) (add_comm j i)) ≪≫
        (Functor.associator _ _ _).symm) (Iso.refl y)).trans
      (.shift (G ⋙ shiftFunctor D j) y (add_neg_cancel i))).trans
        (.of_iso (G.commShiftIso j).symm (Iso.refl _))
  have : Module.Finite R (H.obj (M⟦(0 : ℤ)⟧)) := finite_obj_shift hO hM H (m := m - i) (n := 0)
    (fun N hN j hj => by
      obtain ⟨σ, -⟩ := hH j
      have : Subsingleton (H.obj (N⟦j⟧)) :=
        @Equiv.subsingleton _ _ (σ N).symm (hm N hN (i + j) (by omega))
      exact ModuleCat.isZero_of_subsingleton _)
    (fun j hj => (hasFiniteArrows_iff_valueModules R G _).1 <|
      ((hn (i + j) (by omega)).of_haveSameArrows (hH j)).mono fun r =>
        (hR j ((r • 𝟙 O)⟦j⟧' )).imp fun _ h => congrArg G.map h) le_rfl
  have := Module.Finite.equiv (H.mapIso ((shiftFunctorZero C ℤ).app M)).toLinearEquiv
  exact ((hasFiniteArrows_iff_valueModules R G _).2 this).of_haveSameArrows
    (HaveSameArrows.shift G y (add_neg_cancel i)).symm

end CategoryTheory.Triangulated
