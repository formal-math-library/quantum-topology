import Canon.LinkPoly.FoamEvaluation.Complex
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.HomologicalComplex

/-!
# Complexes of graded modules and differential graded modules

A complex of graded modules is a differential graded module with a second grading: one linear map
on the direct sum of the terms, of degree one and of square zero. It is also the same as a family of
cochain complexes, one in each degree of the second grading.

## Main results

* `Checks.GradedComplex.isGradedComplex_iff_total`.
* `Checks.GradedComplex.isGradedComplex_iff_family`.
-/

noncomputable section

namespace Checks.GradedComplex

open GlFoam DirectSum

variable {R k : Type*} [CommRing R] [CommRing k] [Algebra k R] {C : ℤ → Type*}
  [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)] [∀ i, Module k (C i)]
  [∀ i, IsScalarTower k R (C i)]

/-- A **differential** on a graded module: a linear map of degree one whose square is zero. -/
def IsDifferential (D : (⨁ i, C i) →ₗ[R] ⨁ i, C i) : Prop :=
  (∀ i, (LinearMap.range (lof R ℤ C i)).map D ≤ LinearMap.range (lof R ℤ C (i + 1))) ∧
    D ∘ₗ D = 0

/-- The part of a map of the direct sum from one term to another. -/
def part (D : (⨁ i, C i) →ₗ[R] ⨁ i, C i) (i i' : ℤ) : C i →ₗ[R] C i' :=
  component R ℤ C i' ∘ₗ D ∘ₗ lof R ℤ C i

/-- A map of degree one carries a term by its part. -/
theorem apply_lof {D : (⨁ i, C i) →ₗ[R] ⨁ i, C i}
    (h : ∀ i, (LinearMap.range (lof R ℤ C i)).map D ≤ LinearMap.range (lof R ℤ C (i + 1)))
    (i : ℤ) (x : C i) : D (lof R ℤ C i x) = lof R ℤ C (i + 1) (part D i (i + 1) x) := by
  obtain ⟨y, hy⟩ := h i ⟨_, ⟨x, rfl⟩, rfl⟩
  rw [← hy]
  refine congrArg _ ?_
  change y = component R ℤ C (i + 1) (D (lof R ℤ C i x))
  rw [← hy, component.lof_self]

/-- **A complex of graded modules is a differential on the direct sum of its terms** that respects
the second grading; the maps are the parts of the differential. -/
theorem isGradedComplex_iff_total {d : ∀ i i', C i →ₗ[R] C i'} {P : ∀ i, ℤ → Submodule k (C i)} :
    IsGradedComplex d P ↔ (∀ i, IsInternal (P i)) ∧ ∃ D : (⨁ i, C i) →ₗ[R] ⨁ i, C i,
      IsDifferential D ∧ part D = d ∧ ∀ i i' j, ∀ x ∈ P i j, part D i i' x ∈ P i' j := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    set D : (⨁ i, C i) →ₗ[R] ⨁ i, C i :=
      toModule R ℤ _ fun i => lof R ℤ C (i + 1) ∘ₗ d i (i + 1)
    have e : ∀ i x, D (lof R ℤ C i x) = lof R ℤ C (i + 1) (d i (i + 1) x) :=
      fun i x => toModule_lof R i x
    have hd : part D = d := by
      refine funext fun i => funext fun i' => LinearMap.ext fun x => ?_
      change component R ℤ C i' (D (lof R ℤ C i x)) = _
      rw [e]
      rcases eq_or_ne i' (i + 1) with rfl | h
      · rw [component.lof_self]
      · rw [h4 i i' h, component.of, dif_neg h.symm, LinearMap.zero_apply]
    refine ⟨h3, D, ⟨fun i => ?_, ?_⟩, hd, fun i i' j x hx => ?_⟩
    · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨_, (e i x).symm⟩
    · refine DirectSum.linearMap_ext R fun i => LinearMap.ext fun x => ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, e, e,
        show d (i + 1) (i + 1 + 1) (d i (i + 1) x) = 0 from LinearMap.congr_fun (h1 i) x, map_zero]
      rfl
    · rw [hd]
      rcases eq_or_ne i' (i + 1) with rfl | h
      · exact h2 i j ⟨x, hx, rfl⟩
      · rw [h4 i i' h]
        exact zero_mem _
  · rintro ⟨h3, D, ⟨h1, h2⟩, rfl, h4⟩
    refine ⟨fun i => LinearMap.ext fun x => ?_, fun i j => ?_, h3,
      fun i i' h => LinearMap.ext fun x => ?_⟩
    · have h := LinearMap.congr_fun h2 (lof R ℤ C i x)
      rw [LinearMap.comp_apply, apply_lof h1, apply_lof h1] at h
      exact (component.lof_self R _ _).symm.trans
        ((congrArg (component R ℤ C (i + 1 + 1)) h).trans (map_zero _))
    · rintro _ ⟨x, hx, rfl⟩
      exact h4 i (i + 1) j x hx
    · change component R ℤ C i' (D (lof R ℤ C i x)) = 0
      rw [apply_lof h1, component.of, dif_neg h.symm]

section Family

universe v

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R] {C : ℤ → Type v}
  [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)] [∀ i, Module k (C i)]
  [∀ i, IsScalarTower k R (C i)] {d : ∀ i i', C i →ₗ[R] C i'} {P : ∀ i, ℤ → Submodule k (C i)}

/-- The maps of a complex of graded modules respect the second grading. -/
theorem map_mem (h : IsGradedComplex d P) (i i' j : ℤ) {x : C i} (hx : x ∈ P i j) :
    d i i' x ∈ P i' j := by
  rcases eq_or_ne i' (i + 1) with rfl | h'
  · exact h.2.1 i j ⟨x, hx, rfl⟩
  · rw [h.2.2.2 i i' h']
    exact zero_mem _

/-- The cochain complex of the pieces of degree `j`. -/
def pieceComplex (h : IsGradedComplex d P) (j : ℤ) : CochainComplex (ModuleCat.{v} k) ℤ where
  X i := ModuleCat.of k (P i j)
  d i i' := ModuleCat.ofHom (((d i i').restrictScalars k).restrict fun _ hx => map_mem h i i' j hx)
  shape i i' h' := ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext
    (LinearMap.congr_fun (h.2.2.2 i i' (Ne.symm h')) x.1))
  d_comp_d' i i' i'' h1 h2 := by
    obtain rfl : i + 1 = i' := h1
    obtain rfl : i + 1 + 1 = i'' := h2
    exact ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (h.1 i) x.1))

/-- The direct sum of the maps of a family of complexes. -/
def sumMap (G : ℤ → CochainComplex (ModuleCat.{v} k) ℤ) (i i' : ℤ) :
    (⨁ j, (G j).X i) →ₗ[k] ⨁ j, (G j).X i' :=
  DFinsupp.mapRange.linearMap fun j => ((G j).d i i').hom

/-- The sum of the maps acts on a summand by its map. -/
theorem sumMap_lof (G : ℤ → CochainComplex (ModuleCat.{v} k) ℤ) (i i' j : ℤ) (x : (G j).X i) :
    sumMap G i i' (lof k ℤ (fun j => (G j).X i) j x) =
      lof k ℤ (fun j => (G j).X i') j (((G j).d i i').hom x) :=
  DFinsupp.mapRange_single (hf := fun _ => map_zero _)

/-- **A complex of graded modules is a family of cochain complexes**, one in each degree of the
second grading, and the terms and maps are the direct sums of theirs. -/
theorem isGradedComplex_iff_family : IsGradedComplex d P ↔
    ∃ (G : ℤ → CochainComplex (ModuleCat.{v} k) ℤ) (e : ∀ i, (⨁ j, (G j).X i) ≃ₗ[k] C i),
      (∀ i j, (LinearMap.range (lof k ℤ (fun j => (G j).X i) j)).map (e i).toLinearMap = P i j) ∧
      ∀ i i' x, e i' (sumMap G i i' x) = d i i' (e i x) := by
  constructor
  · intro h
    refine ⟨pieceComplex h, fun i => LinearEquiv.ofBijective
      (toModule k ℤ (C i) fun j => (P i j).subtype) (h.2.2.1 i), fun i j => ?_, fun i i' x => ?_⟩
    · ext x
      constructor
      · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
        exact (toModule_lof (φ := fun j => (P i j).subtype) k j y).symm ▸ y.2
      · exact fun hx => ⟨_, ⟨⟨x, hx⟩, rfl⟩, toModule_lof k j _⟩
    · suffices H : (toModule k ℤ (C i') fun j => (P i' j).subtype) ∘ₗ sumMap (pieceComplex h) i i' =
          (d i i').restrictScalars k ∘ₗ toModule k ℤ (C i) fun j => (P i j).subtype from
        LinearMap.congr_fun H x
      refine DirectSum.linearMap_ext k fun j => LinearMap.ext fun y => ?_
      refine (congrArg (toModule k ℤ (C i') fun j => (P i' j).subtype)
        (sumMap_lof (pieceComplex h) i i' j y)).trans ((toModule_lof k j _).trans ?_)
      exact (congrArg (d i i') (toModule_lof (φ := fun j => (P i j).subtype) k j y)).symm
  · rintro ⟨G, e, h1, h2⟩
    refine ⟨fun i => LinearMap.ext fun x => ?_, fun i j => ?_, fun i => ?_,
      fun i i' h => LinearMap.ext fun x => ?_⟩
    · obtain ⟨y, rfl⟩ := (e i).surjective x
      change d (i + 1) (i + 1 + 1) (d i (i + 1) (e i y)) = 0
      rw [← h2, ← h2]
      refine (congrArg (e (i + 1 + 1)) (DFinsupp.ext fun j => ?_)).trans (map_zero _)
      exact LinearMap.congr_fun
        (congrArg ModuleCat.Hom.hom ((G j).d_comp_d i (i + 1) (i + 1 + 1))) (y j)
    · rw [← h1, ← h1]
      rintro _ ⟨_, ⟨_, ⟨y, rfl⟩, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, (sumMap_lof G i (i + 1) j y).symm⟩, h2 i (i + 1) _⟩
    · let φ : ∀ j, (G j).X i →ₗ[k] P i j := fun j =>
        ((e i).toLinearMap ∘ₗ lof k ℤ (fun j => (G j).X i) j).codRestrict (P i j)
          fun y => h1 i j ▸ ⟨_, ⟨y, rfl⟩, rfl⟩
      have hφ : ∀ j, Function.Surjective (φ j) := by
        rintro j ⟨x, hx⟩
        obtain ⟨_, ⟨y, rfl⟩, hy⟩ := (h1 i j).symm ▸ hx
        exact ⟨y, Subtype.ext hy⟩
      have hg := (DFinsupp.mapRange_surjective (fun j => φ j) fun j => map_zero (φ j)).2 hφ
      have he : coeLinearMap (P i) ∘ₗ DFinsupp.mapRange.linearMap φ = (e i).toLinearMap := by
        refine DirectSum.linearMap_ext k fun j => LinearMap.ext fun y => ?_
        refine (congrArg (coeLinearMap (P i)) (DFinsupp.mapRange_single
          (hf := fun j => map_zero (φ j)))).trans ?_
        exact coeLinearMap_lof _ _ _
      refine ⟨fun a b hab => ?_, fun x => ?_⟩
      · obtain ⟨a, rfl⟩ := hg a
        obtain ⟨b, rfl⟩ := hg b
        exact congrArg _ ((e i).injective ((LinearMap.congr_fun he a).symm.trans
          (Eq.trans hab (LinearMap.congr_fun he b))))
      · obtain ⟨y, rfl⟩ := (e i).surjective x
        exact ⟨_, LinearMap.congr_fun he y⟩
    · obtain ⟨y, rfl⟩ := (e i).surjective x
      rw [← h2]
      refine (congrArg (e i') (DFinsupp.ext fun j => ?_)).trans (map_zero _)
      exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((G j).shape i i' (Ne.symm h))) (y j)

end Family

end Checks.GradedComplex
