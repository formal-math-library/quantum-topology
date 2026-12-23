/-
Tests of stable tame isomorphism and of the homology of semifree DGAs.
-/
import Canon.KnotContact.DGA.Sanity
import Canon.KnotContact.StableTameIsomorphism
import Canon.KnotContact.StableTameIsomorphism.Witnesses.FramedKnot
import Canon.Lemmas.Braid.ExponentSum
import Canon.Lemmas.NgDGA.HomologyGrading
import Canon.Lemmas.NgDGA.IntegerTame
import Canon.Lemmas.NgDGA.StableTame
import Canon.Lemmas.NgDGA.UnknotHomology
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Data.Fin.VecNotation
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases

/-!
# Tests of stable tame isomorphism

Elementary maps over the integers as the source has them, elementary and tame maps with their
failures, that an elementary isomorphism is a renaming of the generators followed by an elementary
automorphism, that the order of the generators is immaterial, inverses, the transport of a
differential along an elementary map, the values of a stabilisation, that it lowers degrees by one and squares to
zero, reflexivity, symmetry and transitivity, the cancellation of a pair and of any stabilisation,
the knot algebra of the unknot, two ways to fail to be stable tame isomorphic,
the invariance of homology, its grading, and homology in the cases of a zero differential and of
`∂ e = 1` and in degree zero for the framed knot DGA of the unknot; framed knot contact homology,
which depends on the knot and its framing alone and in degree zero is the cord algebra, with its
value on the left-handed trefoil.
-/

namespace KnotContact

open NgDGA FreeAlgebra

variable {R : Type*} [CommRing R] {X Y : Type*}

/-- Over a nontrivial ring a generator is homogeneous of its own degree alone. -/
theorem ι_mem_homog_iff [Nontrivial R] {M : Type*} [AddCommMonoid M] {deg : X → M} {x : X} {k : M} :
    ι R x ∈ homog R deg k ↔ deg x = k := by
  refine ⟨fun h => ?_, fun h => h ▸ ι_mem_homog deg x⟩
  let f : FreeAlgebra R X →ₐ[R] AddMonoidAlgebra R M :=
    FreeAlgebra.lift R fun y => AddMonoidAlgebra.single (deg y) 1
  have hw : ∀ w : List X, f (w.map (ι R)).prod = AddMonoidAlgebra.single (w.map deg).sum 1 := by
    intro w
    induction w with
    | nil => simp [AddMonoidAlgebra.one_def]
    | cons a w ih => simp [ih, f, AddMonoidAlgebra.single_mul_single]
  have hf : ∀ p ∈ homog R deg k, ∃ r, f p = AddMonoidAlgebra.single k r := by
    intro p hp
    induction hp using Submodule.span_induction with
    | mem p hp =>
      obtain ⟨w, rfl, rfl⟩ := hp
      exact ⟨1, hw w⟩
    | zero => exact ⟨0, by simp⟩
    | add p q _ _ hp hq =>
      obtain ⟨r, hr⟩ := hp
      obtain ⟨s, hs⟩ := hq
      exact ⟨r + s, by rw [map_add, hr, hs, AddMonoidAlgebra.single_add]⟩
    | smul c p _ hp =>
      obtain ⟨r, hr⟩ := hp
      exact ⟨c * r, by rw [map_smul, hr, AddMonoidAlgebra.smul_single, smul_eq_mul]⟩
  obtain ⟨r, hr⟩ := hf _ h
  by_contra hne
  have := congrArg (fun z : AddMonoidAlgebra R M => z.coeff (deg x)) ((hw [x]).symm.trans
    ((by simp : f ([x].map (ι R)).prod = f (ι R x)).trans hr))
  simp [Ne.symm hne] at this

/-- Over the integers this is the source's notion: a graded chain map which, for some order of the
generators of its target, sends one generator to plus or minus its partner and a term in the other
partners, and every other generator to its partner. -/
theorem isElementaryIsomorphism_int_iff {deg : X → ℤ} {deg' : Y → ℤ}
    {D : FreeAlgebra ℤ X →ₗ[ℤ] FreeAlgebra ℤ X} {D' : FreeAlgebra ℤ Y →ₗ[ℤ] FreeAlgebra ℤ Y}
    {F : FreeAlgebra ℤ X →ₐ[ℤ] FreeAlgebra ℤ Y} :
    IsElementaryIsomorphism deg deg' D D' F ↔
      (∀ y, F (ι ℤ y) ∈ homog ℤ deg' (deg y)) ∧ (∀ p, F (D p) = D' (F p)) ∧
        ∃ (σ : X ≃ Y) (x : X), ∃ v ∈ Algebra.adjoin ℤ (ι ℤ '' {σ x}ᶜ),
          (F (ι ℤ x) = ι ℤ (σ x) + v ∨ F (ι ℤ x) = -ι ℤ (σ x) + v) ∧
            ∀ y, y ≠ x → F (ι ℤ y) = ι ℤ (σ y) := by
  classical
  constructor
  · rintro ⟨⟨σ, x, u, v, hσ, hv, hv', hx, hy⟩, hF⟩
    refine ⟨fun y => ?_, hF, σ, x, v, hv', ?_, hy⟩
    · by_cases h : y = x
      · rw [h, hx]
        exact add_mem (Submodule.smul_mem _ _ (hσ x ▸ ι_mem_homog deg' (σ x))) hv
      · rw [hy y h]
        exact hσ y ▸ ι_mem_homog deg' (σ y)
    · rcases Int.units_eq_one_or u with rfl | rfl <;> simp [hx, Algebra.smul_def]
  · rintro ⟨hd, hF, σ, x, v, hv, hx, hy⟩
    let f : FreeAlgebra ℤ Y →ₐ[ℤ] FreeAlgebra ℤ Y :=
      FreeAlgebra.lift ℤ fun y => if y = σ x then 0 else ι ℤ y
    have hfv : f v = v := apply_eq_self_of_mem_adjoin (fun y hy => by simp_all [f]) hv
    have hfx : f (ι ℤ (σ x)) = 0 := by simp [f]
    have hvd : v ∈ homog ℤ deg' (deg x) := by
      have h := map_mem_homog (deg' := deg') (F := f) (fun y => by
        by_cases h : y = σ x
        · simp [f, h]
        · simpa [f, h] using ι_mem_homog deg' y) (hd x)
      rcases hx with hx | hx <;> simpa [hx, hfv, hfx] using h
    have hσx : ι ℤ (σ x) ∈ homog ℤ deg' (deg x) := by
      have h := sub_mem (hd x) hvd
      rcases hx with hx | hx <;> simpa [hx] using h
    have hσ : ∀ y, deg' (σ y) = deg y := fun y => ι_mem_homog_iff.1 (by
      by_cases h : y = x
      · exact h ▸ hσx
      · exact hy y h ▸ hd y)
    rcases hx with hx | hx
    · exact ⟨⟨σ, x, 1, v, hσ, hvd, hv, by simp [hx, Algebra.smul_def], hy⟩, hF⟩
    · exact ⟨⟨σ, x, -1, v, hσ, hvd, hv, by simp [hx, Algebra.smul_def], hy⟩, hF⟩

/-- Over the integers this is the source's notion, the generators of the two algebras being the same
and in the same order: a graded chain map which sends one generator to plus or minus itself and a
term in the others, and fixes every other generator. -/
theorem isElementaryAutomorphism_int_iff {deg : X → ℤ}
    {D D' : FreeAlgebra ℤ X →ₗ[ℤ] FreeAlgebra ℤ X} {F : FreeAlgebra ℤ X →ₐ[ℤ] FreeAlgebra ℤ X} :
    IsElementaryAutomorphism deg D D' F ↔
      (∀ y, F (ι ℤ y) ∈ homog ℤ deg (deg y)) ∧ (∀ p, F (D p) = D' (F p)) ∧
        ∃ x, ∃ v ∈ Algebra.adjoin ℤ (ι ℤ '' {x}ᶜ),
          (F (ι ℤ x) = ι ℤ x + v ∨ F (ι ℤ x) = -ι ℤ x + v) ∧
            ∀ y, y ≠ x → F (ι ℤ y) = ι ℤ y := by
  classical
  constructor
  · rintro ⟨⟨x, u, v, hv, hv', hx, hy⟩, hF⟩
    refine ⟨fun y => ?_, hF, x, v, hv', ?_, hy⟩
    · by_cases h : y = x
      · rw [h, hx]
        exact add_mem (Submodule.smul_mem _ _ (ι_mem_homog deg x)) hv
      · rw [hy y h]
        exact ι_mem_homog deg y
    · rcases Int.units_eq_one_or u with rfl | rfl <;> simp [hx, Algebra.smul_def]
  · rintro ⟨hd, hF, x, v, hv, hx, hy⟩
    have hvd : v ∈ homog ℤ deg (deg x) := by
      have h := sub_mem (hd x) (neg_mem (ι_mem_homog deg x))
      have h' := sub_mem (hd x) (ι_mem_homog deg x)
      rcases hx with hx | hx
      · simpa [hx] using h'
      · simpa [hx] using h
    rcases hx with hx | hx
    · exact ⟨⟨x, 1, v, hvd, hv, by simp [hx, Algebra.smul_def], hy⟩, hF⟩
    · exact ⟨⟨x, -1, v, hvd, hv, by simp [hx, Algebra.smul_def], hy⟩, hF⟩

/-- An elementary isomorphism is a renaming of the generators that keeps their degrees, followed by
an elementary automorphism. -/
theorem isElementaryIsomorphism_iff_exists_rename {M : Type*} [AddCommMonoid M] {deg : X → M}
    {deg' : Y → M} {D : FreeAlgebra R X →ₗ[R] FreeAlgebra R X}
    {D' : FreeAlgebra R Y →ₗ[R] FreeAlgebra R Y} {F : FreeAlgebra R X →ₐ[R] FreeAlgebra R Y} :
    IsElementaryIsomorphism deg deg' D D' F ↔ ∃ σ : X ≃ Y, (∀ x, deg' (σ x) = deg x) ∧
      IsElementaryAutomorphism deg'
        ((rename R σ).toLinearMap ∘ₗ D ∘ₗ (rename R σ.symm).toLinearMap) D'
        (F.comp (rename R σ.symm)) := by
  constructor
  · rintro ⟨⟨σ, x, u, v, hσ, hv, hv', hx, hy⟩, hF⟩
    exact ⟨σ, hσ, ⟨σ x, u, v, by rwa [hσ], hv', by simp [hx], fun y hne => by
      simp [hy (σ.symm y) fun h => hne (by simp [← h])]⟩, fun p => by simp [hF]⟩
  · rintro ⟨σ, hσ, ⟨y, u, v, hv, hv', hy, hz⟩, hF⟩
    exact ⟨⟨σ, σ.symm y, u, v, hσ, by rwa [← hσ, σ.apply_symm_apply], by simpa using hv',
      by simpa using hy, fun z hne => by simpa using hz (σ z) fun h => hne (by simp [← h])⟩,
      fun p => by simpa using hF (rename R σ p)⟩

/-- An elementary automorphism is an elementary isomorphism. -/
theorem IsElementaryAutomorphism.isElementaryIsomorphism {M : Type*} [AddCommMonoid M]
    {deg : X → M} {D D' : FreeAlgebra R X →ₗ[R] FreeAlgebra R X}
    {F : FreeAlgebra R X →ₐ[R] FreeAlgebra R X} (h : IsElementaryAutomorphism deg D D' F) :
    IsElementaryIsomorphism deg deg D D' F :=
  let ⟨⟨x, u, v, h⟩, hF⟩ := h
  ⟨⟨Equiv.refl X, x, u, v, fun _ => rfl, h⟩, hF⟩

/-- To be a chain map is a condition on the generators alone. -/
theorem isElementaryIsomorphism_of_forall {deg : X → ℕ} {deg' : Y → ℕ} {d : X → FreeAlgebra R X}
    {d' : Y → FreeAlgebra R Y} {F : FreeAlgebra R X →ₐ[R] FreeAlgebra R Y} {σ : X ≃ Y}
    (hσ : ∀ y, deg' (σ y) = deg y) {x : X} (u : Rˣ) {v : FreeAlgebra R Y}
    (hv : v ∈ homog R deg' (deg x)) (hv' : v ∈ Algebra.adjoin R (ι R '' {σ x}ᶜ))
    (hx : F (ι R x) = (u : R) • ι R (σ x) + v) (hF : ∀ y, y ≠ x → F (ι R y) = ι R (σ y))
    (h : ∀ y, F (d y) = signedDer deg' d' (F (ι R y))) :
    IsElementaryIsomorphism deg deg' (signedDer deg d) (signedDer deg' d') F := by
  refine ⟨⟨σ, x, u, v, hσ, hv, hv', hx, hF⟩, fun p =>
    (intertwine (fun y => ?_) (fun y => (h y).symm) p).symm⟩
  by_cases hy : y = x
  · rw [hy, hx]
    exact add_mem (Submodule.smul_mem _ _ (hσ x ▸ ι_mem_homog deg' (σ x))) hv
  · rw [hF y hy]
    exact hσ y ▸ ι_mem_homog deg' (σ y)

/-- The same for elementary automorphisms. -/
theorem isElementaryAutomorphism_of_forall {deg : X → ℕ} {d d' : X → FreeAlgebra R X}
    {F : FreeAlgebra R X →ₐ[R] FreeAlgebra R X} {x : X} (u : Rˣ) {v : FreeAlgebra R X}
    (hv : v ∈ homog R deg (deg x)) (hv' : v ∈ Algebra.adjoin R (ι R '' {x}ᶜ))
    (hx : F (ι R x) = (u : R) • ι R x + v) (hF : ∀ y, y ≠ x → F (ι R y) = ι R y)
    (h : ∀ y, F (d y) = signedDer deg d' (F (ι R y))) :
    IsElementaryAutomorphism deg (signedDer deg d) (signedDer deg d') F :=
  ⟨⟨x, u, v, hv, hv', hx, hF⟩, (isElementaryIsomorphism_of_forall (σ := Equiv.refl X)
    (fun _ => rfl) u hv hv' hx hF h).2⟩

/-- The shear `x₁ ↦ u x₁ + x₀ x₀`, `x₀` of degree `1`, `x₁` of degree `2`. -/
private noncomputable def shear (u : Rˣ) : FreeAlgebra R (Fin 2) →ₐ[R] FreeAlgebra R (Fin 2) :=
  FreeAlgebra.lift R ![ι R 0, (u : R) • ι R 1 + ι R 0 * ι R 0]

/-- The shear carries `∂ x₁ = r x₀` to `∂ x₁ = r u⁻¹ x₀`. -/
theorem isElementaryAutomorphism_shear (u : Rˣ) (r : R) :
    IsElementaryAutomorphism ![1, 2] (signedDer ![1, 2] ![0, r • ι R 0])
      (signedDer ![1, 2] ![0, (r * (u⁻¹ : Rˣ)) • ι R 0]) (shear u) := by
  have h0 : ι R (0 : Fin 2) ∈ Algebra.adjoin R (ι R '' ({1}ᶜ : Set (Fin 2))) :=
    Algebra.subset_adjoin ⟨0, by simp, rfl⟩
  have h1 := mul_mem_homog (ι_mem_homog (R := R) ![1, 2] (0 : Fin 2))
    (ι_mem_homog (R := R) ![1, 2] (0 : Fin 2))
  refine isElementaryAutomorphism_of_forall (x := 1) u h1 (mul_mem h0 h0) (by simp [shear])
    (fun y hy => ?_) fun y => ?_
  · fin_cases y <;> simp_all [shear]
  · fin_cases y <;> simp [shear, signedDer_mul, smul_smul, mul_left_comm]

/-- In the knot algebra of the unknot, on `b`, `c` in degree `1` and `d`, `e` in degree `2`, the map
`c ↦ c - b` carries `∂ e = b + c` to `∂ e = c`. -/
theorem isElementaryAutomorphism_unknot :
    IsElementaryAutomorphism ![1, 1, 2, 2] (signedDer ![1, 1, 2, 2] ![0, 0, 0, ι R 0 + ι R 1])
      (signedDer ![1, 1, 2, 2] ![0, 0, 0, ι R 1])
      (FreeAlgebra.lift R ![ι R 0, ι R 1 - ι R 0, ι R 2, ι R 3]) := by
  have h0 : ι R (0 : Fin 4) ∈ Algebra.adjoin R (ι R '' ({1}ᶜ : Set (Fin 4))) :=
    Algebra.subset_adjoin ⟨0, by simp, rfl⟩
  refine isElementaryAutomorphism_of_forall (x := 1) 1 (neg_mem (ι_mem_homog ![1, 1, 2, 2] 0))
    (neg_mem h0) (by simp [sub_eq_add_neg]) (fun y hy => ?_) fun y => ?_
  · fin_cases y <;> simp_all
  · fin_cases y <;> simp

/-- In the braid algebra of `σ₁` on two strands, on `a₁₂`, `a₂₁` in degree `0` and `b₁₂`, `b₂₁` in
degree `1`, the exchange of the strands only permutes the generators. -/
theorem isElementaryIsomorphism_exchange :
    IsElementaryIsomorphism ![0, 0, 1, 1] ![0, 0, 1, 1]
      (signedDer ![0, 0, 1, 1] ![0, 0, ι R 0 - ι R 1, ι R 1 - ι R 0])
      (signedDer ![0, 0, 1, 1] ![0, 0, ι R 0 - ι R 1, ι R 1 - ι R 0])
      (FreeAlgebra.lift R ![ι R 1, ι R 0, ι R 3, ι R (2 : Fin 4)]) := by
  refine isElementaryIsomorphism_of_forall (σ := Equiv.swap 0 1 * Equiv.swap 2 3) (x := 0) ?_ 1
    (zero_mem _) (zero_mem _) ?_ (fun y hy => ?_) fun y => ?_
  · decide
  · simp [Equiv.swap_apply_def]
  · fin_cases y <;> simp [Equiv.swap_apply_def]
  · fin_cases y <;> simp

/-- An elementary automorphism matches each generator with itself: the exchange of the strands is
not one. -/
theorem not_isElementaryAutomorphism_exchange :
    ¬ IsElementaryAutomorphism ![0, 0, 1, 1]
      (signedDer ![0, 0, 1, 1] ![0, 0, ι ℤ 0 - ι ℤ 1, ι ℤ 1 - ι ℤ 0])
      (signedDer ![0, 0, 1, 1] ![0, 0, ι ℤ 0 - ι ℤ 1, ι ℤ 1 - ι ℤ 0])
      (FreeAlgebra.lift ℤ ![ι ℤ 1, ι ℤ 0, ι ℤ 3, ι ℤ (2 : Fin 4)]) := by
  rintro ⟨⟨x, u, v, -, -, -, h⟩, -⟩
  by_cases hx : x = 0
  · have := h 2 (by simp [hx])
    simp [ι_inj] at this
  · have := h 0 (Ne.symm hx)
    simp [ι_inj] at this

/-- A map that only renames the generators is elementary: it carries every differential to the one
with the new names. -/
theorem isElementaryIsomorphism_rename [Nonempty X] {deg : X → ℕ} {deg' : Y → ℕ} {σ : X ≃ Y}
    (hσ : ∀ y, deg' (σ y) = deg y) (d : X → FreeAlgebra R X) :
    IsElementaryIsomorphism deg deg' (signedDer deg d)
      (signedDer deg' fun y => rename R σ (d (σ.symm y))) (rename R σ) :=
  isElementaryIsomorphism_of_forall hσ (x := Classical.arbitrary X) 1 (zero_mem _) (zero_mem _)
    (by simp) (fun y _ => by simp) fun y => by simp

theorem isElementaryAutomorphism_id (deg : X → ℕ) (x : X)
    (D : FreeAlgebra R X →ₗ[R] FreeAlgebra R X) :
    IsElementaryAutomorphism deg D D (AlgHom.id R (FreeAlgebra R X)) :=
  ⟨⟨x, 1, 0, zero_mem _, zero_mem _, by simp, fun y _ => rfl⟩, fun _ => rfl⟩

/-- The names and the order of the generators are immaterial: other names for those of the source
and of the target keep a map elementary, for the differentials renamed accordingly. -/
theorem IsElementaryIsomorphism.rename_comp {X' Y' M : Type*} [AddCommMonoid M] {deg : X → M}
    {deg' : Y → M} {D : FreeAlgebra R X →ₗ[R] FreeAlgebra R X}
    {D' : FreeAlgebra R Y →ₗ[R] FreeAlgebra R Y} {E : FreeAlgebra R X →ₐ[R] FreeAlgebra R Y}
    (h : IsElementaryIsomorphism deg deg' D D' E) (σ : X' ≃ X) (τ : Y ≃ Y') :
    IsElementaryIsomorphism (deg ∘ σ) (deg' ∘ τ.symm)
      ((rename R σ.symm).toLinearMap ∘ₗ D ∘ₗ (rename R σ).toLinearMap)
      ((rename R τ).toLinearMap ∘ₗ D' ∘ₗ (rename R τ.symm).toLinearMap)
      ((rename R τ).comp (E.comp (rename R σ))) := by
  obtain ⟨⟨π, x, u, v, hπ, hv, hv', hx, hy⟩, hE⟩ := h
  refine ⟨⟨σ.trans (π.trans τ), σ.symm x, u, rename R τ v, fun y => by simp [hπ], ?_, ?_,
    by simp [hx], fun y hne => ?_⟩, fun p => ?_⟩
  · rw [Function.comp_apply, σ.apply_symm_apply]
    exact map_mem_homog (fun y => by simpa using ι_mem_homog (R := R) (deg' ∘ τ.symm) (τ y)) hv
  · exact rename_mem_adjoin (fun y hy => by simpa using hy) hv'
  · simp [hy (σ y) fun h => hne (by simp [← h])]
  · simp [hE]

/-- An elementary isomorphism is a chain map: the identity does not carry `∂ e = 1` to
`∂ e = 0`. -/
theorem not_isElementaryIsomorphism_chain :
    ¬ IsElementaryIsomorphism (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 1)
      (signedDer (fun _ : Fin 1 => 1) fun _ => (1 : FreeAlgebra ℤ (Fin 1))) 0
      (AlgHom.id ℤ (FreeAlgebra ℤ (Fin 1))) := fun h => by
  simpa using h.2 (ι ℤ 0)

/-- Degrees count: the exchange of a generator of degree `0` and one of degree `1` is not
elementary. -/
theorem not_isElementaryIsomorphism_swap_degree :
    ¬ IsElementaryIsomorphism ![0, 1] ![0, 1] 0 0
      (FreeAlgebra.lift ℤ ![ι ℤ 1, ι ℤ (0 : Fin 2)]) := by
  rintro ⟨⟨σ, x, u, v, hσ, -, -, -, h⟩, -⟩
  have key : ∀ a b : Fin 2, (![0, 1] : Fin 2 → ℕ) a = ![0, 1] b → a = b := by decide
  by_cases hx : x = 0
  · have := h 1 (by simp [hx])
    simp [key _ _ (hσ 1), ι_inj] at this
  · have := h 0 (Ne.symm hx)
    simp [key _ _ (hσ 0), ι_inj] at this

/-- The coefficient is a unit in every order of the generators: the exchange `x ↦ 2 y`, `y ↦ x` is
not invertible over `ℤ`, so not elementary. -/
theorem not_isElementaryIsomorphism_swap_double :
    ¬ IsElementaryIsomorphism (fun _ : Fin 2 => 0) (fun _ : Fin 2 => 0) 0 0
      (FreeAlgebra.lift ℤ ![(2 : ℤ) • ι ℤ 1, ι ℤ (0 : Fin 2)]) := by
  rintro ⟨⟨σ, x, u, v, -, -, hv, hx, h⟩, -⟩
  by_cases h0 : x = 0
  · subst h0
    have h1 : σ 1 = 0 := ((ι_inj (R := ℤ) _ _).1 (by simpa using h 1 (by decide))).symm
    have h2 : σ 0 = 1 := by
      have : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
      rw [h1] at this
      omega
    rw [h2] at hv hx
    have hv0 : FreeAlgebra.lift ℤ ![(0 : ℤ), 1] v = FreeAlgebra.lift ℤ ![(0 : ℤ), 0] v := by
      have : Algebra.adjoin ℤ (ι ℤ '' ({1}ᶜ : Set (Fin 2))) ≤ AlgHom.equalizer
          (FreeAlgebra.lift ℤ ![(0 : ℤ), 1]) (FreeAlgebra.lift ℤ ![(0 : ℤ), 0]) :=
        Algebra.adjoin_le (by rintro _ ⟨y, hy, rfl⟩; fin_cases y <;> simp_all)
      exact this hv
    have e := congrArg (FreeAlgebra.lift ℤ ![(0 : ℤ), 1]) hx
    have e' := congrArg (FreeAlgebra.lift ℤ ![(0 : ℤ), 0]) hx
    simp [map_ofNat] at e e'
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp at e <;> omega
  · have := congrArg (FreeAlgebra.lift ℤ fun _ : Fin 2 => (1 : ℤ)) (h 0 (Ne.symm h0))
    simp [map_ofNat] at this

/-- Doubling is not invertible, so not elementary over `ℤ`. -/
theorem not_isElementaryIsomorphism_double :
    ¬ IsElementaryIsomorphism (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 0) 0 0
      (FreeAlgebra.lift ℤ fun i : Fin 1 => (2 : ℤ) • ι ℤ i) := by
  rintro ⟨⟨σ, x, u, v, -, -, hv, h, -⟩, -⟩
  have hx : ({σ x}ᶜ : Set (Fin 1)) = ∅ := by ext y; simp [Subsingleton.elim y (σ x)]
  rw [hx, Set.image_empty, Algebra.adjoin_empty, Algebra.mem_bot] at hv
  obtain ⟨c, rfl⟩ := hv
  have h0 := congrArg (FreeAlgebra.lift ℤ fun _ : Fin 1 => (0 : ℤ)) h
  have h1 := congrArg (FreeAlgebra.lift ℤ fun _ : Fin 1 => (1 : ℤ)) h
  simp [map_ofNat] at h0 h1
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [← h0] at h1

/-- The added term has the degree of the moved generator: `x ↦ x + y` with `x` in degree `1` and
`y` in degree `0` is not elementary. -/
theorem not_isElementaryIsomorphism_degree :
    ¬ IsElementaryIsomorphism ![1, 0] ![1, 0] 0 0
      (FreeAlgebra.lift ℤ ![ι ℤ 0 + ι ℤ 1, ι ℤ (1 : Fin 2)]) := by
  rintro ⟨⟨σ, x, u, v, hσ, hv, -, h, h'⟩, -⟩
  have key : ∀ a b : Fin 2, (![1, 0] : Fin 2 → ℕ) a = ![1, 0] b → a = b := by decide
  rw [key _ _ (hσ x)] at h
  fin_cases x
  · have h1 := congrArg (parity ℤ ![1, 0]) h
    rw [map_add, map_smul, parity_of_mem_homog hv] at h1
    have e := congrArg (FreeAlgebra.lift ℤ ![(0 : ℤ), 1]) h
    have e1 := congrArg (FreeAlgebra.lift ℤ ![(0 : ℤ), 1]) h1
    simp at e e1
    omega
  · simpa [key _ _ (hσ 0)] using congrArg (FreeAlgebra.lift ℤ ![(0 : ℤ), 1]) (h' 0 (by decide))

/-- An elementary isomorphism changes one generator only: `x ↦ x + z`, `y ↦ y + z` is not
elementary. -/
theorem not_isElementaryIsomorphism_two :
    ¬ IsElementaryIsomorphism (fun _ : Fin 3 => 0) (fun _ : Fin 3 => 0) 0 0
      (FreeAlgebra.lift ℤ ![ι ℤ 0 + ι ℤ 2, ι ℤ 1 + ι ℤ 2, ι ℤ (2 : Fin 3)]) := by
  rintro ⟨⟨σ, x, u, v, -, -, -, -, h⟩, -⟩
  by_cases hx : x = 0
  · have := congrArg (FreeAlgebra.lift ℤ fun _ : Fin 3 => (1 : ℤ)) (h 1 (by simp [hx]))
    simp at this
  · have := congrArg (FreeAlgebra.lift ℤ fun _ : Fin 3 => (1 : ℤ)) (h 0 (Ne.symm hx))
    simp at this

/-- An elementary automorphism is a chain map: the identity does not carry `∂ e = 1` to
`∂ e = 0`. -/
theorem not_isElementaryAutomorphism_chain :
    ¬ IsElementaryAutomorphism (fun _ : Fin 1 => 1)
      (signedDer (fun _ : Fin 1 => 1) fun _ => (1 : FreeAlgebra ℤ (Fin 1))) 0
      (AlgHom.id ℤ (FreeAlgebra ℤ (Fin 1))) := fun h =>
  not_isElementaryIsomorphism_chain h.isElementaryIsomorphism

/-- Doubling is no elementary automorphism over `ℤ`. -/
theorem not_isElementaryAutomorphism_double :
    ¬ IsElementaryAutomorphism (fun _ : Fin 1 => 0) 0 0
      (FreeAlgebra.lift ℤ fun i : Fin 1 => (2 : ℤ) • ι ℤ i) := fun h =>
  not_isElementaryIsomorphism_double h.isElementaryIsomorphism

/-- The term added by an elementary automorphism has the degree of the moved generator. -/
theorem not_isElementaryAutomorphism_degree :
    ¬ IsElementaryAutomorphism ![1, 0] 0 0
      (FreeAlgebra.lift ℤ ![ι ℤ 0 + ι ℤ 1, ι ℤ (1 : Fin 2)]) := fun h =>
  not_isElementaryIsomorphism_degree h.isElementaryIsomorphism

/-- An elementary automorphism changes one generator only: `x ↦ x + z`, `y ↦ y + z` is not one. -/
theorem not_isElementaryAutomorphism_two :
    ¬ IsElementaryAutomorphism (fun _ : Fin 3 => 0) 0 0
      (FreeAlgebra.lift ℤ ![ι ℤ 0 + ι ℤ 2, ι ℤ 1 + ι ℤ 2, ι ℤ (2 : Fin 3)]) := fun h =>
  not_isElementaryIsomorphism_two h.isElementaryIsomorphism

/-- Elementary isomorphisms are isomorphisms: the inverse is elementary too, from the second
differential to the first. -/
theorem IsElementaryIsomorphism.exists_inverse {M : Type*} [AddCommMonoid M] {deg : X → M}
    {deg' : Y → M} {D : FreeAlgebra R X →ₗ[R] FreeAlgebra R X}
    {D' : FreeAlgebra R Y →ₗ[R] FreeAlgebra R Y} {E : FreeAlgebra R X →ₐ[R] FreeAlgebra R Y}
    (h : IsElementaryIsomorphism deg deg' D D' E) :
    ∃ G, IsElementaryIsomorphism deg' deg D' D G ∧ E.comp G = .id R _ ∧ G.comp E = .id R _ := by
  classical
  obtain ⟨⟨σ, x, u, v, hσ, hv, hv', hx, hy⟩, hE⟩ := h
  have hσ' : ∀ y, deg (σ.symm y) = deg' y := fun y => by rw [← hσ, σ.apply_symm_apply]
  let G : FreeAlgebra R Y →ₐ[R] FreeAlgebra R X := FreeAlgebra.lift R fun y =>
    if y = σ x then ((u⁻¹ : Rˣ) : R) • ι R x + -(((u⁻¹ : Rˣ) : R) • rename R σ.symm v)
    else ι R (σ.symm y)
  have hG : ∀ y, y ≠ σ x → G (ι R y) = ι R (σ.symm y) := fun y hy => by simp [G, hy]
  have hGv : G v = rename R σ.symm v := by
    have h : Algebra.adjoin R (ι R '' {σ x}ᶜ) ≤ AlgHom.equalizer G (rename R σ.symm) :=
      Algebra.adjoin_le (by rintro _ ⟨y, hy, rfl⟩; simpa using hG y hy)
    exact h hv'
  have hEv : E (rename R σ.symm v) = v := by
    have h : Algebra.adjoin R (ι R '' {σ x}ᶜ) ≤
        AlgHom.equalizer (E.comp (rename R σ.symm)) (AlgHom.id R _) :=
      Algebra.adjoin_le (by
        rintro _ ⟨y, hne, rfl⟩
        have : σ.symm y ≠ x := fun h => hne (by simp [← h])
        simp [hy _ this])
    exact h hv'
  have hEG : E.comp G = .id R _ := by
    ext y
    by_cases h : y = σ x
    · subst h
      simp [G, hx, hEv, smul_add, smul_smul]
    · have : σ.symm y ≠ x := fun h' => h (by simp [← h'])
      simp [hG y h, hy _ this]
  have hGE : G.comp E = .id R _ := by
    ext y
    by_cases h : y = x
    · subst h
      simp [hx, hGv]
      simp [G, smul_add, smul_smul]
    · simp [hy y h, hG (σ y) fun h' => h (σ.injective h')]
  refine ⟨G, ⟨⟨σ.symm, σ x, u⁻¹, -(((u⁻¹ : Rˣ) : R) • rename R σ.symm v), hσ', ?_, ?_,
    by simp [G], hG⟩, fun p => ?_⟩, hEG, hGE⟩
  · rw [hσ]
    exact neg_mem (Submodule.smul_mem _ _ (map_mem_homog (fun y => by
      simpa [hσ'] using ι_mem_homog (R := R) deg (σ.symm y)) hv))
  · exact neg_mem (Subalgebra.smul_mem _ (rename_mem_adjoin
      (fun y hy => by simpa [Equiv.symm_apply_eq] using hy) hv') _)
  · have h := hE (G p)
    rw [← AlgHom.comp_apply E G, hEG, AlgHom.id_apply] at h
    rw [← h, ← AlgHom.comp_apply, hGE, AlgHom.id_apply]

/-- An elementary automorphism in natural degrees is a tame map. -/
theorem IsElementaryAutomorphism.mem_tame {deg : X → ℕ}
    {D D' : FreeAlgebra R X →ₗ[R] FreeAlgebra R X} {E : FreeAlgebra R X →ₐ[R] FreeAlgebra R X}
    (h : IsElementaryAutomorphism deg D D' E) : E ∈ tame R deg :=
  IsElem.mem_tame h.1

/-- One elementary automorphism more gives a composite. -/
theorem IsElementaryComposite.step {deg : X → ℕ}
    {D D' D'' : FreeAlgebra R X →ₗ[R] FreeAlgebra R X} {E G : FreeAlgebra R X →ₐ[R] FreeAlgebra R X}
    (hE : IsElementaryAutomorphism deg D' D'' E) (h : IsElementaryComposite deg D D' G) :
    IsElementaryComposite deg D D'' (E * G) :=
  Relation.ReflTransGen.tail h ⟨E, hE, rfl⟩

/-- An elementary map of graded algebras carries every differential to one for which it is a chain
map. -/
theorem exists_isElementaryAutomorphism {deg : X → ℕ}
    {E : FreeAlgebra R X →ₐ[R] FreeAlgebra R X} (hE : IsElem deg E) (d : X → FreeAlgebra R X) :
    ∃ d' : X → FreeAlgebra R X,
      IsElementaryAutomorphism deg (signedDer deg d) (signedDer deg d') E := by
  obtain ⟨G, hG, hEG, hGE⟩ := exists_tame_inverse hE.mem_tame
  obtain ⟨x, u, v, h⟩ := hE
  refine ⟨fun y => E (signedDer deg d (G (ι R y))), ⟨x, u, v, h⟩, fun p => ?_⟩
  have key : ∀ q, signedDer deg d (G q) =
      G (signedDer deg (fun y => E (signedDer deg d (G (ι R y)))) q) :=
    intertwine (tame_mem_homog hG) fun y => by
      rw [← AlgHom.mul_apply, hGE, AlgHom.one_apply]
  have h := key (E p)
  rw [← AlgHom.mul_apply G E, hGE, AlgHom.one_apply] at h
  rw [h, ← AlgHom.mul_apply, hEG, AlgHom.one_apply]

theorem isTameIsomorphism_relabel (deg : X → ℕ) (σ : Y ≃ X) :
    IsTameIsomorphism (deg ∘ σ) deg 0 0
      (FreeAlgebra.lift R fun y => ι R (σ y) : FreeAlgebra R Y →ₐ[R] FreeAlgebra R X) :=
  ⟨σ, 0, 1, fun _ => rfl, fun _ => map_zero _, .refl, AlgHom.ext fun _ => rfl⟩

/-- Renaming the generators in a composite of elementary automorphisms. -/
theorem IsElementaryComposite.rename_comp {M : Type*} [AddCommMonoid M] {deg : X → M}
    {D D' : FreeAlgebra R X →ₗ[R] FreeAlgebra R X} {G : FreeAlgebra R X →ₐ[R] FreeAlgebra R X}
    (h : IsElementaryComposite deg D D' G) {σ : X ≃ X} (hσ : ∀ x, deg (σ x) = deg x) :
    IsElementaryComposite deg ((rename R σ).toLinearMap ∘ₗ D ∘ₗ (rename R σ.symm).toLinearMap)
      ((rename R σ).toLinearMap ∘ₗ D' ∘ₗ (rename R σ.symm).toLinearMap)
      (((rename R σ).comp G).comp (rename R σ.symm)) := by
  unfold IsElementaryComposite at h ⊢
  let f : (FreeAlgebra R X →ₗ[R] FreeAlgebra R X) × (FreeAlgebra R X →ₐ[R] FreeAlgebra R X) →
      (FreeAlgebra R X →ₗ[R] FreeAlgebra R X) × (FreeAlgebra R X →ₐ[R] FreeAlgebra R X) := fun s =>
    ((rename R σ).toLinearMap ∘ₗ s.1 ∘ₗ (rename R σ.symm).toLinearMap,
      ((rename R σ).comp s.2).comp (rename R σ.symm))
  have h1 : f (D, 1) = ((rename R σ).toLinearMap ∘ₗ D ∘ₗ (rename R σ.symm).toLinearMap, 1) :=
    Prod.ext rfl (AlgHom.ext fun p => by simp [f])
  rw [← h1]
  refine h.lift f fun s t ⟨E, ⟨⟨x, u, v, hv, hv', hx, hy⟩, hE⟩, he⟩ =>
    ⟨((rename R σ).comp E).comp (rename R σ.symm), ⟨⟨σ x, u, rename R σ v, ?_,
      rename_mem_adjoin (fun y hy => by simpa using hy) hv', by simp [hx], fun y hne => by
        simp [hy (σ.symm y) fun h => hne (by simp [← h])]⟩, fun p => by simp [f, hE]⟩,
      AlgHom.ext fun p => by simp [f, he]⟩
  rw [hσ]
  exact map_mem_homog (fun y => by simpa [hσ] using ι_mem_homog (R := R) deg (σ y)) hv

/-- A tame isomorphism between algebras on the same graded generators is a composite of elementary
isomorphisms between such algebras, as the source defines it. -/
theorem isTameIsomorphism_iff_isElementaryIsomorphism {M : Type*} [AddCommMonoid M] {deg : X → M}
    {D D' : FreeAlgebra R X →ₗ[R] FreeAlgebra R X} {F : FreeAlgebra R X →ₐ[R] FreeAlgebra R X} :
    IsTameIsomorphism deg deg D D' F ↔ Relation.ReflTransGen
      (fun s t : (FreeAlgebra R X →ₗ[R] FreeAlgebra R X) × (FreeAlgebra R X →ₐ[R] FreeAlgebra R X) =>
        ∃ E, IsElementaryIsomorphism deg deg s.1 t.1 E ∧ t.2 = E * s.2) (D, 1) (D', F) := by
  constructor
  · rintro ⟨σ, D₀, G, hσ, hD, hG, rfl⟩
    let P : FreeAlgebra R X →ₐ[R] FreeAlgebra R X := FreeAlgebra.lift R fun x => ι R (σ x)
    have hG' : Relation.ReflTransGen
        (fun s t : (FreeAlgebra R X →ₗ[R] FreeAlgebra R X) ×
            (FreeAlgebra R X →ₐ[R] FreeAlgebra R X) =>
          ∃ E, IsElementaryIsomorphism deg deg s.1 t.1 E ∧ t.2 = E * s.2) (D₀, 1 * P) (D', G * P) :=
      hG.lift (fun s => (s.1, s.2 * P)) fun s t ⟨E, hE, h⟩ =>
        ⟨E, hE.isElementaryIsomorphism, by simp [h, mul_assoc]⟩
    rcases isEmpty_or_nonempty X with hX | ⟨⟨x⟩⟩
    · have hP : P = 1 := by ext x; exact hX.elim x
      obtain rfl : D = D₀ := LinearMap.ext fun p => by
        have h : P (D p) = D₀ (P p) := hD p
        simpa [hP] using h
      rw [hP, mul_one, mul_one] at hG'
      change Relation.ReflTransGen _ _ (D', G * P)
      rwa [hP, mul_one]
    · exact hG'.head ⟨P, ⟨⟨σ, x, 1, 0, hσ, zero_mem _, zero_mem _, by simp [P], fun y _ => by
        simp [P]⟩, hD⟩, by simp⟩
  · intro h
    have key : ∀ s, Relation.ReflTransGen (fun s t : (FreeAlgebra R X →ₗ[R] FreeAlgebra R X) ×
        (FreeAlgebra R X →ₐ[R] FreeAlgebra R X) =>
          ∃ E, IsElementaryIsomorphism deg deg s.1 t.1 E ∧ t.2 = E * s.2) (D, 1) s →
        IsTameIsomorphism deg deg D s.1 s.2 := by
      intro s hs
      induction hs with
      | refl =>
        have hid : FreeAlgebra.lift R (fun x : X => ι R ((Equiv.refl X) x)) = AlgHom.id R _ := by
          ext; simp
        exact ⟨Equiv.refl X, D, 1, fun _ => rfl, fun p => by rw [hid]; rfl, .refl, by rw [hid]; rfl⟩
      | @tail s t _ hstep ih =>
        obtain ⟨E, hE, he⟩ := hstep
        obtain ⟨σ, D₀, G, hσ, hD, hG, hs⟩ := ih
        obtain ⟨τ, hτ, hE⟩ := isElementaryIsomorphism_iff_exists_rename.1 hE
        refine ⟨σ.trans τ, (rename R τ).toLinearMap ∘ₗ D₀ ∘ₗ (rename R τ.symm).toLinearMap,
          E.comp (rename R τ.symm) * ((rename R τ).comp G).comp (rename R τ.symm),
          fun x => by simp [hτ, hσ], fun p => ?_,
          Relation.ReflTransGen.tail (hG.rename_comp hτ) ⟨_, hE, rfl⟩, ?_⟩
        · have h := hD p
          change rename R σ (D p) = D₀ (rename R σ p) at h
          change rename R (τ ∘ σ) (D p) =
            rename R τ (D₀ (rename R τ.symm (rename R (τ ∘ σ) p)))
          rw [← rename_rename, ← rename_rename, rename_symm_rename, h]
        · refine he.trans (AlgHom.ext fun p => ?_)
          change E (s.2 p) = E (rename R τ.symm (rename R τ (G (rename R τ.symm
            (rename R (τ ∘ σ) p)))))
          rw [← rename_rename, rename_symm_rename, rename_symm_rename, hs]
          rfl
    exact key _ h

theorem isTameIsomorphism_shear_shear (u u' : Rˣ) :
    IsTameIsomorphism ![1, 2] ![1, 2] 0 0 ((shear u).comp (shear u')) := by
  have h : ∀ u : Rˣ, IsElementaryAutomorphism ![1, 2] 0 0 (shear u) := fun u =>
    ⟨(isElementaryAutomorphism_shear u 0).1, by simp⟩
  exact ⟨Equiv.refl _, 0, shear u * (shear u' * 1), fun _ => rfl, by simp,
    (IsElementaryComposite.step (h u) (IsElementaryComposite.step (h u') .refl)), by ext; simp⟩

/-- A tame isomorphism is a chain map. -/
theorem IsTameIsomorphism.map_differential {M : Type*} [AddCommMonoid M] {deg : X → M}
    {deg' : Y → M} {D : FreeAlgebra R X →ₗ[R] FreeAlgebra R X}
    {D' : FreeAlgebra R Y →ₗ[R] FreeAlgebra R Y} {F : FreeAlgebra R X →ₐ[R] FreeAlgebra R Y}
    (h : IsTameIsomorphism deg deg' D D' F) (p : FreeAlgebra R X) : F (D p) = D' (F p) := by
  obtain ⟨σ, D₀, G, -, hσ, hG, rfl⟩ := h
  simp only [AlgHom.comp_apply, hσ]
  generalize FreeAlgebra.lift R (fun x => ι R (σ x)) p = q
  clear hσ
  have key : ∀ s, Relation.ReflTransGen
      (fun s t : (FreeAlgebra R Y →ₗ[R] FreeAlgebra R Y) × (FreeAlgebra R Y →ₐ[R] FreeAlgebra R Y) =>
        ∃ E, IsElementaryAutomorphism deg' s.1 t.1 E ∧ t.2 = E * s.2) (D₀, 1) s →
      ∀ q, s.2 (D₀ q) = s.1 (s.2 q) := by
    intro s hs
    induction hs with
    | refl => exact fun q => rfl
    | tail _ hstep ih =>
      obtain ⟨E, hE, he⟩ := hstep
      intro q
      simp only [he, AlgHom.mul_apply, ih q, hE.2]
  exact key _ hG q

/-- A tame isomorphism keeps the numbers of generators in each degree. -/
theorem IsTameIsomorphism.card_eq {deg : X → ℕ} {deg' : Y → ℕ}
    {D : FreeAlgebra R X →ₗ[R] FreeAlgebra R X} {D' : FreeAlgebra R Y →ₗ[R] FreeAlgebra R Y}
    {F : FreeAlgebra R X →ₐ[R] FreeAlgebra R Y} (h : IsTameIsomorphism deg deg' D D' F) (k : ℕ) :
    Nat.card {x // deg x = k} = Nat.card {y // deg' y = k} := by
  obtain ⟨σ, -, -, hσ, -⟩ := h
  exact Nat.card_congr (σ.subtypeEquiv fun x => by rw [hσ])

/-- A tame isomorphism has an inverse which respects degrees. -/
theorem IsTameIsomorphism.exists_inverse {deg : X → ℕ} {deg' : Y → ℕ}
    {D : FreeAlgebra R X →ₗ[R] FreeAlgebra R X} {D' : FreeAlgebra R Y →ₗ[R] FreeAlgebra R Y}
    {F : FreeAlgebra R X →ₐ[R] FreeAlgebra R Y} (h : IsTameIsomorphism deg deg' D D' F) :
    (∀ x, F (ι R x) ∈ homog R deg' (deg x)) ∧
      ∃ G : FreeAlgebra R Y →ₐ[R] FreeAlgebra R X, (∀ y, G (ι R y) ∈ homog R deg (deg' y)) ∧
        (∀ q, F (G q) = q) ∧ ∀ p, G (F p) = p := by
  obtain ⟨σ, D₀, T, hσ, -, hT, rfl⟩ := h
  have key : ∀ s, Relation.ReflTransGen
      (fun s t : (FreeAlgebra R Y →ₗ[R] FreeAlgebra R Y) × (FreeAlgebra R Y →ₐ[R] FreeAlgebra R Y) =>
        ∃ E, IsElementaryAutomorphism deg' s.1 t.1 E ∧ t.2 = E * s.2) (D₀, 1) s →
      s.2 ∈ tame R deg' := by
    intro s hs
    induction hs with
    | refl => exact one_mem _
    | tail _ hstep ih =>
      obtain ⟨E, hE, he⟩ := hstep
      rw [he]
      exact mul_mem hE.mem_tame ih
  have hmem : T ∈ tame R deg' := key _ hT
  obtain ⟨T', hT', h1, h2⟩ := exists_tame_inverse hmem
  have hσ' : ∀ y, deg (σ.symm y) = deg' y := fun y => by rw [← hσ, σ.apply_symm_apply]
  refine ⟨fun x => ?_, (rename R σ.symm).comp T', fun y => ?_, fun q => ?_, fun p => ?_⟩
  · simpa [← hσ x] using tame_mem_homog hmem (σ x)
  · exact rename_mem_homog hσ' (tame_mem_homog hT' y)
  · change T (rename R σ (rename R σ.symm (T' q))) = q
    have e : rename R σ (rename R σ.symm (T' q)) = T' q := by
      simp
    rw [e, ← AlgHom.mul_apply, h1, AlgHom.one_apply]
  · change rename R σ.symm (T' (T (rename R σ p))) = p
    rw [← AlgHom.mul_apply, h2, AlgHom.one_apply, rename_symm_rename]

/-- Homology is invariant under tame isomorphism, degree by degree. -/
theorem IsTameIsomorphism.homologyEquiv {deg : X → ℕ} {deg' : Y → ℕ} {d : X → FreeAlgebra R X}
    {d' : Y → FreeAlgebra R Y} {F : FreeAlgebra R X →ₐ[R] FreeAlgebra R Y}
    (h : IsTameIsomorphism deg deg' (signedDer deg d) (signedDer deg' d') F) :
    ∃ φ : Homology deg d ≃ₐ[R] Homology deg' d',
      ∀ k, (homologyDegree deg d k).map φ.toLinearMap = homologyDegree deg' d' k := by
  obtain ⟨hFd, G, hGd, hFG, hGF⟩ := h.exists_inverse
  have hF : ∀ p, signedDer deg' d' (F p) = F (signedDer deg d p) := fun p =>
    (h.map_differential p).symm
  exact HomologyEquiv.of_inverse F G hF
    (fun q => by rw [← hGF (signedDer deg d (G q)), ← hF, hFG]) hFd hGd
    (fun a _ => by rw [hGF, sub_self]; exact zero_mem _)
    fun a _ => by rw [hFG, sub_self]; exact zero_mem _

/-- A tame isomorphism between differentials which are not zero: the shear followed by another,
from `∂ x₁ = x₀` in degrees `1`, `2` to the differentials that it carries it to. -/
theorem exists_isTameIsomorphism_of_shears (u u' : Rˣ) :
    ∃ d' : Fin 2 → FreeAlgebra R (Fin 2),
      IsTameIsomorphism ![1, 2] ![1, 2] (signedDer ![1, 2] ![0, ι R 0]) (signedDer ![1, 2] d')
        ((shear u).comp (shear u')) := by
  have h₁ := isElementaryAutomorphism_shear u' 1
  rw [one_smul] at h₁
  refine ⟨_, Equiv.refl _, signedDer ![1, 2] ![0, ι R 0], shear u * (shear u' * 1), fun _ => rfl,
    fun p => ?_, IsElementaryComposite.step (isElementaryAutomorphism_shear u _)
      (IsElementaryComposite.step h₁ .refl), ?_⟩
  · rw [show FreeAlgebra.lift R (fun x : Fin 2 => ι R ((Equiv.refl _) x)) =
      AlgHom.id R (FreeAlgebra R (Fin 2)) by ext; simp]
    rfl
  · ext i; simp

theorem not_isTameIsomorphism_of_degree (F : FreeAlgebra R (Fin 1) →ₐ[R] FreeAlgebra R (Fin 1)) :
    ¬ IsTameIsomorphism (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 1) 0 0 F := by
  rintro ⟨σ, -, -, hσ, -⟩
  exact absurd (hσ 0) (by norm_num)

theorem stabilisation_values (deg : X → ℕ) (d : X → FreeAlgebra R X) {m : ℕ} (k : Fin m → ℤ)
    (x : X) (i : Fin m) :
    stabilisation deg d k (ι R (Sum.inl x)) =
        FreeAlgebra.lift R (fun y => ι R (Sum.inl y)) (d x) ∧
      stabilisation deg d k (ι R (Sum.inr (Sum.inl i))) = ι R (Sum.inr (Sum.inr i)) ∧
      stabilisation deg d k (ι R (Sum.inr (Sum.inr i))) = 0 ∧
      stabilisationDegree deg k (Sum.inl x) = deg x ∧
      stabilisationDegree deg k (Sum.inr (Sum.inl i)) = k i + 1 ∧
      stabilisationDegree deg k (Sum.inr (Sum.inr i)) = k i := by
  simp [stabilisation, stabilisationDegree]

/-- One pair `e ↦ f` with `f` in degree `0` puts `e` in degree `1`. -/
theorem stabilisationDegree_one_pair :
    stabilisationDegree (fun _ : Fin 1 => 5) (fun _ : Fin 1 => 0) (Sum.inr (Sum.inl 0)) = 1 ∧
      stabilisationDegree (fun _ : Fin 1 => 5) (fun _ : Fin 1 => 0) (Sum.inr (Sum.inr 0)) = 0 ∧
      stabilisationDegree (fun _ : Fin 1 => 5) (fun _ : Fin 1 => 0) (Sum.inl 0) = 5 :=
  ⟨rfl, rfl, rfl⟩

theorem stabilisation_leibniz (deg : X → ℕ) (d : X → FreeAlgebra R X) {m : ℕ} (k : Fin m → ℕ)
    (i j : Fin m) :
    stabilisation deg d (fun i => (k i : ℤ))
        (ι R (Sum.inr (Sum.inl i)) * ι R (Sum.inr (Sum.inl j))) =
      (-1 : R) ^ (k i + 1) • (ι R (Sum.inr (Sum.inl i)) * ι R (Sum.inr (Sum.inr j))) +
        ι R (Sum.inr (Sum.inr i)) * ι R (Sum.inr (Sum.inl j)) := by
  rw [stabilisation_intCast]
  rw [signedDer_mul_of_mem (ι_mem_homog _ (Sum.inr (Sum.inl i) : X ⊕ (Fin m ⊕ Fin m)))]
  simp [stabDeg, stabGen]

/-- A pair may sit in negative degree: with `f` in degree `-1` the generator `e` has degree `0`,
so `∂ (e e) = e f + f e`, and `f` is odd, so `∂ (f e) = -(f f)`. -/
theorem stabilisation_negative_degree (d : Fin 0 → FreeAlgebra R (Fin 0)) :
    let k : Fin 1 → ℤ := fun _ => -1
    let e : FreeAlgebra R (Fin 0 ⊕ (Fin 1 ⊕ Fin 1)) := ι R (Sum.inr (Sum.inl 0))
    let f : FreeAlgebra R (Fin 0 ⊕ (Fin 1 ⊕ Fin 1)) := ι R (Sum.inr (Sum.inr 0))
    stabilisationDegree (fun z : Fin 0 => z.elim0) k (Sum.inr (Sum.inl 0)) = 0 ∧
      stabilisation (fun z : Fin 0 => z.elim0) d k (e * e) = e * f + f * e ∧
      stabilisation (fun z : Fin 0 => z.elim0) d k (f * e) = -(f * f) := by
  intro k e f
  simp [k, e, f, stabilisation, stabilisationDegree, signedDer_mul]

/-- The differential of a stabilisation lowers degrees by one. -/
theorem stabilisation_mem_homog {deg : X → ℕ} {d : X → FreeAlgebra R X}
    (hd : ∀ x, d x ∈ homog R (fun y => (deg y : ℤ)) ((deg x : ℤ) - 1)) {m : ℕ} (k : Fin m → ℤ)
    (z : X ⊕ (Fin m ⊕ Fin m)) :
    stabilisation deg d k (ι R z) ∈
      homog R (stabilisationDegree deg k) (stabilisationDegree deg k z - 1) := by
  rcases z with x | i | i
  · simpa [stabilisation, stabilisationDegree] using
      map_mem_homog (deg' := stabilisationDegree deg k)
        (F := FreeAlgebra.lift R fun y => ι R (Sum.inl y))
        (fun y => by
          simpa [stabilisationDegree] using ι_mem_homog (R := R) (stabilisationDegree deg k) (Sum.inl y))
        (hd x)
  · simpa [stabilisation, stabilisationDegree] using
      ι_mem_homog (R := R) (stabilisationDegree deg k) (Sum.inr (Sum.inr i))
  · simp [stabilisation]

/-- The stabilised differential squares to zero when the differential does. -/
theorem stabilisation_stabilisation {deg : X → ℕ} {d : X → FreeAlgebra R X}
    (hd : ∀ x, parity R deg (d x) = -((-1 : R) ^ deg x • d x))
    (h : ∀ x, signedDer deg d (d x) = 0) {m : ℕ} (k : Fin m → ℤ)
    (p : FreeAlgebra R (X ⊕ (Fin m ⊕ Fin m))) :
    stabilisation deg d k (stabilisation deg d k p) = 0 := by
  unfold stabilisation
  set N := fun z => (stabilisationDegree deg k z).natAbs with hN
  let incl : FreeAlgebra R X →ₐ[R] FreeAlgebra R (X ⊕ (Fin m ⊕ Fin m)) :=
    FreeAlgebra.lift R fun y => ι R (Sum.inl y)
  have hincl : ∀ x, incl (ι R x) ∈ homog R N (deg x) := fun x => by
    simpa [incl, hN, stabilisationDegree] using ι_mem_homog (R := R) N (Sum.inl x)
  refine signedDer_signedDer ?_ ?_ p
  · rintro (x | i | i)
    · have hc : (parity R N).comp incl = incl.comp (parity R deg) := by
        ext y
        simp [hN, stabilisationDegree, incl]
      have hx := DFunLike.congr_fun hc (d x)
      simp only [AlgHom.comp_apply] at hx
      simp [incl, hN, stabilisationDegree, hd] at hx ⊢
      exact hx
    · have h2 : (-1 : R) ^ (k i + 1).natAbs = -(-1) ^ (k i).natAbs := by
        rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := (k i).natAbs)]
        rcases Nat.mod_two_eq_zero_or_one (k i).natAbs with e | e <;>
          rcases Nat.mod_two_eq_zero_or_one (k i + 1).natAbs with e' | e' <;>
          first | (exfalso; omega) | simp [e, e']
      simp [hN, stabilisationDegree, h2]
    · simp
  · rintro (x | i | i)
    · simp only [Sum.elim_inl]
      rw [intertwine (F := incl) (d := d) hincl (fun y => by simp [incl]) (d x), h, map_zero]
    · simp
    · simp

/-- An elementary isomorphism determines the differential that it leads to from the given one, and
that one squares to zero if the given one does. -/
theorem IsElementaryIsomorphism.differential_unique {M : Type*} [AddCommMonoid M] {deg : X → M}
    {deg' : Y → M} {D : FreeAlgebra R X →ₗ[R] FreeAlgebra R X}
    {D' D'' : FreeAlgebra R Y →ₗ[R] FreeAlgebra R Y} {E : FreeAlgebra R X →ₐ[R] FreeAlgebra R Y}
    (h : IsElementaryIsomorphism deg deg' D D' E) (h' : IsElementaryIsomorphism deg deg' D D'' E) :
    D' = D'' ∧ ((∀ p, D (D p) = 0) → ∀ p, D' (D' p) = 0) := by
  obtain ⟨G, -, hEG, -⟩ := h.exists_inverse
  have hG : ∀ p, E (G p) = p := fun p => by rw [← AlgHom.comp_apply, hEG, AlgHom.id_apply]
  refine ⟨LinearMap.ext fun p => ?_, fun hD p => ?_⟩
  · rw [← hG p, ← h.2, h'.2]
  · rw [← hG p, ← h.2, ← h.2, hD, map_zero]

theorem isStableTameIsomorphic_refl (deg : X → ℕ) (d : X → FreeAlgebra R X) :
    IsStableTameIsomorphic deg d deg d :=
  ⟨0, 0, Fin.elim0, Fin.elim0, AlgHom.id R _, Equiv.refl _, stabilisation deg d Fin.elim0, 1,
    fun _ => rfl, fun p => by
      rw [show FreeAlgebra.lift R (fun x => ι R ((Equiv.refl _) x)) =
        AlgHom.id R (FreeAlgebra R (X ⊕ (Fin 0 ⊕ Fin 0))) by ext; simp]
      rfl, .refl, by ext; simp⟩

/-- A pair `x ↦ y` cancels. -/
theorem isStableTameIsomorphic_pair :
    IsStableTameIsomorphic (R := R) (fun z : Fin 2 => if z = 0 then 1 else 0)
      (fun z => if z = 0 then ι R 1 else 0) (fun z : Fin 0 => z.elim0) (fun z => z.elim0) := by
  let σ : Fin 2 ⊕ (Fin 0 ⊕ Fin 0) ≃ Fin 0 ⊕ (Fin 1 ⊕ Fin 1) :=
    { toFun := Sum.elim ![Sum.inr (Sum.inl 0), Sum.inr (Sum.inr 0)]
        (Sum.elim Fin.elim0 Fin.elim0)
      invFun := Sum.elim Fin.elim0 (Sum.elim (fun _ => Sum.inl 0) fun _ => Sum.inl 1)
      left_inv := by rintro (z | z | z) <;> [fin_cases z <;> rfl; exact z.elim0; exact z.elim0]
      right_inv := by
        rintro (z | z | z) <;> [exact z.elim0; (fin_cases z; rfl); (fin_cases z; rfl)] }
  refine ⟨0, 1, Fin.elim0, fun _ => 0, FreeAlgebra.lift R fun z => ι R (σ z),
    σ, stabilisation (fun z : Fin 0 => z.elim0) (fun z => z.elim0) fun _ : Fin 1 => 0, 1, ?_,
    fun p => ?_, .refl, by ext; simp⟩
  · rintro (z | z | z)
    · fin_cases z <;> simp [σ, stabilisationDegree]
    · exact z.elim0
    · exact z.elim0
  · refine (intertwine (fun z => ?_) (fun z => ?_) p).symm
    · rw [lift_ι_apply]
      rcases z with z | z | z
      · fin_cases z
        · exact ι_mem_homog (R := R)
            (fun z => (stabilisationDegree (fun z : Fin 0 => z.elim0) (fun _ : Fin 1 => 0) z).natAbs)
            (Sum.inr (Sum.inl 0))
        · exact ι_mem_homog (R := R)
            (fun z => (stabilisationDegree (fun z : Fin 0 => z.elim0) (fun _ : Fin 1 => 0) z).natAbs)
            (Sum.inr (Sum.inr 0))
      · exact z.elim0
      · exact z.elim0
    · rcases z with z | z | z
      · fin_cases z <;> simp [σ]
      · exact z.elim0
      · exact z.elim0

/-- A stabilisation in degrees at least `0` is stably the algebra it comes from, and conversely. -/
theorem isStableTameIsomorphic_stabilisation (deg : X → ℕ) (d : X → FreeAlgebra R X) {m : ℕ}
    (k : Fin m → ℕ) :
    IsStableTameIsomorphic
        (fun z => (stabilisationDegree deg (fun i => (k i : ℤ)) z).natAbs)
        (fun z => stabilisation deg d (fun i => (k i : ℤ)) (ι R z)) deg d ∧
      IsStableTameIsomorphic deg d
        (fun z => (stabilisationDegree deg (fun i => (k i : ℤ)) z).natAbs)
        (fun z => stabilisation deg d (fun i => (k i : ℤ)) (ι R z)) := by
  simp only [stabilisation_intCast, stabilisationDegree_intCast, signedDer_ι, Int.natAbs_natCast]
  have h : StableEquiv (stabDeg deg k) (stabGen d) deg d :=
    StableEquiv.of_chainEquiv_stab (P := Fin m) (k := k) (ChainEquiv.refl _ _)
  exact ⟨h.isStableTameIsomorphic, h.symm.isStableTameIsomorphic⟩

/-- Stable tame isomorphism is symmetric. -/
theorem IsStableTameIsomorphic.symm {deg : X → ℕ} {d : X → FreeAlgebra R X} {deg' : Y → ℕ}
    {d' : Y → FreeAlgebra R Y} (h : IsStableTameIsomorphic deg d deg' d') :
    IsStableTameIsomorphic deg' d' deg d :=
  isStableTameIsomorphic_symm h

/-- Stable tame isomorphism is transitive, so with reflexivity an equivalence relation. -/
theorem IsStableTameIsomorphic.trans {W : Type*} {deg : X → ℕ} {d : X → FreeAlgebra R X}
    {deg' : Y → ℕ} {d' : Y → FreeAlgebra R Y} {deg'' : W → ℕ} {d'' : W → FreeAlgebra R W}
    (h : IsStableTameIsomorphic deg d deg' d') (h' : IsStableTameIsomorphic deg' d' deg'' d'') :
    IsStableTameIsomorphic deg d deg'' d'' :=
  isStableTameIsomorphic_trans h h'

/-- The source's invariance of homology: stable tame isomorphic algebras whose differentials lower
the degree have isomorphic graded homology, the stabilisations being in any integral degree. -/
theorem IsStableTameIsomorphic.homologyEquiv {deg : X → ℕ} {d : X → FreeAlgebra R X}
    {deg' : Y → ℕ} {d' : Y → FreeAlgebra R Y} (h : IsStableTameIsomorphic deg d deg' d')
    (hd : ∀ x, d x ∈ homog R deg (deg x - 1)) (hd0 : ∀ x, deg x = 0 → d x = 0)
    (hd' : ∀ y, d' y ∈ homog R deg' (deg' y - 1)) (hd0' : ∀ y, deg' y = 0 → d' y = 0) :
    ∃ φ : Homology deg d ≃ₐ[R] Homology deg' d',
      ∀ k, (homologyDegree deg d k).map φ.toLinearMap = homologyDegree deg' d' k :=
  homologyEquiv_of_isStableTameIsomorphic h hd hd0 hd' hd0'

/-- The parity of the number of generators is invariant: one generator is not stably none. -/
theorem not_isStableTameIsomorphic_card :
    ¬ IsStableTameIsomorphic (R := R) (fun _ : Fin 1 => 0) (fun _ => 0) (fun z : Fin 0 => z.elim0)
      (fun z => z.elim0) := by
  rintro ⟨m, m', k, k', F, σ, -⟩
  have := Fintype.card_congr σ
  simp at this
  omega

/-- An elementary automorphism that is a chain map makes the two algebras stable tame
isomorphic. -/
theorem isStableTameIsomorphic_of_isElementaryAutomorphism {deg : X → ℕ}
    {d d' : X → FreeAlgebra R X} {E : FreeAlgebra R X →ₐ[R] FreeAlgebra R X}
    (hE : IsElementaryAutomorphism deg (signedDer deg d) (signedDer deg d') E) :
    IsStableTameIsomorphic deg d' deg d :=
  (ChainEquiv.of_tame hE.mem_tame fun p => (hE.2 p).symm).stableEquiv.isStableTameIsomorphic

/-- The source's example: the knot algebra of the unknot is stable tame isomorphic to the one on a
generator of degree `1` and one of degree `2` with zero differential. -/
theorem isStableTameIsomorphic_unknotAlgebra :
    IsStableTameIsomorphic (R := R) ![1, 1, 2, 2] ![0, 0, 0, ι R 0 + ι R 1] ![1, 2] ![0, 0] := by
  let σ : Fin 4 ≃ Fin 2 ⊕ (Fin 1 ⊕ Fin 1) :=
    { toFun := ![.inl 0, .inr (.inr 0), .inl 1, .inr (.inl 0)]
      invFun := Sum.elim ![0, 2] (Sum.elim ![3] ![1])
      left_inv := by decide
      right_inv := by decide }
  have h : ChainEquiv ![1, 1, 2, 2] ![0, 0, 0, ι R 1] (stabDeg ![1, 2] ![1])
      (stabGen (R := R) (![0, 0] : Fin 2 → FreeAlgebra R (Fin 2))) :=
    .of_equiv σ (by decide) fun x => by fin_cases x <;> simp [σ, stabGen]
  exact (isStableTameIsomorphic_of_isElementaryAutomorphism
    isElementaryAutomorphism_unknot).symm.trans
    (StableEquiv.of_chainEquiv_stab h).isStableTameIsomorphic

/-- Degrees count: one closed generator in degree `0` is not stably one in degree `1`. -/
theorem not_isStableTameIsomorphic_degree :
    ¬ IsStableTameIsomorphic (R := R) (fun _ : Fin 1 => 0) (fun _ => 0) (fun _ : Fin 1 => 1)
      (fun _ => 0) := by
  rintro ⟨m, m', k, k', F, σ, D₀, G, hσ, -⟩
  have := Fintype.sum_equiv σ (fun z => (Int.negOnePow (stabilisationDegree _ k z) : ℤ))
    (fun z => (Int.negOnePow (stabilisationDegree _ k' z) : ℤ)) fun z => by rw [hσ]
  simp [stabilisationDegree, Int.negOnePow_succ] at this

/-- `∂ e = 1` is not stably the same as `∂ e = 0`: the second has an augmentation. -/
theorem not_isStableTameIsomorphic_one [Nontrivial R] :
    ¬ IsStableTameIsomorphic (fun _ : Fin 1 => 1) (fun _ => (1 : FreeAlgebra R (Fin 1)))
      (fun _ : Fin 1 => 1) (fun _ => 0) := by
  rintro ⟨m, m', k, k', F, h⟩
  have hF := h.map_differential
  let ε : FreeAlgebra R (Fin 1 ⊕ (Fin m' ⊕ Fin m')) →ₐ[R] R := FreeAlgebra.lift R fun _ => 0
  have hε : ∀ p, ε (stabilisation (fun _ : Fin 1 => 1) (fun _ => 0) k' p) = 0 := by
    intro p
    unfold stabilisation
    induction p using FreeAlgebra.induction with
    | grade0 r => simp
    | grade1 z => rcases z with z | z | z <;> simp [ε]
    | mul a b ha hb =>
      rw [signedDer_mul, map_add, map_mul, map_mul, ha, hb, mul_zero, zero_mul, add_zero]
    | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  have := hε (F (ι R (Sum.inl 0)))
  rw [← hF, stabilisation, signedDer_ι] at this
  simp at this

theorem homology_mk_eq_zero_of_boundary (deg : X → ℕ) (d : X → FreeAlgebra R X)
    (a : cycles deg d) (p : FreeAlgebra R X) (h : signedDer deg d p = a) :
    Homology.mk deg d a = 0 := by
  have : Homology.mk deg d a = Homology.mk deg d 0 :=
    RingQuot.mkAlgHom_rel R (show Homologous deg d a 0 from ⟨p, by simpa using h⟩)
  rw [this, map_zero]

/-- When the differential changes parity, the homology is the cycles modulo the boundaries: a class
is zero exactly when the cycle is a boundary. -/
theorem homology_mk_eq_zero_iff {deg : X → ℕ} {d : X → FreeAlgebra R X}
    (hd : ∀ x, parity R deg (d x) = -((-1 : R) ^ deg x • d x)) (a : cycles deg d) :
    Homology.mk deg d a = 0 ↔ ∃ p, signedDer deg d p = a := by
  refine ⟨fun h => ?_, fun ⟨p, hp⟩ => homology_mk_eq_zero_of_boundary deg d a p hp⟩
  let J : TwoSidedIdeal (cycles deg d) := TwoSidedIdeal.mk' {c | ∃ p, signedDer deg d p = c}
    ⟨0, by simp⟩
    (fun ⟨p, hp⟩ ⟨q, hq⟩ => ⟨p + q, by simp [hp, hq]⟩)
    (fun ⟨p, hp⟩ => ⟨-p, by simp [hp]⟩)
    (fun {c} {_} ⟨p, hp⟩ => ⟨parity R deg c * p, by
      have hc : signedDer deg d (c : FreeAlgebra R X) = 0 := c.2
      have hpp : parity R deg (parity R deg (c : FreeAlgebra R X)) = c :=
        DFunLike.congr_fun (parity_comp_parity deg) _
      rw [signedDer_mul, signedDer_parity hd, hc, hpp, hp]
      simp⟩)
    (fun {_} {c} ⟨p, hp⟩ => ⟨p * c, by
      have hc : signedDer deg d (c : FreeAlgebra R X) = 0 := c.2
      rw [signedDer_mul, hc, hp]
      simp⟩)
  have hJ : ∀ x y, Homologous deg d x y → J.ringCon.mk' x = J.ringCon.mk' y := fun x y hxy => by
    obtain ⟨p, hp⟩ := hxy
    refine (RingCon.eq _).2 ((TwoSidedIdeal.rel_iff _ _ _).2 ?_)
    rw [TwoSidedIdeal.mem_mk']
    exact ⟨p, by simpa using hp⟩
  have h' := congrArg (RingQuot.lift ⟨J.ringCon.mk', hJ⟩) (show RingQuot.mkRingHom
      (Homologous deg d) a = 0 by rw [← RingQuot.mkAlgHom_coe R]; exact h)
  rw [RingQuot.lift_mkRingHom_apply, map_zero, ← map_zero J.ringCon.mk'] at h'
  have := (TwoSidedIdeal.mem_iff J a).2 ((RingCon.eq _).1 h')
  rwa [TwoSidedIdeal.mem_mk'] at this

/-- With zero differential every element is a cycle and no two are identified. -/
theorem homology_zero_injective (deg : X → ℕ) :
    (∀ p : FreeAlgebra R X, p ∈ cycles deg fun _ => (0 : FreeAlgebra R X)) ∧
      Function.Injective (Homology.mk deg fun _ => (0 : FreeAlgebra R X)) := by
  have h0 : ∀ p : FreeAlgebra R X, signedDer deg (fun _ => (0 : FreeAlgebra R X)) p = 0 := by
    intro p
    induction p using FreeAlgebra.induction with
    | grade0 r => simp
    | grade1 z => simp
    | mul a b ha hb => simp [signedDer_mul, ha, hb]
    | add a b ha hb => simp [ha, hb]
  refine ⟨h0, fun a b h => ?_⟩
  let f : Homology deg (fun _ => (0 : FreeAlgebra R X)) →ₐ[R] FreeAlgebra R X :=
    RingQuot.liftAlgHom R ⟨(cycles deg _).val, fun x y ⟨p, hp⟩ => by
      rw [h0] at hp
      exact sub_eq_zero.1 hp.symm⟩
  have e : ∀ z : cycles deg fun _ => (0 : FreeAlgebra R X),
      f (Homology.mk deg _ z) = (z : FreeAlgebra R X) := fun z =>
    RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _
  exact Subtype.ext (by rw [← e a, ← e b, h])

/-- If `∂ e = 1` then the homology vanishes. -/
theorem homology_one_subsingleton :
    (1 : Homology (R := R) (fun _ : Fin 1 => 1) fun _ => 1) = 0 := by
  rw [← map_one (Homology.mk (R := R) (fun _ : Fin 1 => 1) fun _ => 1)]
  exact homology_mk_eq_zero_of_boundary _ _ 1 (ι R 0) (by simp)

/-- The framed knot DGA as an instance: for the unknot `U - λ - μ + λ μ V` is `0` in homology. -/
theorem homology_unknot (lam μ U V : Rˣ) :
    algebraMap R (Homology Generator.degree (differentialGen 1 lam μ U V []))
        ((U : R) - lam - μ + lam * μ * V) = 0 := by
  rw [← AlgHom.commutes (Homology.mk _ _)]
  refine homology_mk_eq_zero_of_boundary _ _ _ (ι R (.c 0 0)) ?_
  change signedDer _ _ _ = algebraMap R (FreeAlgebra R (Generator (Fin 1))) _
  simp [differentialGen, triangleMatrix, leftMatrix, longitudeDiagonal, ← FreeGroup.one_eq_mk,
    Matrix.mul_apply]
  simp only [← map_mul, ← map_add, ← map_sub, ← map_one (algebraMap R (FreeAlgebra R (Generator (Fin 1))))]
  congr 1
  ring

/-- Homology is invariant under stabilisation, degree by degree: with invariance under tame
isomorphism, under stable tame isomorphism in non-negative degrees. -/
theorem homologyEquiv_stabilisation {deg : X → ℕ} {d : X → FreeAlgebra R X}
    (hd : ∀ x, d x ∈ homog R deg (deg x - 1)) (hd0 : ∀ x, deg x = 0 → d x = 0) {m : ℕ}
    (k : Fin m → ℕ) :
    ∃ φ : Homology deg d ≃ₐ[R]
        Homology (fun z => (stabilisationDegree deg (fun i => (k i : ℤ)) z).natAbs)
          (fun z => stabilisation deg d (fun i => (k i : ℤ)) (ι R z)),
      ∀ j, (homologyDegree deg d j).map φ.toLinearMap =
        homologyDegree (fun z => (stabilisationDegree deg (fun i => (k i : ℤ)) z).natAbs)
          (fun z => stabilisation deg d (fun i => (k i : ℤ)) (ι R z)) j := by
  have e : (fun z => signedDer (stabDeg deg k) (stabGen d) (ι R z)) = stabGen (P := Fin m) d :=
    funext fun z => signedDer_ι _ _ z
  rw [stabilisation_intCast, stabilisationDegree_intCast]
  simp only [Int.natAbs_natCast]
  rw [e]
  exact homologyEquiv_stab k hd hd0

/-- The degree zero homology of the unknot is the coefficients modulo `U - λ - μ + λ μ V` alone:
its cord algebra. -/
theorem exists_linearEquiv_homologyDegree_unknot {lam μ U V : Rˣ} :
    ∃ e : (R ⧸ Ideal.span {(U : R) - lam - μ + lam * μ * V}) ≃ₗ[R]
        homologyDegree Generator.degree (differentialGen 1 lam μ U V []) 0,
      ∀ r, (e (Ideal.Quotient.mk _ r) :
          Homology Generator.degree (differentialGen 1 lam μ U V [])) = algebraMap R _ r :=
  exists_linearEquiv_homologyDegree_zero_unknot lam μ U V

theorem one_mem_homologyDegree (deg : X → ℕ) (d : X → FreeAlgebra R X) :
    (1 : Homology deg d) ∈ homologyDegree deg d 0 :=
  ⟨1, one_mem_homog, map_one (Homology.mk deg d)⟩

/-- When the differential lowers the degree the pieces make up the whole graded homology. -/
theorem homologyDegree_iSup_eq_top {deg : X → ℕ} {d : X → FreeAlgebra R X}
    (hd : ∀ x, d x ∈ homog R deg (deg x - 1)) (hd0 : ∀ x, deg x = 0 → d x = 0) :
    ⨆ k, homologyDegree deg d k = ⊤ :=
  iSup_homologyDegree hd hd0

/-- The product of classes of degrees `i` and `j` has degree `i + j`. -/
theorem gradedMonoid_homologyDegree (deg : X → ℕ) (d : X → FreeAlgebra R X) :
    SetLike.GradedMonoid (homologyDegree deg d) where
  one_mem := one_mem_homologyDegree deg d
  mul_mem := by
    rintro i j - - ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, mul_mem_homog ha hb, map_mul (Homology.mk deg d) a b⟩

/-- A differential that lowers the degree by one changes the parity. -/
theorem parity_of_lowers {deg : X → ℕ} {d : X → FreeAlgebra R X}
    (hd : ∀ x, d x ∈ homog R deg (deg x - 1)) (hd0 : ∀ x, deg x = 0 → d x = 0) (x : X) :
    parity R deg (d x) = -((-1 : R) ^ deg x • d x) := by
  rcases h : deg x with _ | j
  · simp [hd0 x h]
  · have hx := parity_of_mem_homog (hd x)
    rw [h] at hx
    simpa [pow_succ] using hx

/-- `H_k` is the cycles of degree `k` modulo the boundaries of the elements of degree `k + 1`. -/
theorem homology_mk_eq_zero_iff_of_mem_homog {deg : X → ℕ} {d : X → FreeAlgebra R X}
    (hd : ∀ x, d x ∈ homog R deg (deg x - 1)) (hd0 : ∀ x, deg x = 0 → d x = 0) {k : ℕ}
    {a : cycles deg d} (ha : (a : FreeAlgebra R X) ∈ homog R deg k) :
    Homology.mk deg d a = 0 ↔ ∃ p ∈ homog R deg (k + 1), signedDer deg d p = a := by
  refine ⟨fun h => ?_, fun ⟨p, _, hp⟩ => homology_mk_eq_zero_of_boundary deg d a p hp⟩
  obtain ⟨p, hp⟩ := (homology_mk_eq_zero_iff (parity_of_lowers hd hd0) a).1 h
  exact ⟨degreePart deg (k + 1) p, degreePart_mem_homog _ _, by
    rw [signedDer_degreePart hd hd0, hp, degreePart_of_mem_homog ha, if_pos rfl]⟩

/-- When the differential lowers the degree the homology is the direct sum of its graded pieces. -/
theorem isInternal_homologyDegree {deg : X → ℕ} {d : X → FreeAlgebra R X}
    (hd : ∀ x, d x ∈ homog R deg (deg x - 1)) (hd0 : ∀ x, deg x = 0 → d x = 0) :
    DirectSum.IsInternal (homologyDegree deg d) := by
  refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
    ⟨fun k => Submodule.disjoint_def.2 ?_, homologyDegree_iSup_eq_top hd hd0⟩
  rintro - ⟨b, hb, rfl⟩ h
  have key : ∀ x ∈ ⨆ j, ⨆ _ : j ≠ k, homologyDegree deg d j, ∃ a : cycles deg d,
      degreePart deg k (a : FreeAlgebra R X) = 0 ∧ Homology.mk deg d a = x := by
    intro x hx
    induction hx using Submodule.iSup_induction' with
    | mem j x hx =>
      by_cases hj : j = k
      · simp only [hj, ne_eq, not_true_eq_false, iSup_false, Submodule.mem_bot] at hx
        exact ⟨0, by simp, by simp [hx]⟩
      · simp only [ne_eq, hj, not_false_eq_true, iSup_pos] at hx
        obtain ⟨a, ha, rfl⟩ := hx
        have ha' : (a : FreeAlgebra R X) ∈ homog R deg j := ha
        exact ⟨a, by rw [degreePart_of_mem_homog ha', if_neg hj], rfl⟩
    | zero => exact ⟨0, by simp, map_zero _⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨c, hc, rfl⟩ := hy
      exact ⟨a + c, by simp [ha, hc], map_add _ a c⟩
  obtain ⟨a, ha, hab⟩ := key _ h
  obtain ⟨p, hp⟩ := (homology_mk_eq_zero_iff (parity_of_lowers hd hd0) (b - a)).1 (by
    rw [map_sub, hab]; exact sub_self _)
  have hb' : (b : FreeAlgebra R X) ∈ homog R deg k := hb
  refine homology_mk_eq_zero_of_boundary deg d b (degreePart deg (k + 1) p) ?_
  rw [signedDer_degreePart hd hd0, hp, AddSubgroupClass.coe_sub, map_sub, ha, sub_zero,
    degreePart_of_mem_homog hb', if_pos rfl]

/-- Framed knot contact homology is graded: the homology of the framed knot DGA of a braid word is
the direct sum of its pieces in the degrees `k ≥ 0`. -/
theorem isInternal_homologyDegree_differentialGen {n : ℕ} (lam μ U V : Rˣ)
    (w : List (Fin (n - 1) × Bool)) :
    DirectSum.IsInternal (homologyDegree Generator.degree (differentialGen n lam μ U V w)) := by
  refine isInternal_homologyDegree (fun g => ?_) fun g hg => ?_
  · simpa [differential] using differential_lowers (lam := lam) (μ := μ) (U := U) (V := V) w g
  · cases g <;> simp_all [Generator.degree, differentialGen]

/-- A cycle of degree `k` gives a class of degree `k`. -/
theorem mk_mem_homologyDegree (deg : X → ℕ) (d : X → FreeAlgebra R X) (x : X) (h : d x = 0) :
    Homology.mk deg d ⟨ι R x, by simp [cycles, h]⟩ ∈ homologyDegree deg d (deg x) :=
  ⟨⟨ι R x, by simp [cycles, h]⟩, ι_mem_homog deg x, rfl⟩

/-- A generator of degree `1` has no class of degree `0` when the differential is zero. -/
theorem mk_notMem_homologyDegree :
    Homology.mk (fun _ : Fin 1 => 1) (fun _ => (0 : FreeAlgebra ℤ (Fin 1)))
        ⟨ι ℤ 0, (homology_zero_injective _).1 _⟩ ∉
      homologyDegree (fun _ : Fin 1 => 1) (fun _ => (0 : FreeAlgebra ℤ (Fin 1))) 0 := by
  rintro ⟨a, ha, e⟩
  obtain rfl := (homology_zero_injective _).2 e
  have h := congrArg (FreeAlgebra.lift ℤ fun _ : Fin 1 => (1 : ℤ)) (parity_of_mem_homog ha)
  simp at h

section FramedKnot

open Checks.FramedKnot Checks.ModifiedKnotAlgebra FurtherTheory.BraidConvention
open scoped Manifold

variable (lam μ : Rˣ) {n n' : ℕ} {w : List (Fin (n - 1) × Bool)} {w' : List (Fin (n' - 1) × Bool)}
  {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} {f f' : ℤ}

/-- The framed knot DGA of a braid word as Ng first defines it, by his matrices `Φ^L` and `Φ^R`. -/
theorem framedKnotGen_formulas (w : List (Fin (n - 1) × Bool)) :
    let D := fun g => signedDer SmallGenerator.degree (framedKnotGen n lam μ w) (ι R g)
    let A : Matrix (Fin n) (Fin n) (FreeAlgebra R (SmallGenerator (Fin n))) := fun i j =>
      if h : i = j then -1 - algebraMap R _ μ
      else (if i < j then μ else 1 : Rˣ) • ι R (.a ⟨(i, j), h⟩)
    let B := Matrix.of fun i j => ι R (.b i j)
    let C := Matrix.of fun i j => ι R (.c i j)
    let Λ := Matrix.diagonal fun i : Fin n =>
      algebraMap R (FreeAlgebra R (SmallGenerator (Fin n))) (if (i : ℕ) = 0 then lam else 1)
    let Λ' := Matrix.diagonal fun i : Fin n =>
      algebraMap R (FreeAlgebra R (SmallGenerator (Fin n)))
        (if (i : ℕ) = 0 then (lam⁻¹ : Rˣ) else 1)
    let L := (ngLeftMatrix R n w).map smallCord
    let L' := (ngRightMatrix R n w).map smallCord
    (∀ p, D (.a p) = 0) ∧ Matrix.of (fun i j => D (.b i j)) = (1 - Λ * L) * A ∧
      Matrix.of (fun i j => D (.c i j)) = A * (1 - L' * Λ') ∧
      Matrix.of (fun i j => D (.d i j)) = B * (1 - L' * Λ') - (1 - Λ * L) * C ∧
      ∀ i, D (.e i) = (B + Λ * L * C) i i := by
  intro D A B C Λ Λ' L L'
  have hA : triangleMatrix (μ : R) 1 (-1 - μ) (fun p => ι R (.a p)) = A := by
    ext i j
    by_cases h : i = j
    · simp [triangleMatrix, A, h]
    · simp only [triangleMatrix, A, h, dif_neg, not_false_eq_true]
      split_ifs <;> simp [Units.smul_def]
  have hL : (fun i j : Fin n => ((if (i : ℕ) = 0 then lam else 1 : Rˣ) : R) •
      smallCord (ngLeftMatrix R n w i j)) = Λ * L := by
    ext i j
    by_cases h : (i : ℕ) = 0 <;> simp [Λ, L, Matrix.diagonal_mul, h, Algebra.smul_def]
  have hR : (fun i j : Fin n => (((if (j : ℕ) = 0 then lam else 1 : Rˣ)⁻¹ : Rˣ) : R) •
      smallCord (ngRightMatrix R n w i j)) = L' * Λ' := by
    ext i j
    by_cases h : (j : ℕ) = 0 <;>
      simp [Λ', L', Matrix.mul_diagonal, h, Algebra.smul_def, Algebra.commutes]
  refine ⟨fun p => ?_, ?_, ?_, ?_, fun i => ?_⟩
  · simp [D, framedKnotGen]
  all_goals
    simp only [D, signedDer_ι, framedKnotGen, hA, hL, hR]
    rfl

/-- The invariance of Ng's framed knot DGA: if two braids with the exponent sums `f` and `f'` close
to one knot, that of the second is stable tame isomorphic to that of the first with
`λ μ ^ (f' - f)` for `λ`. -/
theorem isStableTameIsomorphic_framedKnotGen
    (hK : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) K)
    (hK' : Braid.IsClosure (Braid.BraidGroup.mk n' (FreeGroup.mk w')) K)
    (hf : Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w)) =
      Multiplicative.ofAdd f)
    (hf' : Braid.BraidGroup.exponentSum n' (Braid.BraidGroup.mk n' (FreeGroup.mk w')) =
      Multiplicative.ofAdd f') :
    IsStableTameIsomorphic SmallGenerator.degree (framedKnotGen n' lam μ w')
      SmallGenerator.degree (framedKnotGen n (lam * μ ^ (f' - f)) μ w) :=
  (stableEquiv_framedKnotGen_of_isClosure lam μ hK hK' hf hf').isStableTameIsomorphic

/-- **Framed knot contact homology** `HC_*(K)`, the graded homology of Ng's framed knot DGA of a
braid with closure `K` and exponent sum `f`, depends on the knot `K` and the framing `f` alone. (Ng
draws a generator as a negative crossing, so that his closure is the mirror image of this one.) -/
theorem homologyDegree_framedKnot
    (hK : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) K)
    (hK' : Braid.IsClosure (Braid.BraidGroup.mk n' (FreeGroup.mk w')) K)
    (hf : Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w)) =
      Multiplicative.ofAdd f)
    (hf' : Braid.BraidGroup.exponentSum n' (Braid.BraidGroup.mk n' (FreeGroup.mk w')) =
      Multiplicative.ofAdd f) :
    ∃ φ : Homology SmallGenerator.degree (framedKnotGen n lam μ w) ≃ₐ[R]
        Homology SmallGenerator.degree (framedKnotGen n' lam μ w'),
      ∀ k, (homologyDegree SmallGenerator.degree (framedKnotGen n lam μ w) k).map φ.toLinearMap =
        homologyDegree SmallGenerator.degree (framedKnotGen n' lam μ w') k := by
  have h := stableEquiv_framedKnotGen_of_isClosure lam μ hK' hK hf' hf
  rw [sub_self, zpow_zero, mul_one] at h
  exact homologyEquiv_framedKnotGen h (framedKnotGen_mem_homog n' lam μ w') fun g hg => by
    cases g <;> simp_all [SmallGenerator.degree, framedKnotGen]

/-- The value of framed knot contact homology on the unknot with framing `0` in degree `0`: the
coefficients modulo `(λ - 1) (μ + 1)`. -/
theorem homologyDegree_framedUnknot :
    ∃ e : (R ⧸ Ideal.span {((lam : R) - 1) * (μ + 1)}) ≃ₗ[R]
        homologyDegree SmallGenerator.degree (framedKnotGen 1 lam μ []) 0,
      ∀ r, (e (Ideal.Quotient.mk _ r) :
        Homology SmallGenerator.degree (framedKnotGen 1 lam μ [])) = algebraMap R _ r := by
  obtain ⟨φ, hφ⟩ := homologyEquiv_framedKnotGen (stableEquiv_framedKnotGen lam μ (n := 1) (w := [])
    (f := 0) ⟨one_pos, fun i j => by rw [Subsingleton.elim i j]⟩ (by simp [← FreeGroup.one_eq_mk]))
    (fun g => by
      simpa [differential] using differential_lowers (lam := lam * μ ^ (0 : ℤ)) (μ := -μ⁻¹) (U := 1)
        (V := 1) [] g)
    fun g hg => by cases g <;> simp_all [Generator.degree, differentialGen]
  obtain ⟨e, he⟩ := exists_linearEquiv_homologyDegree_zero_unknot (R := R) (lam * μ ^ (0 : ℤ))
    (-μ⁻¹) 1 1
  have hI : Ideal.span {((lam : R) - 1) * (μ + 1)} = Ideal.span {((1 : Rˣ) : R) -
      (lam * μ ^ (0 : ℤ) : Rˣ) - (-μ⁻¹ : Rˣ) + (lam * μ ^ (0 : ℤ) : Rˣ) * (-μ⁻¹ : Rˣ) *
        (1 : Rˣ)} := by
    rw [← Ideal.span_singleton_mul_left_unit (-μ⁻¹).isUnit]
    congr 2
    rw [zpow_zero, mul_one, Units.val_neg, Units.val_one]
    linear_combination (1 - (lam : R)) * μ.inv_mul
  exact ⟨(Submodule.quotEquivOfEq _ _ hI).trans (e.trans ((φ.toLinearEquiv.submoduleMap _).trans
    (LinearEquiv.ofEq _ _ (hφ 0))).symm), fun r => φ.injective <| (φ.apply_symm_apply _).trans <|
      (he r).trans (φ.commutes r).symm⟩

/-- Framed knot contact homology in degree `0` is the cord algebra of the braid: the algebra of the
cords modulo the entries of `(1 - Λ Φ^L) A` and `A (1 - Φ^R Λ⁻¹)`. -/
theorem homologyDegree_zero_framedKnot (w : List (Fin (n - 1) × Bool)) :
    let A := Matrix.of fun i j : Fin n =>
      if i = j then algebraMap R _ (-1 - μ) else (if i < j then μ else 1 : Rˣ) • cord R i j
    let Λ : Fin n → Rˣ := fun i => if (i : ℕ) = 0 then lam else 1
    ∃ f : CordAlgebra R (Fin n) →ₐ[R] Homology SmallGenerator.degree (framedKnotGen n lam μ w),
      LinearMap.range f.toLinearMap =
          homologyDegree SmallGenerator.degree (framedKnotGen n lam μ w) 0 ∧
        ∀ x, f x = 0 ↔ x ∈ TwoSidedIdeal.span {x | ∃ i j,
          x = A i j - Λ i • (ngLeftMatrix R n w * A) i j ∨
            x = A i j - (Λ j)⁻¹ • (A * ngRightMatrix R n w) i j} := by
  intro A Λ
  rw [framedKnotGen_eq_smallGen]
  refine ⟨cordClass _ _, (cordClass_spec _ _).1, fun x => ((cordClass_spec _ _).2 x).trans ?_⟩
  have hA : (framedWeight n μ).mA = A := by
    ext i j
    by_cases h : i = j
    · simp [Weight.mA, weighted, h, framedWeight, A]
    · simp [Weight.mA, weighted, h, framedWeight, A, cord, Units.smul_def]
  have hL : ∀ i j, ((1 - (framedTwist n lam w).L) * A : Matrix (Fin n) (Fin n) _) i j =
      A i j - Λ i • (ngLeftMatrix R n w * A) i j := fun i j => by
    rw [sub_mul, one_mul, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Finset.smul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => smul_mul_assoc ..)
  have hR : ∀ i j, (A * (1 - (framedTwist n lam w).R') : Matrix (Fin n) (Fin n) _) i j =
      A i j - (Λ j)⁻¹ • (A * ngRightMatrix R n w) i j := fun i j => by
    rw [mul_sub, mul_one, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Finset.smul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => mul_smul_comm ..)
  rw [hA]
  refine iff_of_eq (congrArg (fun s => x ∈ TwoSidedIdeal.span s) (Set.ext fun y => ?_))
  simp only [Set.mem_union, Set.mem_range, Prod.exists, Set.mem_ofPred_eq, hL, hR]
  grind

open Polynomial in
/-- The value of framed knot contact homology in degree `0` on the left-handed trefoil, which closes
`σ₁³` in Ng's drawing: the polynomials in one `x` modulo `(x - 1) (μ² x + μ + 1)` and
`λ μ² x - μ³ x - λ μ² + λ`. -/
theorem homologyDegree_framedTrefoil :
    let x : R[X] := Polynomial.X
    let l : R[X] := C (lam : R)
    let m : R[X] := C (μ : R)
    let J := Ideal.span {(x - 1) * (m ^ 2 * x + m + 1), l * m ^ 2 * x - m ^ 3 * x - l * m ^ 2 + l}
    let d := framedKnotGen (R := R) 2 (lam * (μ ^ 3)⁻¹) μ [(0, true), (0, true), (0, true)]
    ∃ f : (R[X] ⧸ J) →ₐ[R] Homology SmallGenerator.degree d, Function.Injective f ∧
      LinearMap.range f.toLinearMap = homologyDegree SmallGenerator.degree d 0 := by
  intro x l m J d
  obtain ⟨g, hg, hk⟩ := homologyDegree_zero_framedKnot (R := R) (lam * (μ ^ 3)⁻¹) μ (n := 2)
    [(0, true), (0, true), (0, true)]
  rw [(ngMatrices_trefoil (R := R)).1, (ngMatrices_trefoil (R := R)).2] at hk
  let y : R[X] := m ^ 2 * x - m ^ 2 + 1
  let ρ : CordAlgebra R (Fin 2) →ₐ[R] R[X] := FreeAlgebra.lift R fun p => if p.1.1 = 0 then x else y
  have hx : ρ (cord R 0 1) = x := by simp [ρ, cord]
  have hy : ρ (cord R 1 0) = y := by simp [ρ, cord]
  have hg' : g (cord R 1 0) = g (aeval (cord R 0 1) y) := by
    have h10 := (hk _).2 (TwoSidedIdeal.subset_span ⟨1, 0, .inl rfl⟩)
    have h01 := (hk _).2 (TwoSidedIdeal.subset_span ⟨0, 1, .inr rfl⟩)
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at h10 h01
    simp at h10 h01
    simp only [y, x, m, map_add, map_sub, map_mul, map_pow, map_one, aeval_X, aeval_C,
      AlgHom.commutes]
    simp only [Algebra.algebraMap_eq_smul_one, Units.smul_def, map_smul] at h10 h01 ⊢
    simp only [smul_pow, one_pow, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, mul_add, mul_sub,
      sub_mul, neg_mul, mul_neg, neg_sub] at h10 h01 ⊢
    linear_combination (norm := module) h10 - (μ : R) • h01
  have hρ : ∀ q, g q = g (aeval (cord R 0 1) (ρ q)) := fun q => by
    refine AlgHom.congr_fun (FreeAlgebra.hom_ext (funext fun ⟨⟨i, k⟩, h⟩ => ?_) :
      g = (g.comp (aeval (cord R 0 1))).comp ρ) q
    fin_cases i <;> fin_cases k
    · exact absurd rfl h
    · simp [ρ, cord, x]
    · simpa [ρ, cord] using hg'
    · exact absurd rfl h
  suffices hJ : J = Ideal.span (ρ '' _) by
    obtain ⟨f, hf, hr⟩ := exists_algHom_of_polynomial hk hx hρ hJ
    exact ⟨f, hf, hr.trans hg⟩
  refine span_eq_span_of_forall fun K => ?_
  let q := Ideal.Quotient.mk K
  have hl : q l * q (C ((lam⁻¹ : Rˣ) : R)) = 1 := by
    rw [← map_mul, ← C_mul, Units.mul_inv, C_1, map_one]
  have hm : q m ^ 3 * q (C ((μ⁻¹ : Rˣ) : R)) ^ 3 = 1 := by
    rw [← mul_pow, ← map_mul, ← C_mul, Units.mul_inv, C_1, map_one, one_pow]
  have hq : q y = q m ^ 2 * q x - q m ^ 2 + 1 := by
    simp only [y, map_add, map_sub, map_mul, map_pow, map_one]
  clear * - hx hy hl hm hq
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
  simp [Matrix.mul_apply, Fin.sum_univ_two, hx, hy, Units.smul_def, Polynomial.smul_eq_C_mul,
    map_ofNat ρ, or_imp, forall_and, map_ofNat (Ideal.Quotient.mk K)]
  simp only [q, l, m] at hl hm hq ⊢
  generalize Ideal.Quotient.mk K x = x, Ideal.Quotient.mk K y = y,
    Ideal.Quotient.mk K (C (μ : R)) = m, Ideal.Quotient.mk K (C (lam : R)) = l,
    Ideal.Quotient.mk K (C ((μ⁻¹ : Rˣ) : R)) = m',
    Ideal.Quotient.mk K (C ((lam⁻¹ : Rˣ) : R)) = l' at *
  constructor
  · rintro ⟨hP, hQ⟩
    have h1 : x * y = 1 + m - m * x := by linear_combination hP + x * hq
    have h2 : y + m * x * y = 1 + m := by linear_combination hq + m * h1
    have h3 : l * m' ^ 3 * y = x := by linear_combination m' ^ 3 * hQ + l * m' ^ 3 * hq + x * hm
    have h4 : m ^ 3 * l' * x = y := by linear_combination y * hl - l' * hQ - l * l' * hq
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · linear_combination (1 + 2 * m - m * x * y) * h3 + h1 - x * h2
    · linear_combination (2 + m - x * y) * h4 + h2 - y * h1
    · linear_combination l * m' ^ 3 * ((x * y - 1) * h2 - y * h1) - m * h3
    · linear_combination h1
    · linear_combination h2
    · linear_combination m ^ 3 * l' * ((x * y - 1) * h1 - x * h2) - h4
    · linear_combination h1 - x * h2
    · linear_combination h2 - y * h1
  · rintro ⟨⟨⟨-, -⟩, h3, h1⟩, -⟩
    exact ⟨by linear_combination h1 - x * hq, by linear_combination m ^ 2 * (l * m' ^ 3 *
      ((x * y - 1) * (hq + m * h1) - y * h1) - h3) - l * y * hm - l * hq⟩

end FramedKnot

end KnotContact

namespace ComplementaryLemmas.WildIsomorphism

open FreeAlgebra KnotContact

variable {R : Type*} [CommRing R]

/-- A tame isomorphism of free algebras on one generator `x` is affine: it sends `x` to `a x + b`
with coefficients `a` and `b`. -/
theorem isTameIsomorphism_affine {deg deg' : Fin 1 → ℕ}
    {D D' : FreeAlgebra R (Fin 1) →ₗ[R] FreeAlgebra R (Fin 1)}
    {F : FreeAlgebra R (Fin 1) →ₐ[R] FreeAlgebra R (Fin 1)}
    (h : IsTameIsomorphism deg deg' D D' F) :
    ∃ a b : R, F (ι R 0) = a • ι R 0 + algebraMap R _ b := by
  obtain ⟨σ, D₀, G, -, -, hG, rfl⟩ := h
  have key : ∀ s, Relation.ReflTransGen
      (fun s t : (FreeAlgebra R (Fin 1) →ₗ[R] FreeAlgebra R (Fin 1)) ×
          (FreeAlgebra R (Fin 1) →ₐ[R] FreeAlgebra R (Fin 1)) =>
        ∃ E, IsElementaryAutomorphism deg' s.1 t.1 E ∧ t.2 = E * s.2) (D₀, 1) s →
      ∃ a b : R, s.2 (ι R 0) = a • ι R 0 + algebraMap R _ b := by
    intro s hs
    induction hs with
    | refl => exact ⟨1, 0, by simp⟩
    | tail _ hstep ih =>
      obtain ⟨E, ⟨⟨x, u, v, -, hv, hx, -⟩, -⟩, he⟩ := hstep
      obtain ⟨a, b, hs⟩ := ih
      obtain rfl := Subsingleton.elim x 0
      rw [show ({0}ᶜ : Set (Fin 1)) = ∅ by ext i; simp [Subsingleton.elim i 0], Set.image_empty,
        Algebra.adjoin_empty] at hv
      obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 hv
      exact ⟨a * u, a * c + b, by
        simp [he, hs, hx, Algebra.smul_def, mul_add, mul_assoc, add_assoc]⟩
  obtain ⟨a, b, h⟩ := key _ hG
  exact ⟨a, b, by simpa [Subsingleton.elim (σ 0) 0] using h⟩

/-- Not every isomorphism of differential graded algebras is tame.  Where `ε ^ 2 = 0` and `ε ≠ 0`
the map `x ↦ x + ε x x` on one generator `x` of degree `0`, with zero differential, has the inverse
`x ↦ x - ε x x`, and it is not tame. -/
theorem not_isTameIsomorphism_of_inverse {ε : R} (h0 : ε ≠ 0) (hε : ε * ε = 0) :
    let F : R → FreeAlgebra R (Fin 1) →ₐ[R] FreeAlgebra R (Fin 1) := fun r =>
      FreeAlgebra.lift R fun i => ι R i + r • (ι R i * ι R i)
    (F ε).comp (F (-ε)) = AlgHom.id R _ ∧ (F (-ε)).comp (F ε) = AlgHom.id R _ ∧
      ¬ IsTameIsomorphism (fun _ => (0 : ℕ)) (fun _ => 0) 0 0 (F ε) := by
  intro F
  have key : ∀ r : R, r * r = 0 → (F r).comp (F (-r)) = AlgHom.id R _ := fun r hr => by
    ext i
    simp [F, mul_add, add_mul, smul_smul, hr, mul_assoc]
  refine ⟨key ε hε, by simpa using key (-ε) (by simpa using hε), fun h => h0 ?_⟩
  obtain ⟨a, b, h⟩ := isTameIsomorphism_affine h
  have h := congrArg (FreeAlgebra.lift R fun _ : Fin 1 => (Polynomial.X : Polynomial R)) h
  have h2 := congrArg (fun p : Polynomial R => p.coeff 2) h
  simpa [F, Polynomial.coeff_X, Polynomial.coeff_C, ← pow_two] using h2

end ComplementaryLemmas.WildIsomorphism
