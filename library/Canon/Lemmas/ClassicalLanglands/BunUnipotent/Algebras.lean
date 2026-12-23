/-
Universal algebras over an algebra: free variables, vanishing of finitely many elements.
-/
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.RingTheory.FinitePresentation

/-!
# Free extensions and quotients of algebras

`IsFreeExtension j x` says that `j : A ⟶ B` makes `B` the polynomial algebra over `A` in the
variables `x`, by its universal property.
-/

noncomputable section

universe u

open CategoryTheory

namespace BunUnipotent

variable {k : Type u} [CommRing k] {A B C : CommAlgCat.{u} k}

/-- `j : A ⟶ B` makes `B` a polynomial algebra over `A` in the variables `x`. -/
def IsFreeExtension {n : ℕ} (j : A ⟶ B) (x : Fin n → B) : Prop :=
  ∀ (C : CommAlgCat.{u} k) (i : A ⟶ C) (y : Fin n → C),
    ∃! h : B ⟶ C, j ≫ h = i ∧ ∀ t, h (x t) = y t

/-- The polynomial algebra over `A` is a free extension. -/
theorem isFreeExtension_mvPolynomial (A : CommAlgCat.{u} k) (n : ℕ) :
    IsFreeExtension (CommAlgCat.ofHom (IsScalarTower.toAlgHom k A (MvPolynomial (Fin n) A)) :
      A ⟶ CommAlgCat.of k (MvPolynomial (Fin n) A)) MvPolynomial.X := by
  intro C i y
  refine ⟨CommAlgCat.ofHom (MvPolynomial.aevalTower i.hom y), ⟨?_, fun t ↦ ?_⟩, fun h hh ↦ ?_⟩
  · ext a
    simp
  · simp
  · refine CommAlgCat.hom_ext (AlgHom.coe_ringHom_injective (MvPolynomial.ringHom_ext ?_ ?_))
    · intro a
      simpa [MvPolynomial.algebraMap_eq] using DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hh.1) a
    · intro t
      simpa using hh.2 t

/-- Free extensions exist and are of finite presentation. -/
theorem exists_isFreeExtension (A : CommAlgCat.{u} k) (n : ℕ) :
    ∃ (B : CommAlgCat.{u} k) (j : A ⟶ B) (x : Fin n → B),
      IsFreeExtension j x ∧ j.hom.toRingHom.FinitePresentation := by
  refine ⟨_, _, _, isFreeExtension_mvPolynomial A n, ?_⟩
  change (algebraMap A (MvPolynomial (Fin n) A)).FinitePresentation
  exact RingHom.finitePresentation_algebraMap.mpr inferInstance

/-- A free extension of a free extension is free. -/
theorem IsFreeExtension.trans {n m : ℕ} {j : A ⟶ B} {x : Fin n → B} {D : CommAlgCat.{u} k}
    {q : B ⟶ D} {y : Fin m → D} (hj : IsFreeExtension j x) (hq : IsFreeExtension q y) :
    IsFreeExtension (j ≫ q) (Fin.append (fun t ↦ q (x t)) y) := by
  intro C i z
  obtain ⟨h₁, ⟨h₁j, h₁x⟩, u₁⟩ := hj C i (fun t ↦ z (Fin.castAdd m t))
  obtain ⟨h₂, ⟨h₂q, h₂y⟩, u₂⟩ := hq C h₁ (fun t ↦ z (Fin.natAdd n t))
  refine ⟨h₂, ⟨by rw [Category.assoc, h₂q, h₁j], fun t ↦ ?_⟩, fun h hh ↦ ?_⟩
  · induction t using Fin.addCases with
    | left t => rw [Fin.append_left, ← h₁x t, ← h₂q, CommAlgCat.comp_apply]
    | right t => rw [Fin.append_right, h₂y]
  · have e : q ≫ h = h₁ := u₁ (q ≫ h) ⟨by rw [← Category.assoc, hh.1], fun t ↦ by
      rw [CommAlgCat.comp_apply]; simpa using hh.2 (Fin.castAdd m t)⟩
    exact u₂ h ⟨e, fun t ↦ by simpa using hh.2 (Fin.natAdd n t)⟩

/-- An algebra is free over itself in no variables. -/
theorem isFreeExtension_id (A : CommAlgCat.{u} k) :
    IsFreeExtension (𝟙 A) (Fin.elim0 : Fin 0 → A) :=
  fun _ i _ ↦ ⟨i, ⟨Category.id_comp i, fun t ↦ t.elim0⟩, fun h hh ↦ by simpa using hh.1⟩

/-- The universal algebra over `A` in which finitely many elements vanish. -/
theorem exists_vanishing (A : CommAlgCat.{u} k) {n : ℕ} (c : Fin n → A) :
    ∃ (B : CommAlgCat.{u} k) (q : A ⟶ B), q.hom.toRingHom.FinitePresentation ∧
      (∀ t, q (c t) = 0) ∧
      ∀ (C : CommAlgCat.{u} k) (i : A ⟶ C), (∀ t, i (c t) = 0) → ∃! h : B ⟶ C, q ≫ h = i := by
  let I : Ideal A := Ideal.span (Set.range c)
  refine ⟨CommAlgCat.of k (A ⧸ I), CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I), ?_, fun t ↦ ?_,
    fun C i hi ↦ ?_⟩
  · refine RingHom.FinitePresentation.of_surjective _ Ideal.Quotient.mk_surjective ?_
    change (RingHom.ker (Ideal.Quotient.mk I)).FG
    rw [Ideal.mk_ker]
    exact Submodule.fg_span (Set.finite_range c)
  · exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨t, rfl⟩)
  · have hI : ∀ a ∈ I, i.hom a = 0 := by
      intro a ha
      have : I ≤ RingHom.ker i.hom.toRingHom := Ideal.span_le.mpr (by
        rintro _ ⟨t, rfl⟩; exact hi t)
      exact this ha
    refine ⟨CommAlgCat.ofHom (Ideal.Quotient.liftₐ I i.hom hI), by ext a; rfl, fun h hh ↦ ?_⟩
    ext a
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hh) a

end BunUnipotent
