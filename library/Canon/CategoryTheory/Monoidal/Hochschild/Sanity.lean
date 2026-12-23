import Canon.CategoryTheory.Monoidal.Hochschild
import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.Algebra.Group.Conj
import Mathlib.GroupTheory.Perm.Basic

/-!
# Tests for topological Hochschild homology and cohomology

A weak equivalence of coefficients gives an isomorphism of both theories.  If the tensor product
over the enveloping algebra keeps weak equivalences, homology is that tensor product; for the
group of permutations of three letters it separates a three-cycle from the identity, as the
conjugacy classes do.
-/

namespace CategoryTheory.Hochschild

open CategoryTheory MonoidalCategory MonObj Limits MonoidalClosed

universe v u

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] (A : Mon C)
  (W : MorphismProperty C) [W.ContainsIdentities]

/-- A weak equivalence of coefficients gives an isomorphism in homology. -/
theorem isIso_homology_map [HasCoequalizers C]
    [(envelopingTensor A ⋙ W.Q).HasLeftDerivedFunctor
      ((bimodWeakEquivalences A W).prod (bimodWeakEquivalences A W))]
    {M M' : Bimod A A} (f : M ⟶ M') (hf : W f.hom) :
    IsIso ((topologicalHomology A W).map f) := by
  have h : ((bimodWeakEquivalences A W).prod (bimodWeakEquivalences A W))
      ((Prod.sectL (Bimod A A) (Bimod.regular A)).map f) :=
    ⟨hf, W.id_mem _⟩
  have := Localization.inverts ((bimodWeakEquivalences A W).prod (bimodWeakEquivalences A W)).Q
    ((bimodWeakEquivalences A W).prod (bimodWeakEquivalences A W)) _ h
  dsimp only [topologicalHomology, Functor.comp_map]
  infer_instance

/-- A weak equivalence of coefficients gives an isomorphism in cohomology. -/
theorem isIso_cohomology_map [MonoidalClosed C] [HasEqualizers C]
    [(envelopingHom A ⋙ W.Q).HasRightDerivedFunctor
      ((bimodWeakEquivalences A W).op.prod (bimodWeakEquivalences A W))]
    {M M' : Bimod A A} (f : M ⟶ M') (hf : W f.hom) :
    IsIso ((topologicalCohomology A W).map f) := by
  have h : ((bimodWeakEquivalences A W).op.prod (bimodWeakEquivalences A W))
      ((Prod.sectR (Opposite.op (Bimod.regular A)) (Bimod A A)).map f) :=
    ⟨W.id_mem _, hf⟩
  have := Localization.inverts ((bimodWeakEquivalences A W).op.prod (bimodWeakEquivalences A W)).Q
    ((bimodWeakEquivalences A W).op.prod (bimodWeakEquivalences A W)) _ h
  dsimp only [topologicalCohomology, Functor.comp_map]
  infer_instance

omit [W.ContainsIdentities] in
/-- If the tensor product over the enveloping algebra keeps weak equivalences, the derived one
agrees with it: homology at `M` is the class of `M ⊗_{A ⊗ Aᵒᵖ} A`. -/
theorem nonempty_iso_of_inverts [HasCoequalizers C]
    [(envelopingTensor A ⋙ W.Q).HasLeftDerivedFunctor
      ((bimodWeakEquivalences A W).prod (bimodWeakEquivalences A W))]
    (h : ((bimodWeakEquivalences A W).prod (bimodWeakEquivalences A W)).IsInvertedBy
      (envelopingTensor A ⋙ W.Q)) (M : Bimod A A) :
    Nonempty ((topologicalHomology A W).obj M ≅
      W.Q.obj ((envelopingTensor A).obj (M, Bimod.regular A))) := by
  let P := (bimodWeakEquivalences A W).prod (bimodWeakEquivalences A W)
  have := Functor.isIso_of_isLeftDerivedFunctor_of_inverts
    ((envelopingTensor A ⋙ W.Q).totalLeftDerived P.Q P)
    ((envelopingTensor A ⋙ W.Q).totalLeftDerivedCounit P.Q P) h
  exact ⟨(asIso ((envelopingTensor A ⋙ W.Q).totalLeftDerivedCounit P.Q P)).app
    (M, Bimod.regular A)⟩

end General

section Sets

/-- The permutations of three letters, as a monoid in sets. -/
noncomputable abbrev perms : Mon Type :=
  MonTypeEquivalenceMon.inverse.obj (MonCat.of (Equiv.Perm (Fin 3)))

/-- The class of `(m, n)` in the conjugacy class of `m n` respects both actions of the
enveloping monoid, so it is defined on the tensor product over that monoid. -/
theorem classes_respect :
    envelopingActRight perms (Bimod.regular perms) ▷ (Bimod.regular perms).X ≫
        (↾fun p : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) => ConjClasses.mk (p.1 * p.2) :
          (Bimod.regular perms).X ⊗ (Bimod.regular perms).X ⟶ ConjClasses (Equiv.Perm (Fin 3))) =
      ((α_ _ _ _).hom ≫
          (Bimod.regular perms).X ◁ envelopingActLeft perms (Bimod.regular perms)) ≫
        (↾fun p : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) => ConjClasses.mk (p.1 * p.2) :
          (Bimod.regular perms).X ⊗ (Bimod.regular perms).X ⟶
            ConjClasses (Equiv.Perm (Fin 3))) := by
  ext ⟨⟨m, a, b⟩, n⟩
  refine (fun m a b n : Equiv.Perm (Fin 3) =>
    (show ConjClasses.mk (b * (m * a) * n) = ConjClasses.mk (m * (a * (n * b))) from
      ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨b⁻¹, by simp only [_root_.mul_assoc, inv_mul_cancel_left, inv_inv]⟩))) m a b n

/-- Over the group of permutations of three letters, the class of a three-cycle in the tensor
product over the enveloping monoid is not the class of the identity. -/
theorem three_cycle_ne_one :
    coequalizer.π (envelopingActRight perms (Bimod.regular perms) ▷ (Bimod.regular perms).X)
        ((α_ _ _ _).hom ≫
          (Bimod.regular perms).X ◁ envelopingActLeft perms (Bimod.regular perms))
        ((Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)), (1 : Equiv.Perm (Fin 3))) ≠
      coequalizer.π (envelopingActRight perms (Bimod.regular perms) ▷ (Bimod.regular perms).X)
        ((α_ _ _ _).hom ≫
          (Bimod.regular perms).X ◁ envelopingActLeft perms (Bimod.regular perms))
        ((1 : Equiv.Perm (Fin 3)), (1 : Equiv.Perm (Fin 3))) := by
  intro h
  have h' := congrArg (coequalizer.desc _ classes_respect) h
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, coequalizer.π_desc] at h'
  have h'' : ConjClasses.mk (Equiv.swap 0 1 * Equiv.swap 1 2 * 1 : Equiv.Perm (Fin 3)) =
      ConjClasses.mk (1 * 1 : Equiv.Perm (Fin 3)) := h'
  rw [_root_.mul_one, _root_.mul_one, ConjClasses.mk_eq_mk_iff_isConj, isConj_one_left] at h''
  exact absurd h'' (by decide)

end Sets

end CategoryTheory.Hochschild
