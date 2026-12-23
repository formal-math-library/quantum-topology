/-
The matrix entries of the morphisms of `Cob³/l(∅)` under Khovanov's topological field theory.
-/
import Canon.Lemmas.BarNatan.KhovanovFunctor
import Canon.Lemmas.BarNatan.LoopIso

/-!
# Telling morphisms of `Cob³/l(∅)` apart

Khovanov's topological field theory is an additive functor on `BarNatan.Cob3l 0`, so every
morphism there has a matrix of integers, indexed by the states of the two smoothings.  Morphisms
with different matrices are different, and the matrix of a homogeneous morphism respects the
degrees of the states.

## Main definitions and results

* `BarNatan.Cob3l.khovanovCoeff`: the matrix entry of a morphism of `Cob3l 0` between two states.
* `BarNatan.Cob3l.khovanovCoeff_homMk`, `BarNatan.Cob3l.khovanovCoeff_id`,
  `BarNatan.Cob3l.khovanovCoeff_add`: the entries of a cobordism, of an identity and of a sum.
* `BarNatan.Cob3l.homMk_ne_of_khovanovEntry_ne`, `BarNatan.Cob3l.homMk_ne_zero_of_khovanovEntry_ne`:
  the classes of two cobordisms with different matrix entries are different, and the class of a
  cobordism with a nonzero matrix entry is not zero.
* `BarNatan.Cob3l.stateDegree_eq_of_khovanovCoeff_ne_zero`: a homogeneous morphism of degree `d`
  has nonzero matrix entries only between states whose degrees differ by `d`.
* `BarNatan.Cobordism.khovanovEntry_nonneg`, `BarNatan.Cob3l.homMk_ne_neg_homMk_ofIso`: the
  matrix entries of a cobordism are not negative, so that the class of a cobordism is never the
  negative of the class of a product cobordism.
-/

open CategoryTheory

namespace BarNatan

namespace Cob3l

variable {O O' : Smoothing 0}

/-- The matrix entry, between the states `S` and `S'`, of a morphism of `Cob3l 0` under
Khovanov's topological field theory: the coefficient of `S'` in the image of the basis vector
of `S`. -/
noncomputable def khovanovCoeff (f : Cob3l.of O ⟶ Cob3l.of O') (S : Finset O.Loop)
    (S' : Finset O'.Loop) : ℤ :=
  (khovanovFunctor.map f).hom (Pi.single S 1) S'

/-- The matrix entries of a cobordism. -/
theorem khovanovCoeff_homMk (C : Cobordism O O') (S : Finset O.Loop) (S' : Finset O'.Loop) :
    khovanovCoeff (Cob3l.homMk C) S S' = C.khovanovEntry S S' :=
  (khovanovFunctor_map_homMk C (Pi.single S 1) S').trans
    ((Finset.sum_eq_single S (fun T _ hT => by rw [Pi.single_eq_of_ne hT, zero_mul])
      (fun h => absurd (Finset.mem_univ S) h)).trans (by rw [Pi.single_eq_same, one_mul]))

/-- The matrix of a sum is the sum of the matrices. -/
theorem khovanovCoeff_add (f g : Cob3l.of O ⟶ Cob3l.of O') (S : Finset O.Loop)
    (S' : Finset O'.Loop) :
    khovanovCoeff (f + g) S S' = khovanovCoeff f S S' + khovanovCoeff g S S' :=
  congrArg (fun h : khovanovFunctor.obj (Cob3l.of O) ⟶ khovanovFunctor.obj (Cob3l.of O') =>
    h.hom (Pi.single S 1) S') (khovanovFunctor.map_add (f := f) (g := g))

/-- The matrix of the negative of a morphism. -/
theorem khovanovCoeff_neg (f : Cob3l.of O ⟶ Cob3l.of O') (S : Finset O.Loop)
    (S' : Finset O'.Loop) : khovanovCoeff (-f) S S' = -khovanovCoeff f S S' :=
  congrArg (fun h : khovanovFunctor.obj (Cob3l.of O) ⟶ khovanovFunctor.obj (Cob3l.of O') =>
    h.hom (Pi.single S 1) S') (khovanovFunctor.map_neg (f := f))

/-- The matrix of the zero morphism is zero. -/
theorem khovanovCoeff_zero (S : Finset O.Loop) (S' : Finset O'.Loop) :
    khovanovCoeff (0 : Cob3l.of O ⟶ Cob3l.of O') S S' = 0 :=
  congrArg (fun h : khovanovFunctor.obj (Cob3l.of O) ⟶ khovanovFunctor.obj (Cob3l.of O') =>
    h.hom (Pi.single S 1) S') (khovanovFunctor.map_zero (Cob3l.of O) (Cob3l.of O'))

/-- The matrix of an identity is the identity matrix. -/
theorem khovanovCoeff_id (O : Smoothing 0) (S S' : Finset O.Loop) :
    khovanovCoeff (𝟙 (Cob3l.of O)) S S' = if S = S' then 1 else 0 :=
  (congrArg (fun h : khovanovFunctor.obj (Cob3l.of O) ⟶ khovanovFunctor.obj (Cob3l.of O) =>
    h.hom (Pi.single S 1) S') (khovanovFunctor.map_id (Cob3l.of O))).trans
    ((Pi.single_apply S (1 : ℤ) S').trans (if_congr eq_comm rfl rfl))

/-- Two cobordisms with different matrix entries are different morphisms of `Cob3l 0`. -/
theorem homMk_ne_of_khovanovEntry_ne {C C' : Cobordism O O'} (S : Finset O.Loop)
    (S' : Finset O'.Loop) (h : C.khovanovEntry S S' ≠ C'.khovanovEntry S S') :
    Cob3l.homMk C ≠ Cob3l.homMk C' := fun e =>
  h ((khovanovCoeff_homMk C S S').symm.trans
    ((congrArg (fun f => khovanovCoeff f S S') e).trans (khovanovCoeff_homMk C' S S')))

/-- A cobordism with a nonzero matrix entry is not zero in `Cob3l 0`. -/
theorem homMk_ne_zero_of_khovanovEntry_ne {C : Cobordism O O'} (S : Finset O.Loop)
    (S' : Finset O'.Loop) (h : C.khovanovEntry S S' ≠ 0) : Cob3l.homMk C ≠ 0 := fun e =>
  h ((khovanovCoeff_homMk C S S').symm.trans
    ((congrArg (fun f => khovanovCoeff f S S') e).trans (khovanovCoeff_zero S S')))

/-- **Khovanov's topological field theory respects the degrees**: a homogeneous morphism of
degree `d` has nonzero matrix entries only between states whose degrees differ by `d`. -/
theorem stateDegree_eq_of_khovanovCoeff_ne_zero {d : ℤ} {f : Cob3l.of O ⟶ Cob3l.of O'}
    (hf : f ∈ Cob3l.homogeneous O O' d) {S : Finset O.Loop} {S' : Finset O'.Loop}
    (h : khovanovCoeff f S S' ≠ 0) : O'.stateDegree S' = O.stateDegree S + d := by
  revert h
  refine AddSubgroup.closure_induction
    (p := fun f _ => khovanovCoeff f S S' ≠ 0 → O'.stateDegree S' = O.stateDegree S + d)
    ?_ ?_ ?_ ?_ hf
  · rintro f ⟨C, hC, rfl⟩ h
    rw [khovanovCoeff_homMk] at h
    rw [← hC]
    exact C.stateDegree_eq_of_khovanovEntry_ne_zero h
  · intro h
    exact absurd (khovanovCoeff_zero S S') h
  · intro x y _ _ hx hy h
    rw [khovanovCoeff_add] at h
    by_cases h' : khovanovCoeff x S S' = 0
    · exact hy (by rwa [h', zero_add] at h)
    · exact hx h'
  · intro x _ hx h
    rw [khovanovCoeff_neg] at h
    exact hx (neg_ne_zero.1 h)

end Cob3l

/-- The matrix entries of a cobordism under Khovanov's topological field theory are not
negative. -/
theorem Cobordism.khovanovEntry_nonneg {O O' : Smoothing 0} (C : Cobordism O O')
    (S : Finset O.Loop) (S' : Finset O'.Loop) : 0 ≤ C.khovanovEntry S S' := by
  have h : ∀ g m : ℕ, 0 ≤ Cobordism.markFactor g m := fun g m => by
    unfold Cobordism.markFactor
    split
    · exact pow_nonneg (by norm_num) g
    · exact le_refl 0
  unfold Cobordism.khovanovEntry
  refine mul_nonneg (Finset.prod_nonneg fun r _ => h _ _) (Multiset.prod_nonneg fun x hx => ?_)
  obtain ⟨g, -, rfl⟩ := Multiset.mem_map.1 hx
  exact h g 0

/-- The class of a cobordism is not the negative of the class of a product cobordism: composed
with the inverse product cobordism it would be a cobordism whose class is minus the identity,
with a negative matrix entry. -/
theorem Cob3l.homMk_ne_neg_homMk_ofIso {O O' : Smoothing 0} (C : Cobordism O O')
    (b : O.Iso O') : Cob3l.homMk C ≠ -Cob3l.homMk (Cobordism.ofIso b) := by
  intro h
  have h1 : Cob3l.homMk (C.comp (Cobordism.ofIso b.symm)) = -𝟙 (Cob3l.of O) := by
    rw [← Cob3l.homMk_comp, h, Preadditive.neg_comp, Cob3l.homMk_comp,
      Cobordism.ofIso_comp_ofIso_symm, Cob3l.homMk_id]
  have h2 := congrArg (fun f => Cob3l.khovanovCoeff f ∅ ∅) h1
  simp only [Cob3l.khovanovCoeff_homMk, Cob3l.khovanovCoeff_neg, Cob3l.khovanovCoeff_id,
    if_true] at h2
  have h3 := Cobordism.khovanovEntry_nonneg (C.comp (Cobordism.ofIso b.symm)) ∅ ∅
  omega

end BarNatan
