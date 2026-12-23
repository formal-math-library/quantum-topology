import Canon.AlgebraicTopology.CharacteristicClass.Wu

universe u

open CategoryTheory Opposite TopPair Topology AlgebraicTopology
open scoped Manifold ContDiff

namespace OrdinaryCohomologyTheory

/-- Agreement: on the point, the constant class of `c` is `c` under `A⁰(∗) ≅ Λ`.
Catalogue: ht-con-preferred-generator-u-x-and-canonical-embedding-j-x-m-m-x-m. -/
theorem coeffEquiv_constClass_punit {Λ : Type u} [AddCommGroup Λ]
    (T : OrdinaryCohomologyTheory.{u} Λ) (c : Λ) :
    T.coeffEquiv (T.constClass (TopCat.of PUnit.{u + 1}) c) = c := by
  have h : (TopCat.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩ :
      TopCat.of PUnit.{u + 1} ⟶ TopCat.of PUnit.{u + 1}) = 𝟙 _ := by ext
  rw [constClass, h, op_id, CategoryTheory.Functor.map_id]
  simp only [Functor.comp_obj, Functor.op_obj, AddCommGrpCat.hom_id, AddMonoidHom.id_apply,
    AddEquiv.apply_symm_apply]

end OrdinaryCohomologyTheory

namespace Manifold

/-- `j_x(y) = (x, y)`: the point `x` sits in the first factor.
Catalogue: ht-con-preferred-generator-u-x-and-canonical-embedding-j-x-m-m-x-m. -/
theorem diagonalSlice_apply {M : Type u} [TopologicalSpace M] (x y : M) :
    (TopPair.Hom.fst (diagonalSlice x)) y = (x, y) := rfl

variable {Λ : Type u} [AddCommGroup Λ] {T : OrdinaryCohomologyWithCup.{u} Λ} {n : ℕ}
  {M : Type u} [TopologicalSpace M]

/-- A preferred generator is nonzero (for `Λ ≠ 0`): `u_x` generates `Aⁿ(M, M − x) ≅ Λ`.
Catalogue: ht-con-preferred-generator-u-x-and-canonical-embedding-j-x-m-m-x-m. -/
theorem CohomologyOrientation.gen_ne_zero [Nontrivial Λ] (o : CohomologyOrientation T n M)
    (x : M) : o.gen x ≠ 0 := by
  intro h
  obtain ⟨a, b, hab⟩ := exists_pair_ne Λ
  exact hab ((o.bijective_gen x).1 (by simp only [h, map_zero]))

/-- Degenerate case: the empty manifold has a `Λ`-orientation.
Catalogue: ht-con-preferred-generator-u-x-and-canonical-embedding-j-x-m-m-x-m. -/
theorem nonempty_cohomologyOrientation_of_isEmpty [IsEmpty M] :
    Nonempty (CohomologyOrientation T n M) :=
  ⟨{ gen := fun x => isEmptyElim x
     bijective_gen := fun x => isEmptyElim x
     locally_consistent := fun x => isEmptyElim x }⟩

variable {o : CohomologyOrientation T n M}
  {u' : (T.A n).obj (op (complementPair (Function.diag : M → M × M)))}

/-- The fundamental class of the diagonal restricts to a nonzero class on every slice `j_x`.
Catalogue: ht-con-fundamental-cohomology-class-u-h-n-m-m-m-m-m. -/
theorem IsDiagonalFundamentalClass.slice_ne_zero [Nontrivial Λ]
    (hu : IsDiagonalFundamentalClass o u') (x : M) :
    ((T.A n).map (diagonalSlice x).op).hom u' ≠ 0 := by
  rw [hu x]
  exact o.gen_ne_zero x

/-- Non-instance: on a nonempty manifold, `0` is not the fundamental class of the diagonal.
Catalogue: ht-con-fundamental-cohomology-class-u-h-n-m-m-m-m-m. -/
theorem IsDiagonalFundamentalClass.ne_zero [Nontrivial Λ] [Nonempty M]
    (hu : IsDiagonalFundamentalClass o u') : u' ≠ 0 := by
  rintro rfl
  exact hu.slice_ne_zero (Classical.arbitrary M) (map_zero _)

/-- Degenerate case: for `M = ∅` every class is a fundamental class of the (empty) diagonal.
Catalogue: ht-con-fundamental-cohomology-class-u-h-n-m-m-m-m-m. -/
theorem isDiagonalFundamentalClass_of_isEmpty [IsEmpty M] :
    IsDiagonalFundamentalClass o u' :=
  fun x => isEmptyElim x

/-- The diagonal class pulled back along `y ↦ (x, y)` is `u_x|M`.
Catalogue: ht-def-diagonal-cohomology-class. -/
theorem diagonalClass_slice (hu : IsDiagonalFundamentalClass o u') (x : M) :
    ((T.A n).map (incl.map (TopCat.ofHom ⟨fun y : M => (x, y),
        continuous_const.prodMk continuous_id⟩)).op).hom (diagonalClass T u') =
      ((T.A n).map (TopPair.j (TopPair.ofSubset (X := TopCat.of M) {x}ᶜ)).op).hom (o.gen x) := by
  let s : TopCat.of M ⟶ TopCat.of (M × M) :=
    TopCat.ofHom ⟨fun y : M => (x, y), continuous_const.prodMk continuous_id⟩
  have key : incl.map s ≫ TopPair.j (complementPair (Function.diag : M → M × M)) =
      TopPair.j (TopPair.ofSubset (X := TopCat.of M) {x}ᶜ) ≫ diagonalSlice x :=
    MorphismProperty.Arrow.Hom.ext (TopCat.isInitialPEmpty.hom_ext _ _) (by ext; rfl)
  rw [← hu x]
  exact (congrArg (fun φ => φ.hom u') ((T.A n).map_comp
      (TopPair.j (complementPair (Function.diag : M → M × M))).op (incl.map s).op)).symm.trans
    ((congrArg (fun φ => ((T.A n).map φ.op).hom u') key).trans
      (congrArg (fun φ => φ.hom u') ((T.A n).map_comp (diagonalSlice x).op
        (TopPair.j (TopPair.ofSubset (X := TopCat.of M) {x}ᶜ)).op)))

/-- Agreement: the diagonal class is the library's dual class `u'|A` for `Δ : M → M × M`.
Catalogue: ht-def-diagonal-cohomology-class. -/
theorem diagonalClass_eq_poincareDual :
    diagonalClass T u' = poincareDual T Function.diag u' := rfl

/-- Degenerate case: for `M` a point (`n = 0`) and `Λ ≠ 0`, the diagonal class is nonzero, since
`(M, ∅) → (M, M − x)` is an isomorphism and `u_x ≠ 0` survives restriction.
Catalogue: ht-def-diagonal-cohomology-class. -/
theorem diagonalClass_ne_zero_of_subsingleton [Nontrivial Λ] [Subsingleton M] [Nonempty M]
    {o : CohomologyOrientation T 0 M}
    {u' : (T.A 0).obj (op (complementPair (Function.diag : M → M × M)))}
    (hu : IsDiagonalFundamentalClass o u') : diagonalClass T u' ≠ 0 := by
  obtain ⟨x⟩ := ‹Nonempty M›
  have hE : IsEmpty ({x}ᶜ : Set M) := ⟨fun y => y.2 (Subsingleton.elim _ _)⟩
  let Q := TopPair.ofSubset (X := TopCat.of M) {x}ᶜ
  let g : Q ⟶ incl.obj (TopCat.of M) :=
    TopPair.ofHom (𝟙 _) (TopCat.ofHom ⟨fun y => (hE.false y).elim, continuous_of_discreteTopology⟩)
      (by ext y; exact (hE.false y).elim)
  have hg : g ≫ TopPair.j Q = 𝟙 Q :=
    MorphismProperty.Arrow.Hom.ext (by ext y; exact (hE.false y).elim) (by ext; rfl)
  have hgj : ((T.A (0 : ℕ)).map g.op).hom (((T.A (0 : ℕ)).map (TopPair.j Q).op).hom (o.gen x)) =
      o.gen x :=
    (congrArg (fun φ => φ.hom (o.gen x)) ((T.A (0 : ℕ)).map_comp (TopPair.j Q).op g.op)).symm.trans
      ((congrArg (fun φ => ((T.A (0 : ℕ)).map φ.op).hom (o.gen x)) hg).trans
        (congrArg (fun φ => φ.hom (o.gen x)) ((T.A (0 : ℕ)).map_id (op Q))))
  intro h0
  have hs := diagonalClass_slice hu x
  rw [h0, map_zero] at hs
  rw [← hs] at hgj
  exact o.gen_ne_zero x (hgj.symm.trans (map_zero _))

end Manifold

namespace SteenrodSquares

variable {T : OrdinaryCohomologyWithCup.{0} (ULift.{0} (ZMod 2))} (S : SteenrodSquares T)
  (X : TopCat.{0})

/-- Test, for relative classes: `Sq` restricted to `H⁰(X, Y; ℤ/2)` is the identity.
Catalogue: ht-not-total-steenrod-square. -/
theorem relTotalSq_of_degree_zero (Q : TopPair.{0}) (a : ∀ j : ℕ, (T.A j).obj (op Q))
    (ha : ∀ j, j ≠ 0 → a j = 0) : S.relTotalSq Q a = a := by
  refine funext fun k => ?_
  simp only [SteenrodSquares.relTotalSq]
  cases k with
  | zero => exact (Fin.sum_univ_one _).trans (S.sq_zero _ Q _)
  | succ m =>
    rw [ha (m + 1) (by omega)]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : (j : ℕ) = 0
    · exact S.sq_eq_zero _ _ (by omega) Q _
    · rw [ha _ hj, map_zero]

/-- Naturality in maps of pairs: `f*(Sq a) = Sq(f*a)` for `f : (X', Y') → (X, Y)`.
Catalogue: ht-not-total-steenrod-square. -/
theorem map_relTotalSq {P Q : TopPair.{0}} (f : P ⟶ Q) (a : ∀ j : ℕ, (T.A j).obj (op Q))
    (k : ℕ) : ((T.A k).map f.op).hom (S.relTotalSq Q a k) =
      S.relTotalSq P (fun j => ((T.A j).map f.op).hom (a j)) k := by
  simp only [SteenrodSquares.relTotalSq, map_sum]
  exact Finset.sum_congr rfl fun j _ => S.map_sq _ _ f _

end SteenrodSquares

namespace Manifold

variable {T : OrdinaryCohomologyWithCup.{0} (ULift.{0} (ZMod 2))} {n : ℕ} (M : Type)
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M] [CompactSpace M] [T2Space M]
  (P : KroneckerPairing T) (S : SteenrodSquares T)
  (μ : (modTwoSingularHomology n).obj (TopCat.of M))

/-- `v₀ = 1`: the unit is a Wu class of degree `0`, as `Sq⁰ = id`.
Catalogue: ht-def-wu-class. -/
theorem isWuClass_one : IsWuClass M P S μ 0 (T.one (TopCat.of M)) := by
  intro d hd x
  obtain rfl : d = n := by omega
  rw [S.sq_zero hd]
  exact congrArg (P.kroneckerIndex μ) (T.one_mul _ _ x).symm

/-- `v_k = 0` for `k > n − k`: `0` is a Wu class, as `Sqᵏ` vanishes on `Hⁿ⁻ᵏ`.
Catalogue: ht-def-wu-class. -/
theorem isWuClass_zero_of_lt (k : ℕ) (hk : n < 2 * k) : IsWuClass M P S μ k 0 := by
  intro d hd x
  rw [S.sq_eq_zero k hd (by omega), map_zero, AddMonoidHom.zero_apply]

/-- Non-instance: if some `x ∈ Hⁿ(M)` has `⟨x, μ⟩ ≠ 0`, then `0` is not a Wu class of degree `0`.
Catalogue: ht-def-wu-class. -/
theorem not_isWuClass_zero_zero (x : (incl.op ⋙ T.A n).obj (op (TopCat.of M)))
    (hx : P.kroneckerIndex μ x ≠ 0) : ¬ IsWuClass M P S μ 0 0 := by
  intro h
  have hw := h n (by omega) x
  rw [S.sq_zero, map_zero, AddMonoidHom.zero_apply] at hw
  exact hx (hw.trans (by
    simp only [KroneckerPairing.kroneckerIndex, Functor.comp_obj, Functor.op_obj, map_zero,
      AddMonoidHom.zero_apply]))

/-- `wuClass` is a Wu class whenever one exists.
Catalogue: ht-def-wu-class. -/
theorem isWuClass_wuClass {k : ℕ} {v : (incl.op ⋙ T.A k).obj (op (TopCat.of M))}
    (hv : IsWuClass M P S μ k v) : IsWuClass M P S μ k (wuClass M P S μ k) := by
  have h : ∃ w, IsWuClass M P S μ k w := ⟨v, hv⟩
  rw [wuClass, dif_pos h]
  exact h.choose_spec

end Manifold
