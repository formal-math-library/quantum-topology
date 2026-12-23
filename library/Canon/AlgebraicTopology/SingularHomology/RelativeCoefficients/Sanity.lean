import Canon.AlgebraicTopology.SingularHomology.RelativeCoefficients
import Canon.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Set.Card
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance

namespace TopPair.relativeHomologyWithCoefficients.Tests

universe u

open CategoryTheory Limits AlgebraicTopology

variable (R : Type u) [Ring R] (M : ModuleCat.{u} R)

/-- The map `S_*(A; M) ⟶ S_*(X; M)` of singular chain complexes with coefficients in `M` induced
by the inclusion of a pair. -/
noncomputable abbrev chainMap (P : TopPair.{u}) :
    ((singularChainComplexFunctor (ModuleCat.{u} R)).obj M).obj P.snd ⟶
      ((singularChainComplexFunctor (ModuleCat.{u} R)).obj M).obj P.fst :=
  ((singularChainComplexFunctor (ModuleCat.{u} R)).obj M).map P.map

instance (P : TopPair.{u}) : Mono (chainMap R M P) := by
  have : Mono P.map := (TopCat.mono_iff_injective _).2 P.isEmbedding_map.injective
  infer_instance

/-- The sequence `0 ⟶ S_*(A; M) ⟶ S_*(X; M) ⟶ S_*(X; M) / S_*(A; M) ⟶ 0` is short exact. -/
theorem shortExact (P : TopPair.{u}) :
    (ShortComplex.mk (chainMap R M P) (cokernel.π _) (cokernel.condition _)).ShortExact :=
  { exact := ShortComplex.exact_cokernel _ }

/-- The map `H_n(X; M) ⟶ H_n(X, A; M)` induced by the quotient map of chain complexes. -/
noncomputable def fromAbsolute (P : TopPair.{u}) (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).obj P.fst ⟶
      TopPair.relativeHomologyWithCoefficients R M P n :=
  HomologicalComplex.homologyMap (cokernel.π (chainMap R M P)) n

/-- The connecting map `H_{n+1}(X, A; M) ⟶ H_n(A; M)` of the short exact sequence of chain
complexes. -/
noncomputable def connecting (P : TopPair.{u}) (n : ℕ) :
    TopPair.relativeHomologyWithCoefficients R M P (n + 1) ⟶
      ((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).obj P.snd :=
  (shortExact R M P).δ (n + 1) n rfl

/-- Degenerate pair `A = X`: `H_n(X, X; M) = 0`. Fails if the chains of `A` are not divided
out. -/
theorem isZero_diag (X : TopCat.{u}) (n : ℕ) :
    IsZero (TopPair.relativeHomologyWithCoefficients R M (TopPair.diag.obj X) n) := by
  have : Epi (chainMap R M (TopPair.diag.obj X)) := by
    change Epi (((singularChainComplexFunctor (ModuleCat.{u} R)).obj M).map (𝟙 X))
    rw [CategoryTheory.Functor.map_id]
    infer_instance
  exact (HomologicalComplex.homologyFunctor _ _ n).map_isZero (isZero_cokernel_of_epi _)

/-- Pair `(X, ∅)`: `H_n(X, ∅; M)` is Mathlib's singular homology `H_n(X; M)` with coefficients in
`M`, the homology of `S_*(X; R) ⊗_R M`. -/
theorem nonempty_iso_ofTopCat (X : TopCat.{u}) (n : ℕ) :
    Nonempty (TopPair.relativeHomologyWithCoefficients R M (TopPair.ofTopCat X) n ≅
      ((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).obj X) := by
  have h : chainMap R M (TopPair.ofTopCat X) = 0 :=
    HomologicalComplex.hom_ext _ _ fun _ ↦ SSet.chainComplex_hom_ext fun x ↦
      PEmpty.elim ((TopCat.toSSetObjEquiv _ _ x) (stdSimplex.vertex 0))
  exact ⟨(HomologicalComplex.homologyFunctor _ _ n).mapIso
    (cokernelIsoOfEq h ≪≫ cokernelZeroIsoTarget)⟩

/-- Value at a point: `H_0(pt, ∅; M) ≅ M`. -/
theorem nonempty_iso_point_zero :
    Nonempty (TopPair.relativeHomologyWithCoefficients R M
      (TopPair.ofTopCat (TopCat.of PUnit.{u + 1})) 0 ≅ M) := by
  obtain ⟨e⟩ := nonempty_iso_ofTopCat R M (TopCat.of PUnit.{u + 1}) 0
  let _ : Unique (TopCat.of PUnit.{u + 1}) := inferInstanceAs (Unique PUnit)
  let _ : TotallyDisconnectedSpace (TopCat.of PUnit.{u + 1}) :=
    ⟨fun _ _ _ ↦ Set.subsingleton_of_subsingleton⟩
  exact ⟨e ≪≫ singularHomologyFunctorZeroOfTotallyDisconnectedSpace (ModuleCat.{u} R) M
    (TopCat.of PUnit.{u + 1}) ≪≫ coproductUniqueIso _⟩

/-- Value at a point: `H_n(pt, ∅; M) = 0` for `n ≠ 0`. -/
theorem isZero_point_of_ne_zero (n : ℕ) (hn : n ≠ 0) :
    IsZero (TopPair.relativeHomologyWithCoefficients R M
      (TopPair.ofTopCat (TopCat.of PUnit.{u + 1})) n) := by
  obtain ⟨e⟩ := nonempty_iso_ofTopCat R M (TopCat.of PUnit.{u + 1}) n
  let _ : TotallyDisconnectedSpace (TopCat.of PUnit.{u + 1}) :=
    ⟨fun _ _ _ ↦ Set.subsingleton_of_subsingleton⟩
  exact (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat.{u} R) n M
    (TopCat.of PUnit.{u + 1}) hn).of_iso e

/-- Coefficients `M = 0`: `H_n(X, A; 0) = 0` for every pair. Fails if the coefficients are
ignored. -/
theorem isZero_of_isZero (hM : IsZero M) (P : TopPair.{u}) (n : ℕ) :
    IsZero (TopPair.relativeHomologyWithCoefficients R M P n) := by
  have h : IsZero (((singularChainComplexFunctor (ModuleCat.{u} R)).obj M).obj P.fst) :=
    ((singularChainComplexFunctor (ModuleCat.{u} R)).map_isZero hM).obj P.fst
  have h' : IsZero (cokernel (chainMap R M P)) :=
    IsZero.of_epi_eq_zero (cokernel.π (chainMap R M P)) (h.eq_of_src _ _)
  exact (HomologicalComplex.homologyFunctor _ _ n).map_isZero h'

/-- Exact sequence of the pair, at `H_n(X; M)`: the sequence
`H_n(A; M) ⟶ H_n(X; M) ⟶ H_n(X, A; M)` is exact. -/
theorem exact_map_fromAbsolute (P : TopPair.{u}) (n : ℕ) :
    ∃ h : ((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map P.map ≫
        fromAbsolute R M P n = 0,
      (ShortComplex.mk _ _ h).Exact :=
  ⟨_, (shortExact R M P).homology_exact₂ n⟩

/-- Exact sequence of the pair, at `H_{n+1}(X, A; M)`: the sequence
`H_{n+1}(X; M) ⟶ H_{n+1}(X, A; M) ⟶ H_n(A; M)` is exact. -/
theorem exact_fromAbsolute_connecting (P : TopPair.{u}) (n : ℕ) :
    ∃ h : fromAbsolute R M P (n + 1) ≫ connecting R M P n = 0, (ShortComplex.mk _ _ h).Exact :=
  ⟨_, (shortExact R M P).homology_exact₃ (n + 1) n rfl⟩

/-- Exact sequence of the pair, at `H_n(A; M)`: the sequence
`H_{n+1}(X, A; M) ⟶ H_n(A; M) ⟶ H_n(X; M)` is exact. -/
theorem exact_connecting_map (P : TopPair.{u}) (n : ℕ) :
    ∃ h : connecting R M P n ≫
        ((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map P.map = 0,
      (ShortComplex.mk _ _ h).Exact :=
  ⟨_, (shortExact R M P).homology_exact₁ (n + 1) n rfl⟩

/-- End of the exact sequence of the pair: `H_0(X; M) ⟶ H_0(X, A; M)` is an epimorphism. -/
theorem epi_fromAbsolute_zero (P : TopPair.{u}) : Epi (fromAbsolute R M P 0) := by
  have h := HomologicalComplex.homologyι_naturality (cokernel.π (chainMap R M P)) 0
  have h1 : Epi ((cokernel.π (chainMap R M P)).f 0) :=
    inferInstanceAs (Epi ((HomologicalComplex.eval _ _ 0).map (cokernel.π (chainMap R M P))))
  have h2 : Epi (HomologicalComplex.homologyMap (cokernel.π (chainMap R M P)) 0 ≫
      HomologicalComplex.homologyι _ 0) := by
    rw [h]
    infer_instance
  have h3 : Epi ((HomologicalComplex.homologyMap (cokernel.π (chainMap R M P)) 0 ≫
      HomologicalComplex.homologyι _ 0) ≫ inv (HomologicalComplex.homologyι _ 0)) :=
    epi_comp _ _
  rwa [Category.assoc, IsIso.hom_inv_id, Category.comp_id] at h3

/-- If the inclusion induces isomorphisms `H_n(A; M) ≅ H_n(X; M)` in all degrees, then
`H_n(X, A; M) = 0` in all degrees, by the exact sequence of the pair. -/
theorem isZero_of_isIso_map (P : TopPair.{u})
    (h : ∀ n, IsIso (((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map P.map)) (n : ℕ) :
    IsZero (TopPair.relativeHomologyWithCoefficients R M P n) := by
  have hzero : ∀ k, fromAbsolute R M P k = 0 := fun k ↦ by
    obtain ⟨h0, -⟩ := exact_map_fromAbsolute R M P k
    have := h k
    exact (cancel_epi (((singularHomologyFunctor (ModuleCat.{u} R) k).obj M).map P.map)).1
      (h0.trans comp_zero.symm)
  cases n with
  | zero =>
    have := epi_fromAbsolute_zero R M P
    exact IsZero.of_epi_eq_zero _ (hzero 0)
  | succ n =>
    obtain ⟨h1, h1e⟩ := exact_fromAbsolute_connecting R M P n
    obtain ⟨h2, -⟩ := exact_connecting_map R M P n
    have hmono : Mono (connecting R M P n) := (ShortComplex.exact_iff_mono _ (hzero (n + 1))).1 h1e
    have := h n
    have hc : connecting R M P n = 0 :=
      (cancel_mono (((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map P.map)).1
        (h2.trans zero_comp.symm)
    exact IsZero.of_mono_eq_zero _ hc

/-- A deformation retract: if `r : X ⟶ A` restricts to the identity of `A` and is homotopic to
the identity of `X`, then `H_n(X, A; M) = 0` in all degrees. -/
theorem isZero_of_deformationRetract (P : TopPair.{u}) (r : P.fst ⟶ P.snd)
    (hr : P.map ≫ r = 𝟙 P.snd) (H : TopCat.Homotopy (r ≫ P.map) (𝟙 P.fst)) (n : ℕ) :
    IsZero (TopPair.relativeHomologyWithCoefficients R M P n) := by
  refine isZero_of_isIso_map R M P (fun k ↦ ?_) n
  refine ⟨((singularHomologyFunctor (ModuleCat.{u} R) k).obj M).map r, ?_, ?_⟩
  · rw [← Functor.map_comp, hr, CategoryTheory.Functor.map_id]
  · rw [← Functor.map_comp]
    exact (H.congr_homologyMap_singularChainComplexFunctor M k).trans
      (((singularHomologyFunctor (ModuleCat.{u} R) k).obj M).map_id _)

/-- Example of a pair with `A ≠ X` and `A ≠ ∅`: for a point `x` of the real line,
`H_n(ℝ, {x}; M) = 0` in all degrees, although `H_0(ℝ; M) ≅ M`. -/
theorem isZero_real_point (R : Type) [Ring R] (M : ModuleCat.{0} R) (x : ℝ) (n : ℕ) :
    IsZero (TopPair.relativeHomologyWithCoefficients R M
      (TopPair.ofSubset (X := TopCat.of ℝ) {x}) n) := by
  let r : TopCat.of ℝ ⟶ TopCat.of ({x} : Set ℝ) :=
    TopCat.ofHom ⟨fun _ ↦ ⟨x, rfl⟩, continuous_const⟩
  have H : ContinuousMap.Homotopy (ContinuousMap.const ℝ x) (ContinuousMap.id ℝ) :=
    { toFun := fun p ↦ x + (p.1 : ℝ) * (p.2 - x)
      continuous_toFun := by fun_prop
      map_zero_left := fun y ↦ by simp
      map_one_left := fun y ↦ by simp }
  refine isZero_of_deformationRetract R M (TopPair.ofSubset (X := TopCat.of ℝ) {x}) r ?_ H n
  ext y
  exact Subtype.ext y.2.symm

/-- A nonzero relative group of a pair with `A ≠ ∅` and `A ≠ X`: for two distinct points `a`, `b`
of the real line, `H_1(ℝ, {a, b}; ℤ/2) ≠ 0`. The connecting map is onto the kernel of
`H_0({a, b}; ℤ/2) ⟶ H_0(ℝ; ℤ/2)`, a map from a group with four elements to a group with two. -/
theorem not_isZero_real_pair_one (a b : ℝ) (hab : a ≠ b) :
    ¬ IsZero (TopPair.relativeHomologyWithCoefficients (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2))
      (TopPair.ofSubset (X := TopCat.of ℝ) {a, b}) 1) := by
  intro hz
  obtain ⟨h2, h2e⟩ := exact_connecting_map (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2))
    (TopPair.ofSubset (X := TopCat.of ℝ) {a, b}) 0
  have hmono : Mono (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 0).obj
      (ModuleCat.of (ZMod 2) (ZMod 2))).map (TopPair.ofSubset (X := TopCat.of ℝ) {a, b}).map) :=
    (ShortComplex.exact_iff_mono _ (hz.eq_of_src _ _)).1 h2e
  have hinj := (ModuleCat.mono_iff_injective _).1 hmono
  let eA := singularHomologyFunctorZeroOfTotallyDisconnectedSpace (ModuleCat.{0} (ZMod 2))
      (ModuleCat.of (ZMod 2) (ZMod 2)) (TopCat.of (({a, b} : Set ℝ))) ≪≫
    (biproduct.isoCoproduct _).symm ≪≫ ModuleCat.biproductIsoPi _
  let eX := asIso (TopCat.singularHomology₀ε (TopCat.of ℝ) (ModuleCat.of (ZMod 2) (ZMod 2)))
  have cA := Nat.card_congr eA.toLinearEquiv.toEquiv
  have cX := Nat.card_congr eX.toLinearEquiv.toEquiv
  have c2 : Nat.card (({a, b} : Set ℝ)) = 2 := by
    rw [Nat.card_coe_set_eq, Set.ncard_pair hab]
  have c4 : Nat.card ((({a, b} : Set ℝ)) → ZMod 2) = 4 := by
    rw [Nat.card_fun, c2, Nat.card_zmod]
    rfl
  have hfin : Finite (ModuleCat.of (ZMod 2) (ZMod 2)) := inferInstanceAs (Finite (ZMod 2))
  have hfin' : Finite (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 0).obj
      (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopPair.ofSubset (X := TopCat.of ℝ) {a, b}).fst) :=
    Finite.of_equiv _ eX.toLinearEquiv.toEquiv.symm
  have hle := Nat.card_le_card_of_injective _ hinj
  have c2' : Nat.card (ModuleCat.of (ZMod 2) (ZMod 2)) = 2 := Nat.card_zmod 2
  have c4' : Nat.card (ModuleCat.of (ZMod 2) (((({a, b} : Set ℝ))) → ZMod 2)) = 4 := c4
  have hle' : (4 : ℕ) ≤ 2 := (c4'.symm.trans cA.symm).le.trans (hle.trans (cX.trans c2').le)
  omega

/-- A ring that is not commutative: for the ring `R` of `2 × 2` integer matrices and `M = R`,
`H_0(pt, ∅; M) ≅ M`. -/
theorem nonempty_iso_point_zero_matrix :
    Nonempty (TopPair.relativeHomologyWithCoefficients (Matrix (Fin 2) (Fin 2) ℤ)
      (ModuleCat.of _ (Matrix (Fin 2) (Fin 2) ℤ)) (TopPair.ofTopCat (TopCat.of PUnit.{1})) 0 ≅
      ModuleCat.of _ (Matrix (Fin 2) (Fin 2) ℤ)) :=
  nonempty_iso_point_zero _ _

/-- With coefficients in the ring itself, `H_n(X, A; R)` is the relative singular homology of the
pair with coefficients in `R`, the homology of the quotient complex `S_*(X; R) / S_*(A; R)`. -/
theorem eq_singularHomology_self (R : Type u) [CommRing R] (P : TopPair.{u}) (n : ℕ) :
    TopPair.relativeHomologyWithCoefficients R (ModuleCat.of R R) P n =
      TopPair.singularHomology R P n :=
  rfl

end TopPair.relativeHomologyWithCoefficients.Tests
