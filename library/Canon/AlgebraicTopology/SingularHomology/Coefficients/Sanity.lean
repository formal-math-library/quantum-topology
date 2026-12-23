import Canon.AlgebraicTopology.SingularHomology.Coefficients
import Canon.Lemmas.DeRham.PuncturedPlane
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

universe u

open CategoryTheory Limits AlgebraicTopology
open scoped Manifold ContDiff

namespace SingularHomology.Coefficients.Sanity

/-- The one-point space. -/
abbrev pt : TopCat.{u} := TopCat.of PUnit.{u + 1}

instance : Unique pt.{u} := inferInstanceAs (Unique PUnit)

instance : TotallyDisconnectedSpace pt.{u} := ⟨fun _ _ _ ↦ Set.subsingleton_of_subsingleton⟩

/-- Test (point), for Mathlib's `H_*(−; M)`: `H_n(pt; M) = 0` for `n ≠ 0` and
`H_0(pt; M) ≅ M`.
Catalogue: ht-def-singular-homology-with-coefficients. -/
theorem singularHomologyWithCoefficients_point (R : Type u) [CommRing R] (M : ModuleCat.{u} R) :
    (∀ n : ℕ, n ≠ 0 → IsZero (((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).obj pt)) ∧
      Nonempty (((singularHomologyFunctor (ModuleCat.{u} R) 0).obj M).obj pt ≅ M) :=
  ⟨fun n hn ↦
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat.{u} R) n M pt hn,
    ⟨singularHomologyFunctorZeroOfTotallyDisconnectedSpace (ModuleCat.{u} R) M pt ≪≫
      coproductUniqueIso _⟩⟩

/-- With coefficients in `R` itself, Mathlib's `H_n(X; R)` is the
singular homology `TopCat.singularHomology R n` of `Canon.AlgebraicTopology.SingularHomology.Basic`.
Catalogue: ht-def-singular-homology-with-coefficients. -/
theorem singularHomologyWithCoefficients_self (R : Type u) [CommRing R] (X : TopCat.{u})
    (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj X =
      (TopCat.singularHomology R n).obj X :=
  rfl

/-- Degenerate case `M = 0`: `H_n(X; M) = 0` for every space `X` when `M` is zero. Fails if the
coefficients are ignored (`H_0(pt; R) ≅ R`).
Catalogue: ht-def-singular-homology-with-coefficients. -/
theorem isZero_singularHomologyWithCoefficients_of_isZero (R : Type u) [CommRing R]
    (M : ModuleCat.{u} R) (hM : IsZero M) (X : TopCat.{u}) (n : ℕ) :
    IsZero (((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).obj X) :=
  (HomologicalComplex.homologyFunctor _ _ n).map_isZero
    (((singularChainComplexFunctor (ModuleCat.{u} R)).map_isZero hM).obj X)

/-- Characterisation: the coboundary is the sources' unsigned `δφ = φ ∘ ∂`. Fails for May's
`(-1)^q`, Milnor–Stasheff's `(-1)^{q+1}` or any other signed convention.
Catalogue: ht-def-singular-cochain-complex. -/
theorem singularCochainComplex_d (R : Type u) [CommRing R] (M : ModuleCat.{u} R)
    (X : TopCat.{u}) (q : ℕ) (φ : ((TopCat.singularChainComplex R).obj X).X q ⟶ M) :
    ((TopCat.singularCochainComplex R M X).d q (q + 1)).hom φ =
      ((TopCat.singularChainComplex R).obj X).d (q + 1) q ≫ φ :=
  rfl

/-- Degenerate case `M = 0`: `S^q(X; 0) = 0` for every `X` and `q`. Fails if the coefficients are
ignored (`Hom(S_q(X; R), R) ≠ 0` as soon as `X` is nonempty).
Catalogue: ht-def-singular-cochain-complex. -/
theorem isZero_singularCochainComplex_zero (R : Type u) [CommRing R] (X : TopCat.{u}) (q : ℕ) :
    IsZero ((TopCat.singularCochainComplex R (ModuleCat.of R PUnit.{u + 1}) X).X q) := by
  have : Subsingleton ((TopCat.singularCochainComplex R (ModuleCat.of R PUnit.{u + 1}) X).X q) :=
    ⟨fun f g ↦ by
      show @Eq (((TopCat.singularChainComplex R).obj X).X q ⟶ ModuleCat.of R PUnit.{u + 1}) f g
      ext⟩
  exact ModuleCat.isZero_of_subsingleton _

/-- Degenerate case `A = X`: `S^q(X, X; M) = 0`. Fails if the cochains of the ambient space are
used in place of those of the pair.
Catalogue: ht-def-relative-singular-cochain-complex. -/
theorem isZero_relativeSingularCochainComplex_diag (R : Type u) [CommRing R]
    (M : ModuleCat.{u} R) (X : TopCat.{u}) (q : ℕ) :
    IsZero ((TopPair.singularCochainComplex R M (TopPair.diag.obj X)).X q) := by
  have : Epi ((TopCat.singularChainComplex R).map (TopPair.diag.obj X).map) := by
    change Epi ((TopCat.singularChainComplex R).map (𝟙 X))
    rw [CategoryTheory.Functor.map_id]
    infer_instance
  have h : IsZero ((TopPair.singularChainComplex R (TopPair.diag.obj X)).X q) :=
    (HomologicalComplex.eval _ _ q).map_isZero (isZero_cokernel_of_epi _)
  exact ((linearYoneda R (ModuleCat.{u} R)).obj M).map_isZero h.op

/-- Characterisation: the relative coboundary is `δφ = φ ∘ ∂` on `Hom_R(S_q(X, A; R), M)`.
Fails for a signed coboundary.
Catalogue: ht-def-relative-singular-cochain-complex. -/
theorem relativeSingularCochainComplex_d (R : Type u) [CommRing R] (M : ModuleCat.{u} R)
    (P : TopPair.{u}) (q : ℕ) (φ : (TopPair.singularChainComplex R P).X q ⟶ M) :
    ((TopPair.singularCochainComplex R M P).d q (q + 1)).hom φ =
      (TopPair.singularChainComplex R P).d (q + 1) q ≫ φ :=
  rfl

/-- For the pair `(X, ∅)` the projection of the singular chains of `X` onto the relative
chains is an isomorphism of chain complexes. -/
theorem isIso_cokernel_π_ofTopCat (R : Type u) [CommRing R] (X : TopCat.{u}) :
    IsIso (cokernel.π ((TopCat.singularChainComplex R).map (TopPair.ofTopCat X).map)) := by
  have hz : (TopCat.singularChainComplex R).map (TopPair.ofTopCat X).map = 0 :=
    HomologicalComplex.hom_ext _ _ fun _ ↦ SSet.chainComplex_hom_ext fun x ↦
      PEmpty.elim ((TopCat.toSSetObjEquiv _ _ x) (stdSimplex.vertex 0))
  have h : cokernel.π ((TopCat.singularChainComplex R).map (TopPair.ofTopCat X).map) =
      cokernel.π 0 ≫ (cokernelIsoOfEq hz).inv := by
    rw [Iso.eq_comp_inv]
    exact π_comp_cokernelIsoOfEq_hom hz
  rw [h]
  infer_instance

/-- Example with nonzero groups, the pair `(X, ∅)`: the relative singular cochain complex of
`(X, ∅)` is isomorphic to the singular cochain complex of `X`, by precomposition with the
projection `S_*(X; R) → S_*(X, ∅; R)`. Fails if the relative cochains are taken to be `0`, or
the cochains of the subspace.
Catalogue: ht-def-relative-singular-cochain-complex. -/
theorem relativeSingularCochainComplex_empty (R : Type u) [CommRing R] (M : ModuleCat.{u} R)
    (X : TopCat.{u}) :
    Nonempty (TopPair.singularCochainComplex R M (TopPair.ofTopCat X) ≅
      TopCat.singularCochainComplex R M X) := by
  have := isIso_cokernel_π_ofTopCat R X
  exact ⟨(((linearYoneda R (ModuleCat.{u} R)).obj M).mapHomologicalComplex _).mapIso
    ((HomologicalComplex.opFunctor _ _).mapIso
      (asIso (cokernel.π ((TopCat.singularChainComplex R).map (TopPair.ofTopCat X).map))).op)⟩

section RelativeCochains

open Simplicial

/-- The singular chains of a point: `S_q(pt; R) ≅ R` in every degree `q`. -/
theorem nonempty_singularChainComplex_point_iso (R : Type u) [CommRing R] (q : ℕ) :
    Nonempty (((TopCat.singularChainComplex R).obj pt).X q ≅ ModuleCat.of R R) :=
  ⟨(HomologicalComplex.eval _ _ q).mapIso
      (singularChainComplexFunctorIsoOfTotallyDisconnectedSpace (ModuleCat.{u} R)
        (ModuleCat.of R R) pt) ≪≫ coproductUniqueIso _⟩

/-- Value at a point: `S^q(pt; M) = Hom_R(S_q(pt; R), M) ≅ M` in every degree `q`. -/
theorem singularCochainComplex_point (R : Type u) [CommRing R] (M : ModuleCat.{u} R) (q : ℕ) :
    Nonempty ((TopCat.singularCochainComplex R M pt).X q ≅ M) := by
  obtain ⟨e⟩ := nonempty_singularChainComplex_point_iso R q
  exact ⟨((linearYoneda R (ModuleCat.{u} R)).obj M).mapIso e.symm.op ≪≫
    (ModuleCat.homLinearEquiv.trans (LinearMap.ringLmapEquivSelf R R M)).toModuleIso⟩

/-- Value for the pair `(pt, ∅)`: the relative cochain groups are `S^q(pt, ∅; M) ≅ M` in every
degree `q`; none of them vanishes when `M ≠ 0`. Fails if the coefficients are ignored
(`S^q(pt, ∅; R) ≅ R`).
Catalogue: ht-def-relative-singular-cochain-complex. -/
theorem relativeSingularCochainComplex_point (R : Type u) [CommRing R] (M : ModuleCat.{u} R)
    (q : ℕ) :
    Nonempty ((TopPair.singularCochainComplex R M (TopPair.ofTopCat pt)).X q ≅ M) := by
  obtain ⟨c⟩ := relativeSingularCochainComplex_empty R M pt
  obtain ⟨e⟩ := singularCochainComplex_point R M q
  exact ⟨(HomologicalComplex.eval _ _ q).mapIso c ≪≫ e⟩

/-- The differentials of isomorphic complexes are conjugate. -/
theorem d_eq_of_iso {ι V : Type*} [Category V] [HasZeroMorphisms V] {c : ComplexShape ι}
    {K L : HomologicalComplex V c} (e : K ≅ L) (i j : ι) :
    K.d i j = e.hom.f i ≫ L.d i j ≫ e.inv.f j := by
  rw [← Category.assoc, e.hom.comm, Category.assoc, ← HomologicalComplex.comp_f, e.hom_inv_id,
    HomologicalComplex.id_f, Category.comp_id]

/-- A differential of a complex is an isomorphism when that of an isomorphic complex is. -/
theorem isIso_d_of_iso {ι V : Type*} [Category V] [HasZeroMorphisms V] {c : ComplexShape ι}
    {K L : HomologicalComplex V c} (e : K ≅ L) (i j : ι) [IsIso (L.d i j)] :
    IsIso (K.d i j) := by
  have : IsIso (e.hom.f i) := inferInstanceAs (IsIso ((HomologicalComplex.eval _ _ i).map e.hom))
  have : IsIso (e.inv.f j) := inferInstanceAs (IsIso ((HomologicalComplex.eval _ _ j).map e.inv))
  rw [d_eq_of_iso e]
  infer_instance

/-- The singular chains of a point in low degrees: the boundary `S_1(pt) → S_0(pt)` is zero and
the boundary `S_2(pt) → S_1(pt)` is an isomorphism. -/
theorem singularChainComplex_point_d (R : Type u) [CommRing R] :
    ((TopCat.singularChainComplex R).obj pt).d 1 0 = 0 ∧
      IsIso (((TopCat.singularChainComplex R).obj pt).d 2 1) := by
  let e := singularChainComplexFunctorIsoOfTotallyDisconnectedSpace (ModuleCat.{u} R)
    (ModuleCat.of R R) pt
  have h10 : (ChainComplex.alternatingConst.obj (∐ fun _ : pt => ModuleCat.of R R)).d 1 0 =
      0 := by
    simp [ChainComplex.alternatingConst, HomologicalComplex.alternatingConst]
    rfl
  have h21 : IsIso ((ChainComplex.alternatingConst.obj
      (∐ fun _ : pt => ModuleCat.of R R)).d 2 1) := by
    have : (ChainComplex.alternatingConst.obj (∐ fun _ : pt => ModuleCat.of R R)).d 2 1 =
        𝟙 (∐ fun _ : pt => ModuleCat.of R R) := by
      simp [ChainComplex.alternatingConst, HomologicalComplex.alternatingConst]
    rw [this]
    exact IsIso.id _
  exact ⟨by rw [d_eq_of_iso e, h10]; simp, isIso_d_of_iso e 2 1⟩

/-- Values of the coboundary for the pair `(pt, ∅)`: `δ : S^0 → S^1` is zero and
`δ : S^1 → S^2` is an isomorphism, so the cohomology of the complex is `M` in degree `0` and
vanishes in degree `1`. Fails for a complex with zero coboundaries, and for one whose coboundary
is not the transpose of the boundary of `S_*(pt, ∅; R)`.
Catalogue: ht-def-relative-singular-cochain-complex. -/
theorem relativeSingularCochainComplex_point_d (R : Type u) [CommRing R] (M : ModuleCat.{u} R) :
    (TopPair.singularCochainComplex R M (TopPair.ofTopCat pt)).d 0 1 = 0 ∧
      IsIso ((TopPair.singularCochainComplex R M (TopPair.ofTopCat pt)).d 1 2) := by
  obtain ⟨c⟩ := relativeSingularCochainComplex_empty R M pt
  have h01 : (TopCat.singularCochainComplex R M pt).d 0 1 = 0 := by
    show ((linearYoneda R (ModuleCat.{u} R)).obj M).map
      (((TopCat.singularChainComplex R).obj pt).d 1 0).op = 0
    rw [(singularChainComplex_point_d R).1, op_zero, Functor.map_zero]
  have h12 : IsIso ((TopCat.singularCochainComplex R M pt).d 1 2) := by
    show IsIso (((linearYoneda R (ModuleCat.{u} R)).obj M).map
      (((TopCat.singularChainComplex R).obj pt).d 2 1).op)
    have := (singularChainComplex_point_d R).2
    infer_instance
  exact ⟨by rw [d_eq_of_iso c, h01]; simp, isIso_d_of_iso c 1 2⟩

/-- Characterisation, for every pair `(X, A)` and every degree `q`: the relative cochains
`S^q(X, A; M)` are the cochains of `X` that vanish on the chains of `A`. Composition with the
projection `S_q(X; R) → S_q(X, A; R)` is injective on relative cochains, and a cochain `ψ` of `X`
comes from a relative cochain exactly when `ψ` vanishes on the image of `S_q(A; R)`.
Fails if the relative cochains are the cochains of `X`, those of `A`, or the quotient
`S^q(X; M) / S^q(A; M)`.
Catalogue: ht-def-relative-singular-cochain-complex. -/
theorem relativeSingularCochainComplex_comp_π (R : Type u) [CommRing R] (M : ModuleCat.{u} R)
    (P : TopPair.{u}) (q : ℕ) :
    Function.Injective (fun φ : (TopPair.singularChainComplex R P).X q ⟶ M =>
        (cokernel.π ((TopCat.singularChainComplex R).map P.map)).f q ≫ φ) ∧
      ∀ ψ : ((TopCat.singularChainComplex R).obj P.fst).X q ⟶ M,
        (∃ φ : (TopPair.singularChainComplex R P).X q ⟶ M,
          (cokernel.π ((TopCat.singularChainComplex R).map P.map)).f q ≫ φ = ψ) ↔
        ((TopCat.singularChainComplex R).map P.map).f q ≫ ψ = 0 := by
  have hc := CokernelCofork.mapIsColimit _
    (cokernelIsCokernel ((TopCat.singularChainComplex R).map P.map))
    (HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.down ℕ) q)
  have hepi : Epi ((cokernel.π ((TopCat.singularChainComplex R).map P.map)).f q) :=
    epi_of_isColimit_cofork hc
  refine ⟨fun φ φ' h => (cancel_epi _).1 h, fun ψ => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨φ, rfl⟩
    rw [← Category.assoc, ← HomologicalComplex.comp_f, cokernel.condition]
    simp
  · exact ⟨hc.desc (CokernelCofork.ofπ ψ h),
      hc.fac (CokernelCofork.ofπ ψ h) WalkingParallelPair.one⟩

/-- The summand of a singular simplex `σ` of `X` in the singular chains `S_q(X; R)`: the map
`R → S_q(X; R)` sending `1` to `σ`. -/
noncomputable def simplexι (R : Type u) [CommRing R] (X : TopCat.{u}) {q : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋q⦌) :
    ModuleCat.of R R ⟶ ((TopCat.singularChainComplex R).obj X).X q :=
  (TopCat.toSSet.obj X).ιChainComplex σ

/-- A continuous map sends the summand of `τ` to the summand of its composite with the map. -/
theorem simplexι_map (R : Type u) [CommRing R] {A X : TopCat.{u}} (f : A ⟶ X) {q : ℕ}
    (τ : (TopCat.toSSet.obj A) _⦋q⦌) :
    simplexι R A τ ≫ ((TopCat.singularChainComplex R).map f).f q =
      simplexι R X ((TopCat.toSSet.map f).app _ τ) :=
  SSet.ι_chainComplexMap_f (f := TopCat.toSSet.map f) (R := ModuleCat.of R R) (x := τ)

/-- Maps out of the singular chains agree when they agree on every singular simplex. -/
theorem simplexι_hom_ext (R : Type u) [CommRing R] {X : TopCat.{u}} {q : ℕ}
    {T : ModuleCat.{u} R} {f g : ((TopCat.singularChainComplex R).obj X).X q ⟶ T}
    (h : ∀ σ, simplexι R X σ ≫ f = simplexι R X σ ≫ g) : f = g :=
  SSet.chainComplex_hom_ext h

/-- A map out of the singular chains may be prescribed on the singular simplices. -/
theorem exists_simplexι_comp (R : Type u) [CommRing R] (X : TopCat.{u}) (q : ℕ)
    (T : ModuleCat.{u} R) (k : (TopCat.toSSet.obj X) _⦋q⦌ → (ModuleCat.of R R ⟶ T)) :
    ∃ ψ : ((TopCat.singularChainComplex R).obj X).X q ⟶ T, ∀ σ, simplexι R X σ ≫ ψ = k σ :=
  ⟨Cofan.IsColimit.desc
      ((TopCat.toSSet.obj X).isColimitChainComplexXCofan (ModuleCat.of R R) q) k,
    fun σ => Cofan.IsColimit.fac _ _ σ⟩

/-- For a pair `(X, A)` and a singular simplex `σ₀` of `X` that is not a simplex of `A`, a
relative cochain may take any prescribed value on the class of `σ₀`.
Catalogue: ht-def-relative-singular-cochain-complex. -/
theorem exists_relativeSingularCochain_apply (R : Type u) [CommRing R] (M : ModuleCat.{u} R)
    (P : TopPair.{u}) (q : ℕ) (σ₀ : (TopCat.toSSet.obj P.fst) _⦋q⦌)
    (hσ₀ : ∀ τ : (TopCat.toSSet.obj P.snd) _⦋q⦌, (TopCat.toSSet.map P.map).app _ τ ≠ σ₀)
    (g : ModuleCat.of R R ⟶ M) :
    ∃ φ : (TopPair.singularChainComplex R P).X q ⟶ M,
      simplexι R P.fst σ₀ ≫
        (cokernel.π ((TopCat.singularChainComplex R).map P.map)).f q ≫ φ = g := by
  classical
  obtain ⟨ψ, hψ⟩ := exists_simplexι_comp R P.fst q M fun σ => if σ = σ₀ then g else 0
  have h0 : ((TopCat.singularChainComplex R).map P.map).f q ≫ ψ = 0 := by
    refine simplexι_hom_ext R fun τ => ?_
    rw [← Category.assoc, simplexι_map, hψ, if_neg (hσ₀ τ), comp_zero]
  obtain ⟨φ, hφ⟩ := ((relativeSingularCochainComplex_comp_π R M P q).2 ψ).2 h0
  exact ⟨φ, by rw [hφ, hψ, if_pos rfl]⟩

/-- A pair that is neither `(X, ∅)` nor `(X, X)`: if the subspace `A` misses a point of `X` and
`M ≠ 0`, then `S^q(X, A; M) ≠ 0` in every degree `q`, whether or not `A` is empty. Fails if the
relative cochains vanish as soon as `A` is nonempty.
Catalogue: ht-def-relative-singular-cochain-complex. -/
theorem not_isZero_relativeSingularCochainComplex_of_notMem (R : Type u) [CommRing R]
    (M : ModuleCat.{u} R) (hM : ¬ IsZero M) (X : TopCat.{u}) (A : Set X) (x : X) (hx : x ∉ A)
    (q : ℕ) :
    ¬ IsZero ((TopPair.singularCochainComplex R M (TopPair.ofSubset A)).X q) := by
  intro hz
  obtain ⟨m, hm⟩ : ∃ m : M, m ≠ 0 := by
    by_contra h
    push Not at h
    exact hM (@ModuleCat.isZero_of_subsingleton _ _ M ⟨fun a b => (h a).trans (h b).symm⟩)
  obtain ⟨φ, hφ⟩ := exists_relativeSingularCochain_apply R M (TopPair.ofSubset A) q
    ((X.toSSetObjEquiv _).symm (ContinuousMap.const _ x))
    (fun τ h => hx (by
      have h1 : ((((TopCat.of ↥A).toSSetObjEquiv _ τ) (stdSimplex.vertex 0)) : X) = x := by
        have h2 := congrArg (fun s => X.toSSetObjEquiv _ s (stdSimplex.vertex 0)) h
        simp only [Equiv.apply_symm_apply, ContinuousMap.const_apply] at h2
        exact h2
      exact h1 ▸ (((TopCat.of ↥A).toSSetObjEquiv _ τ) (stdSimplex.vertex 0)).2))
    (ModuleCat.ofHom (LinearMap.toSpanSingleton R M m))
  have hs := ModuleCat.subsingleton_of_isZero hz
  have h0 : φ = 0 := @Subsingleton.elim _ hs φ 0
  rw [h0, comp_zero, comp_zero] at hφ
  exact hm (by simpa using (congrArg (fun g => g.hom (1 : R)) hφ).symm)

end RelativeCochains

section DeRham

open ContinuousAlternatingMap

/-- The `0`-form `x ↦ x` on `ℝ`. -/
noncomputable def idForm : ℝ → ℝ [⋀^Fin 0]→L[ℝ] ℝ := fun x ↦ constOfIsEmpty ℝ ℝ (Fin 0) (id x)

/-- The constant `0`-form `1` on `ℝ`. -/
noncomputable def oneForm : ℝ → ℝ [⋀^Fin 0]→L[ℝ] ℝ := fun _ ↦ constOfIsEmpty ℝ ℝ (Fin 0) 1

/-- On the manifold `ℝ` (model `𝓘(ℝ, ℝ)`, chart the identity) the chart expression of a
`0`-form is the form itself. -/
theorem formInChartFin_real (σ : ℝ → ℝ [⋀^Fin 0]→L[ℝ] ℝ) (x : ℝ) :
    LieGroup.formInChartFin 𝓘(ℝ, ℝ) σ x = σ := by
  funext y
  have hy : (extChartAt 𝓘(ℝ, ℝ) x).symm y = y := by
    rw [extChartAt_model_space_eq_id]
    rfl
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  show σ ((extChartAt 𝓘(ℝ, ℝ) x).symm y) _ = σ y v
  rw [hy]
  exact congrArg (σ y) (Subsingleton.elim _ _)

/-- On the manifold `ℝ`, `d` of a `0`-form is Mathlib's `extDeriv`. -/
theorem extDerivForm_real (σ : ℝ → ℝ [⋀^Fin 0]→L[ℝ] ℝ) (x : ℝ) :
    LieGroup.extDerivForm 𝓘(ℝ, ℝ) σ x = extDeriv σ x := by
  rw [LieGroup.extDerivForm, formInChartFin_real, extChartAt_model_space_eq_id,
    modelWithCornersSelf_coe, Set.range_id, extDerivWithin_univ]
  rfl

/-- A `C^∞` `0`-form on `ℝ` is a smooth form on the manifold `ℝ`. -/
theorem mem_smoothForms_real {σ : ℝ → ℝ [⋀^Fin 0]→L[ℝ] ℝ} (h : ContDiff ℝ ∞ σ) :
    σ ∈ DeRham.smoothForms 𝓘(ℝ, ℝ) ℝ 0 := fun x ↦ by
  rw [formInChartFin_real]
  exact h.contDiffOn

/-- Example: the `0`-form `x ↦ x` is a smooth form on the manifold `ℝ`, though it is neither
closed nor of compact support. Fails if `Ω^0(ℝ)` is cut down to the closed forms, to the forms of
compact support or to `0`.
Catalogue: ht-def-de-rham-cohomology. -/
theorem idForm_mem_smoothForms : idForm ∈ DeRham.smoothForms 𝓘(ℝ, ℝ) ℝ 0 :=
  mem_smoothForms_real (constOfIsEmptyLIE ℝ ℝ ℝ (Fin 0)).contDiff

/-- Value on the manifold `ℝ` in degree `0`: `Ω^0(ℝ)` is `C^∞(ℝ)`, a function `f` giving a smooth
`0`-form exactly when it is `C^∞`.
Catalogue: ht-def-de-rham-cohomology. -/
theorem mem_smoothForms_real_iff (f : ℝ → ℝ) :
    (fun x ↦ constOfIsEmpty ℝ ℝ (Fin 0) (f x)) ∈ DeRham.smoothForms 𝓘(ℝ, ℝ) ℝ 0 ↔
      ContDiff ℝ ∞ f := by
  refine ⟨fun h ↦ ?_, fun h ↦ mem_smoothForms_real
    ((constOfIsEmptyLIE ℝ ℝ ℝ (Fin 0)).contDiff.comp h)⟩
  have h0 := h 0
  rw [formInChartFin_real, extChartAt_model_space_eq_id, PartialEquiv.refl_target,
    contDiffOn_univ] at h0
  have hf : f = (constOfIsEmptyLIE ℝ ℝ ℝ (Fin 0)).symm ∘
      fun x ↦ constOfIsEmpty ℝ ℝ (Fin 0) (f x) :=
    funext fun x ↦ ((constOfIsEmptyLIE ℝ ℝ ℝ (Fin 0)).symm_apply_apply (f x)).symm
  rw [hf]
  exact (constOfIsEmptyLIE ℝ ℝ ℝ (Fin 0)).symm.contDiff.comp h0

/-- Non-example: the continuous `0`-form `x ↦ |x|` on the manifold `ℝ` is not a smooth form.
Fails if smoothness is dropped, or weakened to continuity.
Catalogue: ht-def-de-rham-cohomology. -/
theorem abs_notMem_smoothForms :
    (fun x : ℝ ↦ constOfIsEmpty ℝ ℝ (Fin 0) |x|) ∉ DeRham.smoothForms 𝓘(ℝ, ℝ) ℝ 0 := fun h ↦
  not_differentiableAt_abs_zero
    ((((mem_smoothForms_real_iff _).1 h).differentiable (by simp)) 0)

/-- Chart independence, on every manifold: a form is a member of `DeRham.smoothForms` exactly
when, at each point `x`, its expression in the chart at `x` is `C^∞` at the image of `x` alone.
So smoothness at a point may be tested in the one chart chosen at that point, although the
definition asks for it in every chart that covers the point: the two differ by the pullback along
a transition map, whose derivative need not be the identity. Fails if the chart expression does
not transport the form by the derivative of the inverse chart.
Catalogue: ht-def-de-rham-cohomology. -/
theorem mem_smoothForms_iff_contDiffWithinAt {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H']
    (I' : ModelWithCorners ℝ E' H') (M : Type*) [TopologicalSpace M] [ChartedSpace H' M]
    [IsManifold I' ∞ M] {q : ℕ} (σ : M → E' [⋀^Fin q]→L[ℝ] ℝ) :
    σ ∈ DeRham.smoothForms I' M q ↔ ∀ x : M, ContDiffWithinAt ℝ ∞
      (LieGroup.formInChartFin I' σ x) (Set.range I') (extChartAt I' x x) := by
  refine ⟨fun h x ↦ ((h x).contDiffWithinAt (mem_extChartAt_target x)).mono_of_mem_nhdsWithin
    (extChartAt_target_mem_nhdsWithin x), fun h x y hy ↦ ?_⟩
  set z := (extChartAt I' x).symm y with hzdef
  have hzx : z ∈ (extChartAt I' x).source := (extChartAt I' x).map_target hy
  have hyz : extChartAt I' x z = y := (extChartAt I' x).right_inv hy
  have hsrc : y ∈ ((extChartAt I' x).symm.trans (extChartAt I' z)).source :=
    ⟨hy, mem_extChartAt_source z⟩
  have hτ : ContDiffWithinAt ℝ ∞ (extChartAt I' z ∘ (extChartAt I' x).symm) (Set.range I') y :=
    contDiffWithinAt_ext_coord_change z x hsrc
  have hmaps : Set.MapsTo (extChartAt I' z ∘ (extChartAt I' x).symm) (Set.range I')
      (Set.range I') := fun _ _ ↦ by
    simp only [Function.comp_apply, extChartAt_coe, Set.mem_range_self]
  have hnhds :
      (extChartAt I' x).symm ⁻¹' (extChartAt I' z).source ∈ nhdsWithin y (Set.range I') := by
    have := extChartAt_preimage_mem_nhdsWithin' (I := I') (s := Set.univ) hzx
      (nhdsWithin_le_nhds (extChartAt_source_mem_nhds (I := I') z))
    rwa [Set.preimage_univ, Set.univ_inter, hyz] at this
  have hev : LieGroup.formInChartFin I' σ x =ᶠ[nhdsWithin y (Set.range I')] fun y' ↦
      ContinuousAlternatingMap.compContinuousLinearMap
        (LieGroup.formInChartFin I' σ z ((extChartAt I' z ∘ (extChartAt I' x).symm) y'))
        (fderivWithin ℝ (extChartAt I' z ∘ (extChartAt I' x).symm) (Set.range I') y') := by
    filter_upwards [extChartAt_target_mem_nhdsWithin_of_mem hy, hnhds] with y' h1 h2
    exact DeRham.formInChartFin_eq_pullback σ h1 h2
  have hyr : y ∈ Set.range I' := extChartAt_target_subset_range x hy
  have h1 : ContDiffWithinAt ℝ ∞ (fun y' ↦ LieGroup.formInChartFin I' σ z
      ((extChartAt I' z ∘ (extChartAt I' x).symm) y')) (Set.range I') y := by
    have hz := h z
    have hzz : (extChartAt I' z ∘ (extChartAt I' x).symm) y = extChartAt I' z z := rfl
    rw [← hzz] at hz
    exact hz.comp y hτ hmaps
  have h2 : ContDiffWithinAt ℝ ∞
      (fderivWithin ℝ (extChartAt I' z ∘ (extChartAt I' x).symm) (Set.range I'))
      (Set.range I') y :=
    hτ.fderivWithin_right I'.uniqueDiffOn (by simp) hyr
  have h3 := Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffWithinAt
    (h1.prodMk h2)
  exact ((h3.congr_of_eventuallyEq hev
    (DeRham.formInChartFin_eq_pullback σ hy (mem_extChartAt_source z))).mono
      (extChartAt_target_subset_range x))

/-- Degenerate case, the empty manifold: `H^q_{DR}(∅) = 0` in every degree, for every model.
Catalogue: ht-def-de-rham-cohomology. -/
theorem subsingleton_deRhamCohomology_of_isEmpty {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H']
    (I' : ModelWithCorners ℝ E' H') (M : Type*) [TopologicalSpace M] [ChartedSpace H' M]
    [IsManifold I' ∞ M] [IsEmpty M] (q : ℕ) : Subsingleton (DeRham.cohomology I' M q) :=
  inferInstance

/-- Non-instance: the smooth `0`-form `x ↦ x` on the manifold `ℝ` is not closed (`dx ≠ 0`).
Fails if every smooth form is counted as closed.
Catalogue: ht-def-de-rham-cohomology. -/
theorem idForm_smooth_not_closed :
    idForm ∈ DeRham.smoothForms 𝓘(ℝ, ℝ) ℝ 0 ∧ idForm ∉ DeRham.closedForms 𝓘(ℝ, ℝ) ℝ 0 := by
  refine ⟨mem_smoothForms_real (constOfIsEmptyLIE ℝ ℝ ℝ (Fin 0)).contDiff, fun hc ↦ ?_⟩
  obtain ⟨g, hg, hgf⟩ := Submodule.mem_map.1 hc
  have h0 : LieGroup.extDerivForm 𝓘(ℝ, ℝ) ((DeRham.smoothForms 𝓘(ℝ, ℝ) ℝ 0).subtype g) 0 = 0 :=
    congrFun (LinearMap.mem_ker.1 hg) 0
  rw [hgf, extDerivForm_real] at h0
  change extDeriv (fun x : ℝ ↦ constOfIsEmpty ℝ ℝ (Fin 0) (id x)) 0 = 0 at h0
  rw [extDeriv_constOfIsEmpty, fderiv_id] at h0
  have h1 := DFunLike.congr_fun h0 (fun _ ↦ (1 : ℝ))
  simp only [ofSubsingleton_apply_apply, ContinuousLinearMap.id_apply, coe_zero, Pi.zero_apply,
    one_ne_zero] at h1

/-- In degree `0`: `H^0_{DR}(ℝ) ≠ 0` for the manifold `ℝ`, the constant form
`1` being closed and not exact. Fails if every `0`-form is counted as exact, or if closedness is
not tested by `d`.
Catalogue: ht-def-de-rham-cohomology. -/
theorem nontrivial_deRhamCohomology_real_zero :
    Nontrivial (DeRham.cohomology 𝓘(ℝ, ℝ) ℝ 0) := by
  have hc : oneForm ∈ DeRham.closedForms 𝓘(ℝ, ℝ) ℝ 0 := by
    refine Submodule.mem_map.2 ⟨⟨oneForm, mem_smoothForms_real contDiff_const⟩,
      LinearMap.mem_ker.2 (funext fun x ↦ ?_), rfl⟩
    show LieGroup.extDerivForm 𝓘(ℝ, ℝ) oneForm x = 0
    rw [extDerivForm_real]
    show extDeriv (fun _ : ℝ ↦ constOfIsEmpty ℝ ℝ (Fin 0) (1 : ℝ)) x = 0
    rw [extDeriv_constOfIsEmpty]
    ext
    simp only [fderiv_fun_const, Pi.zero_apply, ofSubsingleton_apply_apply, zero_apply, coe_zero]
  refine nontrivial_of_ne ⟨_, Submodule.mem_map_of_mem hc⟩ 0 fun h ↦ ?_
  have h' : (DeRham.exactForms 𝓘(ℝ, ℝ) ℝ 0).mkQ oneForm = 0 := congrArg Subtype.val h
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h'
  have h2 := congrArg (fun a ↦ a 0 (Fin.elim0 : Fin 0 → ℝ)) ((Submodule.mem_bot ℝ).1 h')
  simp only [oneForm, constOfIsEmpty_apply, Pi.zero_apply, coe_zero, one_ne_zero] at h2

/-- `d ∘ d = 0` on the smooth forms of a smooth manifold, for the chartwise `d`. -/
theorem extDerivForm_extDerivForm {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] {q : ℕ}
    {σ : M → E' [⋀^Fin q]→L[ℝ] ℝ} (hσ : LieGroup.IsSmoothForm I' σ) :
    LieGroup.extDerivForm I' (LieGroup.extDerivForm I' σ) = 0 := by
  funext x
  have hx : extChartAt I' x x ∈ (extChartAt I' x).target := mem_extChartAt_target x
  have hr : extChartAt I' x x ∈ Set.range I' := extChartAt_target_subset_range x hx
  have hev : LieGroup.formInChartFin I' (LieGroup.extDerivForm I' σ) x
      =ᶠ[nhdsWithin (extChartAt I' x x) (Set.range I')]
      extDerivWithin (LieGroup.formInChartFin I' σ x) (Set.range I') := by
    filter_upwards [extChartAt_target_mem_nhdsWithin x] with y hy
    exact DeRham.formInChartFin_extDerivForm hσ hy
  rw [Pi.zero_apply, LieGroup.extDerivForm,
    hev.extDerivWithin_eq (DeRham.formInChartFin_extDerivForm hσ hx)]
  exact extDerivWithin_extDerivWithin_apply
    (((hσ x).contDiffWithinAt hx).mono_of_mem_nhdsWithin (extChartAt_target_mem_nhdsWithin x))
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out) I'.uniqueDiffOn
    (I'.range_subset_closure_interior hr) hr

/-- Agreement with the auxiliary map: `d` has the values of `DeRham.extDerivOn`, the chartwise
exterior derivative into all families; only its codomain is the smooth `(q + 1)`-forms.
Catalogue: ht-def-de-rham-cohomology. -/
theorem exteriorDerivative_coe {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
    (M : Type*) [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] (q : ℕ)
    (σ : DeRham.smoothForms I' M q) :
    (DeRham.exteriorDerivative I' M q σ : M → E' [⋀^Fin (q + 1)]→L[ℝ] ℝ) =
      DeRham.extDerivOn I' M q σ :=
  rfl

/-- Value with its sign and scale: on the manifold `ℝ` the chartwise `d` sends the `0`-form
`x ↦ x` to `dx`, the `1`-form with `dx_x(v) = v`. Fails for `-d`, for `2 d` and for the zero map.
Catalogue: ht-def-de-rham-cohomology. -/
theorem extDerivOn_idForm_apply (h : idForm ∈ DeRham.smoothForms 𝓘(ℝ, ℝ) ℝ 0) (x : ℝ)
    (v : Fin 1 → ℝ) : DeRham.extDerivOn 𝓘(ℝ, ℝ) ℝ 0 ⟨idForm, h⟩ x v = v 0 := by
  show LieGroup.extDerivForm 𝓘(ℝ, ℝ) idForm x v = v 0
  rw [extDerivForm_real]
  change extDeriv (fun x : ℝ ↦ constOfIsEmpty ℝ ℝ (Fin 0) (id x)) x v = v 0
  rw [extDeriv_constOfIsEmpty, fderiv_id]
  simp only [ofSubsingleton_apply_apply, ContinuousLinearMap.id_apply]

/-- The same value for the restricted map: `d(x ↦ x) = dx` in `Ω^1(ℝ)`, with `dx_x(v) = v`.
Catalogue: ht-def-de-rham-cohomology. -/
theorem exteriorDerivative_idForm_apply (h : idForm ∈ DeRham.smoothForms 𝓘(ℝ, ℝ) ℝ 0) (x : ℝ)
    (v : Fin 1 → ℝ) :
    (DeRham.exteriorDerivative 𝓘(ℝ, ℝ) ℝ 0 ⟨idForm, h⟩ : ℝ → ℝ [⋀^Fin 1]→L[ℝ] ℝ) x v = v 0 :=
  extDerivOn_idForm_apply h x v

/-- Non-degeneracy: on the manifold `ℝ` there is a smooth `0`-form whose exterior derivative is
not `0` (`d(x ↦ x) = dx`). Fails for the zero map.
Catalogue: ht-def-de-rham-cohomology. -/
theorem exteriorDerivative_real_ne_zero :
    ∃ σ : DeRham.smoothForms 𝓘(ℝ, ℝ) ℝ 0, DeRham.exteriorDerivative 𝓘(ℝ, ℝ) ℝ 0 σ ≠ 0 := by
  refine ⟨⟨idForm, idForm_smooth_not_closed.1⟩, fun h ↦ idForm_smooth_not_closed.2 ?_⟩
  exact Submodule.mem_map.2 ⟨⟨idForm, idForm_smooth_not_closed.1⟩,
    LinearMap.mem_ker.2 (congrArg Subtype.val h), rfl⟩

/-- The printed clause: `d` maps `Ω^q(M)` to `Ω^{q+1}(M)`, so it can be applied twice, and
`d ∘ d = 0`: `(Ω^*(M), d)` is a cochain complex. Not typable for a `d` into all families.
Catalogue: ht-def-de-rham-cohomology. -/
theorem exteriorDerivative_exteriorDerivative {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H']
    (I' : ModelWithCorners ℝ E' H') (M : Type*) [TopologicalSpace M] [ChartedSpace H' M]
    [IsManifold I' ∞ M] (q : ℕ) (σ : DeRham.smoothForms I' M q) :
    DeRham.exteriorDerivative I' M (q + 1) (DeRham.exteriorDerivative I' M q σ) = 0 :=
  Subtype.ext (extDerivForm_extDerivForm I' σ.2)

/-- The probe at a built object: on the manifold `ℝ` there is a smooth `0`-form `σ` with
`dσ ≠ 0` and `d(dσ) = 0` in `Ω^2(ℝ)`. Fails for the zero map, and is not typable for a `d` into
all families.
Catalogue: ht-def-de-rham-cohomology. -/
theorem exists_exteriorDerivative_ne_zero_and_twice_eq_zero_real :
    ∃ σ : DeRham.smoothForms 𝓘(ℝ, ℝ) ℝ 0, DeRham.exteriorDerivative 𝓘(ℝ, ℝ) ℝ 0 σ ≠ 0 ∧
      DeRham.exteriorDerivative 𝓘(ℝ, ℝ) ℝ 1 (DeRham.exteriorDerivative 𝓘(ℝ, ℝ) ℝ 0 σ) = 0 := by
  obtain ⟨σ, hσ⟩ := exteriorDerivative_real_ne_zero
  exact ⟨σ, hσ, exteriorDerivative_exteriorDerivative 𝓘(ℝ, ℝ) ℝ 0 σ⟩

/-- Non-degeneracy of the exact forms in degree `1`: on the manifold `ℝ` the exact `1`-forms are
not `0`, since `dx = d(x ↦ x)` is exact and not `0`. Pins the degree `q + 1` branch of
`DeRham.exactForms` to the range of `d`; fails if that branch is `⊥`.
Catalogue: ht-def-de-rham-cohomology. -/
theorem exactForms_one_ne_bot_real : DeRham.exactForms 𝓘(ℝ, ℝ) ℝ 1 ≠ ⊥ := by
  intro h
  obtain ⟨σ, hσ⟩ := exteriorDerivative_real_ne_zero
  have hm : DeRham.extDerivOn 𝓘(ℝ, ℝ) ℝ 0 σ ∈ DeRham.exactForms 𝓘(ℝ, ℝ) ℝ 1 :=
    LinearMap.mem_range_self _ σ
  rw [h, Submodule.mem_bot] at hm
  exact hσ (Subtype.ext hm)

/-- On the manifold `ℝ` the chart expression of a form of any degree is the form itself. -/
theorem formInChartFin_real_degree {k : ℕ} (σ : ℝ → ℝ [⋀^Fin k]→L[ℝ] ℝ) (x : ℝ) :
    LieGroup.formInChartFin 𝓘(ℝ, ℝ) σ x = σ := by
  funext y
  have hy : (extChartAt 𝓘(ℝ, ℝ) x).symm y = y := by
    rw [extChartAt_model_space_eq_id]
    rfl
  have hd : (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (extChartAt 𝓘(ℝ, ℝ) x).symm (Set.range 𝓘(ℝ, ℝ)) y :
      ℝ →L[ℝ] ℝ) = ContinuousLinearMap.id ℝ ℝ := by
    rw [extChartAt_model_space_eq_id, modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ]
    exact mfderiv_id
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  show σ ((extChartAt 𝓘(ℝ, ℝ) x).symm y) _ = σ y v
  rw [hy, hd]
  rfl

/-- In every degree the smooth forms on the manifold `ℝ` are the `C^∞` families. -/
theorem mem_smoothForms_real_degree_iff {k : ℕ} {σ : ℝ → ℝ [⋀^Fin k]→L[ℝ] ℝ} :
    σ ∈ DeRham.smoothForms 𝓘(ℝ, ℝ) ℝ k ↔ ContDiff ℝ ∞ σ := by
  refine ⟨fun h ↦ ?_, fun h x ↦ ?_⟩
  · have h0 := h 0
    rwa [formInChartFin_real_degree, extChartAt_model_space_eq_id, PartialEquiv.refl_target,
      contDiffOn_univ] at h0
  · rw [formInChartFin_real_degree]
    exact h.contDiffOn

/-- A family is a closed form exactly when it is a smooth form with `dσ = 0`. -/
theorem mem_closedForms_iff {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] {q : ℕ}
    {σ : M → E' [⋀^Fin q]→L[ℝ] ℝ} :
    σ ∈ DeRham.closedForms I' M q ↔
      σ ∈ DeRham.smoothForms I' M q ∧ LieGroup.extDerivForm I' σ = 0 := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g.2, LinearMap.mem_ker.1 hg⟩
  · rintro ⟨h, hd⟩
    exact ⟨⟨σ, h⟩, LinearMap.mem_ker.2 hd, rfl⟩

/-- Property (`d ∘ d = 0`): on every smooth manifold, in every degree, the exact forms are
closed, so that the quotient of the closed by the exact forms makes sense.
Catalogue: ht-def-de-rham-cohomology. -/
theorem exactForms_le_closedForms {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
    (M : Type*) [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] (q : ℕ) :
    DeRham.exactForms I' M q ≤ DeRham.closedForms I' M q := by
  cases q with
  | zero => exact bot_le
  | succ q =>
    rintro _ ⟨σ, rfl⟩
    exact mem_closedForms_iff.2 ⟨DeRham.extDerivForm_mem_smoothForms I' M σ,
      extDerivForm_extDerivForm I' (DeRham.isSmoothForm_of_mem_smoothForms σ.2)⟩

/-- Value on the manifold `ℝ` in degree `0`: the closed `0`-forms are the constant functions.
Fails if every smooth form is counted as closed, or only `0`.
Catalogue: ht-def-de-rham-cohomology. -/
theorem mem_closedForms_real_zero_iff (f : ℝ → ℝ) :
    (fun x ↦ constOfIsEmpty ℝ ℝ (Fin 0) (f x)) ∈ DeRham.closedForms 𝓘(ℝ, ℝ) ℝ 0 ↔
      ∃ c : ℝ, f = fun _ ↦ c := by
  rw [mem_closedForms_iff]
  constructor
  · rintro ⟨hs, hd⟩
    have hf : Differentiable ℝ f := ((mem_smoothForms_real_iff f).1 hs).differentiable (by simp)
    refine ⟨f 0, funext fun x ↦ is_const_of_fderiv_eq_zero hf (fun y ↦ ?_) x 0⟩
    have h1 := congrFun hd y
    rw [extDerivForm_real, extDeriv_constOfIsEmpty] at h1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have h2 := DFunLike.congr_fun h1 (fun _ ↦ v)
    simpa only [ofSubsingleton_apply_apply, Pi.zero_apply, coe_zero,
      _root_.zero_apply] using h2
  · rintro ⟨c, rfl⟩
    refine ⟨(mem_smoothForms_real_iff _).2 contDiff_const, funext fun x ↦ ?_⟩
    rw [extDerivForm_real, extDeriv_constOfIsEmpty]
    ext
    simp only [fderiv_fun_const, Pi.zero_apply, ofSubsingleton_apply_apply, zero_apply, coe_zero]

/-- Example: the constant `0`-form `1` on the manifold `ℝ` is closed.
Catalogue: ht-def-de-rham-cohomology. -/
theorem oneForm_mem_closedForms : oneForm ∈ DeRham.closedForms 𝓘(ℝ, ℝ) ℝ 0 :=
  (mem_closedForms_real_zero_iff fun _ ↦ 1).2 ⟨1, rfl⟩

/-- Non-example: the constant `0`-form `1` on the manifold `ℝ` is not exact, only `0` being
exact in degree `0` (`Ω^{-1} = 0`). Fails if the degree `0` branch of the exact forms is not `0`.
Catalogue: ht-def-de-rham-cohomology. -/
theorem oneForm_notMem_exactForms : oneForm ∉ DeRham.exactForms 𝓘(ℝ, ℝ) ℝ 0 := fun h ↦ by
  have h2 := congrArg (fun a ↦ a 0 (Fin.elim0 : Fin 0 → ℝ)) ((Submodule.mem_bot ℝ).1 h)
  simp only [oneForm, constOfIsEmpty_apply, Pi.zero_apply, coe_zero, one_ne_zero] at h2

/-- Helper (antiderivative): every `C^∞` `1`-form on `ℝ` is `d` of a `C^∞` function. -/
theorem exists_contDiff_extDeriv_eq_real {η : ℝ → ℝ [⋀^Fin 1]→L[ℝ] ℝ} (hη : ContDiff ℝ ∞ η) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ extDeriv (fun x ↦ constOfIsEmpty ℝ ℝ (Fin 0) (F x)) = η := by
  have hf : ContDiff ℝ ∞ fun x ↦ η x fun _ ↦ (1 : ℝ) :=
    (ContinuousAlternatingMap.apply ℝ ℝ ℝ fun _ : Fin 1 ↦ (1 : ℝ)).contDiff.comp hη
  have hd : ∀ x : ℝ, HasDerivAt (fun u ↦ ∫ t in (0 : ℝ)..u, η t fun _ ↦ (1 : ℝ))
      (η x fun _ ↦ (1 : ℝ)) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable _ _)
      hf.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuous.continuousAt
  refine ⟨fun u ↦ ∫ t in (0 : ℝ)..u, η t fun _ ↦ (1 : ℝ), ?_, funext fun x ↦ ?_⟩
  · rw [contDiff_infty_iff_deriv]
    refine ⟨fun x ↦ (hd x).differentiableAt, ?_⟩
    rwa [show deriv (fun u ↦ ∫ t in (0 : ℝ)..u, η t fun _ ↦ (1 : ℝ)) =
      fun x ↦ η x fun _ ↦ (1 : ℝ) from funext fun x ↦ (hd x).deriv]
  · rw [extDeriv_constOfIsEmpty, (hd x).hasFDerivAt.fderiv]
    refine ContinuousAlternatingMap.ext fun v ↦ ?_
    have hv : v = fun i ↦ v i • (1 : ℝ) := funext fun i ↦ (mul_one (v i)).symm
    have h1 := (η x).toContinuousMultilinearMap.map_smul_univ v fun _ ↦ (1 : ℝ)
    rw [← hv, Fin.prod_univ_one] at h1
    rw [ofSubsingleton_apply_apply, ContinuousLinearMap.toSpanSingleton_apply]
    exact h1.symm

/-- Value on the manifold `ℝ` in degree `1`: every smooth `1`-form is exact, by its
antiderivative. Fails if the exact forms of positive degree are `0`.
Catalogue: ht-def-de-rham-cohomology. -/
theorem mem_exactForms_real_one_iff {η : ℝ → ℝ [⋀^Fin 1]→L[ℝ] ℝ} :
    η ∈ DeRham.exactForms 𝓘(ℝ, ℝ) ℝ 1 ↔ η ∈ DeRham.smoothForms 𝓘(ℝ, ℝ) ℝ 1 := by
  constructor
  · rintro ⟨σ, rfl⟩
    exact DeRham.extDerivForm_mem_smoothForms 𝓘(ℝ, ℝ) ℝ σ
  · intro h
    obtain ⟨F, hF, hFη⟩ := exists_contDiff_extDeriv_eq_real (mem_smoothForms_real_degree_iff.1 h)
    refine ⟨⟨_, (mem_smoothForms_real_iff F).2 hF⟩, funext fun x ↦ ?_⟩
    show LieGroup.extDerivForm 𝓘(ℝ, ℝ) _ x = η x
    rw [extDerivForm_real, hFη]

/-- Test in degree `1`: `H^1_{DR}(ℝ) = 0` for the manifold `ℝ`, every closed `1`-form being
exact. Fails if the closed forms are not divided by the exact ones.
Catalogue: ht-def-de-rham-cohomology. -/
theorem subsingleton_deRhamCohomology_real_one :
    Subsingleton (DeRham.cohomology 𝓘(ℝ, ℝ) ℝ 1) := by
  have key : ∀ c : DeRham.cohomology 𝓘(ℝ, ℝ) ℝ 1, c = 0 := by
    rintro ⟨_, σ, hσ, rfl⟩
    exact Subtype.ext ((Submodule.Quotient.mk_eq_zero _).2
      (mem_exactForms_real_one_iff.2 (mem_closedForms_iff.1 hσ).1))
  exact ⟨fun a b ↦ (key a).trans (key b).symm⟩

/-- Test in degree `0`: `H^0_{DR}(ℝ) ≅ ℝ` for the manifold `ℝ`, a class being given by the
value of its constant function.
Catalogue: ht-def-de-rham-cohomology. -/
theorem nonempty_deRhamCohomology_real_zero_linearEquiv :
    Nonempty (DeRham.cohomology 𝓘(ℝ, ℝ) ℝ 0 ≃ₗ[ℝ] ℝ) := by
  let ev : (ℝ → ℝ [⋀^Fin 0]→L[ℝ] ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun σ ↦ σ 0 Fin.elim0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hev : DeRham.exactForms 𝓘(ℝ, ℝ) ℝ 0 ≤ LinearMap.ker ev := fun σ h ↦ by
    rw [(Submodule.mem_bot ℝ).1 h]
    exact LinearMap.mem_ker.2 (_root_.map_zero ev)
  have hform : ∀ σ : ℝ → ℝ [⋀^Fin 0]→L[ℝ] ℝ,
      σ = fun x ↦ constOfIsEmpty ℝ ℝ (Fin 0) (σ x Fin.elim0) := fun σ ↦
    funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦
      congrArg (σ x) (Subsingleton.elim v Fin.elim0)
  refine ⟨LinearEquiv.ofBijective
    (((DeRham.exactForms 𝓘(ℝ, ℝ) ℝ 0).liftQ ev hev).domRestrict _) ⟨?_, fun r ↦ ?_⟩⟩
  · refine (injective_iff_map_eq_zero _).2 ?_
    rintro ⟨_, σ, hσ, rfl⟩ h0
    have h1 : σ 0 Fin.elim0 = 0 := h0
    obtain ⟨c, hc⟩ := (mem_closedForms_real_zero_iff _).1 (hform σ ▸ hσ)
    have hc0 : c = 0 := (congrFun hc 0).symm.trans h1
    have hσ0 : σ = 0 := by
      rw [hform σ]
      funext x
      rw [congrFun hc x, hc0]
      exact _root_.map_zero (constOfIsEmptyLIE ℝ ℝ ℝ (Fin 0))
    exact Subtype.ext
      (show (DeRham.exactForms 𝓘(ℝ, ℝ) ℝ 0).mkQ σ = 0 by rw [hσ0, _root_.map_zero])
  · exact ⟨⟨_, Submodule.mem_map_of_mem
      ((mem_closedForms_real_zero_iff fun _ ↦ r).2 ⟨r, rfl⟩)⟩, rfl⟩

/-- The `1`-form `x dy` on the plane `ℝ × ℝ`: at the point `p` it sends `v` to `p.1 * v.2`. -/
noncomputable def xdyForm : ℝ × ℝ → (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ := fun p ↦
  p.1 • ofSubsingleton ℝ (ℝ × ℝ) ℝ (0 : Fin 1) (ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- On a normed space as a manifold over itself (chart the identity) the chart expression
of a form of any degree is the form itself. -/
theorem formInChartFin_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    (σ : E → E [⋀^Fin k]→L[ℝ] ℝ) (x : E) : LieGroup.formInChartFin 𝓘(ℝ, E) σ x = σ := by
  funext y
  have hy : (extChartAt 𝓘(ℝ, E) x).symm y = y := by
    rw [extChartAt_model_space_eq_id]
    rfl
  have hd : (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm (Set.range 𝓘(ℝ, E)) y :
      E →L[ℝ] E) = ContinuousLinearMap.id ℝ E := by
    rw [extChartAt_model_space_eq_id, modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ]
    exact mfderiv_id
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  show σ ((extChartAt 𝓘(ℝ, E) x).symm y) _ = σ y v
  rw [hy, hd]
  rfl

/-- The family `x dy` is `C^∞`. -/
theorem contDiff_xdyForm : ContDiff ℝ ∞ xdyForm :=
  contDiff_fst.smul contDiff_const

/-- On the plane the chartwise `d` of `x dy` is `dx ∧ dy`, with
`(dx ∧ dy)(u₀, u₁) = u₀.1 * u₁.2 - u₁.1 * u₀.2`. -/
theorem extDerivForm_xdyForm_apply (p : ℝ × ℝ) (u : Fin 2 → ℝ × ℝ) :
    LieGroup.extDerivForm 𝓘(ℝ, ℝ × ℝ) xdyForm p u = (u 0).1 * (u 1).2 - (u 1).1 * (u 0).2 := by
  have hd : LieGroup.extDerivForm 𝓘(ℝ, ℝ × ℝ) xdyForm p = extDeriv xdyForm p := by
    rw [LieGroup.extDerivForm, formInChartFin_self, extChartAt_model_space_eq_id,
      modelWithCornersSelf_coe, Set.range_id, extDerivWithin_univ]
    rfl
  have hf : ∀ (t : Fin 1 → ℝ × ℝ) (a : ℝ × ℝ),
      fderiv ℝ (fun x ↦ xdyForm x t) p a = a.1 * (t 0).2 := fun t a ↦ by
    have h1 : HasFDerivAt (fun x : ℝ × ℝ ↦ xdyForm x t)
        ((t 0).2 • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
      have h2 := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).mul_const (t 0).2
      refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
      simp [xdyForm]
    rw [h1.fderiv]
    simp [mul_comm]
  rw [hd, extDeriv_apply (contDiff_xdyForm.differentiable (by simp)).differentiableAt,
    Fin.sum_univ_two, hf, hf]
  simp [Fin.removeNth]
  ring

/-- Example in degree `1`: `x dy` is a smooth `1`-form on the plane `ℝ × ℝ`, a manifold over
itself.
Catalogue: ht-def-de-rham-cohomology. -/
theorem xdyForm_mem_smoothForms : xdyForm ∈ DeRham.smoothForms 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) 1 := fun x ↦ by
  rw [formInChartFin_self]
  exact contDiff_xdyForm.contDiffOn

/-- Value in degree `1`, with its sign and its normalisation: on the plane the chartwise `d`
sends `x dy` to `dx ∧ dy`, the `2`-form with `(dx ∧ dy)(v, w) = v.1 * w.2 - w.1 * v.2`. Fails
for `(-1)^q d` (the new argument placed last) and for `d / (q + 1)` (the alternation normalised
as an average), which agree with `d` on `0`-forms.
Catalogue: ht-def-de-rham-cohomology. -/
theorem extDerivOn_xdyForm_apply (h : xdyForm ∈ DeRham.smoothForms 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) 1)
    (p v w : ℝ × ℝ) :
    DeRham.extDerivOn 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) 1 ⟨xdyForm, h⟩ p ![v, w] = v.1 * w.2 - w.1 * v.2 :=
  extDerivForm_xdyForm_apply p ![v, w]

/-- The same value for the restricted map: `d(x dy) = dx ∧ dy` in `Ω^2(ℝ × ℝ)`.
Catalogue: ht-def-de-rham-cohomology. -/
theorem exteriorDerivative_xdyForm_apply
    (h : xdyForm ∈ DeRham.smoothForms 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) 1) (p v w : ℝ × ℝ) :
    (DeRham.exteriorDerivative 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) 1 ⟨xdyForm, h⟩ :
      ℝ × ℝ → (ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ) p ![v, w] = v.1 * w.2 - w.1 * v.2 :=
  extDerivOn_xdyForm_apply h p v w

/-- The printed quotient: the closed `q`-forms map linearly onto `H^q_{DR}(M)`, a closed form
going to its class, and the kernel of this map is the exact forms. So `H^q_{DR}(M)` is the closed
forms modulo the exact ones.
Catalogue: ht-def-de-rham-cohomology. -/
theorem exists_linearMap_closedForms_cohomology_surjective {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H']
    (I' : ModelWithCorners ℝ E' H') (M : Type*) [TopologicalSpace M] [ChartedSpace H' M]
    [IsManifold I' ∞ M] (q : ℕ) :
    ∃ f : DeRham.closedForms I' M q →ₗ[ℝ] DeRham.cohomology I' M q, Function.Surjective f ∧
      (∀ σ : DeRham.closedForms I' M q,
        (f σ : (M → E' [⋀^Fin q]→L[ℝ] ℝ) ⧸ DeRham.exactForms I' M q) =
          Submodule.Quotient.mk (σ : M → E' [⋀^Fin q]→L[ℝ] ℝ)) ∧
      ∀ σ : DeRham.closedForms I' M q,
        f σ = 0 ↔ (σ : M → E' [⋀^Fin q]→L[ℝ] ℝ) ∈ DeRham.exactForms I' M q := by
  refine ⟨((DeRham.exactForms I' M q).mkQ.domRestrict (DeRham.closedForms I' M q)).codRestrict _
    fun σ ↦ Submodule.mem_map_of_mem σ.2, ?_, fun σ ↦ rfl, fun σ ↦ ?_⟩
  · rintro ⟨_, σ, hσ, rfl⟩
    exact ⟨⟨σ, hσ⟩, rfl⟩
  · rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.coe_eq_zero]
    rfl

/-- The angle form `dθ` is a closed `1`-form on the punctured plane. -/
theorem angleForm_mem_closedForms :
    DeRham.angleForm ∈ DeRham.closedForms 𝓘(ℝ, ℂ) DeRham.puncturedPlane 1 :=
  mem_closedForms_iff.2 ⟨DeRham.isSmoothForm_angleForm, funext DeRham.extDerivForm_angleForm⟩

/-- The angle form `dθ` is not an exact `1`-form on the punctured plane. -/
theorem angleForm_notMem_exactForms :
    DeRham.angleForm ∉ DeRham.exactForms 𝓘(ℝ, ℂ) DeRham.puncturedPlane 1 := by
  rintro ⟨f, hf⟩
  exact DeRham.extDerivForm_ne_angleForm (DeRham.isSmoothForm_of_mem_smoothForms f.2) hf

/-- Example of a closed form that is not exact: on the punctured plane `ℂ ∖ {0}`, an open
subset of `ℂ` and so a smooth manifold, the angle form `dθ`, which sends a tangent vector `v`
at `z` to the imaginary part of `v / z`, is a closed `1`-form and is not exact. Fails if the
exact forms are taken to be all the closed forms, and if the closed forms are cut down to the
exact ones.
Catalogue: ht-def-de-rham-cohomology. -/
theorem exists_mem_closedForms_notMem_exactForms_puncturedPlane :
    (∀ z : ℂ, z ∈ DeRham.puncturedPlane ↔ z ≠ 0) ∧
      ∃ η ∈ DeRham.closedForms 𝓘(ℝ, ℂ) DeRham.puncturedPlane 1,
        (∀ (z : DeRham.puncturedPlane) (v : ℂ), η z ![v] = (v / z).im) ∧
          η ∉ DeRham.exactForms 𝓘(ℝ, ℂ) DeRham.puncturedPlane 1 :=
  ⟨fun _ ↦ Iff.rfl, DeRham.angleForm, angleForm_mem_closedForms, fun z v ↦ by
    rw [DeRham.angleForm_apply, Matrix.cons_val_zero, div_eq_inv_mul],
    angleForm_notMem_exactForms⟩

/-- On the punctured plane the exact `1`-forms are a proper subspace of the closed `1`-forms:
the image of `d` is smaller than the kernel of `d`.
Catalogue: ht-def-de-rham-cohomology. -/
theorem exactForms_lt_closedForms_puncturedPlane :
    DeRham.exactForms 𝓘(ℝ, ℂ) DeRham.puncturedPlane 1 <
      DeRham.closedForms 𝓘(ℝ, ℂ) DeRham.puncturedPlane 1 :=
  lt_of_le_of_ne (exactForms_le_closedForms 𝓘(ℝ, ℂ) DeRham.puncturedPlane 1) fun h ↦
    angleForm_notMem_exactForms (h ▸ angleForm_mem_closedForms)

/-- Test in degree `1` on a manifold that is not simply connected: `H^1_{DR}(ℂ ∖ {0}) ≠ 0`,
the class of the angle form `dθ` being a non-zero element. Fails if every closed form of
positive degree is made exact.
Catalogue: ht-def-de-rham-cohomology. -/
theorem nontrivial_deRhamCohomology_puncturedPlane_one :
    Nontrivial (DeRham.cohomology 𝓘(ℝ, ℂ) DeRham.puncturedPlane 1) := by
  refine ⟨⟨⟨(DeRham.exactForms 𝓘(ℝ, ℂ) DeRham.puncturedPlane 1).mkQ DeRham.angleForm,
    Submodule.mem_map_of_mem angleForm_mem_closedForms⟩, 0, fun h ↦ ?_⟩⟩
  exact angleForm_notMem_exactForms
    ((Submodule.Quotient.mk_eq_zero _).1 (congrArg Subtype.val h))

end DeRham

end SingularHomology.Coefficients.Sanity
