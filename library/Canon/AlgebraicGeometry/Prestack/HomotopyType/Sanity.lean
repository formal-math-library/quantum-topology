import Canon.AlgebraicGeometry.Prestack.HomotopyType
import Canon.AlgebraicTopology.RationalHomotopy.WeightGrading
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Topology.Algebra.Polynomial

universe v u

open CategoryTheory Limits Opposite Simplicial

noncomputable section

namespace CommDGAlg

/-- Over `ℚ`, every element of odd degree of a commutative dg algebra squares to zero (the Koszul
sign gives `x² = -x²`).
Catalogue: rt-not-commutative-differential-graded-algebra. -/
theorem mul_self_eq_zero_of_odd (A : CommDGAlg.{v} ℚ) {i : ℕ} (hi : Odd i) {x : A.carrier}
    (hx : x ∈ A.deg i) : x * x = 0 := by
  have h := A.mul_comm_of_mem hx hx
  rw [(hi.mul hi).neg_one_pow, neg_one_smul] at h
  have h2 : (2 : ℚ) • (x * x) = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.1 h
  calc x * x = (2⁻¹ : ℚ) • ((2 : ℚ) • (x * x)) := by rw [smul_smul]; norm_num
    _ = 0 := by rw [h2, smul_zero]

/-- `ℚ[x]` concentrated in degree `0` (weight `0`) with `d = 0` is a commutative dg algebra, and
`x ∈ A⁰` is not a multiple of `1`: commutative dg algebras need not be connected.
Catalogue: rt-not-commutative-differential-graded-algebra. -/
theorem exists_deg_zero_not_mem_span_one :
    ∃ A : CommDGAlg.{0} ℚ, ∃ x ∈ A.deg 0, x ∉ Submodule.span ℚ {(1 : A.carrier)} := by
  have hzero : ∀ {i : ℕ} {a : MvPolynomial Unit ℚ},
      a ∈ MvPolynomial.weightedHomogeneousSubmodule ℚ (0 : Unit → ℕ) i → i ≠ 0 → a = 0 := by
    intro i a ha hi
    ext d
    rw [MvPolynomial.coeff_zero]
    by_contra hd
    have h := (MvPolynomial.mem_weightedHomogeneousSubmodule (R := ℚ) _ _ a).1 ha hd
    simp [Finsupp.weight_apply] at h
    omega
  refine ⟨{ carrier := MvPolynomial Unit ℚ
            deg := MvPolynomial.weightedHomogeneousSubmodule ℚ (0 : Unit → ℕ)
            gradedAlgebra := MvPolynomial.weightedGradedAlgebra (R := ℚ) (w := (0 : Unit → ℕ))
            d := 0
            d_mem := fun _ => Submodule.zero_mem _
            d_d := fun _ => rfl
            d_mul := fun _ _ => by simp
            mul_comm_of_mem := fun {i j a b} ha _ => by
              rcases eq_or_ne i 0 with rfl | hi
              · simp [mul_comm]
              · simp [hzero ha hi] }, MvPolynomial.X (), ?_, ?_⟩
  · exact MvPolynomial.isWeightedHomogeneous_X (R := ℚ) _ ()
  · rw [Submodule.mem_span_singleton]
    rintro ⟨c, hc⟩
    change c • (1 : MvPolynomial Unit ℚ) = MvPolynomial.X () at hc
    have h0 := congrArg (MvPolynomial.aeval (R := ℚ) fun _ : Unit => (0 : ℚ)) hc
    have h1 := congrArg (MvPolynomial.aeval (R := ℚ) fun _ : Unit => (1 : ℚ)) hc
    simp at h0 h1
    linarith

/-- Agreement with `CommDGAlgebra` (Weil II (5.3.1)), converse direction: over a field `K`, a
commutative dg algebra `A` is a `CommDGAlgebra K A.carrier` with the same grading and
differential.
Catalogue: rt-not-commutative-differential-graded-algebra. -/
def toCommDGAlgebra {K : Type u} [Field K] (A : CommDGAlg.{v} K) :
    CommDGAlgebra K A.carrier where
  deg := A.deg
  isInternal := DirectSum.Decomposition.isInternal A.deg
  one_mem := SetLike.GradedOne.one_mem
  mul_mem := fun ha hb => SetLike.GradedMul.mul_mem ha hb
  d := A.d
  d_mem := A.d_mem
  d_comp_d := LinearMap.ext A.d_d
  d_mul := A.d_mul
  mul_comm' := A.mul_comm_of_mem

/-- `A.toCommDGAlgebra` has the grading of `A`.
Catalogue: rt-not-commutative-differential-graded-algebra. -/
theorem toCommDGAlgebra_deg {K : Type u} [Field K] (A : CommDGAlg.{v} K) :
    A.toCommDGAlgebra.deg = A.deg := rfl

/-- `A.toCommDGAlgebra` has the differential of `A`.
Catalogue: rt-not-commutative-differential-graded-algebra. -/
theorem toCommDGAlgebra_d {K : Type u} [Field K] (A : CommDGAlg.{v} K) :
    A.toCommDGAlgebra.d = A.d := rfl

end CommDGAlg

namespace CommDGAlgebra

/-- Agreement with `CommDGAlgebra` (Weil II (5.3.1)): a commutative dg algebra structure `D` on
a `K`-algebra `A` gives a `CommDGAlg K` on `A` with the same grading and differential (the
decomposition is the one of `D.isInternal`).
Catalogue: rt-not-commutative-differential-graded-algebra. -/
def toCommDGAlg {K : Type u} {A : Type v} [Field K] [Ring A] [Algebra K A]
    (D : CommDGAlgebra K A) : CommDGAlg.{v} K where
  carrier := A
  deg := D.deg
  gradedAlgebra :=
    { one_mem := D.one_mem
      mul_mem := fun _ _ _ _ ha hb => D.mul_mem ha hb
      toDecomposition := D.isInternal.chooseDecomposition }
  d := D.d
  d_mem := D.d_mem
  d_d := fun a => LinearMap.congr_fun D.d_comp_d a
  d_mul := D.d_mul
  mul_comm_of_mem := D.mul_comm'

/-- `D.toCommDGAlg` has the grading of `D`.
Catalogue: rt-not-commutative-differential-graded-algebra. -/
theorem toCommDGAlg_deg {K : Type u} {A : Type v} [Field K] [Ring A] [Algebra K A]
    (D : CommDGAlgebra K A) : D.toCommDGAlg.deg = D.deg := rfl

/-- `D.toCommDGAlg` has the differential of `D`.
Catalogue: rt-not-commutative-differential-graded-algebra. -/
theorem toCommDGAlg_d {K : Type u} {A : Type v} [Field K] [Ring A] [Algebra K A]
    (D : CommDGAlgebra K A) : D.toCommDGAlg.d = D.d := rfl

/-- The round trip `CommDGAlgebra → CommDGAlg → CommDGAlgebra` is the identity.
Catalogue: rt-not-commutative-differential-graded-algebra. -/
theorem toCommDGAlg_toCommDGAlgebra {K : Type u} {A : Type v} [Field K] [Ring A] [Algebra K A]
    (D : CommDGAlgebra K A) : D.toCommDGAlg.toCommDGAlgebra = D := rfl

end CommDGAlgebra

namespace AlgebraicGeometry

/-- The complex points of `ℂ[x]` carry the analytic topology: the point `x ↦ t` depends
continuously on `t ∈ ℂ`, so `(𝔸¹)(ℂ)` is `ℂ` (false for the discrete topology on `R(ℂ)`).
Catalogue: rt-con-analytic-homotopy-type-functor-prestacks. -/
theorem continuous_complexPoints_polynomial :
    let R : Under (CommRingCat.of ℂ) :=
      Under.mk (CommRingCat.ofHom (Polynomial.C : ℂ →+* Polynomial ℂ))
    let pt : ℂ → (R ⟶ Under.mk (𝟙 (CommRingCat.of ℂ))) := fun t =>
      Under.homMk (CommRingCat.ofHom (Polynomial.evalRingHom t))
        (by ext x; exact Polynomial.eval_C)
    Continuous pt := by
  intro R pt
  have h : Continuous fun (t : ℂ) (p : Polynomial ℂ) => p.eval t :=
    continuous_pi fun p => p.continuous
  exact continuous_induced_rng.2 h

/-- The complex point `x ↦ t` of `ℂ[x]`.
Catalogue: rt-con-analytic-homotopy-type-functor-prestacks. -/
def polynomialPoint (t : ℂ) :
    Under.mk (CommRingCat.ofHom (Polynomial.C : ℂ →+* Polynomial ℂ)) ⟶
      Under.mk (𝟙 (CommRingCat.of ℂ)) :=
  Under.homMk (CommRingCat.ofHom (Polynomial.evalRingHom t)) (by ext x; exact Polynomial.eval_C)

/-- The complex points of `ℂ[x]` are `ℂ` as a topological space: `(𝔸¹)(ℂ) ≃ₜ ℂ`, with inverse
`t ↦ (x ↦ t)` (and the evaluation at `x` as the forward map). False for any topology on `R(ℂ)`
coarser or finer than the analytic one, e.g. the indiscrete, the Zariski or the discrete one.
Catalogue: rt-con-analytic-homotopy-type-functor-prestacks. -/
theorem exists_homeomorph_complexPoints_polynomial :
    ∃ e : complexPoints.obj (op (Under.mk
        (CommRingCat.ofHom (Polynomial.C : ℂ →+* Polynomial ℂ)))) ≃ₜ ℂ,
      ∀ t, e.symm t = polynomialPoint t := by
  refine ⟨{ toFun := fun φ => φ.right.hom Polynomial.X
            invFun := polynomialPoint
            left_inv := fun φ => ?_
            right_inv := fun t => Polynomial.eval_X
            continuous_toFun :=
              (continuous_apply (A := fun _ : Polynomial ℂ => ℂ) Polynomial.X).comp
                continuous_induced_dom
            continuous_invFun := continuous_induced_rng.2
              (continuous_pi fun p => p.continuous) }, fun _ => rfl⟩
  refine Under.UnderMorphism.ext (CommRingCat.hom_ext (Polynomial.ringHom_ext (fun c => ?_) ?_))
  · have h := congrArg (fun g => g.hom c) (Under.w φ)
    simp only [Under.mk_right, Under.mk_hom, CommRingCat.hom_comp, RingHom.comp_apply,
      CommRingCat.hom_id, RingHom.id_apply, CommRingCat.hom_ofHom] at h
    simp [polynomialPoint, h]
  · simp [polynomialPoint]

/-- Evaluation at `r`, `R(ℂ) → ℂ`, is continuous.
Catalogue: rt-con-analytic-homotopy-type-functor-prestacks. -/
theorem continuous_complexPoints_eval (R : Under (CommRingCat.of ℂ)) (r : R.right) :
    @Continuous (complexPoints.obj (op R)) ℂ _ _ fun φ =>
      (φ : R ⟶ Under.mk (𝟙 (CommRingCat.of ℂ))).right.hom r :=
  (continuous_apply (A := fun _ : R.right => ℂ) r).comp continuous_induced_dom

/-- In the nerve of a category with an object `t` receiving a map from every object,
any two vertices are joined by a zigzag of edges.
Catalogue: rt-con-analytic-homotopy-type-functor-prestacks. -/
theorem nerve_eqvGen_edge_of_hom_to {C : Type*} [Category C] (t : C) (f : ∀ a, a ⟶ t)
    (v w : (nerve C) _⦋0⦌) :
    Relation.EqvGen (fun a b => Nonempty ((nerve C).Edge a b)) v w := by
  have h : ∀ a : (nerve C) _⦋0⦌, Nonempty ((nerve C).Edge a (nerveEquiv.symm t)) := fun a =>
    ⟨nerve.homEquiv.symm (f (nerveEquiv a) ≫ eqToHom (nerveEquiv.apply_symm_apply t).symm)⟩
  exact .trans _ _ _ (.rel _ _ (h v)) (.symm _ _ (.rel _ _ (h w)))

namespace ConnectiveCommAlgebraModel

variable (M : ConnectiveCommAlgebraModel ℂ)

/-- The empty prestack has the empty analytic homotopy type: no simplices in any degree.
Catalogue: rt-con-analytic-homotopy-type-functor-prestacks. -/
theorem isEmpty_analyticHomotopyType_empty (n : ℕ) :
    IsEmpty ((M.analyticHomotopyType.obj ((Functor.const M.Alg).obj PEmpty)).obj
      (op (SimplexCategory.mk n))) :=
  ⟨fun σ => PEmpty.elim
    (ComposableArrows.left
      (C := (M.singularSimplices ((Functor.const M.Alg).obj PEmpty)).Elements) σ).1.1.unop.2⟩

/-- Every vertex of `Y(ℂ)^top` lies over an affine scheme `Spec A → Y` of finite type
(`M.IsFiniteType (Spec A)`): only schemes of finite type, where the analytic space exists,
contribute.
Catalogue: rt-con-analytic-homotopy-type-functor-prestacks. -/
theorem finiteType_of_vertex (Y : M.Alg ⥤ Type)
    (v : (M.analyticHomotopyType.obj Y).obj (op (SimplexCategory.mk 0))) :
    M.IsFiniteType (M.spec
      (ComposableArrows.left (C := (M.singularSimplices Y).Elements) v).1.1.unop.1.obj) :=
  (ComposableArrows.left (C := (M.singularSimplices Y).Elements) v).1.1.unop.1.property

/-- `Spec ℂ` (the initial algebra `M.one`) is an affine scheme of finite type.
Catalogue: rt-con-analytic-homotopy-type-functor-prestacks. -/
theorem isFiniteType_one : M.IsFiniteType (M.spec M.one) := by
  refine ⟨⟨0, (M.essImage_iff 0 M.one).2 M.one_cohomology⟩, ?_, fun i => ?_⟩
  · have := M.isIso_H0_one
    exact RingHom.FiniteType.of_surjective _
      (Iso.commRingCatIsoToRingEquiv (asIso (M.H0.obj M.one).hom)).surjective
  · rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact Module.Finite.equiv (M.cohomologyZeroIso M.one).toLinearEquiv.symm
    · have := M.one_cohomology i hi
      infer_instance

/-- The unique complex point of `Spec ℂ`, the inverse of `ℂ ≅ H⁰(M.one)`.
Catalogue: rt-con-analytic-homotopy-type-functor-prestacks. -/
def onePoint : M.H0.obj M.one ⟶ Under.mk (𝟙 (CommRingCat.of ℂ)) :=
  haveI := M.isIso_H0_one
  Under.homMk (inv (M.H0.obj M.one).hom) (by simp)

/-- `Spec ℂ` has exactly one complex point.
Catalogue: rt-con-analytic-homotopy-type-functor-prestacks. -/
instance subsingleton_complexPoints_one :
    Subsingleton (M.H0.obj M.one ⟶ Under.mk (𝟙 (CommRingCat.of ℂ))) := by
  have := M.isIso_H0_one
  refine ⟨fun φ ψ => Under.UnderMorphism.ext ?_⟩
  have hφ := Under.w φ
  have hψ := Under.w ψ
  rw [← cancel_epi (M.H0.obj M.one).hom, hφ, hψ]

/-- The vertex `(Spec ℂ → pt, [0], const)` of the category of elements for the terminal
prestack, which receives a map from every object.
Catalogue: rt-con-analytic-homotopy-type-functor-prestacks. -/
def terminalVertex : (M.singularSimplices ((Functor.const M.Alg).obj PUnit)).Elements :=
  ⟨(op ((((ObjectProperty.unop M.IsFiniteType).ι ⋙ (Functor.const M.Alg).obj PUnit)).elementsMk
      ⟨M.one, M.isFiniteType_one⟩ PUnit.unit), op ⦋0⦌),
    (TopCat.toSSetObjEquiv _ _).symm (ContinuousMap.const _ M.onePoint)⟩

/-- Every object of the category of elements for the terminal prestack maps to
`terminalVertex`: restrict the simplex to a vertex and push it along `Spec ℂ ← Spec A`.
Catalogue: rt-con-analytic-homotopy-type-functor-prestacks. -/
def toTerminalVertex (a : (M.singularSimplices ((Functor.const M.Alg).obj PUnit)).Elements) :
    a ⟶ M.terminalVertex :=
  let f := CategoryOfElements.homMk
    ((((ObjectProperty.unop M.IsFiniteType).ι ⋙ (Functor.const M.Alg).obj PUnit)).elementsMk
      ⟨M.one, M.isFiniteType_one⟩ PUnit.unit) a.1.1.unop
    (ObjectProperty.homMk (M.isInitial_one.to a.1.1.unop.1.obj)) rfl
  ⟨(Quiver.Hom.op f, (SimplexCategory.const ⦋0⦌ a.1.2.unop 0).op),
    (TopCat.toSSetObjEquiv _ _).injective (ContinuousMap.ext fun _ =>
      Subsingleton.elim (α := M.H0.obj M.one ⟶ Under.mk (𝟙 (CommRingCat.of ℂ))) _ _)⟩

/-- The analytic homotopy type of the terminal prestack `pt` is connected and nonempty: it has a
vertex, and any two vertices are joined by a zigzag of edges, since `(Spec ℂ → pt, [0])` is
terminal in the indexing category (a homotopy colimit, not a coproduct of the `Sing(S(ℂ))`).
Catalogue: rt-con-analytic-homotopy-type-functor-prestacks. -/
theorem analyticHomotopyType_const_punit :
    Nonempty ((M.analyticHomotopyType.obj ((Functor.const M.Alg).obj PUnit)) _⦋0⦌) ∧
      ∀ v w : (M.analyticHomotopyType.obj ((Functor.const M.Alg).obj PUnit)) _⦋0⦌,
        Relation.EqvGen (fun a b =>
          Nonempty ((M.analyticHomotopyType.obj ((Functor.const M.Alg).obj PUnit)).Edge a b))
          v w :=
  ⟨⟨nerveEquiv.symm M.terminalVertex⟩,
    nerve_eqvGen_edge_of_hom_to M.terminalVertex M.toTerminalVertex⟩

/-- `ℂ × ℂ` as a commutative `ℂ`-algebra.
Catalogue: rt-con-analytic-homotopy-type-functor-prestacks. -/
abbrev prodAlg : Under (CommRingCat.of ℂ) :=
  Under.mk (CommRingCat.ofHom (algebraMap ℂ (ℂ × ℂ)))

/-- A `0`-coconnective algebra `A` with `H⁰(A) ≅ ℂ × ℂ`, from
`M.isEquivalence_H0_coconn_zero`; `Spec A` is two points.
Catalogue: rt-con-analytic-homotopy-type-functor-prestacks. -/
def prodModel : M.Alg :=
  haveI := M.isEquivalence_H0_coconn_zero
  (M.ι 0).obj ((M.ι 0 ⋙ M.H0).inv.obj prodAlg)

/-- `H⁰(prodModel) ≅ ℂ × ℂ`, the counit of `M.isEquivalence_H0_coconn_zero`.
Catalogue: rt-con-analytic-homotopy-type-functor-prestacks. -/
def prodModelIso : M.H0.obj M.prodModel ≅ prodAlg :=
  haveI := M.isEquivalence_H0_coconn_zero
  (M.ι 0 ⋙ M.H0).asEquivalence.counitIso.app prodAlg

/-- The spectrum of the product model `M.prodModel` is of finite type.
Catalogue: rt-con-analytic-homotopy-type-functor-prestacks. -/
theorem isFiniteType_prodModel : M.IsFiniteType (M.spec M.prodModel) := by
  have hA : (M.ι 0).essImage M.prodModel := ⟨_, ⟨Iso.refl _⟩⟩
  refine ⟨⟨0, hA⟩, ?_, fun i => ?_⟩
  · have h : (M.H0.obj M.prodModel).hom =
        (prodAlg).hom ≫ M.prodModelIso.inv.right := (Under.w M.prodModelIso.inv).symm
    change RingHom.FiniteType (M.H0.obj M.prodModel).hom.hom
    rw [h, CommRingCat.hom_comp]
    refine RingHom.FiniteType.comp_surjective ?_
      (Iso.commRingCatIsoToRingEquiv ((Under.forget _).mapIso M.prodModelIso.symm)).surjective
    exact (RingHom.finiteType_algebraMap (A := ℂ) (B := ℂ × ℂ)).2 inferInstance
  · rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact Module.Finite.equiv (M.cohomologyZeroIso M.prodModel).toLinearEquiv.symm
    · have := (M.essImage_iff 0 M.prodModel).1 hA i hi
      infer_instance

/-- The idempotent `(1, 0)` of `H⁰(prodModel) ≅ ℂ × ℂ`.
Catalogue: rt-con-analytic-homotopy-type-functor-prestacks. -/
def prodIdem : (M.H0.obj M.prodModel).right := M.prodModelIso.inv.right.hom ((1, 0) : ℂ × ℂ)

/-- Every complex point of `Spec (ℂ × ℂ)` sends the idempotent `(1, 0)` to `0` or `1`.
Catalogue: rt-con-analytic-homotopy-type-functor-prestacks. -/
theorem apply_prodIdem_mem (χ : M.H0.obj M.prodModel ⟶ Under.mk (𝟙 (CommRingCat.of ℂ))) :
    χ.right.hom M.prodIdem ∈ ({0, 1} : Set ℂ) := by
  have h : IsIdempotentElem ((1, 0) : ℂ × ℂ) := by
    change ((1, 0) : ℂ × ℂ) * (1, 0) = (1, 0); simp
  exact IsIdempotentElem.iff_eq_zero_or_one.1
    ((h.map M.prodModelIso.inv.right.hom).map χ.right.hom)

/-- The corepresentable prestack `Spec (ℂ × ℂ)`.
Catalogue: rt-con-analytic-homotopy-type-functor-prestacks. -/
abbrev prodPrestack : M.Alg ⥤ Type := coyoneda.obj (op M.prodModel)

/-- For an object `(y : Spec B → Spec (ℂ × ℂ), [m], σ)` of the indexing category and a
point `p` of the topological `m`-simplex, the value at `(1, 0)` of the complex point
`Spec ℂ → Spec B → Spec (ℂ × ℂ)` given by `σ(p)` and `y`.
Catalogue: rt-con-analytic-homotopy-type-functor-prestacks. -/
def prodVal (x : (M.singularSimplices M.prodPrestack).Elements)
    (p : stdSimplex ℝ (Fin (x.1.2.unop.len + 1))) : ℂ :=
  (M.H0.map x.1.1.unop.2 ≫
    (TopCat.toSSetObjEquiv (complexPoints.obj (op (M.H0.obj x.1.1.unop.1.obj))) x.1.2 x.2 p :
      M.H0.obj x.1.1.unop.1.obj ⟶ Under.mk (𝟙 (CommRingCat.of ℂ)))).right.hom M.prodIdem

/-- `prodVal x` is constant on the simplex: it is continuous (the topology of `S(ℂ)`),
with values in `{0, 1}`, on a connected space.
Catalogue: rt-con-analytic-homotopy-type-functor-prestacks. -/
theorem prodVal_eq (x : (M.singularSimplices M.prodPrestack).Elements) (p q) :
    M.prodVal x p = M.prodVal x q := by
  have hc : Continuous (M.prodVal x) :=
    (continuous_complexPoints_eval _ M.prodIdem).comp
      ((complexPoints.map (M.H0.map x.1.1.unop.2).op).hom.continuous.comp
        (TopCat.toSSetObjEquiv _ x.1.2 x.2).continuous)
  exact isPreconnected_univ.constant_of_mapsTo (T := ({0, 1} : Set ℂ))
    (Set.toFinite _).isDiscrete hc.continuousOn (fun p _ => M.apply_prodIdem_mem _) trivial
    trivial

/-- Along a morphism `x ⟶ x'` of the indexing category the complex point of
`Spec (ℂ × ℂ)` at a point of the simplex of `x'` is the one at a point of the simplex of `x`.
Catalogue: rt-con-analytic-homotopy-type-functor-prestacks. -/
theorem prodVal_hom {x x' : (M.singularSimplices M.prodPrestack).Elements} (f : x ⟶ x') (p) :
    ∃ q, M.prodVal x' p = M.prodVal x q := by
  obtain ⟨fv, hf⟩ := f
  refine ⟨SimplexCategory.toTop₀.map fv.2.unop p, ?_⟩
  have hy : (unop x'.1.1).2 ≫ fv.1.unop.1.hom = (unop x.1.1).2 := fv.1.unop.2
  simp only [prodVal]
  rw [← hf]
  rw [← hy, Functor.map_comp]
  rfl

/-- The complex point of `Spec (ℂ × ℂ)` given by a projection `π : ℂ × ℂ → ℂ`.
Catalogue: rt-con-analytic-homotopy-type-functor-prestacks. -/
def prodPoint (π : ℂ × ℂ →+* ℂ) (hπ : π.comp (algebraMap ℂ (ℂ × ℂ)) = RingHom.id ℂ) :
    M.H0.obj M.prodModel ⟶ Under.mk (𝟙 (CommRingCat.of ℂ)) :=
  M.prodModelIso.hom ≫ Under.homMk (CommRingCat.ofHom π) (by ext c; exact congrArg (· c) hπ)

/-- The vertex `(Spec (ℂ × ℂ), 𝟙, [0], φ)` over a complex point `φ`.
Catalogue: rt-con-analytic-homotopy-type-functor-prestacks. -/
def prodVertex (φ : M.H0.obj M.prodModel ⟶ Under.mk (𝟙 (CommRingCat.of ℂ))) :
    (M.singularSimplices M.prodPrestack).Elements :=
  ⟨(op (((ObjectProperty.unop M.IsFiniteType).ι ⋙ M.prodPrestack).elementsMk
      ⟨M.prodModel, M.isFiniteType_prodModel⟩ (𝟙 M.prodModel)), op ⦋0⦌),
    (TopCat.toSSetObjEquiv _ _).symm (ContinuousMap.const _ φ)⟩

/-- `prodVal` at the vertex over `φ` is `φ(1, 0)`.
Catalogue: rt-con-analytic-homotopy-type-functor-prestacks. -/
theorem prodVal_prodVertex (φ) (p) : M.prodVal (M.prodVertex φ) p = φ.right.hom M.prodIdem := by
  simp only [prodVal, prodVertex]
  erw [Equiv.apply_symm_apply]
  show (M.H0.map (𝟙 M.prodModel) ≫ φ).right.hom M.prodIdem = _
  rw [M.H0.map_id, Category.id_comp]

/-- The two ends of an edge of `Spec (ℂ × ℂ)(ℂ)^top` lie over the same complex point.
Catalogue: rt-con-analytic-homotopy-type-functor-prestacks. -/
theorem prodVal_nerve_edge {a b : (M.analyticHomotopyType.obj M.prodPrestack) _⦋0⦌}
    (e : (M.analyticHomotopyType.obj M.prodPrestack).Edge a b) :
    M.prodVal (nerveEquiv a) (Classical.arbitrary _) =
      M.prodVal (nerveEquiv b) (Classical.arbitrary _) := by
  obtain ⟨q, hq⟩ := M.prodVal_hom (nerve.homEquiv e) (Classical.arbitrary _)
  rw [hq, M.prodVal_eq _ q]

/-- The analytic homotopy type sees the topology of `S(ℂ)`: for an affine scheme `Spec A` of
finite type with `H⁰(A) ≅ ℂ × ℂ` (two points), `Spec A(ℂ)^top` is not connected. The vertices
`(Spec A, 𝟙, [0], p₁)` and `(Spec A, 𝟙, [0], p₂)` over the two complex points are not joined by
any zigzag of edges, because the complex point of `Spec A` under a simplex is constant along
morphisms of the indexing category. False when `S(ℂ)` is replaced by a point.
Catalogue: rt-con-analytic-homotopy-type-functor-prestacks. -/
theorem exists_not_eqvGen_analyticHomotopyType_coyoneda :
    ∃ A : M.Alg, M.IsFiniteType (M.spec A) ∧
      Nonempty (M.H0.obj A ≅ Under.mk (CommRingCat.ofHom (algebraMap ℂ (ℂ × ℂ)))) ∧
      ∃ v w : (M.analyticHomotopyType.obj (coyoneda.obj (op A))) _⦋0⦌,
        ¬ Relation.EqvGen (fun a b =>
          Nonempty ((M.analyticHomotopyType.obj (coyoneda.obj (op A))).Edge a b)) v w := by
  refine ⟨M.prodModel, M.isFiniteType_prodModel, ⟨M.prodModelIso⟩,
    nerveEquiv.symm (M.prodVertex (M.prodPoint (RingHom.fst ℂ ℂ) rfl)),
    nerveEquiv.symm (M.prodVertex (M.prodPoint (RingHom.snd ℂ ℂ) rfl)), fun h => ?_⟩
  have key : ∀ a b, Relation.EqvGen (fun a b =>
      Nonempty ((M.analyticHomotopyType.obj M.prodPrestack).Edge a b)) a b →
      M.prodVal (nerveEquiv a) (Classical.arbitrary _) =
        M.prodVal (nerveEquiv b) (Classical.arbitrary _) := by
    intro a b hab
    induction hab with
    | rel _ _ e => exact M.prodVal_nerve_edge e.some
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have := key _ _ h
  erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, prodVal_prodVertex,
    prodVal_prodVertex] at this
  have hx : ∀ z : ℂ × ℂ, M.prodModelIso.hom.right.hom (M.prodModelIso.inv.right.hom z) = z :=
    fun z => congrArg (fun g => g.right.hom z) M.prodModelIso.inv_hom_id
  simp [prodPoint, prodIdem, hx] at this

end ConnectiveCommAlgebraModel

end AlgebraicGeometry

