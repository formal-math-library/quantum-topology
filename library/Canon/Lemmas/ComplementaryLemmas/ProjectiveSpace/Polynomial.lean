/-
The cohomology of infinite complex projective space and of its square.
-/
import Canon.Lemmas.ComplementaryLemmas.ProjectiveSpace.Lines
import Canon.Lemmas.Khovanov.Equivariant.PuncturedPlane
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Frames

/-!
# The cohomology of infinite complex projective space and of its square

The cohomology ring of infinite complex projective space is the polynomial ring on the Euler class
`x` of the tautological line bundle, for every commutative ring of coefficients.  The cohomology
ring of the square is the polynomial ring on the pull-backs of `x` along the two projections.
-/

open Topology OpenCochains AlgebraicTopology

noncomputable section

namespace ComplementaryLemmas.ProjectiveSpace

/-- The vectors other than zero form a contractible space. -/
theorem contractibleSpace_ne_zero : ContractibleSpace {v : Hilbert // v ≠ 0} := by
  have e : {v : Fin 1 → Hilbert // LinearIndependent ℂ v} ≃ₜ {v : Hilbert // v ≠ 0} :=
    (Homeomorph.funUnique (Fin 1) _).subtype fun _ ↦ linearIndependent_unique_iff
  exact e.symm.contractibleSpace

attribute [local instance] contractibleSpace_ne_zero

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {g : C(X, Point)} (R : Type)
  [CommRing R]

/-- The Gysin sequence of the line bundle is short exact if every class of the space of vectors
other than zero comes from the base. -/
theorem isShortGysin (φ : Y ≃ₜ ↥(offZero g)) {f : C(Y, X)} (hf : ∀ y, f y = proj g (φ y).1)
    (hs : ∀ n, Function.Surjective (singularCohomologyB.map R R n f)) :
    IsShortGysin f (euler g R) := by
  obtain ⟨η, hη, he⟩ := (atlas g).exists_gysinData R
  exact (hasThomIso_of_thomHom hη).isShortGysin (atlas g).comp_zeroSection
    (atlas g).zeroSection_comp_homotopic φ hf hs he

/-- The Euler class of the tautological line bundle. -/
def x : singularCohomologyB R Point R 2 :=
  euler (ContinuousMap.id Point) R

/-- The vectors other than zero of the tautological lines are the vectors other than zero. -/
def vectorHomeomorph : {v : Hilbert // v ≠ 0} ≃ₜ ↥(offZero (ContinuousMap.id Point)) where
  toFun v := ⟨⟨(line v, v.1), mem_vectors_line.2 ⟨1, one_smul _ _⟩⟩, v.2⟩
  invFun w := ⟨w.1.1.2, w.2⟩
  left_inv _ := rfl
  right_inv w := Subtype.ext (Subtype.ext (Prod.ext (line_eq_of_mem w.1.2) rfl))
  continuous_toFun := by
    have := isOpenQuotientMap_line.continuous
    fun_prop
  continuous_invFun := by fun_prop

/-- The Gysin sequence of the tautological line bundle is short exact. -/
theorem isShortGysin_x : IsShortGysin
    (⟨line, isOpenQuotientMap_line.continuous⟩ : C({v : Hilbert // v ≠ 0}, Point)) (x R) :=
  isShortGysin R vectorHomeomorph (fun _ => rfl) (surjective_map_of_contractible _)

/-- **The cohomology ring of infinite complex projective space** is the polynomial ring on `x`. -/
theorem bijective_aeval_x : Function.Bijective (Polynomial.aeval (R := R)
    (DirectSum.of (fun n => singularCohomologyB R Point R n) 2 (x R))) :=
  bijective_aeval_of_acyclic R even_two two_pos (isShortGysin_x R).low (isShortGysin_x R).ker
    (isShortGysin_x R).inj bijective_smul_one
    fun _ hn => subsingleton_singularCohomology_of_contractibleSpace R _ R hn.ne'

variable {R} in
/-- Every class of degree at least two is a product with `x`. -/
theorem exists_cup_x {n : ℕ} (b : singularCohomologyB R Point R (n + 2)) :
    ∃ a : singularCohomologyB R Point R n, cupProductB (LinearMap.mul R R) a (x R) = b :=
  ((isShortGysin_x R).ker n b).1 <|
    (subsingleton_singularCohomology_of_contractibleSpace R _ R (by omega)).elim _ _

/-- The vectors other than zero of the second line of a pair of lines. -/
def secondVector : Point × {v : Hilbert // v ≠ 0} ≃ₜ
    ↥(offZero (ContinuousMap.snd : C(Point × Point, Point))) where
  toFun v := ⟨⟨((v.1, line v.2), v.2.1), mem_vectors_line.2 ⟨1, one_smul _ _⟩⟩, v.2.2⟩
  invFun w := (w.1.1.1.1, ⟨w.1.1.2, w.2⟩)
  left_inv _ := rfl
  right_inv w := Subtype.ext (Subtype.ext (Prod.ext
    (Prod.ext rfl (line_eq_of_mem w.1.2)) rfl))
  continuous_toFun := by
    have := isOpenQuotientMap_line.continuous
    fun_prop
  continuous_invFun := by fun_prop

/-- A line and the line through a vector. -/
def secondLine : C(Point × {v : Hilbert // v ≠ 0}, Point × Point) :=
  ⟨fun v => (v.1, line v.2), by
    have := isOpenQuotientMap_line.continuous
    fun_prop⟩

/-- The projection to the first factor is a homotopy equivalence if the second factor is
contractible. -/
theorem exists_homotopyEquiv_fst (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    [ContractibleSpace Y] :
    ∃ e : ContinuousMap.HomotopyEquiv (X × Y) X, e.toFun = ContinuousMap.fst := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit Y
  exact ⟨((ContinuousMap.HomotopyEquiv.refl X).prodCongr e).trans
    (Homeomorph.prodPUnit X).toHomotopyEquiv, rfl⟩

/-- The pull-back of a class of the first factor to the vectors of the second line. -/
theorem map_secondLine_fst (n : ℕ) (a : singularCohomologyB R Point R n) :
    singularCohomologyB.map R R n secondLine (singularCohomologyB.map R R n
      (ContinuousMap.fst : C(Point × Point, Point)) a) =
        singularCohomologyB.map R R n ContinuousMap.fst a :=
  singularCohomologyB.map_map ..

/-- The Gysin sequence of the second line of a pair of lines is short exact. -/
theorem isShortGysin_snd : IsShortGysin secondLine
    (singularCohomologyB.map R R 2 (ContinuousMap.snd : C(Point × Point, Point)) (x R)) := by
  rw [x, map_euler, ContinuousMap.id_comp]
  refine isShortGysin R secondVector (fun _ => rfl) fun n b => ?_
  obtain ⟨e, he⟩ := exists_homotopyEquiv_fst Point {v : Hilbert // v ≠ 0}
  obtain ⟨a, rfl⟩ := (singularCohomologyB.equivOfHomotopyEquiv R R n e).surjective b
  rw [singularCohomologyB.equivOfHomotopyEquiv_apply, he]
  exact ⟨_, map_secondLine_fst R n a⟩

/-- **The cohomology ring of the square of infinite complex projective space** is the polynomial
ring on the pull-backs of `x`. -/
theorem bijective_evenEval_square :
    Function.Bijective (evenEval R ![2, 2] (even_pair even_two even_two) (classPair R
      (singularCohomologyB.map R R 2 (ContinuousMap.fst : C(Point × Point, Point)) (x R))
      (singularCohomologyB.map R R 2 (ContinuousMap.snd : C(Point × Point, Point)) (x R)))) := by
  have h := isShortGysin_snd R
  refine bijective_evenEval_pair R even_two even_two two_pos h.low h.ker h.inj ?_
  obtain ⟨e, he⟩ := exists_homotopyEquiv_fst Point {v : Hilbert // v ≠ 0}
  rw [map_secondLine_fst, ← singularCohomologyRingMap_of, Polynomial.aeval_algHom, AlgHom.coe_comp]
  rw [← he]
  exact (singularCohomologyRingMap_bijective R e).comp (bijective_aeval_x R)

end ComplementaryLemmas.ProjectiveSpace
