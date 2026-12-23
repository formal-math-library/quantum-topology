import Canon.AlgebraicTopology.EllipticCohomology.ThetaSeries
import Mathlib.Data.Fintype.Vector
import Mathlib.Data.Sym.Card

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry EInfinityRingSpace
open scoped TensorProduct

namespace ThetaSeriesSanity

section Spf

variable {P : Operad.EInfinityPair.{u}} {R : EInfinityRingSpace P} (Rπ : R.Pi0Ring)
  (I : Ideal Rπ.ring) (A B : Under R)

/-- Characterisation: for an `I`-nilpotent `B`, `Spf(A)(B) → Spec(A)(B)` is a bijection. -/
theorem spf_val_bijective_of_nilpotent (h : IsNilpotentAlgebra Rπ I B) :
    Function.Bijective fun p : (formalSpectrumOfNilpotent Rπ I A).obj B => p.1 :=
  (Equiv.subtypeUnivEquiv fun _ => h).bijective

/-- Characterisation: for `B` not `I`-nilpotent, `Spf(A)(B) = ∅`. -/
theorem spf_isEmpty_of_not_nilpotent (h : ¬ IsNilpotentAlgebra Rπ I B) :
    IsEmpty ((formalSpectrumOfNilpotent Rπ I A).obj B) :=
  ⟨fun p => h p.2⟩

end Spf

/-- Non-instance: `ℤ` over itself is not `(1)`-nilpotent (`1` is not nilpotent in `π₀ℤ = ℤ`), so
`Spf(A)(ℤ) = ∅` for `I = ℤ`, whatever the identification `π₀ℤ ≅ ℤ`. -/
theorem int_not_nilpotent_top {P : Operad.EInfinityPair.{0}} (Rπ : (ofCommRing P ℤ).Pi0Ring) :
    ¬ IsNilpotentAlgebra Rπ ⊤ (Under.mk (𝟙 (ofCommRing P ℤ))) := by
  intro h
  obtain ⟨n, c, hj⟩ := h (show (ofCommRing P ℤ).carrier from (1 : ℤ)) Submodule.mem_top
  obtain ⟨γ⟩ := hj
  have : DiscreteTopology (Under.mk (𝟙 (ofCommRing P ℤ))).right.carrier := ⟨rfl⟩
  have key := PreconnectedSpace.constant inferInstance γ.continuous (x := 0) (y := 1)
  simp only [Path.source, Path.target] at key
  change (∏ _ : Fin n, (1 : ℤ)) = ∑ i : Fin 0, (Fin.elim0 i : ℤ) at key
  simp at key

section ZMod4

/-- In a discrete space, points joined by a path are equal. -/
theorem eq_of_joined {X : Type*} [TopologicalSpace X] [DiscreteTopology X] {x y : X}
    (h : Joined x y) : x = y := by
  obtain ⟨γ⟩ := h
  have key := PreconnectedSpace.constant inferInstance γ.continuous (x := 0) (y := 1)
  simpa only [Path.source, Path.target] using key

/-- The reduction `ℤ → ℤ/4` as a map of discrete `E∞` ring spaces. -/
def toZMod4 (P : Operad.EInfinityPair.{0}) : ofCommRing P ℤ ⟶ ofCommRing P (ZMod 4) where
  toContinuousMap := ⟨fun n : ℤ => (n : ZMod 4), by
    have : DiscreteTopology (ofCommRing P ℤ).carrier := ⟨rfl⟩
    exact continuous_of_discreteTopology⟩
  isHom_add _ y := map_sum (Int.castRingHom (ZMod 4)) (show Fin _ → ℤ from y) Finset.univ
  isHom_mul _ y := map_prod (Int.castRingHom (ZMod 4)) (show Fin _ → ℤ from y) Finset.univ

variable {P : Operad.EInfinityPair.{0}} (Rπ : (ofCommRing P ℤ).Pi0Ring)

/-- The integer of a path component of the discrete space `ℤ`. -/
def toInt : ZerothHomotopy (ofCommRing P ℤ).carrier → ℤ :=
  ZerothHomotopy.lift (fun n : ℤ => n) fun _ _ h => by
    have : DiscreteTopology (ofCommRing P ℤ).carrier := ⟨rfl⟩
    exact eq_of_joined (X := (ofCommRing P ℤ).carrier) ⟨h⟩

theorem toInt_mk (n : ℤ) : toInt (P := P) (ZerothHomotopy.mk n) = n := rfl

theorem toInt_add (x y : ZerothHomotopy (ofCommRing P ℤ).carrier) :
    toInt ((ofCommRing P ℤ).pi0Add x y) = toInt x + toInt y := by
  induction x; induction y
  change ∑ i, ![_, _] i = _
  rw [Fin.sum_univ_two]
  rfl

theorem toInt_mul (x y : ZerothHomotopy (ofCommRing P ℤ).carrier) :
    toInt ((ofCommRing P ℤ).pi0Mul x y) = toInt x * toInt y := by
  induction x; induction y
  change ∏ i, ![_, _] i = _
  rw [Fin.prod_univ_two]
  rfl

/-- Whatever the identification `π₀ℤ ≅ Rπ.ring`, its `1` is the component of `1`. -/
theorem toInt_one : toInt (Rπ.equiv 1) = 1 := by
  obtain ⟨r, hr⟩ := Rπ.equiv.surjective (ZerothHomotopy.mk (1 : ℤ))
  have h := congrArg toInt (Rπ.map_mul 1 r)
  rw [one_mul, toInt_mul, hr, toInt_mk, mul_one] at h
  exact h.symm

theorem toInt_mul_two (r : Rπ.ring) : toInt (Rπ.equiv (r * 2)) = toInt (Rπ.equiv r) * 2 := by
  rw [Rπ.map_mul, toInt_mul, show (2 : Rπ.ring) = 1 + 1 from one_add_one_eq_two.symm,
    Rπ.map_add, toInt_add, toInt_one]
  rfl

/-- `ℤ/4` is a `(2)`-nilpotent `ℤ`-algebra: an even `a` maps to `0` or `2`, whose square
is `0` (`n = 2`), although the image `2` of `I` is not `0` (so `n = 1` does not suffice). -/
theorem zmod4_isNilpotentAlgebra :
    IsNilpotentAlgebra Rπ (Ideal.span {(2 : Rπ.ring)}) (Under.mk (toZMod4 P)) := by
  intro a ha
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 ha
  have hk : toInt (ZerothHomotopy.mk a) = toInt (Rπ.equiv r) * 2 := by
    rw [← toInt_mul_two, hr, Equiv.apply_symm_apply]
  let c : P.mul.ops 2 := Classical.choice ((P.isEInfinity_mul.2 2).elim fun g _ => ⟨g PUnit.unit⟩)
  refine ⟨2, c, ?_⟩
  have h0 : (Under.mk (toZMod4 P)).right.mulAct.act c
      (fun _ => Hom.toContinuousMap (Under.mk (toZMod4 P)).hom a) =
      (Under.mk (toZMod4 P)).right.zero := by
    change ∏ _ : Fin 2, ((toInt (ZerothHomotopy.mk a) : ℤ) : ZMod 4) =
      ∑ i : Fin 0, (Fin.elim0 i : ZMod 4)
    rw [Fin.prod_const, Fin.sum_univ_zero, hk, Int.cast_mul, mul_pow]
    exact mul_eq_zero_of_right _ (by decide)
  rw [h0]

/-- At `ℤ/4` and `I = (2)`, `Spf(A)(ℤ/4) → Spec(A)(ℤ/4)` is a bijection: `Spf(A)` is all
of `Spec(A)` there. -/
theorem zmod4_spf_val_bijective (A : Under (ofCommRing P ℤ)) :
    Function.Bijective fun p : (formalSpectrumOfNilpotent Rπ (Ideal.span {(2 : Rπ.ring)}) A).obj
      (Under.mk (toZMod4 P)) => p.1 :=
  spf_val_bijective_of_nilpotent Rπ _ A _ (zmod4_isNilpotentAlgebra Rπ)

end ZMod4

section Formal

variable {P : TopCat.{u}} {μ : TopCat.of (P × P) ⟶ P} {X : EllipticCurve.EtaleSite.{u}}
  (E : EllipticCurve.EllipticSpectrum P μ X)

/-- Characterisation: a class pulled back from the point is the constant function `g(r)`. -/
theorem formalFunctions_const (r : E.A.H 0 (TopCat.of PUnit)) (S : CommRingCat.{u})
    (g : X.obj.R ⟶ S) (x : X.obj.E.formalGroup.obj (op (Over.mk (Spec.map g)))) :
    E.formalFunctions (E.A.pullback (TopCat.ofHom (ContinuousMap.const P
      (PUnit.unit : PUnit.{u + 1}))) r) S g x = g.hom (E.coeffIso r) :=
  RingHom.congr_fun (E.formalIso S g x).2.1 r

/-- Characterisation: the function of `a` is natural in `S`: its value at the image of `x` under
`h : S → S'` is `h` of its value at `x`. -/
theorem formalFunctions_natural (a : E.A.H 0 P) (S S' : CommRingCat.{u}) (g : X.obj.R ⟶ S)
    (h : S ⟶ S') (x : X.obj.E.formalGroup.obj (op (Over.mk (Spec.map g)))) :
    E.formalFunctions a S' (g ≫ h) ((X.obj.E.formalGroup.map
      (Over.homMk (Spec.map h) (Spec.map_comp g h).symm).op).hom x) =
      h.hom (E.formalFunctions a S g x) :=
  RingHom.congr_fun (E.formalIso_natural S S' g h x) a

/-- Characterisation: the functions separate the points of `Ĉ(S)`: distinct `x ≠ y` are told
apart by some class `a` (so the function of `a` depends on the point, not only on `e`). -/
theorem formalFunctions_separates (S : CommRingCat.{u}) (g : X.obj.R ⟶ S)
    (x y : X.obj.E.formalGroup.obj (op (Over.mk (Spec.map g)))) (hxy : x ≠ y) :
    ∃ a, E.formalFunctions a S g x ≠ E.formalFunctions a S g y := by
  by_contra h
  push Not at h
  exact hxy ((E.formalIso S g).injective (Subtype.ext (RingHom.ext h)))

end Formal

section Divisor

variable (L : PeriodPair)

/-- The degree of a divisor on `ℂ/Λ`. -/
def degree : (L.Torus →₀ ℤ) →+ ℤ := Finsupp.liftAddHom fun _ => AddMonoidHom.id ℤ

theorem degree_single (p : L.Torus) (n : ℤ) : degree L (Finsupp.single p n) = n :=
  Finsupp.liftAddHom_apply_single _ _ _

/-- `[k]^*(e)` as a sum over `range |k| × range |k|`. -/
theorem torsionDivisor_eq (k : ℤ) : L.torsionDivisor k = ∑ a ∈ Finset.range k.natAbs,
    ∑ b ∈ Finset.range k.natAbs, Finsupp.single (QuotientAddGroup.mk
      ((((a : ℕ) : ℂ) * L.ω₁ + ((b : ℕ) : ℂ) * L.ω₂) / (k : ℂ))) 1 := by
  rw [PeriodPair.torsionDivisor, Fin.sum_univ_eq_sum_range (fun a => ∑ b : Fin k.natAbs,
    Finsupp.single (QuotientAddGroup.mk ((((a : ℕ) : ℂ) * L.ω₁ + ((b : ℕ) : ℂ) * L.ω₂) /
      (k : ℂ))) (1 : ℤ))]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact Fin.sum_univ_eq_sum_range (fun b => Finsupp.single (QuotientAddGroup.mk
    ((((a : ℕ) : ℂ) * L.ω₁ + ((b : ℕ) : ℂ) * L.ω₂) / (k : ℂ))) (1 : ℤ)) _

/-- The tautological character `L` corresponds to `−(e)`, with no twist:
`Ẽ⁰(ℂP^∞) = H⁰(O_C(−e))`. -/
theorem divisor_tautological :
    L.virtualRepresentationDivisor (Finsupp.single 1 1) = (-Finsupp.single 0 1, 0) := by
  simp [PeriodPair.virtualRepresentationDivisor, torsionDivisor_eq]

/-- Degenerate: the trivial representation corresponds to the zero divisor twisted by `Ω¹`. -/
theorem divisor_trivial :
    L.virtualRepresentationDivisor (Finsupp.single 0 1) = (0, 1) := by
  simp [PeriodPair.virtualRepresentationDivisor, torsionDivisor_eq]

/-- `L²` corresponds to `−[2]^*(e)`, of degree `−4` (`C[2]` has four points). -/
theorem degree_divisor_sq :
    degree L (L.virtualRepresentationDivisor (Finsupp.single 2 1)).1 = -4 := by
  simp [PeriodPair.virtualRepresentationDivisor, PeriodPair.torsionDivisor, degree_single]

/-- The defining representation of `SU(2)`, `L + L⁻¹` on the torus, corresponds to
`−(e) − τ^*(e) = −2(e)`. -/
theorem su2_divisor_defining :
    L.su2VirtualRepresentationDivisor ⟨Finsupp.single 1 1 + Finsupp.single (-1) 1, fun k => by
      simp only [Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> omega⟩ =
      (-Finsupp.single 0 2, 0) := by
  simp [PeriodPair.su2VirtualRepresentationDivisor, PeriodPair.virtualRepresentationDivisor,
    torsionDivisor_eq]
  rw [← neg_add, ← Finsupp.single_add]
  norm_num

/-- Degenerate: the trivial representation of `SU(2)` corresponds to `(0, Ω¹)`. -/
theorem su2_divisor_trivial :
    L.su2VirtualRepresentationDivisor ⟨Finsupp.single 0 1, fun k => by
      simp only [Finsupp.single_apply]; split_ifs <;> omega⟩ = (0, 1) := by
  simp [PeriodPair.su2VirtualRepresentationDivisor, PeriodPair.virtualRepresentationDivisor,
    torsionDivisor_eq]

/-- Non-instance: the tautological character of `U(1)` is not a virtual representation of
`SU(2)`. -/
theorem single_one_not_mem_su2 : Finsupp.single 1 1 ∉ PeriodPair.su2VirtualCharacters := by
  intro h
  have := h 1
  simp at this

end Divisor

section Theta

open LinearMap.BilinForm AddMonoidAlgebra

/-- The `A₂` form `!![2, 1; 1, 2]` on `ℤ²`. -/
def a2 : LinearMap.BilinForm ℤ (Fin 2 → ℤ) := Matrix.toLinearMap₂' ℤ !![2, 1; 1, 2]

/-- The characters `χ ∈ (ℤ²)^*` of `U(1) ⊗ ℤ²`. -/
abbrev Ch := Module.Dual ℤ (Fin 2 → ℤ)

/-- The character dual to the `i`-th standard basis vector. -/
abbrev e (i : Fin 2) : Ch := (Pi.basisFun ℤ (Fin 2)).coord i

/-- The dimension `Σ n_χ` of a virtual character. -/
def dimHom : AddMonoidAlgebra ℤ Ch →+ ℤ :=
  (Finsupp.liftAddHom fun _ => AddMonoidHom.id ℤ).comp AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

/-- `c₁ = Σ n_χ χ`. -/
def c1Hom : AddMonoidAlgebra ℤ Ch →+ Ch :=
  (Finsupp.liftAddHom fun χ => zmultiplesHom Ch χ).comp
    AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

/-- `Σ n_χ χ(x) χ(y)`. -/
def c2Hom (x y : Fin 2 → ℤ) : AddMonoidAlgebra ℤ Ch →+ ℤ :=
  (Finsupp.liftAddHom fun χ : Ch => AddMonoidHom.mulRight (χ x * χ y)).comp
    AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

theorem dim_eq (V : AddMonoidAlgebra ℤ Ch) : V.coeff.sum (fun _ n => n) = dimHom V := by
  simp [dimHom, Finsupp.liftAddHom_apply]
  rfl

theorem c1_eq (V : AddMonoidAlgebra ℤ Ch) : V.coeff.sum (fun χ n => n • χ) = c1Hom V := by
  simp [c1Hom, Finsupp.liftAddHom_apply]
  rfl

theorem c2_eq (x y : Fin 2 → ℤ) (V : AddMonoidAlgebra ℤ Ch) :
    V.coeff.sum (fun χ n => n * (χ x * χ y)) = c2Hom x y V := by
  simp [c2Hom, Finsupp.liftAddHom_apply]

theorem dimHom_single (χ : Ch) (n : ℤ) : dimHom (single χ n) = n :=
  Finsupp.liftAddHom_apply_single _ _ _

theorem c1Hom_single (χ : Ch) (n : ℤ) : c1Hom (single χ n) = n • χ :=
  Finsupp.liftAddHom_apply_single _ _ _

theorem c2Hom_single (x y : Fin 2 → ℤ) (χ : Ch) (n : ℤ) :
    c2Hom x y (single χ n) = n * (χ x * χ y) :=
  Finsupp.liftAddHom_apply_single _ _ _

theorem a2_apply (x y : Fin 2 → ℤ) :
    a2 x y = 2 * x 0 * y 0 + x 0 * y 1 + x 1 * y 0 + 2 * x 1 * y 1 := by
  simp [a2, Matrix.toLinearMap₂'_apply', dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  ring

theorem one_sub_mul_one_sub (a c : Ch) :
    (1 - of' ℤ Ch a) * (1 - of' ℤ Ch c) =
      single 0 1 - single a 1 - single c 1 + single (a + c) 1 := by
  simp only [of'_apply, sub_mul, mul_sub, single_mul_single, one_def, zero_add, mul_one, add_zero]
  abel

/-- For the `A₂` form, `V = 1 + (1 − L₁)² + (1 − L₁)(1 − L₂) + (1 − L₂)²`. -/
theorem thetaRepresentation_a2 : thetaRepresentation a2 (Pi.basisFun ℤ (Fin 2)) =
    single 0 1 + ((single 0 1 - single (e 0) 1 - single (e 0) 1 + single (e 0 + e 0) 1) +
      (single 0 1 - single (e 0) 1 - single (e 1) 1 + single (e 0 + e 1) 1) +
      (single 0 1 - single (e 1) 1 - single (e 1) 1 + single (e 1 + e 1) 1)) := by
  simp only [thetaRepresentation, Fin.sum_univ_two, one_sub_mul_one_sub, Pi.basisFun_apply,
    a2_apply]
  simp
  try abel

/-- Hopkins' explicit `V` for the `A₂` form has dimension `1`, `c₁ = 0` and
`Σ n_χ χ ⊗ χ = B` (the off-diagonal and the halved diagonal terms both enter). -/
theorem isThetaRepresentation_a2 :
    IsThetaRepresentation a2 (thetaRepresentation a2 (Pi.basisFun ℤ (Fin 2))) := by
  refine ⟨?_, ?_, fun x y => ?_⟩
  · rw [dim_eq, thetaRepresentation_a2]
    simp only [map_add, map_sub, dimHom_single, Module.finrank_fin_fun]
    norm_num
  · rw [c1_eq, thetaRepresentation_a2]
    simp only [map_add, map_sub, c1Hom_single, one_smul]
    abel
  · rw [c2_eq, thetaRepresentation_a2]
    simp only [map_add, map_sub, c2Hom_single, a2_apply, LinearMap.add_apply,
      LinearMap.zero_apply, Module.Basis.coord_apply, Pi.basisFun_repr]
    ring

/-- Non-instance: the trivial line is `1`-dimensional with `c₁ = 0`, but `c₂ = 0 ≠ A₂`. -/
theorem not_isThetaRepresentation_trivial :
    ¬ IsThetaRepresentation a2 (single 0 1) := by
  intro h
  have := h.c₂ (Pi.single 0 1) (Pi.single 0 1)
  rw [c2_eq, c2Hom_single, a2_apply] at this
  simp at this

/-- Non-instance: adding `L_χ − L_{−χ}` (`χ = e 0`) to the `A₂` example keeps its dimension and
`Σ n_χ χ ⊗ χ = B` but moves `c₁` to `2χ ≠ 0`, so only the `c₁` clause fails. -/
theorem not_isThetaRepresentation_c1 :
    ¬ IsThetaRepresentation a2 (thetaRepresentation a2 (Pi.basisFun ℤ (Fin 2)) +
      single (e 0) 1 - single (-e 0) 1) := by
  intro h
  have h₁ := LinearMap.congr_fun h.c₁ (Pi.single 0 1)
  have h₀ := isThetaRepresentation_a2.c₁
  rw [c1_eq] at h₁ h₀
  rw [map_sub, map_add, h₀, c1Hom_single, c1Hom_single] at h₁
  simp at h₁

end Theta

end ThetaSeriesSanity
