import Canon.AlgebraicTopology.TQFT.ChernSimons.Lattice.Exchange
import Canon.Lemmas.ComplementaryLemmas.RTT
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.ZMod.Defs
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.RingTheory.PowerSeries.Inverse

noncomputable section

open MeasureTheory TensorProduct Filter Topology Polynomial
open scoped Kronecker

namespace LatticeExchangeSanity

/-- The value at the point of an `L²` class for the Dirac measure on `Unit`. -/
def evalUnit : Lp ℝ 2 (Measure.dirac ()) →ₗ[ℝ] ℝ where
  toFun f := f ()
  map_add' f g := by
    have h := Lp.coeFn_add f g
    rw [Filter.EventuallyEq, ae_dirac_eq, Filter.eventually_pure] at h
    exact h
  map_smul' c f := by
    have h := Lp.coeFn_smul c f
    rw [Filter.EventuallyEq, ae_dirac_eq, Filter.eventually_pure] at h
    simpa using h

/-- The Schrödinger operators `A(f) = f₀ x + (2π/k) f₁ d/dx` on `ℝ[x]`. -/
def schrodinger (k : ℝ) : (Fin 2 → Unit → Lp ℝ 2 (Measure.dirac ())) →ₗ[ℝ] Module.End ℝ ℝ[X] :=
  (evalUnit ∘ₗ LinearMap.proj (R := ℝ) (φ := fun _ : Unit => Lp ℝ 2 (Measure.dirac ())) ()
      ∘ₗ LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => Unit → Lp ℝ 2 (Measure.dirac ())) 0
      ).smulRight (LinearMap.mulLeft ℝ X) +
    (2 * Real.pi / k) •
      (evalUnit ∘ₗ LinearMap.proj (R := ℝ) (φ := fun _ : Unit => Lp ℝ 2 (Measure.dirac ())) ()
        ∘ₗ LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => Unit → Lp ℝ 2 (Measure.dirac ())) 1
        ).smulRight derivative

/-- The Schrödinger representation: for a point mass and one colour, `A(f) ↦ f₀ x + (2π/k) f₁ d/dx`
on `ℝ[x]` satisfies the commutation relations, so it is a representation of the algebra. -/
theorem gaugeFieldCCR_schrodinger (k : ℝ) :
    ∃ φ : GaugeFieldCCR (ι := Unit) (Measure.dirac ()) k →ₐ[ℝ] Module.End ℝ ℝ[X],
      ∀ f, φ (RingQuot.mkAlgHom ℝ _ (TensorAlgebra.ι ℝ f)) = schrodinger k f := by
  refine ⟨RingQuot.liftAlgHom ℝ ⟨TensorAlgebra.lift ℝ (schrodinger k), ?_⟩, fun f => ?_⟩
  · rintro _ _ ⟨f, g, rfl, rfl⟩
    refine LinearMap.ext fun p => ?_
    simp [schrodinger, evalUnit, gaugeFieldBracket, derivative_mul, Module.algebraMap_end_apply,
      smul_eq_C_mul]
    ring
  · simp [RingQuot.liftAlgHom_mkAlgHom_apply]

/-- For the zero measure the bracket vanishes, so the smeared fields commute. -/
theorem gaugeFieldCCR_zero_measure_commute {Z ι : Type*} [MeasurableSpace Z] [Fintype ι] (k : ℝ)
    (f g : Fin 2 → ι → Lp ℝ 2 (0 : Measure Z)) :
    Commute (RingQuot.mkAlgHom ℝ _ (TensorAlgebra.ι ℝ f) : GaugeFieldCCR (ι := ι) (0 : Measure Z) k)
      (RingQuot.mkAlgHom ℝ _ (TensorAlgebra.ι ℝ g)) := by
  have h : (RingQuot.mkAlgHom ℝ _ _ : GaugeFieldCCR (ι := ι) (0 : Measure Z) k) =
      RingQuot.mkAlgHom ℝ _ _ := RingQuot.mkAlgHom_rel ℝ ⟨f, g, rfl, rfl⟩
  have hb : gaugeFieldBracket (0 : Measure Z) k (fun z i a => f i a z) (fun z i a => g i a z) = 0 :=
    by simp [gaugeFieldBracket]
  rw [hb, map_zero, map_zero, map_sub, sub_eq_zero] at h
  exact (map_mul _ _ _).symm.trans (h.trans (map_mul _ _ _))

/-- `SU(2)` (`h^∨ = 2`) at level `1`: `h = 2π/3`. -/
theorem deformationParameter_su2_one : ChernSimons.deformationParameter 1 2 = 2 * Real.pi / 3 := by
  norm_num [ChernSimons.deformationParameter]

/-- Semiclassical limit: `k · h → 2π` as `k → ∞`, for every `h^∨`. -/
theorem tendsto_level_mul_deformationParameter (hv : ℕ) :
    Tendsto (fun k : ℕ => (k : ℝ) * ChernSimons.deformationParameter k hv) atTop
      (𝓝 (2 * Real.pi)) := by
  have hg : Tendsto (fun k : ℕ => (k : ℝ) + hv) atTop atTop :=
    tendsto_atTop_mono (fun k => le_add_of_nonneg_right (Nat.cast_nonneg hv))
      tendsto_natCast_atTop_atTop
  have h0 : Tendsto (fun k : ℕ => 2 * Real.pi * hv / ((k : ℝ) + hv)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hg
  have h1 : Tendsto (fun k : ℕ => 2 * Real.pi - 2 * Real.pi * hv / ((k : ℝ) + hv)) atTop
      (𝓝 (2 * Real.pi)) := by simpa using tendsto_const_nhds.sub h0
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hpos : (0 : ℝ) < k + hv := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith [(Nat.cast_nonneg hv : (0 : ℝ) ≤ hv)]
  have hne := hpos.ne'
  rw [ChernSimons.deformationParameter]
  field_simp
  ring

/-- `q` is a primitive `(k + h^∨)`-th root of unity. -/
theorem quantumParameter_isPrimitiveRoot (k hv : ℕ) (h : k + hv ≠ 0) :
    IsPrimitiveRoot (ChernSimons.quantumParameter k hv) (k + hv) := by
  have e : ChernSimons.quantumParameter k hv =
      Complex.exp (2 * Real.pi * Complex.I / ((k + hv : ℕ) : ℂ)) := by
    rw [ChernSimons.quantumParameter, ChernSimons.deformationParameter]
    congr 1
    push_cast
    ring
  rw [e]
  exact Complex.isPrimitiveRoot_exp _ h

/-- `q` lies on the unit circle. -/
theorem norm_quantumParameter (k hv : ℕ) : ‖ChernSimons.quantumParameter k hv‖ = 1 := by
  rw [ChernSimons.quantumParameter, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The flip `P` on `k² ⊗ k²`. -/
def flipM (k : Type*) [CommRing k] : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k :=
  Matrix.of fun x y => if x = y.swap then 1 else 0

/-- `q R` for the standard `U_q(sl₂)` R-matrix at `q = 2`, over `ZMod 5`. -/
def jimbo : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (ZMod 5) := Matrix.of fun x y =>
  if x = y then (if x.1 = x.2 then 4 else 2) else if x = (0, 1) ∧ y = (1, 0) then 3 else 0

/-- The inverse of `jimbo`. -/
def jimboInv : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (ZMod 5) := Matrix.of fun x y =>
  if x = y then (if x.1 = x.2 then 4 else 3) else if x = (0, 1) ∧ y = (1, 0) then 3 else 0

/-- One representation label, the fundamental representation `V = k²` of `U_q(sl₂)`. -/
abbrev jimboRep : Unit → Type := fun _ => Fin 2

/-- The one-label R-matrix family of the standard (Jimbo) `U_q(sl₂)` R-matrix on the fundamental
representation, rescaled to `q R`, at `q = 2` over `ZMod 5` (`q² = 4 ≠ 1`): invertible and a
solution of the quantum Yang–Baxter equation. -/
def jimboFamily : RMatrixFamily (ZMod 5) jimboRep where
  R _ _ := jimbo
  isUnit := by
    rintro ⟨⟩ ⟨⟩
    exact ⟨⟨jimbo, jimboInv, by decide +kernel, by decide +kernel⟩, rfl⟩
  yangBaxter := by
    rintro ⟨⟩ ⟨⟩ ⟨⟩
    dsimp only
    decide +kernel

/-- The standard `U_q(sl₂)` R-matrix, which does not satisfy the braid relation, is the R-matrix
of a family. -/
theorem exists_rMatrixFamily_jimbo :
    ∃ F : RMatrixFamily (ZMod 5) (fun _ : Unit => Fin 2), F.R () () = jimbo :=
  ⟨{ R := fun _ _ => jimbo
     isUnit := fun _ _ => ⟨⟨jimbo, jimboInv, by decide +kernel, by decide +kernel⟩, rfl⟩
     yangBaxter := fun _ _ _ => by dsimp only; decide +kernel }, rfl⟩

/-- The R-matrix `q ∑ᵢ Eᵢᵢ ⊗ Eᵢᵢ + ∑_{i ≠ j} Eᵢᵢ ⊗ Eⱼⱼ + (q - q⁻¹) ∑_{i < j} Eᵢⱼ ⊗ Eⱼᵢ` of the
vector representation of quantum `gl n` is the R-matrix of a family, for every `n`, every
commutative ring and every unit `q`. The algebra with its exchange relation
`R U₁ U₂ = U₂ U₁ R` is `FRTBialgebra`.
Catalogue: qt-def-rtt-relation-quantum-exchange-algebra. -/
theorem exists_rMatrixFamily_vectorR {k : Type*} [CommRing k] (n : ℕ) (q : kˣ) :
    ∃ F : RMatrixFamily k (fun _ : Unit => Fin n), F.R () () = ComplementaryLemmas.RTT.vectorR q :=
  ⟨⟨fun _ _ => ComplementaryLemmas.RTT.vectorR q, fun _ _ => ComplementaryLemmas.RTT.isUnit_vectorR q,
    fun _ _ _ => ComplementaryLemmas.RTT.vectorR_yangBaxter q⟩, rfl⟩

/-- `1 + P` is not a solution of the quantum Yang–Baxter equation. -/
theorem not_exists_rMatrixFamily_one_add_flip :
    ¬ ∃ F : RMatrixFamily (ZMod 5) (fun _ : Unit => Fin 2), F.R () () = 1 + flipM (ZMod 5) := by
  rintro ⟨F, hF⟩
  have h := F.yangBaxter () () ()
  simp only [hF] at h
  revert h
  decide +kernel

/-- One link between two vertices; link `b` points towards vertex `b`. -/
def segment : LinkGraph Bool Bool where
  reverse := not
  reverse_reverse := by decide
  reverse_ne := by decide
  target := id

/-- The character `m ↦ c_x^m` of `ℤ`, `c_false = 2`, `c_true = 3`. -/
def vertexChar (x : Bool) : Multiplicative ℤ →* ℚ :=
  (Units.coeHom ℚ).comp
    (zpowersHom ℚˣ (if x then Units.mk0 3 (by norm_num) else Units.mk0 2 (by norm_num)))

/-- Classical abelian gauge parameters: `H = ℚ[ℤ]`, `t = (g)`, `φ_x` the character `c_x`. -/
def charParams : QuantumGaugeParameters ℚ (MonoidAlgebra ℚ (Multiplicative ℤ)) ℚ Bool Unit where
  vertex x := MonoidAlgebra.lift ℚ ℚ (Multiplicative ℤ) (vertexChar x)
  commute _ _ _ a b := Commute.all _ _
  t := Matrix.of fun _ _ => MonoidAlgebra.single (Multiplicative.ofAdd 1) 1
  comul_t a b := by simp
  counit_t a b := by simp

/-- A non-multiplicative matrix (`t = 0`, so `ε(t) ≠ 1`) carries no gauge parameters. -/
theorem quantumGaugeParameters_t_ne_zero
    (h : QuantumGaugeParameters ℚ (MonoidAlgebra ℚ (Multiplicative ℤ)) ℚ Bool Unit) :
    h.t ≠ 0 := by
  intro ht
  have := h.counit_t () ()
  simp [ht] at this

/-- Agreement with classical gauge theory: `U(true)^h = c_false⁻¹ U(true) c_true`. -/
theorem quantumGaugeTransform_segment {A : Type*} [Ring A] [Algebra ℚ A]
    (U : Bool → Matrix Unit Unit A) :
    segment.quantumGaugeTransform ℚ charParams U true =
      (U true).map fun u => u ⊗ₜ[ℚ] (3 / 2 : ℚ) := by
  ext a b
  simp [LinkGraph.quantumGaugeTransform, charParams, vertexChar, segment, LinkGraph.source,
    Matrix.mul_apply, MonoidAlgebra.antipode_single, Algebra.TensorProduct.tmul_mul_tmul]
  norm_num

/-- The gauge action preserves orientation reversal: `U(i)^h U(-i)^h = U(i) U(-i)`. -/
theorem quantumGaugeTransform_segment_reverse {A : Type*} [Ring A] [Algebra ℚ A]
    (U : Bool → Matrix Unit Unit A) :
    segment.quantumGaugeTransform ℚ charParams U true *
        segment.quantumGaugeTransform ℚ charParams U false =
      (U true * U false).map (Algebra.TensorProduct.includeLeft (S := ℚ)) := by
  ext a b
  simp [LinkGraph.quantumGaugeTransform, charParams, vertexChar, segment, LinkGraph.source,
    Matrix.mul_apply, MonoidAlgebra.antipode_single, Algebra.TensorProduct.tmul_mul_tmul]
  norm_num

/-- Sweedler's Hopf algebra `H₄ = ⟨g, x | g² = 1, x² = 0, x g = -g x⟩` over `ℚ`; the
element `a₀ + a₁ g + a₂ x + a₃ g x` has coordinates `c₀, …, c₃`. -/
@[ext] structure Sweedler where
  /-- The coefficient of `1`. -/
  c₀ : ℚ
  /-- The coefficient of `g`. -/
  c₁ : ℚ
  /-- The coefficient of `x`. -/
  c₂ : ℚ
  /-- The coefficient of `g x`. -/
  c₃ : ℚ

namespace Sweedler

instance : Zero Sweedler := ⟨⟨0, 0, 0, 0⟩⟩
instance : One Sweedler := ⟨⟨1, 0, 0, 0⟩⟩
instance : Add Sweedler := ⟨fun a b => ⟨a.c₀ + b.c₀, a.c₁ + b.c₁, a.c₂ + b.c₂, a.c₃ + b.c₃⟩⟩
instance : Neg Sweedler := ⟨fun a => ⟨-a.c₀, -a.c₁, -a.c₂, -a.c₃⟩⟩
instance : Mul Sweedler := ⟨fun a b => ⟨a.c₀ * b.c₀ + a.c₁ * b.c₁, a.c₀ * b.c₁ + a.c₁ * b.c₀,
  a.c₀ * b.c₂ + a.c₁ * b.c₃ + a.c₂ * b.c₀ - a.c₃ * b.c₁,
  a.c₀ * b.c₃ + a.c₁ * b.c₂ - a.c₂ * b.c₁ + a.c₃ * b.c₀⟩⟩

theorem zero_def : (0 : Sweedler) = ⟨0, 0, 0, 0⟩ := rfl
theorem one_def : (1 : Sweedler) = ⟨1, 0, 0, 0⟩ := rfl
theorem add_def (a b : Sweedler) : a + b = ⟨a.c₀ + b.c₀, a.c₁ + b.c₁, a.c₂ + b.c₂, a.c₃ + b.c₃⟩ :=
  rfl
theorem neg_def (a : Sweedler) : -a = ⟨-a.c₀, -a.c₁, -a.c₂, -a.c₃⟩ := rfl
theorem mul_def (a b : Sweedler) : a * b = ⟨a.c₀ * b.c₀ + a.c₁ * b.c₁, a.c₀ * b.c₁ + a.c₁ * b.c₀,
    a.c₀ * b.c₂ + a.c₁ * b.c₃ + a.c₂ * b.c₀ - a.c₃ * b.c₁,
    a.c₀ * b.c₃ + a.c₁ * b.c₂ - a.c₂ * b.c₁ + a.c₃ * b.c₀⟩ := rfl

instance : Ring Sweedler where
  add_assoc a b c := by ext <;> simp only [add_def] <;> ring
  zero_add a := by ext <;> simp only [add_def, zero_def] <;> ring
  add_zero a := by ext <;> simp only [add_def, zero_def] <;> ring
  add_comm a b := by ext <;> simp only [add_def] <;> ring
  mul_assoc a b c := by ext <;> simp only [mul_def] <;> ring
  one_mul a := by ext <;> simp only [mul_def, one_def] <;> ring
  mul_one a := by ext <;> simp only [mul_def, one_def] <;> ring
  zero_mul a := by ext <;> simp only [mul_def, zero_def] <;> ring
  mul_zero a := by ext <;> simp only [mul_def, zero_def] <;> ring
  left_distrib a b c := by ext <;> simp only [mul_def, add_def] <;> ring
  right_distrib a b c := by ext <;> simp only [mul_def, add_def] <;> ring
  neg_add_cancel a := by ext <;> simp only [add_def, neg_def, zero_def] <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- The scalars `c ↦ c · 1`. -/
def ofRat : ℚ →+* Sweedler where
  toFun c := ⟨c, 0, 0, 0⟩
  map_one' := rfl
  map_mul' a b := by ext <;> simp only [mul_def] <;> ring
  map_zero' := rfl
  map_add' a b := by ext <;> simp only [add_def] <;> ring

instance : Algebra ℚ Sweedler :=
  ofRat.toAlgebra' fun c a => by ext <;> simp only [ofRat, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk, mul_def] <;> ring

theorem smul_def' (c : ℚ) (a : Sweedler) : c • a = ⟨c * a.c₀, c * a.c₁, c * a.c₂, c * a.c₃⟩ := by
  rw [Algebra.smul_def]
  change ofRat c * a = _
  ext <;> simp only [ofRat, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, mul_def] <;> ring

/-- The grouplike generator `g`. -/
def g : Sweedler := ⟨0, 1, 0, 0⟩

/-- The skew-primitive generator `x`. -/
def x : Sweedler := ⟨0, 0, 1, 0⟩

/-- The basis element `g x`. -/
def gx : Sweedler := ⟨0, 0, 0, 1⟩

theorem g_mul_g : g * g = 1 := by ext <;> simp [g, mul_def, one_def]
theorem g_mul_x : g * x = gx := by ext <;> simp [g, x, gx, mul_def]
theorem g_mul_gx : g * gx = x := by ext <;> simp [g, x, gx, mul_def]
theorem x_mul_g : x * g = -gx := by ext <;> simp [g, x, gx, mul_def, neg_def]
theorem x_mul_x : x * x = 0 := by ext <;> simp [x, mul_def, zero_def]
theorem x_mul_gx : x * gx = 0 := by ext <;> simp [x, gx, mul_def, zero_def]
theorem gx_mul_g : gx * g = -x := by ext <;> simp [g, x, gx, mul_def, neg_def]
theorem gx_mul_x : gx * x = 0 := by ext <;> simp [x, gx, mul_def, zero_def]
theorem gx_mul_gx : gx * gx = 0 := by ext <;> simp [gx, mul_def, zero_def]

theorem eq_sum (a : Sweedler) : a = a.c₀ • 1 + a.c₁ • g + a.c₂ • x + a.c₃ • gx := by
  ext <;> simp [smul_def', add_def, one_def, g, x, gx]

theorem linearMap_ext {M : Type*} [AddCommGroup M] [Module ℚ M] {f f' : Sweedler →ₗ[ℚ] M}
    (h₀ : f 1 = f' 1) (h₁ : f g = f' g) (h₂ : f x = f' x) (h₃ : f gx = f' gx) : f = f' :=
  LinearMap.ext fun a => by rw [eq_sum a]; simp only [map_add, map_smul, h₀, h₁, h₂, h₃]

/-- The linear map with prescribed values on `1, g, x, g x`. -/
def ofBasis {M : Type*} [AddCommGroup M] [Module ℚ M] (m₀ m₁ m₂ m₃ : M) : Sweedler →ₗ[ℚ] M where
  toFun a := a.c₀ • m₀ + a.c₁ • m₁ + a.c₂ • m₂ + a.c₃ • m₃
  map_add' a b := by simp only [add_def, add_smul]; abel
  map_smul' c a := by simp only [smul_def', smul_add, mul_smul, RingHom.id_apply]

section
variable {M : Type*} [AddCommGroup M] [Module ℚ M] (m₀ m₁ m₂ m₃ : M)
@[simp] theorem ofBasis_one : ofBasis m₀ m₁ m₂ m₃ 1 = m₀ := by simp [ofBasis, one_def]
@[simp] theorem ofBasis_g : ofBasis m₀ m₁ m₂ m₃ g = m₁ := by simp [ofBasis, g]
@[simp] theorem ofBasis_x : ofBasis m₀ m₁ m₂ m₃ x = m₂ := by simp [ofBasis, x]
@[simp] theorem ofBasis_gx : ofBasis m₀ m₁ m₂ m₃ gx = m₃ := by simp [ofBasis, gx]
end

/-- The comultiplication: `Δ g = g ⊗ g`, `Δ x = x ⊗ 1 + g ⊗ x`. -/
def comul : Sweedler →ₗ[ℚ] Sweedler ⊗[ℚ] Sweedler :=
  ofBasis (1 ⊗ₜ 1) (g ⊗ₜ g) (x ⊗ₜ 1 + g ⊗ₜ x) (gx ⊗ₜ g + 1 ⊗ₜ gx)

/-- The counit: `ε g = 1`, `ε x = 0`. -/
def counit : Sweedler →ₗ[ℚ] ℚ := ofBasis 1 1 0 0

/-- The antipode: `S g = g`, `S x = -g x`. -/
def antipode : Sweedler →ₗ[ℚ] Sweedler := ofBasis 1 g (-gx) x

instance : Coalgebra ℚ Sweedler where
  comul := comul
  counit := counit
  coassoc := linearMap_ext (by simp [comul])
    (by simp [comul]) (by simp [comul, tmul_add, add_tmul]; abel)
    (by simp [comul, tmul_add, add_tmul]; abel)
  rTensor_counit_comp_comul := linearMap_ext (by simp [comul, counit])
    (by simp [comul, counit]) (by simp [comul, counit]) (by simp [comul, counit])
  lTensor_counit_comp_comul := linearMap_ext (by simp [comul, counit])
    (by simp [comul, counit]) (by simp [comul, counit]) (by simp [comul, counit])

theorem comul_apply (a : Sweedler) : Coalgebra.comul (R := ℚ) a = comul a := rfl
theorem counit_apply (a : Sweedler) : Coalgebra.counit (R := ℚ) a = counit a := rfl

theorem linearMap_ext₂ {M : Type*} [AddCommGroup M] [Module ℚ M]
    {f f' : Sweedler →ₗ[ℚ] Sweedler →ₗ[ℚ] M}
    (h : ∀ a ∈ ({1, g, x, gx} : Set Sweedler), ∀ b ∈ ({1, g, x, gx} : Set Sweedler),
      f a b = f' a b) : f = f' := by
  refine linearMap_ext ?_ ?_ ?_ ?_ <;>
    refine linearMap_ext ?_ ?_ ?_ ?_ <;> exact h _ (by simp) _ (by simp)

instance : Bialgebra ℚ Sweedler where
  counit_one := by simp [counit_apply, counit]
  mul_compr₂_counit := linearMap_ext₂ fun a ha b hb => by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
      simp [counit_apply, counit, g_mul_g, g_mul_x, g_mul_gx, x_mul_g, x_mul_x, x_mul_gx,
        gx_mul_g, gx_mul_x, gx_mul_gx]
  comul_one := by simp [comul_apply, comul, Algebra.TensorProduct.one_def]
  mul_compr₂_comul := linearMap_ext₂ fun a ha b hb => by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
      simp [comul_apply, comul, g_mul_g, g_mul_x, g_mul_gx, x_mul_g, x_mul_x, x_mul_gx,
        gx_mul_g, gx_mul_x, gx_mul_gx, mul_add, neg_tmul, tmul_neg] <;> abel

instance : HopfAlgebra ℚ Sweedler where
  antipode := antipode
  mul_antipode_rTensor_comul := linearMap_ext (by simp [antipode, Algebra.TensorProduct.one_def])
    (by simp [comul_apply, comul, counit_apply, counit, antipode, g_mul_g])
    (by simp [comul_apply, comul, counit_apply, counit, antipode, g_mul_x])
    (by simp [comul_apply, comul, counit_apply, counit, antipode, x_mul_g])
  mul_antipode_lTensor_comul := linearMap_ext (by simp [antipode, Algebra.TensorProduct.one_def])
    (by simp [comul_apply, comul, counit_apply, counit, antipode, g_mul_g])
    (by simp [comul_apply, comul, counit_apply, counit, antipode, g_mul_gx])
    (by simp [comul_apply, comul, counit_apply, counit, antipode, gx_mul_g])

theorem antipode_g : HopfAlgebra.antipode ℚ g = g := by
  simp [HopfAlgebra.antipode, Sweedler.antipode]

theorem antipode_x : HopfAlgebra.antipode ℚ x = -gx := by
  simp [HopfAlgebra.antipode, Sweedler.antipode]

end Sweedler

/-- Noncommutative gauge parameters: `H = H₄` (Sweedler), `B = H₄ ⊗ H₄` with `φ_false`,
`φ_true` the two tensor inclusions, and the multiplicative matrix `t = !![g, x; 0, 1]`. -/
def sweedlerParams :
    QuantumGaugeParameters ℚ Sweedler (Sweedler ⊗[ℚ] Sweedler) Bool (Fin 2) where
  vertex v := if v then Algebra.TensorProduct.includeRight else Algebra.TensorProduct.includeLeft
  commute v w hvw a b := by
    cases v <;> cases w <;> simp at hvw ⊢ <;>
      simp [Commute, SemiconjBy, Algebra.TensorProduct.tmul_mul_tmul]
  t := !![Sweedler.g, Sweedler.x; 0, 1]
  comul_t a b := by
    fin_cases a <;> fin_cases b <;>
      simp [Sweedler.comul_apply, Sweedler.comul, Fin.sum_univ_two,
        Algebra.TensorProduct.one_def, add_comm]
  counit_t a b := by
    fin_cases a <;> fin_cases b <;> simp [Sweedler.counit_apply, Sweedler.counit]

/-- The gauge parameter algebra of `sweedlerParams` is neither commutative nor cocommutative:
`g x ≠ x g` and `Δ x ≠ τ (Δ x)`. -/
theorem sweedler_mul_ne_and_comul_ne : Sweedler.g * Sweedler.x ≠ Sweedler.x * Sweedler.g ∧
    Coalgebra.comul (R := ℚ) Sweedler.x ≠
      TensorProduct.comm ℚ _ _ (Coalgebra.comul (R := ℚ) Sweedler.x) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := congrArg Sweedler.c₃ h
    norm_num [Sweedler.g, Sweedler.x, Sweedler.mul_def] at this
  · have := congrArg (LinearMap.mul' ℚ ℚ ∘ₗ
      TensorProduct.map (Sweedler.ofBasis 0 0 1 0) (Sweedler.ofBasis 1 0 0 0)) h
    simp [Sweedler.comul_apply, Sweedler.comul] at this

/-- The order `U(i)^h = h(s i)⁻¹ U(i) h(t i)` (2.49): with `h(false)⁻¹ = φ_false(S t)`,
`S t = !![g, -g x; 0, 1]`, on the left and `h(true) = φ_true(t)` on the right, the `(0, 1)` entry
of `U(true)^h` is `U₀₀ ⊗ g ⊗ x + U₀₁ ⊗ g ⊗ 1 - U₁₀ ⊗ gx ⊗ x - U₁₁ ⊗ gx ⊗ 1` (the reversed order
`h(t) U h(s)⁻¹` or the transposed inverse give other entries). -/
theorem quantumGaugeTransform_segment_sweedler {A : Type*} [Ring A] [Algebra ℚ A]
    (U : Bool → Matrix (Fin 2) (Fin 2) A) :
    segment.quantumGaugeTransform ℚ sweedlerParams U true 0 1 =
      U true 0 0 ⊗ₜ (Sweedler.g ⊗ₜ Sweedler.x) + U true 0 1 ⊗ₜ (Sweedler.g ⊗ₜ 1) -
        U true 1 0 ⊗ₜ (Sweedler.gx ⊗ₜ Sweedler.x) - U true 1 1 ⊗ₜ (Sweedler.gx ⊗ₜ 1) := by
  simp [LinkGraph.quantumGaugeTransform, sweedlerParams, segment, LinkGraph.source,
    Matrix.mul_apply, Fin.sum_univ_two, Sweedler.antipode_g, Sweedler.antipode_x,
    Algebra.TensorProduct.tmul_mul_tmul, add_mul, neg_tmul, tmul_neg]
  abel

/-- The test functions `(c₀, c₁)` (one colour) for the point mass on `Unit`. -/
abbrev diracField (c₀ c₁ : ℝ) : Fin 2 → Unit → Lp ℝ 2 (Measure.dirac ()) :=
  ![fun _ => Lp.const 2 (Measure.dirac ()) c₀, fun _ => Lp.const 2 (Measure.dirac ()) c₁]

/-- The smeared field `A(f)` in the quantized gauge field of the point mass at level `1`. -/
abbrev diracGen (f : Fin 2 → Unit → Lp ℝ 2 (Measure.dirac ())) :
    GaugeFieldCCR (ι := Unit) (Measure.dirac ()) 1 :=
  RingQuot.mkAlgHom ℝ _ (TensorAlgebra.ι ℝ f)

/-- Test for the quantized gauge field: a point mass, one colour, level `k = 1`, and the test
functions `f = (1, 0)`, `g = (0, 1)`. From (2.25), `[A(f), A(g)] = -(2π/k)(f₀g₁ - f₁g₀)
= -2π`; in the Schrödinger representation `A(f) = x`, `A(g) = 2π d/dx` the commutator acts as
`x · 2πp' - 2π(xp)' = -2πp`. So the commutator maps to `-2π · 1`. A commutative or collapsed
algebra (commutator `0`, or no map to a nontrivial algebra) fails, and so does the flipped sign
(`+2π`).
Catalogue: qt-def-quantization-of-the-gauge-field-poisson-bracket. -/
theorem gaugeFieldCCR_dirac_schrodinger_commutator :
    ∃ φ : GaugeFieldCCR (ι := Unit) (Measure.dirac ()) 1 →ₐ[ℝ] Module.End ℝ ℝ[X],
      φ (diracGen (diracField 1 0) * diracGen (diracField 0 1) -
          diracGen (diracField 0 1) * diracGen (diracField 1 0)) = -(2 * Real.pi) • 1 := by
  obtain ⟨φ, hφ⟩ := gaugeFieldCCR_schrodinger 1
  refine ⟨φ, ?_⟩
  simp only [diracGen, map_sub, map_mul, hφ]
  refine LinearMap.ext fun p => ?_
  simp [schrodinger, evalUnit, derivative_mul]

/-- The deformation parameter for `SU(3)` (`h^∨ = 3`) at level `k = 2`. From
`h = 2π/(k + h^∨)`: `h = 2π/5`. Without the one-loop shift one gets `π`; a constant, zero or unit
default gives neither.
Catalogue: qt-con-deformation-parameter-of-the-quantum-symmetry. -/
theorem deformationParameter_su3_two :
    ChernSimons.deformationParameter 2 3 = 2 * Real.pi / 5 := by
  norm_num [ChernSimons.deformationParameter]

/-- Test for `q`: `SU(2)` (`h^∨ = 2`) at level `2`. `h = 2π/4 = π/2`, so
`q = e^{iπ/2} = i`. Dropping the factor `i` gives the real `e^{π/2}`, dropping the shift gives
`e^{iπ} = -1`; neither `0` nor `1` is `i`.
Catalogue: qt-con-quantum-symmetry-algebra-of-the-lattice-chern-simons-gauge-f. -/
theorem quantumParameter_su2_two : ChernSimons.quantumParameter 2 2 = Complex.I := by
  have h : ChernSimons.deformationParameter 2 2 = Real.pi / 2 := by
    norm_num [ChernSimons.deformationParameter]
    ring
  rw [ChernSimons.quantumParameter, h, mul_comm]
  push_cast
  exact Complex.exp_pi_div_two_mul_I

/-- Test for the quantum gauge transformation: on `segment` the link `false` runs from vertex
`true` to vertex `false`; with the classical abelian parameters `charParams` (`h(false) = 2`,
`h(true) = 3`) and the constant link matrix `(5)`, (2.49) gives
`U(false)^h = h(true)⁻¹ U h(false) = 5 ⊗ (1/3 · 2) = 5 ⊗ 2/3`. Dropping the antipode gives
`5 ⊗ 6`, the reversed order `5 ⊗ 3/2`, the identity `5 ⊗ 1`.
Catalogue: qt-def-noncommutative-quantum-group-valued-lattice-gauge-transforma. -/
theorem quantumGaugeTransform_segment_false :
    segment.quantumGaugeTransform ℚ charParams (fun _ => Matrix.of fun _ _ => (5 : ℚ))
      false () () = (5 : ℚ) ⊗ₜ[ℚ] (2 / 3 : ℚ) := by
  simp [LinkGraph.quantumGaugeTransform, charParams, vertexChar, segment, LinkGraph.source,
    Matrix.mul_apply, MonoidAlgebra.antipode_single, Algebra.TensorProduct.tmul_mul_tmul]
  norm_num

/-- At the edge `k + h^∨ = 0` (level `0`, no shift) the deformation parameter is the junk value
`2π/0 = 0`; the source's regime, `k` a positive integer, excludes it.
Catalogue: qt-con-deformation-parameter-of-the-quantum-symmetry. -/
theorem deformationParameter_zero_zero : ChernSimons.deformationParameter 0 0 = 0 := by
  simp [ChernSimons.deformationParameter]

/-- At the same edge `q` is the junk value `e^0 = 1`, a root of unity of no positive order
`k + h^∨`.
Catalogue: qt-con-quantum-symmetry-algebra-of-the-lattice-chern-simons-gauge-f. -/
theorem quantumParameter_zero_zero : ChernSimons.quantumParameter 0 0 = 1 := by
  simp [ChernSimons.quantumParameter, deformationParameter_zero_zero]

/-- A square matrix over `A` that reduces to `1` under a local ring map `f : A →+* B` is a unit:
its determinant maps to `1`. For `A = k₀⟦h⟧` and `f` the constant coefficient (a local map) this
is the source's `R = 1 + hr + …` (2.36): such an `R` is invertible.
Catalogue: qt-def-rtt-relation-quantum-exchange-algebra. -/
theorem isUnit_of_map_eq_one {A B n : Type*} [CommRing A] [CommRing B] [Fintype n]
    [DecidableEq n] (f : A →+* B) [IsLocalHom f] (M : Matrix n n A) (hM : M.map f = 1) :
    IsUnit M := by
  rw [Matrix.isUnit_iff_isUnit_det]
  refine isUnit_of_map_unit f _ ?_
  rw [RingHom.map_det, RingHom.mapMatrix_apply, hM, Matrix.det_one]
  exact isUnit_one

/-- The source's family inhabits `RMatrixFamily`: a family `R_{IJ}` over `A` that reduces to `1`
under a local ring map (over `k₀⟦h⟧`: `R_{IJ} = 1 + h r_{IJ} + …`) and solves the quantum
Yang–Baxter equation for every triple of labels is an R-matrix family; invertibility comes free.
Catalogue: qt-def-rtt-relation-quantum-exchange-algebra. -/
theorem exists_rMatrixFamily_of_map_eq_one {A B ι : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) [IsLocalHom f] (n : ι → Type*) [∀ I, Fintype (n I)] [∀ I, DecidableEq (n I)]
    (R : ∀ I J, Matrix (n I × n J) (n I × n J) A) (hR : ∀ I J, (R I J).map f = 1)
    (hYB : ∀ I J K : ι,
      let R₁₂ : Matrix (n I × n J × n K) (n I × n J × n K) A :=
        .of fun x y => R I J (x.1, x.2.1) (y.1, y.2.1) * (1 : Matrix (n K) (n K) A) x.2.2 y.2.2
      let R₁₃ : Matrix (n I × n J × n K) (n I × n J × n K) A :=
        .of fun x y => R I K (x.1, x.2.2) (y.1, y.2.2) * (1 : Matrix (n J) (n J) A) x.2.1 y.2.1
      let R₂₃ : Matrix (n I × n J × n K) (n I × n J × n K) A :=
        .of fun x y => R J K x.2 y.2 * (1 : Matrix (n I) (n I) A) x.1 y.1
      R₁₂ * R₁₃ * R₂₃ = R₂₃ * R₁₃ * R₁₂) :
    ∃ F : RMatrixFamily A n, F.R = R :=
  ⟨⟨R, fun I J => isUnit_of_map_eq_one f (R I J) (hR I J), hYB⟩, rfl⟩

/-- A square matrix over `k₀⟦h⟧` whose constant coefficients form the identity (the source's
`R = 1 + hr + …`, (2.36)) is invertible over `k₀⟦h⟧`: the invertibility that the docstring of
`RMatrixFamily` takes from (2.36).
Catalogue: qt-def-rtt-relation-quantum-exchange-algebra. -/
theorem isUnit_of_constantCoeff_eq_one {k₀ m : Type*} [CommRing k₀] [Fintype m] [DecidableEq m]
    (R : Matrix m m (PowerSeries k₀)) (h : R.map PowerSeries.constantCoeff = 1) : IsUnit R :=
  haveI : IsLocalHom (PowerSeries.constantCoeff (R := k₀)) :=
    ⟨fun _ ha => PowerSeries.isUnit_iff_constantCoeff.mpr ha⟩
  isUnit_of_map_eq_one _ R h

/-- The antipode inverts the multiplicative matrix `t` of quantum gauge parameters:
`(S t) t = t (S t) = 1`, from `Δ t_{ab} = ∑_c t_{ac} ⊗ t_{cb}`, `ε t_{ab} = δ_{ab}` and the
antipode axioms.
Catalogue: qt-def-noncommutative-quantum-group-valued-lattice-gauge-transforma. -/
theorem quantumGaugeParameters_antipode_mul_t {k H B V n : Type*} [CommRing k] [Semiring H]
    [HopfAlgebra k H] [Semiring B] [Algebra k B] [Fintype n] [DecidableEq n]
    (h : QuantumGaugeParameters k H B V n) :
    h.t.map (HopfAlgebra.antipode k) * h.t = 1 ∧ h.t * h.t.map (HopfAlgebra.antipode k) = 1 := by
  constructor <;> ext a b <;> simp only [Matrix.mul_apply, Matrix.map_apply]
  · have e := HopfAlgebra.sum_antipode_mul_eq_algebraMap_counit (R := k)
      (⟨Finset.univ, fun c => h.t a c, fun c => h.t c b, (h.comul_t a b).symm⟩ :
        Coalgebra.Repr k (h.t a b) n)
    rw [e, h.counit_t, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp only [map_one, map_zero]
  · have e := HopfAlgebra.sum_mul_antipode_eq_algebraMap_counit (R := k)
      (⟨Finset.univ, fun c => h.t a c, fun c => h.t c b, (h.comul_t a b).symm⟩ :
        Coalgebra.Repr k (h.t a b) n)
    rw [e, h.counit_t, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp only [map_one, map_zero]

/-- The docstring's `h(x)⁻¹ = φ_x(S t)` at each vertex: `φ_x(S t) φ_x(t) = φ_x(t) φ_x(S t) = 1`.
Catalogue: qt-def-noncommutative-quantum-group-valued-lattice-gauge-transforma. -/
theorem quantumGaugeParameters_vertex_antipode_mul_t {k H B V n : Type*} [CommRing k]
    [Semiring H] [HopfAlgebra k H] [Semiring B] [Algebra k B] [Fintype n] [DecidableEq n]
    (h : QuantumGaugeParameters k H B V n) (x : V) :
    h.t.map (fun a => h.vertex x (HopfAlgebra.antipode k a)) * h.t.map (h.vertex x) = 1 ∧
      h.t.map (h.vertex x) * h.t.map (fun a => h.vertex x (HopfAlgebra.antipode k a)) = 1 := by
  obtain ⟨h₁, h₂⟩ := quantumGaugeParameters_antipode_mul_t h
  have e₁ := congrArg (fun M => M.map (h.vertex x : H →+* B)) h₁
  have e₂ := congrArg (fun M => M.map (h.vertex x : H →+* B)) h₂
  simp only [Matrix.map_mul, Matrix.map_map, Matrix.map_one _ (map_zero _) (map_one _)] at e₁ e₂
  exact ⟨e₁, e₂⟩

end LatticeExchangeSanity
