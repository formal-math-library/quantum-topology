import Canon.Geometry.Manifold.VectorBundle.Connection
import Mathlib.Topology.Instances.AddCircle.Defs

noncomputable section

namespace ConnectionSanity

open Bundle
open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V]

/-- A complex connection is `ℂ`-linear: `∇(c s) = c ∇(s)` for a constant `c ∈ ℂ`. -/
theorem complexCov_smul_const [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
    [∀ x, ContinuousSMul ℂ (V x)] (cov : ComplexCovariantDerivative I F V)
    {σ : Π x : M, V x} {x : M} (hσ : MDiffAt (T% σ) x) (c : ℂ) :
    cov.toFun ((fun _ : M => c) • σ) x = c • cov.toFun σ x := by
  ext v
  simp [cov.leibniz_complex (f := fun _ : M => c) hσ mdifferentiableAt_const, mvfderiv_const]

/-- Degenerate case: over a zero-dimensional base every covariant derivative on a bundle with
complex fibres is the underlying real connection of a complex connection (both sides of the
complex Leibniz rule are maps out of the zero tangent space). -/
theorem exists_complexCov_of_subsingleton [Subsingleton E] [∀ x, Module ℂ (V x)]
    [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
    (cov : CovariantDerivative I F V) :
    ∃ ccov : ComplexCovariantDerivative I F V, ccov.toCovariantDerivative = cov :=
  ⟨{ toCovariantDerivative := cov
     leibniz_complex := fun _ _ => by
       refine ContinuousLinearMap.ext fun v => ?_
       rw [show v = (0 : TangentSpace I _) from Subsingleton.elim (α := E) v 0, map_zero,
         map_zero] }, rfl⟩

end General

section Pullback

/-- Pulling a section back along the identity gives the section back. -/
theorem pullbackSection_id {M : Type*} {V : M → Type*} [∀ x, AddCommGroup (V x)]
    (σ : Π x : M, V x) : pullbackSection (V := V) id σ = σ := rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]

/-- Pulling a twisted section back along the identity gives it back (`d id = id`). -/
theorem pullbackOneForm_id [∀ x, IsTopologicalAddGroup (V x)]
    (θ : Π x : M, TangentSpace I x →L[ℝ] V x) : pullbackOneForm I I id θ = θ := by
  funext x
  show (θ (id x)).comp (mfderiv I I id x) = θ x
  rw [mfderiv_id]
  exact ContinuousLinearMap.comp_id _

/-- `g^*(α ⊗ s) = g^* α ⊗ g^* s` for a real 1-form `α` and a section `s`. -/
theorem pullbackOneForm_smulRight [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    (g : M' → M) (α : Π x : M, TangentSpace I x →L[ℝ] ℝ) (σ : Π x : M, V x) (x' : M') :
    pullbackOneForm I I' g (fun x => (α x).smulRight (σ x)) x' =
      ((α (g x')).comp (mfderiv I' I g x')).smulRight (σ (g x')) := by
  ext v
  rfl

section Maps

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

omit [TopologicalSpace M] [∀ x, TopologicalSpace (V x)] [TopologicalSpace M'] in
/-- `g^*` is linear over `g^*`: `g^*(f s) = (f ∘ g) g^* s` for a real function `f` on `M`. -/
theorem pullbackSection_smul (g : M' → M) (f : M → ℝ) (σ : Π x : M, V x) :
    pullbackSection g (f • σ) = (f ∘ g) • pullbackSection g σ := rfl

omit [∀ x, AddCommGroup (V x)] [TopologicalSpace M] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace M'] in
/-- Functoriality on sections: `(g ∘ h)^* = h^* ∘ g^*`. -/
theorem pullbackSection_comp {M'' : Type*} (g : M' → M) (h : M'' → M') (σ : Π x : M, V x) :
    (pullbackSection (g ∘ h) σ : Π x'', V (g (h x''))) =
      pullbackSection h (pullbackSection g σ) := rfl

/-- Degenerate case: a constant map pulls every twisted section back to `0` (`d(const) = 0`). -/
theorem pullbackOneForm_const [∀ x, IsTopologicalAddGroup (V x)]
    (θ : Π x : M, TangentSpace I x →L[ℝ] V x) (m : M) (x' : M') :
    pullbackOneForm I I' (fun _ => m) θ x' = 0 := by
  simp only [pullbackOneForm, mfderiv_const, ContinuousLinearMap.comp_zero]
  rfl

end Maps

end Pullback

section Trivial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- On a normed space, `mvfderiv` is the Fréchet derivative. -/
theorem mvfderiv_modelSpace {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (g : E → G)
    (x : E) : mvfderiv 𝓘(ℝ, E) g x = fderiv ℝ g x := by
  ext v
  show NormedSpace.fromTangentSpace (g x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, G) g x v) = _
  rw [mfderiv_eq_fderiv]
  rfl

/-- A section of `E × F` differentiable as a section is differentiable as a map. -/
theorem differentiableAt_of_mdiff {σ : Π x : E, Trivial E F x} {x : E}
    (h : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F))
      (fun y => TotalSpace.mk' F y (σ y)) x) :
    DifferentiableAt ℝ (σ : E → F) x := by
  have h' := (mdifferentiableAt_section _ σ).1 h
  exact mdifferentiableAt_iff_differentiableAt.1 h'

/-- A smooth section of `E × F` is a smooth map `E → F`. -/
theorem contDiffAt_of_contMDiff {σ : Π x : E, Trivial E F x}
    (h : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ (fun y => TotalSpace.mk' F y (σ y)))
    (x : E) : ContDiffAt ℝ ∞ (σ : E → F) x := by
  have h' := (contMDiffAt_section x).1 (h x)
  exact contMDiffAt_iff_contDiffAt.1 h'

/-- The trivial connection `d` on the product bundle `E × F` over the normed space `E`:
`(∇ s)(x) = Ds(x)`. -/
def trivialCov : CovariantDerivative 𝓘(ℝ, E) F (Trivial E F) where
  toFun σ x := (fderiv ℝ (σ : E → F) x : E →L[ℝ] F)
  isCovariantDerivativeOnUniv :=
    { add := fun hσ hσ' _ => by
        have h := fderiv_add (differentiableAt_of_mdiff hσ) (differentiableAt_of_mdiff hσ')
        exact h
      leibniz := fun hσ hg _ => by
        rw [mvfderiv_modelSpace]
        have h := fderiv_smul (mdifferentiableAt_iff_differentiableAt.1 hg)
          (differentiableAt_of_mdiff hσ)
        exact h }

/-- `d` is a complex connection on the trivial line bundle `E × ℂ`: the Leibniz rule
`d(f s) = df ⊗ s + f ds` holds for complex-valued `f`. -/
theorem exists_trivialComplexCov :
    ∃ cov : ComplexCovariantDerivative 𝓘(ℝ, E) ℂ (Trivial E ℂ),
      cov.toCovariantDerivative = trivialCov :=
  ⟨{ toCovariantDerivative := trivialCov
     leibniz_complex := fun hσ hf => by
       rw [mvfderiv_modelSpace]
       have h := fderiv_smul (mdifferentiableAt_iff_differentiableAt.1 hf)
         (differentiableAt_of_mdiff hσ)
       exact h }, rfl⟩

variable (E) in
/-- The trivial connection `d` on the trivial complex line bundle `E × ℂ` over `E`, as a complex
connection: `toCovariantDerivative` is `trivialCov`, the Leibniz rule is `fderiv_smul`. -/
def trivialComplexCov : ComplexCovariantDerivative 𝓘(ℝ, E) ℂ (Trivial E ℂ) where
  toCovariantDerivative := trivialCov
  leibniz_complex := fun hσ hf => by
    rw [mvfderiv_modelSpace]
    have h := fderiv_smul (mdifferentiableAt_iff_differentiableAt.1 hf)
      (differentiableAt_of_mdiff hσ)
    exact h

/-- `trivialComplexCov` is the trivial connection `d`. -/
theorem trivialComplexCov_toCovariantDerivative :
    (trivialComplexCov E).toCovariantDerivative = trivialCov := rfl

/-- The trivial connection `d` on the trivial complex line bundle `ℂ × ℂ` over the plane `ℂ`
(a real 2-manifold): `∇ s = ds`, with `∇(f s) = df ⊗ s + f ds` for complex-valued `f`.
 -/
def trivialComplexCovPlane : ComplexCovariantDerivative 𝓘(ℝ, ℂ) ℂ (Trivial ℂ ℂ) :=
  trivialComplexCov ℂ

end Trivial

section NotComplex

/-- The real 1-form `dt ⊗ conj` with values in `End_ℝ(ℂ)` on the trivial line bundle `ℝ × ℂ`:
`(s, t) ↦ t · s̄`. Used for the exclusion below. -/
def dtConjOneForm : Π x : ℝ, Trivial ℝ ℂ x →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] Trivial ℝ ℂ x :=
  fun _ => (ContinuousLinearMap.lsmul ℝ ℝ).flip.comp Complex.conjCLE.toContinuousLinearMap

/-- The real connection `d + dt ⊗ conj` on the trivial complex line bundle `ℝ × ℂ`. -/
def conjCov : CovariantDerivative 𝓘(ℝ, ℝ) ℂ (Trivial ℝ ℂ) :=
  (trivialCov (E := ℝ) (F := ℂ)).addOneForm dtConjOneForm

/-- `(∇ s)(x)(t) = Ds(x)(t) + t · conj(s(x))` for `∇ = d + dt ⊗ conj`. -/
theorem conjCov_apply (σ : Π x : ℝ, Trivial ℝ ℂ x) (x : ℝ) (t : ℝ) :
    conjCov σ x t = fderiv ℝ (σ : ℝ → ℂ) x t + t • (starRingEnd ℂ) (σ x) := rfl

/-- Exclusion: the real connection `d + dt ⊗ conj` on `ℝ × ℂ` does not commute with `i`, so it is
the underlying real connection of no complex connection. -/
theorem not_exists_complexCov_conjCov :
    ¬ ∃ cov : ComplexCovariantDerivative 𝓘(ℝ, ℝ) ℂ (Trivial ℝ ℂ),
      cov.toCovariantDerivative = conjCov := by
  rintro ⟨cov, hc⟩
  have h := complexCov_smul_const cov (σ := fun _ : ℝ => (1 : ℂ)) (x := 0) ?_ Complex.I
  · have e : cov.toFun = conjCov := by rw [← hc]
    have h1 : conjCov ((fun _ : ℝ => Complex.I) • fun _ : ℝ => (1 : ℂ)) 0 (1 : ℝ) =
        Complex.I • conjCov (fun _ : ℝ => (1 : ℂ)) 0 (1 : ℝ) := by
      rw [← e]
      exact congrArg (fun L => L (1 : ℝ)) h
    rw [conjCov_apply, conjCov_apply] at h1
    have hf : ((fun _ : ℝ => Complex.I) • fun _ : ℝ => (1 : ℂ)) = fun _ : ℝ => Complex.I := by
      funext y
      simp
    rw [hf] at h1
    simp at h1
    have := congrArg Complex.im h1
    norm_num at this
  · rw [mdifferentiableAt_section]
    simp only [Trivial.fiberBundle_trivializationAt', Trivial.trivialization_apply]
    exact mdifferentiableAt_const

end NotComplex

section FlatBundle

variable {X : Type*} [TopologicalSpace X] {x₀ : X} {n : ℕ}

open UniversalCover

/-- In `ξ_ρ`, `[λ·z, ρ(λ) v] = [z, v]`: deck transformations act on `X̃` and `ρ` on `ℝⁿ`. -/
theorem flatBundle_mk_loopTrans
    (ρ : FundamentalGroup.Concat X x₀ →* Matrix.SpecialLinearGroup (Fin n) ℝ)
    (g : FundamentalGroup.Concat X x₀) (z : UniversalCover X x₀) (v : Fin n → ℝ) :
    FlatBundle.mk ρ (loopTrans g z, Matrix.SpecialLinearGroup.toLin' (ρ g) v) =
      FlatBundle.mk ρ (z, v) :=
  (Quot.sound ⟨g, rfl⟩).symm

/-- For the trivial representation the fibre coordinate survives the quotient: distinct vectors
over the same point of `X̃` stay distinct in `ξ_1`. -/
theorem flatBundle_one_mk_injective (z : UniversalCover X x₀) {v w : Fin n → ℝ}
    (h : FlatBundle.mk (1 : FundamentalGroup.Concat X x₀ →* Matrix.SpecialLinearGroup (Fin n) ℝ)
      (z, v) = FlatBundle.mk 1 (z, w)) : v = w := by
  have key := congrArg (Quot.lift (fun a : UniversalCover X x₀ × (Fin n → ℝ) => a.2)
    (by rintro _ _ ⟨g, rfl⟩; simp)) h
  exact key

/-- `loopTrans` is unital, `1·z = z`. -/
theorem loopTrans_one_apply (z : UniversalCover X x₀) : loopTrans 1 z = z := by
  obtain ⟨y, c⟩ := z
  show (⟨y, (Path.Homotopic.Quotient.refl x₀).trans c⟩ : UniversalCover X x₀) = ⟨y, c⟩
  rw [Path.Homotopic.Quotient.refl_trans]

/-- `loopTrans` is a left action, `(g h)·z = g·(h·z)`. -/
theorem loopTrans_mul_apply (g h : FundamentalGroup.Concat X x₀) (z : UniversalCover X x₀) :
    loopTrans (g * h) z = loopTrans g (loopTrans h z) := by
  obtain ⟨y, c⟩ := z
  show (⟨y, ((FundamentalGroup.toPath g.unop).trans (FundamentalGroup.toPath h.unop)).trans c⟩ :
      UniversalCover X x₀) = ⟨y, (FundamentalGroup.toPath g.unop).trans
        ((FundamentalGroup.toPath h.unop).trans c)⟩
  rw [Path.Homotopic.Quotient.trans_assoc]

/-- Deck transformations act freely, `g·z = z` only for `g = 1`. -/
theorem eq_one_of_loopTrans_eq (g : FundamentalGroup.Concat X x₀) (z : UniversalCover X x₀)
    (h : loopTrans g z = z) : g = 1 := by
  obtain ⟨y, c⟩ := z
  have h2 : (⟨y, (FundamentalGroup.toPath g.unop).trans c⟩ :
      Σ y : X, Path.Homotopic.Quotient x₀ y) = ⟨y, c⟩ := h
  have h' : (FundamentalGroup.toPath g.unop).trans c = c := eq_of_heq (Sigma.mk.inj h2).2
  have h3 : FundamentalGroup.toPath g.unop = Path.Homotopic.Quotient.refl x₀ := by
    calc FundamentalGroup.toPath g.unop
        = (FundamentalGroup.toPath g.unop).trans (c.trans c.symm) := by simp
      _ = ((FundamentalGroup.toPath g.unop).trans c).trans c.symm := by
        rw [Path.Homotopic.Quotient.trans_assoc]
      _ = Path.Homotopic.Quotient.refl x₀ := by rw [h', Path.Homotopic.Quotient.trans_symm]
  exact MulOpposite.unop_injective h3

/-- `toLin' (ρ g)` composes as `ρ` multiplies. -/
theorem toLin'_rho_mul (ρ : FundamentalGroup.Concat X x₀ →* Matrix.SpecialLinearGroup (Fin n) ℝ)
    (g h : FundamentalGroup.Concat X x₀) (v : Fin n → ℝ) :
    Matrix.SpecialLinearGroup.toLin' (ρ g) (Matrix.SpecialLinearGroup.toLin' (ρ h) v) =
      Matrix.SpecialLinearGroup.toLin' (ρ (g * h)) v := by
  rw [map_mul, map_mul, LinearEquiv.mul_apply]

/-- The relation of `ξ_ρ` is an equivalence relation (the orbits of a group action). -/
theorem flatBundle_rel_equivalence
    (ρ : FundamentalGroup.Concat X x₀ →* Matrix.SpecialLinearGroup (Fin n) ℝ) :
    Equivalence (FlatBundle.Rel ρ) where
  refl a := ⟨1, Prod.ext (loopTrans_one_apply a.1).symm (by rw [map_one, map_one]; rfl)⟩
  symm := by
    rintro a b ⟨g, rfl⟩
    refine ⟨g⁻¹, Prod.ext ?_ ?_⟩
    · show a.1 = loopTrans g⁻¹ (loopTrans g a.1)
      rw [← loopTrans_mul_apply, inv_mul_cancel, loopTrans_one_apply]
    · show a.2 = _
      rw [toLin'_rho_mul, inv_mul_cancel, map_one, map_one]
      rfl
  trans := by
    rintro a b c ⟨g, rfl⟩ ⟨h, rfl⟩
    refine ⟨h * g, Prod.ext ?_ ?_⟩
    · exact (loopTrans_mul_apply h g a.1).symm
    · exact toLin'_rho_mul ρ h g a.2

/-- The fibre coordinate survives the quotient for every `ρ`: `[z, v] = [z, w]` in `ξ_ρ` only
for `v = w` (`π₁` acts freely on `X̃`). -/
theorem flatBundle_mk_injective
    (ρ : FundamentalGroup.Concat X x₀ →* Matrix.SpecialLinearGroup (Fin n) ℝ)
    (z : UniversalCover X x₀) {v w : Fin n → ℝ}
    (h : FlatBundle.mk ρ (z, v) = FlatBundle.mk ρ (z, w)) : v = w := by
  obtain ⟨g, hg⟩ := (flatBundle_rel_equivalence ρ).eqvGen_iff.1 (Quot.eqvGen_exact h)
  have hg1 : g = 1 := eq_one_of_loopTrans_eq g z (congrArg Prod.fst hg).symm
  subst hg1
  have := congrArg Prod.snd hg
  simp only [map_one] at this
  exact this.symm

/-- The point `[z, v]` of the fibre over `p(z)` has coordinate `v` at `z`: `[z, v] ↦ v`. -/
theorem fiberMk_apply_self
    (ρ : FundamentalGroup.Concat X x₀ →* Matrix.SpecialLinearGroup (Fin n) ℝ)
    (z : UniversalCover X x₀) (v : Fin n → ℝ) :
    (FlatBundle.Fiber.mk ρ z v : FlatBundle.fiberSubmodule ρ z.proj).1 z.2 = v := by
  show Matrix.SpecialLinearGroup.toLin'
    (ρ (MulOpposite.op (FundamentalGroup.fromPath (z.2.trans z.2.symm)))) v = v
  rw [Path.Homotopic.Quotient.trans_symm]
  show Matrix.SpecialLinearGroup.toLin' (ρ 1) v = v
  rw [map_one, map_one]
  rfl

/-- Linearity of the fibre coordinate: `[z, v] + [z, w] = [z, v + w]`. -/
theorem fiberMk_add (ρ : FundamentalGroup.Concat X x₀ →* Matrix.SpecialLinearGroup (Fin n) ℝ)
    (z : UniversalCover X x₀) (v w : Fin n → ℝ) :
    FlatBundle.Fiber.mk ρ z v + FlatBundle.Fiber.mk ρ z w = FlatBundle.Fiber.mk ρ z (v + w) := by
  apply Subtype.ext
  funext c
  exact (LinearEquiv.map_add _ v w).symm

/-- Linearity of the fibre coordinate: `a [z, v] = [z, a v]`. -/
theorem fiberMk_smul (ρ : FundamentalGroup.Concat X x₀ →* Matrix.SpecialLinearGroup (Fin n) ℝ)
    (z : UniversalCover X x₀) (a : ℝ) (v : Fin n → ℝ) :
    a • FlatBundle.Fiber.mk ρ z v = FlatBundle.Fiber.mk ρ z (a • v) := by
  apply Subtype.ext
  funext c
  exact (LinearEquiv.map_smul _ a v).symm

/-- Under the identification of the fibre family with `ξ_ρ`, the point `[z, v]` of the fibre
over `p(z)` goes to the class `[z, v] ∈ ξ_ρ`. -/
theorem toFlatBundle_mk [PathConnectedSpace X]
    (ρ : FundamentalGroup.Concat X x₀ →* Matrix.SpecialLinearGroup (Fin n) ℝ)
    (z : UniversalCover X x₀) (v : Fin n → ℝ) :
    FlatBundle.Fiber.toFlatBundle (⟨z.proj, FlatBundle.Fiber.mk ρ z v⟩ :
      TotalSpace (Fin n → ℝ) (FlatBundle.Fiber ρ)) = FlatBundle.mk ρ (z, v) := by
  obtain ⟨y, c⟩ := z
  set q : Path.Homotopic.Quotient x₀ y := .mk (PathConnectedSpace.somePath x₀ y)
  have hq : loopTrans (MulOpposite.op (FundamentalGroup.fromPath (q.trans c.symm)))
      (⟨y, c⟩ : UniversalCover X x₀) = ⟨y, q⟩ := by
    show (⟨y, (q.trans c.symm).trans c⟩ : UniversalCover X x₀) = ⟨y, q⟩
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
  refine (Quot.sound ⟨MulOpposite.op (FundamentalGroup.fromPath (q.trans c.symm)), ?_⟩).symm
  rw [hq]
  rfl

/-- The identification of the total space of the fibre family with `ξ_ρ` is a bijection. -/
theorem toFlatBundle_bijective [PathConnectedSpace X]
    (ρ : FundamentalGroup.Concat X x₀ →* Matrix.SpecialLinearGroup (Fin n) ℝ) :
    Function.Bijective (FlatBundle.Fiber.toFlatBundle (ρ := ρ)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x, f⟩ ⟨x', f'⟩ h
    have hx : x = x' := congrArg FlatBundle.proj h
    subst hx
    set q : Path.Homotopic.Quotient x₀ x := .mk (PathConnectedSpace.somePath x₀ x)
    have hv : (f : FlatBundle.fiberSubmodule ρ x).1 q = (f' : FlatBundle.fiberSubmodule ρ x).1 q :=
      flatBundle_mk_injective ρ ⟨x, q⟩ h
    have key : ∀ (f : FlatBundle.Fiber ρ x) (c : Path.Homotopic.Quotient x₀ x),
        (f : FlatBundle.fiberSubmodule ρ x).1 c = Matrix.SpecialLinearGroup.toLin'
          (ρ (MulOpposite.op (FundamentalGroup.fromPath (c.trans q.symm))))
          ((f : FlatBundle.fiberSubmodule ρ x).1 q) := by
      intro f c
      have := (f : FlatBundle.fiberSubmodule ρ x).2
        (MulOpposite.op (FundamentalGroup.fromPath (c.trans q.symm))) q
      have hc : (FundamentalGroup.toPath (MulOpposite.op
          (FundamentalGroup.fromPath (c.trans q.symm))).unop).trans q = c := by
        show (c.trans q.symm).trans q = c
        rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
          Path.Homotopic.Quotient.trans_refl]
      rw [hc] at this
      exact this
    have hf : f = f' := by
      apply Subtype.ext
      funext c
      rw [key f c, key f' c, hv]
    rw [hf]
  · intro p
    induction p using Quot.ind with
    | mk a =>
      obtain ⟨z, v⟩ := a
      exact ⟨⟨z.proj, FlatBundle.Fiber.mk ρ z v⟩, toFlatBundle_mk ρ z v⟩

end FlatBundle

section Explicit

/-- Exclusion, stated without fixtures: not every real connection on `ℝ × ℂ` underlies a complex
connection (`d + dt ⊗ conj` does not). Catches a complex Leibniz rule weakened to real `f` or
dropped. Catalogue: ht-def-connection-koszul-connection-on-a-complex-vector-bundle. -/
theorem not_forall_exists_complexCov :
    ¬ ∀ cov : CovariantDerivative 𝓘(ℝ, ℝ) ℂ (Bundle.Trivial ℝ ℂ),
      ∃ ccov : ComplexCovariantDerivative 𝓘(ℝ, ℝ) ℂ (Bundle.Trivial ℝ ℂ),
        ccov.toCovariantDerivative = cov := by
  intro h
  obtain ⟨c, hc⟩ := h conjCov
  exact not_exists_complexCov_conjCov ⟨c, hc⟩

/-- Pulling the 1-form `dt ⊗ 1` on `ℝ` back along `id` and evaluating on `1` at `0`
gives `1` (`g^* θ = θ ∘ dg`, no sign). Catalogue:
ht-con-pullback-of-sections-and-twisted-sections-along-a-smooth-map. -/
theorem pullbackOneForm_id_line :
    @Eq ℝ (pullbackOneForm 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) id
      (fun x => ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℝ) x)) (0 : ℝ) (1 : ℝ)) 1 := by
  rw [pullbackOneForm_id]
  rfl

/-- Pulling the section `t ↦ t` of `ℝ × ℝ` back along `id` gives `1` at `1`. Catalogue:
ht-con-pullback-of-sections-and-twisted-sections-along-a-smooth-map. -/
theorem pullbackSection_id_line :
    @Eq ℝ (pullbackSection (V := fun _ : ℝ => ℝ) id (fun x : ℝ => x) (1 : ℝ)) 1 := rfl

/-- In `ξ_1` over `ℝ`, `[z, 0] ≠ [z, e]`: the fibre coordinate survives the quotient.
Catalogue: ht-con-flat-vector-bundle-associated-to-a-representation-of-the-fun. -/
theorem flatBundle_one_real_mk_ne (z : UniversalCover ℝ (0 : ℝ)) :
    UniversalCover.FlatBundle.mk
      (1 : FundamentalGroup.Concat ℝ (0 : ℝ) →* Matrix.SpecialLinearGroup (Fin 1) ℝ) (z, 0) ≠
      UniversalCover.FlatBundle.mk 1 (z, fun _ => 1) := by
  intro h
  simpa using congrFun (flatBundle_one_mk_injective z h) 0

/-- The point `[z, e]` of the fibre of `ξ_1` over `p(z)` has coordinate `e` at `z`.
Catalogue: ht-con-flat-vector-bundle-associated-to-a-representation-of-the-fun. -/
theorem fiberMk_one_real_apply_self (z : UniversalCover ℝ (0 : ℝ)) :
    (UniversalCover.FlatBundle.Fiber.mk
      (1 : FundamentalGroup.Concat ℝ (0 : ℝ) →* Matrix.SpecialLinearGroup (Fin 1) ℝ) z
      (fun _ => 1) : UniversalCover.FlatBundle.fiberSubmodule 1 z.proj).1 z.2 = fun _ => 1 :=
  fiberMk_apply_self _ z _

/-- The identification of the fibre family of `ξ_1` over `ℝ` with `ξ_1` is injective.
Catalogue: ht-con-flat-vector-bundle-associated-to-a-representation-of-the-fun. -/
theorem toFlatBundle_one_real_injective :
    Function.Injective (UniversalCover.FlatBundle.Fiber.toFlatBundle
      (ρ := (1 : FundamentalGroup.Concat ℝ (0 : ℝ) →* Matrix.SpecialLinearGroup (Fin 1) ℝ))) :=
  (toFlatBundle_bijective _).1

/-- `[λ·z, ρ(λ) v] = [z, v]` over the circle `ℝ/ℤ`. Its `π₁ ≅ ℤ`
carries the representation `k ↦ [[1, k], [0, 1]]`, whose `ρ(λ)` and `ρ(λ)⁻¹` differ, so an
action of `π₁` on the fibre through `ρ(λ)⁻¹` (the wrong side) fails here.
Catalogue: ht-con-flat-vector-bundle-associated-to-a-representation-of-the-fun. -/
theorem flatBundle_addCircle_mk_loopTrans
    (ρ : FundamentalGroup.Concat (AddCircle (1 : ℝ)) 0 →* Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (g : FundamentalGroup.Concat (AddCircle (1 : ℝ)) 0)
    (z : UniversalCover (AddCircle (1 : ℝ)) 0) (v : Fin 2 → ℝ) :
    UniversalCover.FlatBundle.mk ρ (UniversalCover.loopTrans g z,
      Matrix.SpecialLinearGroup.toLin' (ρ g) v) = UniversalCover.FlatBundle.mk ρ (z, v) :=
  flatBundle_mk_loopTrans ρ g z v

end Explicit

section Smooth

/-- The trivial connection `d` on `E × F` is smooth: it carries smooth sections to smooth
sections of `Hom_ℝ(τ, E × F)`. -/
theorem trivialCov_contMDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    CovariantDerivative.ContMDiffCovariantDerivative (trivialCov (E := E) (F := F)) ∞ := by
  refine ⟨⟨fun {σ} hσ => ?_⟩⟩
  rw [contMDiffOn_univ] at hσ ⊢
  intro x₀
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  simp only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
    Trivial.continuousLinearMapAt_trivialization, TangentBundle.symmL_model_space,
    ContinuousLinearMap.id_comp]
  have hσ' : ContDiff ℝ ∞ (σ : E → F) :=
    contDiff_iff_contDiffAt.mpr fun x => contDiffAt_of_contMDiff hσ x
  exact ((hσ'.fderiv_right le_rfl).contMDiff.contMDiffAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x => ContinuousLinearMap.comp_id _)

/-- The trivial connection `d` on the trivial complex line bundle `ℂ × ℂ` over the plane `ℂ`, as
a smooth complex connection: `∇ s = ds` carries smooth sections to smooth sections. -/
def smoothTrivialCovPlane : SmoothComplexCovariantDerivative 𝓘(ℝ, ℂ) ℂ (Trivial ℂ ℂ) :=
  { toComplexCovariantDerivative := trivialComplexCovPlane
    contMDiff := trivialCov_contMDiff }

/-- The real 1-form `A(t) dt ⊗ id` on the trivial line bundle `ℝ × ℂ`, `A = 1_{t ≥ 0}`:
`(s, v) ↦ A(t) v s`; its coefficient jumps at `t = 0`. -/
def stepOneForm : Π x : ℝ, Trivial ℝ ℂ x →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] Trivial ℝ ℂ x :=
  fun t => (if 0 ≤ t then (1 : ℝ) else 0) • (ContinuousLinearMap.lsmul ℝ ℝ).flip

/-- `A(t) dt ⊗ id` commutes with multiplication by complex numbers. -/
theorem stepOneForm_smul (t : ℝ) (c s : ℂ) :
    stepOneForm t (c • s) = c • stepOneForm t s := by
  ext
  show (if 0 ≤ t then (1 : ℝ) else 0) • ((1 : ℝ) • (c * s)) =
    c * ((if 0 ≤ t then (1 : ℝ) else 0) • ((1 : ℝ) • s))
  split_ifs <;> simp only [one_smul, zero_smul, mul_zero]

/-- The complex connection `d + 1_{t ≥ 0} dt` on the trivial line bundle `ℝ × ℂ`: it
satisfies the complex Leibniz rule, but `∇(1) = 1_{t ≥ 0} dt` is not continuous. -/
def stepComplexCov : ComplexCovariantDerivative 𝓘(ℝ, ℝ) ℂ (Trivial ℝ ℂ) where
  toCovariantDerivative := (trivialCov (E := ℝ) (F := ℂ)).addOneForm stepOneForm
  leibniz_complex {σ f x} hσ hf := by
    have h := (trivialComplexCov ℝ).leibniz_complex hσ hf
    show (trivialComplexCov ℝ).toFun (f • σ) x + stepOneForm x ((f • σ) x) =
      f x • ((trivialComplexCov ℝ).toFun σ x + stepOneForm x (σ x)) + _
    rw [h, show stepOneForm x ((f • σ) x) = f x • stepOneForm x (σ x) from
      stepOneForm_smul x (f x) (σ x), smul_add]
    abel

/-- `∇(1)(t)(∂_t) = 1_{t ≥ 0}` for `∇ = d + 1_{t ≥ 0} dt`. -/
theorem stepComplexCov_one (t : ℝ) :
    stepComplexCov.toFun (fun _ => (1 : ℂ)) t (1 : ℝ) = if 0 ≤ t then (1 : ℂ) else 0 := by
  show fderiv ℝ (fun _ : ℝ => (1 : ℂ)) t (1 : ℝ) +
    (if 0 ≤ t then (1 : ℝ) else 0) • ((1 : ℝ) • (1 : ℂ)) = _
  rw [fderiv_const_apply, zero_apply, zero_add]
  split_ifs <;> simp only [one_smul, zero_smul]

/-- `t ↦ 1_{t ≥ 0}` is not continuous (it takes the values `0` and `1` and no other). -/
theorem not_continuous_step : ¬ Continuous fun t : ℝ => if 0 ≤ t then (1 : ℂ) else 0 := by
  intro hc
  have hre : Continuous fun t : ℝ => (if 0 ≤ t then (1 : ℂ) else 0).re :=
    Complex.continuous_re.comp hc
  obtain ⟨t, ht⟩ := intermediate_value_univ (-1 : ℝ) 0 hre
    (show (1 / 2 : ℝ) ∈ Set.Icc _ _ by norm_num)
  dsimp only at ht
  split_ifs at ht <;> norm_num at ht

/-- A smooth real connection on `ℝ × ℂ` carries the constant section `1` to a section
whose value on `∂_t` is continuous in `t`. -/
theorem continuous_one_of_contMDiff (cov : CovariantDerivative 𝓘(ℝ, ℝ) ℂ (Trivial ℝ ℂ))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞) :
    Continuous fun t : ℝ => cov.toFun (fun _ => (1 : ℂ)) t (1 : ℝ) := by
  let e : Π y : ℝ, TangentSpace 𝓘(ℝ, ℝ) y := fun _ => (1 : ℝ)
  have hσ : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (∞ + 1)
      (fun y => TotalSpace.mk' ℂ (E := Trivial ℝ ℂ) y ((fun _ => (1 : ℂ)) y)) := fun x =>
    (contMDiffAt_section x).2 (by
      simp only [Trivial.fiberBundle_trivializationAt', Trivial.trivialization_apply]
      exact contMDiffAt_const)
  have hv : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun y => TotalSpace.mk' ℝ (E := TangentSpace 𝓘(ℝ, ℝ)) y (e y)) := fun x =>
    (contMDiffAt_section x).2 (by
      simp only [trivializationAt_model_space_apply]
      exact contMDiffAt_const)
  have h1 := hcov.contMDiff.contMDiff hσ.contMDiffOn
  have h2 := (contMDiffOn_univ.1 h1).clm_bundle_apply hv
  have h3 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun t : ℝ => cov.toFun (fun _ => (1 : ℂ)) t (e t) :=
    fun x => by
      have := (contMDiffAt_section x).1 (h2 x)
      simpa only [Trivial.fiberBundle_trivializationAt', Trivial.trivialization_apply] using this
  exact h3.continuous

/-- A smooth complex connection on `ℝ × ℂ` carries the constant section `1` to a section whose
value on `∂_t` is continuous in `t` (a consequence of `∇(1)` being a smooth section of
`τ_c^* ⊗ ζ`; only continuity is stated).
Catalogue: ht-def-connection-koszul-connection-on-a-complex-vector-bundle. -/
theorem continuous_smoothComplexCov_one_line :
    ∀ c : SmoothComplexCovariantDerivative 𝓘(ℝ, ℝ) ℂ (Bundle.Trivial ℝ ℂ),
      Continuous fun t : ℝ => c.toFun (fun _ => (1 : ℂ)) t (1 : ℝ) :=
  fun c => continuous_one_of_contMDiff c.toCovariantDerivative c.contMDiff

/-- Instance: the trivial connection `d` on `ℝ × ℂ` underlies a smooth complex connection. -/
theorem exists_trivialSmoothComplexCov_line :
    ∃ c : SmoothComplexCovariantDerivative 𝓘(ℝ, ℝ) ℂ (Bundle.Trivial ℝ ℂ),
      c.toCovariantDerivative = trivialCov :=
  ⟨{ toComplexCovariantDerivative := trivialComplexCov ℝ
     contMDiff := trivialCov_contMDiff }, rfl⟩

/-- Exclusion, the printed target `C^∞(τ_c^* ⊗ ζ)`: there is a complex connection on `ℝ × ℂ`
underlying no smooth complex connection (`d + 1_{t ≥ 0} dt`: its `∇(1)(t)(∂_t)` is `0` for
`t < 0` and `1` for `t ≥ 0`). Catches the smoothness field dropped.
Catalogue: ht-def-connection-koszul-connection-on-a-complex-vector-bundle. -/
theorem exists_complexCov_not_smooth_line :
    ∃ cov : ComplexCovariantDerivative 𝓘(ℝ, ℝ) ℂ (Bundle.Trivial ℝ ℂ),
      ¬ ∃ c : SmoothComplexCovariantDerivative 𝓘(ℝ, ℝ) ℂ (Bundle.Trivial ℝ ℂ),
        c.toComplexCovariantDerivative = cov := by
  refine ⟨stepComplexCov, ?_⟩
  rintro ⟨c, hc⟩
  have h := continuous_one_of_contMDiff c.toCovariantDerivative c.contMDiff
  have hs : (fun t : ℝ => c.toFun (fun _ => (1 : ℂ)) t (1 : ℝ)) =
      fun t => if 0 ≤ t then (1 : ℂ) else 0 := by
    funext t
    rw [← stepComplexCov_one t, ← hc]
  exact not_continuous_step (hs ▸ h)

end Smooth

end ConnectionSanity
