/-
The values of a cocycle with values in the non-zero complex numbers on the chains that enter the
classical Dijkgraaf–Witten theory do not depend on the choices.
-/
import Canon.Bordism.FundamentalChain
import Canon.FiniteGauge.Pullback
import Canon.Lemmas.Bordism.FundamentalCycle
import Canon.Lemmas.Bordism.FundamentalCycleUnique
import Canon.Lemmas.FiniteGauge.AmplitudeCycles
import Canon.Lemmas.FiniteGauge.MetrizedLine

/-!
# Phases in `ℂˣ` of homotopies of classifying maps

The unit complex characters of `ℂˣ` separate its points, so the statements that hold for the
circle-valued cocycles of `Canon.Lemmas.FiniteGauge.MetrizedLine` hold for cocycles with values
in `ℂˣ`.  For a compact bordism the value of a cocycle on a fundamental chain changes with the
chain and with the classifying map by the phases of a homotopy on the two ends.

## Main definitions

* `FiniteGauge.chainValue φ z`: the value in a commutative group of a cochain on a chain.

## Main results

* `FiniteGauge.PrincipalBundleB.ClassifyingHomotopy.chainValue_base_eq`: the phase of a homotopy
  depends neither on the homotopy nor on the chain of the cylinder.
* `FiniteGauge.PrincipalBundleB.ClassifyingHomotopy.chainValue_base_trans`: phases multiply.
* `FiniteGauge.PrincipalBundleB.chainValue_fundamentalChain_mul`: the change of the value on a
  fundamental chain of a bordism.
-/

universe u v

open AlgebraicTopology BordismB
open scoped Manifold

noncomputable section

namespace FiniteGauge

section Value

variable {A : Type u} [CommGroup A] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

/-- The value of a cochain with values in a commutative group, written multiplicatively, on an
integral chain: the product of the values on the simplices, raised to their coefficients. -/
def chainValue (φ : singularCochain X (Additive A) n) (z : singularChain X n) : A :=
  Additive.toMul (Finsupp.linearCombination ℤ φ z)

/-- In the circle group `chainValue` is `chainPhase`. -/
theorem chainValue_eq_chainPhase (φ : singularCochain X (Additive Circle) n)
    (z : singularChain X n) : chainValue φ z = chainPhase φ z :=
  rfl

/-- The value is multiplicative in the chain. -/
theorem chainValue_add (φ : singularCochain X (Additive A) n) (z z' : singularChain X n) :
    chainValue φ (z + z') = chainValue φ z * chainValue φ z' := by
  rw [chainValue, map_add, toMul_add]
  rfl

/-- The value on a difference of chains. -/
theorem chainValue_sub (φ : singularCochain X (Additive A) n) (z z' : singularChain X n) :
    chainValue φ (z - z') = chainValue φ z / chainValue φ z' := by
  rw [chainValue, map_sub, toMul_sub]
  rfl

/-- The value of a pulled back cochain is the value on the pushed forward chain. -/
theorem chainValue_singularCochainMap (g : C(X, Y)) (φ : singularCochain Y (Additive A) n)
    (z : singularChain X n) :
    chainValue (singularCochainMap ℤ (Additive A) n g φ) z =
      chainValue φ (singularChainPush n g z) := by
  rw [chainValue, chainValue, linearCombination_singularChainPush]
  rfl

/-- The cochain `σ ↦ χ (φ σ)` for a homomorphism `χ`. -/
def mapCoeff {A' : Type*} [CommGroup A'] (χ : A →* A') (φ : singularCochain X (Additive A) n) :
    singularCochain X (Additive A') n :=
  fun σ => χ.toAdditive (φ σ)

/-- Changing the coefficients commutes with the coboundary. -/
theorem singularCoboundary_mapCoeff {A' : Type*} [CommGroup A'] (χ : A →* A')
    (φ : singularCochain X (Additive A) n) :
    singularCoboundary ℤ X (Additive A') n (mapCoeff χ φ) =
      mapCoeff χ (singularCoboundary ℤ X (Additive A) n φ) := by
  funext σ
  simp only [mapCoeff, singularCoboundary, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_zsmul]

/-- The value of the changed cochain is the image of the value. -/
theorem chainValue_mapCoeff {A' : Type*} [CommGroup A'] (χ : A →* A')
    (φ : singularCochain X (Additive A) n) (z : singularChain X n) :
    chainValue (mapCoeff χ φ) z = χ (chainValue φ z) :=
  congrArg Additive.toMul
    (Finsupp.apply_linearCombination ℤ χ.toAdditive.toIntLinearMap φ z).symm

/-- **The characters of `ℂˣ` with values in the circle separate the points.** -/
theorem eq_of_forall_circleHom {a b : ℂˣ} (h : ∀ χ : ℂˣ →* Circle, χ a = χ b) : a = b := by
  have hn : ∀ c : ℂˣ, (0 : ℝ) < ‖(c : ℂ)‖ := fun c => norm_pos_iff.2 c.ne_zero
  let phase : ℂˣ →* Circle :=
    { toFun := fun c => ⟨(c : ℂ) / (‖(c : ℂ)‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self (hn c).ne'])⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun c c' => Subtype.ext (by
        push_cast [Units.val_mul, norm_mul]
        exact (div_mul_div_comm _ _ _ _).symm) }
  let modulus : ℝ → ℂˣ →* Circle := fun s =>
    { toFun := fun c => Circle.exp (s * Real.log ‖(c : ℂ)‖)
      map_one' := by simp
      map_mul' := fun c c' => by
        rw [Units.val_mul, norm_mul, Real.log_mul (hn c).ne' (hn c').ne', mul_add, Circle.exp_add] }
  have hlog : Real.log ‖(a : ℂ)‖ = Real.log ‖(b : ℂ)‖ := by
    by_contra hne
    have hd : Real.log ‖(a : ℂ)‖ - Real.log ‖(b : ℂ)‖ ≠ 0 := sub_ne_zero.2 hne
    have h' := h (modulus (Real.pi / (Real.log ‖(a : ℂ)‖ - Real.log ‖(b : ℂ)‖)))
    change Circle.exp _ = Circle.exp _ at h'
    have h1 : Circle.exp Real.pi = 1 := by
      rw [← div_mul_cancel₀ Real.pi hd, mul_sub, Circle.exp_sub, h', div_self']
    exact Real.pi_ne_zero (by
      obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 h1
      have h2 : (1 : ℝ) = 2 * k := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
      exfalso
      have h3 : (1 : ℤ) = 2 * k := by exact_mod_cast h2
      omega)
  have hnorm : ‖(a : ℂ)‖ = ‖(b : ℂ)‖ := by
    rw [← Real.exp_log (hn a), ← Real.exp_log (hn b), hlog]
  have hp := congrArg (fun c : Circle => (c : ℂ)) (h phase)
  change (a : ℂ) / (‖(a : ℂ)‖ : ℂ) = (b : ℂ) / (‖(b : ℂ)‖ : ℂ) at hp
  rw [hnorm, div_left_inj' (Complex.ofReal_ne_zero.2 (hn b).ne')] at hp
  exact Units.ext hp

/-- The coboundary condition survives a change of coefficients. -/
theorem singularCoboundary_mapCoeff_eq_zero {φ : singularCochain X (Additive ℂˣ) n}
    (hφ : singularCoboundary ℤ X (Additive ℂˣ) n φ = 0) (χ : ℂˣ →* Circle) :
    singularCoboundary ℤ X (Additive Circle) n (mapCoeff χ φ) = 0 := by
  rw [singularCoboundary_mapCoeff, hφ]
  funext σ
  exact map_zero χ.toAdditive

/-- **Stokes' formula** `⟨δφ, a⟩ = ⟨φ, ∂a⟩` in `ℂˣ`. -/
theorem chainValue_singularCoboundary (φ : singularCochain X (Additive ℂˣ) n)
    (a : singularChain X (n + 1)) :
    chainValue (singularCoboundary ℤ X (Additive ℂˣ) n φ) a =
      chainValue φ (singularChainBoundary X (n + 1) a) :=
  eq_of_forall_circleHom fun χ => by
    rw [← chainValue_mapCoeff, ← chainValue_mapCoeff, ← singularCoboundary_mapCoeff]
    exact chainPhase_singularCoboundary _ _

/-- A cocycle has the value `1` on boundaries. -/
theorem chainValue_boundary {φ : singularCochain X (Additive ℂˣ) n}
    (hφ : singularCoboundary ℤ X (Additive ℂˣ) n φ = 0) (b : singularChain X (n + 1)) :
    chainValue φ (singularChainBoundary X (n + 1) b) = 1 :=
  eq_of_forall_circleHom fun χ => by
    rw [← chainValue_mapCoeff, map_one]
    exact chainPhase_boundary_eq_one (singularCoboundary_mapCoeff_eq_zero hφ χ) b

end Value

namespace PrincipalBundleB

variable {Γ : Type v} [Group Γ] {B : Type} [TopologicalSpace B] {E : PrincipalBundleB Γ B}
  [ContractibleSpace E.TotalSpace] {d : ℕ} {α : singularCochain B (Additive ℂˣ) (d + 1)}

section Closed

variable {Y : ClosedOrientedManifold d} {Q : PrincipalBundleB Γ Y.carrier}
  {f f' f'' : ClassifyingMap E Q}

/-- **The phase of a homotopy depends neither on the homotopy nor on the chain.** -/
theorem ClassifyingHomotopy.chainValue_base_eq
    (hα : singularCoboundary ℤ B (Additive ℂˣ) (d + 1) α = 0)
    (h h' : ClassifyingHomotopy f f') {y y' : FundamentalCycle Y}
    (x x' : ChainBetween
      (y.push ((ContinuousMap.const Y.carrier (0 : unitInterval)).prodMk
        (ContinuousMap.id Y.carrier)))
      (y'.push ((ContinuousMap.const Y.carrier (1 : unitInterval)).prodMk
        (ContinuousMap.id Y.carrier)))) :
    chainValue (singularCochainMap ℤ (Additive ℂˣ) (d + 1) h.base α) x.chain =
      chainValue (singularCochainMap ℤ (Additive ℂˣ) (d + 1) h'.base α) x'.chain :=
  eq_of_forall_circleHom fun χ => by
    rw [← chainValue_mapCoeff, ← chainValue_mapCoeff]
    exact ClassifyingHomotopy.chainPhase_base_eq (singularCoboundary_mapCoeff_eq_zero hα χ)
      h h' x x'

/-- **The phases of homotopies multiply.** -/
theorem ClassifyingHomotopy.chainValue_base_trans
    (hα : singularCoboundary ℤ B (Additive ℂˣ) (d + 1) α = 0)
    (h₁ : ClassifyingHomotopy f f') (h₂ : ClassifyingHomotopy f' f'')
    (h : ClassifyingHomotopy f f'') {y y' y'' : FundamentalCycle Y}
    (x₁ : ChainBetween
      (y.push ((ContinuousMap.const Y.carrier (0 : unitInterval)).prodMk
        (ContinuousMap.id Y.carrier)))
      (y'.push ((ContinuousMap.const Y.carrier (1 : unitInterval)).prodMk
        (ContinuousMap.id Y.carrier))))
    (x₂ : ChainBetween
      (y'.push ((ContinuousMap.const Y.carrier (0 : unitInterval)).prodMk
        (ContinuousMap.id Y.carrier)))
      (y''.push ((ContinuousMap.const Y.carrier (1 : unitInterval)).prodMk
        (ContinuousMap.id Y.carrier))))
    (x : ChainBetween
      (y.push ((ContinuousMap.const Y.carrier (0 : unitInterval)).prodMk
        (ContinuousMap.id Y.carrier)))
      (y''.push ((ContinuousMap.const Y.carrier (1 : unitInterval)).prodMk
        (ContinuousMap.id Y.carrier)))) :
    chainValue (singularCochainMap ℤ (Additive ℂˣ) (d + 1) h.base α) x.chain =
      chainValue (singularCochainMap ℤ (Additive ℂˣ) (d + 1) h₁.base α) x₁.chain *
        chainValue (singularCochainMap ℤ (Additive ℂˣ) (d + 1) h₂.base α) x₂.chain :=
  eq_of_forall_circleHom fun χ => by
    rw [map_mul, ← chainValue_mapCoeff, ← chainValue_mapCoeff, ← chainValue_mapCoeff]
    exact ClassifyingHomotopy.chainPhase_base_trans (singularCoboundary_mapCoeff_eq_zero hα χ)
      h₁ h₂ h x₁ x₂ x

end Closed

/-! ### Restriction to a map of the bases -/

section Restrict

variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {P : PrincipalBundleB Γ X}

omit [ContractibleSpace E.TotalSpace] in
/-- The restriction of a classifying map along a map of the bases. -/
def ClassifyingMap.restrict (F : ClassifyingMap E P) (ι : C(X', X)) :
    ClassifyingMap E (P.pullback ι) :=
  ⟨(⟨fun q => F.toMap q.1.2,
      F.toMap.continuous.comp (continuous_snd.comp continuous_subtype_val)⟩, F.base.comp ι),
    fun g q => F.map_smul g q.1.2,
    fun q => (F.proj_toMap q.1.2).trans (congrArg F.base q.2.symm)⟩

omit [ContractibleSpace E.TotalSpace] in
/-- The restriction of a homotopy of classifying maps along a map of the bases. -/
def ClassifyingHomotopy.restrict {F F' : ClassifyingMap E P} (H : ClassifyingHomotopy F F')
    (ι : C(X', X)) : ClassifyingHomotopy (F.restrict ι) (F'.restrict ι) :=
  ⟨(⟨fun q => H.toMap (q.1, q.2.1.2), H.toMap.continuous.comp (continuous_fst.prodMk
        ((continuous_snd.comp continuous_subtype_val).comp continuous_snd))⟩,
      H.base.comp ((ContinuousMap.id unitInterval).prodMap ι)),
    fun q => H.map_zero q.1.2, fun q => H.map_one q.1.2,
    fun g t q => H.map_smul g t q.1.2,
    fun t q => (H.proj_toMap t q.1.2).trans
      (congrArg (fun x => H.base (t, x)) q.2.symm)⟩

end Restrict

/-! ### The change of the value on a fundamental chain of a bordism -/

/-- A cycle of the cylinder over any space whose projection to the space is a boundary is a
boundary. -/
theorem exists_boundary_eq_of_snd {X : Type} [TopologicalSpace X] {n : ℕ}
    {c : singularChain (unitInterval × X) (n + 1)}
    (hc : singularChainBoundary (unitInterval × X) (n + 1) c = 0)
    {b₀ : singularChain X (n + 2)}
    (hb₀ : singularChainBoundary X (n + 2) b₀ = singularChainPush (n + 1) ContinuousMap.snd c) :
    ∃ b : singularChain (unitInterval × X) (n + 2),
      singularChainBoundary (unitInterval × X) (n + 2) b = c := by
  set ι : C(X, unitInterval × X) :=
    (ContinuousMap.const X (0 : unitInterval)).prodMk (ContinuousMap.id X)
  let H : C(unitInterval × (unitInterval × X), unitInterval × X) :=
    ⟨fun p => (p.1 * p.2.1, p.2.2), by fun_prop⟩
  have h1 : homotopySlice H 1 = ContinuousMap.id _ := by
    ext1 p
    exact Prod.ext (one_mul _) rfl
  have h0 : homotopySlice H 0 = ι.comp ContinuousMap.snd := by
    ext1 p
    exact Prod.ext (zero_mul _) rfl
  have hP := singularChainBoundary_prismOperator_succ H n c
  rw [hc, map_zero, sub_zero, h1, singularChainPush_id', h0, singularChainPush_comp] at hP
  refine ⟨prismOperator H (n + 1) c + singularChainPush (n + 2) ι b₀, ?_⟩
  have hpush := singularChainBoundary_singularChainPush (n + 2) ι b₀
  rw [map_add, hP, hpush]
  change c - singularChainPush (n + 1) ι (singularChainPush (n + 1) ContinuousMap.snd c) +
    singularChainPush (n + 1) ι (singularChainBoundary X (n + 2) b₀) = c
  rw [hb₀]
  abel

omit [ContractibleSpace E.TotalSpace] in
/-- **The change of the value on a fundamental chain.**  For a homotopy `H` of classifying maps
from `F` to `F'` of a bundle over a bordism `W`, fundamental chains `x`, `x'` of `W` and chains
`c₀`, `c₁` of the cylinders over the two ends between their cycles, the value of `F` on `x` times
the phase of the outgoing end is the phase of the incoming end times the value of `F'` on `x'`. -/
theorem chainValue_fundamentalChain_mul {Y₀ Y₁ : ClosedOrientedManifold d} {W : BordismB Y₀ Y₁}
    {P : PrincipalBundleB Γ W.carrier}
    (hα : singularCoboundary ℤ B (Additive ℂˣ) (d + 1) α = 0) {F F' : ClassifyingMap E P}
    (H : ClassifyingHomotopy F F') {y₀ y₀' : FundamentalCycle Y₀} {y₁ y₁' : FundamentalCycle Y₁}
    (x : W.FundamentalChain y₀ y₁) (x' : W.FundamentalChain y₀' y₁')
    (c₀ : ChainBetween
      (y₀.push ((ContinuousMap.const Y₀.carrier (0 : unitInterval)).prodMk
        (ContinuousMap.id Y₀.carrier)))
      (y₀'.push ((ContinuousMap.const Y₀.carrier (1 : unitInterval)).prodMk
        (ContinuousMap.id Y₀.carrier))))
    (c₁ : ChainBetween
      (y₁.push ((ContinuousMap.const Y₁.carrier (0 : unitInterval)).prodMk
        (ContinuousMap.id Y₁.carrier)))
      (y₁'.push ((ContinuousMap.const Y₁.carrier (1 : unitInterval)).prodMk
        (ContinuousMap.id Y₁.carrier)))) :
    chainValue (singularCochainMap ℤ (Additive ℂˣ) (d + 1) F.base α) x.chain *
        chainValue (singularCochainMap ℤ (Additive ℂˣ) (d + 1) (H.restrict W.outEnd).base α)
          c₁.chain =
      chainValue (singularCochainMap ℤ (Additive ℂˣ) (d + 1) (H.restrict W.inEnd).base α)
          c₀.chain *
        chainValue (singularCochainMap ℤ (Additive ℂˣ) (d + 1) F'.base α) x'.chain := by
  set ι : unitInterval → C(W.carrier, unitInterval × W.carrier) := fun t =>
    (ContinuousMap.const W.carrier t).prodMk (ContinuousMap.id W.carrier)
  set j₀ := (ContinuousMap.id unitInterval).prodMap W.inEnd
  set j₁ := (ContinuousMap.id unitInterval).prodMap W.outEnd
  -- the projections of the chains of the cylinders over the ends
  set a₀ := singularChainPush (d + 1) (ContinuousMap.snd : C(unitInterval × Y₀.carrier, _)) c₀.chain
    with ha₀
  set a₁ := singularChainPush (d + 1) (ContinuousMap.snd : C(unitInterval × Y₁.carrier, _)) c₁.chain
    with ha₁
  have hproj : ∀ {Y : ClosedOrientedManifold d} {y y' : FundamentalCycle Y}
      (c : ChainBetween
        (y.push ((ContinuousMap.const Y.carrier (0 : unitInterval)).prodMk
          (ContinuousMap.id Y.carrier)))
        (y'.push ((ContinuousMap.const Y.carrier (1 : unitInterval)).prodMk
          (ContinuousMap.id Y.carrier)))),
      singularChainBoundary Y.carrier (d + 1) (singularChainPush (d + 1)
        (ContinuousMap.snd : C(unitInterval × Y.carrier, _)) c.chain) = y'.chain - y.chain := by
    intro Y y y' c
    have h := singularChainBoundary_singularChainPush (d + 1)
      (ContinuousMap.snd : C(unitInterval × Y.carrier, _)) c.chain
    rw [h]
    change singularChainPush d _ (singularChainBoundary _ (d + 1) c.chain) = _
    rw [c.boundary_eq]
    change singularChainPush d _ (singularChainPush d _ y'.chain - singularChainPush d _ y.chain) = _
    rw [map_sub, ← singularChainPush_comp, ← singularChainPush_comp]
    exact congrArg₂ (· - ·) (singularChainPush_id' d _) (singularChainPush_id' d _)
  have hpush : ∀ {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] (g : C(X, X'))
      (z : singularChain X (d + 1)), singularChainBoundary X' (d + 1)
        (singularChainPush (d + 1) g z) =
          singularChainPush d g (singularChainBoundary X (d + 1) z) :=
    fun g z => singularChainBoundary_singularChainPush (d + 1) g z
  -- the two fundamental chains differ by the projections and a boundary
  have hbd : (𝓡∂ (d + 1)).boundary W.carrier = Set.range W.inEnd ∪ Set.range W.outEnd := by
    rw [W.boundary_eq, W.image_inCollar_zero, W.image_outCollar_zero]
    rfl
  have hw : Manifold.IsFundamentalCycle W.orientation
      (x.chain + singularChainPush (d + 1) W.outEnd a₁ + -singularChainPush (d + 1) W.inEnd a₀) :=
    (x.isFundamentalCycle.add_of_mem_boundary (singularChainPush_mem_singularChainsIn_of_forall
        (d + 1) W.outEnd (fun p => hbd ▸ Or.inr ⟨p, rfl⟩) a₁)).add_of_mem_boundary
      (Submodule.neg_mem _ (singularChainPush_mem_singularChainsIn_of_forall
        (d + 1) W.inEnd (fun p => hbd ▸ Or.inl ⟨p, rfl⟩) a₀))
  have hb : singularChainBoundary W.carrier (d + 1)
      (x.chain + singularChainPush (d + 1) W.outEnd a₁ + -singularChainPush (d + 1) W.inEnd a₀) =
      singularChainBoundary W.carrier (d + 1) x'.chain := by
    rw [map_add, map_add, map_neg, hpush W.outEnd, hpush W.inEnd, ha₀, ha₁, hproj c₀, hproj c₁,
      map_sub, map_sub, x.boundary_eq, x'.boundary_eq]
    change singularChainPush d _ _ - singularChainPush d _ _ + _ + _ =
      singularChainPush d W.outEnd y₁'.chain - singularChainPush d W.inEnd y₀'.chain
    abel
  obtain ⟨b₀, hb₀⟩ := W.exists_boundary_eq_sub hw x'.isFundamentalCycle hb
  -- the cycle of the cylinder over the bordism
  set Z := singularChainPush (d + 1) (ι 1) x'.chain - singularChainPush (d + 1) (ι 0) x.chain -
    singularChainPush (d + 1) j₁ c₁.chain + singularChainPush (d + 1) j₀ c₀.chain with hZ
  have hsnd₀ : (ContinuousMap.snd : C(unitInterval × W.carrier, W.carrier)).comp j₀ =
      W.inEnd.comp ContinuousMap.snd := rfl
  have hsnd₁ : (ContinuousMap.snd : C(unitInterval × W.carrier, W.carrier)).comp j₁ =
      W.outEnd.comp ContinuousMap.snd := rfl
  have hZp : singularChainBoundary W.carrier (d + 2) b₀ =
      singularChainPush (d + 1) ContinuousMap.snd Z := by
    rw [hb₀, hZ]
    simp only [map_add, map_sub, ← singularChainPush_comp, hsnd₀, hsnd₁]
    have hi : ∀ t, (ContinuousMap.snd : C(unitInterval × W.carrier, W.carrier)).comp (ι t) =
        ContinuousMap.id W.carrier := fun t => rfl
    rw [hi, hi, singularChainPush_id', singularChainPush_id', singularChainPush_comp,
      singularChainPush_comp, ← ha₀, ← ha₁]
    abel
  have hZc : singularChainBoundary (unitInterval × W.carrier) (d + 1) Z = 0 := by
    rw [hZ]
    rw [map_add, map_sub, map_sub, hpush, hpush, hpush, hpush, x.boundary_eq, x'.boundary_eq,
      c₀.boundary_eq, c₁.boundary_eq]
    change singularChainPush d (ι 1) (singularChainPush d W.outEnd y₁'.chain -
        singularChainPush d W.inEnd y₀'.chain) -
      singularChainPush d (ι 0) (singularChainPush d W.outEnd y₁.chain -
        singularChainPush d W.inEnd y₀.chain) -
      singularChainPush d j₁ (singularChainPush d _ y₁'.chain - singularChainPush d _ y₁.chain) +
      singularChainPush d j₀ (singularChainPush d _ y₀'.chain - singularChainPush d _ y₀.chain) = 0
    simp only [map_sub, ← singularChainPush_comp]
    have e : ∀ {Y : ClosedOrientedManifold d} (k : C(Y.carrier, W.carrier)) (t : unitInterval),
        (ι t).comp k = ((ContinuousMap.id unitInterval).prodMap k).comp
          ((ContinuousMap.const Y.carrier t).prodMk (ContinuousMap.id Y.carrier)) :=
      fun k t => rfl
    rw [e, e, e, e]
    abel
  obtain ⟨b, hb'⟩ := exists_boundary_eq_of_snd hZc hZp
  have h1 : chainValue (singularCochainMap ℤ (Additive ℂˣ) (d + 1) H.base α) Z = 1 := by
    rw [← hb']
    refine chainValue_boundary ?_ b
    rw [← singularCochainMap_singularCoboundary, hα, map_zero]
  have e0 : H.base.comp (ι 0) = F.base := ContinuousMap.ext fun p => H.base_zero p
  have e1 : H.base.comp (ι 1) = F'.base := ContinuousMap.ext fun p => H.base_one p
  rw [hZ, chainValue_add, chainValue_sub, chainValue_sub] at h1
  simp only [chainValue_singularCochainMap, ← singularChainPush_comp, e0, e1] at h1 ⊢
  change _ * chainValue α (singularChainPush (d + 1) (H.base.comp j₁) c₁.chain) =
    chainValue α (singularChainPush (d + 1) (H.base.comp j₀) c₀.chain) * _
  rw [div_div, div_mul_eq_mul_div, div_eq_one] at h1
  rw [mul_comm] at h1
  exact h1.symm

end PrincipalBundleB

end FiniteGauge
