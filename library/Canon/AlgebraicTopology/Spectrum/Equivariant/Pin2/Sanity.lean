import Canon.AlgebraicTopology.Spectrum.Equivariant.Pin2

open CategoryTheory Metric

noncomputable section

namespace Quaternion

/-- The trivial action of Pin(2) on `ℝ`. -/
abbrev trivialAct : pin2 →* (ℝ ≃ₗᵢ[ℝ] ℝ) := 1

/-- Degenerate: the Seiberg–Witten map `x ↦ x + 1` on `ℝ` with trivial Pin(2)-actions (every
action map is the identity): `L = id`, `C = 1`, `ε = 1`, `R₀ = 2`. Not the model; the genuine
model is the witness module's `quaternionSW`. -/
def shiftSW : SeibergWittenMap ℝ ℝ where
  act₁ := trivialAct
  act₂ := trivialAct
  continuous_act₁ v := by
    simp only [MonoidHom.one_apply, LinearIsometryEquiv.coe_one, id_eq]; exact continuous_const
  continuous_act₂ v := by
    simp only [MonoidHom.one_apply, LinearIsometryEquiv.coe_one, id_eq]; exact continuous_const
  linearPart := ContinuousLinearMap.id ℝ ℝ
  isFredholm :=
    { isStrictMap := by exact Topology.IsStrictMap.id
      isClosed_range := Submodule.closed_of_finiteDimensional _
      finite_ker := inferInstance
      finite_coker := Submodule.CoFG.of_finite
      closedComplemented_ker :=
        (ContinuousLinearMap.id ℝ ℝ).ker_closedComplemented_of_finiteDimensional_range }
  compactPart _ := 1
  continuous_compactPart := continuous_const
  isCompact_closure_image _ _ := isCompact_singleton.of_isClosed_subset isClosed_closure
    (closure_minimal (Set.image_subset_iff.2 fun _ _ => rfl) isClosed_singleton)
  R₀ := 2
  ε := 1
  ε_pos := one_pos
  norm_map_zero_le := by simp
  norm_le_of_norm_map_le x hx := by
    have h : |x + 1| ≤ 1 := by simpa [Real.norm_eq_abs] using hx
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [(abs_le.1 h).1, (abs_le.1 h).2]
  linearPart_equivariant _ _ := rfl
  map_equivariant _ _ := rfl

/-- The zero map `ℝ → ℝ` is not a Seiberg–Witten map: property (II) forces `SW⁻¹(B(ε))` to be
bounded. -/
theorem not_exists_seibergWittenMap_zero :
    ¬ ∃ sw : SeibergWittenMap ℝ ℝ, ∀ x, sw.linearPart x + sw.compactPart x = 0 := by
  rintro ⟨sw, h⟩
  have := sw.norm_le_of_norm_map_le (|sw.R₀| + 1) (by rw [h, norm_zero]; exact sw.ε_pos.le)
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)] at this
  linarith [le_abs_self sw.R₀]

/-- Property (II) puts `0` in `SW⁻¹(B(ε)) ⊆ B(R₀)`, so `R₀ ≥ 0` for every Seiberg–Witten map. -/
theorem SeibergWittenMap.R₀_nonneg {H₁ H₂ : Type} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (sw : SeibergWittenMap H₁ H₂) : 0 ≤ sw.R₀ := by
  simpa using sw.norm_le_of_norm_map_le 0 sw.norm_map_zero_le

/-- `S^0 = B(0, 1)/∂B(0, 1)` for the zero space has two points: the centre is not the base point
(`X/∅ = X₊`). -/
theorem ballSphere_zero_ne_base :
    (Quotient.mk _ (Sum.inl ⟨0, mem_closedBall_self zero_le_one⟩) : ballSphere PUnit 1) ≠
      Topology.Collapse.base := by
  intro h
  rcases Quotient.exact h with h | ⟨h, -⟩
  · exact Sum.inl_ne_inr h
  · simp at h

/-- For `SW x = x + 1` on `ℝ` and `V₂ = ℝ`, the approximated map is `SW^apr x = x + 1`
(`pr_{V₂} ∘ C` is kept, with its sign). -/
theorem shiftSW_approx_top (x : shiftSW.domain ⊤) : (shiftSW.approx ⊤ x : ℝ) = x + 1 := by
  show (x : ℝ) + ((⊤ : Submodule ℝ ℝ).orthogonalProjectionOnto (1 : ℝ) : ℝ) = x + 1
  have h := (⊤ : Submodule ℝ ℝ).orthogonalProjectionOnto_mem_subspace_eq_self ⟨1, trivial⟩
  exact congrArg (fun v : (⊤ : Submodule ℝ ℝ) => (x : ℝ) + (v : ℝ)) h

/-- The induced map `(SW^apr)^∨` sends the boundary sphere `∂B(V₁, R₀ + 1)` to the base point. -/
theorem SeibergWittenMap.Approximation.sphereMap_boundary {H₁ H₂ : Type} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [CompleteSpace H₂] {sw : SeibergWittenMap H₁ H₂} (a : sw.Approximation)
    (x : closedBall (0 : sw.domain a.V₂) (sw.R₀ + 1)) (hx : ‖(x : sw.domain a.V₂)‖ = sw.R₀ + 1) :
    a.sphereMap (Quotient.mk _ (Sum.inl x)) = Topology.Collapse.base := by
  refine Quotient.sound (Or.inr ⟨?_, trivial⟩)
  have h := a.lt_norm_approx x hx
  have h0 := sw.ε_pos.trans h
  change ‖(sw.ε / max sw.ε ‖sw.approx a.V₂ x‖) • sw.approx a.V₂ x‖ = sw.ε
  rw [max_eq_right h.le, norm_smul, Real.norm_of_nonneg (div_nonneg sw.ε_pos.le h0.le),
    div_mul_cancel₀ _ h0.ne']

/-- `(SW^apr)^∨ : S^{V₁} → S^{V₂}` is Pin(2)-equivariant and pointed: `C = SW - L` is
equivariant, `pr_{V₂}` commutes with the isometric action as `V₂` is invariant, and the radial
retraction commutes with isometries. -/
theorem SeibergWittenMap.Approximation.isEquivariantPointed_sphereMap {H₁ H₂ : Type}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℝ H₂] [CompleteSpace H₂] {sw : SeibergWittenMap H₁ H₂}
    (a : sw.Approximation) :
    Pin2Rep.IsEquivariantPointed (V := a.domainRep) (W := a.targetRep) a.sphereMap := by
  refine ⟨rfl, fun g x => ?_⟩
  induction x using Quotient.inductionOn with | h p => ?_
  rcases p with y | _
  swap
  · rfl
  have hC : ∀ z, sw.compactPart (sw.act₁ g z) = sw.act₂ g (sw.compactPart z) := fun z => by
    have h := sw.map_equivariant g z
    rw [sw.linearPart_equivariant, map_add] at h
    exact add_left_cancel h
  have hP : ∀ c, a.V₂.starProjection (sw.act₂ g c) = sw.act₂ g (a.V₂.starProjection c) :=
    fun c => Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (a.invariant g _ (a.V₂.starProjection_apply_mem c)) fun w hw => by
      have hw' : sw.act₂ g (sw.act₂ g⁻¹ w) = w := by
        rw [← Function.comp_apply (f := sw.act₂ g), ← LinearIsometryEquiv.coe_mul, ← map_mul,
          mul_inv_cancel, map_one, LinearIsometryEquiv.coe_one, id_eq]
      rw [← hw', ← map_sub, LinearIsometryEquiv.inner_map_map]
      exact Submodule.starProjection_inner_eq_zero _ _ (a.invariant g⁻¹ w hw)
  have hA : ∀ z : sw.domain a.V₂, ((sw.approx a.V₂ (a.domainRep.ρ g z) : a.V₂) : H₂) =
      sw.act₂ g (sw.approx a.V₂ z) := fun z => by
    change sw.linearPart (sw.act₁ g z) + a.V₂.starProjection (sw.compactPart (sw.act₁ g z)) =
      sw.act₂ g (sw.linearPart z + a.V₂.starProjection (sw.compactPart z))
    rw [sw.linearPart_equivariant, hC, hP, map_add]
  refine congrArg (Quotient.mk _) (congrArg Sum.inl (Subtype.ext (Subtype.ext ?_)))
  change (sw.ε / max sw.ε ‖sw.approx a.V₂ (a.domainRep.ρ g y.1)‖) •
      ((sw.approx a.V₂ (a.domainRep.ρ g y.1) : a.V₂) : H₂) =
    sw.act₂ g ((sw.ε / max sw.ε ‖sw.approx a.V₂ y.1‖) • ((sw.approx a.V₂ y.1 : a.V₂) : H₂))
  have hn : ‖sw.approx a.V₂ (a.domainRep.ρ g y.1)‖ = ‖sw.approx a.V₂ y.1‖ := by
    rw [← Submodule.norm_coe]
    exact (congrArg norm (hA y.1)).trans ((LinearIsometryEquiv.norm_map _ _).trans
      (Submodule.norm_coe _))
  rw [hn, map_smul]
  exact congrArg (_ • ·) (hA y.1)

section BauerFuruta

variable {H₁ H₂ : Type} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] {sw : SeibergWittenMap H₁ H₂}
  {C : Type*} [Category C] [MonoidalCategory C] [HasShift C (FDRep.realRepresentationRing pin2)]

/-- The source radius `R₀ + 1` of `(SW^apr)^∨` is positive. -/
theorem SeibergWittenMap.R₀_add_one_pos (sw : SeibergWittenMap H₁ H₂) : 0 < sw.R₀ + 1 := by
  linarith [sw.R₀_nonneg]

/-- Naturality in the target: for an equivariant pointed `k : S^{V₂} → S^W`, `BF · Σ^∞ k` is
`Σ^∞ (k ∘ (SW^apr)^∨)`. -/
theorem SeibergWittenMap.bauerFuruta_mul (S : Pin2SuspensionSpectrum C) (a : sw.Approximation)
    {W : Pin2Rep} {t : ℝ} (ht : 0 < t) (k : C(ballSphere a.V₂ sw.ε, ballSphere W.carrier t))
    (hk : Pin2Rep.IsEquivariantPointed (V := a.targetRep) k) :
    GradedMonoid.mk _ (sw.bauerFuruta S a) * GradedMonoid.mk _ (S.sigmaInfty (V := a.targetRep) k)
      = (GradedMonoid.mk _ (S.sigmaInfty (V := a.domainRep) (k.comp a.sphereMap)) : Pin2Stem C) :=
  (S.sigmaInfty_comp (U := a.domainRep) (V := a.targetRep) a.sphereMap k sw.R₀_add_one_pos
    sw.ε_pos ht a.isEquivariantPointed_sphereMap hk).symm

/-- Stabilisation: for every Pin(2)-representation `U`, `Σ^∞` of `(SW^apr)^∨ ∧ id_{S^U}` (any
continuous `F : S^{V₁ ⊕ U} → S^{V₂ ⊕ U}` realising it) is `BF` in `π★`. -/
theorem SeibergWittenMap.bauerFuruta_smash (S : Pin2SuspensionSpectrum C) (a : sw.Approximation)
    (U : Pin2Rep) (F : C(ballSphere (a.domainRep.prod U).carrier (sw.R₀ + 1),
      ballSphere (a.targetRep.prod U).carrier sw.ε))
    (hF : Pin2Rep.IsSmashId (V := a.domainRep) (W := a.targetRep) U sw.R₀_add_one_pos sw.ε_pos
      a.sphereMap F) :
    (GradedMonoid.mk _ (S.sigmaInfty F) : Pin2Stem C) = GradedMonoid.mk _ (sw.bauerFuruta S a) :=
  S.sigmaInfty_smash (V := a.domainRep) (W := a.targetRep) U sw.R₀_add_one_pos sw.ε_pos
    a.sphereMap F a.isEquivariantPointed_sphereMap hF

/-- `BF` depends only on the equivariant pointed homotopy class of `(SW^apr)^∨`. -/
theorem SeibergWittenMap.bauerFuruta_eq_of_homotopy (S : Pin2SuspensionSpectrum C)
    (a : sw.Approximation) {f' : C(ballSphere (sw.domain a.V₂) (sw.R₀ + 1), ballSphere a.V₂ sw.ε)}
    (F : a.sphereMap.Homotopy f')
    (hF : ∀ t, Pin2Rep.IsEquivariantPointed (V := a.domainRep) (W := a.targetRep) (F.curry t)) :
    sw.bauerFuruta S a = S.sigmaInfty (V := a.domainRep) (W := a.targetRep) f' :=
  S.sigmaInfty_homotopic (V := a.domainRep) (W := a.targetRep) F (by linarith [sw.R₀_nonneg])
    sw.ε_pos hF

end BauerFuruta

/-- A Pin(2)-intertwiner as a morphism of `FDRep`. -/
def fdRepHom {A B : Type} [AddCommGroup A] [Module ℝ A] [Module.Finite ℝ A] [AddCommGroup B]
    [Module ℝ B] [Module.Finite ℝ B] {ρA : Representation ℝ pin2 A}
    {ρB : Representation ℝ pin2 B} (f : A →ₗ[ℝ] B) (hf : ∀ g x, f (ρA g x) = ρB g (f x)) :
    FDRep.of ρA ⟶ FDRep.of ρB where
  hom := FGModuleCat.ofHom f
  comm g := by
    ext x
    exact hf g x

/-- `[V ⊕ U] = [V] + [U]` in `RO(Pin(2))`, as `V × U` is a biproduct in `FDRep`. -/
theorem Pin2Rep.cls_prod (V U : Pin2Rep) : (V.prod U).cls = V.cls + U.cls := by
  let b : Limits.BinaryBicone (FDRep.of V.ρ) (FDRep.of U.ρ) :=
    { pt := FDRep.of (V.ρ.prod U.ρ)
      fst := fdRepHom (LinearMap.fst ℝ V.carrier U.carrier) fun _ _ => rfl
      snd := fdRepHom (LinearMap.snd ℝ V.carrier U.carrier) fun _ _ => rfl
      inl := fdRepHom (LinearMap.inl ℝ V.carrier U.carrier) fun g _ =>
        Prod.ext rfl (map_zero (U.ρ g)).symm
      inr := fdRepHom (LinearMap.inr ℝ V.carrier U.carrier) fun g _ =>
        Prod.ext (map_zero (V.ρ g)).symm rfl
      inl_fst := by ext x; rfl
      inl_snd := by ext x; rfl
      inr_fst := by ext x; rfl
      inr_snd := by ext x; rfl }
  have hb : b.IsBilimit := Limits.isBinaryBilimitOfTotal b (by
    ext x
    all_goals first | exact add_zero _ | exact zero_add _)
  apply Subtype.ext
  show Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _ + Ideal.Quotient.mk _ _
  rw [← map_add, Ideal.Quotient.eq, ← sub_sub]
  exact Ideal.subset_span ⟨_, _, b, ⟨hb⟩, rfl⟩

/-- `id_{S^V} ∧ id_{S^U} = id_{S^{V ⊕ U}}`: the identity of `S^{V ⊕ U}` satisfies `IsSmashId` over
the identity of `S^V` (equal radii, so `s / r = 1`). -/
theorem Pin2Rep.isSmashId_id (V U : Pin2Rep) {r : ℝ} (hr : 0 < r) :
    Pin2Rep.IsSmashId U hr hr (ContinuousMap.id (ballSphere V.carrier r))
      (ContinuousMap.id (ballSphere (V.prod U).carrier r)) := by
  intro x
  obtain ⟨⟨v, u⟩, hx⟩ := x
  have h1 : (r / r) • u = u := by rw [div_self hr.ne', one_smul]
  simp only [ContinuousMap.id_apply]
  unfold Pin2Rep.smashPoint
  simp only [Quotient.lift_mk, Sum.elim_inl]
  congr 2
  exact Subtype.ext (Prod.ext rfl h1.symm)

/-- At the edge `V ⊕ U = 0`, `IsSmashId` leaves `F` of the base point free: over the identity of
`S^0`, the constant map of `S^{0 ⊕ 0}` to the point `0` satisfies it and sends the base point to
`0`, not to the base point. -/
theorem Pin2Rep.exists_isSmashId_zero_map_base_ne :
    ∃ F : C(ballSphere (Pin2Rep.zero.prod Pin2Rep.zero).carrier 1,
        ballSphere (Pin2Rep.zero.prod Pin2Rep.zero).carrier 1),
      Pin2Rep.IsSmashId Pin2Rep.zero one_pos one_pos
        (ContinuousMap.id (ballSphere Pin2Rep.zero.carrier 1)) F ∧
      F Topology.Collapse.base ≠ Topology.Collapse.base := by
  have : Subsingleton (Pin2Rep.zero.prod Pin2Rep.zero).carrier :=
    inferInstanceAs (Subsingleton (PUnit × PUnit))
  refine ⟨ContinuousMap.const _ (Quotient.mk _ (Sum.inl ⟨0, mem_closedBall_self zero_le_one⟩)),
    fun x => ?_, fun h => ?_⟩
  · simp only [ContinuousMap.const_apply, ContinuousMap.id_apply]
    unfold Pin2Rep.smashPoint
    simp only [Quotient.lift_mk, Sum.elim_inl]
    exact congrArg (Quotient.mk _) (congrArg Sum.inl (Subtype.ext (Subsingleton.elim _ _)))
  · rcases Quotient.exact h with h | ⟨h, -⟩
    · exact Sum.inl_ne_inr h
    · exact zero_ne_one ((norm_zero (E := (Pin2Rep.zero.prod Pin2Rep.zero).carrier)).symm.trans h)

/-- Inside the domain, `U ≠ 0`, `IsSmashId` fixes `F` of the base point: over the identity of
`S^0`, every `F : S^{0 ⊕ R̃} → S^{0 ⊕ R̃}` with `IsSmashId` sends the base point to the base point,
as the base point is the class of `(0, 1)`, of norm `1`. -/
theorem Pin2Rep.isSmashId_sign_map_base
    (F : C(ballSphere (Pin2Rep.zero.prod Pin2Rep.sign).carrier 1,
      ballSphere (Pin2Rep.zero.prod Pin2Rep.sign).carrier 1))
    (hF : Pin2Rep.IsSmashId Pin2Rep.sign one_pos one_pos
      (ContinuousMap.id (ballSphere Pin2Rep.zero.carrier 1)) F) :
    F Topology.Collapse.base = Topology.Collapse.base := by
  have hn : ‖(((0 : PUnit), (1 : ℝ)) : (Pin2Rep.zero.prod Pin2Rep.sign).carrier)‖ = 1 :=
    show max ‖(0 : Pin2Rep.zero.carrier)‖ ‖(1 : ℝ)‖ = 1 by
      rw [norm_zero, norm_one, max_eq_right zero_le_one]
  have hb : (Quotient.mk _ (Sum.inl
      ⟨(((0 : PUnit), (1 : ℝ)) : (Pin2Rep.zero.prod Pin2Rep.sign).carrier),
      mem_closedBall_zero_iff.2 hn.le⟩) : ballSphere (Pin2Rep.zero.prod Pin2Rep.sign).carrier 1) =
      Topology.Collapse.base := Quotient.sound (Or.inr ⟨hn, trivial⟩)
  conv_lhs => rw [← hb]
  refine (hF _).trans ?_
  unfold Pin2Rep.smashPoint
  simp only [ContinuousMap.id_apply, Quotient.lift_mk, Sum.elim_inl]
  refine Quotient.sound (Or.inr ⟨?_, trivial⟩)
  show max ‖(0 : Pin2Rep.zero.carrier)‖ ‖(1 / 1 : ℝ) • (1 : ℝ)‖ = 1
  rw [norm_zero, div_one, one_smul, norm_one, max_eq_right zero_le_one]

/-- The trivial `RO(Pin(2))`-shift of the one-object discrete category. -/
instance discretePUnitShift :
    HasShift (Discrete PUnit.{1}) (FDRep.realRepresentationRing pin2) :=
  hasShiftMk _ _
    { F := fun _ => 𝟭 _
      zero := Iso.refl _
      add := fun _ _ => Iso.refl _
      assoc_hom_app := fun _ _ _ _ => Subsingleton.elim _ _
      zero_add_hom_app := fun _ _ => Subsingleton.elim _ _
      add_zero_hom_app := fun _ _ => Subsingleton.elim _ _ }

/-- Degenerate: `Σ^∞` into the one-object discrete category, where every stem is a point. -/
def trivialPin2SuspensionSpectrum : Pin2SuspensionSpectrum (Discrete PUnit.{1}) where
  sigmaInfty _ := ⟨⟨Subsingleton.elim _ _⟩⟩
  sigmaInfty_homotopic _ _ _ _ := Subsingleton.elim _ _
  sigmaInfty_id {V _} _ := Sigma.ext (sub_self V.cls)
    (Subsingleton.helim (congrArg (EquivariantStem (Discrete PUnit.{1})) (sub_self V.cls)) _ _)
  sigmaInfty_comp {U V W _ _ _} _ _ _ _ _ _ _ :=
    Sigma.ext (sub_add_sub_cancel U.cls V.cls W.cls).symm
    (Subsingleton.helim (congrArg (EquivariantStem (Discrete PUnit.{1}))
      (sub_add_sub_cancel U.cls V.cls W.cls).symm) _ _)
  sigmaInfty_smash {V W} U {_ _} _ _ _ _ _ _ :=
    have h : (V.prod U).cls - (W.prod U).cls = V.cls - W.cls :=
      (congrArg₂ (· - ·) (Pin2Rep.cls_prod V U) (Pin2Rep.cls_prod W U)).trans
        (add_sub_add_right_eq_sub V.cls W.cls U.cls)
    Sigma.ext h (Subsingleton.helim (congrArg (EquivariantStem (Discrete PUnit.{1})) h) _ _)

section FurutaMahowald

variable {C : Type*} [Category C] [MonoidalCategory C]
  [HasShift C (FDRep.realRepresentationRing pin2)] {aH : EquivariantStem C (-pin2ClassH)}
  {aR : EquivariantStem C (-pin2GenD)}

/-- Level `p = 0` is excluded: nothing is a Furuta–Mahowald class of level `(0, q)`, although
`a_R̃^q` closes the square `γ ∘ a_H^0 = a_R̃^q`. -/
theorem not_isFurutaMahowaldClass_zero (q : ℕ) (γ : Pin2Stem C) :
    ¬ IsFurutaMahowaldClass aH aR 0 q γ :=
  fun h => absurd h.1 (by norm_num)

/-- The level forces the degree: an FM class of level `(p, q)` lies in `π_{pH - qR̃}`, in the
additive form `p·(-[H]) + deg γ = q·(-D)` of the graded equation. -/
theorem IsFurutaMahowaldClass.fst_eq {p q : ℕ} {γ : Pin2Stem C}
    (h : IsFurutaMahowaldClass aH aR p q γ) : p • (-pin2ClassH) + γ.1 = q • (-pin2GenD) :=
  congrArg Sigma.fst h.2

/-- An FM class of level `(p + 1, q)` composed with `a_H` is one of level `(p, q)`, `p ≥ 1`
(`a_H^{p+1} = a_H^p · a_H`, with `a_H^p` applied first). -/
theorem IsFurutaMahowaldClass.mul_left {p q : ℕ} {γ : Pin2Stem C} (hp : 1 ≤ p)
    (h : IsFurutaMahowaldClass aH aR (p + 1) q γ) :
    IsFurutaMahowaldClass aH aR p q (GradedMonoid.mk _ aH * γ) :=
  ⟨hp, (mul_assoc _ _ _).symm.trans ((congrArg (· * γ) (pow_succ _ p).symm).trans h.2)⟩

/-- An FM class of level `(p, q)` followed by `a_R̃` is one of level `(p, q + 1)`; fails for the
square in the opposite order `γ · a_H^p = a_R̃^q`. -/
theorem IsFurutaMahowaldClass.mul_right {p q : ℕ} {γ : Pin2Stem C}
    (h : IsFurutaMahowaldClass aH aR p q γ) :
    IsFurutaMahowaldClass aH aR p (q + 1) (γ * GradedMonoid.mk _ aR) :=
  ⟨h.1, (mul_assoc _ _ _).symm.trans ((congrArg (· * GradedMonoid.mk _ aR) h.2).trans
    (pow_succ _ _).symm)⟩

end FurutaMahowald

/-- The zero representation has dimension `0`. -/
theorem Pin2Rep.finrank_zero : Module.finrank ℝ Pin2Rep.zero.carrier = 0 :=
  Module.finrank_zero_of_subsingleton (M := PUnit)

/-- `[H] = B + 2(1 + D)` in `RO(Pin(2))`: the class of `Pin2Rep.quaternion` is `pin2ClassH`. -/
theorem Pin2Rep.cls_quaternion : Pin2Rep.quaternion.cls = pin2ClassH :=
  (sub_add_cancel _ _).symm

/-- `[R̃] = D` in `RO(Pin(2))`: the class of `Pin2Rep.sign` is `pin2GenD`. -/
theorem Pin2Rep.cls_sign : Pin2Rep.sign.cls = pin2GenD := rfl

/-- `S^0 ↪ S^V` sends the point `0` of `S^0` to the point `0` of `S^V`, not to the base point. -/
theorem Pin2Rep.fixedPointInclusion_ne_base (V : Pin2Rep) :
    V.fixedPointInclusion (Quotient.mk _ (Sum.inl ⟨0, mem_closedBall_self zero_le_one⟩)) ≠
      Topology.Collapse.base := by
  intro h
  rcases Quotient.exact h with h | ⟨h, -⟩
  · exact Sum.inl_ne_inr h
  · exact zero_ne_one ((norm_zero (E := V.carrier)).symm.trans h)

/-- `S^0 ↪ S^0` is the identity. -/
theorem Pin2Rep.fixedPointInclusion_zero :
    Pin2Rep.zero.fixedPointInclusion = ContinuousMap.id _ := by
  have : Subsingleton Pin2Rep.zero.carrier := inferInstanceAs (Subsingleton PUnit)
  ext x
  induction x using Quotient.inductionOn with | h p => ?_
  rcases p with y | _
  · exact congrArg (Quotient.mk _) (congrArg Sum.inl (Subtype.ext (Subsingleton.elim _ _)))
  · rfl

section EulerClass

open MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C]
  [HasShift C (FDRep.realRepresentationRing pin2)]

/-- The Euler class of the zero representation is the unit: `a_0 = 1`. -/
theorem Pin2SuspensionSpectrum.eulerClass_zero (S : Pin2SuspensionSpectrum C) :
    (GradedMonoid.mk _ (S.eulerClass Pin2Rep.zero) : Pin2Stem C) = 1 := by
  refine Eq.trans (congrArg (fun f => (GradedMonoid.mk _ (S.sigmaInfty (V := Pin2Rep.zero)
    (W := Pin2Rep.zero) f) : Pin2Stem C)) Pin2Rep.fixedPointInclusion_zero) ?_
  exact S.sigmaInfty_id (V := Pin2Rep.zero) one_pos

/-- The product of `Pin2Stem C` is `x` first, then `y` shifted:
`x · y = (𝟙 → 𝟙⟦-a⟧ → 𝟙⟦-a-b⟧)`; so `a_H^p · γ` is `γ ∘ a_H^p`. -/
theorem Pin2Stem.mk_mul_mk {a b : FDRep.realRepresentationRing pin2} (x : EquivariantStem C a)
    (y : EquivariantStem C b) :
    (GradedMonoid.mk a x * GradedMonoid.mk b y : Pin2Stem C) = GradedMonoid.mk (a + b)
      (show 𝟙_ C ⟶ (𝟙_ C)⟦-(a + b)⟧ from (x : 𝟙_ C ⟶ (𝟙_ C)⟦-a⟧) ≫
        (y : 𝟙_ C ⟶ (𝟙_ C)⟦-b⟧)⟦-a⟧' ≫
          (shiftFunctorAdd' C (-b) (-a) (-(a + b)) (neg_add_rev a b).symm).inv.app (𝟙_ C)) :=
  rfl

/-- A stem of degree `τ` is a map `𝟙 → 𝟙⟦-τ⟧`, equivalently `𝟙⟦τ⟧ → 𝟙`: `π_τ`, not `π_{-τ}`. -/
theorem equivariantStem_equiv_shift_hom (τ : FDRep.realRepresentationRing pin2) :
    Nonempty (EquivariantStem C τ ≃ ((shiftFunctor C τ).obj (𝟙_ C) ⟶ 𝟙_ C)) :=
  ⟨((shiftEquiv C τ).toAdjunction.homEquiv _ _).symm⟩

/-- Level `p = 0` is excluded for `IsFurutaMahowaldClassOf` too. -/
theorem not_isFurutaMahowaldClassOf_zero (S : Pin2SuspensionSpectrum C) (q : ℕ)
    (γ : Pin2Stem C) : ¬ IsFurutaMahowaldClassOf S 0 q γ :=
  fun h => absurd h.1 (by norm_num)

/-- The level forces the degree: `p·([0] - [H]) + deg γ = q·([0] - [R̃])`. -/
theorem IsFurutaMahowaldClassOf.fst_eq {S : Pin2SuspensionSpectrum C} {p q : ℕ}
    {γ : Pin2Stem C} (h : IsFurutaMahowaldClassOf S p q γ) :
    p • (Pin2Rep.zero.cls - Pin2Rep.quaternion.cls) + γ.1 =
      q • (Pin2Rep.zero.cls - Pin2Rep.sign.cls) :=
  congrArg Sigma.fst h.2

end EulerClass

namespace Pin2FMToy

open MonoidalCategory

/-- The trivial `RO(Pin(2))`-shift of a category (every shift functor the identity). -/
abbrev unitShift (D : Type*) [Category D] : HasShift D (FDRep.realRepresentationRing pin2) :=
  hasShiftMk _ _
    { F := fun _ => 𝟭 _
      zero := Iso.refl _
      add := fun _ _ => Iso.refl _
      assoc_hom_app := fun _ _ _ _ => by simp
      zero_add_hom_app := fun _ _ => by simp
      add_zero_hom_app := fun _ _ => by simp }

/-- `ℚ`-modules, with the trivial shift below. -/
abbrev Q := ModuleCat.{0} ℚ

attribute [local instance] unitShift

/-- A stem of `Q` as an endomorphism of `𝟙 = ℚ`. -/
def toEnd (x : Pin2Stem Q) : 𝟙_ Q ⟶ 𝟙_ Q := x.2

/-- The product of stems of `Q` is composition. -/
theorem toEnd_mul (x y : Pin2Stem Q) : toEnd (x * y) = toEnd x ≫ toEnd y := by
  obtain ⟨a, x⟩ := x
  obtain ⟨b, y⟩ := y
  change ShiftedHom.comp x y (neg_add_rev a b).symm = (x ≫ y : 𝟙_ Q ⟶ 𝟙_ Q)
  simp [ShiftedHom.comp, shiftFunctorAdd']
  rfl

/-- The unit stem of `Q` is the identity. -/
theorem toEnd_one : toEnd 1 = 𝟙 _ := by
  change ShiftedHom.mk₀ (-0 : FDRep.realRepresentationRing pin2) neg_zero (𝟙 (𝟙_ Q)) = 𝟙 _
  simp [ShiftedHom.mk₀, shiftFunctorZero']
  rfl

/-- Stems of `Q` are equal when degrees and endomorphisms are. -/
theorem ext' {x y : Pin2Stem Q} (h1 : x.1 = y.1) (h2 : toEnd x = toEnd y) : x = y := by
  obtain ⟨a, x⟩ := x
  obtain ⟨b, y⟩ := y
  cases h1
  exact congrArg (Sigma.mk a) h2

/-- `Σ^∞` into `Q` sending every map to the unit of its degree. -/
def unitS : Pin2SuspensionSpectrum Q where
  sigmaInfty _ := (𝟙 (𝟙_ Q) : 𝟙_ Q ⟶ 𝟙_ Q)
  sigmaInfty_homotopic _ _ _ _ := rfl
  sigmaInfty_id {V _} _ := ext' (sub_self V.cls) toEnd_one.symm
  sigmaInfty_comp {U V W _ _ _} _ _ _ _ _ _ _ :=
    ext' (sub_add_sub_cancel U.cls V.cls W.cls).symm
      (by rw [toEnd_mul]; exact (Category.comp_id _).symm)
  sigmaInfty_smash {V W} U {_ _} _ _ _ _ _ _ :=
    ext' ((congrArg₂ (· - ·) (Pin2Rep.cls_prod V U) (Pin2Rep.cls_prod W U)).trans
        (add_sub_add_right_eq_sub V.cls W.cls U.cls)) rfl

/-- `γ = 2` in degree `H`. -/
abbrev gammaToy : Pin2Stem Q := ⟨pin2ClassH, ((2 : ℚ) • 𝟙 (𝟙_ Q) : 𝟙_ Q ⟶ 𝟙_ Q)⟩

/-- A free `a_H = 1/2` in degree `-H`. -/
abbrev aHToy : EquivariantStem Q (-pin2ClassH) := ((1 / 2 : ℚ) • 𝟙 (𝟙_ Q) : 𝟙_ Q ⟶ 𝟙_ Q)

/-- A free `a_R̃ = 1` in degree `-R̃`. -/
abbrev aRToy : EquivariantStem Q (-pin2GenD) := (𝟙 (𝟙_ Q) : 𝟙_ Q ⟶ 𝟙_ Q)

/-- `a_H · γ = 1` for the free `a_H = 1/2`. -/
theorem mul_gammaToy : (GradedMonoid.mk _ aHToy : Pin2Stem Q) * gammaToy = 1 := by
  refine ext' (neg_add_cancel pin2ClassH)
    ((toEnd_mul _ _).trans (Eq.trans ?_ toEnd_one.symm))
  change ((1 / 2 : ℚ) • 𝟙 (𝟙_ Q)) ≫ ((2 : ℚ) • 𝟙 (𝟙_ Q)) = 𝟙 (𝟙_ Q)
  rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]
  norm_num

/-- `γ = 2` is of level `(1, 0)` for the free classes `a_H = 1/2`, `a_R̃ = 1`. -/
theorem isFurutaMahowaldClass_toy : IsFurutaMahowaldClass aHToy aRToy 1 0 gammaToy :=
  ⟨le_rfl, (congrArg (· * gammaToy) (pow_one _)).trans (mul_gammaToy.trans (pow_zero _).symm)⟩

/-- For `a_H = Σ^∞ (S^0 ↪ S^H) = 1`, `a_H · γ = 2 ≠ 1`. -/
theorem eulerH_mul_gammaToy_ne :
    (GradedMonoid.mk _ (unitS.eulerClass Pin2Rep.quaternion) : Pin2Stem Q) * gammaToy ≠ 1 := by
  intro h
  have h2 := (toEnd_mul _ _).symm.trans ((congrArg toEnd h).trans toEnd_one)
  change 𝟙 (𝟙_ Q) ≫ ((2 : ℚ) • 𝟙 (𝟙_ Q)) = 𝟙 (𝟙_ Q) at h2
  rw [Category.id_comp] at h2
  have h3 := congrArg (fun f : 𝟙_ Q ⟶ 𝟙_ Q => f.hom (1 : ℚ)) h2
  norm_num at h3

/-- `γ = 2` is not of level `(1, 0)` for `unitS`. -/
theorem not_isFurutaMahowaldClassOf_toy : ¬ IsFurutaMahowaldClassOf unitS 1 0 gammaToy :=
  fun h => eulerH_mul_gammaToy_ne
    ((congrArg (· * gammaToy) (pow_one _)).symm.trans (h.2.trans (pow_zero _)))

/-- A graded endomorphism of `X` under the trivial shift, as a map `X ⟶ X`. -/
def toEndOf {D : Type*} [Category D] {X : D}
    (x : GradedMonoid (ShiftedGradedEnd (R := FDRep.realRepresentationRing pin2) X)) : X ⟶ X :=
  x.2

/-- Under the trivial shift the product of `ShiftedGradedEnd X` is composition, the left
factor first. -/
theorem toEndOf_mul {D : Type*} [Category D] {X : D}
    (x y : GradedMonoid (ShiftedGradedEnd (R := FDRep.realRepresentationRing pin2) X)) :
    toEndOf (x * y) = toEndOf x ≫ toEndOf y := by
  obtain ⟨a, x⟩ := x
  obtain ⟨b, y⟩ := y
  change ShiftedHom.comp x y (neg_add_rev a b).symm = (x ≫ y : X ⟶ X)
  simp only [ShiftedHom.comp, shiftFunctorAdd', eqToIso_refl, Iso.refl_trans]
  exact congrArg (x ≫ ·) (Category.comp_id y)

/-- Dictionary: for `ℚ`-modules with the trivial shift, `x · y` applies `x` first, then `y`. -/
theorem shiftedGradedEnd_mul_apply {X : ModuleCat.{0} ℚ}
    (x y : GradedMonoid (ShiftedGradedEnd (R := FDRep.realRepresentationRing pin2) X)) (v : X) :
    (toEndOf (x * y)).hom v = (toEndOf y).hom ((toEndOf x).hom v) := by
  rw [toEndOf_mul]
  rfl

/-- Dictionary: the product of `ShiftedGradedEnd` is the left factor first. On `ℚ²` with the
trivial shift, for the projection `p (a, b) = (a, 0)` and the swap `s (a, b) = (b, a)`, `p · s`
sends `(1, 0)` to `(0, 1) = s (p (1, 0))` and `s · p` sends it to `0 = p (s (1, 0))`. -/
theorem shiftedGradedEnd_mul_left_first :
    (toEndOf
      (GradedMonoid.mk (A := ShiftedGradedEnd (R := FDRep.realRepresentationRing pin2)
          (ModuleCat.of ℚ (ℚ × ℚ))) 0
        (ModuleCat.ofHom (LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.fst ℚ ℚ ℚ)) *
      GradedMonoid.mk (A := ShiftedGradedEnd (R := FDRep.realRepresentationRing pin2)
          (ModuleCat.of ℚ (ℚ × ℚ))) 0
        (ModuleCat.ofHom ((LinearMap.snd ℚ ℚ ℚ).prod (LinearMap.fst ℚ ℚ ℚ))))).hom (1, 0) =
      (0, 1) ∧
    (toEndOf
      (GradedMonoid.mk (A := ShiftedGradedEnd (R := FDRep.realRepresentationRing pin2)
          (ModuleCat.of ℚ (ℚ × ℚ))) 0
        (ModuleCat.ofHom ((LinearMap.snd ℚ ℚ ℚ).prod (LinearMap.fst ℚ ℚ ℚ))) *
      GradedMonoid.mk (A := ShiftedGradedEnd (R := FDRep.realRepresentationRing pin2)
          (ModuleCat.of ℚ (ℚ × ℚ))) 0
        (ModuleCat.ofHom (LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.fst ℚ ℚ ℚ)))).hom (1, 0) = (0, 0) := by
  refine ⟨(shiftedGradedEnd_mul_apply _ _ _).trans ?_,
    (shiftedGradedEnd_mul_apply _ _ _).trans ?_⟩
  · change ((LinearMap.snd ℚ ℚ ℚ).prod (LinearMap.fst ℚ ℚ ℚ))
      ((LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.fst ℚ ℚ ℚ) (1, 0)) = (0, 1)
    simp only [LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.inl_apply,
      LinearMap.prod_apply]
    rfl
  · change (LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.fst ℚ ℚ ℚ)
      (((LinearMap.snd ℚ ℚ ℚ).prod (LinearMap.fst ℚ ℚ ℚ)) (1, 0)) = (0, 0)
    simp only [LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.inl_apply,
      LinearMap.prod_apply]
    rfl

/-- The scale `2 ^ dim V / 2 ^ dim W`. -/
def dimScale (V W : Pin2Rep) : ℚ :=
  2 ^ Module.finrank ℝ V.carrier / 2 ^ Module.finrank ℝ W.carrier

/-- `Σ^∞` into `Q` sending a map `S^V → S^W` to `2 ^ dim V / 2 ^ dim W` times the unit. -/
def scaledS : Pin2SuspensionSpectrum Q where
  sigmaInfty {V W _ _} _ := (dimScale V W • 𝟙 (𝟙_ Q) : 𝟙_ Q ⟶ 𝟙_ Q)
  sigmaInfty_homotopic _ _ _ _ := rfl
  sigmaInfty_id {V _} _ := ext' (sub_self V.cls) (by
    rw [toEnd_one]
    change dimScale V V • 𝟙 (𝟙_ Q) = 𝟙 (𝟙_ Q)
    rw [dimScale, div_self (pow_ne_zero _ two_ne_zero), one_smul])
  sigmaInfty_comp {U V W _ _ _} _ _ _ _ _ _ _ :=
    ext' (sub_add_sub_cancel U.cls V.cls W.cls).symm (by
      rw [toEnd_mul]
      change dimScale U W • 𝟙 (𝟙_ Q) = (dimScale U V • 𝟙 (𝟙_ Q)) ≫ (dimScale V W • 𝟙 (𝟙_ Q))
      rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, dimScale, dimScale,
        dimScale, div_mul_div_cancel₀ (pow_ne_zero _ two_ne_zero)])
  sigmaInfty_smash {V W} U {_ _} _ _ _ _ _ _ :=
    ext' ((congrArg₂ (· - ·) (Pin2Rep.cls_prod V U) (Pin2Rep.cls_prod W U)).trans
        (add_sub_add_right_eq_sub V.cls W.cls U.cls)) (by
      change dimScale (V.prod U) (W.prod U) • 𝟙 (𝟙_ Q) = dimScale V W • 𝟙 (𝟙_ Q)
      have hV : Module.finrank ℝ (V.prod U).carrier =
          Module.finrank ℝ V.carrier + Module.finrank ℝ U.carrier := Module.finrank_prod
      have hW : Module.finrank ℝ (W.prod U).carrier =
          Module.finrank ℝ W.carrier + Module.finrank ℝ U.carrier := Module.finrank_prod
      rw [dimScale, dimScale, hV, hW, pow_add, pow_add,
        mul_div_mul_right _ _ (pow_ne_zero _ two_ne_zero)])

/-- For `scaledS`, `a_H = Σ^∞ (S^0 ↪ S^H)` is `1 / 16`, as `dim H = 4`. -/
theorem toEnd_scaledS_eulerClass_quaternion :
    toEnd (GradedMonoid.mk _ (scaledS.eulerClass Pin2Rep.quaternion)) =
      (1 / 16 : ℚ) • 𝟙 (𝟙_ Q) := by
  change dimScale Pin2Rep.zero Pin2Rep.quaternion • 𝟙 (𝟙_ Q) = _
  rw [dimScale, Pin2Rep.finrank_zero,
    show Module.finrank ℝ Pin2Rep.quaternion.carrier = 4 from Quaternion.finrank_eq_four]
  norm_num

/-- `unitS` and `scaledS` give different `a_H` (`1` and `1 / 16`). -/
theorem eulerClass_quaternion_unitS_ne_scaledS :
    (GradedMonoid.mk _ (unitS.eulerClass Pin2Rep.quaternion) : Pin2Stem Q) ≠
      GradedMonoid.mk _ (scaledS.eulerClass Pin2Rep.quaternion) := fun h => by
  have h2 := (congrArg toEnd h).trans toEnd_scaledS_eulerClass_quaternion
  change 𝟙 (𝟙_ Q) = _ at h2
  have h3 := congrArg (fun f : 𝟙_ Q ⟶ 𝟙_ Q => f.hom (1 : ℚ)) h2
  norm_num at h3

end Pin2FMToy

/-- The Euler classes are not free: there are a `Σ^∞` and a class `γ` of level `(1, 0)` for some
classes `a_H`, `a_R̃` that is not of level `(1, 0)` for `a_H`, `a_R̃` computed from `Σ^∞`. -/
theorem exists_isFurutaMahowaldClassOf_ne_free :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : MonoidalCategory C)
      (_ : HasShift C (FDRep.realRepresentationRing pin2)) (S : Pin2SuspensionSpectrum C)
      (γ : Pin2Stem C), (∃ (aH : EquivariantStem C (-pin2ClassH))
        (aR : EquivariantStem C (-pin2GenD)), IsFurutaMahowaldClass aH aR 1 0 γ) ∧
      ¬ IsFurutaMahowaldClassOf S 1 0 γ :=
  ⟨Pin2FMToy.Q, inferInstance, inferInstance, Pin2FMToy.unitShift _, Pin2FMToy.unitS,
    Pin2FMToy.gammaToy, ⟨Pin2FMToy.aHToy, Pin2FMToy.aRToy,
      Pin2FMToy.isFurutaMahowaldClass_toy⟩, Pin2FMToy.not_isFurutaMahowaldClassOf_toy⟩

/-- `Pin2SuspensionSpectrum` does not determine `Σ^∞`: one category `C` carries two terms whose
Euler classes `a_H = Σ^∞ (S^0 ↪ S^H)` differ (`1` and `1 / 16`). -/
theorem exists_pin2SuspensionSpectrum_eulerClass_ne :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : MonoidalCategory C)
      (_ : HasShift C (FDRep.realRepresentationRing pin2)) (S S' : Pin2SuspensionSpectrum C),
      (GradedMonoid.mk _ (S.eulerClass Pin2Rep.quaternion) : Pin2Stem C) ≠
        GradedMonoid.mk _ (S'.eulerClass Pin2Rep.quaternion) := by
  refine ⟨Pin2FMToy.Q, inferInstance, inferInstance, Pin2FMToy.unitShift _, Pin2FMToy.unitS,
    Pin2FMToy.scaledS, Pin2FMToy.eulerClass_quaternion_unitS_ne_scaledS⟩

/-- The approximated map is the `V₂`-part of the whole map: on `V₁ = L⁻¹(V₂)`, `SW^apr x` and
`SW x = L x + C x` have the same inner product with every `v ∈ V₂`, i.e.
`SW^apr = pr_{V₂} ∘ SW` there; the compact part `C` is projected, not dropped.
Catalogue: ht-con-approximated-seiberg-witten-map-and-induced-map-of-represent. -/
theorem SeibergWittenMap.inner_approx_eq_inner_map :
    ∀ (H₁ H₂ : Type) [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
      [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
      (sw : SeibergWittenMap H₁ H₂) (V₂ : Submodule ℝ H₂) [FiniteDimensional ℝ V₂]
      (x : sw.domain V₂) (v : V₂),
      inner ℝ ((sw.approx V₂ x : V₂) : H₂) (v : H₂) =
        inner ℝ (sw.linearPart x + sw.compactPart x) (v : H₂) := by
  intro H₁ H₂ _ _ _ _ _ _ sw V₂ _ x v
  have : CompleteSpace V₂ := FiniteDimensional.complete ℝ V₂
  change inner ℝ (((⟨sw.linearPart x, x.2⟩ : V₂) +
    V₂.orthogonalProjectionOnto (sw.compactPart x) : V₂) : H₂) (v : H₂) = _
  rw [Submodule.coe_add, inner_add_left, inner_add_left]
  congr 1
  exact (V₂.coe_inner _ _).symm.trans (V₂.inner_orthogonalProjectionOnto_eq_of_mem_right v _)

/-- Left multiplication by a unit quaternion of Pin(2), a linear isometry of `ℍ`. -/
def pin2LeftMulIso (g : pin2) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] where
  toFun x := ((g : unitary ℍ[ℝ]) : ℍ[ℝ]) * x
  invFun x := star ((g : unitary ℍ[ℝ]) : ℍ[ℝ]) * x
  map_add' := mul_add _
  map_smul' c x := mul_smul_comm c _ x
  left_inv x := by
    simp only [← mul_assoc, Unitary.star_mul_self_of_mem (g : unitary ℍ[ℝ]).2, one_mul]
  right_inv x := by
    simp only [← mul_assoc, Unitary.mul_star_self_of_mem (g : unitary ℍ[ℝ]).2, one_mul]
  norm_map' x := by simp [norm_mul]

/-- The action of Pin(2) on `ℍ` by left multiplication. -/
def pin2LeftMulAct : pin2 →* (ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) where
  toFun := pin2LeftMulIso
  map_one' := LinearIsometryEquiv.ext fun x => by simp [pin2LeftMulIso]
  map_mul' g h := LinearIsometryEquiv.ext fun x => by simp [pin2LeftMulIso, mul_assoc]

/-- `g ↦ g x` is continuous on Pin(2) for left multiplication on `ℍ`. -/
theorem continuous_pin2LeftMulAct (v : ℍ[ℝ]) : Continuous fun g => pin2LeftMulAct g v := by
  have hc : Continuous fun g : pin2 => ((g : unitary ℍ[ℝ]) : ℍ[ℝ]) :=
    continuous_subtype_val.comp continuous_subtype_val
  exact hc.mul continuous_const

/-- The Seiberg–Witten-type map `SW x = x + ‖x‖² x` on `ℍ`, with Pin(2) acting on both
sides by left multiplication: `L = id`, `C x = ‖x‖² x`, `ε = 1`, `R₀ = 1`. -/
def cubicSW : SeibergWittenMap ℍ[ℝ] ℍ[ℝ] where
  act₁ := pin2LeftMulAct
  act₂ := pin2LeftMulAct
  continuous_act₁ := continuous_pin2LeftMulAct
  continuous_act₂ := continuous_pin2LeftMulAct
  linearPart := ContinuousLinearMap.id ℝ ℍ[ℝ]
  isFredholm :=
    { isStrictMap := by exact Topology.IsStrictMap.id
      isClosed_range := Submodule.closed_of_finiteDimensional _
      finite_ker := inferInstance
      finite_coker := Submodule.CoFG.of_finite
      closedComplemented_ker :=
        (ContinuousLinearMap.id ℝ ℍ[ℝ]).ker_closedComplemented_of_finiteDimensional_range }
  compactPart x := (‖x‖ ^ 2) • x
  continuous_compactPart := by fun_prop
  isCompact_closure_image s hs := by
    obtain ⟨r, hr⟩ := hs.subset_closedBall 0
    refine (isCompact_closedBall (0 : ℍ[ℝ]) (|r| ^ 2 * |r|)).of_isClosed_subset isClosed_closure
      (closure_minimal ?_ isClosed_closedBall)
    rintro _ ⟨x, hx, rfl⟩
    have h := mem_closedBall_zero_iff.1 (hr hx)
    have h' : ‖x‖ ≤ |r| := h.trans (le_abs_self r)
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg x) h' 2) h' (norm_nonneg x) (by positivity)
  R₀ := 1
  ε := 1
  ε_pos := one_pos
  norm_map_zero_le := by simp
  norm_le_of_norm_map_le x hx := by
    have h : (1 + ‖x‖ ^ 2) * ‖x‖ ≤ 1 := by
      have e : (ContinuousLinearMap.id ℝ ℍ[ℝ]) x + (‖x‖ ^ 2) • x = (1 + ‖x‖ ^ 2) • x := by
        rw [add_smul, one_smul]; rfl
      rwa [e, norm_smul, Real.norm_of_nonneg (by positivity)] at hx
    nlinarith [norm_nonneg x, sq_nonneg ‖x‖]
  linearPart_equivariant _ _ := rfl
  map_equivariant g x := by
    have hg : ‖((g : unitary ℍ[ℝ]) : ℍ[ℝ])‖ = 1 :=
      CStarRing.norm_of_mem_unitary (g : unitary ℍ[ℝ]).2
    simp only [pin2LeftMulAct, pin2LeftMulIso, MonoidHom.coe_mk, OneHom.coe_mk,
      LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      ContinuousLinearMap.id_apply, norm_mul, hg, one_mul, mul_add, mul_smul_comm]

/-- A Seiberg–Witten map with a non-trivial Pin(2)-action and a non-zero compact part exists:
the cubic map `x ↦ x + ‖x‖² x` on `ℍ`, with `-1 ∈ Pin(2)` acting by `x ↦ -x`.
Catalogue: ht-con-seiberg-witten-map-2. -/
theorem exists_seibergWittenMap_nontrivial :
    ∃ sw : SeibergWittenMap ℍ[ℝ] ℍ[ℝ],
      (∃ (g : pin2) (x : ℍ[ℝ]), sw.act₁ g x ≠ x) ∧ sw.compactPart 1 ≠ 0 := by
  refine ⟨cubicSW, ⟨⟨-1, ?_⟩, 1, ?_⟩, ?_⟩
  · refine mem_pin2.2 (Or.inl ⟨?_, ?_⟩)
    · change (-(1 : ℍ[ℝ])).imJ = 0
      simp
    · change (-(1 : ℍ[ℝ])).imK = 0
      simp
  · change -(1 : ℍ[ℝ]) * 1 ≠ 1
    rw [mul_one]
    intro h
    have h1 := congrArg (fun q : ℍ[ℝ] => q.re) h
    norm_num at h1
  · change (‖(1 : ℍ[ℝ])‖ ^ 2) • (1 : ℍ[ℝ]) ≠ 0
    simp

end Quaternion

