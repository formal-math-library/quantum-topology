/-
The parallel transport of the connection on the Chern–Simons line bundle.
-/
import Canon.Lemmas.ChernSimons.LineOperations
import Canon.Lemmas.ChernSimons.Prequantum.Families

/-!
# The connection on the Chern–Simons lines

The actions of cylinders transport the lines along smooth paths of connections. The transport is
the isometry that is determined by one classifying family and one fundamental cycle; it composes,
ignores smooth reparametrisations, and parallel choices of vectors are smooth sections.

## Main results

* `ChernSimons.exists_isTransport`
* `ChernSimons.IsTransport.trans`, `ChernSimons.IsTransport.comp_eq`
* `ChernSimons.IsTransport.reparam`, `ChernSimons.IsTransport.reparam_eq`
* `ChernSimons.isTransport_const`
* `ChernSimons.isSmoothSection_of_parallel`, `ChernSimons.IsSmoothSection.smul`
* `ChernSimons.connection_clauses`
-/

open Bundle MulOpposite Manifold
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernSimons

open UniversalData
open SurfaceBundle (IsFamilyMap exists_classifyingFamily isClassifyingFamily_iff)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} {D : UniversalData I G ξ lam}
  {P : SurfaceBundle I G} {γ : ℝ → P.Connection}

/-- A transport is determined by the path of connections. -/
theorem IsTransport.unique (hγ : P.IsSmoothFamily γ) {a b : ℝ}
    {T T' : D.line (P.field (γ a)).surface.orientation (P.field (γ a)).connection →ₗ[ℂ] D.line
        (P.field (γ b)).surface.orientation (P.field (γ b)).connection}
    (h : IsTransport D P γ a b T) (h' : IsTransport D P γ a b T') : T' = T := by
  obtain ⟨K, k, hK, hk, hkK⟩ := exists_classifyingFamily (D := D) hγ
  obtain ⟨-, ⟨y⟩⟩ := exists_classifying_cycle D (P.field (γ a))
  refine LinearMap.ext fun σ => lineOf_ext_apply (F := ⟨_, IsFamilyMap.slice hK b⟩) (y := y) ?_
  rw [h'.2 σ K k hk hK hkK ⟨_, IsFamilyMap.slice hK a⟩ _ (fun _ => rfl) (fun _ => rfl) y,
    h.2 σ K k hk hK hkK ⟨_, IsFamilyMap.slice hK a⟩ _ (fun _ => rfl) (fun _ => rfl) y]

/-- The relation of one classifying family at one cycle makes a transport. -/
theorem isTransport_of_apply_eq (hγ : P.IsSmoothFamily γ) {a b : ℝ}
    {K : ℝ × P.bundle.E → D.bundle.E} (hK : P.IsClassifyingFamily D γ K)
    {k : ℝ × P.surface.carrier → D.B} (hk : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) D.IB ∞ k)
    (hkK : ∀ t q, k (t, P.bundle.proj q) = D.bundle.proj (K (t, q)))
    {y : SmoothFundamentalCycle P.surface.orientation 2}
    {T : D.line (P.field (γ a)).surface.orientation (P.field (γ a)).connection →ₗ[ℂ] D.line
        (P.field (γ b)).surface.orientation (P.field (γ b)).connection}
    (h : ∀ σ, (T σ).1 ⟨_, IsFamilyMap.slice hK b⟩ y =
      D.productPhase hk (Finsupp.single (segmentPath a b) 1) y.chain *
        σ.1 ⟨_, IsFamilyMap.slice hK a⟩ y) : IsTransport D P γ a b T :=
  ⟨hγ, fun σ _ _ hk' hK' hkK' _ _ hFa hFb _ => segmentPhase_independent hk hk' hK hK' hkK hkK'
    (fun _ => rfl) (fun _ => rfl) hFa hFb (h σ) _⟩

/-- **The transport along a smooth path of connections** exists, is unique and is an isometry. -/
theorem exists_isTransport (hγ : P.IsSmoothFamily γ) (a b : ℝ) :
    ∃ T, IsTransport D P γ a b T ∧ (∀ T', IsTransport D P γ a b T' → T' = T) ∧
      IsIsometry D T := by
  obtain ⟨K, k, hK, hk, hkK⟩ := exists_classifyingFamily (D := D) hγ
  obtain ⟨-, ⟨y⟩⟩ := exists_classifying_cycle D (P.field (γ a))
  obtain ⟨u, hu, -⟩ := exists_isUnitVector D (P.field (γ b))
  set Fa : PrincipalBundle.connectionMaps D.connection (γ a).1 := ⟨_, IsFamilyMap.slice hK a⟩
  set Fb : PrincipalBundle.connectionMaps D.connection (γ b).1 := ⟨_, IsFamilyMap.slice hK b⟩
  set c := D.productPhase hk (Finsupp.single (segmentPath a b) 1) y.chain
  have hu0 : u.1 Fb y ≠ 0 := norm_ne_zero_iff.1 (by rw [hu Fb y]; exact one_ne_zero)
  let T : D.line (P.field (γ a)).surface.orientation (P.field (γ a)).connection →ₗ[ℂ] D.line
      (P.field (γ b)).surface.orientation (P.field (γ b)).connection :=
    { toFun := fun σ => (c * σ.1 Fa y / u.1 Fb y) • u
      map_add' := fun σ σ' => by
        rw [← add_smul]; congr 1
        show c * (σ.1 Fa y + σ'.1 Fa y) / _ = _
        ring
      map_smul' := fun z σ => by
        rw [RingHom.id_apply, smul_smul]; congr 1
        show c * (z * σ.1 Fa y) / _ = _
        ring }
  have hT : ∀ σ, (T σ).1 Fb y = c * σ.1 Fa y := fun σ => div_mul_cancel₀ _ hu0
  have hc : ‖c‖ = 1 := D.norm_cochainPhase _
  refine ⟨T, isTransport_of_apply_eq hγ hK hk hkK hT,
    fun T' => IsTransport.unique hγ (isTransport_of_apply_eq hγ hK hk hkK hT),
    IsIsometry.of_norm_eq ⟨?_, ?_⟩ ?_⟩
  · intro σ σ' h
    refine lineOf_ext_apply (F := Fa) (y := y) (mul_left_cancel₀ (a := c) ?_ ?_)
    · exact norm_ne_zero_iff.1 (by rw [hc]; exact one_ne_zero)
    · rw [← hT, ← hT, h]
  · intro τ
    obtain ⟨v, hv, -⟩ := exists_isUnitVector D (P.field (γ a))
    have hv0 : v.1 Fa y ≠ 0 := norm_ne_zero_iff.1 (by rw [hv Fa y]; exact one_ne_zero)
    refine ⟨(τ.1 Fb y / (c * v.1 Fa y)) • v, lineOf_ext_apply (F := Fb) (y := y) ?_⟩
    rw [hT]
    show c * (τ.1 Fb y / (c * v.1 Fa y) * v.1 Fa y) = _
    have : c ≠ 0 := norm_ne_zero_iff.1 (by rw [hc]; exact one_ne_zero)
    field_simp
  · intro σ F z F' z'
    rw [norm_lineOf_apply (T σ) F z Fb y, hT, norm_mul, hc, one_mul]
    exact norm_lineOf_apply σ Fa y F' z'

/-- Transports along adjacent intervals compose to a transport. -/
theorem IsTransport.trans {a b c : ℝ}
    {T : D.line (P.field (γ a)).surface.orientation (P.field (γ a)).connection →ₗ[ℂ] D.line
        (P.field (γ b)).surface.orientation (P.field (γ b)).connection}
    {T' : D.line (P.field (γ b)).surface.orientation (P.field (γ b)).connection →ₗ[ℂ] D.line
        (P.field (γ c)).surface.orientation (P.field (γ c)).connection}
    (h : IsTransport D P γ a b T) (h' : IsTransport D P γ b c T') :
    IsTransport D P γ a c (T'.comp T) := by
  refine ⟨h.1, fun σ K k hk hK hkK Fa Fc hFa hFc y => ?_⟩
  rw [LinearMap.comp_apply,
    h'.2 (T σ) K k hk hK hkK ⟨_, IsFamilyMap.slice hK b⟩ Fc (fun _ => rfl) hFc y,
    h.2 σ K k hk hK hkK Fa ⟨_, IsFamilyMap.slice hK b⟩ hFa (fun _ => rfl) y,
    D.segmentPhase_comp hk y.chainBoundary_eq_zero a b c]
  ring

/-- **The transports compose.** -/
theorem IsTransport.comp_eq (hγ : P.IsSmoothFamily γ) {a b c : ℝ}
    {T : D.line (P.field (γ a)).surface.orientation (P.field (γ a)).connection →ₗ[ℂ] D.line
        (P.field (γ b)).surface.orientation (P.field (γ b)).connection}
    {T' : D.line (P.field (γ b)).surface.orientation (P.field (γ b)).connection →ₗ[ℂ] D.line
        (P.field (γ c)).surface.orientation (P.field (γ c)).connection}
    {T'' : D.line (P.field (γ a)).surface.orientation (P.field (γ a)).connection →ₗ[ℂ] D.line
        (P.field (γ c)).surface.orientation (P.field (γ c)).connection}
    (h : IsTransport D P γ a b T) (h' : IsTransport D P γ b c T')
    (h'' : IsTransport D P γ a c T'') : T'' = T'.comp T :=
  IsTransport.unique hγ (h.trans h') h''

/-- The transport over a point is the identity. -/
theorem isTransport_id (hγ : P.IsSmoothFamily γ) (a : ℝ) :
    IsTransport D P γ a a LinearMap.id := by
  refine ⟨hγ, fun σ K k hk hK hkK Fa Fb hFa hFb y => ?_⟩
  obtain rfl : Fb = Fa := Subtype.ext (funext fun q => (hFb q).trans (hFa q).symm)
  rw [LinearMap.id_apply, D.segmentPhase_self hk y.chainBoundary_eq_zero, one_mul]

/-- A transport is one along every smooth reparametrisation. -/
theorem IsTransport.reparam (hγ : P.IsSmoothFamily γ) {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) {a b : ℝ}
    {T : D.line (P.field (γ (r a))).surface.orientation (P.field (γ (r a))).connection →ₗ[ℂ] D.line
        (P.field (γ (r b))).surface.orientation (P.field (γ (r b))).connection}
    (h : IsTransport D P γ (r a) (r b) T) : IsTransport D P (fun t => γ (r t)) a b T := by
  obtain ⟨K, k, hK, hk, hkK⟩ := exists_classifyingFamily (D := D) hγ
  obtain ⟨-, ⟨y⟩⟩ := exists_classifying_cycle D (P.field (γ (r a)))
  refine isTransport_of_apply_eq (hγ.comp hr)
      ((isClassifyingFamily_iff.1 hK).isClassifyingFamily hr.contMDiff)
    (k := fun z => k (r z.1, z.2))
    (hk.comp ((hr.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
    (fun t q => hkK (r t) q) (y := y) fun σ => ?_
  rw [D.segmentPhase_comp_reparam hk y.chainBoundary_eq_zero hr _ (fun _ _ => rfl) a b]
  exact h.2 σ K k hk hK hkK ⟨_, IsFamilyMap.slice hK (r a)⟩ ⟨_, IsFamilyMap.slice hK (r b)⟩
    (fun _ => rfl) (fun _ => rfl) y

/-- **The transports do not depend on the parametrisation.** -/
theorem IsTransport.reparam_eq (hγ : P.IsSmoothFamily γ) {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r)
    {a b : ℝ} {T T' : D.line (P.field (γ (r a))).surface.orientation (P.field (γ
        (r a))).connection →ₗ[ℂ] D.line (P.field (γ (r b))).surface.orientation (P.field (γ
            (r b))).connection}
    (h : IsTransport D P (fun t => γ (r t)) a b T) (h' : IsTransport D P γ (r a) (r b) T') :
    T = T' :=
  IsTransport.unique (hγ.comp hr) (h'.reparam hγ hr) h

/-- The transport of a constant path is the identity. -/
theorem isTransport_const (A : P.Connection) (a b : ℝ) :
    IsTransport D P (fun _ => A) a b LinearMap.id :=
  have hA : P.IsSmoothFamily fun _ : ℝ => A := A.2.contMDiff.comp contMDiff_snd
  IsTransport.reparam (γ := fun _ => A) hA (r := fun _ => 0) contDiff_const (a := a) (b := b)
    (isTransport_id hA 0)

/-- **Parallel choices of vectors are smooth sections.** -/
theorem isSmoothSection_of_parallel (hγ : P.IsSmoothFamily γ)
    {σ : ∀ t, D.line (P.field (γ t)).surface.orientation (P.field (γ t)).connection}
    (hσ : ∀ t T, IsTransport D P γ 0 t T → T (σ 0) = σ t) : IsSmoothSection D P γ σ := by
  refine ⟨hγ, fun c hc K k hk hK hkK F hF y => ?_⟩
  have key : ∀ t, (σ (c t)).1 (F t) y /
      D.productPhase hk (Finsupp.single (segmentPath 0 t) 1) y.chain = (σ (c 0)).1 (F 0) y := by
    intro t
    obtain ⟨T₀, hT₀, -⟩ := exists_isTransport (D := D) hγ 0 (c 0)
    obtain ⟨T, hT, -⟩ := exists_isTransport (D := D) hγ (c 0) (c t)
    have h0 : D.productPhase hk (Finsupp.single (segmentPath 0 t) 1) y.chain ≠ 0 :=
      norm_ne_zero_iff.1 (by rw [productPhase, D.norm_cochainPhase]; exact one_ne_zero)
    rw [← hσ (c t) _ (hT₀.trans hT), LinearMap.comp_apply, hσ (c 0) _ hT₀,
      (hT.reparam hγ hc).2 (σ (c 0)) K k hk hK hkK (F 0) (F t) (hF 0) (hF t) y,
      mul_div_cancel_left₀ _ h0]
  simp only [key]
  exact contDiff_const

/-- A smooth scalar multiple of a smooth section is smooth. -/
theorem IsSmoothSection.smul {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V]
    {γ : V → P.Connection} {σ : ∀ v, D.line (P.field (γ v)).surface.orientation (P.field
        (γ v)).connection} (hσ : IsSmoothSection D P γ σ)
    {f : V → ℂ} (hf : ∀ c : ℝ → V, ContDiff ℝ ∞ c → ContDiff ℝ ∞ fun t => f (c t)) :
    IsSmoothSection D P γ fun v => f v • σ v :=
  ⟨hσ.1, fun c hc K k hk hK hkK F hF y => by
    show ContDiff ℝ ∞ fun t => f (c t) * (σ (c t)).1 (F t) y /
      D.productPhase hk (Finsupp.single (segmentPath 0 t) 1) y.chain
    simp only [mul_div_assoc]
    exact (hf c hc).mul (hσ.2 c hc K k hk hK hkK F hF y)⟩

variable (D P) in
/-- **The connection of the Chern–Simons lines.** -/
theorem connection_clauses : ∀ γ : ℝ → P.Connection, P.IsSmoothFamily γ →
    (∀ a b, ∃ T, IsTransport D P γ a b T ∧ (∀ T', IsTransport D P γ a b T' → T' = T) ∧
      IsIsometry D T) ∧
    (∀ a b c T T' T'', IsTransport D P γ a b T → IsTransport D P γ b c T' →
      IsTransport D P γ a c T'' → T'' = T'.comp T) ∧
    (∀ r : ℝ → ℝ, ContDiff ℝ ∞ r → ∀ a b T T', IsTransport D P (fun t => γ (r t)) a b T →
      IsTransport D P γ (r a) (r b) T' → T = T') ∧
    ∀ σ : ∀ t, D.line (P.field (γ t)).surface.orientation (P.field (γ t)).connection, (∀ t T,
        IsTransport D P γ 0 t T → T (σ 0) = σ t) →
      IsSmoothSection D P γ σ :=
  fun _ hγ => ⟨exists_isTransport hγ, fun _ _ _ _ _ _ => IsTransport.comp_eq hγ,
    fun _ hr _ _ _ _ => IsTransport.reparam_eq hγ hr, fun _ => isSmoothSection_of_parallel hγ⟩

end ChernSimons

end
