/-
A path of almost complex structures for which a curve with a node stays rigid, to a crossing.
-/
import Canon.Lemmas.BareCurves.Freezing.ChangeFields
import Canon.Lemmas.BareCurves.Freezing.NodeMotion
import Canon.Lemmas.BareCurves.Freezing.NodeOperatorPath
import Canon.Lemmas.BareCurves.Freezing.RigidNodes
import Canon.Lemmas.BareCurves.Freezing.Second
import Canon.Lemmas.BareCurves.Position.NodeFunctional

/-!
# From structures that depend on the curve to a crossing

A holomorphic curve with a node is rigid for structures that depend on the time and on the curve.
The structures move, and so does the way in which they depend on the curve, until they depend on the
time only; the curve stays holomorphic and its node rigid all the time, and in the end the curve is
a crossing.

## Main definition

* `BareCurves.IsCrossingFor`: crossings for a path of structures.

## Main results

* `BareCurves.isNodeRigidFor_iff`: the rigidity of nodes is a property of the normal sections.
* `BareCurves.IsNodeRigidFor.exists_path`
-/

open Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X}

section Sections

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [CompactSpace S] {J : EndoField E X} {P : Type} [NormedAddCommGroup P]
  [NormedSpace ℝ P] {J' : P → EndoField E X} {e : P} {u : S → X} {I : S → E →L[ℝ] E}
  {B : ℝ → (S → E) → P} {p₁ p₂ : S} {b₁ b₂ : E →L[ℝ] ℝ}

/-- **The rigidity of nodes is a property of normal sections**, if the parameter does not see
tangent fields. -/
theorem isNodeRigidFor_iff (hu : IsBorderedCurve J i u) (hI : IsNormalRotation J u I)
    (hJ : IsAlmostComplexStructure (J' e)) (hJu : ∀ p, J' e (u p) = J (u p))
    (hB : ∀ τ ξ w, (∀ p, ξ p - w p ∈ range (curveDeriv (E := E) u p)) → B τ ξ = B τ w)
    (hb₁ : ∀ x, b₁ (curveDeriv u p₁ x) = 0) (hb₂ : ∀ x, b₂ (curveDeriv u p₂ x) = 0)
    (h : ∀ ξ ∈ bundleSections i u fun _ => .id ℝ E,
      IsMovingNode i u ξ ↔ b₁ (ξ p₁) + b₂ (ξ p₂) ≠ 0) :
    IsNodeRigidFor i J' e u B ↔ ∀ τ : ℝ, ∀ w ∈ normalSections u i I,
      b₁ (w p₁) + b₂ (w p₂) = 0 → (∀ p b, sheetEquation (fun e _ => J' e) e u (B τ w) w p b ∈
        range (curveDeriv (E := E) u p)) → τ = 0 ∧ w = 0 := by
  have huJ (p b) : curveDeriv (E := E) u p (turn b) =
      structureAt (J' e) (u p) (curveDeriv u p b) := by
    rw [hu.isHolomorphic]
    exact congrArg (fun L : E →L[ℝ] E => L _) (hJu p).symm
  have h1 (τ : ℝ) := forall_bundleSections_iff hu hI (i := i) (R := τ = 0) (Q := fun ξ =>
    b₁ (ξ p₁) + b₂ (ξ p₂) = 0 ∧ ∀ p b, sheetEquation (fun e _ => J' e) e u (B τ ξ) ξ p b ∈
      range (curveDeriv (E := E) u p)) fun ξ w hξ hw hξw h1 => ⟨?_, fun p b => hB τ ξ w hξw ▸
        (sheetEquation_mem_range_iff hJ huJ hu.injective hξ hw hξw _ p b).1 (h1.2 p b)⟩
  · exact ⟨fun h2 τ w hw hw0 h3 => (h1 τ).1 (fun ξ hξ h4 => h2 ξ hξ τ (fun h5 => (h ξ hξ).1 h5 h4.1)
      h4.2) w hw ⟨hw0, h3⟩, fun h2 ξ hξ τ hξn h3 => (h1 τ).2
        (fun w hw h4 => h2 τ w hw h4.1 h4.2) ξ hξ ⟨not_not.1 (mt (h ξ hξ).2 hξn), h3⟩⟩
  · obtain ⟨x, hx⟩ := hξw p₁
    obtain ⟨y, hy⟩ := hξw p₂
    have h2 := hb₁ x
    have h3 := hb₂ y
    rw [hx, map_sub, sub_eq_zero] at h2
    rw [hy, map_sub, sub_eq_zero] at h3
    rw [← h2, ← h3]
    exact h1.1

end Sections

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The curve `u` **crosses a node** at the time `t`, for the structures `J'`: it has a sign, and it
moves through the node, which is hyperbolic or elliptic; the curves that branch off there do not
stay at one time. -/
structure IsCrossingFor (closes : C(Circle, OrientedFrameBundle o) → Prop)
    (J' : ℝ → EndoField E X) (i : M → X) (t : ℝ) (u : BareMap (range i)) : Prop where
  isSmoothFamily : IsSmoothFamily J' t
  exists_hasSignFor : ∃ s, HasSignFor (J' t) i closes u.toFun s
  exists_isMotion : ∃ w, IsMotion J' t u w ∧
    (IsHyperbolic E t u w ∧ (∀ B : Band J' i t u,
        (∀ᶠ r in 𝓝[>] 0, (B.curve r).IsHolomorphic fun _ => J' (B.time r)) →
          deriv B.time 0 ≠ 0) ∨
      IsElliptic E t u w ∧ ∀ B : Hole J' i t u,
        (∀ᶠ r in 𝓝[>] 0, (B.curve r).IsHolomorphic fun _ => J' (B.time r)) →
          deriv B.time 0 ≠ 0)

variable [T2Space X] {closes : C(Circle, OrientedFrameBundle o) → Prop}
  {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X} {V : Type} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V] {w : X → V} {P : Type} [NormedAddCommGroup P]
  [NormedSpace ℝ P] [FiniteDimensional ℝ P] {J' : ℝ × P → EndoField E X} {u : BareMap (range i)}
  {m : ℕ} {f : Fin m → X → ℝ}

/-- **A path to a crossing**: the curve `u` has a node that is rigid for the structures `J'`, which
depend on the time and on the values of the functions `f` on the curve.  Then there are further
fields and functions, and a path of structures and of such dependences for which the node stays
rigid, to structures that depend on the time only.  In the end `u` is a crossing. -/
theorem IsNodeRigidFor.exists_path (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J) (hcl : IsSpinTest closes)
    (hi : σ.IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i))
    (hu : ∀ p, Injective (curveDeriv (E := E) u.toFun p)) {η : u.carrier → E}
    (hη : IsMovingNode i u.toFun η) (hη' : η ∈ bundleSections i u.toFun fun _ => .id ℝ E)
    (hJ' : IsSmoothFamily J' 0) (hσ' : σ.IsTamed (J' 0))
    {Ω : ∀ x : X, TangentSpace 𝓘(ℝ, E) x [⋀^Fin 3]→L[ℝ] ℂ} (hΩ : IsRealVolumeForm (J' 0) i Ω)
    (huJ : u.IsHolomorphic fun _ => J' 0) {O : Set X} (hO : IsOpen O)
    (huO : ∀ p, ∃ q ∈ connectedComponent p, u.toFun q ∈ O \ range i) {C : Set X} (hC : IsClosed C)
    (hCi : Disjoint C (range i)) (hCO : C ⊆ O)
    (hJC : ∀ᶠ e in 𝓝 (0 : P), ∀ x ∉ C, J' (0, e) x = J' 0 x) {q : Fin m → u.carrier}
    (hq : IsPeak (E := E) u.toFun f q) {B₀ : ℝ × (Fin m → ℝ) →L[ℝ] P}
    (h : IsNodeRigidFor i J' 0 u.toFun fun τ ξ => (τ, B₀ (τ, peakDeriv u.toFun f q ξ))) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (N k : ℕ) (R : Fin N → EndoField E X) (g : Fin k → X → ℝ) (q' : Fin k → u.carrier)
      (s : Fin m → Fin k) (c : ℝ → Fin N → ℝ) (b : Fin N → ℝ)
      (B : ℝ → ℝ × (Fin k → ℝ) →L[ℝ] (ℝ × P) × (Fin N → ℝ)), (∀ j x, IsSmoothEndoAt (R j) x) ∧
      (∃ C ⊆ O, IsCompact C ∧ Disjoint C (range i) ∧ ∀ j, ∀ x ∉ C, R j x = 0) ∧
      IsPeak (E := E) u.toFun g q' ∧ (∀ j, g (s j) = f j) ∧ Continuous c ∧ Continuous B ∧
      c 0 = 0 ∧ (∀ x, B 0 x = ((x.1, B₀ (x.1, x.2 ∘ s)), 0)) ∧ (∀ x, B 1 x = x.1 • ((1, 0), b)) ∧
      (∀ t, IsCrossingFor closes
        (fun s => movedField R (J' (s - t, 0)) (c 1 + (s - t) • b)) i t u) ∧
      ∀ t, (∀ x, (B t x).1.1 = x.1) ∧
        IsSmoothFamily (fun e : (ℝ × P) × (Fin N → ℝ) => movedField R (J' e.1) e.2) (0, c t) ∧
        (∀ p, movedField R (J' 0) (c t) (u.toFun p) = J' 0 (u.toFun p)) ∧
        (∀ x, IsWithin σ J ε x (∑ j, c t j • R j x) 0) ∧
        IsNodeRigidFor i (fun e : (ℝ × P) × (Fin N → ℝ) => movedField R (J' e.1) e.2) (0, c t)
          u.toFun fun τ ξ => B t (τ, peakDeriv u.toFun g q' ξ) := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := X) 𝓘(ℝ, E)
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) u.carrier
  have : Nonempty u.carrier := by
    obtain ⟨p, -⟩ | ⟨p, -⟩ := hη <;> exact ⟨p⟩
  have hJ0 := hJ'.isAlmostComplexStructure
  have hu' : IsBorderedCurve (J' 0) i u.toFun := isBorderedCurve_of_isHolomorphic hi hJ0 hσ' huJ hu
  have hinj (p) (hp : p ∈ (𝓡∂ 2).interior u.carrier) (q) (h : u.toFun q = u.toFun p) : q = p :=
    hη.eq_of_mem_interior hp h
  -- the normal bundle
  obtain ⟨K, hK⟩ := exists_isNormalProjection hu'
  obtain ⟨hI, -⟩ := hK.isNormalRotation hu' hK.isSmoothAlong hK.apply_apply hK.apply_apply
    hK.map_structure
  set I : u.carrier → E →L[ℝ] E := fun p => (structureAt (J' 0) (u.toFun p)).comp (K p)
  obtain ⟨hπ, -⟩ := isSubbundle_normal hu' hI
  have hker := neg_comp_apply_eq_zero_iff hI
  have hΩ' := hΩ.isRealVolume huJ.1
  -- the functional of the node
  have hmap : IsMapFamily (fun _ : Fin 0 → ℝ => J' 0) i univ fun _ => u.toFun :=
    { finrank_eq := hu'.finrank_eq
      isSmoothEmbedding := hu'.isSmoothEmbedding
      isClosed_range := hc
      isOpen := isOpen_univ
      isSmoothFamily := fun _ _ => ⟨univ, univ_mem, fun _ _ => hJ0,
        (hJ0.contMDiff.comp contMDiff_snd).contMDiffOn⟩
      isTotallyReal := fun _ _ => hu'.isTotallyReal
      contMDiffOn := (huJ.1.comp contMDiff_snd).contMDiffOn
      mapsTo := fun _ _ => hu'.mapsTo
      isHolomorphic := fun _ _ p _ => ⟨_, by simp, huJ.2 p⟩
      injective_or := fun _ _ p => .inl (hu p) }
  obtain ⟨p₁, p₂, b₁, b₂, hb₁, hb₂, hfun⟩ := hη.exists_functional hmap hη'.2.2
  -- the open set of the curve
  let O' : Set u.carrier := u.toFun ⁻¹' (O \ range i)
  have hO' : IsOpen O' := (hO.sdiff hc).preimage huJ.1.continuous
  have hOi : O' ⊆ (𝓡∂ 2).interior u.carrier := fun p hp => by
    rw [← (𝓡∂ 2).compl_boundary]
    exact fun h => hp.2 (u.mapsTo_boundary h)
  have hne (p) : (connectedComponent p ∩ O').Nonempty := huO p
  -- the structure of the crossing
  choose r hr using hne
  obtain ⟨C₁, hC₁, hrC, hC₁O⟩ := exists_compact_between
    (finite_range fun c : ConnectedComponents u.carrier => u.toFun (r c.out)).isCompact
    (hO.sdiff hc) (range_subset_iff.2 fun c => (hr _).2)
  obtain ⟨δ, hδ, hδC⟩ := exists_forall_isWithin_of_isTamed hJ hσ hJ0 hσ' hC₁ hε
  obtain ⟨J₁, hJ₁, hσ₁, hJ₁u, hJ₁C, hJ₁δ, ⟨s₁, hs₁⟩, hcross⟩ := exists_structure_crossing hJ0 hσ'
    hcl hi hJ0 hσ' hΩ huJ hu (U := interior C₁) isOpen_interior (fun p => by
      let c : ConnectedComponents u.carrier := p
      have h1 : connectedComponent c.out = connectedComponent p :=
        ConnectedComponents.coe_eq_coe.1 (Quotient.out_eq c)
      exact ⟨r c.out, h1 ▸ (hr _).1, hOi (hr _).2, hrC ⟨c, rfl⟩, hinj _ (hOi (hr _).2)⟩)
    (lt_min hδ one_half_pos) hη
  obtain ⟨T, hT, hT0, hTδ, hT1, hTc⟩ := exists_changeField (S := u.carrier) hJ0 hσ' hJ₁
    (lt_min hδ one_half_pos).le (min_le_right _ _) hJ₁δ
  have hu₁ : IsBorderedCurve J₁ i u.toFun := isBorderedCurve_of_isHolomorphic hi hJ₁ hσ₁
    ((isHolomorphic_congr hJ₁u).2 huJ) hu
  obtain ⟨A, hA, hA0, hAw⟩ := exists_changePotential hu' hu₁ hJ₁u hπ
  have hAO : tsupport A ⊆ O' := (closure_minimal (s := support A) (fun p hp => by_contra fun h1 =>
    hp (hA0 p (mem_of_superset (hC₁.isClosed.isOpen_compl.mem_nhds h1) fun x hx => hJ₁C x fun h =>
      hx (interior_subset h)))) (hC₁.isClosed.preimage huJ.1.continuous)).trans (preimage_mono hC₁O)
  have hA1 (w) (hw : w ∈ normalSections u.toFun i I) (h1 : ∀ p,
      bundleOperator (J' 0) u.toFun (fun p => -(I p).comp (I p)) A w p = 0) : w = 0 := by
    have h2 (ξ : u.carrier → E) (p b) : sheetEquation (fun (_ : ℝ) _ => J₁) 0 u.toFun 0 ξ p b =
        linearisedEquation J₁ u.toFun ξ p b := by
      rw [sheetEquation, map_zero, add_zero]
    refine (isRigidFor_iff (i := i) (J' := fun _ : ℝ => J₁) (e := 0) (B := fun _ => 0) hu' hI hJ₁
      hJ₁u fun _ _ _ => rfl).1 (fun ξ hξ h3 => hs₁.isRigid hu₁ ξ hξ.1 hξ.2.2 fun p v =>
        h2 ξ p v ▸ h3 p v) w hw fun p b => ?_
    rw [h2, ← hker]
    have h3 := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E => L b) (h1 p)
    rwa [bundleOperator, hAw, ← ContinuousLinearMap.comp_add, add_sub_cancel] at h3
  -- the terms of the given family
  obtain ⟨n₁, g₁, β₁, hg₁, hβ₁⟩ := exists_familyForms (J := J' 0) hJ' hu' hπ isClosed_univ
    (.of_forall fun _ _ h => (h (mem_univ _)).elim)
  let F (p : u.carrier) : EuclideanSpace ℝ (Fin 2) →L[ℝ] E := ∑ l, β₁ (1, 0) l • g₁ l p
  have hF : F ∈ bundleForms (J' 0) u.toFun fun p => -(I p).comp (I p) := by
    have h1 := (formSpace hu' fun p => -(I p).comp (I p)).sum_mem (t := Finset.univ)
      fun l _ => (formSpace hu' _).smul_mem (β₁ (1, 0) l) (hg₁ l).1
    convert! h1 using 1
    ext p v
    simp [F]
  have hJP : IsSmoothFamily (fun e : P => J' (0, e)) 0 := .comp (J' := J') (g := fun e => (0, e))
    hJ' univ_mem (by fun_prop)
  obtain ⟨n₀, h₀, β₀, hh₀, hβ₀⟩ := exists_familyForms (J := J' 0) hJP hu' hπ hC hJC
  let a₀ (j : Fin m) : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (f j) (u.toFun (q j))
  have hD (τ : ℝ) (a : P) (p b) : (-(I p).comp (I p)) (fderiv ℝ (fun e => structureAt (J' e)
      (u.toFun p) (curveDeriv u.toFun p (turn b))) 0 (τ, a)) =
        τ • F p b + ∑ l, β₀ a l • h₀ l p b := by
    have h1 : ((τ, a) : ℝ × P) = τ • (1, 0) + (0, a) := by simp
    have h2 := ((hJ'.differentiableAt_structureAt (u.toFun p)).hasFDerivAt.clm_apply
      (hasFDerivAt_const (curveDeriv u.toFun p (turn b)) 0)).differentiableAt.hasFDerivAt
    have h3 := (HasFDerivAt.comp (f := fun e : P => ((0 : ℝ), e)) (0 : P) h2
      (hasFDerivAt_prodMk_right (0 : ℝ) (0 : P))).fderiv
    rw [h1, map_add, map_smul, map_add, map_smul, hβ₁, ← hβ₀]
    congr 1
    · simp [F]
    · exact congrArg (fun L : P →L[ℝ] E => (-(I p).comp (I p)) (L a)) h3.symm
  have hB₀ (τ : ℝ) (w) (hw : w ∈ normalSections u.toFun i I) (h0 : b₁ (w p₁) + b₂ (w p₂) = 0)
      (h1 : ∀ p, bundleOperator (J' 0) u.toFun (fun p => -(I p).comp (I p)) 0 w p + τ • F p +
        timedTerm q a₀ h₀ (β₀.comp B₀) τ w p = 0) : τ = 0 ∧ w = 0 := by
    refine (isNodeRigidFor_iff hu' hI hJ0 (fun _ => rfl) (fun τ ξ w h => by
      rw [hq.peakDeriv_eq huJ.1 h]) hb₁ hb₂ fun ξ hξ => hfun ξ hξ.2.2).1 h τ w hw h0 fun p b => ?_
    rw [← hker, sheetEquation, map_add, hD]
    refine Eq.trans ?_ (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E => L b) (h1 p))
    simp only [bundleOperator, timedTerm, add_apply, zero_apply, Pi.zero_apply, add_zero, sum_apply,
      smul_apply, add_assoc]
    rfl
  have hb : ∃ w ∈ normalSections u.toFun i I, b₁ (w p₁) + b₂ (w p₂) ≠ 0 := by
    refine ⟨_, normal_mem_normalSections hI hη'.1 hη'.2.2, ?_⟩
    have h1 {b : E →L[ℝ] ℝ} {p} (hb : ∀ x, b (curveDeriv u.toFun p x) = 0) :
        b (-I p (I p (η p))) = b (η p) := by
      obtain ⟨x, hx⟩ := (hker p (η p - (-(I p).comp (I p)) (η p))).1 (by
        rw [map_sub, hπ.apply_apply, sub_self])
      have h2 := hb x
      rw [hx, map_sub, sub_eq_zero] at h2
      exact h2.symm
    rw [h1 hb₁, h1 hb₂]
    exact (hfun η hη'.2.2).1 hη
  obtain ⟨k, n, q₁, a₁, h₁, hq₁, hh₁, c, B, hcc, hBc, hc0, hc1, hcI, hB1, hB0, hrig⟩ :=
    exists_nodeOperatorPath hu' hI hΩ' hO' huO hb ⟨hA, hAO⟩ hA1 hF (q₀ := q) (a₀ := a₀) (h₀ := h₀)
      (fun j => ⟨hq.mem_interior j, fun e => congrFun (hq.peakDeriv_eq_zero huJ.1
        (ξ := fun p => curveDeriv u.toFun p e) fun p => ⟨e, rfl⟩) j⟩)
      (fun l => ⟨(hh₀ l).1, (hh₀ l).2.trans fun p hp => ⟨hCO hp, hCi.notMem_of_mem_left hp⟩⟩) hB₀
  -- the fields of endomorphisms and the new peaks
  obtain ⟨N', R', Λ, hR', ⟨C₂, hC₂, hC₂c, hRC⟩, hΛ⟩ := exists_formFields hJ0 huJ.1 hinj hu
    hu'.isHolomorphic (hO.sdiff hc) (h := h₁) fun l =>
      ⟨⟨(hh₁ l).1.1, fun p v => ⟨rfl, ((hh₁ l).1.2 p v).2⟩⟩,
        fun p hp => ⟨hOi ((hh₁ l).2 hp), (hh₁ l).2 hp⟩⟩
  choose f₁ hf₁ hf₁q hf₁a using fun j => exists_forall_lt hw huJ.1 (hq₁ j).1 (hu _)
    (hinj _ (hq₁ j).1) (hq₁ j).2
  -- the path
  let φ (t : ℝ) : ℝ := max 0 (min 1 (2 * t))
  let ψ (t : ℝ) : ℝ := max 0 (2 * t - 1)
  let r₁ : (Fin (m + k) → ℝ) →L[ℝ] Fin m → ℝ := .pi fun j => .proj (Fin.castAdd k j)
  let r₂ : (Fin (m + k) → ℝ) →L[ℝ] Fin k → ℝ := .pi fun j => .proj (Fin.natAdd m j)
  let ι : (Fin N' → ℝ) →L[ℝ] Fin (1 + N') → ℝ := .pi (Fin.append (fun _ => 0) .proj)
  let c' (t : ℝ) : Fin (1 + N') → ℝ := Fin.append (fun _ => c (ψ t)) 0
  let id₁ := ContinuousLinearMap.id ℝ ℝ
  let B' (t : ℝ) : ℝ × (Fin (m + k) → ℝ) →L[ℝ] (ℝ × P) × (Fin (1 + N') → ℝ) :=
    (ContinuousLinearMap.inl ℝ (ℝ × P) _).comp ((ContinuousLinearMap.inl ℝ ℝ P).comp (.fst ℝ ℝ _) +
      (1 - φ t) • (ContinuousLinearMap.inr ℝ ℝ P).comp (B₀.comp (id₁.prodMap r₁))) +
        φ t • (ContinuousLinearMap.inr ℝ (ℝ × P) _).comp (ι.comp (Λ.comp ((B (ψ t)).comp
          (id₁.prodMap r₂))))
  let R : Fin (1 + N') → EndoField E X := Fin.append (fun _ => T) R'
  have hsum (t : ℝ) (x : X) : ∑ j, c' t j • structureAt (R j) x = c (ψ t) • structureAt T x := by
    simp [Fin.sum_univ_add, c', R]
  have hmoved (t : ℝ) : movedField R (J' 0) (c' t) =
      movedField (fun _ : Fin 1 => T) (J' 0) fun _ => c (ψ t) := by
    funext x
    exact congrArg (conjugateStructure (structureAt (J' 0) x)) ((hsum t x).trans (by simp))
  have hRs (j x) : IsSmoothEndoAt (R j) x :=
    Fin.addCases (fun j => by simpa [R] using hT x) (fun j => by simpa [R] using hR' j x) j
  have hT0' (x) (hx : x ∉ C₁) : T x = 0 := hT0 x (hJ₁C x fun h => hx (interior_subset h))
  have hRC' (j) (x) (hx : x ∉ C₁ ∪ C₂) : R j x = 0 :=
    Fin.addCases (fun j => by simpa [R] using hT0' x fun h => hx (.inl h))
      (fun j => by simpa [R] using hRC j x fun h => hx (.inr h)) j
  have hdisj : Disjoint (C₁ ∪ C₂) (range i) :=
    disjoint_left.2 fun x hx => (union_subset hC₁O hC₂ hx).2
  have hpeak : IsPeak (E := E) u.toFun (Fin.append f f₁) (Fin.append q q₁) :=
    { contMDiff := Fin.addCases (fun j => by simpa using hq.contMDiff j) fun j => by
        simpa using hf₁ j
      mem_interior := Fin.addCases (fun j => by simpa using hq.mem_interior j) fun j => by
        simpa using (hq₁ j).1
      lt := Fin.addCases (fun j => by simpa using hq.lt j) fun j => by simpa using hf₁q j }
  have hu₀ (t p) : movedField R (J' 0) (c' t) (u.toFun p) = J' 0 (u.toFun p) := by
    rw [hmoved]
    exact movedField_eq fun _ => .inr (hT0 _ (hJ₁u p))
  have hψ : Continuous ψ := by fun_prop
  have hφ : Continuous φ := by fun_prop
  have hφψ (t) : φ t = 1 ∨ ψ t = 0 := by
    obtain h | h := le_total 1 (2 * t)
    · exact .inl (by simp [φ, h])
    · exact .inr (by simpa [ψ] using h)
  have hfam (t) : IsSmoothFamily (fun e : (ℝ × P) × (Fin (1 + N') → ℝ) => movedField R (J' e.1) e.2)
      (0, c' t) := by
    refine IsTemplate.isSmoothFamily_movedField (L := range i) ⟨hRs, C₁ ∪ C₂, hC₁.union hC₂c,
      hdisj, hRC'⟩ hJ' (isUnit_of_movedField (J := J' 0) ?_)
    rw [hmoved]
    exact (hTc _ (hcI _)).1
  have hrigid (t) : IsNodeRigidFor i (fun e : (ℝ × P) × (Fin (1 + N') → ℝ) =>
      movedField R (J' e.1) e.2) (0, c' t) u.toFun fun τ ξ =>
        B' t (τ, peakDeriv u.toFun (Fin.append f f₁) (Fin.append q q₁) ξ) := by
    refine (isNodeRigidFor_iff (B := fun τ ξ => B' t (τ, peakDeriv u.toFun (Fin.append f f₁)
      (Fin.append q q₁) ξ)) hu' hI (hfam t).isAlmostComplexStructure (hu₀ t) (fun τ ξ w h => by
        rw [hpeak.peakDeriv_eq huJ.1 h]) hb₁ hb₂ fun ξ hξ => hfun ξ hξ.2.2).2 fun τ w hw h0 h1 =>
          hrig (ψ t) τ w hw h0 fun p => ContinuousLinearMap.ext fun v => ?_
    have h2 := (hker p _).2 (h1 p v)
    rw [sheetEquation_movedField hJ' ?_, hmoved, (hTc _ (hcI _)).2 u.toFun w p (hJ₁u p)] at h2
    · let η' := peakDeriv u.toFun (Fin.append f f₁) (Fin.append q q₁) w
      have hr₁ : r₁ η' = peakDeriv u.toFun f q w :=
        congrArg₂ (fun f q => peakDeriv u.toFun f q w) (funext (Fin.append_left f f₁))
          (funext (Fin.append_left q q₁))
      have hr₂ : r₂ η' = fun j => a₁ j (w (q₁ j)) :=
        (congrArg₂ (fun f q => peakDeriv u.toFun f q w) (funext (Fin.append_right f f₁))
          (funext (Fin.append_right q q₁))).trans (funext fun j => hf₁a j _)
      let y : Fin n → ℝ := φ t • B (ψ t) (τ, fun j => a₁ j (w (q₁ j)))
      have hβ : B' t (τ, η') = ((τ, (1 - φ t) • B₀ (τ, peakDeriv u.toFun f q w)), ι (Λ y)) := by
        simp [B', y, hr₁, hr₂, id₁]
      have hA' : ∑ j, (ι (Λ y)) j • structureAt (R j) (u.toFun p) =
          ∑ j, Λ y j • structureAt (R' j) (u.toFun p) := by
        simp [ι, Fin.sum_univ_add, R]
      have hmix : (1 - φ t) • timedTerm q a₀ h₀ (β₀.comp B₀) τ w p v +
          φ t • timedTerm q₁ a₁ h₁ (B (ψ t)) τ w p v = timedTerm q₁ a₁ h₁ (B (ψ t)) τ w p v := by
        obtain h | h := hφψ t
        · rw [h]
          module
        · rw [h, hB0 τ w hw h0]
          module
      have hmix₀ : ∑ l, β₀ ((1 - φ t) • B₀ (τ, peakDeriv u.toFun f q w)) l • h₀ l p v =
          (1 - φ t) • timedTerm q a₀ h₀ (β₀.comp B₀) τ w p v := by
        simp only [timedTerm, map_smul, sum_apply, smul_apply, Finset.smul_sum, smul_smul,
          Pi.smul_apply, smul_eq_mul]
        rfl
      have hmix₁ : (-(I p).comp (I p)) (∑ l, y l • h₁ l p v) =
          φ t • timedTerm q₁ a₁ h₁ (B (ψ t)) τ w p v := by
        simp only [map_sum, map_smul, ((hh₁ _).1.2 p v).1, timedTerm, sum_apply, smul_apply,
          Finset.smul_sum, smul_smul, y, Pi.smul_apply, smul_eq_mul]
      rw [hβ, hA', hΛ, map_add, map_add, hD, hmix₀, hmix₁] at h2
      have h3 : bundleOperator (J' 0) u.toFun (fun p => -(I p).comp (I p)) (fun p => c (ψ t) • A p)
          w p = (-(I p).comp (I p)).comp (linearisedEquation (J' 0) u.toFun w p + c (ψ t) •
            (linearisedEquation J₁ u.toFun w p - linearisedEquation (J' 0) u.toFun w p)) := by
        rw [bundleOperator, smul_apply, hAw, ContinuousLinearMap.comp_add,
          ContinuousLinearMap.comp_smul]
      rw [add_apply, add_apply, smul_apply, h3, ← hmix]
      refine Eq.trans ?_ h2
      rw [ContinuousLinearMap.comp_apply]
      module
    · rw [hsum, show structureAt T (u.toFun p) = 0 from hT0 _ (hJ₁u p), smul_zero]
  let b : Fin (1 + N') → ℝ := ι (Λ (B 1 (1, 0)))
  have hψ1 : ψ 1 = 1 := by norm_num [ψ]
  have hB'1 (x) : B' 1 x = x.1 • ((1, 0), b) := by
    have h1 : B 1 (Prod.map id r₂ x) = x.1 • B 1 (1, 0) := by
      rw [Prod.map_def, hB1, ← map_smul, Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]
      rfl
    have h2 : φ 1 = 1 := by norm_num [φ]
    simp only [B', hψ1, h2, b]
    simp [id₁, h1]
  refine ⟨1 + N', m + k, R, Fin.append f f₁, Fin.append q q₁, Fin.castAdd k, c', b, B', hRs,
    ⟨C₁ ∪ C₂, fun x hx => (union_subset hC₁O hC₂ hx).1, hC₁.union hC₂c, hdisj, hRC'⟩, hpeak,
    fun j => Fin.append_left f f₁ j, ?_, ?_, ?_, fun x => ?_, hB'1, fun t => ?_, fun t =>
      ⟨fun x => by simp [B'], hfam t, hu₀ t, fun x => ?_, hrigid t⟩⟩
  · have h1 : Continuous fun t => c (ψ t) := hcc.comp hψ
    refine continuous_pi (Fin.addCases (fun j => ?_) fun j => ?_)
    · simpa only [c', Fin.append_left] using h1
    · simpa only [c', Fin.append_right] using continuous_const
  · fun_prop
  · exact funext (Fin.addCases (fun j => by simp [c', ψ, hc0]) fun j => by simp [c'])
  · simp [B', φ, id₁]
    rfl
  · let g (s : ℝ) : (ℝ × P) × (Fin (1 + N') → ℝ) := ((s - t, 0), c' 1 + (s - t) • b)
    have hg : ContDiff ℝ ∞ g := by fun_prop
    have hgt : g t = (0, c' 1) := by simp [g]
    have h1 : IsSmoothFamily (fun s => movedField R (J' (g s).1) (g s).2) t :=
      IsSmoothFamily.comp (J' := fun e : (ℝ × P) × (Fin (1 + N') → ℝ) => movedField R (J' e.1) e.2)
        (g := g) (hgt ▸ hfam 1) univ_mem hg.contDiffOn
    have h2 : movedField R (J' (g t).1) (g t).2 = J₁ := by
      rw [hgt, hmoved, hψ1, hc1]
      exact hT1
    refine ⟨h1, ⟨s₁, h2 ▸ hs₁⟩, hcross _ t h1 h2 fun ξ hξ h3 => by_contra fun h4 => one_ne_zero
      (hrigid 1 ξ hξ 1 h4 fun p v => ?_).1⟩
    have h5 := sheetEquation_comp (u := u.toFun) (J' := fun (e : (ℝ × P) × (Fin (1 + N') → ℝ))
      (_ : u.carrier) => movedField R (J' e.1) e.2) (hg.differentiable (by simp) t)
        (fun _ => hgt ▸ hfam 1) 1 ξ p v
    have h6 : fderiv ℝ g t 1 =
        B' 1 (1, peakDeriv u.toFun (Fin.append f f₁) (Fin.append q q₁) ξ) := by
      have h7 := (hasDerivAt_id t).sub_const t
      rw [hB'1, one_smul]
      exact ((h7.prodMk (hasDerivAt_const t (0 : P))).prodMk
        (((h7.smul_const b).const_add (c' 1)).congr_deriv (one_smul ℝ b))).deriv
    rw [h6, hgt] at h5
    rw [← h5]
    exact h3 p v
  · rw [show ∑ j, c' t j • R j x = c (ψ t) • T x from hsum t x]
    by_cases hx : x ∈ C₁
    · exact hδC x hx _ _ (isWithin_mono hσ' (by positivity) (min_le_left _ _) (hTδ _ (hcI _) x))
    · rw [hT0' x hx, smul_zero]
      refine (isWithin_iff_structureNorm hσ hε.le).2 fun v => ?_
      rw [sub_self]
      exact (map_zero _).trans_le (mul_nonneg hε.le (apply_nonneg _ v))

end BareCurves
