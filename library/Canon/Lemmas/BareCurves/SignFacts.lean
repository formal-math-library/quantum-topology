/-
The signs of rigid holomorphic curves exist, are unique, and are coherent.
-/
import Canon.Lemmas.BareCurves.BorderedCurve
import Canon.Lemmas.BareCurves.Linear.CurveSign
import Canon.Lemmas.BareCurves.Linear.NearSign
import Canon.Lemmas.BareCurves.Linear.SignExists
import Canon.Lemmas.BareCurves.Linear.SpinTest
import Canon.Lemmas.BareCurves.Linear.TurnedFrames
import Canon.Lemmas.BareCurves.Neck.WallSigns
import Canon.Lemmas.BareCurves.Value.SumSign

/-!
# Signs of rigid curves

The facts on the signs of rigid holomorphic curves with boundary on an oriented Lagrangian
threefold with a spin structure, for the notion `SkeinCount.HasSign`.

## Main results

* `Supplements.existsUnique_hasSign`: a rigid curve has exactly one sign.
* `Supplements.hasSign_sumElim`: the sign of a disjoint union.
* `Supplements.hasSign_twist`: the sign for another spin structure.
* `Supplements.eventually_hasSign_family`: the sign is constant in smooth families.
* `Supplements.eventually_hasSign_band`,
  `Supplements.eventually_hasSign_hole`: the signs of the curves that appear at a node.
-/

open BareCurves Filter Manifold Metric Set SkeinCount SingularInstanton Topology
open scoped ContDiff

noncomputable section

namespace Supplements

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [ConnectedSpace M] {i : M → X}
  {o : Manifold.Orientation (𝓡 3) M} {p₀ : OrientedFrameBundle o} {s : SpinStructureB o p₀}
  {η : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X} {u v : BareMap (range i)} {σ τ : ℤˣ}

/-- The sign of a curve for the spin structure `s`, when the threefold is Lagrangian for a form that
tames the almost complex structure. -/
private theorem hasSign_iff_of_isTamed {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] [CompactSpace S] {u : S → X}
    (hJ : IsAlmostComplexStructure J)
    (hη : ∃ η : SymplecticForm 𝓘(ℝ, E) X, η.IsTamed J ∧ η.IsLagrangianEmbedding (𝓡 3) i) :
    HasSign J u i s σ ↔ HasSignFor J i (fun c => ∀ g : FundamentalGroup (OrientedFrameBundle o) p₀,
      FundamentalGroup.RepresentsLoop g c → s.1 g = 1) u σ :=
  (hasSign_iff_hasSignFor J i u s σ).trans
    ⟨fun h => h.2.2.2, fun h => ⟨hJ, hη, inferInstance, h⟩⟩

/-- **A rigid curve has exactly one sign**, if the complex volume forms along it can be chosen real
on the threefold. -/
theorem existsUnique_hasSign (hJ : IsAlmostComplexStructure J) (hη : η.IsTamed J)
    (hi : η.IsLagrangianEmbedding (𝓡 3) i) (s : SpinStructureB o p₀)
    (hu : u.IsHolomorphic fun _ => J)
    (hu' : ∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p))
    {Ω : u.carrier → E [⋀^Fin 3]→L[ℝ] ℂ} (hΩ : IsRealVolume J i u.toFun Ω)
    (hr : IsRigid J i u.toFun) : ∃! σ : ℤˣ, HasSign J u.toFun i s σ := by
  have h := isBorderedCurve_of_isHolomorphic hi hJ hη hu hu'
  have hs {σ} := hasSign_iff_of_isTamed (s := s) (u := u.toFun) (σ := σ) hJ ⟨η, hη, hi⟩
  obtain ⟨σ, hσ⟩ := exists_hasSignFor h (isSpinTest_spinStructure s) hΩ hr
  exact ⟨σ, hs.2 hσ, fun τ hτ => eq_of_hasSignFor h (isSpinTest_spinStructure s) (hs.1 hτ) hσ⟩

section Curves

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] {u : S → X} (hu : HasSign J u i s σ)

include hu

/-- **Signs of disjoint unions** of curves multiply. -/
theorem hasSign_sumElim {T : Type} [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]
    [BorderedRiemannSurface T] {v : T → X} (hv : HasSign J v i s τ) :
    HasSign J (Sum.elim u v) i s (σ * τ) := by
  obtain ⟨hJ, hη, hc, hu⟩ := (hasSign_iff_hasSignFor J i u s σ).1 hu
  obtain ⟨-, -, hc', hv⟩ := (hasSign_iff_hasSignFor J i v s τ).1 hv
  exact (hasSign_iff_hasSignFor J i _ s _).2 ⟨hJ, hη, inferInstance, hu.sumElim hv⟩

/-- An immersed curve with a sign is one of the curves along which operators are considered. -/
private theorem isBorderedCurve_of_hasSign
    (hu' : ∀ p, Function.Injective (curveDeriv (E := E) u p)) : IsBorderedCurve J i u := by
  obtain ⟨hJ, ⟨η, hη, hi⟩, -, hh, -, f, -, -, hf, -, ⟨-, -, e, he, -⟩, -⟩ :=
    (hasSign_iff_hasSignFor J i u s σ).1 hu
  exact {
    isAlmostComplexStructure := hJ
    finrank_eq := by rw [hi.2.1, finrank_euclideanSpace_fin]
    isSmoothEmbedding := FurtherNotions.MathlibLinks.isEmbeddedSubmanifold_iff.1 hi.1
    isTotallyReal := fun _ _ _ h => eq_zero_of_threefoldDeriv_eq hi hη h
    contMDiff := fun p => (contMDiff_field_iff.1 he p).1
    isHolomorphic := hh
    injective := hu'
    mapsTo := fun p hp => ⟨_, (hf ⟨p, hp⟩).1⟩ }

/-- **Signs for another spin structure.** If the spin structure is changed by a class `α`, the sign
of an immersed curve changes by the values of `α` on the boundary of the curve. -/
theorem hasSign_twist (hu' : ∀ p, Function.Injective (curveDeriv (E := E) u p))
    (α : FundamentalGroup M (OrientedFrameBundle.proj p₀) →* ℤˣ) {n : ℕ} {γ : Fin n → ℝ → S}
    (hγ : SkeinsOnBranes.IsBoundaryLoops γ) {c : Fin n → C(Circle, M)}
    (hc : ∀ j t, i (c j (Circle.exp (2 * Real.pi * t))) = u (γ j t))
    {g : Fin n → FundamentalGroup M (OrientedFrameBundle.proj p₀)}
    (hg : ∀ j, FundamentalGroup.RepresentsLoop (g j) (c j)) :
    HasSign J u i (s.twist α) (σ * ∏ j, α (g j)) := by
  have hB := isBorderedCurve_of_hasSign hu hu'
  obtain ⟨hJ, hη, hS, h⟩ := (hasSign_iff_hasSignFor J i u s σ).1 hu
  have : PathConnectedSpace (OrientedFrameBundle o) :=
    { nonempty := ⟨p₀⟩, joined := OrientedFrameBundle.joined }
  obtain ⟨b, hb, h'⟩ := h.exists_mul_prod hB (isSpinTest_spinStructure (s.twist α)) hγ
  refine (hasSign_iff_hasSignFor J i u _ _).2 ⟨hJ, hη, hS, h' (fun j => α (g j)) fun j => ?_⟩
  obtain ⟨G, hG⟩ := FundamentalGroup.exists_representsLoop p₀ (b j)
  have h1 (s : SpinStructureB o p₀) : (∀ g : FundamentalGroup (OrientedFrameBundle o) p₀,
      FundamentalGroup.RepresentsLoop g (b j) → s.1 g = 1) ↔ s.1 G = 1 :=
    ⟨fun h => h _ hG, fun h g hg => (hg.map_eq s.1 hG).trans h⟩
  have h2 : OrientedFrameBundle.proj.comp (b j) = c j := by
    ext1 z
    have hz : Circle.exp (2 * Real.pi * (Complex.arg z / (2 * Real.pi))) = z := by
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]
    exact hB.isSmoothEmbedding.isEmbedding.injective (hz ▸ (hb j _).trans (hc j _).symm)
  have h3 : (s.twist α).1 G = s.1 G * α (g j) :=
    congrArg (s.1 G * ·) ((hG.map OrientedFrameBundle.proj).map_eq α (h2 ▸ hg j))
  rw [h1, h1, h3]
  have key : ∀ x y : ℤˣ, y = 1 ↔ (x = 1 ↔ x * y = 1) := by decide
  exact key _ _

end Curves

omit [FiniteDimensional ℝ E] in
/-- In a smooth family the fields are almost complex structures for all parameters near the given
one. -/
private theorem eventually_isAlmostComplexStructure {P : Type} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {J' : P → EndoField E X} {e₀ : P} (hJ : IsSmoothFamily J' e₀) :
    ∀ᶠ e in 𝓝 e₀, IsAlmostComplexStructure (J' e) :=
  let ⟨_, hO, h, _⟩ := hJ
  mem_of_superset hO h

/-- **Signs in families.** In a smooth family of immersed holomorphic curves, for almost complex
structures that depend on the parameter, the curves near a rigid one have its sign. -/
theorem eventually_hasSign_family {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {J' : P → EndoField E X} {e₀ : P} (hJ : IsSmoothFamily J' e₀)
    (hη : ∀ᶠ e in 𝓝 e₀, ∃ η : SymplecticForm 𝓘(ℝ, E) X, η.IsTamed (J' e) ∧
      η.IsLagrangianEmbedding (𝓡 3) i) {v : P → BareMap (range i)}
    (hv : ∀ᶠ e in 𝓝 e₀, (v e).IsHolomorphic fun _ => J' e)
    (φ : ∀ e, (v e₀).carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (v e).carrier) (hφ : ∀ p, φ e₀ p = p)
    (hy : ∀ p, ∀ᶠ r in 𝓝 (e₀, p), ContMDiffAt (𝓘(ℝ, P).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞
      (fun q : P × (v e₀).carrier => (v q.1).toFun (φ q.1 q.2)) r)
    (hi : ∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (v e₀).toFun p))
    {Ω : (v e₀).carrier → E [⋀^Fin 3]→L[ℝ] ℂ} (hΩ : IsRealVolume (J' e₀) i (v e₀).toFun Ω)
    (h : HasSign (J' e₀) (v e₀).toFun i s σ) :
    ∀ᶠ e in 𝓝 e₀, HasSign (J' e) (v e).toFun i s σ := by
  have hJO := eventually_isAlmostComplexStructure hJ
  obtain ⟨η, hη₀, hi₀⟩ := hη.self_of_nhds
  have hu := isBorderedCurve_of_isHolomorphic hi₀ hJO.self_of_nhds hη₀ hv.self_of_nhds hi
  have h0 : (v e₀).toFun ∘ φ e₀ = (v e₀).toFun := funext fun p => congrArg _ (hφ p)
  have h1 := eventually_hasSignFor (y := fun e => (v e).toFun ∘ φ e) (i := i) (ε := σ)
    (isSpinTest_spinStructure s) hJ (h0.symm ▸ hu) (h0.symm ▸ hΩ) hy
    (hv.mono fun e he => ⟨v e, he, φ e, rfl⟩)
    (h0.symm ▸ (hasSign_iff_of_isTamed hJO.self_of_nhds ⟨η, hη₀, hi₀⟩).1 h)
  filter_upwards [h1, hv, hJO, hη] with e h1 h2 h3 h4
  exact (hasSign_iff_of_isTamed h3 h4).2 (h1 (v e) h2 (φ e) rfl)

section Walls

variable [T2Space X] {J' : ℝ → EndoField E X} {t₀ : ℝ} {w : ℝ → u.carrier → X} {c ε : ℤˣ}
  (hJ : IsSmoothFamily J' t₀)
  (hη : ∀ᶠ t in 𝓝 t₀, ∃ η : SymplecticForm 𝓘(ℝ, E) X, η.IsTamed (J' t) ∧
    η.IsLagrangianEmbedding (𝓡 3) i)
  (hΩ : ∀ᶠ t in 𝓝 t₀, ∃ Ω, IsRealVolumeForm (J' t) i Ω) (hu : u.IsHolomorphic fun _ => J' t₀)
  (hu' : ∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p))
  (hσ : HasSign (J' t₀) u.toFun i s σ) (hw : IsMotion J' t₀ u w)

include hJ hη hΩ hu hu' hσ hw

/-- **Signs at a hyperbolic node.** A rigid curve of the sign `σ` moves with the almost complex
structures, and two points of its boundary pass each other with the sign `c`.  The curves with a
band at the node, which live on the side `ε` of this time, have the sign `-σ c ε`. -/
theorem eventually_hasSign_band (hn : IsHyperbolic E t₀ u w) (hc : HasBandSign E i o t₀ u w c)
    (B : Band J' i t₀ u) (hB : ∀ᶠ r in 𝓝[>] 0, (B.curve r).IsHolomorphic fun _ => J' (B.time r))
    (hε : 0 < (ε : ℝ) * deriv B.time 0) :
    ∀ᶠ r in 𝓝[>] 0, HasSign (J' (B.time r)) (B.curve r).toFun i s (-(σ * c * ε)) := by
  have hJ' := eventually_isAlmostComplexStructure hJ
  obtain ⟨η, hη₀, hi₀⟩ := hη.self_of_nhds
  have ht := (B.contDiffOn_time.contDiffAt (ball_mem_nhds 0 (pow_pos B.radius_pos 2))).continuousAt
  rw [ContinuousAt, B.time_zero] at ht
  filter_upwards [B.eventually_hasSignFor hJ
    (hη.mono fun t ⟨η, h1, h2⟩ m v w h => eq_zero_of_threefoldDeriv_eq h2 h1 h) hΩ
    (isSpinTest_spinStructure s)
    (isBorderedCurve_of_isHolomorphic hi₀ hJ'.self_of_nhds hη₀ hu hu')
    ((hasSign_iff_of_isTamed hJ'.self_of_nhds ⟨η, hη₀, hi₀⟩).1 hσ) hw hn hc hB hε,
    nhdsWithin_le_nhds (ht.eventually hJ'), nhdsWithin_le_nhds (ht.eventually hη)] with r h1 h2 h3
  exact (hasSign_iff_of_isTamed h2 h3).2 h1

/-- **Signs at an elliptic node.** A rigid curve of the sign `σ` moves with the almost complex
structures, and an interior point passes the threefold with the sign `c`.  The curves with a hole at
the node, which live on the side `ε` of this time, have the sign `-σ c ε`. -/
theorem eventually_hasSign_hole (hn : IsElliptic E t₀ u w) (hc : HasHoleSign (J' t₀) i o t₀ u w c)
    (B : Hole J' i t₀ u) (hB : ∀ᶠ r in 𝓝[>] 0, (B.curve r).IsHolomorphic fun _ => J' (B.time r))
    (hε : 0 < (ε : ℝ) * deriv B.time 0) :
    ∀ᶠ r in 𝓝[>] 0, HasSign (J' (B.time r)) (B.curve r).toFun i s (-(σ * c * ε)) := by
  have hJ' := eventually_isAlmostComplexStructure hJ
  obtain ⟨η, hη₀, hi₀⟩ := hη.self_of_nhds
  have ht := (B.contDiffOn_time.contDiffAt (ball_mem_nhds 0 (pow_pos B.radius_pos 2))).continuousAt
  rw [ContinuousAt, B.time_zero] at ht
  filter_upwards [B.eventually_hasSignFor hJ
    (hη.mono fun t ⟨η, h1, h2⟩ m v w h => eq_zero_of_threefoldDeriv_eq h2 h1 h) hΩ
    (isSpinTest_spinStructure s)
    (isBorderedCurve_of_isHolomorphic hi₀ hJ'.self_of_nhds hη₀ hu hu')
    ((hasSign_iff_of_isTamed hJ'.self_of_nhds ⟨η, hη₀, hi₀⟩).1 hσ) hw hn hc hB hε,
    nhdsWithin_le_nhds (ht.eventually hJ'), nhdsWithin_le_nhds (ht.eventually hη)] with r h1 h2 h3
  exact (hasSign_iff_of_isTamed h2 h3).2 h1

end Walls

end Supplements

end
