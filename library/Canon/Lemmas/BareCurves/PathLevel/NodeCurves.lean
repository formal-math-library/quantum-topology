/-
The curves near a node are regular.
-/
import Canon.Lemmas.BareCurves.CleanFamily
import Canon.Lemmas.BareCurves.WallSum

/-!
# The curves near a node

A regular curve moves through a node on the threefold, where other curves branch off.  All of them
are regular, and at other times the curves that branch off are clean.

## Main definition

* `BareCurves.PassesNode`: curves that pass a node.

## Main result

* `BareCurves.eventually_exists_hasSignFor`: the curves near a regular curve that is clean or passes
  a node.
-/

open AlgebraicTopology Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}

/-- The curve `u`, which moves with the structures `J'`, **passes a node** at the time `t`, and the
curves that branch off there do not stay at this time. -/
def PassesNode (J' : ℝ → EndoField E X) (t : ℝ) (u : BareMap (range i)) : Prop :=
  ∃ w, IsMotion J' t u w ∧ (IsHyperbolic E t u w ∧ (∀ B : Band J' i t u,
      (∀ᶠ r in 𝓝[>] 0, (B.curve r).IsHolomorphic fun _ => J' (B.time r)) → deriv B.time 0 ≠ 0) ∨
    IsElliptic E t u w ∧ ∀ B : Hole J' i t u,
      (∀ᶠ r in 𝓝[>] 0, (B.curve r).IsHolomorphic fun _ => J' (B.time r)) → deriv B.time 0 ≠ 0)

variable [FiniteDimensional ℝ E] [T2Space X] {o : Manifold.Orientation (𝓡 3) M}
  {closes : C(Circle, OrientedFrameBundle o) → Prop} {t : ℝ} {u : BareMap (range i)}
  {σ₀ : SymplecticForm 𝓘(ℝ, E) X} (hi : σ₀.IsLagrangianEmbedding (𝓡 3) i)
  (hcl : IsSpinTest closes) {J' : ℝ → EndoField E X} (hJ : IsSmoothFamily J' t)
  (hσ : σ₀.IsTamed (J' t)) (hu : ∀ p, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p))
include hi hcl hJ hσ hu

/-- The curves near a node, if curves `b r` branch off at the times `τ r`. -/
private theorem eventually_hasSignFor_of_branch {ε : ℤˣ}
    (hs : HasSignFor (J' t) i closes u.toFun ε) {w : ℝ → u.carrier → X} (hw : IsMotion J' t u w)
    (hΩ : ∃ Ω, IsRealVolumeForm (J' t) i Ω) {τ : ℝ → ℝ} {b : ℝ → BareMap (range i)} {R : ℝ}
    (hb : ∀ r ∈ Ioo 0 R, IsClean E (b r))
    (hb' : ∃ s, ∀ᶠ r in 𝓝[>] 0, HasSignFor (J' (τ r)) i closes (b r).toFun s)
    (h : ∀ δ > 0, ∀ᶠ q in around t u, q.2.IsHolomorphic (fun _ => J' q.1) →
      (∃ e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ q.2.carrier, q.2.toFun ∘ e = w q.1) ∨
        ∃ r ∈ Ioo 0 δ, r < R ∧ τ r = q.1 ∧ q.2.IsIsomorphic (b r)) :
    ∀ᶠ q in around t u, q.2.IsHolomorphic (fun _ => J' q.1) →
      (∃ s, HasSignFor (J' q.1) i closes q.2.toFun s) ∧
        ((∃ e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ q.2.carrier, q.2.toFun ∘ e = w q.1) ∨
          IsClean E q.2) := by
  obtain ⟨s, hs'⟩ := hb'
  obtain ⟨Ω, hΩ⟩ := hΩ
  have hu' := isBorderedCurve_of_isHolomorphic hi hJ.isAlmostComplexStructure hσ hs.isHolomorphic hu
  have h1 := eventually_hasSignFor hcl hJ (y := w) (hw.2.1.symm ▸ hu')
    (hΩ.isRealVolume (hw.2.1.symm ▸ hw.contMDiff)) (fun p => .of_forall fun r => hw.1 r) hw.2.2
    (hw.2.1.symm ▸ hs)
  obtain ⟨δ, hδ, h4⟩ := Metric.mem_nhdsWithin_iff.1 hs'
  have h5 : Tendsto Prod.fst (around t u) (𝓝 t) :=
    tendsto_iSup.2 fun P => tendsto_map'_iff.2 tendsto_fst
  filter_upwards [h δ hδ, h5.eventually h1] with q h6 h7 h8
  obtain ⟨e, he⟩ | ⟨r, hr, hrR, hrq, e, he, hbe⟩ := h6 h8
  · exact ⟨⟨ε, h7 q.2 h8 e he⟩, .inl ⟨e, he⟩⟩
  · refine ⟨⟨s, ?_⟩, .inr ((hb r ⟨hr.1, hrR⟩).comp_diffeomorph hbe)⟩
    rw [← hrq, ← hbe]
    exact (h4 ⟨by simpa [abs_of_pos hr.1] using hr.2, hr.1⟩ : HasSignFor (J' (τ r)) i closes
      (b r).toFun s).comp he

variable [SecondCountableTopology X] (hc : IsClosed (range i)) (hr : ∀ᶠ s in 𝓝 t, ∀ m v w,
    threefoldDeriv (E := E) i m v = structureAt (J' s) (i m) (threefoldDeriv i m w) → v = 0)
  (hΩ : ∀ᶠ s in 𝓝 t, ∃ Ω, IsRealVolumeForm (J' s) i Ω)
include hc hr hΩ

/-- **The curves near a regular curve** that is clean or passes a node are regular.  They are clean,
or have its domain; in the second case they are isomorphic to it if the time is the same. -/
theorem eventually_exists_hasSignFor (hs : ∃ s, HasSignFor (J' t) i closes u.toFun s)
    (h : ¬ IsClean E u → PassesNode J' t u ∧ IsFlat J' i (range u.toFun) t) :
    ∀ᶠ q in around t u, q.2.IsHolomorphic (fun _ => J' q.1) →
      (∃ s, HasSignFor (J' q.1) i closes q.2.toFun s) ∧ (IsClean E q.2 ∨ ¬ IsClean E u ∧
        Nonempty (u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ q.2.carrier) ∧ (q.1 = t → q.2.IsIsomorphic u)) := by
  obtain ⟨s, hs⟩ := hs
  have hJ' : IsAlmostComplexStructure (J' t) := hJ.isAlmostComplexStructure
  have hu' := isBorderedCurve_of_isHolomorphic hi hJ' hσ hs.isHolomorphic hu
  by_cases hcu : IsClean E u
  · obtain ⟨Ω, hΩ⟩ := hΩ.self_of_nhds
    obtain ⟨_, _, -, -, -, -, -, h1⟩ := exists_cleanFamily hcl hi hc hJ hσ hcu
      (hΩ.isRealVolume hcu.1) hs
    exact mem_iSup.2 fun P => mem_map.2 ((h1 P).mono fun q hq hq' =>
      ⟨⟨s, (hq hq').2.1⟩, .inl (hq hq').1⟩)
  obtain ⟨⟨w, hw, h⟩, hflat⟩ := h hcu
  suffices h1 : ∀ᶠ q in around t u, q.2.IsHolomorphic (fun _ => J' q.1) →
      (∃ s, HasSignFor (J' q.1) i closes q.2.toFun s) ∧
        ((∃ e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ q.2.carrier, q.2.toFun ∘ e = w q.1) ∨
          IsClean E q.2) by
    filter_upwards [h1] with q h2 h3
    refine (h2 h3).imp_right fun h4 => h4.symm.imp_right fun ⟨e, he⟩ => ⟨hcu, ⟨e⟩, fun ht => ?_⟩
    rw [ht] at h3 he
    refine isIsomorphic_of_comp_eq hJ' h3 hs.isHolomorphic hu (e := e.symm) (funext fun p => ?_)
    rw [comp_apply, ← congrFun hw.2.1, ← he, comp_apply, e.apply_symm_apply]
  have hsign {d : ℝ} (hd : d ≠ 0) : ∃ ε' : ℤˣ, 0 < ((ε' : ℤ) : ℝ) * d := by
    obtain h1 | h1 := hd.lt_or_gt
    exacts [⟨-1, by simpa using h1⟩, ⟨1, by simpa using h1⟩]
  obtain ⟨h, hB⟩ | ⟨h, hB⟩ := h
  · obtain ⟨-, B, -, hB₂, hB₃⟩ := exists_band hi hc hJ hσ hflat hu hs hw h
    have hR : ∀ᶠ r in 𝓝[>] 0, (B.curve r).IsHolomorphic fun _ => J' (B.time r) :=
      mem_of_superset (Ioo_mem_nhdsGT (pow_pos B.radius_pos 2)) fun r hr => (hB₂ r hr).1
    obtain ⟨c, hc'⟩ := h.exists_hasBandSign (o := o) hu' hw
    obtain ⟨ε', hε'⟩ := hsign (hB B hR)
    exact eventually_hasSignFor_of_branch hi hcl hJ hσ hu hs hw hΩ.self_of_nhds B.isClean
      ⟨_, B.eventually_hasSignFor hJ hr hΩ hcl hu' hs hw h hc' hR hε'⟩ hB₃
  · obtain ⟨-, B, -, hB₂, hB₃⟩ := exists_hole hi hc hJ hσ hflat hu hs hw h
    have hR : ∀ᶠ r in 𝓝[>] 0, (B.curve r).IsHolomorphic fun _ => J' (B.time r) :=
      mem_of_superset (Ioo_mem_nhdsGT (pow_pos B.radius_pos 2)) fun r hr => (hB₂ r hr).1
    obtain ⟨c, hc'⟩ := h.exists_hasHoleSign (o := o) hu'
    obtain ⟨ε', hε'⟩ := hsign (hB B hR)
    exact eventually_hasSignFor_of_branch hi hcl hJ hσ hu hs hw hΩ.self_of_nhds B.isClean
      ⟨_, B.eventually_hasSignFor hJ hr hΩ hcl hu' hs hw h hc' hR hε'⟩ hB₃

end BareCurves
