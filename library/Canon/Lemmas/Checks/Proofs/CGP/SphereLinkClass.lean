/-
The class of the complement of a coloured link of the 3-sphere.
-/
import Canon.Lemmas.CGP.SpherePresentation
import Canon.Lemmas.CGP.SurgeryClass
import Canon.Lemmas.Checks.Proofs.CGP.EdgeValue
import Canon.Lemmas.Checks.Proofs.CGP.TubeMeridian
import Canon.Lemmas.Kirby.TubeTrace
import Canon.Lemmas.QuantumGroup.TypicalDegree
import Canon.Lemmas.RibbonGraph.Horizontal
import Canon.Lemmas.RibbonGraph.TangleBridge.Param

/-!
# The class of a coloured link of the 3-sphere

A closed ribbon diagram without coupons draws a link of the 3-sphere.  A first cohomology class of
the complement of this link is given by its values on the meridians of the components, and these are
arbitrary.  So the colours of a link determine the class that makes a compatible triple, as the
source says.

## Main results

* `Checks.SphereLinkClass.exists_coreLink`: the link drawn by a diagram of annuli.
* `Checks.SphereLinkClass.existsUnique_isCompatible`: the class exists and is unique.
-/

open AlgebraicTopology RibbonGraphB CategoryTheory MonoidalCategory Set Metric CGP
open QuantumGroup QuantumGroup.UnrolledSl2
open scoped Manifold ContDiff

noncomputable section

namespace Checks.SphereLinkClass

section Link

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty}

/-- The velocity of an annulus vanishes nowhere, at parameters outside the unit interval too. -/
theorem deriv_strand_ne_zero {ρ : Fin Λ.graph.ribbons} (hρ : Λ.graph.annular ρ = true) (s : ℝ) :
    deriv (Λ.strand ρ) s ≠ 0 := by
  have h1 : Λ.strand ρ = fun x => Λ.strand ρ (x - ⌊s⌋) := funext fun x => by
    have h := (Λ.annular_periodic ρ hρ).1.sub_int_mul_eq (x := x) ⌊s⌋
    rw [mul_one] at h
    exact h.symm
  have h2 : deriv (Λ.strand ρ) s = deriv (Λ.strand ρ) (s - ⌊s⌋) := by
    conv_lhs => rw [h1]
    exact deriv_comp_sub_const _ _ _
  rw [h2]
  exact Λ.deriv_strand_ne_zero ρ ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩

/-- Two parameters of annuli with the same point belong to the same annulus and differ by an
integer. -/
theorem strand_inj (hΛ : ∀ ρ, Λ.graph.annular ρ = true) {ρ ρ' : Fin Λ.graph.ribbons} {s s' : ℝ}
    (h : Λ.strand ρ s = Λ.strand ρ' s') : ρ = ρ' ∧ ∃ k : ℤ, s - s' = k := by
  have hf : ∀ ρ s, Λ.strand ρ (Int.fract s) = Λ.strand ρ s := fun ρ s => by
    have h := (Λ.annular_periodic ρ (hΛ ρ)).1.sub_int_mul_eq (x := s) ⌊s⌋
    rwa [mul_one] at h
  obtain ⟨h1, h2⟩ := Λ.strand_injective ρ ρ' (Int.fract s) (Int.fract s')
    ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩ ⟨Int.fract_nonneg s', (Int.fract_lt_one s').le⟩
    (by rw [hf, hf, h])
  refine ⟨h1, ⌊s⌋ - ⌊s'⌋, ?_⟩
  have h3 : Int.fract s = Int.fract s' := by
    refine h2.resolve_right fun h => absurd h.2 (ne_of_lt (abs_lt.2 ⟨?_, ?_⟩))
    · linarith [Int.fract_nonneg s, Int.fract_lt_one s']
    · linarith [Int.fract_nonneg s', Int.fract_lt_one s]
  rw [Int.fract, Int.fract] at h3
  push_cast
  linarith

/-- **The link drawn by a diagram of annuli.**  Read in the 3-sphere, the annuli of a closed ribbon
diagram, each run through once in its direction, are the components of a link. -/
theorem exists_coreLink (hΛ : ∀ ρ, Λ.graph.annular ρ = true) :
    ∃ L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) Λ.graph.ribbons, ∀ ρ s,
      sphereChart (Λ.strand ρ s) = L ρ (2 * Real.pi * (outward (Λ.graph.dir ρ) * s)) := by
  have hπ : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hε : ∀ ρ, outward (Λ.graph.dir ρ) * outward (Λ.graph.dir ρ) = 1 := fun ρ => by
    rw [outward]
    split <;> norm_num
  have hε' : ∀ ρ, ∃ k : ℤ, outward (Λ.graph.dir ρ) = k := fun ρ => by
    rw [outward]
    split
    · exact ⟨1, by norm_num⟩
    · exact ⟨-1, by norm_num⟩
  let γ : ∀ ρ : Fin Λ.graph.ribbons, ℝ → ℝ × ℝ × ℝ := fun ρ t =>
    Λ.strand ρ (outward (Λ.graph.dir ρ) / (2 * Real.pi) * t)
  have hγ : ∀ ρ t, HasDerivAt (γ ρ) ((outward (Λ.graph.dir ρ) / (2 * Real.pi)) •
      deriv (Λ.strand ρ) (outward (Λ.graph.dir ρ) / (2 * Real.pi) * t)) t := fun ρ t =>
    ((Λ.strand_contDiff ρ).differentiable (by simp) _).hasDerivAt.scomp t
      (by simpa using (hasDerivAt_id t).const_mul (outward (Λ.graph.dir ρ) / (2 * Real.pi)))
  refine ⟨⟨fun ρ => sphereChart ∘ γ ρ, fun ρ => ?_, fun ρ t => ?_, fun ρ t => ?_,
    fun ρ ρ' t t' h => ?_⟩, fun ρ s => ?_⟩
  · exact contMDiff_stereoInv_coords.comp
      ((Λ.strand_contDiff ρ).comp (contDiff_const.mul contDiff_id)).contMDiff
  · obtain ⟨k, hk⟩ := hε' ρ
    have h := (Λ.annular_periodic ρ (hΛ ρ)).1.int_mul k
      (outward (Λ.graph.dir ρ) / (2 * Real.pi) * t)
    refine congrArg sphereChart (Eq.trans (congrArg (Λ.strand ρ) ?_) h)
    rw [hk, mul_one]
    field_simp
  · let B : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) sphereChart (γ ρ t)
    intro h
    have h1 := TubeMeridian.mfderiv_comp_curve (f := sphereChart) (t := t) rfl
      ((contMDiff_stereoInv_coords _).mdifferentiableAt (by simp)) (hγ ρ t)
    rw [h] at h1
    have h2 := (bijective_mfderiv_stereoInv_coords (γ ρ t)).1 (h1.symm.trans B.map_zero.symm)
    rcases smul_eq_zero.1 h2 with h3 | h3
    · exact left_ne_zero_of_mul_eq_one (hε ρ) ((div_eq_zero_iff.1 h3).resolve_right hπ)
    · exact deriv_strand_ne_zero (hΛ ρ) _ h3
  · obtain ⟨h1, k, hk⟩ := strand_inj hΛ (sphereChart_injective h)
    subst h1
    obtain ⟨l, hl⟩ := hε' ρ
    refine ⟨rfl, l * k, ?_⟩
    have h2 := hε ρ
    rw [← mul_sub, hl] at hk
    rw [hl] at h2
    push_cast
    field_simp at hk
    linear_combination (l : ℝ) * hk - (t - t') * h2
  · refine congrArg sphereChart (congrArg (Λ.strand ρ) ?_)
    have := hε ρ
    field_simp
    linear_combination -s * this

end Link

section Class

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {Tb : Knot.Tube L} {G : Type} [AddCommGroup G]

/-- **Classes of a link complement.**  A first cohomology class of the complement of a link of the
3-sphere is given by its values on the meridians of the components, and these are arbitrary. -/
theorem existsUnique_class (hTb : Tb.PreservesOrientation (Manifold.sphereOrientation 3))
    {A : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hA : A = L.complement) (β : Fin n → G) :
    ∃! w : singularCohomologyB ℤ ↥A G 1, ∀ (i : Fin n) (μ : C(Circle, ↥A)),
      (∀ z : Circle, (μ z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = Tb i (0, (z : ℂ))) →
        singularCohomologyB.evalLoop ℤ G (FundamentalGroup.circleLoop μ) w = β i := by
  subst hA
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have : PathConnectedSpace L.complement := isPathConnected_iff_pathConnectedSpace.1
    (Manifold3.isPathConnected_complement_of_tube Tb)
  let y₀ : L.complement := Classical.arbitrary _
  let P : ∀ i, Path (Tb.basePoint i) y₀ := fun i => PathConnectedSpace.somePath _ _
  obtain ⟨ξ, hξ, -⟩ := Tb.exists_monoidHom_linkingMatrix hTb P β
  choose ℓ hℓ hℓ' using fun i => Tb.exists_meridianCurve i
  have hr : ∀ i, FundamentalGroup.RepresentsLoop _ (ℓ i) := fun i =>
    (FundamentalGroup.representsLoop_mulEquivOfPath_iff (P i)).2
      (FundamentalGroup.representsLoop_fromPath _ (ℓ i) (hℓ' i))
  have hμ : ∀ (i : Fin n) (μ : C(Circle, L.complement)),
      (∀ z : Circle, (μ z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = Tb i (0, (z : ℂ))) →
        μ = ℓ i := fun i μ h =>
    ContinuousMap.ext fun z => Subtype.ext ((h z).trans (hℓ i z).symm)
  refine ⟨(singularCohomologyOneEquivHom ℤ L.complement G y₀).symm (MonoidHom.toAdditiveLeft ξ),
    fun i μ h => ?_, fun w hw => ?_⟩
  · obtain rfl := hμ i μ h
    refine (Manifold3.evalLoop_circleLoop_eq_of_representsLoop _ (hr i)).trans ?_
    erw [LinearEquiv.apply_symm_apply]
    exact congrArg Multiplicative.toAdd (hξ i)
  · refine (LinearEquiv.eq_symm_apply _).2 ?_
    let χ : FundamentalGroup L.complement y₀ →* Multiplicative G :=
      AddMonoidHom.toMultiplicativeRight (singularCohomologyOneEquivHom ℤ L.complement G y₀ w)
    suffices hψ : χ / ξ = 1 from
      AddMonoidHom.ext fun a => DFunLike.congr_fun (div_eq_one.1 hψ) a.toMul
    refine MonoidHom.ext fun a => Tb.eq_one_of_forall_torusLoop (χ / ξ) P (fun i => ?_) a
    rw [MonoidHom.div_apply, div_eq_one, hξ]
    exact congrArg Multiplicative.ofAdd ((Manifold3.evalLoop_circleLoop_eq_of_representsLoop w
      (hr i)).symm.trans (hw i (ℓ i) (hℓ i)))

end Class

section Compatible

variable {r : ℕ} [NeZero r]
  {Λ : Diagram (Boundary.empty : Boundary (WeightModuleB r)) Boundary.empty}

/-- **The colours of a link determine the class.**  Let the closed ribbon diagram `Λ` have no
coupon, and let its annuli be coloured by the modules `V_α`, with any complex numbers `α`.  Then the
complement of the link that `Λ` draws in the 3-sphere has one and only one first cohomology class
that makes a compatible triple. -/
theorem existsUnique_isCompatible (hΛ : Λ.figure.2 = ∅) {α : Fin Λ.graph.ribbons → ℂ}
    (hα : ∀ ρ, Λ.colouring.ribbon ρ = typicalModule r (α ρ)) :
    ∃! w, IsCompatible r (sphereGraph Λ) w := by
  have hann := Λ.annular_of_closed hΛ
  have hcoup : IsEmpty (Fin Λ.graph.coupons) := range_eq_empty_iff.1 hΛ
  obtain ⟨L, hL⟩ := exists_coreLink hann
  obtain ⟨Tb, hTb, -⟩ := Knot.Tube.exists_preservesOrientation_sphereLinkingNumber_eq L 0
  have hsupp : ∀ q ∈ Λ.support, ∃ i t, sphereChart q = L i t := by
    rintro q (hq | hq)
    · obtain ⟨ρ, s, -, rfl⟩ := mem_iUnion.1 hq
      exact ⟨ρ, _, hL ρ s⟩
    · obtain ⟨c, -⟩ := mem_iUnion.1 hq
      exact isEmptyElim c
  have hA : ((sphereGraph Λ).support)ᶜ = L.complement := by
    ext x
    rw [mem_compl_iff, sphereGraph_support, SetLike.mem_coe, L.mem_complement]
    constructor
    · rintro h i t rfl
      have hε : outward (Λ.graph.dir i) * outward (Λ.graph.dir i) = 1 := by
        rw [outward]
        split <;> norm_num
      set s := outward (Λ.graph.dir i) * (t / (2 * Real.pi)) with hs
      have h1 := (Λ.annular_periodic i (hann i)).1.sub_int_mul_eq (x := s) ⌊s⌋
      rw [mul_one] at h1
      refine h ⟨_, Or.inl (mem_iUnion.2 ⟨i, Int.fract s,
        ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, rfl⟩), ?_⟩
      refine (congrArg sphereChart h1).trans ((hL i s).trans (congrArg (L i) ?_))
      rw [hs, ← mul_assoc (outward _), hε]
      field_simp
    · rintro h ⟨q, hq, rfl⟩
      obtain ⟨i, t, e⟩ := hsupp q hq
      exact h i t e.symm
  obtain ⟨w, hw, huniq⟩ := existsUnique_class hTb hA fun ρ =>
    ((α ρ + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
  refine ⟨w, ?_, fun w' hw' => huniq w' fun i μ hμ => ?_⟩
  · refine (CompatibleTriple.isCompatible_iff_exists_isMeridian _ w).2 fun e X he => ?_
    obtain ⟨ρ, rfl, rfl⟩ := (sphereDrawing Λ).isEdge_iff.1 he
    let m : C(Circle, ↥((sphereGraph Λ).support)ᶜ) :=
      ⟨fun z => ⟨Tb ρ (0, (z : ℂ)), hA.ge (Tb.mem_complement ρ 0 z.coe_ne_zero)⟩,
        Continuous.subtype_mk ((Tb.contMDiff ρ).continuous.comp
          (continuous_const.prodMk continuous_subtype_val)) _⟩
    refine ⟨m, TubeMeridian.isMeridian_of_tube hTb hsupp (hL ρ) fun _ => rfl, ?_⟩
    exact hα ρ ▸ (hasDegree_typicalModule_iff r (α ρ) _).2 (hw ρ m fun _ => rfl)
  · have h := hw' _ _ ((sphereDrawing Λ).isEdge i) μ
      (TubeMeridian.isMeridian_of_tube hTb hsupp (hL i) hμ)
    exact (hasDegree_typicalModule_iff r (α i) _).1 (hα i ▸ h)

end Compatible

end Checks.SphereLinkClass
