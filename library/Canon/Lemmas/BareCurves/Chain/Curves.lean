/-
Regular curves move freely when the almost complex structure is moved by templates.
-/
import Canon.Lemmas.BareCurves.CleanFamily
import Canon.Lemmas.BareCurves.FamilyVelocities
import Canon.Lemmas.BareCurves.FreezeNode
import Canon.Lemmas.BareCurves.Path.StandardPath
import Canon.Lemmas.BareCurves.Position.OpenVelocities

/-!
# Curves for moved structures

A clean regular curve persists when small combinations of templates move the almost complex
structure.  If the linearised equation has solutions with all jets at the points of a compact set,
the resulting family of curves moves freely there.

## Main results

* `BareCurves.IsTemplate.isSmoothFamily`: the moved structures depend smoothly on the coefficients.
* `BareCurves.IsTemplate.eventually_isTamed`: they are tamed if the coefficients are small.
* `BareCurves.exists_movedCurves`: the curves.
-/

open Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {N : ℕ} {L : Set X}
  {R : Fin N → EndoField E X} {J' : EndoField E X} {σ : SymplecticForm 𝓘(ℝ, E) X}

/-- The moved structures are a smooth family. -/
theorem IsTemplate.isSmoothFamily (hR : IsTemplate L R) (hJ' : IsAlmostComplexStructure J') :
    IsSmoothFamily (movedField R J') 0 := by
  obtain ⟨C, hC, -, hRC⟩ := hR.exists_support
  have h1 := isSmoothFamily_conjugateStructure (isSmoothFamily_const hJ' (0 : ℝ)) hR.1 hC hRC
  exact IsSmoothFamily.comp (g := fun c : Fin N → ℝ => ((0 : ℝ), c)) h1 univ_mem
    (contDiff_const.prodMk contDiff_id).contDiffOn

/-- The structures that are moved a little are tamed. -/
theorem IsTemplate.eventually_isTamed (hR : IsTemplate L R) (hJ' : IsAlmostComplexStructure J')
    (hσ : σ.IsTamed J') : ∀ᶠ c in 𝓝 0, σ.IsTamed (movedField R J' c) := by
  obtain ⟨C, hC, -, hRC⟩ := hR.exists_support
  have h1 : IsContinuousFamily (fun _ : ℝ => σ) fun _ => J' := fun t K _ ε hε =>
    .of_forall fun s x _ v w => by
      rw [sub_self, abs_zero]
      exact mul_nonneg hε.le (add_nonneg (apply_nonneg_of_isTamed σ hσ x v)
        (apply_nonneg_of_isTamed σ hσ x w))
  obtain ⟨δ, hδ, -, h2⟩ := h1.exists_forall_le_two_mul (t₀ := 0) hJ' hσ hC one_pos
  have h3 : ∀ᶠ c in 𝓝 0, ∀ x ∈ C, IsWithin σ J' δ x (movedField R J' c x) (J' x) := by
    have h4 := (hR.isSmoothFamily hJ').eventually_isWithin (σ := σ) (by rwa [movedField_zero]) hC hδ
    rwa [movedField_zero] at h4
  obtain ⟨O, hO, hO', -⟩ := hR.isSmoothFamily hJ'
  filter_upwards [h3, hO] with c hc hcO
  refine ⟨hO' c hcO, fun x v hv => ?_⟩
  by_cases hx : x ∈ C
  · linarith [hσ x v hv, (h2.self_of_nhds x hx _ (hc x hx) v).1]
  · rw [movedField_eq fun j => .inr (hRC j x hx)]
    exact hσ x v hv

variable [T2Space X] {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {i : M → X} {o : Orientation (𝓡 3) M}
  {closes : C(Circle, OrientedFrameBundle o) → Prop} {J : EndoField E X}
  {Ω : ∀ x : X, TangentSpace 𝓘(ℝ, E) x [⋀^Fin 3]→L[ℝ] ℂ} {u : BareMap (range i)}
  {T : Set u.carrier} {K : Set X} {s : ℤˣ}

/-- **Moved curves.** A clean regular curve persists when the structure is moved, as a family with
all velocities at the points of `T`, and there are no other curves near it. -/
theorem exists_movedCurves (hcl : IsSpinTest closes) (hJ : IsAlmostComplexStructure J)
    (hσ : σ.IsTamed J) (hi : σ.IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i))
    (hΩ : IsRealVolumeForm J i Ω) (hJ' : IsAlmostComplexStructure J') (hσ' : σ.IsTamed J')
    (hu : IsClean E u) (hT : IsCompact T)
    (hT' : T ⊆ (𝓡∂ 2).boundary u.carrier ∨ T ⊆ (𝓡∂ 2).interior u.carrier)
    (hKi : Disjoint K (range i)) (hJK : ∀ x ∉ K, J' x = J x)
    (hs : HasSignFor J' i closes u.toFun s) (hR : IsTemplate (range i) R)
    (hj : ∀ p ∈ T, HasJets i (fun c _ => movedField R J' c) 0 u.toFun {p}) :
    ∃ (U : Set (Fin N → ℝ)) (w : (Fin N → ℝ) → u.carrier → X), 0 ∈ U ∧ w 0 = u.toFun ∧
      IsMapFamily (fun _ => J) i U w ∧ (∀ z ∈ U, ∀ p ∈ T, HasVelocities (E := E) i w z {p}) ∧
      ∀ P, ∀ᶠ q in 𝓝 (0 : Fin N → ℝ) ×ˢ u.exactApproach P,
        q.2.1.IsHolomorphic (fun _ => movedField R J' q.1) → IsClean E q.2.1 ∧
          σ.IsTamed (movedField R J' q.1) ∧
          HasSignFor (movedField R J' q.1) i closes q.2.1.toFun s ∧
          ∃ e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ q.2.1.carrier, q.2.1.toFun ∘ e = w q.1 := by
  have hJi (c) (m : M) : movedField R J' c (i m) = J (i m) := by
    obtain ⟨C, -, hC, hRC⟩ := hR.exists_support
    rw [movedField_eq fun j => .inr (hRC j _ fun h => disjoint_left.1 hC h ⟨m, rfl⟩),
      hJK _ fun h => disjoint_left.1 hKi h ⟨m, rfl⟩]
  have h0 := movedField_zero R J'
  have hJR := hR.isSmoothFamily hJ'
  obtain ⟨Ω', hΩ'⟩ := hΩ.exists_of_isTamed hJ hJ' hσ hσ' fun m => h0 ▸ hJi 0 m
  obtain ⟨O, w, hO, h0O, hw0, hw, hwO, hnear⟩ := exists_cleanFamily hcl hi hc hJR (h0.symm ▸ hσ') hu
    (h0.symm ▸ hΩ'.isRealVolume hs.contMDiff) (h0.symm ▸ hs)
  have hiE : IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i :=
    FurtherNotions.MathlibLinks.isEmbeddedSubmanifold_iff.1 hi.1
  have hE : Module.finrank ℝ E = 6 := by rw [hi.2.1, finrank_euclideanSpace_fin]
  have hu' : IsBorderedCurve J' i u.toFun :=
    { isAlmostComplexStructure := hJ'
      finrank_eq := hE
      isSmoothEmbedding := hiE
      isTotallyReal := fun _ _ _ h => eq_zero_of_threefoldDeriv_eq hi hσ' h
      contMDiff := hs.contMDiff
      isHolomorphic := hs.1
      injective := hu.2.2.1
      mapsTo := u.mapsTo_boundary }
  -- the velocities
  obtain ⟨B, hB⟩ : ∃ B : Set (Fin 1), ∀ p ∈ T, ∀ k, p ∈ (𝓡∂ 2).boundary u.carrier ↔ k ∈ B := by
    rcases hT' with h | h
    · exact ⟨univ, fun p hp k => by simp [h hp]⟩
    · exact ⟨∅, fun p hp k => by simpa using (𝓡∂ 2).compl_boundary.ge (h hp)⟩
  have hv : ∀ᶠ z in 𝓝 (0 : Fin N → ℝ), ∀ p ∈ T, HasVelocities (E := E) i w z {p} := by
    refine (eventually_hasVelocities hE hiE hO h0O hw (fun z hz => (hwO z hz).2.1)
      (isCompact_univ_pi fun _ : Fin 1 => hT) (B := B)
        (fun Q hQ => ⟨injective_of_subsingleton Q, fun k => hB _ (hQ k trivial) k⟩)
          fun Q hQ => ?_).mono fun z hz p hp => by simpa using hz (fun _ => p) fun _ _ => hp
    rw [range_unique (f := Q)]
    refine IsRigid.hasVelocities (J := movedField R J') ?_ hJR (hO.mem_nhds h0O) hw ?_
      (fun e he => (hwO e he).2.1) (fun e he p v => ?_) ?_
    · rw [h0, hw0]
      exact hs.isRigid hu'
    · rwa [h0, hw0]
    · by_cases hv : v = 0
      · exact ⟨0, by simp [hv]⟩
      · obtain ⟨v', h1, -⟩ := ((hwO e he).1 p).2 v hv
        exact ⟨v', h1.symm⟩
    · rw [hw0]
      exact hj _ (hQ _ trivial)
  refine ⟨O ∩ interior {z | ∀ p ∈ T, HasVelocities (E := E) i w z {p}}, w,
    ⟨h0O, mem_interior_iff_mem_nhds.2 hv⟩, hw0,
      { finrank_eq := hE
        isSmoothEmbedding := hiE
        isClosed_range := hc
        isOpen := hO.inter isOpen_interior
        isSmoothFamily := fun _ _ => ⟨univ, univ_mem, fun _ _ => hJ,
          (hJ.contMDiff.comp contMDiff_snd).contMDiffOn⟩
        isTotallyReal := fun _ _ _ _ _ h => eq_zero_of_threefoldDeriv_eq hi hσ h
        contMDiffOn := hw.mono (prod_mono_left inter_subset_left)
        mapsTo := fun z hz => (hwO z hz.1).2.1
        isHolomorphic := fun z hz p hp => ?_
        injective_or := fun z hz p => .inl ((hwO z hz.1).1 p).1 },
      fun z hz => interior_subset hz.2, fun P => ?_⟩
  · obtain ⟨m, hm⟩ := (hwO z hz.1).2.1 hp
    refine ⟨turn (EuclideanSpace.single 1 1), by simp [turn],
      ((hwO z hz.1).2.2.self_of_nhdsSet p hp _).trans ?_⟩
    rw [← hm]
    exact congrArg (fun A : E →L[ℝ] E => A _) (hJi z m)
  · filter_upwards [hnear P, tendsto_fst.eventually (hR.eventually_isTamed hJ' hσ')] with q hq hqσ h
    exact ⟨(hq h).1, hqσ, (hq h).2⟩

end BareCurves
