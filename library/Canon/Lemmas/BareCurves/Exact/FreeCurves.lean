/-
Lemmas only: curves with enough parameters to remove their defects.
-/
import Canon.Lemmas.BareCurves.ChartTransfer
import Canon.Lemmas.BareCurves.Exact.SheetFamilies
import Canon.Lemmas.BareCurves.Exact.Simple
import Canon.Lemmas.BareCurves.Position.Diffeomorph

/-!
# Curves with enough parameters

Whether a curve has enough parameters to remove its defects depends on the structures near the curve
only, and more parameters do no harm.  The curves of a chart of solutions have enough parameters.

## Main results

* `BareCurves.IsFreeFor.transfer`: other structures and more parameters.
* `BareCurves.SolutionChart.isFreeFor`: **the curves of a chart**.
-/

open Filter Function Manifold Metric Set SkeinCount Topology
open BorderedRiemannSurface (isBiholomorphism_refl)
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {i : M → X} {k : ℕ}

/-- Diffeomorphisms take the points where a curve has to move freely to such points. -/
theorem image_mem_tests {S S' : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [BorderedRiemannSurface S] [TopologicalSpace S'] [ChartedSpace (EuclideanHalfSpace 2) S']
    [BorderedRiemannSurface S'] (e : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S') {u : S' → X} {Q : Set S}
    (hQ : Q ∈ tests E i k (u ∘ e)) : e '' Q ∈ tests E i k u := by
  by_cases h : k < 6
  · rw [tests, if_pos h] at hQ ⊢
    exact image_mem_defects e hQ
  · rw [tests, if_neg h, mem_singleton_iff] at hQ ⊢
    rw [hQ, nodes_comp]
    exact image_preimage_eq _ e.surjective

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- Near a point outside of its support a field is zero. -/
theorem eventually_mem_closure_or {N : ℕ} (R : Fin N → EndoField E X) (x₀ : X) :
    ∀ᶠ x in 𝓝 x₀, ∀ j, x₀ ∈ closure {x | R j x ≠ 0} ∨ R j x = 0 := by
  refine eventually_all.2 fun j => ?_
  by_cases hj : x₀ ∈ closure {x | R j x ≠ 0}
  · exact .of_forall fun x => .inl hj
  · exact (isClosed_closure.isOpen_compl.eventually_mem hj).mono fun x hx =>
      .inr (by_contra fun h => hx (subset_closure h))

variable [IsManifold 𝓘(ℝ, E) ∞ X] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- **More parameters** do no harm, and the structures matter near the curve only. -/
theorem IsFreeFor.transfer {P' : Type} [NormedAddCommGroup P'] [NormedSpace ℝ P']
    {u : BareMap (range i)} {J' : P → u.carrier → EndoField E X} (h : IsFreeFor i u J' k)
    {J₁ : P' → u.carrier → EndoField E X} {f : P →L[ℝ] P'}
    (hJ₁ : ∀ p, IsSmoothFamily (fun e => J₁ e p) 0)
    (hJ : ∀ p, ∀ᶠ q in 𝓝 ((0 : P), u.toFun p), J₁ (f q.1) p q.2 = J' q.1 p q.2) :
    IsFreeFor i u J₁ k := by
  have hJ' (p) : ∀ᶠ q in 𝓝 ((0 : P), u.toFun p),
      J₁ (0 + f q.1) (Diffeomorph.refl (𝓡∂ 2) u.carrier ∞ p) q.2 = J' (0 + q.1) p q.2 := by
    simpa using hJ p
  have h1 {Q} (hQ : MovesFreely i J' 0 u.toFun Q) : MovesFreely i J₁ 0 u.toFun Q := by
    simpa using hQ.transfer (g := .refl _ _ _) isBiholomorphism_refl rfl hJ₁ hJ'
  exact ⟨h.isOntoFor.transfer (g := .refl _ _ _) isBiholomorphism_refl rfl hJ₁ hJ',
    fun Q hQ => h1 (h.movesFreely Q hQ),
    fun hu => (h.exists_movesFreely hu).imp fun p hp => ⟨hp.1, h1 hp.2⟩⟩

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] {σ : T → SymplecticForm 𝓘(ℝ, E) X}
  {J J₀ : T → EndoField E X} {N n : ℕ} {R : Fin N → EndoField E X}
  {a : Labels σ J (range i) n (Fin N → ℝ)} (α : SolutionChart i R J₀ a k)

/-- **The curves of a chart of solutions** have enough parameters, and no other defects. -/
theorem SolutionChart.isFreeFor [FiniteDimensional ℝ E] [IsManifold (𝓡 3) ∞ M]
    (he : ∀ j ∉ range α.β, α.e j = 0) {z : Fin α.d → ℝ} (hz : z ∈ ball 0 α.r) {t : T}
    {v : BareMap (range i)} {l : Fin n} (hv : α.IsCurve z t v l)
    {J₁ : P → v.carrier → EndoField E X} {f : T × (Fin α.m → ℝ) →L[ℝ] P}
    (hJ₁ : ∀ p, IsSmoothFamily (fun e => J₁ e p) 0)
    (hJ : ∀ p, ∀ᶠ q in 𝓝 ((0 : T × (Fin α.m → ℝ)), v.toFun p), J₁ (f q.1) p q.2 =
      movedSheets R J₀ t (α.coeff z) (extendBy α.β) (a.label t v l) q.1 p q.2) :
    IsFreeFor i v J₁ k ∧ ∀ j < k, defects (E := E) i v.toFun j = ∅ := by
  obtain ⟨rfl, g, hg, hgv, ha⟩ := hv
  have hi := α.isMapFamily.isSmoothEmbedding
  -- the structures agree near the curve
  have h1 (p : (α.v z).carrier) : ∀ᶠ q in 𝓝 ((0 : T × (Fin α.m → ℝ)), (α.v z).toFun p),
      J₁ (0 + f q.1) (g p) q.2 =
        movedSheets R J₀ α.t α.e (extendBy α.β) (a.label α.t α.u α.l) (α.y z + q.1)
          ((α.θ z).symm p) q.2 := by
    obtain ⟨p, rfl⟩ : ∃ q, α.θ z q = p := (α.θ z).surjective p
    have h2 : v.toFun (g (α.θ z p)) = (α.v z).toFun (α.θ z p) := congrFun hgv _
    have h3 : ∀ᶠ q in 𝓝 ((0 : T × (Fin α.m → ℝ)), (α.v z).toFun (α.θ z p)), ∀ j,
        v.toFun (g (α.θ z p)) ∈ closure {x | R j x ≠ 0} ∨ R j q.2 = 0 := by
      rw [h2]
      exact (continuous_snd.tendsto _).eventually (eventually_mem_closure_or R _)
    have h5 := hJ (g (α.θ z p))
    rw [h2] at h5
    filter_upwards [h3, h5] with q h3 h5
    rw [zero_add, h5, (α.θ z).symm_apply_apply, movedSheets, movedSheets, Prod.fst_add,
      Prod.snd_add, map_add, add_assoc, coeff, add_assoc]
    refine movedField_congr fun j => ?_
    obtain h3 | h3 := h3 j
    · left
      by_cases hj : j ∈ range α.β
      · exact congrArg _ (ha j hj p h3)
      · have h6 (c) : extendBy α.β c j = 0 := extend_apply' _ _ _ hj
        simp [he j hj, h6]
    · exact .inr h3
  have h2 {Q : Set (α.v z).carrier} (hQ : MovesFreely i (fun e q =>
      movedSheets R J₀ α.t α.e (extendBy α.β) (a.label α.t α.u α.l) e ((α.θ z).symm q)) (α.y z)
        (α.v z).toFun Q) : MovesFreely i J₁ 0 v.toFun (g '' Q) := hQ.transfer hg hgv hJ₁ h1
  have h3 : (v.toFun ∘ g) ∘ α.θ z = fun p => (α.v z).toFun (α.θ z p) := by rw [hgv]; rfl
  refine ⟨⟨(α.isChart.isOntoFor z hz).transfer hg hgv hJ₁ h1, fun Q hQ => ?_, fun hne => ?_⟩,
    fun j hj => ?_⟩
  · have h4 : (α.θ z).symm '' (g.symm '' Q) ∈ tests E i k fun p => (α.v z).toFun (α.θ z p) := by
      refine image_mem_tests (α.θ z).symm ?_
      have h5 : (fun p => (α.v z).toFun (α.θ z p)) ∘ (α.θ z).symm = v.toFun ∘ g :=
        (funext fun q => congrArg _ ((α.θ z).apply_symm_apply q)).trans hgv.symm
      rw [h5]
      refine image_mem_tests g.symm ?_
      rwa [show (v.toFun ∘ g) ∘ g.symm = v.toFun from
        funext fun q => congrArg _ (g.apply_symm_apply q)]
    have h5 := h2 ((α.isChart.hasVelocities_iff hz hi).1 (α.hasVelocities z hz _ h4))
    have h6 : g '' (α.θ z '' ((α.θ z).symm '' (g.symm '' Q))) = Q := by
      simp only [image_image, Diffeomorph.apply_symm_apply, image_id']
    rwa [h6] at h5
  · have hu : Nonempty α.u.carrier := hne.map fun q => (α.θ z).symm (g.symm q)
    obtain ⟨p, hp, h4⟩ := α.exists_hasVelocities hu
    have h5 := h2 ((α.isChart.hasVelocities_iff hz hi).1 (h4 z hz))
    rw [image_singleton, image_singleton] at h5
    exact ⟨_, (BorderedRiemannSurface.apply_mem_interior_iff g _).2
      ((BorderedRiemannSurface.apply_mem_interior_iff (α.θ z) p).2 hp), h5⟩
  · have h4 := α.defects_eq_empty z hz j hj
    rw [← h3] at h4
    exact (defects_comp_eq_empty_iff g).1 ((defects_comp_eq_empty_iff (α.θ z)).1 h4)

end BareCurves
