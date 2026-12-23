import Canon.CobordismSingularities.Structured.Proofs.Collar.SumOver
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.PreimageSubmanifold

/-!
# Manifolds over a family given by graphs

Near each of its points let a family of manifolds over a fibrewise submanifold consist of the
graphs of a section of a projection, smooth along the base and continuous in the parameter.  Then
the pairs form a fibrewise submanifold which submerses onto the base.

## Main results

* `CobordismSingularities.Collar.isFibrewiseSubmanifold_graphOver`: the pairs and the lifts.
-/

open Filter Function Set Topology Canon Canon.Bordism HigherBord
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Collar

universe u

section Graph

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {P : Type*} [TopologicalSpace P]
  {d e : ℕ}

/-- Near `p` the set `K` consists of graphs: of a section, smooth along fibres, of a projection
onto a subspace of dimension `e`, over the points of `M`. -/
def HasGraphAt (e : ℕ) (M : Set (E × P)) (K : Set ((E × F) × P)) (p : (E × F) × P) : Prop :=
  ∃ (T : Submodule ℝ F) (π : F →L[ℝ] T) (O : Set ((E × T) × P)) (W : Set ((E × F) × P))
      (σ : (E × T) × P → F),
    Module.finrank ℝ T = e ∧ (∀ x : T, π x = x) ∧ IsOpen O ∧ IsOpen W ∧ p ∈ W ∧
      IsSmoothAlongFibres σ O ∧ (∀ y ∈ O, π (σ y) = y.1.2) ∧
      ∀ q ∈ W, (q.1.1, q.2) ∈ M →
        ((q.1.1, π q.1.2), q.2) ∈ O ∧ (q ∈ K ↔ σ ((q.1.1, π q.1.2), q.2) = q.1.2)

/-- **Graphs over a fibrewise submanifold form one**, and every tangent vector below lifts. -/
theorem isFibrewiseSubmanifold_graphOver {M : Set (E × P)} (hM : IsFibrewiseSubmanifold d M)
    {K : Set ((E × F) × P)} (hsub : ∀ q ∈ K, (q.1.1, q.2) ∈ M)
    (hK : ∀ p ∈ K, HasGraphAt e M K p) :
    IsFibrewiseSubmanifold (d + e) K ∧
      ∀ p ∈ K, ∀ v ∈ Submodule.span ℝ (tangentConeAt ℝ {x | (x, p.2) ∈ M} p.1.1),
        ∃ y ∈ Submodule.span ℝ (tangentConeAt ℝ {x | (x, p.2) ∈ K} p.1), y.1 = v := by
  suffices key : ∀ p ∈ K, ∃ (S' : Set ((E × F) × P)) (W : Set ((E × F) × P)),
      IsFibrewiseSubmanifold (d + e) S' ∧ p ∈ S' ∧ IsOpen W ∧ p ∈ W ∧
        (∀ q ∈ W, (q ∈ K ↔ q ∈ S')) ∧
        ∀ v ∈ Submodule.span ℝ (tangentConeAt ℝ {x | (x, p.2) ∈ M} p.1.1),
          ∃ y ∈ Submodule.span ℝ (tangentConeAt ℝ {x | (x, p.2) ∈ S'} p.1), y.1 = v by
    refine ⟨IsFibrewiseSubmanifold.of_local fun p hp ↦ ?_, fun p hp v hv ↦ ?_⟩
    · obtain ⟨S', W, h₁, h₂, h₃, h₄, h₅, -⟩ := key p hp
      exact ⟨S', W, h₁, h₂, h₃, h₄, h₅⟩
    · obtain ⟨S', W, -, -, hW, hpW, hiff, hlift⟩ := key p hp
      obtain ⟨y, hy, hyv⟩ := hlift v hv
      have hev : ∀ᶠ x in 𝓝 p.1, (x, p.2) ∈ K ↔ (x, p.2) ∈ S' :=
        ((Continuous.prodMk_left p.2).continuousAt.eventually_mem (hW.mem_nhds hpW)).mono
          fun x hx ↦ hiff _ hx
      have := tangentConeAt_congr (𝕜 := ℝ)
        (nhdsWithin_eq_iff_eventuallyEq.2 (Filter.eventuallyEq_set.2 hev))
      exact ⟨y, this ▸ hy, hyv⟩
  intro p hp
  obtain ⟨T, π, O, W, σ, hT, hπ, hO, hW, hpW, hσ, hsec, hiff⟩ := hK p hp
  -- the product of the base with the subspace
  let S₀ : Set ((E × F) × P) := {q | (q.1.1, q.2) ∈ M ∧ q.1.2 ∈ T}
  have hTfam : IsFibrewiseSubmanifold e {q : F × P | q.1 ∈ T} := fun q _ ↦
    ⟨.refl _, T, trivial, hT, fun _ _ ↦ rfl, .of_contDiff contDiff_id, .of_contDiff contDiff_id,
      fun _ _ ↦ Iff.rfl⟩
  have hS₀ : IsFibrewiseSubmanifold (d + e) S₀ := hM.prod hTfam
  -- straightening the graphs
  let V : Set ((E × F) × P) := W ∩ {q | ((q.1.1, π q.1.2), q.2) ∈ O}
  let pr : E × F →L[ℝ] E × T :=
    (ContinuousLinearMap.fst ℝ E F).prod (π.comp (ContinuousLinearMap.snd ℝ E F))
  let Ψ : (E × F) × P → E × F := fun q ↦
    (q.1.1, q.1.2 - σ ((q.1.1, π q.1.2), q.2) + (π q.1.2 : F))
  let Θ : (E × F) × P → E × F := fun q ↦
    (q.1.1, q.1.2 + σ ((q.1.1, π q.1.2), q.2) - (π q.1.2 : F))
  have hO' : IsOpen {q : (E × F) × P | ((q.1.1, π q.1.2), q.2) ∈ O} :=
    hO.preimage (by fun_prop)
  have hV : IsOpen V := hW.inter hO'
  have hs : IsSmoothAlongFibres (fun q : (E × F) × P ↦ σ ((q.1.1, π q.1.2), q.2))
      {q | ((q.1.1, π q.1.2), q.2) ∈ O} := hσ.comp_right hO pr
  have hadd : IsSmoothAlongFibres
      (fun q : (E × F) × P ↦ (q.1.1, q.1.2 + (π q.1.2 : F))) univ :=
    IsSmoothAlongFibres.of_contDiff (g := fun a : E × F ↦ (a.1, a.2 + (π a.2 : F)))
      (contDiff_fst.prodMk (contDiff_snd.add
        ((T.subtypeL.comp (π.comp (ContinuousLinearMap.snd ℝ E F))).contDiff)))
  have hsub' : IsSmoothAlongFibres
      (fun q : (E × F) × P ↦ (q.1.1, q.1.2 - (π q.1.2 : F))) univ :=
    IsSmoothAlongFibres.of_contDiff (g := fun a : E × F ↦ (a.1, a.2 - (π a.2 : F)))
      (contDiff_fst.prodMk (contDiff_snd.sub
        ((T.subtypeL.comp (π.comp (ContinuousLinearMap.snd ℝ E F))).contDiff)))
  have hΨs : IsSmoothAlongFibres Ψ {q | ((q.1.1, π q.1.2), q.2) ∈ O} := by
    have h := (hadd.mono (subset_univ _)).add
      (hs.comp_left (-(ContinuousLinearMap.inr ℝ E F)))
    convert h using 1
    funext q
    refine Prod.ext (by simp [Ψ]) ?_
    simp [Ψ]
    abel
  have hΘs : IsSmoothAlongFibres Θ {q | ((q.1.1, π q.1.2), q.2) ∈ O} := by
    have h := (hsub'.mono (subset_univ _)).add (hs.comp_left (ContinuousLinearMap.inr ℝ E F))
    convert h using 1
    funext q
    refine Prod.ext (by simp [Θ]) ?_
    simp [Θ]
    abel
  have hπΨ : ∀ q : (E × F) × P, ((q.1.1, π q.1.2), q.2) ∈ O → π (Ψ q).2 = π q.1.2 :=
    fun q hq ↦ by simp [Ψ, hsec _ hq, hπ]
  have hπΘ : ∀ q : (E × F) × P, ((q.1.1, π q.1.2), q.2) ∈ O → π (Θ q).2 = π q.1.2 :=
    fun q hq ↦ by simp [Θ, hsec _ hq, hπ]
  -- its derivative is onto
  have hsurj : ∀ q ∈ V, Function.Surjective (fibreDeriv Ψ q) := fun q hq ↦ by
    have hqO : ((q.1.1, π q.1.2), q.2) ∈ O := hq.2
    have hΨq : ((((Ψ q).1, π (Ψ q).2)), q.2) ∈ O := by
      rw [hπΨ q hqO]
      exact hqO
    have hΨd : HasFDerivAt (fun a ↦ Ψ (a, q.2)) (fibreDeriv Ψ q) q.1 :=
      hΨs.hasFDerivAt hqO
    have hback : Θ (Ψ q, q.2) = q.1 := Prod.ext rfl <| by
      show (Ψ q).2 + σ (((Ψ q).1, π (Ψ q).2), q.2) - (π (Ψ q).2 : F) = q.1.2
      rw [hπΨ q hqO]
      simp only [Ψ]
      abel
    have hΘd : HasFDerivAt (fun a ↦ Θ (a, q.2)) (fibreDeriv Θ (Ψ q, q.2)) (Ψ q) :=
      hΘs.hasFDerivAt (q := (Ψ q, q.2)) hΨq
    have hΨd' : HasFDerivAt (fun a ↦ Ψ (a, q.2)) (fibreDeriv Ψ q) (Θ (Ψ q, q.2)) :=
      hback.symm ▸ hΨd
    have hid : (fibreDeriv Ψ q).comp (fibreDeriv Θ (Ψ q, q.2)) = ContinuousLinearMap.id ℝ _ := by
      refine (hΨd'.comp (Ψ q) hΘd).unique ((hasFDerivAt_id (Ψ q)).congr_of_eventuallyEq ?_)
      have ho : ∀ᶠ a in 𝓝 (Ψ q), ((a.1, π a.2), q.2) ∈ O :=
        (Continuous.continuousAt (by fun_prop)).eventually_mem (hO.mem_nhds hΨq)
      filter_upwards [ho] with a ha
      show Ψ (Θ (a, q.2), q.2) = a
      refine Prod.ext rfl ?_
      show (Θ (a, q.2)).2 - σ (((Θ (a, q.2)).1, π (Θ (a, q.2)).2), q.2) +
        (π (Θ (a, q.2)).2 : F) = a.2
      rw [hπΘ (a, q.2) ha]
      simp only [Θ]
      abel
    exact fun v ↦ ⟨fibreDeriv Θ (Ψ q, q.2) v, DFunLike.congr_fun hid v⟩
  obtain ⟨hS', hspan⟩ := hS₀.preimage_transverse (d' := d + e) (Ψ := Ψ) (g := id) continuous_id hV
    (hΨs.mono inter_subset_right) (by omega) fun q hq _ ↦ by
      rw [LinearMap.range_eq_top.2 (hsurj q hq), top_sup_eq]
  set S' := V ∩ (fun q : (E × F) × P ↦ (Ψ q, id q.2)) ⁻¹' S₀
  have hmem : ∀ q ∈ V, (q ∈ K ↔ q ∈ S') := fun q hq ↦ by
    constructor
    · intro hqK
      obtain ⟨-, h⟩ := hiff q hq.1 (hsub q hqK)
      refine ⟨hq, hsub q hqK, ?_⟩
      show q.1.2 - σ ((q.1.1, π q.1.2), q.2) + (π q.1.2 : F) ∈ T
      rw [h.1 hqK, sub_self, zero_add]
      exact (π q.1.2).2
    · rintro ⟨-, hqM, hqT⟩
      obtain ⟨hqO, h⟩ := hiff q hq.1 hqM
      refine h.2 ?_
      have h₁ : q.1.2 - σ ((q.1.1, π q.1.2), q.2) ∈ T := by
        have := T.sub_mem hqT (π q.1.2).2
        simpa [Ψ] using this
      have h₂ := congrArg Subtype.val (hπ ⟨_, h₁⟩)
      simp only [map_sub, hsec _ hqO, sub_self, ZeroMemClass.coe_zero] at h₂
      exact (sub_eq_zero.1 h₂.symm).symm
  have hpV : p ∈ V := ⟨hpW, (hiff p hpW (hsub p hp)).1⟩
  have hpS' : p ∈ S' := (hmem p hpV).1 hp
  refine ⟨S', V, hS', hpS', hV, hpV, hmem, fun v hv ↦ ?_⟩
  obtain ⟨z, hz⟩ := hsurj p hpV (v, 0)
  have hv₀ : (v, (0 : F)) ∈
      Submodule.span ℝ (tangentConeAt ℝ {x | (x, p.2) ∈ S₀} (Ψ p)) := by
    have hle : Submodule.span ℝ (tangentConeAt ℝ {x | (x, p.2) ∈ M} p.1.1) ≤
        (Submodule.span ℝ (tangentConeAt ℝ {x | (x, p.2) ∈ S₀} (Ψ p))).comap
          (LinearMap.inl ℝ E F) :=
      Submodule.span_le.2 fun w hw ↦ Submodule.subset_span <| by
        simpa [Ψ] using mapsTo_tangentConeAt_add (ContinuousLinearMap.inl ℝ E F)
          ((0 : E), (Ψ p).2) (T := {x | (x, p.2) ∈ S₀})
          (fun a ha ↦ by exact ⟨by simpa using ha, by simpa using hpS'.2.2⟩) p.1.1 hw
    exact hle hv
  refine ⟨z, ?_, ?_⟩
  · rw [hspan p hpS']
    rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe]
    rw [hz]
    exact hv₀
  · have h := (hΨs.mono (inter_subset_right (s := W))).fibreDeriv_section hV
      (ContinuousLinearMap.fst ℝ E F) (ι := ContinuousLinearMap.fst ℝ E F) (fun q _ ↦ rfl) hpV z
    rw [show fibreDeriv Ψ p z = (v, 0) from hz] at h
    exact h.symm

end Graph

end CobordismSingularities.Collar
