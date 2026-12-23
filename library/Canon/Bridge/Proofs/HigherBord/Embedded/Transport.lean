import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.BlendMap
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Carrying an embedded manifold along a family which moves only in bands of times

A family of subsets of a vector space with a time is given, which outside a closed set `B` of
times does not depend on the parameter and which over a larger set `B'` is, with compact support,
a fibrewise submanifold with nowhere constant time. Then a manifold embedded onto one member is
embedded onto each other one, over a connected space of parameters, the points common to all
members staying: over `B'` it is moved by the blend of two retractions which keep the time.

## Main results

* `Canon.Bordism.IsFibrewiseSubmanifold.exists_carried`: the embedding onto each member.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon.Bordism

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Type*} [MetricSpace P] {n : ℕ} {τ : E →L[ℝ] ℝ}
  {EW : Type*} [NormedAddCommGroup EW] [NormedSpace ℝ EW] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ EW H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

/-- `ι` is a smooth injective map with injective differentials of `W` onto the member `a` of `X`,
equal to `ι₀` at the points which lie in every member. -/
def IsCarried (I : ModelWithCorners ℝ EW H) (X : P → Set E) (ι₀ : W → E) (a : P) (ι : W → E) :
    Prop :=
  ContMDiff I 𝓘(ℝ, E) ∞ ι ∧ Injective ι ∧ (∀ w, Injective (mfderiv I 𝓘(ℝ, E) ι w)) ∧
    range ι = X a ∧ ∀ w, (∀ b, ι₀ w ∈ X b) → ι w = ι₀ w

variable {S : Set (E × P)} {X : P → Set E} {A B B' : Set ℝ} {ι₀ : W → E}

/-- An embedding onto a member is carried onto the members of nearby parameters. -/
theorem IsFibrewiseSubmanifold.exists_pos_carried (hS : IsFibrewiseSubmanifold n S)
    (hB : IsClosed B) (hBB' : B ⊆ interior B')
    (hX : ∀ e a, τ e ∈ B' → (e ∈ X a ↔ (e, a) ∈ S ∧ τ e ∈ A))
    (hconst : ∀ e a b, τ e ∉ B → e ∈ X a → e ∈ X b)
    (hK : IsCompact {q : E × P | q.1 ∈ X q.2 ∧ τ q.1 ∈ B'})
    (hτ : ∀ p ∈ S, ∃ v ∈ Submodule.span ℝ (tangentConeAt ℝ {e | (e, p.2) ∈ S} p.1), τ v ≠ 0) :
    ∃ δ > 0, ∀ a b : P, dist a b < δ → ∀ ι : W → E, IsCarried I X ι₀ a ι →
      ∃ ι', IsCarried I X ι₀ b ι' := by
  set K := {q : E × P | q.1 ∈ X q.2 ∧ τ q.1 ∈ B'}
  have hKS : K ⊆ S := fun q hq ↦ ((hX q.1 q.2 hq.2).1 hq.1).1
  obtain ⟨U, r, hr, hKU⟩ := hS.exists_retraction hK hKS τ fun p hp ↦ hτ p (hKS hp)
  obtain ⟨G, hdiag, hdom, hG, hGs, hGs'⟩ := exists_blendHomeomorph hr hK hKS hKU
  have hGτ : ∀ x ∈ G.source, τ (blendPoint r x).1 = τ x.1.1 := fun x hx ↦ by
    obtain ⟨hxU, hxU'⟩ := hdom x hx
    simp [blendPoint, (hr.2.2.1 _ hxU).2, (hr.2.2.1 _ hxU').2]
  let α : C(P × P, P) := ⟨Prod.fst, continuous_fst⟩
  let β : C(P × P, P) := ⟨Prod.snd, continuous_snd⟩
  let Θ := blendMap hG hGτ α β (ContinuousMap.const ℝ 1)
  obtain ⟨hΘs, hΘs'⟩ := isSmoothAlongFibres_blendMap (hG := hG) (hτ := hGτ) (α := α) (β := β)
    (χ := ContinuousMap.const ℝ 1) contDiff_const hGs hGs'
  have happly : ∀ (e : E) (p : P × P),
      Θ (e, p) = (e + (r (r (e, p.1), p.2) - r (e, p.1)), p) := fun e p ↦ by
    simp [Θ, blendMap_apply, α, β]
  let Sa : Set (E × (P × P)) := {q | (q.1, q.2.1) ∈ S}
  let Sb : Set (E × (P × P)) := {q | (q.1, q.2.2) ∈ S}
  have hdom' : ∀ q ∈ Θ.source, (q.1, q.2.1) ∈ U ∧ (r (q.1, q.2.1), q.2.2) ∈ U := fun q hq ↦
    hdom _ hq
  have hval : ∀ q ∈ Θ.source, (q.1, q.2.1) ∈ S → (Θ q).1 = r (q.1, q.2.2) := fun q hq hqS ↦ by
    obtain ⟨hqU, -⟩ := hdom' q hq
    rw [show q = (q.1, q.2) from rfl, happly, hr.2.2.2 _ hqU hqS]
    simp
  have himage : Θ '' (Sa ∩ Θ.source) ⊆ Sb := by
    rintro _ ⟨q, ⟨hqS, hq⟩, rfl⟩
    obtain ⟨hqU, hqU'⟩ := hdom' q hq
    rw [hr.2.2.2 _ hqU hqS] at hqU'
    show ((Θ q).1, q.2.2) ∈ S
    rw [hval q hq hqS]
    exact (hr.2.2.1 _ hqU').1
  have himagefam : IsFibrewiseSubmanifold n (Θ '' (Sa ∩ Θ.source)) :=
    IsFibrewiseSubmanifold.image_inter_source (hS.preimage (f := Prod.fst) continuous_fst) Θ
      (fun _ _ ↦ rfl) hΘs hΘs'
  -- what holds near the diagonal over the band
  let good : E × (P × P) → Prop := fun q ↦
    q ∈ Θ.source ∧ (q ∈ Sb → q ∈ Θ '' (Sa ∩ Θ.source))
  have hgood : ∀ p ∈ K, ∀ᶠ q in 𝓝 ((p.1, (p.2, p.2)) : E × (P × P)), good q := fun p hp ↦ by
    set q₀ : E × (P × P) := (p.1, (p.2, p.2))
    have hsrc : q₀ ∈ Θ.source := hdiag p hp 1 ⟨zero_le_one, le_rfl⟩
    have hfix : Θ q₀ = q₀ := by
      refine Prod.ext ?_ rfl
      rw [hval q₀ hsrc (hKS hp)]
      exact hr.2.2.2 _ (hKU hp) (hKS hp)
    exact (Θ.open_source.eventually_mem hsrc).and
      (IsFibrewiseSubmanifold.eventually_mem_of_subset
        (hS.preimage (f := Prod.snd) continuous_snd) himagefam himage
        ⟨q₀, ⟨hKS hp, hsrc⟩, hfix⟩)
  obtain ⟨δ, hδ, hthick⟩ : ∃ δ > 0, ∀ p ∈ K, ∀ c : P × P,
      dist c (p.2, p.2) < δ → good (p.1, c) := by
    obtain ⟨δ, hδ, hthick⟩ := (hK.image (f := fun p ↦ ((p.1, (p.2, p.2)) : E × (P × P)))
      (by fun_prop)).exists_thickening_subset_open (t := interior {q | good q}) isOpen_interior
      (by rintro _ ⟨p, hp, rfl⟩; exact mem_interior_iff_mem_nhds.2 (hgood p hp))
    refine ⟨δ, hδ, fun p hp c hc ↦ interior_subset (s := {q | good q}) (hthick
      (Metric.mem_thickening_iff.2 ⟨_, ⟨p, hp, rfl⟩, ?_⟩))⟩
    simpa [Prod.dist_eq] using hc
  refine ⟨δ, hδ, fun a b hab ι hι ↦ ?_⟩
  obtain ⟨hιs, hιi, hιd, hιr, hι₀⟩ := hι
  have hgoodA : ∀ e, (e, a) ∈ K → good (e, (a, b)) := fun e he ↦ hthick _ he _ (by
    simp [Prod.dist_eq, dist_comm b a, hab])
  have hgoodB : ∀ e, (e, b) ∈ K → good (e, (a, b)) := fun e he ↦ hthick _ he _ (by
    simp [Prod.dist_eq, hab])
  -- the blend at the two parameters
  let D : Set E := {e | (e, (a, b)) ∈ Θ.source}
  let D' : Set E := {e | (e, (a, b)) ∈ Θ.target}
  let θ : E → E := fun e ↦ (Θ (e, (a, b))).1
  let θ' : E → E := fun e ↦ (Θ.symm (e, (a, b))).1
  have hD : IsOpen D := Θ.open_source.preimage (by fun_prop)
  have hD' : IsOpen D' := Θ.open_target.preimage (by fun_prop)
  have hθD' : ∀ e ∈ D, θ e ∈ D' := fun e he ↦ Θ.map_source he
  have hleft : ∀ e ∈ D, θ' (θ e) = e := fun e he ↦ congrArg Prod.fst (Θ.left_inv he)
  have hθs : ContDiffOn ℝ ∞ θ D := fun e he ↦ (hΘs.1 (e, (a, b)) he).contDiffWithinAt
  have hθ's : ContDiffOn ℝ ∞ θ' D' := fun e he ↦ (hΘs'.1 (e, (a, b)) he).contDiffWithinAt
  have hθτ : ∀ e ∈ D, τ (θ e) = τ e := fun e he ↦ by
    obtain ⟨h₁, h₂⟩ := hdom' _ he
    show τ (Θ (e, (a, b))).1 = τ e
    rw [happly]
    simp [(hr.2.2.1 _ h₁).2, (hr.2.2.1 _ h₂).2]
  have hXD : ∀ e ∈ X a, τ e ∈ B' → e ∈ D := fun e he ht ↦ (hgoodA e ⟨he, ht⟩).1
  have hθX : ∀ e ∈ X a, τ e ∈ B' → θ e ∈ X b := fun e he ht ↦ by
    have hd := hXD e he ht
    have ht' := hθτ e hd
    refine (hX (θ e) b (ht'.symm ▸ ht)).2 ⟨?_, ht'.symm ▸ ((hX e a ht).1 he).2⟩
    exact himage ⟨(e, (a, b)), ⟨((hX e a ht).1 he).1, hd⟩, rfl⟩
  have hfix : ∀ e ∈ X a, e ∈ X b → τ e ∈ B' → θ e = e := fun e he he' ht ↦ by
    have hd := hXD e he ht
    show (Θ (e, (a, b))).1 = e
    rw [hval _ hd ((hX e a ht).1 he).1]
    exact hr.2.2.2 _ (hKU (a := (e, b)) ⟨he', ht⟩) ((hX e b ht).1 he').1
  classical
  let ι' : W → E := fun w ↦ if τ (ι w) ∈ interior B' then θ (ι w) else ι w
  have hιX : ∀ w, ι w ∈ X a := fun w ↦ hιr ▸ mem_range_self w
  have hτι : Continuous fun w ↦ τ (ι w) := τ.continuous.comp hιs.continuous
  have hmem : ∀ {w}, τ (ι w) ∈ interior B' → τ (ι w) ∈ B' := fun h ↦ interior_subset h
  have hout : ∀ w, τ (ι w) ∉ B → ι' w = ι w := fun w hw ↦ by
    by_cases h : τ (ι w) ∈ interior B'
    · simp only [ι', h, if_true]
      exact hfix _ (hιX w) (hconst _ a b hw (hιX w)) (hmem h)
    · simp [ι', h]
  have hloc : ∀ w, (τ (ι w) ∈ interior B' ∧ ι' =ᶠ[𝓝 w] θ ∘ ι) ∨ ι' =ᶠ[𝓝 w] ι := fun w ↦ by
    by_cases h : τ (ι w) ∈ interior B'
    · refine Or.inl ⟨h, ?_⟩
      filter_upwards [(isOpen_interior.preimage hτι).mem_nhds h] with z hz
      exact if_pos hz
    · refine Or.inr ?_
      filter_upwards [(hB.isOpen_compl.preimage hτι).mem_nhds fun hw ↦ h (hBB' hw)] with z hz
      exact hout z hz
  have hτι' : ∀ w, τ (ι' w) = τ (ι w) := fun w ↦ by
    by_cases h : τ (ι w) ∈ interior B'
    · simp only [ι', h, if_true]
      exact hθτ _ (hXD _ (hιX w) (hmem h))
    · simp [ι', h]
  refine ⟨ι', fun w ↦ ?_, fun z w hzw ↦ ?_, fun w ↦ ?_, ?_, fun w hw ↦ ?_⟩
  · rcases hloc w with ⟨h, he⟩ | he
    · exact (((hθs.contDiffAt (hD.mem_nhds (hXD _ (hιX w) (hmem h)))).contMDiffAt.comp w
        (hιs w))).congr_of_eventuallyEq he
    · exact (hιs w).congr_of_eventuallyEq he
  · have ht : τ (ι z) = τ (ι w) := by rw [← hτι' z, ← hτι' w, hzw]
    by_cases h : τ (ι z) ∈ interior B'
    · have h' : τ (ι w) ∈ interior B' := ht ▸ h
      simp only [ι', h, h', if_true] at hzw
      refine hιi ?_
      rw [← hleft _ (hXD _ (hιX z) (hmem h)), hzw, hleft _ (hXD _ (hιX w) (hmem h'))]
    · have h' : τ (ι w) ∉ interior B' := ht ▸ h
      simp only [ι', h, h', if_false] at hzw
      exact hιi hzw
  · rcases hloc w with ⟨h, he⟩ | he
    · have hd := hXD _ (hιX w) (hmem h)
      have hθd : HasFDerivAt θ (fderiv ℝ θ (ι w)) (ι w) :=
        ((hθs.contDiffAt (hD.mem_nhds hd)).differentiableAt (by simp)).hasFDerivAt
      have hθ'd : HasFDerivAt θ' (fderiv ℝ θ' (θ (ι w))) (θ (ι w)) :=
        ((hθ's.contDiffAt (hD'.mem_nhds (hθD' _ hd))).differentiableAt (by simp)).hasFDerivAt
      have hcomp : (fderiv ℝ θ' (θ (ι w))).comp (fderiv ℝ θ (ι w)) = ContinuousLinearMap.id ℝ E :=
        (hθ'd.comp _ hθd).unique ((hasFDerivAt_id _).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (hD.mem_nhds hd) hleft))
      rw [he.mfderiv_eq, (hθd.hasMFDerivAt.comp w
        ((hιs w).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv]
      refine (LeftInverse.injective (g := fderiv ℝ θ' (θ (ι w))) fun v ↦ ?_).comp (hιd w)
      exact DFunLike.congr_fun hcomp v
    · rw [he.mfderiv_eq]
      exact hιd w
  · refine subset_antisymm ?_ fun y hy ↦ ?_
    · rintro _ ⟨w, rfl⟩
      by_cases h : τ (ι w) ∈ interior B'
      · simp only [ι', h, if_true]
        exact hθX _ (hιX w) (hmem h)
      · simp only [ι', h, if_false]
        exact hconst _ a b (fun hw ↦ h (hBB' hw)) (hιX w)
    · by_cases h : τ y ∈ interior B'
      · obtain ⟨hyS, hyA⟩ := (hX y b (interior_subset h)).1 hy
        obtain ⟨⟨e, c⟩, ⟨heS, hesrc⟩, he⟩ := (hgoodB y ⟨hy, interior_subset h⟩).2 hyS
        obtain rfl : c = (a, b) := by simpa [happly] using congrArg Prod.snd he
        have hθe : θ e = y := congrArg Prod.fst he
        have hte : τ e = τ y := by rw [← hθτ e hesrc, hθe]
        obtain ⟨w, hw⟩ : e ∈ range ι :=
          hιr ▸ (hX e a (hte ▸ interior_subset h)).2 ⟨heS, hte ▸ hyA⟩
        exact ⟨w, by simp only [ι', hw, hte, h, if_true, hθe]⟩
      · have hyB : τ y ∉ B := fun hw ↦ h (hBB' hw)
        obtain ⟨w, hw⟩ : y ∈ range ι := hιr ▸ hconst _ b a hyB hy
        exact ⟨w, by rw [hout w (hw ▸ hyB), hw]⟩
  · have hw₀ := hι₀ w hw
    by_cases h : τ (ι w) ∈ interior B'
    · simp only [ι', h, if_true]
      rw [hfix _ (hιX w) (hw₀.symm ▸ hw b) (hmem h), hw₀]
    · simp only [ι', h, if_false]
      exact hw₀

/-- An embedding onto one member is carried onto every member over a connected space of
parameters. -/
theorem IsFibrewiseSubmanifold.exists_carried [PreconnectedSpace P]
    (hS : IsFibrewiseSubmanifold n S) (hB : IsClosed B) (hBB' : B ⊆ interior B')
    (hX : ∀ e a, τ e ∈ B' → (e ∈ X a ↔ (e, a) ∈ S ∧ τ e ∈ A))
    (hconst : ∀ e a b, τ e ∉ B → e ∈ X a → e ∈ X b)
    (hK : IsCompact {q : E × P | q.1 ∈ X q.2 ∧ τ q.1 ∈ B'})
    (hτ : ∀ p ∈ S, ∃ v ∈ Submodule.span ℝ (tangentConeAt ℝ {e | (e, p.2) ∈ S} p.1), τ v ≠ 0)
    {a : P} (hι : IsCarried I X ι₀ a ι₀) (b : P) : ∃ ι, IsCarried I X ι₀ b ι := by
  obtain ⟨δ, hδ, h⟩ := hS.exists_pos_carried (I := I) (ι₀ := ι₀) hB hBB' hX hconst hK hτ
  refine (@PreconnectedSpace.induction₂ _ _ _
    (fun a b ↦ (∃ ι, IsCarried I X ι₀ a ι) ↔ ∃ ι, IsCarried I X ι₀ b ι)
    ⟨fun _ _ ↦ Iff.symm⟩ (fun x ↦ ?_) ⟨fun _ _ _ ↦ Iff.trans⟩ a b).1 ⟨ι₀, hι⟩
  filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
  exact ⟨fun ⟨ι, hx⟩ ↦ h x y (by rwa [dist_comm]) ι hx, fun ⟨ι, hy'⟩ ↦ h y x hy ι hy'⟩

end Canon.Bordism
