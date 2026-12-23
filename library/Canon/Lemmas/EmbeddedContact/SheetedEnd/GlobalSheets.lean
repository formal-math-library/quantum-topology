/-
Global sheets of a function with several values over a set without singular points.
-/
import Canon.Lemmas.EmbeddedContact.SheetedEnd.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-!
# Global sheets

Over a convex set where its values are different, a holomorphic curve near a closed orbit is the
union of the graphs of functions.

## Main results

* `EmbeddedContact.Ends.exists_continuous_sheets`: continuous sheets over simply connected spaces.
* `EmbeddedContact.Ends.IsSheetedOn.exists_sheets_of_convex`: smooth sheets over convex sets.
-/

open Filter Topology Function Set
open scoped ContDiff

noncomputable section

namespace EmbeddedContact.Ends

variable {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {S : Set ℝ} {n : ℕ} {y : ℝ × ℝ → Fin n → ℂ}
  {y' : ℝ × ℝ → Fin n → ℝ × ℝ →L[ℝ] ℂ}

/-- **Continuous sheets** over a simply connected space for a function with several values that has
such sheets near each point. -/
theorem exists_continuous_sheets {X Y : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] [TopologicalSpace Y] [T2Space Y] {y : X → Fin n → Y}
    (hy : ∀ x, Injective (y x)) (h : ∀ x, ∃ V ∈ 𝓝 x, ∃ f : Fin n → X → Y,
      (∀ i, ContinuousOn (f i) V) ∧ ∀ x' ∈ V, ∃ σ : Equiv.Perm (Fin n), ∀ i, y x' (σ i) = f i x') :
    ∃ f : Fin n → X → Y, (∀ i, Continuous (f i)) ∧
      ∀ x, ∃ σ : Equiv.Perm (Fin n), ∀ i, y x (σ i) = f i x := by
  let p : {e : X × Y // ∃ i, y e.1 i = e.2} → X := fun e => e.1.1
  have hp : Continuous p := by fun_prop
  have cov : IsCoveringMap p := by
    intro x
    obtain ⟨V, hV, f, hf, hσ⟩ := h x
    obtain ⟨W, hWV, hW, hx⟩ := mem_nhds_iff.1 hV
    choose! σ hσ using hσ
    have hi (e : p ⁻¹' W) (i : Fin n) :
        (σ (p e)).symm e.1.2.choose = i ↔ f i (p e) = e.1.1.2 := by
      have h1 : y (p e) e.1.2.choose = e.1.1.2 := e.1.2.choose_spec
      rw [Equiv.symm_apply_eq, ← (hy (p e)).eq_iff, h1, hσ _ (hWV e.2), eq_comm]
    refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Fin n)
      ⟨inferInstance, W, hx, hW, hW.preimage hp,
      { toFun e := (⟨p e, e.2⟩, (σ (p e)).symm e.1.2.choose)
        invFun q := ⟨⟨(q.1, f q.2 q.1), σ q.1 q.2, hσ _ (hWV q.1.2) _⟩, q.1.2⟩
        left_inv e := Subtype.ext <| Subtype.ext <| Prod.ext rfl ((hi e _).1 rfl)
        right_inv q := Prod.ext rfl ((hi _ _).2 rfl)
        continuous_toFun := ?_
        continuous_invFun := ?_ }, fun _ => rfl⟩
    · refine .prodMk (by fun_prop) (continuous_iff_isClosed.2 fun s _ => ?_)
      have : (fun e : p ⁻¹' W => (σ (p e)).symm e.1.2.choose) ⁻¹' s =
          ⋃ i ∈ s, {e : p ⁻¹' W | f i (p e) = e.1.1.2} := by
        ext e
        simp [← hi]
      rw [this]
      refine s.toFinite.isClosed_biUnion fun i _ => isClosed_eq ?_ (by fun_prop)
      exact ((hf i).mono hWV).comp_continuous (by fun_prop) fun e => e.2
    · refine continuous_prod_of_discrete_right.2 fun i => ?_
      have := continuousOn_iff_continuous_domRestrict.1 ((hf i).mono hWV)
      exact .subtype_mk (.subtype_mk (.prodMk (by fun_prop) this) _) _
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  choose F hF _ using fun i =>
    cov.existsUnique_continuousMap_lifts (.id X) x₀ ⟨(x₀, y x₀ i), i, rfl⟩ rfl
  have hFp (i : Fin n) (x : X) : p (F i x) = x := congr_fun (hF i).2 x
  have hr (x : X) (i : Fin n) : ∃ j, y x j = (F i x).1.2 := by
    obtain ⟨j, hj⟩ := (F i x).2
    exact ⟨j, by rw [← hj]; exact congr_fun (congr_arg y (hFp i x).symm) j⟩
  choose σ hσ using hr
  have hinj (x : X) : Injective (σ x) := by
    intro i j hij
    have : F i x = F j x := by
      refine Subtype.ext (Prod.ext ((hFp i x).trans (hFp j x).symm) ?_)
      rw [← hσ, ← hσ, hij]
    have := congr_fun (cov.eq_of_comp_eq (F i).continuous (F j).continuous
      ((hF i).2.trans (hF j).2.symm) x this) x₀
    rw [(hF i).1, (hF j).1] at this
    exact hy x₀ (congr_arg (·.1.2) this)
  exact ⟨fun i x => (F i x).1.2, fun i => by fun_prop,
    fun x => ⟨.ofBijective _ (Finite.injective_iff_bijective.1 (hinj x)), hσ x⟩⟩

/-- **Global sheets** over a convex set without singular points. -/
theorem IsSheetedOn.exists_sheets_of_convex (h : IsSheetedOn K S y y') {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hc : Convex ℝ U) (hi : ∀ x ∈ U, x.1 ∈ S ∧ Injective (y x)) :
    ∃ f : Fin n → ℝ × ℝ → ℂ, (∀ i, ContDiffOn ℝ ∞ (f i) U) ∧ ∀ x ∈ U, ∃ σ : Equiv.Perm (Fin n),
      ∀ i, y x (σ i) = f i x ∧ y' x (σ i) = fderiv ℝ (f i) x := by
  obtain rfl | ⟨x₀, hx₀⟩ := U.eq_empty_or_nonempty
  · exact ⟨fun _ _ => 0, by simp⟩
  have := hc.contractibleSpace ⟨x₀, hx₀⟩
  have := hU.locallyPathConnectedSpace
  choose! g hg hg' using fun x hx => h.exists_sheets x (hi x hx).1 (hi x hx).2
  obtain ⟨F, hF, hσ⟩ := exists_continuous_sheets (y := fun x : U => y x) (fun x => (hi x x.2).2)
    fun x => by
      have hc : ∀ᶠ x' in 𝓝 x.1, ∀ i, ContinuousAt (g x i) x' :=
        eventually_all.2 fun i => (((hg x x.2 i).of_le (m := 1) (by simp)).eventually
          (by simp)).mono fun _ h => h.continuousAt
      refine ⟨_, continuous_subtype_val.continuousAt (hc.and (hg' x x.2)), fun i x' => g x i x',
        fun i x' hx' => ?_, fun x' hx' => ?_⟩
      · exact ((hx'.1 i).comp continuousAt_subtype_val).continuousWithinAt
      · exact hx'.2.imp fun σ hσ i => (hσ i).1
  let f (i : Fin n) : ℝ × ℝ → ℂ := extend Subtype.val (F i) 0
  have hfF (i : Fin n) (x : U) : f i x = F i x := Subtype.val_injective.extend_apply ..
  have key (x : ℝ × ℝ) (hx : x ∈ U) (i : Fin n) : ∃ j, f i =ᶠ[𝓝 x] g x j := by
    obtain ⟨σ, hσx⟩ := hσ ⟨x, hx⟩
    obtain ⟨τ, hτ⟩ := (hg' x hx).self_of_nhds
    have hfc : ContinuousAt (f i) x := by
      rw [← hU.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨x, hx⟩)]
      exact (hF i).continuousAt.congr (.of_forall fun x => (hfF i x).symm)
    have h1 : f i x = g x (τ.symm (σ i)) x := by
      rw [hfF i ⟨x, hx⟩, ← hσx, ← (hτ _).1, τ.apply_symm_apply]
    have hne : ∀ᶠ x' in 𝓝 x, ∀ j, j ≠ τ.symm (σ i) → f i x' ≠ g x j x' := by
      refine eventually_all.2 fun j => eventually_imp_distrib_left.2 fun hj => ?_
      refine (hfc.ne_iff_eventually_ne (hg x hx j).continuousAt).1 fun h2 => hj ?_
      exact τ.injective ((hi x hx).2 (by rw [(hτ j).1, (hτ _).1, ← h1, h2]))
    refine ⟨τ.symm (σ i), ?_⟩
    filter_upwards [hne, hg' x hx, hU.mem_nhds hx] with x' h2 ⟨ρ, hρ⟩ hx'
    obtain ⟨σ', hσ'⟩ := hσ ⟨x', hx'⟩
    have h3 : f i x' = g x (ρ.symm (σ' i)) x' := by
      rw [hfF i ⟨x', hx'⟩, ← hσ', ← (hρ _).1, ρ.apply_symm_apply]
    rwa [not_imp_not.1 (h2 _) h3] at h3
  refine ⟨f, fun i x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨j, hj⟩ := key x hx i
    exact ((hg x hx j).congr_of_eventuallyEq hj).contDiffWithinAt
  · obtain ⟨σ, hσ⟩ := hσ ⟨x, hx⟩
    obtain ⟨τ, hτ⟩ := (hg' x hx).self_of_nhds
    refine ⟨σ, fun i => ?_⟩
    obtain ⟨j, hj⟩ := key x hx i
    have h1 : y x (σ i) = f i x := (hσ i).trans (hfF i ⟨x, hx⟩).symm
    refine ⟨h1, ?_⟩
    have : σ i = τ j := (hi x hx).2 (by rw [h1, (hτ j).1, hj.eq_of_nhds])
    rw [this, (hτ j).2, hj.fderiv_eq]

end EmbeddedContact.Ends
