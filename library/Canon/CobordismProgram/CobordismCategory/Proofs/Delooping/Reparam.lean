import Canon.CobordismProgram.Submanifolds.Proofs.Confined
import Canon.CobordismProgram.Submanifolds.Proofs.Pullback
import Canon.Other.Proofs.Lemmas.HigherCategory.Manifold.SmoothAlongFibres

/-!
# Reparametrising one confined coordinate

Let `ρ` be a smooth function on an open set `V` of `ℝ × ℝ` with positive derivative in the first
variable, such that the part where `|ρ| ≤ C` is closed in the plane and lies over bounded first
variables, locally in the second.  Pulling back confined families along `e ↦ e` with the
coordinate `i` replaced by `ρ (e i, τ)` gives confined families, with `τ` any continuous function
of the parameter.  Translations and squashings of a line into a half line are of this form.

## Main definitions

* `CobordismProgram.Delooping.IsHeightChange`: such functions.
* `CobordismProgram.Delooping.reparam`: the pulled back members.

## Main results

* `CobordismProgram.Delooping.isMember_reparam`: reparametrised families are confined families.
-/

open Set Filter Canon.Bordism CobordismProgram.Submanifolds
open scoped Topology ContDiff

noncomputable section

namespace CobordismProgram.Delooping

/-- A family of changes of a height: smooth with positive derivative on an open set, with bounded
heights coming from a closed set lying over locally bounded heights. -/
structure IsHeightChange (V : Set (ℝ × ℝ)) (ρ : ℝ × ℝ → ℝ) : Prop where
  isOpen : IsOpen V
  contDiffOn : ContDiffOn ℝ ∞ ρ V
  deriv_pos : ∀ q ∈ V, 0 < deriv (fun y => ρ (y, q.2)) q.1
  isClosed : ∀ C : ℝ, IsClosed {q | q ∈ V ∧ |ρ q| ≤ C}
  bounded : ∀ C t₀ : ℝ, ∃ c, ∀ᶠ t in 𝓝 t₀, ∀ y, (y, t) ∈ V → |ρ (y, t)| ≤ C → |y| ≤ c

variable {N : ℕ} {D : FieldKind (EuclideanSpace ℝ (Fin N))} (i : Fin N) (V : Set (ℝ × ℝ))
  (ρ : ℝ × ℝ → ℝ)

/-- The map of the ambient space which changes the coordinate `i`. -/
def changeCoord (t : ℝ) (e : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  e + (ρ (e i, t) - e i) • EuclideanSpace.single i (1 : ℝ)

/-- The changed coordinate. -/
theorem changeCoord_self (t : ℝ) (e : EuclideanSpace ℝ (Fin N)) :
    changeCoord i ρ t e i = ρ (e i, t) := by
  simp [changeCoord]

/-- A change of one coordinate keeps the others. -/
theorem changeCoord_of_ne {j : Fin N} (h : j ≠ i) (t : ℝ) (e : EuclideanSpace ℝ (Fin N)) :
    changeCoord i ρ t e j = e j := by
  simp [changeCoord, h]

/-- The member reparametrised at time `t`. -/
def reparam (t : ℝ) : Member D → Member D :=
  pullMember {e | (e i, t) ∈ V} (changeCoord i ρ t)

variable {i V ρ}

/-- The points of a reparametrised member. -/
theorem mem_carrier_reparam {t : ℝ} {μ : Member D} {e : EuclideanSpace ℝ (Fin N)} :
    e ∈ carrier (reparam i V ρ t μ) ↔ (e i, t) ∈ V ∧ changeCoord i ρ t e ∈ carrier μ := by
  rw [reparam, carrier_pullMember]
  rfl

/-- Changing a higher coordinate keeps windows. -/
theorem inWindow_changeCoord {k : ℕ} (hk : k ≤ (i : ℕ)) {R t : ℝ}
    {e : EuclideanSpace ℝ (Fin N)} (he : InWindow k R e) :
    InWindow k R (changeCoord i ρ t e) := fun j hj => by
  rw [changeCoord_of_ne i ρ (fun h => (hk.trans_eq (congrArg Fin.val h).symm).not_gt hj)]
  exact he j hj

variable {P P' : Type} [TopologicalSpace P] [TopologicalSpace P'] {d k : ℕ}
  {v : P → Member D} {f : P' → P} {τ : P' → ℝ}

/-- Reparametrised confined families are confined families. -/
theorem isMember_reparam (h : IsHeightChange V ρ) (hk : k ≤ (i : ℕ))
    (hv : (confinedClass D d k).IsMember v) (hf : Continuous f) (hτ : Continuous τ) :
    (confinedClass D d k).IsMember fun s => reparam i V ρ (τ s) (v (f s)) := by
  let G : (EuclideanSpace ℝ (Fin N)) × ℝ → (EuclideanSpace ℝ (Fin N)) := fun q =>
      changeCoord i ρ q.2 q.1
  let p : (EuclideanSpace ℝ (Fin N)) × ℝ → ℝ × ℝ := fun q => (q.1 i, q.2)
  have hp : ContDiff ℝ ∞ p :=
    (((EuclideanSpace.proj i : (EuclideanSpace ℝ (Fin N)) →L[ℝ] ℝ).contDiff).comp
      contDiff_fst).prodMk contDiff_snd
  have hG : IsSmoothAlongFibres G (p ⁻¹' V) := by
    refine IsSmoothAlongFibres.of_contDiffOn_prod (h.isOpen.preimage hp.continuous) ?_
    exact contDiffOn_fst.add (((h.contDiffOn.comp hp.contDiffOn fun q hq => hq).sub
      (contDiff_fst.comp hp).contDiffOn).smul contDiffOn_const)
  let g : (EuclideanSpace ℝ (Fin N)) × P' → (EuclideanSpace ℝ (Fin N)) := fun q => G (q.1, τ q.2)
  let W : Set ((EuclideanSpace ℝ (Fin N)) × P') := {q | (q.1 i, τ q.2) ∈ V}
  have hWopen : IsOpen W := h.isOpen.preimage
    (((PiLp.continuous_apply 2 _ i).comp continuous_fst).prodMk (hτ.comp continuous_snd))
  have hg : IsSmoothAlongFibres g W := hG.pullback hτ
  have hbij : ∀ q ∈ W, Function.Bijective (fibreDeriv g q) := fun q hq => by
    set y := q.1 i
    set t := τ q.2
    have hd : DifferentiableAt ℝ (fun y => ρ (y, t)) y :=
      ((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hq)).differentiableAt (by simp)).comp y
        (by fun_prop)
    let a := deriv (fun y => ρ (y, t)) y
    have hD : HasFDerivAt (fun e : (EuclideanSpace ℝ (Fin N)) => changeCoord i ρ t e)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) +
          ((a • (EuclideanSpace.proj i : (EuclideanSpace ℝ (Fin N)) →L[ℝ] ℝ)) -
            EuclideanSpace.proj i).smulRight
            (EuclideanSpace.single i (1 : ℝ))) q.1 := by
      refine (hasFDerivAt_id q.1).add (HasFDerivAt.smul_const ?_ _)
      exact (hd.hasDerivAt.comp_hasFDerivAt q.1
        (EuclideanSpace.proj i : (EuclideanSpace ℝ (Fin N)) →L[ℝ] ℝ).hasFDerivAt).sub
          (EuclideanSpace.proj i : (EuclideanSpace ℝ (Fin N)) →L[ℝ] ℝ).hasFDerivAt
    rw [show fibreDeriv g q = _ from hD.fderiv]
    have happ : ∀ z : (EuclideanSpace ℝ (Fin N)), (ContinuousLinearMap.id ℝ
        (EuclideanSpace ℝ (Fin N)) +
        ((a • (EuclideanSpace.proj i : (EuclideanSpace ℝ (Fin N)) →L[ℝ] ℝ)) -
          EuclideanSpace.proj i).smulRight
          (EuclideanSpace.single i (1 : ℝ))) z =
        z + (a * z i - z i) • EuclideanSpace.single i (1 : ℝ) := fun _ => rfl
    refine ⟨fun v w hvw => ?_, fun z =>
      ⟨z + ((z i / a) - z i) • EuclideanSpace.single i (1 : ℝ), ?_⟩⟩
    · rw [happ, happ] at hvw
      have hi : a * v i = a * w i := by
        simpa using congrArg (fun z : EuclideanSpace ℝ (Fin N) => z i) hvw
      have hvwi : v i = w i := mul_left_cancel₀ (h.deriv_pos (y, t) hq).ne' hi
      rw [hvwi] at hvw
      exact add_right_cancel hvw
    · have ha : a ≠ 0 := (h.deriv_pos (y, t) hq).ne'
      rw [happ]
      ext j
      by_cases hj : j = i
      · subst hj
        simp [mul_div_cancel₀ _ ha]
      · simp [hj]
  let v' : P' → Member D := fun s => reparam i V ρ (τ s) (v (f s))
  have hconf : ∀ (s₀ : P') (R : ℝ), ∃ C, ∀ᶠ s in 𝓝 s₀, ∀ e : (EuclideanSpace ℝ (Fin N)),
      (e i, τ s) ∈ V →
      changeCoord i ρ (τ s) e ∈ carrier (v (f s)) → InWindow k R e →
        |ρ (e i, τ s)| ≤ C ∧ ∀ j : Fin N, k ≤ j → j ≠ i → |e j| ≤ C := fun s₀ R => by
    obtain ⟨C, hC⟩ := hv.2 (f s₀) R
    refine ⟨C, (hf.continuousAt.eventually hC).mono fun s hs e _ he hR => ?_⟩
    have := hs _ he (inWindow_changeCoord hk hR)
    refine ⟨changeCoord_self i ρ (τ s) e ▸ this i hk, fun j hj hji => ?_⟩
    exact changeCoord_of_ne i ρ hji (τ s) e ▸ this j hj
  refine ⟨IsFamily.of_isFamilyOn (fun _ => subset_univ _) fun e _ s => ?_, fun s₀ R => ?_⟩
  · by_cases he : (e i, τ s) ∈ V
    · exact ⟨W, hWopen, he, (hv.1.isFamilyOn (W := univ) isOpen_univ (by simp)).pullback
        isOpen_univ hWopen hf hg hbij (fun _ _ => trivial) fun q hq =>
          pullMember_of_mem (g := g) hq⟩
    -- near a point over the ends of `V` there is no member
    · obtain ⟨C, hC⟩ := hconf s (‖e‖ + 1)
      let O : Set (EuclideanSpace ℝ (Fin N) × P') := {q | ‖q.1‖ < ‖e‖ + 1} ∩
        (fun q => (q.1 i, τ q.2)) ⁻¹' {z | z ∈ V ∧ |ρ z| ≤ C}ᶜ
      have hO : IsOpen O := (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
        ((h.isClosed C).isOpen_compl.preimage
          (((PiLp.continuous_apply 2 _ i).comp continuous_fst).prodMk (hτ.comp continuous_snd)))
      obtain ⟨U, hUC, hU, hsU⟩ := eventually_nhds_iff.1 hC
      have heO : (e, s) ∈ O ∩ Prod.snd ⁻¹' U := ⟨⟨lt_add_one ‖e‖, fun hm => he hm.1⟩, hsU⟩
      refine ⟨O ∩ Prod.snd ⁻¹' U, hO.inter (hU.preimage continuous_snd), heO,
        ((IsFamily.empty (P := P') (U := univ)).isFamilyOn (W := univ) isOpen_univ
          (by simp)).congr (hO.inter (hU.preimage continuous_snd)) (subset_univ _) fun q hq => ?_⟩
      refine eq_none_of_notMem fun hq' => ?_
      obtain ⟨hqV, hqc⟩ := mem_carrier_reparam.1 hq'
      refine hq.1.2 ⟨hqV, (hUC q.2 hq.2 q.1 hqV hqc fun j _ => ?_).1⟩
      exact (PiLp.norm_apply_le q.1 j).trans hq.1.1.le
  · obtain ⟨C, hC⟩ := hconf s₀ R
    obtain ⟨c, hc⟩ := h.bounded C (τ s₀)
    refine ⟨max C c, ((hτ.continuousAt.eventually hc).and hC).mono fun s hs e he hR j hj => ?_⟩
    obtain ⟨heV, hec⟩ := mem_carrier_reparam.1 he
    obtain ⟨hρ, hrest⟩ := hs.2 e heV hec hR
    by_cases hji : j = i
    · exact hji ▸ (hs.1 _ heV hρ).trans (le_max_right _ _)
    · exact (hrest j hj hji).trans (le_max_left _ _)

/-- Reparametrising by the height itself does nothing. -/
theorem reparam_of_eq_id {t : ℝ} {μ : Member D} (hV : ∀ y, (y, t) ∈ V)
    (hρ : ∀ y, ρ (y, t) = y) : reparam i V ρ t μ = μ := by
  have hg : changeCoord i ρ t = (id : EuclideanSpace ℝ (Fin N) → _) :=
    funext fun e => by simp [changeCoord, hρ]
  funext e
  simp only [reparam, pullMember, show e ∈ {e : EuclideanSpace ℝ (Fin N) | (e i, t) ∈ V} from hV _,
    if_true, hg, fderiv_id, ContinuousLinearMap.inverse_id, id_eq]
  cases μ e with
  | none => rfl
  | some y => simp [D.map_id]

end CobordismProgram.Delooping
