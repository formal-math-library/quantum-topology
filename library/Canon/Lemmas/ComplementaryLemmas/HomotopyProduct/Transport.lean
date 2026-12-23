import Canon.Lemmas.HomotopyGroup.BasepointChange
import Mathlib.Topology.Homotopy.HSpaces

/-!
# Moving the base point of a sphere in an H-space

Moving an `n`-sphere along a path depends only on the homotopy class of the path
(`transport_congr`).  In an H-space, such as a loop space, moving an `n`-sphere along
a loop at the unit does not change its class (`transport_eq_self`).
-/

open scoped Topology unitInterval Topology.Homotopy
open DeltaGeneratedQuillen

noncomputable section

namespace ComplementaryLemmas.HomotopyProduct

universe u

variable {X : Type u} [TopologicalSpace X] {n : ℕ}

/-- Moving a sphere along a path depends only on the homotopy class of the path. -/
theorem transport_congr {x₀ x₁ : X} {γ γ' : Path x₀ x₁} (h : γ.Homotopic γ') (a : π_ n X x₁) :
    transport γ n a = transport γ' n a := by
  obtain ⟨K⟩ := h
  refine Quotient.inductionOn a fun p => ?_
  let G : C(I × ℝ, X) := ⟨fun q => K (q.1, projI (2 - 2 * q.2)), K.continuous.comp
    (continuous_fst.prodMk (continuous_projI.comp
      (continuous_const.sub (continuous_const.mul continuous_snd))))⟩
  have hhalf (t : I) : 0 < half t := one_half_pos
  have hG : ∀ t c, c ∈ Cube.boundary (Fin n) →
      (p.1.comp ContinuousMap.snd) (t, c) = G (t, half t) := fun t c hc => by
    refine (p.2 c hc).trans ?_
    change x₁ = K (t, projI (2 - 2 * (1 / 2)))
    rw [show (2 : ℝ) - 2 * (1 / 2) = 1 by norm_num, projI_of_one_le le_rfl]
    exact (K.target t).symm
  have hb : ∀ t, ∀ c ∈ Cube.boundary (Fin n), collar half hhalf _ G hG (t, c) = x₀ :=
    fun t c hc => by
      rw [collar_boundary (fun _ => one_half_lt_one.le) t hc]
      change K (t, projI (2 - 2 * 1)) = x₀
      rw [show (2 : ℝ) - 2 * 1 = 0 by norm_num, projI_zero]
      exact K.source t
  exact Quotient.sound ⟨homotopyRelOf (collar half hhalf _ G hG)
    (fun c => ite_congr rfl (fun _ => rfl) fun _ => K.apply_zero _)
    (fun c => ite_congr rfl (fun _ => rfl) fun _ => K.apply_one _)
    fun t c hc => (hb t c hc).trans ((transportLoop γ p).2 c hc).symm⟩

variable [HSpace X]

/-- In an H-space, moving a sphere along a loop at the unit does not change its class. -/
theorem transport_eq_self (L : Path (HSpace.e : X) HSpace.e) (a : π_ n X HSpace.e) :
    transport L n a = a := by
  refine Quotient.inductionOn a fun p => ?_
  let q : Ω^ (Fin n) X HSpace.e := ⟨⟨fun c => HSpace.hmul (HSpace.e, p c), by fun_prop⟩,
    fun c hc => (congrArg (fun x => HSpace.hmul (HSpace.e, x)) (p.2 c hc)).trans HSpace.hmul_e_e⟩
  let L' : Path (HSpace.e : X) HSpace.e :=
    { toFun := fun τ => HSpace.hmul (L τ, HSpace.e)
      continuous_toFun := by fun_prop
      source' := by rw [L.source]; exact HSpace.hmul_e_e
      target' := by rw [L.target]; exact HSpace.hmul_e_e }
  have hq : (Quotient.mk' q : π_ n X HSpace.e) = Quotient.mk' p :=
    Quotient.sound ⟨homotopyRelOf ((HSpace.eHmul (X := X)).toContinuousMap.comp
      ((ContinuousMap.id I).prodMap p.1)) (fun c => HSpace.eHmul.apply_zero _)
      (fun c => HSpace.eHmul.apply_one _) fun t c hc =>
        HSpace.eHmul.eq_fst t (show p.1 c ∈ {HSpace.e} from p.2 c hc)⟩
  have hL : L'.Homotopic L :=
    ⟨⟨⟨(HSpace.hmulE (X := X)).toContinuousMap.comp
        ((ContinuousMap.id I).prodMap L.toContinuousMap),
      fun τ => HSpace.hmulE.apply_zero _, fun τ => HSpace.hmulE.apply_one _⟩, fun t τ hτ => ?_⟩⟩
  · have h : AlongPath L' q q :=
      ⟨⟨fun r => HSpace.hmul (L r.1, p r.2), by fun_prop⟩,
        fun c => congrArg (fun x => HSpace.hmul (x, p c)) L.source,
        fun c => congrArg (fun x => HSpace.hmul (x, p c)) L.target,
        fun t c hc => congrArg (fun x => HSpace.hmul (L t, x)) (p.2 c hc)⟩
    exact (congrArg (transport L n) hq.symm).trans ((transport_congr hL _).symm.trans
      ((transport_eq_of_alongPath h).trans hq))
  · rcases hτ with rfl | rfl
    exacts [HSpace.hmulE.eq_fst t L.source, HSpace.hmulE.eq_fst t L.target]

end ComplementaryLemmas.HomotopyProduct
