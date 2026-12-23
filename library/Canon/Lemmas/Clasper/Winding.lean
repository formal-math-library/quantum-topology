/-
Closed curves that wind equally often with respect to a map to the circle, and the lifts of a
map to the circle along the paths of a simply connected set.
-/
import Canon.Lemmas.Clasper.TreeCount
import Canon.Lemmas.Knot.CircleWinding

/-!
# Winding of closed curves with respect to a map to the circle

Let `w` be a map from a space `X` to the circle.  Two closed curves `α`, `β : ℝ → X` of period
`2π` *wind equally often* with respect to `w` when `w ∘ β = (w ∘ α) · exp ∘ δ` for a continuous
real function `δ` of period `2π` (`Clasper.SameWinding`).  This is an equivalence relation, which
holds between a closed curve and each of its reparametrisations, and between the two ends of a
continuous family of closed curves.  It does not hold between two curves along which `w` has
lifts that move by different multiples of `2π` over a period.

On a simply connected subset `S` of `X` the lifts of `w` along paths define a function `Θ` with
`exp ∘ Θ = w` on `S` such that every lift of `w` along a path in `S` which starts at the value
of `Θ` ends at the value of `Θ` (`Clasper.exists_monodromy_on`).

## Main definitions and results

* `Clasper.SameWinding w α β`, with `refl`, `symm`, `trans`.
* `Clasper.sameWinding_comp`: a reparametrisation that commutes with the translation by `2π`.
* `Clasper.sameWinding_of_family`: the two ends of a continuous family of closed curves.
* `Clasper.not_sameWinding_of_lift`: different winding numbers.
* `Clasper.exists_monodromy_on`: the lifts along the paths of a simply connected subset.
-/

open Set Topology

noncomputable section

namespace Clasper

/-- The closed curves `α` and `β` of period `2π` wind equally often with respect to the map `w`
to the circle: `w ∘ β` is the product of `w ∘ α` and the exponential of a continuous real
function of period `2π`. -/
def SameWinding {X : Type*} (w : X → Circle) (α β : ℝ → X) : Prop :=
  ∃ δ : ℝ → ℝ, Continuous δ ∧ Function.Periodic δ (2 * Real.pi) ∧
    ∀ t, w (β t) = w (α t) * Circle.exp (δ t)

namespace SameWinding

variable {X : Type*} {w : X → Circle} {α β γ : ℝ → X}

/-- A closed curve winds as often as itself. -/
theorem refl (w : X → Circle) (α : ℝ → X) : SameWinding w α α :=
  ⟨fun _ => 0, continuous_const, fun _ => rfl, fun t => by rw [Circle.exp_zero, mul_one]⟩

/-- The relation is symmetric. -/
theorem symm (h : SameWinding w α β) : SameWinding w β α := by
  obtain ⟨δ, hc, hp, h⟩ := h
  refine ⟨fun t => -δ t, hc.neg, fun t => ?_, fun t => ?_⟩
  · show -δ (t + 2 * Real.pi) = -δ t
    rw [hp t]
  · rw [h t, mul_assoc, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero, mul_one]

/-- The relation is transitive. -/
theorem trans (h : SameWinding w α β) (h' : SameWinding w β γ) : SameWinding w α γ := by
  obtain ⟨δ, hc, hp, h⟩ := h
  obtain ⟨δ', hc', hp', h'⟩ := h'
  refine ⟨fun t => δ t + δ' t, hc.add hc', fun t => ?_, fun t => ?_⟩
  · show δ (t + 2 * Real.pi) + δ' (t + 2 * Real.pi) = δ t + δ' t
    rw [hp t, hp' t]
  · rw [h' t, h t, mul_assoc, ← Circle.exp_add]

end SameWinding

variable {X : Type*} [TopologicalSpace X] {w : X → Circle}

/-- A closed curve and its composition with a change of parameter that commutes with the
translation by `2π` wind equally often. -/
theorem sameWinding_comp (hw : Continuous w) {α : ℝ → X} (hα : Continuous α)
    (hper : Function.Periodic α (2 * Real.pi)) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hφ2 : ∀ s, φ (s + 2 * Real.pi) = φ s + 2 * Real.pi) : SameWinding w α (α ∘ φ) := by
  let F : C(ℝ, Circle) := ⟨fun s => w (α s), hw.comp hα⟩
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (F 0)
  obtain ⟨Θ, ⟨-, hΘ'⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts F 0 e₀ he₀
  have hΘ : ∀ s, Circle.exp (Θ s) = w (α s) := fun s => congrFun hΘ' s
  obtain ⟨m, hm⟩ := Circle.exists_int_forall_eq_add (f := fun s => Θ (s + 2 * Real.pi))
    (g := Θ) (Θ.continuous.comp (continuous_id.add continuous_const)) Θ.continuous
    fun s => by rw [hΘ, hΘ, hper s]
  refine ⟨fun s => Θ (φ s) - Θ s, (Θ.continuous.comp hφ).sub Θ.continuous, fun s => ?_,
    fun s => ?_⟩
  · show Θ (φ (s + 2 * Real.pi)) - Θ (s + 2 * Real.pi) = Θ (φ s) - Θ s
    rw [hφ2 s, hm (φ s), hm s]
    ring
  · show w (α (φ s)) = w (α s) * Circle.exp (Θ (φ s) - Θ s)
    rw [← hΘ (φ s), ← hΘ s, ← Circle.exp_add]
    congr 1
    ring

/-- The closed curves at the parameters `0` and `1` of a continuous family of closed curves
wind equally often. -/
theorem sameWinding_of_family (hw : Continuous w) {F : ℝ × ℝ → X} (hF : Continuous F)
    (hper : ∀ s t, F (s, t + 2 * Real.pi) = F (s, t)) :
    SameWinding w (fun t => F (0, t)) fun t => F (1, t) := by
  obtain ⟨G, hG⟩ := Circle.exists_lift_plane ⟨fun p => w (F p), hw.comp hF⟩
  have hG' : ∀ p, Circle.exp (G p) = w (F p) := hG
  obtain ⟨m, hm⟩ := Circle.exists_int_forall_eq_add
    (f := fun p : ℝ × ℝ => G (p.1, p.2 + 2 * Real.pi)) (g := G)
    (G.continuous.comp (continuous_fst.prodMk (continuous_snd.add continuous_const)))
    G.continuous fun p => by rw [hG', hG', hper]
  refine ⟨fun t => G (1, t) - G (0, t),
    (G.continuous.comp (continuous_const.prodMk continuous_id)).sub
      (G.continuous.comp (continuous_const.prodMk continuous_id)), fun t => ?_, fun t => ?_⟩
  · show G (1, t + 2 * Real.pi) - G (0, t + 2 * Real.pi) = G (1, t) - G (0, t)
    rw [hm (1, t), hm (0, t)]
    ring
  · show w (F (1, t)) = w (F (0, t)) * Circle.exp (G (1, t) - G (0, t))
    rw [← hG' (1, t), ← hG' (0, t), ← Circle.exp_add]
    congr 1
    ring

omit [TopologicalSpace X] in
/-- Two closed curves along which `w` has lifts that move by different multiples of `2π` over a
period do not wind equally often. -/
theorem not_sameWinding_of_lift {α β : ℝ → X} {a b : ℝ → ℝ} (ha : Continuous a)
    (hb : Continuous b) (hα : ∀ t, w (α t) = Circle.exp (a t))
    (hβ : ∀ t, w (β t) = Circle.exp (b t)) {d d' : ℤ}
    (had : ∀ t, a (t + 2 * Real.pi) = a t + d * (2 * Real.pi))
    (hbd : ∀ t, b (t + 2 * Real.pi) = b t + d' * (2 * Real.pi)) (hne : d ≠ d') :
    ¬ SameWinding w α β := by
  rintro ⟨δ, hδ, hδp, h⟩
  obtain ⟨m, hm⟩ := Circle.exists_int_forall_eq_add (f := b) (g := fun t => a t + δ t) hb
    (ha.add hδ) fun t => by rw [← hβ t, h t, hα t, Circle.exp_add]
  have h1 := hm (0 + 2 * Real.pi)
  rw [hbd 0, hm 0, had 0, hδp 0] at h1
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have h2 : (d' : ℝ) * (2 * Real.pi) = d * (2 * Real.pi) := by linarith
  exact hne (by exact_mod_cast (mul_right_cancel₀ hpi h2).symm)

/-- The lifts of a map to the circle along the paths of a simply connected set: there is a real
function `Θ` on the set with `exp ∘ Θ = w` such that every lift of `w` along a path in the set
which starts at the value of `Θ` ends at the value of `Θ`. -/
theorem exists_monodromy_on {S : Set X} [SimplyConnectedSpace S] (hw : ContinuousOn w S) :
    ∃ Θ : X → ℝ, (∀ x ∈ S, Circle.exp (Θ x) = w x) ∧
      ∀ (q : unitInterval → X) (θ : unitInterval → ℝ), Continuous q → Continuous θ →
        (∀ t, q t ∈ S) → (∀ t, w (q t) = Circle.exp (θ t)) → θ 0 = Θ (q 0) → θ 1 = Θ (q 1) := by
  classical
  have cov := Circle.isCoveringMap_exp
  let ρ : C(S, Circle) := ⟨S.domRestrict w, hw.domRestrict⟩
  obtain ⟨x₀⟩ : Nonempty S := inferInstance
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (ρ x₀)
  -- the lift along a chosen path from the base point
  have hstart : ∀ x : S, ((PathConnectedSpace.somePath x₀ x).map ρ.continuous).toContinuousMap 0 =
      Circle.exp e₀ := fun x => by simpa using he₀.symm
  let L : S → C(unitInterval, ℝ) := fun x =>
    cov.liftPath ((PathConnectedSpace.somePath x₀ x).map ρ.continuous).toContinuousMap e₀
      (hstart x)
  have hL : ∀ (x : S) t, ρ (PathConnectedSpace.somePath x₀ x t) = Circle.exp (L x t) := by
    intro x t
    have h1 := congrFun (cov.liftPath_lifts
      ((PathConnectedSpace.somePath x₀ x).map ρ.continuous).toContinuousMap e₀ (hstart x)) t
    simpa using h1.symm
  have hL0 : ∀ x : S, L x 0 = e₀ := fun x => cov.liftPath_zero _ _ _
  -- every lift from the base point ends at the same value
  have key : ∀ (x : S) (p : Path x₀ x) (θ : C(unitInterval, ℝ)),
      (∀ t, ρ (p t) = Circle.exp (θ t)) → θ 0 = e₀ → θ 1 = L x 1 := fun x p θ h h0 =>
    eq_of_circle_lift ρ p (PathConnectedSpace.somePath x₀ x) θ (L x) h (hL x)
      (h0.trans (hL0 x).symm)
  have hΘ : ∀ (x : X) (h : x ∈ S), (if h : x ∈ S then L ⟨x, h⟩ 1 else 0) = L ⟨x, h⟩ 1 :=
    fun x h => dif_pos h
  refine ⟨fun x => if h : x ∈ S then L ⟨x, h⟩ 1 else 0, fun x hx => ?_, ?_⟩
  · show Circle.exp (if h : x ∈ S then L ⟨x, h⟩ 1 else 0) = w x
    rw [hΘ x hx, ← hL ⟨x, hx⟩ 1]
    simp [ρ]
  · intro q θ hq hθ hqS hlift h0
    have h0' : θ 0 = L ⟨q 0, hqS 0⟩ 1 := h0.trans (hΘ _ (hqS 0))
    show θ 1 = if h : q 1 ∈ S then L ⟨q 1, h⟩ 1 else 0
    rw [hΘ _ (hqS 1)]
    let a : S := ⟨q 0, hqS 0⟩
    let b : S := ⟨q 1, hqS 1⟩
    let p : Path a b := ⟨⟨fun t => ⟨q t, hqS t⟩, hq.subtype_mk _⟩, rfl, rfl⟩
    let P₁ : Path e₀ (L a 1) := ⟨L a, hL0 a, rfl⟩
    let P₂ : Path (L a 1) (θ 1) := ⟨⟨θ, hθ⟩, h0', rfl⟩
    have h2 := key b ((PathConnectedSpace.somePath x₀ a).trans p) (P₁.trans P₂).toContinuousMap
      (fun t => ?_) (P₁.trans P₂).source
    · have h3 : (P₁.trans P₂).toContinuousMap 1 = θ 1 := (P₁.trans P₂).target
      rw [h3] at h2
      exact h2
    · show ρ (((PathConnectedSpace.somePath x₀ a).trans p) t) = Circle.exp ((P₁.trans P₂) t)
      rw [Path.trans_apply, Path.trans_apply]
      split_ifs with ht
      · exact hL a _
      · exact hlift _

end Clasper
