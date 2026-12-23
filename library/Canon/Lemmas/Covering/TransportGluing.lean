/-
Path transports on a space covered by two open sets, and under homotopies of maps.
-/
import Canon.Lemmas.Covering.GaugeGroup
import Canon.Lemmas.FundamentalGroup.VanKampen
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# Path transports on an open cover, and under homotopies

* `PathTransport.existsUnique_of_isOpen_union`: if a space is the union of two open sets `U` and
  `V`, two path transports on `U` and on `V` which agree on the paths inside `U ∩ V` are the
  restrictions of exactly one path transport on the space (the Seifert–van Kampen theorem for
  the fundamental groupoid, in the form of a gluing property of flat bundles).
* `PathTransport.comap_eq_gauge_of_homotopy`: the pull-backs of a path transport along two
  homotopic maps differ by the gauge transformation whose value at a point is the transport of
  the track of the point under the homotopy.
-/

open Set

universe u v

namespace PathTransport

variable {X : Type u} [TopologicalSpace X] {G : Type v} [Group G]

/-- A path transport takes the same value on two paths with the same points. -/
theorem toFun_congr (τ : PathTransport X G) {a b a' b' : X} (p : Path a b) (q : Path a' b')
    (h : ∀ t, p t = q t) : τ.toFun p = τ.toFun q :=
  VanKampen.congr_of_forall_eq (fun _ _ p => τ.toFun p) p q h

/-- The pull-back of a gauge transform is the gauge transform of the pull-back by the composed
function. -/
theorem comap_gauge (τ : PathTransport X G) {Y : Type u} [TopologicalSpace Y] (f : C(Y, X))
    (h : X → G) : (τ.gauge h).comap f = (τ.comap f).gauge (h ∘ f) :=
  rfl

/-- Pulling back along a composition is pulling back twice. -/
theorem comap_comp (τ : PathTransport X G) {Y Z : Type u} [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(Y, X)) (g : C(Z, Y)) :
    τ.comap (f.comp g) = (τ.comap f).comap g :=
  rfl

/-- The pull-backs of a path transport along two homotopic maps `f` and `g` differ by a gauge
transformation: its value at a point `y` is the transport of the track of `y` under the
homotopy, a path from `f y` to `g y`. -/
theorem comap_eq_gauge_of_homotopy (τ : PathTransport X G) {Y : Type u} [TopologicalSpace Y]
    {f g : C(Y, X)} (F : f.Homotopy g) :
    τ.comap g = (τ.comap f).gauge fun y => τ.toFun (F.evalAt y) := by
  refine ext' fun {a b} γ => ?_
  have h := τ.map_homotopic (Path.Homotopic.map_trans_evalAt F γ)
  rw [τ.map_trans, τ.map_trans] at h
  change τ.toFun (γ.map g.continuous) =
    (τ.toFun (F.evalAt a))⁻¹ * τ.toFun (γ.map f.continuous) * τ.toFun (F.evalAt b)
  rw [mul_assoc, h, inv_mul_cancel_left]

/-- **Gluing of path transports over an open cover.**  Let the space `X` be the union of two
open sets `U` and `V`.  Two path transports, on `U` and on `V`, which take the same value on
every path that lies in both sets, are the restrictions of exactly one path transport on `X`. -/
theorem existsUnique_of_isOpen_union {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = univ) (σ : PathTransport U G) (σ' : PathTransport V G)
    (hσ : ∀ {a b : X} (p : Path a b) (hp : ∀ t, p t ∈ U) (hp' : ∀ t, p t ∈ V),
      σ.toFun (p.subtypeMk hp) = σ'.toFun (p.subtypeMk hp')) :
    ∃! τ : PathTransport X G, τ.comap ⟨Subtype.val, continuous_subtype_val⟩ = σ ∧
      τ.comap ⟨Subtype.val, continuous_subtype_val⟩ = σ' := by
  classical
  -- the cocycle: the value of `σ` on the paths inside `U`, of `σ'` on the other paths inside `V`
  let Φ : ∀ a b : X, Path a b → G := fun _ _ p =>
    if hp : ∀ t, p t ∈ U then σ.toFun (p.subtypeMk hp)
    else if hp' : ∀ t, p t ∈ V then σ'.toFun (p.subtypeMk hp') else 1
  have ΦU : ∀ {a b : X} (p : Path a b) (hp : ∀ t, p t ∈ U), Φ _ _ p = σ.toFun (p.subtypeMk hp) :=
    fun p hp => dif_pos hp
  have ΦV : ∀ {a b : X} (p : Path a b) (hp : ∀ t, p t ∈ V),
      Φ _ _ p = σ'.toFun (p.subtypeMk hp) := by
    intro a b p hp
    by_cases hpU : ∀ t, p t ∈ U
    · rw [ΦU p hpU, hσ p hpU hp]
    · simp only [Φ, dif_neg hpU, dif_pos hp]
  have hcU : VanKampen.IsCocycleOn U Φ := by
    refine ⟨fun p q hp hq => ?_, fun p q hp hq hpq => ?_⟩
    · rw [ΦU _ (Path.trans_mem hp hq), ΦU p hp, ΦU q hq, Path.subtypeMk_trans p q hp hq,
        σ.map_trans]
    · rw [ΦU p hp, ΦU q hq, σ.map_homotopic hpq]
  have hcV : VanKampen.IsCocycleOn V Φ := by
    refine ⟨fun p q hp hq => ?_, fun p q hp hq hpq => ?_⟩
    · rw [ΦV _ (Path.trans_mem hp hq), ΦV p hp, ΦV q hq, Path.subtypeMk_trans p q hp hq,
        σ'.map_trans]
    · rw [ΦV p hp, ΦV q hq, σ'.map_homotopic hpq]
  obtain ⟨Ψ, hΨ, hΨt, hΨh⟩ := VanKampen.exists_extension hU hV hUV hcU hcV
  -- a path of the subspace, seen in `X` and restricted again, is itself
  have back : ∀ {s : Set X} (ρ : PathTransport s G) {a b : s} (γ : Path a b)
      (h : ∀ t, (γ.map continuous_subtype_val) t ∈ s),
      ρ.toFun ((γ.map continuous_subtype_val).subtypeMk h) = ρ.toFun γ := by
    intro s ρ a b γ h
    exact ρ.toFun_congr _ _ fun _ => rfl
  refine ⟨⟨fun p => Ψ _ _ p, fun p q => hΨt p q, fun h => hΨh _ _ h⟩, ⟨?_, ?_⟩, ?_⟩
  · refine ext' fun γ => ?_
    have hm : ∀ t, (γ.map continuous_subtype_val) t ∈ U := fun t => (γ t).2
    change Ψ _ _ (γ.map continuous_subtype_val) = σ.toFun γ
    rw [hΨ _ (Or.inl hm), ΦU _ hm, back σ γ hm]
  · refine ext' fun γ => ?_
    have hm : ∀ t, (γ.map continuous_subtype_val) t ∈ V := fun t => (γ t).2
    change Ψ _ _ (γ.map continuous_subtype_val) = σ'.toFun γ
    rw [hΨ _ (Or.inr hm), ΦV _ hm, back σ' γ hm]
  · rintro τ ⟨h1, h2⟩
    refine ext' fun γ => ?_
    refine VanKampen.extension_unique hU hV hUV (Ψ := fun _ _ p => τ.toFun p)
      (Φ := fun _ _ p => Ψ _ _ p) (fun p q => τ.map_trans p q) (fun _ _ h => τ.map_homotopic h)
      (fun p q => hΨt p q) (fun p q h => hΨh p q h) (fun {a b} p hp => ?_) γ
    rcases hp with hp | hp
    · rw [hΨ _ (Or.inl hp), ΦU _ hp, ← h1]
      exact τ.toFun_congr _ _ fun _ => rfl
    · rw [hΨ _ (Or.inr hp), ΦV _ hp, ← h2]
      exact τ.toFun_congr _ _ fun _ => rfl

end PathTransport
