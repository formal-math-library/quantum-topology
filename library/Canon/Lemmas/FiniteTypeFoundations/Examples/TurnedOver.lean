/-
A cobordism turned over.
-/
import Canon.Lemmas.FiniteTypeFoundations.ProductModel
import Canon.Lemmas.FiniteTypeFoundations.Topology.BoundaryOrientation

/-!
# Turning a cobordism over

The model surface of `(f, g)` is that of `(g, f)` with top and bottom exchanged and the vertical
faces reflected in height.  Composed with this exchange a cobordism from `F_g` to `F_f` becomes
one from `F_f` to `F_g`.

## Main results

* `FiniteTypeFoundations.exists_turnedOver`.
-/

open Set Topology

noncomputable section

namespace FiniteTypeFoundations.TurnedOver

variable {g f : ℕ}

open Classical in
/-- The exchange of top and bottom. -/
def turn (f g : ℕ) (p : Space) : Space :=
  if p - vertical ∈ standardSurface f then p - (2 : ℝ) • vertical
  else if p + vertical ∈ standardSurface g then p + (2 : ℝ) • vertical
  else !₂[p 0, p 1, -p 2]

theorem two_of_top {p : Space} (h : p - vertical ∈ standardSurface f) : 1 ≤ p 2 := by
  have := h.2.2.1
  simp [vertical] at this
  linarith

theorem two_of_bottom {p : Space} (h : p + vertical ∈ standardSurface g) : p 2 ≤ 0 := by
  have := apply_two_le h
  simp [vertical] at this
  linarith

theorem two_eq_of_top {p : Space} (h : p - vertical ∈ standardSurface f)
    (hm : max |p 0| |p 1| = 1) : p 2 = 1 := by
  have := apply_two_of_rim h (by simpa [vertical] using hm)
  simp [vertical] at this
  linarith

theorem two_eq_of_bottom {p : Space} (h : p + vertical ∈ standardSurface g)
    (hm : max |p 0| |p 1| = 1) : p 2 = -1 := by
  have := apply_two_of_rim h (by simpa [vertical] using hm)
  simp [vertical] at this
  linarith

theorem turn_top {p : Space} (h : p - vertical ∈ standardSurface f) :
    turn f g p = p - (2 : ℝ) • vertical :=
  if_pos h

theorem turn_bottom {p : Space} (h : p + vertical ∈ standardSurface g) :
    turn f g p = p + (2 : ℝ) • vertical := by
  have hn : p - vertical ∉ standardSurface f := fun h' => by
    linarith [two_of_top h', two_of_bottom h]
  rw [turn, if_neg hn, if_pos h]

theorem turn_side {p : Space} (hm : max |p 0| |p 1| = 1) :
    turn f g p = !₂[p 0, p 1, -p 2] := by
  rw [turn]
  split_ifs with h h'
  · ext l; fin_cases l <;> simp [vertical, two_eq_of_top h hm]; norm_num
  · ext l; fin_cases l <;> simp [vertical, two_eq_of_bottom h' hm]; norm_num
  · rfl

theorem cases_model {p : Space} (hp : p ∈ modelSurface f g) :
    p - vertical ∈ standardSurface f ∨ max |p 0| |p 1| = 1 ∧ |p 2| ≤ 1 ∨
      p + vertical ∈ standardSurface g := by
  rcases hp with (⟨x, hx, rfl⟩ | hs) | ⟨x, hx, rfl⟩
  · exact Or.inl (by simpa using hx)
  · exact Or.inr (Or.inl hs)
  · exact Or.inr (Or.inr (by simpa using hx))

theorem turn_spec {p : Space} (hp : p ∈ modelSurface f g) :
    turn f g p ∈ modelSurface g f ∧ turn g f (turn f g p) = p := by
  rcases cases_model hp with h | h | h
  · rw [turn_top h]
    have e : p - (2 : ℝ) • vertical + vertical = p - vertical := by module
    refine ⟨Or.inr ⟨_, h, by module⟩, ?_⟩
    rw [turn_bottom (e.symm ▸ h)]
    module
  · rw [turn_side h.1]
    have h' : max |(!₂[p 0, p 1, -p 2] : Space) 0| |(!₂[p 0, p 1, -p 2] : Space) 1| = 1 := by
      simpa using h.1
    refine ⟨Or.inl (Or.inr ⟨h', by simpa using h.2⟩), ?_⟩
    rw [turn_side h']
    ext l; fin_cases l <;> simp
  · rw [turn_bottom h]
    have e : p + (2 : ℝ) • vertical - vertical = p + vertical := by module
    refine ⟨Or.inl (Or.inl ⟨_, h, by module⟩), ?_⟩
    rw [turn_top (e.symm ▸ h)]
    module

theorem continuousOn_turn (f g : ℕ) : ContinuousOn (turn f g) (modelSurface f g) := by
  have hF : ∀ n, IsClosed (standardSurface n) := fun n => (isCompact_standardSurface n).isClosed
  have hc : ∀ k, Continuous fun p : Space => p k :=
    fun k => (EuclideanSpace.proj (k : Fin 3)).continuous
  let T : Set Space := {p | p - vertical ∈ standardSurface f}
  let S : Set Space := {p | max |p 0| |p 1| = 1}
  let B : Set Space := {p | p + vertical ∈ standardSurface g}
  have hT : IsClosed T := (hF f).preimage (continuous_id.sub continuous_const)
  have hS : IsClosed S := isClosed_eq ((hc 0).abs.max (hc 1).abs) continuous_const
  have hB : IsClosed B := (hF g).preimage (continuous_id.add continuous_const)
  refine ContinuousOn.mono ?_ (show modelSurface f g ⊆ T ∪ S ∪ B from fun p hp =>
    (cases_model hp).elim (fun h => Or.inl (Or.inl h))
      fun h => h.elim (fun h => Or.inl (Or.inr h.1)) Or.inr)
  refine ContinuousOn.union_of_isClosed (ContinuousOn.union_of_isClosed ?_ ?_ hT hS) ?_
    (hT.union hS) hB
  · exact ((continuous_id.sub continuous_const).continuousOn).congr fun p hp => turn_top hp
  · refine ContinuousOn.congr (f := fun p : Space => (!₂[p 0, p 1, -p 2] : Space)) ?_
      fun p hp => turn_side hp
    exact (by fun_prop : Continuous fun p : Space => (!₂[p 0, p 1, -p 2] : Space)).continuousOn
  · exact ((continuous_id.add continuous_const).continuousOn).congr fun p hp => turn_bottom hp

/-- The exchange as a homeomorphism of the models. -/
def homeomorph (f g : ℕ) : modelSurface f g ≃ₜ modelSurface g f where
  toFun p := ⟨turn f g p, (turn_spec p.2).1⟩
  invFun p := ⟨turn g f p, (turn_spec p.2).1⟩
  left_inv p := Subtype.ext (turn_spec p.2).2
  right_inv p := Subtype.ext (turn_spec p.2).2
  continuous_toFun := (continuousOn_turn f g).domRestrict.subtype_mk _
  continuous_invFun := (continuousOn_turn g f).domRestrict.subtype_mk _

end FiniteTypeFoundations.TurnedOver

namespace FiniteTypeFoundations

open TurnedOver in
/-- **A cobordism turned over**: the same manifold, with the old bottom on top and the old top
at the bottom. -/
theorem exists_turnedOver {g f : ℕ} (M : Cobordism g f) :
    ∃ (N : Cobordism f g) (e : M.carrier ≃ₜ N.carrier),
      (∀ x, N.top x = e (M.bottom x)) ∧ ∀ x, N.bottom x = e (M.top x) := by
  have := M.compactSpace
  let Φ := homeomorph f g
  let m : C(modelSurface f g, M.carrier) := M.param.comp (Φ : C(_, _))
  have hr : range m = TopManifold.manifoldBoundary 3 M.carrier := by
    rw [show ⇑m = M.param ∘ Φ from rfl, range_comp, Φ.surjective.range_eq, image_univ]
    exact M.range_param
  obtain ⟨o, ho⟩ := exists_preservesBoundaryOrientation M.isTopologicalManifold
    (M.isEmbedding_param.comp Φ.isEmbedding : IsEmbedding m) hr ⟨M.orientation⟩
  refine ⟨⟨M.carrier, M.isTopologicalManifold, M.compactSpace, M.connectedSpace, o, m,
    M.isEmbedding_param.comp Φ.isEmbedding, hr, ho⟩, Homeomorph.refl _, fun x => ?_, fun x => ?_⟩
  · refine congrArg M.param (Subtype.ext ?_)
    show turn f g ((x : Space) + vertical) = (x : Space) - vertical
    rw [turn_top (show (x : Space) + vertical - vertical ∈ standardSurface f by simp)]
    module
  · refine congrArg M.param (Subtype.ext ?_)
    show turn f g ((x : Space) - vertical) = (x : Space) + vertical
    rw [turn_bottom (show (x : Space) - vertical + vertical ∈ standardSurface g by simp)]
    module

end FiniteTypeFoundations

end
