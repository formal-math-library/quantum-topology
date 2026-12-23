import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.Defs
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

noncomputable section
open CategoryTheory Geometry Geometry.SimplicialComplex Set Topology TensorProduct
open ExtendedSurface ModularFunctor.LabelSet

namespace DijkgraafWitten

variable (n : ℕ) [NeZero n]

namespace Homotopy
variable {A : Type} [AddCommGroup A]
variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']

/-- two paths with the same underlying function have the same value -/
lemma ev_congr (ρ : Coc A X) {x y x' y' : X} (γ : Path x y) (δ : Path x' y')
    (h : ∀ s, γ s = δ s) : ev ρ γ = ev ρ δ := by
  have hx : x = x' := γ.source.symm.trans ((h 0).trans δ.source)
  have hy : y = y' := γ.target.symm.trans ((h 1).trans δ.target)
  subst hx hy
  have : γ = δ := Path.ext (funext h)
  rw [this]

attribute [local instance] contractibleSpace_unitInterval

/-- on the square, the value of a cocycle only depends on the end points -/
lemma ev_sq (σ : Coc A (unitInterval × unitInterval)) {a b : unitInterval × unitInterval}
    (p q : Path a b) : ev σ p = ev σ q :=
  ev_homotopic σ (SimplyConnectedSpace.paths_homotopic p q)

/-- t ↦ (c, t) -/
def vert (c : unitInterval) : Path (c, (0 : unitInterval)) (c, 1) where
  toFun t := (c, t)
  continuous_toFun := by fun_prop
  source' := rfl
  target' := rfl
/-- s ↦ (s, c) -/
def horiz (c : unitInterval) : Path ((0 : unitInterval), c) (1, c) where
  toFun s := (s, c)
  continuous_toFun := by fun_prop
  source' := rfl
  target' := rfl

/-- the continuous retraction of X ⊕ X' onto X collapsing X' to x₀ -/
def retL (x₀ : X) : C(X ⊕ X', X) :=
  ⟨Sum.elim id fun _ => x₀, continuous_id.sumElim continuous_const⟩
/-- the continuous retraction of X ⊕ X' onto X' collapsing X to x₀ -/
def retR (x₀ : X') : C(X ⊕ X', X') :=
  ⟨Sum.elim (fun _ => x₀) id, continuous_const.sumElim continuous_id⟩

lemma sub_inl (γ : C(unitInterval, X ⊕ X')) (a : X) (h : γ 0 = Sum.inl a) (t : unitInterval) :
    γ t = Sum.inl (retL (X' := X') a (γ t)) := by
  have hs : range γ ⊆ range Sum.inl := (isPreconnected_range γ.continuous).subset_isClopen
    isClopen_range_inl ⟨γ 0, ⟨0, rfl⟩, a, h.symm⟩
  obtain ⟨u, hu⟩ := hs ⟨t, rfl⟩
  rw [← hu]; rfl

lemma sub_inr (γ : C(unitInterval, X ⊕ X')) (a : X') (h : γ 0 = Sum.inr a) (t : unitInterval) :
    γ t = Sum.inr (retR (X := X) a (γ t)) := by
  have hs : range γ ⊆ range Sum.inr := (isPreconnected_range γ.continuous).subset_isClopen
    isClopen_range_inr ⟨γ 0, ⟨0, rfl⟩, a, h.symm⟩
  obtain ⟨u, hu⟩ := hs ⟨t, rfl⟩
  rw [← hu]; rfl

lemma coc_empty [IsEmpty X] (ρ ρ' : Coc A X) : ρ = ρ' := coc_ext fun x => isEmptyElim x

lemma extL (ρ₁ : Coc A X) : ∃ σ : Coc A (X ⊕ X'),
    pull ⟨Sum.inl, continuous_inl⟩ σ = ρ₁ ∧ pull ⟨Sum.inr, continuous_inr⟩ σ = 0 := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact ⟨0, coc_empty _ _, map_zero _⟩
  · refine ⟨pull (retL x₀) ρ₁, rfl, coc_ext fun x y γ => ?_⟩
    rw [ev_pull, ev_pull]
    exact ev_const _ _ fun _ => rfl

lemma extR (ρ₂ : Coc A X') : ∃ σ : Coc A (X ⊕ X'),
    pull ⟨Sum.inl, continuous_inl⟩ σ = 0 ∧ pull ⟨Sum.inr, continuous_inr⟩ σ = ρ₂ := by
  rcases isEmpty_or_nonempty X' with hX | ⟨⟨x₀⟩⟩
  · exact ⟨0, map_zero _, coc_empty _ _⟩
  · refine ⟨pull (retR x₀) ρ₂, coc_ext fun x y γ => ?_, rfl⟩
    rw [ev_pull, ev_pull]
    exact ev_const _ _ fun _ => rfl

end Homotopy

open DijkgraafWitten.Homotopy in
theorem homotopyInv (A : Type) [AddCommGroup A] : HomotopyInv A := by
  intro X X' _ _ f g H ρ
  refine coc_ext fun x y γ => ?_
  let K : C(unitInterval × unitInterval, X') :=
    H.toContinuousMap.comp ⟨fun p => (p.1, γ p.2), by fun_prop⟩
  have hsq := ev_sq (pull K ρ) ((vert 0).trans (horiz 1)) ((horiz 0).trans (vert 1))
  rw [ev_trans, ev_trans, ev_pull, ev_pull, ev_pull, ev_pull] at hsq
  rw [ev_congr ρ ((vert 0).map K.continuous) (γ.map f.continuous) (fun t => by simp [K, vert]),
    ev_congr ρ ((horiz 1).map K.continuous) (H.evalAt y) (fun t => by simp [K, horiz]),
    ev_congr ρ ((horiz 0).map K.continuous) (H.evalAt x) (fun t => by simp [K, horiz]),
    ev_congr ρ ((vert 1).map K.continuous) (γ.map g.continuous)
      (fun t => by simp [K, vert])] at hsq
  rw [ev_add, ev_cob, ev_pull, ev_pull]
  calc _ = ev ρ (γ.map f.continuous) + ev ρ (H.evalAt y) - ev ρ (H.evalAt x) := by abel
    _ = _ := by rw [hsq]; abel

open DijkgraafWitten.Homotopy in
theorem sumSplit (A : Type) [AddCommGroup A] : SumSplit A := by
  intro X X' _ _
  refine ⟨fun ρ ρ' h => coc_ext fun a b γ => ?_, fun ⟨ρ₁, ρ₂⟩ => ?_⟩
  · obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    rcases h0 : γ 0 with u | u
    · have hγ := sub_inl γ.toContinuousMap u h0
      rw [ev_congr ρ γ (((γ.map (retL u).continuous)).map continuous_inl) hγ,
        ev_congr ρ' γ (((γ.map (retL u).continuous)).map continuous_inl) hγ]
      exact congrArg (fun σ => ev σ (γ.map (retL u).continuous)) h₁
    · have hγ := sub_inr γ.toContinuousMap u h0
      rw [ev_congr ρ γ (((γ.map (retR u).continuous)).map continuous_inr) hγ,
        ev_congr ρ' γ (((γ.map (retR u).continuous)).map continuous_inr) hγ]
      exact congrArg (fun σ => ev σ (γ.map (retR u).continuous)) h₂
  · obtain ⟨σ₁, h₁, h₁'⟩ := extL (X' := X') ρ₁
    obtain ⟨σ₂, h₂, h₂'⟩ := extR (X := X) ρ₂
    refine ⟨σ₁ + σ₂, ?_⟩
    simp only [map_add, h₁, h₁', h₂, h₂', add_zero, zero_add]

end DijkgraafWitten
