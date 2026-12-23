import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.Defs

noncomputable section
open CategoryTheory Geometry Geometry.SimplicialComplex Set Topology TensorProduct
open ExtendedSurface ModularFunctor.LabelSet

namespace DijkgraafWitten

variable (n : ℕ) [NeZero n]

namespace Finiteness

section Kernel
variable {A : Type} [AddCommGroup A] {X : Type} [TopologicalSpace X]

/-- a cocycle vanishing on the transition paths of a star cover is the coboundary of its
transport from the centres -/
lemma eq_cob_of_stars (hS : SubordEq A) {V : Type} (pt : V → X) (St : V → Set X)
    (hopen : ∀ v, IsOpen (St v)) (hcov : (⋃ v, St v) = univ)
    (hjoin : ∀ v, ∀ x ∈ St v, ∃ α : Path (pt v) x, range α ⊆ St v)
    (hsc : ∀ v (a b : X) (γ δ : Path a b), range γ ⊆ St v → range δ ⊆ St v → γ.Homotopic δ)
    (ε : ∀ v w, (St v ∩ St w).Nonempty → Path (pt v) (pt w))
    (hε : ∀ v w (h : (St v ∩ St w).Nonempty), ∀ x ∈ St v ∩ St w,
      ∀ (α : Path (pt v) x) (β : Path (pt w) x), range α ⊆ St v → range β ⊆ St w →
        α.Homotopic ((ε v w h).trans β))
    (vx : X → V) (hvx : ∀ x, x ∈ St (vx x)) (a : ∀ x, Path (pt (vx x)) x)
    (ha : ∀ x, range (a x) ⊆ St (vx x)) (ρ : Coc A X)
    (h0 : ∀ v w (h : (St v ∩ St w).Nonempty), ev ρ (ε v w h) = 0) :
    ρ = cob (fun x => ev ρ (a x)) := by
  apply hS X ρ
  intro x₀
  obtain ⟨v₀, hv₀⟩ := mem_iUnion.1 (hcov ▸ mem_univ x₀ : x₀ ∈ ⋃ v, St v)
  refine ⟨St v₀, (hopen v₀).mem_nhds hv₀, fun p q γ hγ => ?_⟩
  have key : ∀ y ∈ St v₀, ∀ α : Path (pt v₀) y, range α ⊆ St v₀ → ev ρ α = ev ρ (a y) := by
    intro y hy α hα
    have hne : (St v₀ ∩ St (vx y)).Nonempty := ⟨y, hy, hvx y⟩
    rw [ev_homotopic ρ (hε v₀ (vx y) hne y ⟨hy, hvx y⟩ α (a y) hα (ha y)), ev_trans,
      h0 _ _ hne, zero_add]
  have hp : p ∈ St v₀ := hγ ⟨0, γ.source⟩
  have hq : q ∈ St v₀ := hγ ⟨1, γ.target⟩
  obtain ⟨αp, hαp⟩ := hjoin v₀ p hp
  obtain ⟨αq, hαq⟩ := hjoin v₀ q hq
  have hr : range (αp.trans γ) ⊆ St v₀ := by
    rw [Path.trans_range]; exact union_subset hαp hγ
  have h := ev_homotopic ρ (hsc v₀ _ _ _ _ hr hαq)
  rw [ev_trans, key p hp αp hαp, key q hq αq hαq] at h
  rw [ev_cob]
  exact eq_sub_of_add_eq' h

end Kernel

end Finiteness

namespace Finiteness
theorem bunFinite (A : Type) [AddCommGroup A] [Finite A] (h1 : Stars) (h2 : SubordEq A)
    (h3 : SurfTop) : BunFinite A := by
  classical
  intro Y
  obtain ⟨-, -, -, hfin, -⟩ := h3 Y
  obtain ⟨V, hV, pt, St, hopen, hcov, hjoin, hsc, hε⟩ := h1 Y
  have hx : ∀ x, ∃ v, x ∈ St v := fun x =>
    mem_iUnion.1 (hcov ▸ mem_univ x : x ∈ ⋃ v, St v)
  choose vx hvx using hx
  choose a ha using fun x => hjoin (vx x) x (hvx x)
  choose ε hε' using hε
  let Θ : Coc A Y.carrier →+ ((V × V → A) × (Y.boundaryIndex → A)) :=
    AddMonoidHom.mk' (fun ρ => (fun p => if h : (St p.1 ∩ St p.2).Nonempty then
        ev ρ (ε p.1 p.2 h) else 0, fun i => ev ρ (a (bp Y i)))) (fun ρ ρ' => by
      refine Prod.ext (funext fun p => ?_) (funext fun i => ?_)
      · simp only [Prod.fst_add, Pi.add_apply]
        split_ifs <;> simp [ev_add]
      · simp [ev_add])
  have hker : Θ.ker ≤ gauge A (marks Y) := by
    intro ρ hρ
    rw [AddMonoidHom.mem_ker] at hρ
    have hf := congrArg Prod.fst hρ
    have hs := congrArg Prod.snd hρ
    refine ⟨fun x => ev ρ (a x), ?_, (eq_cob_of_stars h2 pt St hopen hcov hjoin hsc ε hε' vx hvx
      a ha ρ fun v w h => ?_).symm⟩
    · rintro x ⟨i, rfl⟩
      exact congrFun hs i
    · have := congrFun hf (v, w)
      simpa [Θ, h] using this
  refine ⟨?_, ?_⟩
  · have : Finite (Coc A Y.carrier ⧸ Θ.ker) :=
      Finite.of_injective _ (QuotientAddGroup.kerLift_injective Θ)
    refine Finite.of_surjective
      (QuotientAddGroup.map Θ.ker (gauge A (marks Y)) (AddMonoidHom.id _) hker) ?_
    intro q
    induction q using QuotientAddGroup.induction_on with
    | H ρ => exact ⟨QuotientAddGroup.mk ρ, rfl⟩
  · refine Finite.of_injective (fun g : Gam A (marks Y) => fun v => g.1 (pt v)) ?_
    have hpt : ∀ g : Gam A (marks Y), ∀ x, g.1 x = g.1 (pt (vx x)) := by
      intro g x
      have hg : cob g.1 = 0 := (AddSubgroup.mem_inf.1 g.2).2
      have h : ev (cob (A := A) g.1) (a x) = 0 := by rw [hg]; rfl
      rw [ev_cob] at h
      exact sub_eq_zero.1 h
    intro g g' h
    apply Subtype.ext
    funext x
    rw [hpt g x, hpt g' x]
    exact congrFun h (vx x)

end Finiteness

end DijkgraafWitten
