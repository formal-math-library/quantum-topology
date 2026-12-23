import Canon.AlgebraicTopology.LoopSpace.Recognition
import Canon.Lemmas.HomotopyGroup.BasepointChange

/-!
# Homotopy equivalences are weak homotopy equivalences

A map homotopic to the identity moves every loop along the track of its base point, so acts on
homotopy groups as a change of base point, which is bijective. Hence a map with a homotopy inverse
induces bijections on path components and on all homotopy groups.

## Main results

* `Export.isWeakHomotopyEquiv_of_homotopic`: a two-sided homotopy inverse makes a map a weak
  homotopy equivalence.
-/

noncomputable section

open scoped unitInterval Topology Topology.Homotopy
open DeltaGeneratedQuillen

universe u

namespace Export

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- A map homotopic to the identity induces bijections on the homotopy groups. -/
theorem bijective_onHomotopyGroup_of_homotopic_id {h : C(X, X)}
    (H : h.Homotopy (ContinuousMap.id X)) (n : ℕ) (x : X) :
    Function.Bijective (h.onHomotopyGroup (Fin n) x) := by
  let γ : Path (h x) x :=
    { toFun := fun t ↦ H (t, x)
      continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
      source' := H.apply_zero x
      target' := H.apply_one x }
  have e : h.onHomotopyGroup (Fin n) x = transport γ n := funext fun a ↦ by
    induction a using Quotient.inductionOn with
    | h p =>
      refine (transport_eq_of_alongPath (γ := γ) (p := p)
        (δ := ⟨h.comp p.1, fun t ht ↦ congrArg h (p.2 t ht)⟩)
        ⟨⟨fun q ↦ H (q.1, p.1 q.2), H.continuous.comp
          (continuous_fst.prodMk (p.1.continuous.comp continuous_snd))⟩,
          fun c ↦ H.apply_zero _, fun c ↦ H.apply_one _, fun t c hc ↦ ?_⟩).symm
      exact congrArg (fun y ↦ H (t, y)) (p.2 c hc)
  rw [e]
  exact (transportEquiv γ n).bijective

/-- A map with a two-sided homotopy inverse is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquiv_of_homotopic (f : C(X, Y)) (g : C(Y, X))
    (hgf : (g.comp f).Homotopic (ContinuousMap.id X))
    (hfg : (f.comp g).Homotopic (ContinuousMap.id Y)) : f.IsWeakHomotopyEquiv := by
  obtain ⟨H⟩ := hgf
  obtain ⟨K⟩ := hfg
  have joined : ∀ {Z : Type u} [TopologicalSpace Z] {h : C(Z, Z)},
      h.Homotopy (ContinuousMap.id Z) → ∀ z, Joined (h z) z := fun L z ↦
    ⟨⟨⟨fun t ↦ L (t, z), L.continuous.comp (continuous_id.prodMk continuous_const)⟩,
      L.apply_zero z, L.apply_one z⟩⟩
  refine ⟨Function.bijective_iff_has_inverse.2 ⟨g.onPathComponents, ?_, ?_⟩, fun n x ↦ ?_⟩
  · exact fun a ↦ Quotient.inductionOn a fun x ↦ Quotient.sound (joined H x)
  · exact fun a ↦ Quotient.inductionOn a fun y ↦ Quotient.sound (joined K y)
  · have comp : ∀ {A B C : Type u} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
        (p : C(B, C)) (q : C(A, B)) (a : A), (p.comp q).onHomotopyGroup (Fin n) a =
          p.onHomotopyGroup (Fin n) (q a) ∘ q.onHomotopyGroup (Fin n) a :=
      fun p q a ↦ funext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl
    have h₁ := bijective_onHomotopyGroup_of_homotopic_id H n x
    have h₂ := bijective_onHomotopyGroup_of_homotopic_id K n (f x)
    rw [comp] at h₁ h₂
    exact (Function.Bijective.of_comp_iff' ⟨h₂.1.of_comp, h₁.2.of_comp⟩ _).1 h₁

end Export
