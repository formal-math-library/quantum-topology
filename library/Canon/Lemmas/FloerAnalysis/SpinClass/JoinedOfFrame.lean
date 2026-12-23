/-
Generators of one Spin^c class are joined by a class of Whitney disks, on a manifold with a frame.
-/
import Canon.HeegaardFloer.Invariance
import Canon.Lemmas.FloerAnalysis.CLS.ClassFromDomainOne
import Canon.Lemmas.FloerAnalysis.CLS.ClassFromJumps
import Canon.Lemmas.FloerAnalysis.CLS.CornersFromLogs
import Canon.Lemmas.FloerAnalysis.SpinClass.BallIndependence
import Canon.Lemmas.FloerAnalysis.SpinClass.TupleTransition
import Canon.Lemmas.HeegaardFloer.DiagramClasses
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Lemmas.Surface.TorusType

/-!
# Generators of one class are joined, given a frame

On a manifold with a smooth frame the fields of two generators of one class differ, over either
handlebody, by an exponential.  The logarithms give an integer function on the regions of the
diagram whose corners are those of the two generators, and this function is the domain of a class of
Whitney disks between them.

Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Lemma 2.19.

## Main results

* `FloerAnalysis.SpinClass.joined_of_isLocalFrameOn`
-/

open scoped Manifold ContDiff Topology
open Set Function HeegaardFloer HeegaardFloer.CurveFamily

noncomputable section

namespace FloerAnalysis.SpinClass

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- **Generators of one class are joined** by a class of Whitney disks, on a manifold with a
frame. -/
theorem joined_of_isLocalFrameOn {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (D : AnalyticDiagram o)
    {s : Manifold.VectorFieldClass (𝓡 3) M} {x y : D.Generator} (hx : x ∈ D.spinGenerators s)
    (hy : y ∈ D.spinGenerators s) :
    Nonempty (WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) := by
  classical
  have hD := D.isDiagram.isPointed
  have hsp := hD.isHeegaardSplitting
  have : ConnectedSpace M := hsp.connectedSpace
  obtain ⟨ha, hb, hab⟩ :=
    DiagramClasses.isCurveFamily_and_crosses D.isDiagram (a := D.lower) (b := D.upper)
      fun _ _ => ⟨rfl, rfl⟩
  have hι := D.isDiagram.complexStructure
  let j : D.Surface ≃ₜ ↥(D.lowerBody ∩ D.upperBody) :=
    hι.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hι.range_eq)
  obtain ⟨eS⟩ := hsp.nonempty_homeomorph_inter_standard
  have hS : Surface.IsOfType D.Surface D.genus 0 0 :=
    Surface.isOfType_of_homeomorph_standard (j.trans eS)
  have : ConnectedSpace D.Surface := hS.connectedSpace
  have : CompactSpace D.Surface := hS.compactSpace
  obtain ⟨hz0, hz⟩ := hD.basepoint_mem 0
  have hza : ∀ i, D.basepoint ∉ range (D.lower i) := fun i ⟨c, hc⟩ =>
    hz (Or.inl (mem_iUnion.2 ⟨i, c, congrArg D.inclusion hc⟩))
  have hzb : ∀ i, D.basepoint ∉ range (D.upper i) := fun i ⟨c, hc⟩ =>
    hz (Or.inr (mem_iUnion.2 ⟨i, c, congrArg D.inclusion hc⟩))
  -- a numbering of a generator on the two families
  have perms : ∀ (u : D.Generator) (p : Fin (D.genus + 1 - 1) → D.Surface),
      SymmetricProductSpace.mk p = u.1 → ∃ σ τ : Equiv.Perm (Fin (D.genus + 1 - 1)),
        (∀ k, p k ∈ range (D.lower (σ k))) ∧ ∀ k, p k ∈ range (D.upper (τ k)) := by
    intro u p hp
    obtain ⟨⟨a, ha, hau⟩, b, hb, hbu⟩ := u.2
    obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff a p).1 (hau.trans hp.symm)
    obtain ⟨τ, hτ⟩ := (SymmetricProductSpace.mk_eq_mk_iff b p).1 (hbu.trans hp.symm)
    exact ⟨σ, τ, fun k => by simpa [hσ] using ha (σ k), fun k => by simpa [hτ] using hb (τ k)⟩
  obtain ⟨p, hpx, hp⟩ := hx
  obtain ⟨q, hqy, hq⟩ := hy
  obtain ⟨σx, τx, hxa, hxb⟩ := perms x p hpx
  obtain ⟨σy, τy, hya, hyb⟩ := perms y q hqy
  obtain ⟨w, hw, v, hv, hbx, hvs⟩ := SpinBalls.isGeneratorSpinClass_iff.1 hp
  obtain ⟨w', hw', v', hv', hby, hvs'⟩ := SpinBalls.isGeneratorSpinClass_iff.1 hq
  obtain ⟨h, lA, lB, ε, hε, hlA, heA, hlB, heB, hwind⟩ := exists_transition_logs he
    hsp.union_eq_univ hι.contMDiff hι.isEmbedding hι.injective_mfderiv hι.range_eq ha hb hab
    hza hzb hw hw' σx τx σy τy hxa hxb hya hyb hv hv' hbx hby (hvs.trans hvs'.symm)
  rw [hpx, hqy] at hwind
  obtain ⟨f, -, hf, hK⟩ :=
    DomainBoundary.exists_hasCorners_of_logs ha hb hab hlA heA hlB heB hε hwind
  rcases Nat.lt_trichotomy (D.genus + 1 - 1) 1 with h0 | h1 | h2
  · have hxy : x.1 = y.1 := by
      rw [← hpx, ← hqy]
      exact congrArg _ (funext fun k => absurd k.2 (by omega))
    rw [← hxy]
    exact ⟨Quot.mk _ ⟨ContinuousMap.const _ x.1,
      fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => x.2.1, fun _ _ _ => x.2.2⟩⟩
  · obtain ⟨s, t, s', t', hs, ht, hs', ht', hja, hjb⟩ :=
      DomainBoundary.exists_boundary ha hb hab hf hK x.2 y.2
    have hja' := fun k θ h => hja k θ fun hh => (mem_iUnion.1 hh).elim h
    have hjb' := fun k θ h => hjb k θ fun hh => (mem_iUnion.1 hh).elim h
    have key : ∀ {d : ℕ} {a b : Fin d → Circle → D.Surface}, d = 1 → ∀ (ha : IsCurveFamily a)
        (hb : IsCurveFamily b), Crosses a b → ∀ {x y : SymmetricProductSpace D.Surface d}
        {s t s' t' : Fin d → ℝ},
        SymmetricProductSpace.mk (fun k => a k (Circle.exp (s k))) = x →
        SymmetricProductSpace.mk (fun k => a k (Circle.exp (t k))) = y →
        SymmetricProductSpace.mk (fun k => b k (Circle.exp (s' k))) = y →
        SymmetricProductSpace.mk (fun k => b k (Circle.exp (t' k))) = x →
        (∀ p ∈ offCurves (range ∘ a) (range ∘ b), ∀ᶠ z in 𝓝 p, f z = f p) →
        (∀ k θ, (∀ j, a k (Circle.exp θ) ∉ range (b j)) →
          HasJump f (a k) θ (crossCount θ (s k) (t k))) →
        (∀ k θ, (∀ j, b k (Circle.exp θ) ∉ range (a j)) →
          HasJump f (b k) θ (crossCount θ (s' k) (t' k))) →
        Nonempty (WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y) := by
      intro d a b hd ha hb hab x y s t s' t' hs ht hs' ht' hloc hja hjb
      subst hd
      obtain ⟨φ, -⟩ := exists_isDomain_add_of_smallGenus hS (by omega) ha hb hab hs ht hs' ht'
        hloc hja hjb
      exact ⟨φ⟩
    exact key h1 ha hb hab hs ht hs' ht'
      (fun p hp => DomainBoundary.eventually_eq_of_regions (DomainBoundary.isClosed_curves ha)
        (DomainBoundary.isClosed_curves hb) hf hp) hja' hjb'
  · have hf' : ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper),
        ∀ r ∈ connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) p,
          f r = f p := hf
    obtain ⟨φ, -⟩ := exists_isDomain_of_hasCorners ha hb hab h2 hf' hK x.2 y.2
    exact ⟨φ⟩

end FloerAnalysis.SpinClass
