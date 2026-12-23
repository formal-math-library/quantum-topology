/-
Vertices of the system of a based manifold reached from one another by edges.
-/
import Canon.FloerAnalysis.Naturality.System
import Canon.Lemmas.FloerAnalysis.Naturality.IsotopyPushforward
import Canon.Lemmas.FloerAnalysis.Naturality.PushVertex
import Canon.Lemmas.FloerAnalysis.Naturality.TransportIso

/-!
# Vertices reached by edges

A vertex is reached from another when edges lead from the one to the other.  When every edge
other than a diffeomorphism has a map which is bijective, a path of edges has a composite, since
the map of a diffeomorphism is the tautological isomorphism.  Vertices on one diagram and
vertices carried by diffeomorphisms isotopic to the identity reach one another.

## Main definitions

* `FloerAnalysis.FloerVertex.IsReachable n n'`: edges lead from `n` to `n'`.

## Main results

* `FloerAnalysis.FloerVertex.IsReachable.exists_isMoveComposite`: the composite.
* `FloerAnalysis.FloerVertex.isReachable_of_diagram_eq`: a change of the path.
* `FloerAnalysis.FloerVertex.isReachable_push`: an isotopy.
-/

open scoped Manifold ContDiff Polynomial

open HeegaardFloer

noncomputable section

namespace FloerAnalysis.FloerVertex

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}

/-- Edges lead from the vertex `n` to the vertex `n'`. -/
def IsReachable (n n' : FloerVertex X f s) : Prop :=
  Relation.ReflTransGen (fun a b : FloerVertex X f s => Nonempty (ElementaryMove a b)) n n'

variable {n n' n'' : FloerVertex X f s}

/-- Every vertex reaches itself. -/
theorem IsReachable.refl (n : FloerVertex X f s) : n.IsReachable n :=
  Relation.ReflTransGen.refl

/-- Reachability is transitive. -/
theorem IsReachable.trans (h : n.IsReachable n') (h' : n'.IsReachable n'') :
    n.IsReachable n'' :=
  Relation.ReflTransGen.trans h h'

/-- An edge leads from one vertex to another. -/
theorem IsReachable.of_move (μ : ElementaryMove n n') : n.IsReachable n' :=
  Relation.ReflTransGen.single ⟨μ⟩

/-- **A path of edges has a composite**, when every edge which is not a diffeomorphism isotopic
to the identity has a bijective map. -/
theorem IsReachable.exists_isMoveComposite
    (hmap : ∀ (a b : FloerVertex X f s) (μ : ElementaryMove a b),
      (∀ φ hφ tr, μ ≠ .tautological a b φ hφ tr) → ∃ m, μ.IsMap m ∧ Function.Bijective m)
    (h : n.IsReachable n') : ∃ m, IsMoveComposite n n' m := by
  induction h with
  | refl => exact ⟨_, .refl n⟩
  | @tail a b _ hμ ih =>
    obtain ⟨μ⟩ := hμ
    obtain ⟨m, hm⟩ := ih
    obtain ⟨m', hm', hb⟩ : ∃ m', μ.IsMap m' ∧ Function.Bijective m' := by
      by_cases hne : ∀ φ hφ tr, μ ≠ .tautological a b φ hφ tr
      · exact hmap a b μ hne
      push Not at hne
      obtain ⟨φ, ⟨i, hi, hiso⟩, tr, rfl⟩ := hne
      obtain rfl : i = BasedDiffeomorphism.id X := BasedDiffeomorphism.ext hi
      exact exists_isTautologicalMap
        (hiso.pushesForward (BasedDiffeomorphism.pushesForward_id s)) tr
    exact ⟨_, hm.trans (.move μ (LinearEquiv.ofBijective m' hb) hm')⟩

/-- Vertices on one diagram with analytic data reach one another by a change of the path. -/
theorem isReachable_of_diagram_eq (h : n.diagram = n'.diagram) : n.IsReachable n' := by
  obtain ⟨D, J, hw, hadm, hJ⟩ := n
  obtain ⟨D', J', hw', hadm', hJ'⟩ := n'
  subst h
  exact IsReachable.of_move (.continuation ⟨D, J, hw, hadm, hJ⟩ J' hJ')

/-- **A vertex and its image under a diffeomorphism isotopic to the identity reach one another.** -/
theorem isReachable_push {d : BasedDiffeomorphism X X} (hd : d.IsIsotopicToId)
    (hs : d.PushesForward s s) (n : FloerVertex X f s) :
    n.IsReachable (n.push d hs) ∧ (n.push d hs).IsReachable n := by
  obtain ⟨i, hi, hiso⟩ := hd
  obtain rfl : i = BasedDiffeomorphism.id X := BasedDiffeomorphism.ext hi
  have hback : d.AreIsotopic (BasedDiffeomorphism.id X) := by
    obtain ⟨Ψ, hΨ, h0, h1⟩ := hiso
    exact ⟨fun t => Ψ (1 - t), hΨ.comp
      ((((contDiff_const (c := (1 : ℝ))).sub contDiff_id).contMDiff.comp
        contMDiff_fst).prodMk contMDiff_snd),
      fun x => by simpa using h1 x, fun x => by simpa using h0 x⟩
  have hinv : d.inv.IsIsotopicToId := by
    simpa using BasedDiffeomorphism.isIsotopicToId_comp_inv hback
  refine ⟨.of_move (.tautological _ _ d ⟨_, hi, hiso⟩ (n.isImage_push hs)),
    .of_move (.tautological _ _ d.inv hinv ((isImage_push_iff hs).2 ?_))⟩
  rw [show d.inv.comp d = BasedDiffeomorphism.id X from
    BasedDiffeomorphism.ext fun p => d.inv_apply_apply p]
  refine ⟨Homeomorph.refl n.diagram.Surface, ⟨?_, mdifferentiable_id, mdifferentiable_id,
    intertwinesPaths_id n.path⟩⟩
  exact ⟨rfl, Set.image_id _, Set.image_id _, rfl,
    congrArg Set.range (funext fun _ => Set.image_id _),
    congrArg Set.range (funext fun _ => Set.image_id _), rfl⟩

end FloerAnalysis.FloerVertex

end
