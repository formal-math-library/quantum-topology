/-
The canonical isomorphisms of a based manifold from the uniqueness of composites along paths.
-/
import Canon.FloerAnalysis.Naturality.System

/-!
# The transitive system of composites along paths of edges

If any two vertices are joined by a path of edges and all composites along paths between two
vertices agree, the composites form a transitive system, its module is the Floer module of the
manifold, and every projection of this module is an isomorphism.

## Main results

* `FloerAnalysis.exists_canonical_of_joined`: the canonical isomorphisms and their properties.
-/

open scoped Manifold ContDiff Polynomial

open HeegaardFloer

noncomputable section

namespace FloerAnalysis

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}

/-- **The canonical isomorphisms.** -/
theorem exists_canonical_of_joined
    (hjoin : ∀ n n' : FloerVertex X f s, ∃ m, IsMoveComposite n n' m)
    (huniq : ∀ (n n' : FloerVertex X f s) m m', IsMoveComposite n n' m →
      IsMoveComposite n n' m' → m = m') :
    ∃ Φ : ∀ n n' : FloerVertex X f s, n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup,
      (∀ n n' m, IsMoveComposite n n' m ↔ m = Φ n n') ∧ IsTransitiveSystem Φ ∧
        floerModule f s = compatibleFamilies Φ ∧
        ∀ n, Function.Bijective fun x : floerModule f s => x.1 n := by
  choose Φ hΦ using hjoin
  have hiff : ∀ n n' m, IsMoveComposite n n' m ↔ m = Φ n n' := fun n n' m =>
    ⟨fun h => huniq n n' m _ h (hΦ n n'), fun h => h ▸ hΦ n n'⟩
  have hrefl : ∀ n, Φ n n = LinearEquiv.refl _ _ := fun n => ((hiff n n _).1 (.refl n)).symm
  have htrans : ∀ n n' n'', (Φ n n').trans (Φ n' n'') = Φ n n'' := fun n n' n'' =>
    (hiff n n'' _).1 ((hΦ n n').trans (hΦ n' n''))
  have hmod : floerModule f s = compatibleFamilies Φ := by
    refine SetLike.ext fun x => ⟨fun h => ?_, fun h => ?_⟩
    · intro n n'
      exact h n n' _ (hΦ n n')
    · intro n n' m hm
      rw [(hiff n n' m).1 hm]
      exact h n n'
  refine ⟨Φ, hiff, ⟨hrefl, htrans⟩, hmod, fun n => ⟨fun x y h => Subtype.ext (funext fun k => ?_),
    fun v => ?_⟩⟩
  · have h' : x.1 n = y.1 n := h
    rw [← x.2 n k _ (hΦ n k), ← y.2 n k _ (hΦ n k), h']
  · refine ⟨⟨fun k => Φ n k v, ?_⟩, ?_⟩
    · rw [hmod]
      exact fun k k' => LinearEquiv.congr_fun (htrans n k k') v
    · show Φ n n v = v
      rw [hrefl]
      rfl

end FloerAnalysis

end
