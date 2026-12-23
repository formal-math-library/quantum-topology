/-
Maps of the modules of systems as maps of the modules of based manifolds.
-/
import Canon.Lemmas.FloerAnalysis.CobordismMaps.TwoHandle.SystemMap

/-!
# Maps on the module of all structures

When the composites along paths of edges are the isomorphisms of a system, the module of the
system is that of the manifold.  So a map of the modules of two such systems is a map of the
modules of the two manifolds; composites, identities and exact sequences are kept.  A flavour of
the single level `0` is the hat flavour.

## Main definitions

* `FloerAnalysis.TwoHandle.canonicalEquiv`: the identification of the modules.
* `FloerAnalysis.TwoHandle.canonicalMap`: the map of the modules of the manifolds.

## Main results

* `FloerAnalysis.TwoHandle.canonicalMap_comp`, `canonicalMap_id`, `exact_canonicalMap`.
* `FloerAnalysis.TwoHandle.eq_hat_of_levels`: the hat flavour.
-/

noncomputable section

open scoped Polynomial DirectSum
open HeegaardFloer

namespace FloerAnalysis.TwoHandle

/-- A flavour of the single level `0` is the hat flavour. -/
theorem eq_hat_of_levels {f : Flavour} (hf : f.levels = {0}) : f = Flavour.hat := by
  obtain ⟨L, hL⟩ := f
  subst hf
  rfl

variable {f : Flavour} {X X' X'' : BasedThreeManifold}
  {Φ : ∀ (s : X.SpinClass) (n n' : FloerVertex X f s),
    n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup}
  {Φ' : ∀ (s : X'.SpinClass) (n n' : FloerVertex X' f s),
    n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup}
  {Φ'' : ∀ (s : X''.SpinClass) (n n' : FloerVertex X'' f s),
    n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup}
  (hc : ∀ (s : X.SpinClass) (n n' : FloerVertex X f s) m, IsMoveComposite n n' m ↔ m = Φ s n n')
  (hc' : ∀ (s : X'.SpinClass) (n n' : FloerVertex X' f s) m,
    IsMoveComposite n n' m ↔ m = Φ' s n n')
  (hc'' : ∀ (s : X''.SpinClass) (n n' : FloerVertex X'' f s) m,
    IsMoveComposite n n' m ↔ m = Φ'' s n n')

/-- The module of the systems is that of the manifold. -/
def canonicalEquiv : (⨁ s, compatibleFamilies (Φ s)) ≃ₗ[(ZMod 2)[X]] totalModule X f :=
  DFinsupp.mapRange.linearEquiv fun s =>
    LinearEquiv.ofEq _ _ (le_antisymm (fun _ hx n n' m hm => (hc s n n' m).1 hm ▸ hx n n')
      fun _ hx n n' => hx n n' _ ((hc s n n' _).2 rfl))

/-- A map of the modules of the systems as a map of the modules of the manifolds. -/
def canonicalMap
    (F : (⨁ s, compatibleFamilies (Φ s)) →ₗ[(ZMod 2)[X]] ⨁ s, compatibleFamilies (Φ' s)) :
    totalModule X f →ₗ[(ZMod 2)[X]] totalModule X' f :=
  (canonicalEquiv hc').toLinearMap ∘ₗ F ∘ₗ (canonicalEquiv hc).symm.toLinearMap

/-- Composites. -/
theorem canonicalMap_comp
    (F : (⨁ s, compatibleFamilies (Φ s)) →ₗ[(ZMod 2)[X]] ⨁ s, compatibleFamilies (Φ' s))
    (G : (⨁ s, compatibleFamilies (Φ' s)) →ₗ[(ZMod 2)[X]] ⨁ s, compatibleFamilies (Φ'' s)) :
    canonicalMap hc' hc'' G ∘ₗ canonicalMap hc hc' F = canonicalMap hc hc'' (G ∘ₗ F) :=
  LinearMap.ext fun _ =>
    congrArg (fun y => canonicalEquiv hc'' (G y)) ((canonicalEquiv hc').symm_apply_apply _)

/-- The identity. -/
theorem canonicalMap_id : canonicalMap hc hc LinearMap.id = LinearMap.id :=
  LinearMap.ext fun x => (canonicalEquiv hc).apply_symm_apply x

/-- Exact sequences. -/
theorem exact_canonicalMap
    {F : (⨁ s, compatibleFamilies (Φ s)) →ₗ[(ZMod 2)[X]] ⨁ s, compatibleFamilies (Φ' s)}
    {G : (⨁ s, compatibleFamilies (Φ' s)) →ₗ[(ZMod 2)[X]] ⨁ s, compatibleFamilies (Φ'' s)}
    (h : Function.Exact F G) :
    Function.Exact (canonicalMap hc hc' F) (canonicalMap hc' hc'' G) := fun y => by
  refine ((canonicalEquiv hc'').map_eq_zero_iff).trans ((h _).trans
    ⟨fun ⟨a, ha⟩ => ⟨canonicalEquiv hc a, ?_⟩, fun ⟨x, hx⟩ => ?_⟩)
  · exact (congrArg (fun z => canonicalEquiv hc' (F z))
      ((canonicalEquiv hc).symm_apply_apply a)).trans
        ((congrArg (canonicalEquiv hc') ha).trans ((canonicalEquiv hc').apply_symm_apply y))
  · exact ⟨(canonicalEquiv hc).symm x, ((canonicalEquiv hc').symm_apply_apply _).symm.trans
      (congrArg (canonicalEquiv hc').symm hx)⟩

end FloerAnalysis.TwoHandle

end
