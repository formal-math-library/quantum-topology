/-
Maps between the modules of transitive systems read at chosen vertices.
-/
import Canon.FloerAnalysis.Naturality.System
import Mathlib.Algebra.Exact.Basic

/-!
# Maps read at the vertices of the systems

In a transitive system the module of compatible families is the group at any vertex.  So a map
between the sums, over all `Spin^c` structures, of the groups at chosen vertices gives a map of
the modules of all structures, and two such maps that correspond under the isomorphisms of the
systems give the same one.  In this way the triangle map of a subordinate triple is read as a
map of the systems.

## Main definitions

* `FloerAnalysis.TwoHandle.evalEquiv`: the value at a vertex.
* `FloerAnalysis.TwoHandle.totalEvalEquiv`: the values at one vertex for each structure.
* `FloerAnalysis.TwoHandle.systemMap`: the map of the modules read at chosen vertices.

## Main results

* `FloerAnalysis.TwoHandle.systemMap_eq_of_intertwines`: independence of the vertices.
* `FloerAnalysis.TwoHandle.systemMap_id`, `systemMap_comp`, `exact_systemMap`: identities,
  composites and exact sequences are kept.
-/

noncomputable section

open scoped Polynomial DirectSum
open HeegaardFloer

namespace FloerAnalysis.TwoHandle

variable {f : Flavour} {X X' X'' : BasedThreeManifold}
  {Φ : ∀ (s : X.SpinClass) (n n' : FloerVertex X f s),
    n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup}
  {Φ' : ∀ (s : X'.SpinClass) (n n' : FloerVertex X' f s),
    n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup}
  {Φ'' : ∀ (s : X''.SpinClass) (n n' : FloerVertex X'' f s),
    n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup}

/-- The value at a vertex, an isomorphism from the module of a transitive system. -/
def evalEquiv {s : X.SpinClass} (h : IsTransitiveSystem (Φ s)) (n : FloerVertex X f s) :
    compatibleFamilies (Φ s) ≃ₗ[(ZMod 2)[X]] n.floerGroup where
  toFun x := x.1 n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨fun a => Φ s n a v, fun a b => by rw [← LinearEquiv.trans_apply, h.2]⟩
  left_inv x := Subtype.ext (funext fun a => x.2 n a)
  right_inv v := by
    show Φ s n n v = v
    rw [h.1, LinearEquiv.refl_apply]

/-- Two values of one family differ by the isomorphism of the system. -/
theorem evalEquiv_trans {s : X.SpinClass} (h : IsTransitiveSystem (Φ s))
    (n n' : FloerVertex X f s) (x : compatibleFamilies (Φ s)) :
    Φ s n n' (evalEquiv h n x) = evalEquiv h n' x :=
  x.2 n n'

variable (hΦ : ∀ s, IsTransitiveSystem (Φ s)) (hΦ' : ∀ s, IsTransitiveSystem (Φ' s))
  (hΦ'' : ∀ s, IsTransitiveSystem (Φ'' s))
  (n m : ∀ s, FloerVertex X f s) (n' m' : ∀ s, FloerVertex X' f s)
  (n'' : ∀ s, FloerVertex X'' f s)

/-- The values at one vertex for each structure, on the module of all structures. -/
def totalEvalEquiv : (⨁ s, compatibleFamilies (Φ s)) ≃ₗ[(ZMod 2)[X]] ⨁ s, (n s).floerGroup :=
  DFinsupp.mapRange.linearEquiv fun s => evalEquiv (hΦ s) (n s)

/-- The isomorphisms of the systems between two choices of vertices. -/
def changeVertices (Φ : ∀ (s : X.SpinClass) (n n' : FloerVertex X f s),
      n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup) (n m : ∀ s, FloerVertex X f s) :
    (⨁ s, (n s).floerGroup) ≃ₗ[(ZMod 2)[X]] ⨁ s, (m s).floerGroup :=
  DFinsupp.mapRange.linearEquiv fun s => Φ s (n s) (m s)

/-- The values at two choices of vertices differ by the isomorphisms of the systems. -/
theorem changeVertices_totalEvalEquiv (x : (⨁ s, compatibleFamilies (Φ s))) :
    changeVertices Φ n m (totalEvalEquiv hΦ n x) = totalEvalEquiv hΦ m x :=
  DFinsupp.ext fun s => evalEquiv_trans (hΦ s) (n s) (m s) (x s)

/-- The map of the modules of the systems that is `F` at the chosen vertices. -/
def systemMap (F : (⨁ s, (n s).floerGroup) →ₗ[(ZMod 2)[X]] ⨁ s, (n' s).floerGroup) :
    (⨁ s, compatibleFamilies (Φ s)) →ₗ[(ZMod 2)[X]] (⨁ s, compatibleFamilies (Φ' s)) :=
  (totalEvalEquiv hΦ' n').symm.toLinearMap ∘ₗ F ∘ₗ (totalEvalEquiv hΦ n).toLinearMap

/-- The map is `F` at the chosen vertices. -/
theorem totalEvalEquiv_systemMap
    (F : (⨁ s, (n s).floerGroup) →ₗ[(ZMod 2)[X]] ⨁ s, (n' s).floerGroup) (x : (⨁ s, compatibleFamilies (Φ s))) :
    totalEvalEquiv hΦ' n' (systemMap hΦ hΦ' n n' F x) = F (totalEvalEquiv hΦ n x) :=
  (totalEvalEquiv hΦ' n').apply_symm_apply _

/-- **Independence of the vertices**: maps at two choices of vertices that correspond under the
isomorphisms of the systems give one map of the modules. -/
theorem systemMap_eq_of_intertwines
    {F : (⨁ s, (n s).floerGroup) →ₗ[(ZMod 2)[X]] ⨁ s, (n' s).floerGroup}
    {G : (⨁ s, (m s).floerGroup) →ₗ[(ZMod 2)[X]] ⨁ s, (m' s).floerGroup}
    (h : G ∘ₗ (changeVertices Φ n m).toLinearMap = (changeVertices Φ' n' m').toLinearMap ∘ₗ F) :
    systemMap hΦ hΦ' n n' F = systemMap hΦ hΦ' m m' G := by
  refine LinearMap.ext fun x => (totalEvalEquiv hΦ' m').injective ?_
  rw [totalEvalEquiv_systemMap, ← changeVertices_totalEvalEquiv hΦ' n' m',
    totalEvalEquiv_systemMap, ← changeVertices_totalEvalEquiv hΦ n m]
  exact (LinearMap.congr_fun h _).symm

/-- The identity at one choice of vertices gives the identity. -/
theorem systemMap_id : systemMap hΦ hΦ n n LinearMap.id = LinearMap.id :=
  LinearMap.ext fun x => (totalEvalEquiv hΦ n).symm_apply_apply x

/-- Composites give composites. -/
theorem systemMap_comp (F : (⨁ s, (n s).floerGroup) →ₗ[(ZMod 2)[X]] ⨁ s, (n' s).floerGroup)
    (G : (⨁ s, (n' s).floerGroup) →ₗ[(ZMod 2)[X]] ⨁ s, (n'' s).floerGroup) :
    systemMap hΦ' hΦ'' n' n'' G ∘ₗ systemMap hΦ hΦ' n n' F = systemMap hΦ hΦ'' n n'' (G ∘ₗ F) :=
  LinearMap.ext fun x => by
    refine (totalEvalEquiv hΦ'' n'').injective ?_
    simp only [LinearMap.comp_apply, totalEvalEquiv_systemMap]

/-- Exact sequences at the vertices give exact sequences of the modules. -/
theorem exact_systemMap {F : (⨁ s, (n s).floerGroup) →ₗ[(ZMod 2)[X]] ⨁ s, (n' s).floerGroup}
    {G : (⨁ s, (n' s).floerGroup) →ₗ[(ZMod 2)[X]] ⨁ s, (n'' s).floerGroup}
    (h : Function.Exact F G) :
    Function.Exact (systemMap hΦ hΦ' n n' F) (systemMap hΦ' hΦ'' n' n'' G) := by
  intro y
  rw [← (totalEvalEquiv hΦ'' n'').map_eq_zero_iff, totalEvalEquiv_systemMap, h _]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨(totalEvalEquiv hΦ n).symm x, (totalEvalEquiv hΦ' n').injective ?_⟩
    rw [totalEvalEquiv_systemMap, LinearEquiv.apply_symm_apply, hx]
  · rintro ⟨x, rfl⟩
    exact ⟨_, (totalEvalEquiv_systemMap hΦ hΦ' n n' F x).symm⟩

end FloerAnalysis.TwoHandle

end
