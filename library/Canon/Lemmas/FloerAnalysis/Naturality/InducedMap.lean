/-
The maps of Floer modules induced by based diffeomorphisms, from the canonical isomorphisms.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.IsotopyPushforward
import Canon.Lemmas.FloerAnalysis.Naturality.PushMoves

/-!
# Maps induced by based diffeomorphisms

Suppose the composites along paths of edges are canonical isomorphisms.  Then the tautological
map to any image of a vertex is the isomorphism to the carried vertex followed by the canonical
one, so a based diffeomorphism induces exactly one map of Floer modules, functorially, and
isotopic diffeomorphisms induce the same map.

## Main definitions

* `FloerAnalysis.IsCanonicalSystem Φ`: every edge has a bijective map and the composites along
  paths are the `Φ n n'`, each projection of the module being bijective.

## Main results

* `FloerAnalysis.IsCanonicalSystem.exists_tautological`: the tautological isomorphisms.
* `FloerAnalysis.IsCanonicalSystem.existsUnique_isInducedMap`: the induced map.
* `FloerAnalysis.IsCanonicalSystem.isInducedMap_refl`,
  `FloerAnalysis.IsCanonicalSystem.isInducedMap_trans`,
  `FloerAnalysis.IsCanonicalSystem.isInducedMap_of_areIsotopic`: functoriality and invariance.
-/

open scoped Manifold ContDiff Polynomial
open Set HeegaardFloer Topology

noncomputable section

namespace FloerAnalysis

variable {X X' X'' : BasedThreeManifold} {f : Flavour} {s : X.SpinClass} {s' : X'.SpinClass}
  {s'' : X''.SpinClass}

/-- The isomorphisms `Φ` are the composites along the paths of edges, each edge having a bijective
map, and the module of the manifold has bijective projections. -/
structure IsCanonicalSystem
    (Φ : ∀ n n' : FloerVertex X f s, n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup) : Prop where
  /-- There is a vertex. -/
  nonempty : Nonempty (FloerVertex X f s)
  /-- Every edge has a bijective map. -/
  exists_map : ∀ (n n' : FloerVertex X f s) (μ : ElementaryMove n n'),
    ∃ m, μ.IsMap m ∧ Function.Bijective m
  /-- The composites are the isomorphisms `Φ`. -/
  composite_iff : ∀ (n n' : FloerVertex X f s)
    (m : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup), IsMoveComposite n n' m ↔ m = Φ n n'
  /-- The projections are bijective. -/
  bijective_eval : ∀ n, Function.Bijective fun x : floerModule f s => x.1 n

namespace IsCanonicalSystem

variable {Φ : ∀ n n' : FloerVertex X f s, n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup}
  {Φ' : ∀ n n' : FloerVertex X' f s', n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup}
  {Φ'' : ∀ n n' : FloerVertex X'' f s'', n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup}

/-- The members of the module respect the canonical isomorphisms. -/
theorem apply_eq (hΦ : IsCanonicalSystem Φ) (x : floerModule f s) (n n' : FloerVertex X f s) :
    Φ n n' (x.1 n) = x.1 n' :=
  x.2 n n' _ ((hΦ.composite_iff n n' _).2 rfl)

/-- For a diffeomorphism isotopic to the identity the tautological map is the canonical
isomorphism. -/
theorem isTautologicalMap_self (hΦ : IsCanonicalSystem Φ) {φ : BasedDiffeomorphism X X}
    (hφ : φ.IsIsotopicToId) {n n' : FloerVertex X f s} (h : n.IsImage φ n') :
    IsTautologicalMap φ f s s n.diagram n.path n'.diagram n'.path (Φ n n').toLinearMap := by
  obtain ⟨m, hm, hb⟩ := hΦ.exists_map n n' (.tautological n n' φ hφ h)
  have e := (hΦ.composite_iff n n' (LinearEquiv.ofBijective m hb)).1
    (.move (.tautological n n' φ hφ h) (LinearEquiv.ofBijective m hb) hm)
  rw [← e]
  exact hm

/-- The tautological map to an image is the isomorphism to the carried vertex followed by the
canonical one. -/
theorem exists_tautological (hΦ' : IsCanonicalSystem Φ') {d : BasedDiffeomorphism X X'}
    (hs : d.PushesForward s s') {n : FloerVertex X f s} {n' : FloerVertex X' f s'}
    (h : n.IsImage d n') :
    IsTautologicalMap d f s s' n.diagram n.path n'.diagram n'.path
      ((n.pushEquiv hs).trans (Φ' (n.push d hs) n')).toLinearMap := by
  have h' : (n.push d hs).IsImage (BasedDiffeomorphism.id X') n' :=
    (FloerVertex.isImage_push_iff hs).2 (by rwa [BasedDiffeomorphism.id_comp])
  have hm := IsTautologicalMap.comp_pushEquiv hs
    (hΦ'.isTautologicalMap_self (BasedDiffeomorphism.isIsotopicToId_id X') h')
  rwa [BasedDiffeomorphism.id_comp] at hm

/-- The isomorphisms to the carried vertices commute with the canonical isomorphisms. -/
theorem pushEquiv_apply (hΦ : IsCanonicalSystem Φ) (hΦ' : IsCanonicalSystem Φ')
    {d : BasedDiffeomorphism X X'} (hs : d.PushesForward s s') (n k : FloerVertex X f s)
    (x : n.floerGroup) :
    k.pushEquiv hs (Φ n k x) = Φ' (n.push d hs) (k.push d hs) (n.pushEquiv hs x) := by
  rw [← (hΦ'.composite_iff _ _ _).1 (((hΦ.composite_iff n k _).2 rfl).push hs),
    FloerVertex.pushIso_pushEquiv]

/-- **A based diffeomorphism induces exactly one map of the Floer modules.** -/
theorem existsUnique_isInducedMap (hΦ : IsCanonicalSystem Φ) (hΦ' : IsCanonicalSystem Φ')
    {d : BasedDiffeomorphism X X'} (hs : d.PushesForward s s') :
    ∃! F : floerModule f s ≃ₗ[(ZMod 2)[X]] floerModule f s', IsInducedMap d F := by
  obtain ⟨n₀⟩ := hΦ.nonempty
  let p : floerModule f s ≃ₗ[(ZMod 2)[X]] n₀.floerGroup :=
    LinearEquiv.ofBijective ((LinearMap.proj n₀).comp (floerModule f s).subtype)
      (hΦ.bijective_eval n₀)
  let p' : floerModule f s' ≃ₗ[(ZMod 2)[X]] (n₀.push d hs).floerGroup :=
    LinearEquiv.ofBijective ((LinearMap.proj (n₀.push d hs)).comp (floerModule f s').subtype)
      (hΦ'.bijective_eval (n₀.push d hs))
  refine ⟨(p.trans (n₀.pushEquiv hs)).trans p'.symm, ?_, fun G hG => ?_⟩
  swap
  · refine LinearEquiv.ext fun x => (hΦ'.bijective_eval (n₀.push d hs)).1 ?_
    refine (hG.2.2 x n₀ _ _ (n₀.isTautologicalMap_pushEquiv hs)).trans ?_
    exact (p'.apply_symm_apply _).symm
  refine ⟨hs, fun n => ⟨_, _, n.isTautologicalMap_pushEquiv hs⟩, fun x n n' m hm => ?_⟩
  obtain ⟨-, htr⟩ := id hm
  obtain ⟨h, hh, -⟩ := htr
  rw [hm.unique (hΦ'.exists_tautological hs ⟨h, hh⟩)]
  set y := ((p.trans (n₀.pushEquiv hs)).trans p'.symm) x
  have hy : y.1 (n₀.push d hs) = n₀.pushEquiv hs (x.1 n₀) := p'.apply_symm_apply _
  show y.1 n' = Φ' (n.push d hs) n' (n.pushEquiv hs (x.1 n))
  rw [← hΦ.apply_eq x n₀ n, hΦ.pushEquiv_apply hΦ' hs, ← hy, hΦ'.apply_eq, hΦ'.apply_eq]

/-- The identity induces the identity. -/
theorem isInducedMap_refl (hΦ : IsCanonicalSystem Φ) {d : BasedDiffeomorphism X X}
    (hd : ∀ p, d p = p) : IsInducedMap d (LinearEquiv.refl _ (floerModule f s)) := by
  obtain rfl : d = BasedDiffeomorphism.id X := BasedDiffeomorphism.ext hd
  have hs := BasedDiffeomorphism.pushesForward_id s
  refine ⟨hs, fun n => ⟨_, _, n.isTautologicalMap_pushEquiv hs⟩, fun x n n' m hm => ?_⟩
  obtain ⟨-, h, hh, -⟩ := id hm
  rw [hm.unique (hΦ.isTautologicalMap_self (BasedDiffeomorphism.isIsotopicToId_id X) ⟨h, hh⟩)]
  exact (hΦ.apply_eq x n n').symm

/-- The composite of induced maps is induced by the composite. -/
theorem isInducedMap_trans (hΦ'' : IsCanonicalSystem Φ'') {d : BasedDiffeomorphism X X'}
    {e : BasedDiffeomorphism X' X''} {c : BasedDiffeomorphism X X''} (hc : ∀ p, c p = e (d p))
    {F : floerModule f s ≃ₗ[(ZMod 2)[X]] floerModule f s'}
    {G : floerModule f s' ≃ₗ[(ZMod 2)[X]] floerModule f s''}
    (hF : IsInducedMap d F) (hG : IsInducedMap e G) : IsInducedMap c (F.trans G) := by
  obtain rfl : c = e.comp d := BasedDiffeomorphism.ext hc
  refine ⟨hF.1.comp hG.1, fun n => ⟨_, _, n.isTautologicalMap_pushEquiv (hF.1.comp hG.1)⟩,
    fun x n n' m hm => ?_⟩
  obtain ⟨-, h, hh, -⟩ := id hm
  have hi := hΦ''.exists_tautological hG.1 ((FloerVertex.isImage_push_iff hF.1).2 ⟨h, hh⟩)
  rw [hm.unique (IsTautologicalMap.comp_pushEquiv hF.1 hi)]
  show (G (F x)).1 n' = _
  rw [hG.2.2 (F x) _ n' _ hi, hF.2.2 x n _ _ (n.isTautologicalMap_pushEquiv hF.1)]
  rfl

/-- **Isotopic diffeomorphisms induce the same map.** -/
theorem isInducedMap_of_areIsotopic (hΦ' : IsCanonicalSystem Φ')
    {d d' : BasedDiffeomorphism X X'} (hdd : d.AreIsotopic d')
    {F : floerModule f s ≃ₗ[(ZMod 2)[X]] floerModule f s'} (hF : IsInducedMap d F) :
    IsInducedMap d' F := by
  have hs := hdd.pushesForward hF.1
  refine ⟨hs, fun n => ⟨_, _, n.isTautologicalMap_pushEquiv hs⟩, fun x n n' m hm => ?_⟩
  obtain ⟨-, h, hh, -⟩ := id hm
  have hd' : (d'.comp d.inv).comp d = d' :=
    BasedDiffeomorphism.ext fun p => congrArg d' (d.inv_apply_apply p)
  have hi := hΦ'.isTautologicalMap_self (BasedDiffeomorphism.isIsotopicToId_comp_inv hdd)
    ((FloerVertex.isImage_push_iff hF.1).2 (show n.IsImage _ n' by rw [hd']; exact ⟨h, hh⟩))
  have hm' := IsTautologicalMap.comp_pushEquiv hF.1 hi
  rw [hd'] at hm'
  rw [hm.unique hm', ← hΦ'.apply_eq (F x) (n.push d hF.1) n',
    hF.2.2 x n _ _ (n.isTautologicalMap_pushEquiv hF.1)]
  rfl

end IsCanonicalSystem

end FloerAnalysis

end
