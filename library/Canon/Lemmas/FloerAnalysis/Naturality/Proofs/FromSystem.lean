/-
Naturality of Heegaard Floer homology from the canonical isomorphisms along paths of edges.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.CanonicalSystem
import Canon.Lemmas.FloerAnalysis.Naturality.CompositeLoops
import Canon.Lemmas.FloerAnalysis.Naturality.InducedMap
import Canon.Lemmas.FloerAnalysis.Naturality.MappingClass
import Canon.Lemmas.FloerAnalysis.Naturality.TransportIso

/-!
# Naturality from the system of a based manifold

Suppose that for every based manifold and `Spin^c` structure there is a vertex, every edge other
than a diffeomorphism isotopic to the identity, whose map is the tautological isomorphism, has
one map, an isomorphism, any two vertices are joined by paths and every loop at some vertex has
the identity as composite.  Then the composites form the canonical transitive system
and based diffeomorphisms act on the Floer modules functorially and invariantly under isotopy,
so the based mapping class group acts.

## Main results

* `FloerAnalysis.heegaard_floer_naturality_of_system`: naturality from the invariance of each
  based manifold.
-/

open scoped Manifold ContDiff Polynomial DirectSum

noncomputable section

namespace FloerAnalysis

open scoped Classical in
/-- **Naturality from the invariance of each based manifold.** -/
theorem heegaard_floer_naturality_of_system (f : HeegaardFloer.Flavour)
    (hmap : ∀ (X : BasedThreeManifold) (s : X.SpinClass) (n n' : FloerVertex X f s)
      (μ : ElementaryMove n n'), (∀ φ hφ tr, μ ≠ .tautological n n' φ hφ tr) →
      ∃ m, μ.IsMap m ∧ Function.Bijective m ∧ ∀ m', μ.IsMap m' → m' = m)
    (hjoin : ∀ (X : BasedThreeManifold) (s : X.SpinClass) (n n' : FloerVertex X f s),
      ∃ m, IsMoveComposite n n' m)
    (hloop : ∀ (X : BasedThreeManifold) (s : X.SpinClass), ∃ n₀ : FloerVertex X f s,
      ∀ m, IsMoveComposite n₀ n₀ m → m = LinearEquiv.refl _ _) :
    ∃ (Φ : ∀ (X : BasedThreeManifold) (s : SmoothEulerStructure (𝓡 3) X.carrier) (n n' : FloerVertex X f s),
          n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup),
      (∀ (X : BasedThreeManifold) (s : X.SpinClass),
        Nonempty (FloerVertex X f s) ∧
        (∀ (n n' : FloerVertex X f s) (μ : ElementaryMove n n'),
          ∃ m, μ.IsMap m ∧ Function.Bijective m ∧ ∀ m', μ.IsMap m' → m' = m) ∧
        (∀ (n n' : FloerVertex X f s) (m : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup),
          IsMoveComposite n n' m ↔ m = Φ X s n n') ∧
        IsTransitiveSystem (Φ X s) ∧
        floerModule f s = compatibleFamilies (Φ X s) ∧
        ∀ n, Function.Bijective fun x : floerModule f s => x.1 n) ∧
      (∀ (X X' : BasedThreeManifold) (d : BasedDiffeomorphism X X') (s : X.SpinClass),
        ∃! s' : X'.SpinClass, d.PushesForward s s') ∧
      (∀ (X X' : BasedThreeManifold) (d : BasedDiffeomorphism X X') (s : X.SpinClass) (s' : X'.SpinClass),
        d.PushesForward s s' →
        (∀ n : FloerVertex X f s,
          (∀ D' h, IsImageDiagram d.toDiffeomorph n.diagram D' h → D'.IsAdmissibleFor f s') ∧
          (∃ n' : FloerVertex X' f s', n.IsImage d n') ∧
          ∀ n' : FloerVertex X' f s', n.IsImage d n' →
              ∃ m : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup,
                IsTautologicalMap d f s s' n.diagram n.path n'.diagram n'.path m ∧
                Function.Bijective m) ∧
        ∃! F, IsInducedMap d (s := s) (s' := s') (f := f) F) ∧
      (∀ (X : BasedThreeManifold) (d : BasedDiffeomorphism X X) (s : X.SpinClass), (∀ p, d p = p) →
        IsInducedMap d (LinearEquiv.refl _ (floerModule f s))) ∧
      (∀ (X X' X'' : BasedThreeManifold) (d : BasedDiffeomorphism X X') (e : BasedDiffeomorphism X' X'')
          (c : BasedDiffeomorphism X X''), (∀ p, c p = e (d p)) →
        ∀ (s : X.SpinClass) (s' : X'.SpinClass) (s'' : X''.SpinClass)
          (F : floerModule f s ≃ₗ[(ZMod 2)[X]] floerModule f s')
          (G : floerModule f s' ≃ₗ[(ZMod 2)[X]] floerModule f s''),
          IsInducedMap d F → IsInducedMap e G → IsInducedMap c (F.trans G)) ∧
      (∀ (X X' : BasedThreeManifold) (d d' : BasedDiffeomorphism X X'), d.AreIsotopic d' →
        ∀ (s : X.SpinClass) (s' : X'.SpinClass)
          (F : floerModule f s ≃ₗ[(ZMod 2)[X]] floerModule f s'),
          IsInducedMap d F → IsInducedMap d' F) ∧
      ∀ X : BasedThreeManifold,
        (∃ A : Surface.Mod X.orientation {X.basepoint} →*
            (totalModule X f ≃ₗ[(ZMod 2)[X]] totalModule X f),
          ∀ (g : Surface.diffeoGroup X.orientation {X.basepoint})
            (d : BasedDiffeomorphism X X), (∀ p, d p = g.1 p) →
            ∀ (s s' : X.SpinClass)
              (F : floerModule f s ≃ₗ[(ZMod 2)[X]] floerModule f s'),
              IsInducedMap d F → ∀ x,
              A (QuotientGroup.mk g) (DirectSum.of (fun s => floerModule f s) s x) =
                DirectSum.of (fun s => floerModule f s) s' (F x)) ∧
        ∀ s : X.SpinClass, ∃ (S : Subgroup (Surface.Mod X.orientation {X.basepoint}))
          (A : S →* (floerModule f s ≃ₗ[(ZMod 2)[X]] floerModule f s)),
          ∀ (g : Surface.diffeoGroup X.orientation {X.basepoint})
            (d : BasedDiffeomorphism X X), (∀ p, d p = g.1 p) →
            (QuotientGroup.mk g ∈ S ↔ d.PushesForward s s) ∧
            ∀ hg F, IsInducedMap d F → A ⟨QuotientGroup.mk g, hg⟩ = F := by
  have hmap' : ∀ (X : BasedThreeManifold) (s : X.SpinClass) (n n' : FloerVertex X f s)
      (μ : ElementaryMove n n'),
      ∃ m, μ.IsMap m ∧ Function.Bijective m ∧ ∀ m', μ.IsMap m' → m' = m := by
    intro X s n n' μ
    by_cases h : ∀ φ hφ tr, μ ≠ .tautological n n' φ hφ tr
    · exact hmap X s n n' μ h
    push Not at h
    obtain ⟨φ, ⟨i, hi, hiso⟩, tr, rfl⟩ := h
    obtain rfl : i = BasedDiffeomorphism.id X := BasedDiffeomorphism.ext hi
    obtain ⟨m, hm, hb⟩ :=
      exists_isTautologicalMap (hiso.pushesForward (BasedDiffeomorphism.pushesForward_id s)) tr
    exact ⟨m, hm, hb, fun m' hm' => IsTautologicalMap.unique hm' hm⟩
  choose Φ hiff htrans hmod hbij using fun X s =>
    exists_canonical_of_joined (hjoin X s) fun _ _ _ _ h h' =>
      (hloop X s).elim fun _ hn₀ => IsMoveComposite.unique_of_loops (hjoin X s) hn₀ h h'
  have hne : ∀ (X : BasedThreeManifold) (s : X.SpinClass), Nonempty (FloerVertex X f s) :=
    fun X s => (hloop X s).elim fun n _ => ⟨n⟩
  have hpart := fun X s => And.intro (hne X s) (And.intro (hmap' X s)
    (And.intro (hiff X s) (And.intro (htrans X s) (And.intro (hmod X s) (hbij X s)))))
  have hΦ : ∀ X s, IsCanonicalSystem (Φ X s) := fun X s =>
    { nonempty := hne X s
      exists_map := fun n n' μ =>
        let ⟨m, hm, hb, _⟩ := hmap' X s n n' μ
        ⟨m, hm, hb⟩
      composite_iff := hiff X s
      bijective_eval := hbij X s }
  refine ⟨Φ, hpart, fun X X' d s => d.existsUnique_pushesForward s,
    fun X X' d s s' hs => ⟨fun n => ⟨fun D' h hh => hh.isAdmissibleFor hs n.isAdmissible,
      ⟨n.push d hs, n.isImage_push hs⟩, fun n' hn' => ⟨_, (hΦ X' s').exists_tautological hs hn',
        ((n.pushEquiv hs).trans (Φ X' s' (n.push d hs) n')).bijective⟩⟩,
      (hΦ X s).existsUnique_isInducedMap (hΦ X' s') hs⟩,
    fun X d s hd => (hΦ X s).isInducedMap_refl hd,
    fun X X' X'' d e c hc s s' s'' F G hF hG => (hΦ X'' s'').isInducedMap_trans hc hF hG,
    fun X X' d d' hdd s s' F hF => (hΦ X' s').isInducedMap_of_areIsotopic hdd hF, fun X => ?_⟩
  have hI : IsInducedFamily (R := (ZMod 2)[X]) (M := fun s : X.SpinClass => floerModule f s)
      fun d _ _ F => IsInducedMap d F :=
    { existsUnique := fun _ s s' hs => (hΦ X s).existsUnique_isInducedMap (hΦ X s') hs
      pushesForward := fun h => h.1
      comp := fun hF hG => (hΦ X _).isInducedMap_trans (fun _ => rfl) hF hG
      congr := fun hdd _ _ _ hF => (hΦ X _).isInducedMap_of_areIsotopic hdd hF }
  exact ⟨hI.exists_action, fun s => hI.exists_stabiliser_action s⟩

end FloerAnalysis

end
