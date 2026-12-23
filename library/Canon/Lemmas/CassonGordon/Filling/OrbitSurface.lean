/-
The orbit surface of a free action and a map to the circle with a root upstairs.
-/
import Canon.Lemmas.CassonGordon.Filling.CharacterRoot
import Canon.Lemmas.Covering.SemilocallySimplyConnectedCorners
import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Lemmas.Manifold.Orientation.Transport
import Canon.Lemmas.Manifold.QuotientManifold
import Canon.Lemmas.Surface.FirstHomology
import Canon.Lemmas.Surface.PuncturedBorderedType

/-!
# Orbit surfaces of free actions

A finite commutative group acting freely on a closed oriented smooth surface by maps that preserve
the orientation has a closed oriented orbit surface.  For a character with values in the `N`-th
roots of unity some smooth map of the orbit surface to the circle has an `N`-th root upstairs
which transforms by the character.

## Main results

* `Knot.CassonGordon.exists_orbitSurface_root`.
-/

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

noncomputable section

namespace Knot.CassonGordon

/-- Every component of a closed oriented surface is a closed surface of some genus. -/
theorem exists_isOfType_connectedComponent {Q : Type} [TopologicalSpace Q] [T2Space Q]
    [CompactSpace Q] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Q] [IsManifold (𝓡 2) ∞ Q]
    (oQ : Manifold.Orientation (𝓡 2) Q) (q : Q) :
    ∃ g : ℕ, Surface.IsOfType (connectedComponent q) g 0 0 := by
  let Φ := Manifold.OverHalfSpace.diffeomorph 2 Q ∞
  obtain ⟨oK, -⟩ :=
    (Manifold.Orientation.existsUnique_preserves_diffeomorph (n := ∞) (by simp) oQ Φ).exists
  have : T2Space (Manifold.OverHalfSpace 2 Q) := Φ.toHomeomorph.t2Space
  have : CompactSpace (Manifold.OverHalfSpace 2 Q) := Φ.toHomeomorph.compactSpace
  obtain ⟨g, hg⟩ := Surface.exists_isOfType_connectedComponent_of_boundary_eq_empty oK
    ModelWithCorners.Boundaryless.boundary_eq_empty (Φ.toHomeomorph q)
  have himg : Φ.toHomeomorph '' connectedComponent q =
      connectedComponent (Φ.toHomeomorph q) := by
    rw [← connectedComponentIn_univ, ← connectedComponentIn_univ,
      Φ.toHomeomorph.image_connectedComponentIn (mem_univ q), image_univ,
      Φ.toHomeomorph.surjective.range_eq]
  exact ⟨g, hg.of_homeomorph
    ((Homeomorph.setCongr himg).symm.trans (Φ.toHomeomorph.image (connectedComponent q)).symm)⟩

variable {G : Type} [CommGroup G] [Finite G] {F : Type} [TopologicalSpace F] [T2Space F]
  [CompactSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]
  [MulAction G F] [ContinuousConstSMul G F]

/-- **The orbit surface of a free action, with a root of a map to the circle.** -/
theorem exists_orbitSurface_root (hsm : ∀ g : G, ContMDiff (𝓡 2) (𝓡 2) ∞ (g • · : F → F))
    (hfree : ∀ (g : G) (a : F), g • a = a → g = 1) (oF : Manifold.Orientation (𝓡 2) F)
    (hor : ∀ g : G, oF.Preserves oF (g • · : F → F)) (χ : G →* Circle) {N : ℕ} [NeZero N]
    (hN : ∀ g, χ g ^ N = 1) :
    ∃ (Q : Type) (_ : TopologicalSpace Q) (_ : T2Space Q) (_ : CompactSpace Q)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) Q) (_ : IsManifold (𝓡 2) ∞ Q)
      (oQ : Manifold.Orientation (𝓡 2) Q) (π : F → Q) (u : Q → Circle) (z : C(F, Circle)),
      IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ π ∧ IsQuotientCoveringMap π G ∧ oF.Preserves oQ π ∧
        ContMDiff (𝓡 2) (𝓡 1) ∞ u ∧ (∀ (g : G) a, z (g • a) = χ g * z a) ∧
        ∀ a, z a ^ N = u (π a) := by
  classical
  have : IsCancelSMul G F := ⟨fun g h a (hgh : g • a = h • a) =>
    (inv_mul_eq_one.1 (hfree (g⁻¹ * h) a (by rw [mul_smul, ← hgh, inv_smul_smul])))⟩
  have : LocallyCompactSpace F := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 2)) F
  let Q := MulAction.orbitRel.Quotient G F
  let π : F → Q := Quotient.mk (MulAction.orbitRel G F)
  have : IsManifold (𝓡 2) ∞ Q := MulAction.isManifold_orbitRelQuotient hsm
  have hloc : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ π := MulAction.isLocalDiffeomorph_quotientMk hsm
  have hcov : IsQuotientCoveringMap π G :=
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
  have hsurj : Surjective π := Quotient.mk_surjective
  have : CompactSpace Q := Quotient.compactSpace
  obtain ⟨oQ, hoQ, -⟩ := Manifold.Orientation.existsUnique_preserves_of_isLocalDiffeomorph
    (by simp) oF hloc hsurj fun x y h => by
      obtain ⟨g, hg⟩ := hcov.apply_eq_iff_mem_orbit.1 h.symm
      exact ⟨(g • ·), hg, .of_forall fun w => hcov.map_smul g,
        (hsm g x).mdifferentiableAt (by simp), hor g x⟩
  have : LocallyConnectedSpace Q :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) Q
  -- one component at a time
  have hpart : ∀ q : Q, ∃ (u : C(connectedComponent q, Circle))
      (z : C(π ⁻¹' connectedComponent q, Circle)),
      ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ (fun x : (⟨connectedComponent q, isOpen_connectedComponent⟩ :
        Opens Q) => (u x : ℂ)) ∧
      (∀ (g : G) (a : F) (ha : π a ∈ connectedComponent q) (hga : π (g • a) ∈ connectedComponent q),
        z ⟨g • a, hga⟩ = χ g * z ⟨a, ha⟩) ∧
      ∀ (a : F) (ha : π a ∈ connectedComponent q), z ⟨a, ha⟩ ^ N = u ⟨π a, ha⟩ := by
    intro q
    let Q₀ : Opens Q := ⟨connectedComponent q, isOpen_connectedComponent⟩
    obtain ⟨γ, hγ⟩ := exists_isOfType_connectedComponent oQ q
    let F₀ : SubMulAction G F :=
      { carrier := π ⁻¹' connectedComponent q
        smul_mem' := fun g a ha => by
          show π (g • a) ∈ connectedComponent q
          rwa [hcov.map_smul g] }
    have hF₀o : IsOpen (π ⁻¹' connectedComponent q) :=
      isOpen_connectedComponent.preimage hcov.continuous
    have : ContinuousConstSMul G F₀ := ⟨fun g =>
      ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _⟩
    have : LocallyPathConnectedSpace F :=
      ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) F
    have : LocallyPathConnectedSpace F₀ := hF₀o.locallyPathConnectedSpace
    have : IsCancelSMul G F₀ := ⟨fun g h a hgh =>
      IsCancelSMul.right_cancel _ _ (a : F) (congrArg Subtype.val hgh)⟩
    have : CompactSpace Q₀ := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
    have : PathConnectedSpace Q₀ := hγ.pathConnectedSpace
    have : LocallyPathConnectedSpace Q₀ := hγ.locallyPathConnectedSpace
    have hsl : SemilocallySimplyConnected Q₀ :=
      ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡 2) Q₀
    let π₀ : F₀ → Q₀ := (connectedComponent q).restrictPreimage π
    have hcov₀ : IsQuotientCoveringMap π₀ G :=
      { toIsQuotientMap :=
          (hcov.toIsQuotientMap.restrictPreimage_isOpen isOpen_connectedComponent)
        continuous_const_smul := fun g => continuous_const_smul g
        apply_eq_iff_mem_orbit := fun {a b} => by
          refine Subtype.ext_iff.trans (hcov.apply_eq_iff_mem_orbit.trans ?_)
          constructor
          · rintro ⟨g, hg⟩
            exact ⟨g, Subtype.ext hg⟩
          · rintro ⟨g, hg⟩
            exact ⟨g, congrArg Subtype.val hg⟩
        disjoint := fun a => by
          obtain ⟨U, hU, hd⟩ := hcov.disjoint (a : F)
          refine ⟨Subtype.val ⁻¹' U, continuous_subtype_val.continuousAt.preimage_mem_nhds hU,
            fun g hne => hd g ?_⟩
          obtain ⟨_, ⟨b, hb, rfl⟩, hb'⟩ := hne
          exact ⟨_, ⟨b, hb, rfl⟩, hb'⟩ }
    obtain ⟨e⟩ := hγ.nonempty_addEquiv_abelianization_of_closed
      (⟨q, mem_connectedComponent⟩ : connectedComponent q)
    obtain ⟨u, hu, z, hz, hzN⟩ := exists_circle_root_of_addEquiv (I := 𝓡 2) (Q := Q₀) hsl
      (q₀ := ⟨q, mem_connectedComponent⟩) e hcov₀ χ hN
    exact ⟨u, z, hu, fun g a ha _ => hz g ⟨a, ha⟩, fun a ha => hzN ⟨a, ha⟩⟩
  choose u z hu hz hzN using hpart
  let mk : ConnectedComponents Q → Q := Function.surjInv ConnectedComponents.surjective_coe
  have hmk : ∀ x : Q, x ∈ connectedComponent (mk (ConnectedComponents.mk x)) := fun x => by
    have h := ConnectedComponents.coe_eq_coe.1
      (Function.surjInv_eq ConnectedComponents.surjective_coe (ConnectedComponents.mk x))
    rw [h]
    exact mem_connectedComponent
  let U : Q → Circle := fun x => u (mk (ConnectedComponents.mk x)) ⟨x, hmk x⟩
  let Z : F → Circle := fun a => z (mk (ConnectedComponents.mk (π a))) ⟨a, hmk (π a)⟩
  have hU : ∀ (c : ConnectedComponents Q) (x : Q) (hx : x ∈ connectedComponent (mk c)),
      U x = u (mk c) ⟨x, hx⟩ := fun c x hx => by
    have hc : ConnectedComponents.mk x = c := by
      rw [ConnectedComponents.coe_eq_coe'.2 hx,
        Function.surjInv_eq ConnectedComponents.surjective_coe]
    subst hc
    rfl
  have hZ : ∀ (c : ConnectedComponents Q) (a : F) (ha : π a ∈ connectedComponent (mk c)),
      Z a = z (mk c) ⟨a, ha⟩ := fun c a ha => by
    have hc : ConnectedComponents.mk (π a) = c := by
      rw [ConnectedComponents.coe_eq_coe'.2 ha,
        Function.surjInv_eq ConnectedComponents.surjective_coe]
    subst hc
    rfl
  have hUs : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ (fun x => (U x : ℂ)) := fun x => by
    let V : Opens Q := ⟨connectedComponent (mk (ConnectedComponents.mk x)),
      isOpen_connectedComponent⟩
    refine (contMDiffAt_subtype_iff (U := V) (x := ⟨x, hmk x⟩)).1 ?_
    refine ((hu (mk (ConnectedComponents.mk x))) ⟨x, hmk x⟩).congr_of_eventuallyEq ?_
    exact .of_forall fun w => congrArg (fun t : Circle => (t : ℂ)) (hU _ w w.2)
  have hZc : Continuous Z := continuous_iff_continuousAt.2 fun a => by
    have ho : IsOpen (π ⁻¹' connectedComponent (mk (ConnectedComponents.mk (π a)))) :=
      isOpen_connectedComponent.preimage hcov.continuous
    refine ContinuousOn.continuousAt ?_ (ho.mem_nhds (hmk (π a)))
    rw [continuousOn_iff_continuous_domRestrict]
    convert (z (mk (ConnectedComponents.mk (π a)))).continuous using 1
    funext w
    exact hZ _ w w.2
  refine ⟨Q, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, oQ, π, U,
    ⟨Z, hZc⟩, hloc, hcov, hoQ, hUs.codRestrict_sphere (fun x => (U x).2), fun g a => ?_,
    fun a => ?_⟩
  · show Z (g • a) = χ g * Z a
    rw [hZ (ConnectedComponents.mk (π a)) (g • a) (by rw [hcov.map_smul g]; exact hmk (π a))]
    exact hz _ g a (hmk (π a)) _
  · exact hzN _ a (hmk (π a))

end Knot.CassonGordon
