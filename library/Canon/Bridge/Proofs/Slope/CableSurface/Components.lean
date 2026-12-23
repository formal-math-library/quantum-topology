import Canon.Bridge.Proofs.Slope.CableSurface.Glue
import Canon.Other.Proofs.Lemmas.Knot.CableSurface.Horizontal
import Canon.Other.Proofs.Lemmas.Knot.CableSurface.KnottedCompanion
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Basic
import Canon.Other.Proofs.Lemmas.Topology.FlowLevel

/-!
# The components of the level pair

In a connected space every component of a level set of a function that a flow turns meets every
non-empty invariant set. So every component of the level pair reaches the boundary torus of the
cable, and a continued surface has no sphere components when the line surface has none.

## Main results

* `Canon.FlowLevel.exists_mem_connectedComponent`
* `Canon.CableSurface.exists_innerTorus_mem_connectedComponent`
-/

noncomputable section

open Set Topology

namespace Canon

namespace FlowLevel

variable {X : Type*} [TopologicalSpace X] {φ : Flow ℝ X} {h : C(X, Circle)} {v : Circle} {c : ℝ}

/-- In a connected space every component of a level set meets every non-empty invariant set. -/
theorem exists_mem_connectedComponent [PreconnectedSpace X] [LocallyConnectedSpace (h ⁻¹' {v})]
    (hc : c ≠ 0) (hφ : ∀ t x, h (φ t x) = Circle.exp (c * t) * h x) {A : Set X}
    (hA : ∀ t, ∀ x ∈ A, φ t x ∈ A) (hne : A.Nonempty) (y : h ⁻¹' {v}) :
    ∃ y' ∈ connectedComponent y, (y' : X) ∈ A := by
  set Φ : (h ⁻¹' {v}) × ℝ → X := fun z => φ z.2 z.1
  have cov : IsCoveringMap Φ := isCoveringMap_flow hc hφ
  set W := Φ '' (connectedComponent y ×ˢ univ) with hW
  have hopen : ∀ z : h ⁻¹' {v}, IsOpen (Φ '' (connectedComponent z ×ˢ univ)) := fun z =>
    cov.isOpenMap _ (isOpen_connectedComponent.prod isOpen_univ)
  have hdisj : ∀ z, (Φ '' (connectedComponent z ×ˢ univ) ∩ W).Nonempty → ∀ s, φ s z ∈ W := by
    rintro z ⟨_, ⟨⟨a, t⟩, ⟨ha, -⟩, rfl⟩, ⟨b, s⟩, ⟨hb, -⟩, e⟩ r
    have hab : φ (t - s) (a : X) = b := by
      have e' : φ (-s) (φ s (b : X)) = φ (-s) (φ t (a : X)) := congrArg (φ (-s)) e
      rw [← φ.map_add, ← φ.map_add, neg_add_cancel, φ.map_zero_apply] at e'
      rw [sub_eq_neg_add]
      exact e'.symm
    have hu : Circle.exp (c * (t - s)) = 1 := by
      have e' := congrArg h hab
      rwa [hφ, show h (a : X) = v from a.2, show h (b : X) = v from b.2, mul_eq_right] at e'
    let g : h ⁻¹' {v} → h ⁻¹' {v} := fun x => ⟨φ (t - s) x, by
      rw [mem_preimage, mem_singleton_iff, hφ, hu, one_mul]
      exact x.2⟩
    have hg : Continuous g :=
      (φ.continuous continuous_const continuous_subtype_val).subtype_mk _
    have hgz : g z ∈ connectedComponent y := by
      rw [connectedComponent_eq hb]
      exact ((isPreconnected_connectedComponent (x := z)).image g hg.continuousOn
        ).subset_connectedComponent ⟨a, ha, Subtype.ext hab⟩ ⟨z, mem_connectedComponent, rfl⟩
    refine ⟨(g z, r - (t - s)), ⟨hgz, trivial⟩, ?_⟩
    show φ _ (φ _ _) = _
    rw [← φ.map_add, sub_add_cancel]
  have hclosed : IsClosed W := by
    refine ⟨isOpen_iff_forall_mem_open.2 fun x hx => ?_⟩
    by_cases hr : x ∈ range Φ
    · obtain ⟨⟨z, t⟩, rfl⟩ := hr
      refine ⟨_, fun w hw hwW => hx (hdisj z ⟨w, hw, hwW⟩ t), hopen z,
        ⟨(z, t), ⟨mem_connectedComponent, trivial⟩, rfl⟩⟩
    · refine ⟨(range Φ)ᶜ, compl_subset_compl.2 (image_subset_range _ _), ?_, hr⟩
      rw [isOpen_compl_iff]
      refine ⟨isOpen_iff_forall_mem_open.2 fun x hx => ?_⟩
      obtain ⟨-, U, hxU, hU, -, H, -⟩ := cov x
      refine ⟨U, ?_, hU, hxU⟩
      rintro _ hu ⟨w, rfl⟩
      exact hx ⟨_, (H ⟨w, hu⟩).2.2⟩
  obtain ⟨a, ha⟩ := hne
  have huniv : W = univ := IsClopen.eq_univ ⟨hclosed, hopen y⟩
    ⟨_, (y, 0), ⟨mem_connectedComponent, trivial⟩, rfl⟩
  obtain ⟨⟨y', t⟩, ⟨hy', -⟩, e⟩ := huniv.ge (mem_univ a)
  refine ⟨y', hy', ?_⟩
  have := hA (-t) a ha
  rwa [← e, ← φ.map_add, neg_add_cancel, φ.map_zero_apply] at this

end FlowLevel

namespace CableSurface

variable {p : ℤ} {q : ℕ} {k : ℤ} {m : ℕ}

/-- Every component of the level pair meets the boundary torus of the cable. -/
theorem exists_innerTorus_mem_connectedComponent (hq : 1 ≤ q) (hpq : IsCoprime p (q : ℤ))
    (hk : k ≠ 0) (y : levelPair p q k m) :
    ∃ y' ∈ connectedComponent y, (y' : space p q) ∈ range (innerTorus hq) := by
  have := (isTopologicalManifoldWithBoundary_level (p := p) hq hpq
    (mul_ne_zero (two_ne_zero (α := ℤ)) hk) (2 * m : ℕ) 1).locallyPathConnectedSpace
  have : PreconnectedSpace (space p q) :=
    isPreconnected_iff_preconnectedSpace.1 (isPathConnected_space hq).isConnected.isPreconnected
  refine FlowLevel.exists_mem_connectedComponent
    (φ := (rotation p q).restrict (isInvariant_space p q))
    (c := ((q * (2 * k) : ℤ) : ℝ))
    (Int.cast_ne_zero.2 (mul_ne_zero (by omega) (mul_ne_zero two_ne_zero hk)))
    (levelMap_rotation p q _ _) ?_ (range_nonempty _) y
  rintro t _ ⟨x, rfl⟩
  refine ⟨(Circle.exp t * x.1, Circle.exp ((p * q : ℤ) * t) * x.2), Subtype.ext ?_⟩
  symm
  show rotation p q t (collarPoint (x, _)) = collarPoint ((_, _), _)
  simp [collarPoint, rotation_framedPatternMap, Circle.coe_mul]

end CableSurface

end Canon

end
