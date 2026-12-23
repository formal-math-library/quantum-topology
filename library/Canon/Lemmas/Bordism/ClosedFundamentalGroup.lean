/-
The fundamental group of a closed oriented surface given as a bordism between empty manifolds.
-/
import Canon.Lemmas.Bordism.SurfaceTypeStep
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.VanKampen

/-!
# The fundamental group of a closed bordism

A two-dimensional bordism from the empty manifold to itself is a closed oriented surface.  Each
of its components is homeomorphic to a standard surface (`BordismB.isTyped`), and the
fundamental group of a space at a point only sees the component of that point.

## Main results

* `FundamentalGroup.map_subtype_bijective_of_isClopen`: the inclusion of a closed and open
  subset induces a bijection of fundamental groups.
* `BordismB.exists_fundamentalGroup_mulEquiv_standard`: the fundamental group of a bordism from
  the empty manifold to itself, at any point, is the fundamental group of a standard surface.
-/

open Set

namespace FundamentalGroup

variable {X : Type*} [TopologicalSpace X]

open Classical in
/-- The inclusion of a closed and open subset induces a bijection of fundamental groups: the
subset is a retract, and a loop that starts in it stays in it. -/
theorem map_subtype_bijective_of_isClopen {s : Set X} (hs : IsClopen s) (x : s) :
    Function.Bijective (map (⟨Subtype.val, continuous_subtype_val⟩ : C(s, X)) x) := by
  -- the retraction: the identity on `s`, constant outside
  have hr : Continuous (s.piecewise id fun _ => (x : X)) :=
    continuous_id.piecewise (fun a ha => by rw [hs.frontier_eq] at ha; exact ha.elim)
      continuous_const
  have hrs : ∀ y, s.piecewise id (fun _ => (x : X)) y ∈ s := by
    intro y
    by_cases hy : y ∈ s
    · rw [piecewise_eq_of_mem _ _ _ hy]
      exact hy
    · rw [piecewise_eq_of_notMem _ _ _ hy]
      exact x.2
  let r : C(X, s) := ⟨fun y => ⟨s.piecewise id (fun _ => (x : X)) y, hrs y⟩, hr.subtype_mk hrs⟩
  have hcomp : r.comp (⟨Subtype.val, continuous_subtype_val⟩ : C(s, X)) = ContinuousMap.id s := by
    ext y
    show s.piecewise id (fun _ => (x : X)) (y : X) = y
    exact piecewise_eq_of_mem _ _ _ y.2
  refine ⟨map_injective_of_comp_eq_id _ r hcomp x, fun p => ?_⟩
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective (toPath p)
  have hγs : ∀ t, γ t ∈ s := fun t =>
    (isPreconnected_range γ.continuous).subset_isClopen hs
      ⟨x, ⟨0, γ.source⟩, x.2⟩ (mem_range_self t)
  exact ⟨fromPath (Path.Homotopic.Quotient.mk (γ.subtypeMk hγs)), hγ⟩

end FundamentalGroup

namespace BordismB

open ClosedOrientedManifold

/-- **The fundamental group of a closed oriented surface is that of a standard surface.**  For a
two-dimensional bordism from the empty manifold to itself and a point of it, the fundamental
group at that point is isomorphic to the fundamental group of the standard closed surface of
some genus. -/
theorem exists_fundamentalGroup_mulEquiv_standard
    (D : BordismB (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1))
    (d : D.carrier) :
    ∃ (g : ℕ) (y : Surface.standard g),
      Nonempty (FundamentalGroup D.carrier d ≃* FundamentalGroup (Surface.standard g) y) := by
  -- the component of `d` is closed and open
  set c : ConnectedComponents D.carrier := ConnectedComponents.mk d with hc
  have hclopen : IsClopen (ConnectedComponents.mk ⁻¹' {c} : Set D.carrier) := by
    refine ⟨?_, D.isOpen_fibre c⟩
    rw [hc, connectedComponents_preimage_singleton]
    exact isClosed_connectedComponent
  -- it has no end circle, so it is a closed surface of some genus
  have hE : IsEmpty (ConnectedComponents (ClosedOrientedManifold.empty 1).carrier) :=
    ⟨fun a => by
      obtain ⟨z, -⟩ := ConnectedComponents.surjective_coe a
      exact isEmptyElim z⟩
  have hcount : endCount D c = 0 := by
    have : IsEmpty {e : ConnectedComponents (ClosedOrientedManifold.empty 1).carrier ⊕
        ConnectedComponents (ClosedOrientedManifold.empty 1).carrier //
        ConnectedComponents.mk (endCircles D e 1) = c} :=
      ⟨fun e => by
        obtain ⟨e | e, -⟩ := e
        · exact hE.false e
        · exact hE.false e⟩
    rw [endCount]
    exact Nat.card_of_isEmpty
  have htype := isTyped D c
  rw [hcount] at htype
  obtain ⟨B, P, -, -, -, hP, ⟨e⟩⟩ := htype
  have huniv : ((⋃ j, B j '' Metric.ball 0 1) ∪ (P : Set (Surface.standard (genus D c))))ᶜ =
      univ := by
    rw [Finset.card_eq_zero.1 hP, Finset.coe_empty, union_empty, iUnion_of_empty, compl_empty]
  let h : ↥(ConnectedComponents.mk ⁻¹' {c} : Set D.carrier) ≃ₜ Surface.standard (genus D c) :=
    e.trans ((Homeomorph.setCongr huniv).trans (Homeomorph.Set.univ _))
  -- the two isomorphisms
  have e₁ := MulEquiv.ofBijective _
    (FundamentalGroup.map_subtype_bijective_of_isClopen hclopen ⟨d, rfl⟩)
  have e₂ := MulEquiv.ofBijective _ (FundamentalGroup.map_homeomorph_bijective h ⟨d, rfl⟩)
  exact ⟨genus D c, h ⟨d, rfl⟩, ⟨e₁.symm.trans e₂⟩⟩

end BordismB
