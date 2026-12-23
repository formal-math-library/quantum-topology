/-
The preimage in a covering of a subspace carrying the fundamental group of the base.
-/
import Mathlib.Topology.Homotopy.Lifting

/-!
# Preimages of subspaces carrying the fundamental group

If a path-connected subspace of the base of a covering with path-connected total space carries
the fundamental group of the base, its preimage is path-connected and carries that of the total
space.

## Main results

* `IsCoveringMap.isPathConnected_preimage_of_surjective_map`
* `IsCoveringMap.bijective_map_val_preimage`
-/

open Set Function Topology
open scoped unitInterval

namespace IsCoveringMap

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X} {S : Set X}

/-- The lift of a path in a subspace stays in its preimage. -/
theorem exists_path_preimage (hp : IsCoveringMap p) {a b : S} (d : Path a b) {e : E}
    (he : p e = a) : ∃ (e' : p ⁻¹' S) (D : Path (⟨e, show p e ∈ S from he ▸ a.2⟩ : p ⁻¹' S) e'),
      p e' = b ∧ ∀ t, p (D t) = d t ∧
        (D t : E) = hp.liftPath (d.map continuous_subtype_val) e
          ((d.map continuous_subtype_val).source.trans he.symm) t := by
  set L := hp.liftPath (d.map continuous_subtype_val) e
    ((d.map continuous_subtype_val).source.trans he.symm)
  have hL : ∀ t, p (L t) = d t := fun t => congrFun (hp.liftPath_lifts _ _ _) t
  refine ⟨⟨L 1, show p (L 1) ∈ S from (hL 1).symm ▸ (d 1).2⟩,
    ⟨⟨fun t => ⟨L t, show p (L t) ∈ S from (hL t).symm ▸ (d t).2⟩,
      L.continuous.subtype_mk _⟩, Subtype.ext (hp.liftPath_zero _ _ _), rfl⟩, ?_,
    fun t => ⟨hL t, rfl⟩⟩
  exact (hL 1).trans (congrArg Subtype.val d.target)

/-- **The preimage is path-connected.** -/
theorem isPathConnected_preimage_of_surjective_map [PathConnectedSpace E] (hp : IsCoveringMap p)
    (hsurj : Surjective p) (hS : IsPathConnected S)
    (hπ : ∀ x : S, Surjective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S, X)) x)) :
    IsPathConnected (p ⁻¹' S) := by
  have := isPathConnected_iff_pathConnectedSpace.1 hS
  rw [isPathConnected_iff_pathConnectedSpace]
  obtain ⟨x₀, hx₀⟩ := hS.nonempty
  obtain ⟨e₀, rfl⟩ := hsurj x₀
  refine ⟨⟨⟨e₀, hx₀⟩⟩, fun a b => ?_⟩
  obtain ⟨c, D, hc, -⟩ := hp.exists_path_preimage
    (PathConnectedSpace.somePath (⟨p a, a.2⟩ : S) ⟨p b, b.2⟩) (e := (a : E)) rfl
  refine Joined.trans ⟨D⟩ ?_
  obtain ⟨δ, hδ⟩ := hπ ⟨p b, b.2⟩
    (((Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath (c : E) (b : E))).map
      ⟨p, hp.continuous⟩).cast hc.symm rfl)
  induction δ using Path.Homotopic.Quotient.ind with | mk d => ?_
  obtain ⟨c', D', -, hD'⟩ := hp.exists_path_preimage d (e := (c : E)) hc
  have h := hp.monodromy_eq_of_map_eq (x := p b) (y := p b)
    (γ := Path.Homotopic.Quotient.mk (d.map continuous_subtype_val))
    (ex := ⟨c, hc⟩) (ey := ⟨b, rfl⟩)
    (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath (c : E) (b : E))) (by
      refine Eq.trans ?_ (congrArg (fun γ : Path.Homotopic.Quotient (p b) (p b) => γ.cast hc rfl)
        hδ).symm
      rw [Path.Homotopic.Quotient.cast_cast]
      exact (Path.Homotopic.Quotient.cast_rfl_rfl _).symm)
  have hcb : c' = b := Subtype.ext <|
    ((congrArg Subtype.val D'.target).symm.trans (hD' 1).2).trans (congrArg Subtype.val h)
  exact hcb ▸ ⟨D'⟩

/-- **The preimage carries the fundamental group.** -/
theorem bijective_map_val_preimage (hp : IsCoveringMap p)
    (hπ : ∀ x : S, Bijective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S, X)) x))
    (e : p ⁻¹' S) :
    Bijective (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(p ⁻¹' S, E)) e) := by
  have hq := hp.restrictPreimage S
  let x : S := S.restrictPreimage p e
  refine ⟨fun u v huv => hq.injective_path_homotopic_map e e ((hπ x).1 ?_), fun Γ => ?_⟩
  · have := congrArg (fun γ : Path.Homotopic.Quotient (e : E) e => γ.map ⟨p, hp.continuous⟩) huv
    induction u using Path.Homotopic.Quotient.ind with | mk a => ?_
    induction v using Path.Homotopic.Quotient.ind with | mk b => ?_
    exact this
  obtain ⟨δ, hδ⟩ := (hπ x).2 (Path.Homotopic.Quotient.map Γ ⟨p, hp.continuous⟩)
  induction δ using Path.Homotopic.Quotient.ind with | mk d => ?_
  obtain ⟨c, D, -, hD⟩ := hp.exists_path_preimage d (e := (e : E)) rfl
  have h := hp.monodromy_eq_of_map_eq (x := p e) (y := p e)
    (γ := Path.Homotopic.Quotient.mk (d.map continuous_subtype_val))
    (ex := ⟨e, rfl⟩) (ey := ⟨e, rfl⟩) Γ (by
      refine Eq.trans ?_ (Path.Homotopic.Quotient.cast_rfl_rfl _).symm
      exact hδ.symm)
  obtain rfl : c = e := Subtype.ext <|
    ((congrArg Subtype.val D.target).symm.trans (hD 1).2).trans (congrArg Subtype.val h)
  refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk D),
    hp.injective_path_homotopic_map _ _ ?_⟩
  refine Eq.trans ?_ hδ
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => (hD t).1))

end IsCoveringMap
