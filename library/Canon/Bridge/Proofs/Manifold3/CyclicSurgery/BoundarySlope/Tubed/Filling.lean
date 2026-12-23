/-
A tubed surface injective on both of its sides is injective in the whole space.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Tubed.Injective
import Canon.Other.Proofs.Lemmas.Topology.TwoSidedKernel

/-!
# The tubed surface in the filling

A collared set between two closed parts of a space that is injective in each part is injective in
the space.  With the outer side handled by the winding, a tubed surface that is incompressible on
the side of its tubes therefore stays injective in the filling.

## Main results

* `CyclicSurgery.injective_map_of_sides`: the general statement.
* `CyclicSurgery.TubedPosition.injective_map_univ`: for a tubed position.
-/

open Set Topology
open scoped unitInterval

noncomputable section

namespace CyclicSurgery

/-- A collared set that is the intersection of two closed sets covering the space, with a side of
the collar in each, is injective in the space when it is injective in both. -/
theorem injective_map_of_sides {X : Type*} [TopologicalSpace X] [T2Space X]
    (hnice : ∀ x : X, ∀ O ∈ 𝓝 x,
      ∃ N : Set X, IsOpen N ∧ x ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N)
    (C : Canon.TwoSidedCut X) {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hAB : A ∪ B = univ) (hsub : C.surface ⊆ A ∩ B) (hint : A ∩ B ⊆ C.surface)
    (hplus : ∀ s t, 0 ≤ t → C.collar (s, t) ∈ A) (hminus : ∀ s t, t ≤ 0 → C.collar (s, t) ∈ B)
    (hinjA : ∀ x, Function.Injective (FundamentalGroup.map
      (⟨Set.inclusion (hsub.trans inter_subset_left), continuous_inclusion _⟩ :
        C(C.surface, A)) x))
    (hinjB : ∀ x, Function.Injective (FundamentalGroup.map
      (⟨Set.inclusion (hsub.trans inter_subset_right), continuous_inclusion _⟩ :
        C(C.surface, B)) x))
    (x : C.surface) :
    Function.Injective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(C.surface, X)) x) := by
  by_contra hx
  let c : C.surface × Ioo (-1 : ℝ) 1 → X := fun p => C.collar (p.1, p.2)
  have hc : IsOpenEmbedding c :=
    C.isOpenEmbedding.comp (IsOpenEmbedding.id.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal)
  have hcl : IsClosed (c '' {p | |(p.2 : ℝ)| ≤ 1 / 2}) := by
    have : CompactSpace C.surface := isCompact_iff_compactSpace.1 C.isCompact
    have e : c '' {p | |(p.2 : ℝ)| ≤ 1 / 2} = C.collar '' (univ ×ˢ Icc (-(1 / 2)) (1 / 2)) := by
      ext z
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨(p.1, p.2), ⟨trivial, abs_le.1 hp⟩, rfl⟩
      · rintro ⟨⟨s, t⟩, ⟨-, h⟩, rfl⟩
        exact ⟨(s, ⟨t, by constructor <;> linarith [h.1, h.2]⟩), abs_le.2 h, rfl⟩
    rw [e]
    exact ((isCompact_univ.prod isCompact_Icc).image C.isOpenEmbedding.continuous).isClosed
  obtain ⟨y, ε, hε, H⟩ := Canon.exists_side_not_injective (c := c) hc hcl hnice
    (⟨Subtype.val, continuous_subtype_val⟩ : C(C.surface, X)) (fun z => (C.collar_zero z).symm) hx
  obtain ⟨Z, Y, hZ, hY, hcover, hin, hside, hinj⟩ : ∃ Z Y : Set X, IsClosed Z ∧ IsClosed Y ∧
      Z ∪ Y = univ ∧ Z ∩ Y ⊆ C.surface ∧ (∀ s t, 0 ≤ ε * t → C.collar (s, t) ∈ Z) ∧
      ∃ hZS : C.surface ⊆ Z, ∀ x, Function.Injective (FundamentalGroup.map
        (⟨Set.inclusion hZS, continuous_inclusion _⟩ : C(C.surface, Z)) x) := by
    rcases abs_eq (zero_le_one (α := ℝ)) |>.1 hε with rfl | rfl
    · exact ⟨A, B, hA, hB, hAB, hint, fun s t h => hplus s t (by linarith),
        hsub.trans inter_subset_left, hinjA⟩
    · exact ⟨B, A, hB, hA, by rw [union_comm]; exact hAB, by rw [inter_comm]; exact hint,
        fun s t h => hminus s t (by linarith), hsub.trans inter_subset_right, hinjB⟩
  have hεt : ε * (ε / 4) = 1 / 4 := by
    rcases abs_eq (zero_le_one (α := ℝ)) |>.1 hε with rfl | rfl <;> norm_num
  let t : Ioo (-1 : ℝ) 1 := ⟨ε / 4, by
    constructor <;> linarith [(abs_le.1 hε.le).1, (abs_le.1 hε.le).2]⟩
  have ht0 : (t : ℝ) ≠ 0 := by
    intro h
    change ε / 4 = 0 at h
    rw [h] at hεt
    norm_num at hεt
  let K : Set X := (c '' {p | |(p.2 : ℝ)| < |(t : ℝ)|})ᶜ
  have hK : ∀ z, c (z, t) ∈ K := fun z ⟨p, hp, e⟩ => by
    rw [hc.injective e] at hp
    exact lt_irrefl _ (show |(t : ℝ)| < |(t : ℝ)| from hp)
  let P : C(C.surface, K) := ⟨fun z => ⟨c (z, t), hK z⟩,
    (hc.continuous.comp (by fun_prop)).subtype_mk _⟩
  refine H t (show 0 < ε * (ε / 4) by linarith) (show ε * (ε / 4) ≤ 1 / 2 by linarith) P
    (fun _ => rfl) ?_
  refine TubedPosition.injective_map_of_loops P y fun l ⟨G⟩ => ?_
  have hG : ∀ q, (G q : X) ∈ Z := by
    have hsurf : ∀ q, (G q : X) ∉ C.surface := fun q h =>
      (G q).2 ⟨(⟨_, h⟩, ⟨0, by norm_num⟩), by simpa using abs_pos.2 ht0, C.collar_zero ⟨_, h⟩⟩
    let g : C(I × I, X) := ⟨fun q => G q, by fun_prop⟩
    have h00 : (G (0, 0) : X) = c (y, t) :=
      (congrArg Subtype.val (G.apply_zero 0)).trans (congrArg (fun z => (P z : X)) l.source)
    intro q
    by_contra hq
    have hqY : (G q : X) ∈ Y :=
      ((hcover ▸ mem_univ _ : (G q : X) ∈ Z ∪ Y)).resolve_left hq
    obtain ⟨z, ⟨u, rfl⟩, hz⟩ := isPreconnected_closed_iff.1
      (isPreconnected_range g.continuous) Z Y hZ hY (by rw [hcover]; exact subset_univ _)
      ⟨_, ⟨(0, 0), rfl⟩, show (G (0, 0) : X) ∈ Z from h00 ▸ hside y (ε / 4) (by linarith)⟩
      ⟨_, ⟨q, rfl⟩, hqY⟩
    exact hsurf u (hin hz)
  let level : C(C.surface, Z) := ⟨fun z => ⟨c (z, t), hside z (ε / 4) (by linarith)⟩,
    (hc.continuous.comp (by fun_prop)).subtype_mk _⟩
  obtain ⟨hZS, hinj⟩ := hinj
  have hlevel : Function.Injective (FundamentalGroup.map level y) := by
    refine Canon.fundamentalGroup_map_injective_of_homotopic ⟨?_⟩ (hinj y)
    exact
      { toFun := fun q => ⟨C.collar (q.2, (q.1 : ℝ) * (ε / 4)), hside _ _ (by
          rw [mul_left_comm, hεt]
          exact mul_nonneg q.1.2.1 (by norm_num))⟩
        continuous_toFun := (C.isOpenEmbedding.continuous.comp (by fun_prop)).subtype_mk _
        map_zero_left := fun z => Subtype.ext (by simpa using C.collar_zero z)
        map_one_left := fun z => Subtype.ext (by simp [level, c, t]) }
  refine TubedPosition.homotopic_refl_of_injective hlevel l ⟨
    { toFun := fun q => ⟨G q, hG q⟩
      continuous_toFun := (continuous_subtype_val.comp G.continuous).subtype_mk _
      map_zero_left := fun s => Subtype.ext ?_
      map_one_left := fun s => Subtype.ext ?_
      prop' := fun u s hs => Subtype.ext ?_ }⟩
  · exact congrArg (fun z : K => (z : X)) (G.apply_zero s)
  · exact congrArg (fun z : K => (z : X)) (G.apply_one s)
  · exact congrArg (fun z : K => (z : X)) (G.prop' u s hs)

namespace TubedPosition

variable {W : Type*} [TopologicalSpace W] (P : TubedPosition W)

/-- A tubed surface that is injective on the side of its tubes and in its outer side is injective
in the whole space. -/
theorem injective_map_univ [T2Space W]
    (hnice : ∀ x : W, ∀ O ∈ 𝓝 x,
      ∃ N : Set W, IsOpen N ∧ x ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N)
    (C : Canon.TwoSidedCut W) (hC : C.surface = P.tubed)
    (hplus : ∀ s t, 0 ≤ t → C.collar (s, t) ∈ P.outer)
    (hminus : ∀ s t, t ≤ 0 → C.collar (s, t) ∈ P.pieceOne)
    (hout : ∀ x, Function.Injective (FundamentalGroup.map
      (⟨Set.inclusion P.tubed_subset_outer, continuous_inclusion _⟩ : C(P.tubed, P.outer)) x))
    (hone : ∀ x, Function.Injective (FundamentalGroup.map
      (⟨Set.inclusion (union_subset inter_subset_left inter_subset_left), continuous_inclusion _⟩ :
        C(P.tubed, P.pieceOne)) x))
    (x : P.tubed) : Function.Injective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(P.tubed, W)) x) := by
  obtain ⟨S, col, hcpt, hemb, hzero⟩ := C
  subst hC
  refine injective_map_of_sides hnice ⟨_, col, hcpt, hemb, hzero⟩ P.isClosed_outer
    P.isClosed_pieceOne ?_ (fun z hz => ⟨P.tubed_subset_outer hz,
      union_subset inter_subset_left inter_subset_left hz⟩) ?_ hplus hminus hout hone x
  · rw [← P.union_eq_univ, outer, union_right_comm]
  · rintro z ⟨hz | hz, h1⟩
    exacts [.inr ⟨h1, hz⟩, .inl ⟨h1, hz⟩]

end TubedPosition

end CyclicSurgery
