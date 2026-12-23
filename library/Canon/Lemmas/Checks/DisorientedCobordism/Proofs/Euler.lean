/-
The Euler characteristic of a smooth disoriented surface.
-/
import Canon.Lemmas.Checks.DisorientedCobordism.Regions
import Canon.Lemmas.OpenClosedTFT.Marked.Proofs.TwoSides
import Canon.Lemmas.SingularHomology.EulerTwoSided

/-!
# The Euler characteristic of a smooth disoriented surface

A smooth disoriented surface is glued from its regions along the seams.  Closed seams have Euler
characteristic zero and seam arcs have Euler characteristic one, and there is one seam arc for every
entry of the two ends.

## Main results

* `ClarkMorrisonWalker.SmoothCobordism.HasType.eulerChar_eq`: the Euler characteristic of a smooth
  disoriented surface is that of its type.
-/

open Set Function Topology Manifold Sum AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace OpenClosedTFT.CurvePieces

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 1) X]
  [IsManifold (𝓡∂ 1) ∞ X] {o : Manifold.Orientation (𝓡∂ 1) X} {γ α : Type} [Finite γ] [Finite α]

/-- The Euler characteristic of an open and closed part of a compact curve is the number of its
intervals. -/
theorem eulerCharacteristic_eq (Q : CurvePieces o γ α) {V : Set X} (hV : IsClopen V) :
    (∃ n, IsHomologyFinite V n) ∧
      eulerCharacteristic V = Nat.card {a // Q.interval a 0 ∈ V} := by
  have : ConnectedSpace (OverHalfSpace 1 Circle) :=
    (OverHalfSpace.diffeomorph 1 Circle ∞).surjective.connectedSpace
      (OverHalfSpace.diffeomorph 1 Circle ∞).continuous
  have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  have hi (a s t) (h : Q.interval a s ∈ V) : Q.interval a t ∈ V :=
    (isPreconnected_range (Q.isLocalDiffeomorph_interval a).contMDiff.continuous).subset_isClopen
      hV ⟨_, ⟨s, rfl⟩, h⟩ ⟨t, rfl⟩
  have hc (c z w) (h : Q.circle c z ∈ V) : Q.circle c w ∈ V :=
    (isPreconnected_range (Q.isLocalDiffeomorph_circle c).contMDiff.continuous).subset_isClopen
      hV ⟨_, ⟨z, rfl⟩, h⟩ ⟨w, rfl⟩
  let γ' : Type := {c // Q.circle c (OverHalfSpace.diffeomorph 1 Circle ∞ 1) ∈ V}
  let α' : Type := {a // Q.interval a 0 ∈ V}
  have := Fintype.ofFinite γ'
  have := Fintype.ofFinite α'
  let : TopologicalSpace γ' := ⊥
  let : TopologicalSpace α' := ⊥
  have : DiscreteTopology γ' := ⟨rfl⟩
  have : DiscreteTopology α' := ⟨rfl⟩
  let f : (α' × Icc (0 : ℝ) 1) ⊕ (γ' × Circle) → V := Sum.elim
    (fun p => ⟨Q.interval p.1.1 p.2, hi _ _ _ p.1.2⟩)
    fun p => ⟨Q.circle p.1.1 (OverHalfSpace.diffeomorph 1 Circle ∞ p.2), hc _ _ _ p.1.2⟩
  have hf : Continuous f := .sumElim
    (continuous_prod_of_discrete_left.2 fun a =>
      (Q.isLocalDiffeomorph_interval a).contMDiff.continuous.subtype_mk _)
    (continuous_prod_of_discrete_left.2 fun c =>
      ((Q.isLocalDiffeomorph_circle c).contMDiff.continuous.comp
        (OverHalfSpace.diffeomorph 1 Circle ∞).continuous).subtype_mk _)
  have hb : Bijective f := by
    constructor
    · rintro (⟨⟨a, ha⟩, s⟩ | ⟨⟨c, hc⟩, z⟩) (⟨⟨a', ha'⟩, s'⟩ | ⟨⟨c', hc'⟩, z'⟩) h <;>
        replace h := congrArg Subtype.val h
      · obtain rfl : a = a' := by
          by_contra hne
          exact disjoint_left.1 (Q.disjoint_interval hne) ⟨s, rfl⟩ ⟨s', h.symm⟩
        rw [show s = s' from Q.injective_interval a h]
      · exact (disjoint_left.1 (Q.disjoint_circle_interval c' a) ⟨_, rfl⟩ ⟨s, h⟩).elim
      · exact (disjoint_left.1 (Q.disjoint_circle_interval c a') ⟨_, rfl⟩ ⟨s', h.symm⟩).elim
      · obtain rfl : c = c' := by
          by_contra hne
          exact disjoint_left.1 (Q.disjoint_circle hne) ⟨_, rfl⟩ ⟨_, h.symm⟩
        rw [show z = z' from
          (OverHalfSpace.diffeomorph 1 Circle ∞).injective (Q.injective_circle c h)]
    · rintro ⟨x, hx⟩
      rcases Q.cover x with ⟨c, z, rfl⟩ | ⟨a, s, rfl⟩
      · obtain ⟨z, rfl⟩ := (OverHalfSpace.diffeomorph 1 Circle ∞).surjective z
        exact ⟨inr (⟨c, hc _ _ _ hx⟩, z), rfl⟩
      · exact ⟨inl (⟨a, hi _ _ _ hx⟩, s), rfl⟩
  rw [Nat.card_eq_fintype_card]
  exact eulerCharacteristic_eq_card_of_intervals_circles
    (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb) hf).symm

end OpenClosedTFT.CurvePieces

namespace ClarkMorrisonWalker.SmoothCobordism

open OpenClosedTFT

variable {S T : DisorientedSmoothing} {M : SmoothCobordism S T}

/-- A region which meets an open and closed part of the surface lies in it. -/
theorem regionSet_subset {W : Set M.carrier} (hW : IsClopen W) {x : M.carrier} (hx : x ∈ W)
    (h : x ∉ M.seam) : M.regionSet (M.region x h) ⊆ W := by
  rintro y ⟨hy, hyx⟩
  have h1 := isPreconnected_connectedComponent.subset_isClopen
    (hW.preimage (continuous_subtype_val (p := (· ∈ M.seamᶜ))))
    ⟨⟨x, h⟩, mem_connectedComponent, hx⟩
  exact h1 (ConnectedComponents.coe_eq_coe'.1 hyx)

/-- The Euler characteristic of an open and closed part of the surface, off the seams, is the sum of
those of its regions. -/
theorem eulerCharacteristic_diff_seam {W : Set M.carrier} (hW : IsClopen W) :
    (∃ n, IsHomologyFinite ↥(W \ M.seam) n) ∧ eulerCharacteristic ↥(W \ M.seam) =
      ∑ᶠ R : {R // M.regionSet R ⊆ W}, eulerCharacteristic (M.regionSet R) := by
  have := Fintype.ofFinite {R // M.regionSet R ⊆ W}
  let U (R : {R // M.regionSet R ⊆ W}) : Set ↥(W \ M.seam) :=
    (fun x : ↥(W \ M.seam) => M.region x x.2.2) ⁻¹' {R.1}
  let e (R : {R // M.regionSet R ⊆ W}) : U R ≃ₜ M.regionSet R :=
    { toFun := fun x => ⟨x, x.1.2.2, x.2⟩
      invFun := fun x => ⟨⟨x, R.2 x.2, x.2.fst⟩, x.2.snd⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  obtain ⟨h1, h2⟩ := exists_isHomologyFinite_sum_of_partition U
    (fun R => (isOpen_discrete {R.1}).preimage
      (ConnectedComponents.continuous_coe.comp (continuous_subtype_val.subtype_mk _)))
    (fun R R' h => disjoint_left.2 fun x hx hx' => h (Subtype.ext (hx.symm.trans hx')))
    (eq_univ_of_forall fun x => mem_iUnion.2
      ⟨⟨M.region x x.2.2, M.regionSet_subset hW x.2.1 x.2.2⟩, rfl⟩) fun R => by
      obtain ⟨⟨n, hn⟩, -⟩ := eulerCharacteristic_regionSet_diff R.1 (empty_subset _)
      rw [sdiff_empty] at hn
      exact ⟨n, hn.of_homeomorph (e R).symm⟩
  rw [finsum_eq_sum_of_fintype]
  exact ⟨h1, h2.trans (Finset.sum_congr rfl fun R _ => eulerCharacteristic_eq_of_homeomorph (e R))⟩

/-- **Cutting along the seams** raises the Euler characteristic of an open and closed part by the
number of its seam arcs. -/
theorem Cut.eulerCharacteristic_add (C : M.Cut) {W : Set M.carrier} (hW : IsClopen W) :
    eulerCharacteristic W +
      Nat.card {a // C.glue (C.surface.intervalEnd (a, true) 0) ∈ W} =
        ∑ᶠ R : {R // M.regionSet R ⊆ W}, eulerCharacteristic (M.regionSet R) := by
  obtain ⟨X, Q, c, hcd, hci, -, hdis, hcc, hca⟩ := C.surface.exists_sideCollars
  have hside (b b' y) : C.glue (c b (halfLineMk 0, y)) = C.glue (c b' (halfLineMk 0, y)) := by
    rcases Q.cover y with ⟨l, z, rfl⟩ | ⟨a, s, rfl⟩
    · rw [hcc, hcc]
      exact C.glue_circleEnd_eq l b b' z
    · rw [hca, hca]
      exact C.glue_intervalEnd_eq a b b' s
  obtain ⟨h, hh, h0⟩ := exists_isOpenEmbedding_of_sides (fun b => .of_continuous_injective_isOpenMap
    (hcd b).contMDiff.continuous (hci b) (hcd b).isOpenMap) hdis
    (C.isClosedMap_glue.isQuotientMap C.continuous_glue C.surjective_glue)
    (hside false true) (fun x x' h => (C.eq_or_of_glue_eq x x' h).imp_right (by
      rintro (⟨a, b, s, rfl, rfl⟩ | ⟨l, b, z, rfl, rfl⟩)
      · exact ⟨b, Q.interval a s, (hca b _ a s).symm, (hca (!b) _ a s).symm⟩
      · exact ⟨b, Q.circle l z, (hcc b _ l z).symm, (hcc (!b) _ l z).symm⟩))
  have hseam : (range fun y => h (y, 0)) = M.seam := by
    simp only [h0]
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      rcases Q.cover y with ⟨l, z, rfl⟩ | ⟨a, s, rfl⟩
      · exact mem_of_eq_of_mem (congrArg C.glue (hcc true _ l z)) (C.glue_circleEnd_mem_seam _ _)
      · exact mem_of_eq_of_mem (congrArg C.glue (hca true _ a s)) (C.glue_intervalEnd_mem_seam _ _)
    · intro hx
      obtain ⟨x, rfl⟩ := C.surjective_glue x
      rcases (C.glue_mem_seam_iff x).1 hx with ⟨a, b, s, rfl⟩ | ⟨l, b, z, rfl⟩
      · exact ⟨Q.interval a s, (hside true b _).trans (congrArg C.glue (hca b _ a s))⟩
      · exact ⟨Q.circle l z, (hside true b _).trans (congrArg C.glue (hcc b _ l z))⟩
  obtain ⟨⟨n, hX⟩, hχ⟩ := Q.eulerCharacteristic_eq (V := {y | h (y, 0) ∈ W})
    (hW.preimage (hh.continuous.comp (by fun_prop)))
  obtain ⟨⟨m, hU⟩, hU'⟩ := eulerCharacteristic_diff_seam hW
  have hcard : Nat.card {a // C.glue (C.surface.intervalEnd (a, true) 0) ∈ W} =
      Nat.card {a // Q.interval a 0 ∈ {y | h (y, 0) ∈ W}} := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun a => ?_)
    exact .of_eq (congrArg (· ∈ W) ((h0 _).trans (congrArg C.glue (hca true _ a 0))).symm)
  rw [← hU', hcard, ← hχ, ← hseam]
  exact eulerCharacteristic_add_of_isClopen hh (hseam ▸ M.isClosed_seam) hW hX (hseam ▸ hU)

/-- The seam arcs are named by the entries at which they start. -/
def Cut.entryEquiv (C : M.Cut) : {m : EndMark S T // m.isEntry = true} ≃ C.Arc where
  toFun := fun m => C.arcAt m
  invFun := fun a => ⟨C.start a, C.isEntry_start a⟩
  left_inv := fun m => Subtype.ext (by have := C.endMark_arcAt m; rwa [m.2] at this)
  right_inv := fun a => C.arcAt_endMark a true

/-- **The Euler characteristic of a smooth disoriented surface** is that of its type. -/
theorem HasType.eulerChar_eq {Y : DisorientedSurface S T} (h : M.HasType Y) :
    Y.eulerChar = eulerCharacteristic M.carrier := by
  obtain ⟨C⟩ := M.nonempty_cut
  obtain ⟨s, r, -, -, -, hr⟩ := h
  have h1 := (C.eulerCharacteristic_add isClopen_univ).trans
    (finsum_comp_equiv (f := fun R => eulerCharacteristic (M.regionSet R))
      (Equiv.subtypeUnivEquiv fun R => subset_univ (M.regionSet R)))
  rw [eulerCharacteristic_eq_of_homeomorph (Homeomorph.Set.univ _),
    Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => mem_univ _)] at h1
  rw [DisorientedSurface.eulerChar, ← finsum_comp_equiv r, finsum_congr fun R => (hr R).1,
    ← h1, Nat.card_congr C.entryEquiv, add_sub_cancel_right]

end ClarkMorrisonWalker.SmoothCobordism
