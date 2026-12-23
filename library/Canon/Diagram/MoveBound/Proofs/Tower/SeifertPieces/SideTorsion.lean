/-
Torsion modulo the fibre in the sides of a separating torus.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.BandTorsion
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.SideInjective
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.TorusFibre

/-!
# Torsion and the sides of a separating torus

In the tree of an inner torus that divides a level into two closed sides the vertices are the
translates of one vertex for each side, whose stabilisers are the groups of the sides, and the
fibre fixes all of them.  So a class with a power on the fibre is conjugate into a side; and if
it is conjugate into both, it fixes an edge and is a power of the fibre, provided the torus holds
no roots of the fibre modulo the fibre.

## Main results

* `LowDimensionalTopology.Tower.IsSeifertLevel.exists_conj_mem_side`: torsion lies in a side.
* `LowDimensionalTopology.Tower.IsSeifertLevel.mem_zpowers_of_mem_sides`: and in one side only.
-/

open Set Topology Canon
open scoped Manifold unitInterval
open Path.Homotopic.Quotient renaming mk → qmk
open FundamentalGroup (fromPath fundamentalGroupMulEquivOfPath)
open NormalSurfaces.TorusUniqueness (IsInnerTorus)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- Euclidean three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- On a tree an element that fixes two vertices fixes a neighbour of the first. -/
theorem exists_adj_fixed {G V : Type*} [Group G] [MulAction G V] {T : SimpleGraph V}
    (hT : T.IsTree) (hadj : TreeSplitting.PreservesAdj G T) {g : G} {p q : V} (hne : p ≠ q)
    (hp : g • p = p) (hq : g • q = q) : ∃ w, T.Adj p w ∧ g • w = w := by
  obtain ⟨y, hy, hd⟩ :=
    Splitting.exists_between hT p q (i := 1) (hT.connected.pos_dist_of_ne hne)
  have h1 := hy.smul hT hadj g
  rw [hp, hq] at h1
  have hd' := Canon.TreePotential.dist_smul hT hadj g p y
  rw [hp, hd] at hd'
  exact ⟨y, SimpleGraph.dist_eq_one_iff_adj.1 hd, h1.eq_of_dist_eq hT hy (hd'.trans hd.symm)⟩

variable {Y C W : Set E3} {F : Set Y}

/-- The stabiliser of a vertex over a point of a side is the group of the side. -/
theorem smul_piece_eq_iff_side [PreconnectedSpace Y] (hC : IsClosed C) (hW : IsClosed W)
    (hU : C ∪ W = Y) (hI : Subtype.val ⁻¹' (C ∩ W) = F)
    {c : (Circle × Circle) × ℝ → Y} (hc : IsOpenEmbedding c)
    (hcF : range (fun p => c (p, 0)) = F) (hCY : C ⊆ Y) {x₀ a b : Y} (hac : a ∉ range c)
    (haC : (a : E3) ∈ C) (hbW : (b : E3) ∈ W) (hbF : b ∉ F) (ha : a ∈ Fᶜ) (γ : Path x₀ a)
    (g : FundamentalGroup Y x₀) :
    g • Piece.of ha (qmk γ) = Piece.of ha (qmk γ) ↔
      fundamentalGroupMulEquivOfPath γ g ∈ (FundamentalGroup.map
        (⟨inclusion hCY, continuous_inclusion hCY⟩ : C(C, Y)) ⟨a, haC⟩).range := by
  rw [Piece.smul_mk_eq_iff]
  constructor
  · rintro ⟨v, rfl⟩
    induction v using Path.Homotopic.Quotient.ind with
    | mk l =>
      have hlC : ∀ s, ((l s : Y) : E3) ∈ C := fun s => by
        by_contra hs
        obtain ⟨z, -, hzC, hzW⟩ := isPreconnected_closed_iff.1
          (isPreconnected_range l.continuous) (Subtype.val ⁻¹' (Subtype.val ⁻¹' C))
          (Subtype.val ⁻¹' (Subtype.val ⁻¹' W))
          ((hC.preimage continuous_subtype_val).preimage continuous_subtype_val)
          ((hW.preimage continuous_subtype_val).preimage continuous_subtype_val)
          (fun z _ => (hU.symm ▸ z.1.2 : ((z : Y) : E3) ∈ C ∪ W))
          ⟨_, ⟨0, l.source⟩, haC⟩
          ⟨l s, ⟨s, rfl⟩, (hU.symm ▸ (l s).1.2 : ((l s : Y) : E3) ∈ C ∪ W).resolve_left hs⟩
        exact z.2 (hI.subset ⟨hzC, hzW⟩)
      let l' : Path (⟨a, haC⟩ : C) ⟨a, haC⟩ := ⟨⟨fun s => ⟨(l s : Y), hlC s⟩,
        (continuous_subtype_val.comp (continuous_subtype_val.comp l.continuous)).subtype_mk _⟩,
        Subtype.ext (congrArg (fun z : ↥Fᶜ => ((z : Y) : E3)) l.source),
        Subtype.ext (congrArg (fun z : ↥Fᶜ => ((z : Y) : E3)) l.target)⟩
      refine ⟨fromPath (qmk l'), ?_⟩
      show _ = fundamentalGroupMulEquivOfPath γ ((fundamentalGroupMulEquivOfPath γ).symm _)
      rw [MulEquiv.apply_symm_apply]
      rfl
  · rintro ⟨v, hv⟩
    induction v using Path.Homotopic.Quotient.ind with
    | mk l =>
      obtain ⟨c', hc', hcF', hcsub, hside⟩ := exists_sideCollar
        (hC.preimage continuous_subtype_val) (hW.preimage continuous_subtype_val)
        (eq_univ_of_forall fun z => (hU.symm ▸ z.2 : (z : E3) ∈ C ∪ W))
        (by rw [← hI]; rfl) ⟨a, haC, ha⟩ ⟨b, hbW, hbF⟩ hc hcF
      obtain ⟨push, h0, -, h1, hoff⟩ := exists_sidePush hc' hcF' hside
      have hfix : ∀ s, push (s, a) = a := fun s => hoff s a fun h => hac (hcsub h)
      let lY : Path a a := l.map (f := inclusion hCY) (continuous_inclusion hCY)
      let l' : Path (⟨a, ha⟩ : ↥Fᶜ) ⟨a, ha⟩ :=
        ⟨⟨fun s => ⟨push (1, lY s), h1 _ (l s).2⟩, by fun_prop⟩,
          Subtype.ext (by simpa using hfix 1), Subtype.ext (by simpa using hfix 1)⟩
      refine ⟨fromPath (qmk l'), ?_⟩
      show (fundamentalGroupMulEquivOfPath γ).symm _ = g
      rw [MulEquiv.symm_apply_eq, ← hv]
      refine congrArg fromPath ?_
      show qmk (l'.map continuous_subtype_val) = qmk lY
      have hsq := Path.Homotopic.of_square ⟨fun z => push (z.2, lY z.1), by fun_prop⟩ lY
        (Path.refl a) (Path.refl a) (l'.map continuous_subtype_val) (fun s => (h0 (lY s)).symm)
        (fun t => by simpa using (hfix t).symm) (fun t => by simpa using (hfix t).symm)
        fun _ => rfl
      refine Path.Homotopic.Quotient.eq.2 (Path.Homotopic.symm ?_)
      refine Path.Homotopic.Quotient.exact ?_
      simpa using Path.Homotopic.Quotient.eq.2 hsq

variable {u : ℕ} {hY : ∀ y : Y, FundamentalGroup Y y}

/-- The tree of the sides: every vertex is a translate of that of one of two frontier points, the
fibre fixes all, their stabilisers are the sides and those of the edges lie in the torus. -/
theorem IsSeifertLevel.exists_sideTree (hYl : IsSeifertLevel u Y hY) (hF : IsInnerTorus F)
    (hC : IsClosed C) (hW : IsClosed W) (hU : C ∪ W = Y) (hI : Subtype.val ⁻¹' (C ∩ W) = F)
    (hCY : C ⊆ Y) (hWY : W ⊆ Y) {a b : Y} (haY : (a : E3) ∈ frontier Y)
    (hbY : (b : E3) ∈ frontier Y) (haC : (a : E3) ∈ C) (hbW : (b : E3) ∈ W) (γ : Path a b) :
    ∃ (V : Type) (_ : MulAction (FundamentalGroup Y a) V) (T : SimpleGraph V) (vA vB : V),
      T.IsTree ∧ TreeSplitting.PreservesAdj (FundamentalGroup Y a) T ∧
      TreeSplitting.NoInversion (FundamentalGroup Y a) T ∧
      (∀ v : V, ∃ g : FundamentalGroup Y a, g • vA = v ∨ g • vB = v) ∧
      (∀ g : FundamentalGroup Y a, g • vB ≠ vA) ∧ (∀ v : V, hY a • v = v) ∧
      (∀ g : FundamentalGroup Y a, g • vA = vA ↔ g ∈ (FundamentalGroup.map
        (⟨inclusion hCY, continuous_inclusion hCY⟩ : C(C, Y)) ⟨a, haC⟩).range) ∧
      (∀ g : FundamentalGroup Y a, g • vB = vB ↔ fundamentalGroupMulEquivOfPath γ g ∈
        (FundamentalGroup.map
          (⟨inclusion hWY, continuous_inclusion hWY⟩ : C(W, Y)) ⟨b, hbW⟩).range) ∧
      ∀ (g : FundamentalGroup Y a) (v w : V), T.Adj v w → g • v = v → g • w = w →
        ∃ (z : F) (p : Path a (z : Y)), fundamentalGroupMulEquivOfPath p g ∈
          (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(F, Y)) z).range := by
  obtain ⟨⟨c, hc, hcin, hcF⟩, -⟩ := hF
  have hman := hYl.isManifold.toOther
  let _ : ChartedSpace (EuclideanHalfSpace 3) Y := hman.atlas
  have := hman.locallyPathConnectedSpace
  have : ConnectedSpace Y := isConnected_iff_connectedSpace.1 hYl.isConnected
  have : PathConnectedSpace Y := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hloc : ∀ z : Y, ∃ N ∈ 𝓝 z, ∀ (b : Y) (l : Path b b), range l ⊆ N →
      l.Homotopic (Path.refl b) := exists_nhds_loops_nullhomotopic_of_model (𝓡∂ 3)
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  let φ : Circle × Circle ≃ₜ F :=
    (hc.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))).toHomeomorph.trans
      (Homeomorph.setCongr hcF)
  have : PathConnectedSpace F := φ.surjective.pathConnectedSpace φ.continuous
  let K : TwoSidedCut Y :=
    { surface := F
      collar := fun z => c (φ.symm z.1, z.2)
      isCompact := hcF ▸ isCompact_range (hc.continuous.comp (by fun_prop))
      isOpenEmbedding := hc.comp (φ.symm.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding
      collar_zero := fun s => congrArg Subtype.val (φ.apply_symm_apply s) }
  have hout : ∀ {z : Y}, (z : E3) ∈ frontier Y → z ∉ range c := fun {z} hz hzc =>
    (hYl.manifoldBoundary_eq.superset hz : z ∈ Canon.manifoldBoundary 3 Y) (hcin hzc)
  have hoff : ∀ {z : Y}, (z : E3) ∈ frontier Y → z ∈ K.surfaceᶜ := fun {z} hz hzF => by
    obtain ⟨k, hk⟩ := hcF.superset hzF
    exact hout hz ⟨_, hk⟩
  let vA : Piece a K.surfaceᶜ := Piece.of (hoff haY) (qmk (Path.refl a))
  let vB : Piece a K.surfaceᶜ := Piece.of (hoff hbY) (qmk γ)
  have hne : ∀ g : FundamentalGroup Y a, g • vB ≠ vA := fun g h => by
    rw [Piece.smul_of, Piece.of_eq_of_iff] at h
    obtain ⟨η, hη, -⟩ := h
    obtain ⟨z, ⟨s, rfl⟩, hzW, hzC⟩ := isPreconnected_closed_iff.1
      (isPreconnected_range η.continuous) (Subtype.val ⁻¹' W) (Subtype.val ⁻¹' C)
      (hW.preimage continuous_subtype_val) (hC.preimage continuous_subtype_val)
      (fun z _ => (hU.symm ▸ z.2 : (z : E3) ∈ C ∪ W).symm)
      ⟨b, ⟨0, η.source⟩, hbW⟩ ⟨a, ⟨1, η.target⟩, haC⟩
    exact hη s (hI.subset ⟨hzC, hzW⟩)
  have hE : ∀ e e' : Piece a K.surface, ∃ g : FundamentalGroup Y a, g • e = e' := fun e e' => by
    obtain ⟨z, hz, q, rfl⟩ := e.exists_of
    obtain ⟨z', hz', q', rfl⟩ := e'.exists_of
    obtain ⟨η⟩ : Joined (⟨z, hz⟩ : F) ⟨z', hz'⟩ := PathConnectedSpace.joined _ _
    exact exists_smul_eq_of_path _ _ (η.map continuous_subtype_val) fun t => (η t).2
  obtain ⟨e₀⟩ : Nonempty (Piece a K.surface) :=
    ⟨Piece.of (φ (1, 1)).2 (qmk (PathConnectedSpace.somePath a _))⟩
  have hside : ∀ v : Piece a K.surfaceᶜ, ∃ g : FundamentalGroup Y a,
      g • K.minus e₀ = v ∨ g • K.plus e₀ = v := fun v => by
    obtain ⟨w, hw⟩ : ∃ w, (K.graph a).Adj v w := by
      obtain ⟨u, hu⟩ : ∃ u, v ≠ u := by
        by_cases hv : v = K.plus e₀
        · exact ⟨K.minus e₀, fun h' => K.minus_ne_plus_self hloc e₀ (h'.symm.trans hv)⟩
        · exact ⟨_, hv⟩
      obtain ⟨p⟩ := (K.isTree_graph hloc).connected.preconnected v u
      exact ⟨_, p.adj_snd fun hn => hu hn.eq⟩
    rcases (K.graph_adj_iff hloc).1 hw with ⟨e, he, -⟩ | ⟨e, -, he⟩ <;>
      obtain ⟨g, rfl⟩ := hE e₀ e
    · exact ⟨g, .inl (by rw [← K.minus_smul, he])⟩
    · exact ⟨g, .inr (by rw [← K.plus_smul, he])⟩
  have hall : ∀ v, ∃ g : FundamentalGroup Y a, g • vA = v ∨ g • vB = v := fun v => by
    obtain ⟨gA, hA⟩ := hside vA
    obtain ⟨gB, hB⟩ := hside vB
    obtain ⟨g, hg⟩ := hside v
    rcases hA with hA | hA <;> rcases hB with hB | hB <;> rcases hg with hg | hg
    all_goals first
      | exact ⟨g * gA⁻¹, .inl (by rw [mul_smul, ← hA, inv_smul_smul, hg])⟩
      | exact ⟨g * gB⁻¹, .inr (by rw [mul_smul, ← hB, inv_smul_smul, hg])⟩
      | exact absurd (by rw [← hB, ← hA, mul_smul, inv_smul_smul] :
          (gA * gB⁻¹) • vB = vA) (hne _)
  have hfix : ∀ {z : Y} (hz : (z : E3) ∈ frontier Y) (p : Path.Homotopic.Quotient a z),
      hY a • Piece.of (hoff hz) p = Piece.of (hoff hz) p := fun {z} hz p => by
    obtain ⟨l, hl, -, hlc⟩ := hYl.isFibreClass.exists_loop z hz
    exact hYl.isFibreClass.smul_of _ l (fun t => hoff (hl t)) hlc p
  refine ⟨_, inferInstance, K.graph a, vA, vB, K.isTree_graph hloc, K.preservesAdj,
    K.noInversion hloc, hall, hne, fun v => ?_, fun g => ?_, fun g => ?_,
    fun g v w hvw hv hw => ?_⟩
  · obtain ⟨g, rfl | rfl⟩ := hall v <;> rw [← mul_smul, ← hYl.commute_fibreClass a g, mul_smul]
    exacts [congrArg _ (hfix haY _), congrArg _ (hfix hbY _)]
  · refine (smul_piece_eq_iff_side hC hW hU hI hc hcF hCY (hout haY) haC hbW (hoff hbY)
      (hoff haY) (Path.refl a) g).trans ?_
    rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_refl]
  · exact smul_piece_eq_iff_side hW hC ((union_comm W C).trans hU) (by rw [inter_comm, hI]) hc
      hcF hWY (hout hbY) hbW haC (hoff haY) (hoff hbY) γ g
  · obtain ⟨e, he⟩ : ∃ e, g • e = e := by
      rcases (K.graph_adj_iff hloc).1 hvw with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
      · exact ⟨e, K.ends_injective hloc (by rw [K.minus_smul, hv]) (by rw [K.plus_smul, hw])⟩
      · exact ⟨e, K.ends_injective hloc (by rw [K.minus_smul, hw]) (by rw [K.plus_smul, hv])⟩
    obtain ⟨z, hz, q, rfl⟩ := e.exists_of
    obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
    obtain ⟨k, hk⟩ := (Piece.smul_mk_eq_iff g hz p).1 he
    refine ⟨⟨z, hz⟩, p, k, ?_⟩
    rw [← hk]
    exact ((fundamentalGroupMulEquivOfPath p).apply_symm_apply _).symm

namespace IsSeifertLevel

variable (hYl : IsSeifertLevel u Y hY) (hF : IsInnerTorus F) (hC : IsClosed C) (hW : IsClosed W)
  (hU : C ∪ W = Y) (hI : Subtype.val ⁻¹' (C ∩ W) = F) (hCY : C ⊆ Y) (hWY : W ⊆ Y) {a b : Y}
  (haY : (a : E3) ∈ frontier Y) (hbY : (b : E3) ∈ frontier Y) (haC : (a : E3) ∈ C)
  (hbW : (b : E3) ∈ W) (γ : Path a b)
include hYl hF hC hW hU hI haY hbY

/-- **A class with a power on the fibre is conjugate into a side.** -/
theorem exists_conj_mem_side {x : FundamentalGroup Y a} {k : ℕ} (hk : 0 < k)
    (hx : x ^ k ∈ Subgroup.zpowers (hY a)) :
    ∃ g : FundamentalGroup Y a,
      g * x * g⁻¹ ∈ (FundamentalGroup.map
          (⟨inclusion hCY, continuous_inclusion hCY⟩ : C(C, Y)) ⟨a, haC⟩).range ∨
        fundamentalGroupMulEquivOfPath γ (g * x * g⁻¹) ∈ (FundamentalGroup.map
          (⟨inclusion hWY, continuous_inclusion hWY⟩ : C(W, Y)) ⟨b, hbW⟩).range := by
  obtain ⟨V, _, T, vA, vB, hT, hadj, hinv, hall, -, hfix, hA, hB, -⟩ :=
    hYl.exists_sideTree hF hC hW hU hI hCY hWY haY hbY haC hbW γ
  obtain ⟨v, hv⟩ := exists_fixed_of_pow_fixed hT hadj hinv hk (v := vA)
    (MulAction.mem_stabilizer_iff.1
      ((Subgroup.zpowers_le.2 (MulAction.mem_stabilizer_iff.2 (hfix vA))) hx))
  obtain ⟨g, hg⟩ := hall v
  refine ⟨g⁻¹, hg.imp (fun hg => (hA _).1 ?_) fun hg => (hB _).1 ?_⟩ <;>
    rw [inv_inv, mul_smul, hg, mul_smul, hv, ← hg, inv_smul_smul]

/-- **A class with a power on the fibre in both sides is a power of the fibre.** -/
theorem mem_zpowers_of_mem_sides
    (hroot : ∀ (z : F), ∀ v ∈ (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(F, Y)) z).range,
      ∀ k : ℕ, 0 < k → v ^ k ∈ Subgroup.zpowers (hY z) → v ∈ Subgroup.zpowers (hY z))
    {x g : FundamentalGroup Y a} {k : ℕ} (hk : 0 < k) (hx : x ^ k ∈ Subgroup.zpowers (hY a))
    (hxA : x ∈ (FundamentalGroup.map
      (⟨inclusion hCY, continuous_inclusion hCY⟩ : C(C, Y)) ⟨a, haC⟩).range)
    (hxB : fundamentalGroupMulEquivOfPath γ (g * x * g⁻¹) ∈ (FundamentalGroup.map
      (⟨inclusion hWY, continuous_inclusion hWY⟩ : C(W, Y)) ⟨b, hbW⟩).range) :
    x ∈ Subgroup.zpowers (hY a) := by
  obtain ⟨V, _, T, vA, vB, hT, hadj, -, -, hne, -, hA, hB, hedge⟩ :=
    hYl.exists_sideTree hF hC hW hU hI hCY hWY haY hbY haC hbW γ
  have h2 : x • g⁻¹ • vB = g⁻¹ • vB := by
    rw [eq_inv_smul_iff, ← mul_smul, ← mul_smul]
    exact (hB _).2 hxB
  obtain ⟨w, hw, hxw⟩ := exists_adj_fixed hT hadj (hne g⁻¹).symm ((hA x).2 hxA) h2
  obtain ⟨z, p, hz⟩ := hedge x vA w hw ((hA x).2 hxA) hxw
  obtain ⟨j, hj⟩ := hroot z _ hz k hk (by
    obtain ⟨i, hi⟩ := hx
    exact ⟨i, by
      simp only
      rw [← map_pow, ← hi, map_zpow, hYl.isFibreClass.natural]⟩)
  refine ⟨j, (fundamentalGroupMulEquivOfPath p).injective ?_⟩
  simp only at hj ⊢
  rw [map_zpow, hYl.isFibreClass.natural, hj]

end IsSeifertLevel

end LowDimensionalTopology.Tower

end
