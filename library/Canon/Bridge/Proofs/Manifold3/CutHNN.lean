/-
The fundamental group along a non-separating collared surface.
-/
import Canon.Lemmas.GroupTheory.TreeHNN
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.PieceGroups
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Tree

/-!
# The fundamental group along a non-separating surface

Let `σ a` and `σ b` lead in the complement of a connected collared set from the base point to the
points at heights `1` and `-1` over a point `s` of the set, so that the set does not separate.
When the complement is π₁-injective the fundamental group is the HNN extension of the group of
the complement whose stable letter goes out along `σ b`, across the set and back along `σ a`, and
which pairs the two copies of the group of the set.

## Main definitions

* `Canon.TwoSidedCut.complHom`: the group of the complement in the group of the space.
* `Canon.TwoSidedCut.sideHom`: the group of the set in that of the complement, on either side.
* `Canon.TwoSidedCut.crossing`: the stable letter.

## Main results

* `Canon.TwoSidedCut.crossing_mul_sideHom`: the stable letter conjugates one copy to the other.
* `Canon.TwoSidedCut.exists_hnn_bijective`: the splitting.
* `Canon.TwoSidedCut.exists_hnn_bijective_of_isPi1Injective`: the splitting along a π₁-injective
  surface in a manifold.
-/

noncomputable section

open Set Topology Function
open scoped unitInterval
open Path.Homotopic.Quotient renaming mk → qmk
open Path.Homotopic (Quotient)

namespace Canon.TwoSidedCut

variable {M : Type*} [TopologicalSpace M] (C : TwoSidedCut M) {x₀ : M} (hx₀ : x₀ ∈ C.surfaceᶜ)

/-- The fundamental group of the complement of the set, mapped to that of the space. -/
def complHom : FundamentalGroup ↥C.surfaceᶜ ⟨x₀, hx₀⟩ →* FundamentalGroup M x₀ :=
  FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥C.surfaceᶜ, M)) ⟨x₀, hx₀⟩

/-- The set pushed along the collar to height `a` in the complement. -/
def sideMap {a : ℝ} (ha : a ≠ 0) : C(C.surface, ↥C.surfaceᶜ) :=
  ⟨fun y => ⟨C.collar (y, a), fun h => ha (C.collar_mem_surface_iff.1 h)⟩,
    (C.isOpenEmbedding.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩

variable {s : C.surface} {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
  (σa : Path (⟨x₀, hx₀⟩ : ↥C.surfaceᶜ) (C.sideMap ha s))
  (σb : Path (⟨x₀, hx₀⟩ : ↥C.surfaceᶜ) (C.sideMap hb s))

/-- The fundamental group of the set in that of its complement, through the side at height `a`
and the path `σa`. -/
def sideHom : FundamentalGroup C.surface s →* FundamentalGroup ↥C.surfaceᶜ ⟨x₀, hx₀⟩ :=
  (FundamentalGroup.fundamentalGroupMulEquivOfPath σa).symm.toMonoidHom.comp
    (FundamentalGroup.map (C.sideMap ha) s)

/-- A path in the complement as a path in the space, with ends in normal form. -/
def sidePath : Path x₀ (C.collar (s, a)) := σa.map continuous_subtype_val

/-- The loop out along `σb`, along the fibre to height `a` and back along `σa`. -/
def crossing : FundamentalGroup M x₀ :=
  FundamentalGroup.fromPath ((qmk (C.sidePath hx₀ hb σb)).trans
    ((qmk (C.fibrePath s b a)).trans (qmk (C.sidePath hx₀ ha σa)).symm))

private theorem conj_symm_apply {X : Type*} [TopologicalSpace X] {x y : X} (p : Path x y)
    (q : FundamentalGroup X y) :
    (FundamentalGroup.fundamentalGroupMulEquivOfPath p).symm q =
      FundamentalGroup.fromPath ((qmk p).trans (q.toPath.trans (qmk p).symm)) := by
  rfl

private theorem complHom_sideHom (l : Path s s) :
    C.complHom hx₀ (C.sideHom hx₀ ha σa (qmk l)) = FundamentalGroup.fromPath
      ((qmk (C.sidePath hx₀ ha σa)).trans
        ((qmk ((l.prod (Path.refl a)).map C.isOpenEmbedding.continuous)).trans
          (qmk (C.sidePath hx₀ ha σa)).symm)) := by
  show qmk ((σa.trans ((l.map (C.sideMap ha).continuous).trans σa.symm)).map
    continuous_subtype_val) = _
  simp only [Path.map_trans, Path.Homotopic.Quotient.mk_trans]
  rfl

/-- The stable letter conjugates the one copy of the group of the set to the other. -/
theorem crossing_mul_sideHom (c : FundamentalGroup C.surface s) :
    C.crossing hx₀ ha hb σa σb * C.complHom hx₀ (C.sideHom hx₀ hb σb c) =
      C.complHom hx₀ (C.sideHom hx₀ ha σa c) * C.crossing hx₀ ha hb σa σb := by
  induction c using Path.Homotopic.Quotient.ind with | mk l =>
  set A : Quotient x₀ (C.collar (s, a)) := qmk (C.sidePath hx₀ ha σa)
  set B : Quotient x₀ (C.collar (s, b)) := qmk (C.sidePath hx₀ hb σb)
  set F : Quotient (C.collar (s, b)) (C.collar (s, a)) := qmk (C.fibrePath s b a)
  set la : Quotient (C.collar (s, a)) (C.collar (s, a)) :=
    qmk ((l.prod (Path.refl a)).map C.isOpenEmbedding.continuous)
  set lb : Quotient (C.collar (s, b)) (C.collar (s, b)) :=
    qmk ((l.prod (Path.refl b)).map C.isOpenEmbedding.continuous)
  have hsq : lb.trans F = F.trans la := by
    have h := C.map_collar_eq (qmk ((l.prod (Path.refl b)).trans
        ((Path.refl s).prod (Path.segment b a))))
      (qmk (((Path.refl s).prod (Path.segment b a)).trans (l.prod (Path.refl a)))) (by
        rw [Path.Homotopic.projLeft, ← Path.Homotopic.Quotient.mk_map,
          Path.Homotopic.projLeft, ← Path.Homotopic.Quotient.mk_map]
        simp only [Path.map_trans, Path.Homotopic.Quotient.mk_trans]
        exact (Path.Homotopic.Quotient.trans_refl (qmk l)).trans
          (Path.Homotopic.Quotient.refl_trans (qmk l)).symm)
    change qmk (Path.map _ C.collarMap.continuous) = qmk (Path.map _ C.collarMap.continuous) at h
    simp only [Path.map_trans, Path.Homotopic.Quotient.mk_trans] at h
    exact h
  rw [complHom_sideHom, complHom_sideHom, FundamentalGroup.mul_def, FundamentalGroup.mul_def]
  show ((B.trans (lb.trans B.symm)).trans (B.trans (F.trans A.symm))) =
    (B.trans (F.trans A.symm)).trans (A.trans (la.trans A.symm))
  simp only [Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc B.symm B, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans, ← Path.Homotopic.Quotient.trans_assoc A.symm A,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
    ← Path.Homotopic.Quotient.trans_assoc lb, hsq, Path.Homotopic.Quotient.trans_assoc]

section Splitting

variable (hb' : b = -1) (ha' : a = 1) [T2Space M] [PathConnectedSpace M]
  [LocallyPathConnectedSpace M]
  (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N → l.Homotopic (Path.refl a))
  (hS : PathConnectedSpace C.surface)

include ha' hb' hloc hS

/-- **Splitting along a non-separating collared set.** When the complement is π₁-injective, the
fundamental group is the HNN extension of the group of the complement along the two copies of the
group of the set, with the crossing as stable letter. -/
theorem exists_hnn_bijective (hinj : Injective (C.complHom hx₀)) :
    ∃ (φ : (C.sideHom hx₀ hb σb).range ≃* (C.sideHom hx₀ ha σa).range)
      (hconj : ∀ c : (C.sideHom hx₀ hb σb).range,
        C.crossing hx₀ ha hb σa σb * C.complHom hx₀ (c : _) =
          C.complHom hx₀ (φ c : _) * C.crossing hx₀ ha hb σa σb),
      (∀ c, (φ ⟨C.sideHom hx₀ hb σb c, c, rfl⟩ : _) = C.sideHom hx₀ ha σa c) ∧
      Bijective (HNNExtension.lift (C.complHom hx₀) (C.crossing hx₀ ha hb σa σb) hconj) := by
  subst ha' hb'
  let j := C.complHom hx₀
  let fa := C.sideHom hx₀ ha σa
  let fb := C.sideHom hx₀ hb σb
  let t := C.crossing hx₀ ha hb σa σb
  have rel : ∀ c, t * j (fb c) = j (fa c) * t := C.crossing_mul_sideHom hx₀ ha hb σa σb
  have eq_of : ∀ c c', fb c = fb c' → fa c = fa c' := fun c c' h =>
    hinj (mul_right_cancel (b := t) (by rw [← rel, ← rel, h]))
  have eq_of' : ∀ c c', fa c = fa c' → fb c = fb c' := fun c c' h =>
    hinj (mul_left_cancel (a := t) (by rw [rel, rel, h]))
  let φ : fb.range ≃* fa.range :=
    MulEquiv.ofBijective
      (MonoidHom.mk' (fun x => ⟨fa x.2.choose, _, rfl⟩) fun x y => Subtype.ext <| by
        show fa (x * y).2.choose = fa x.2.choose * fa y.2.choose
        rw [← map_mul]
        refine eq_of _ _ ?_
        rw [(x * y).2.choose_spec, map_mul, x.2.choose_spec, y.2.choose_spec]
        rfl)
      ⟨fun x y h => Subtype.ext <| by
          rw [← x.2.choose_spec, ← y.2.choose_spec]
          exact eq_of' _ _ (congrArg Subtype.val h :),
        fun y => ⟨⟨fb y.2.choose, _, rfl⟩, Subtype.ext <| by
          refine (eq_of _ _ ?_).trans y.2.choose_spec
          exact (⟨fb y.2.choose, _, rfl⟩ : fb.range).2.choose_spec⟩⟩
  have hφ : ∀ c, (φ ⟨fb c, c, rfl⟩ : _) = fa c := fun c =>
    eq_of _ _ (⟨fb c, c, rfl⟩ : fb.range).2.choose_spec
  have hconj : ∀ c : fb.range, t * j c = j (φ c : _) * t := fun c => by
    obtain ⟨x, c, rfl⟩ := c
    rw [hφ, rel]
  refine ⟨φ, hconj, hφ, ?_⟩
  -- the edge at the base vertex
  let A : Quotient x₀ (C.collar (s, 1)) := qmk (C.sidePath hx₀ ha σa)
  let B : Quotient x₀ (C.collar (s, -1)) := qmk (C.sidePath hx₀ hb σb)
  let F : Quotient (C.collar (s, -1)) (C.collar (s, 1)) := qmk (C.fibrePath s (-1) 1)
  let e : Piece x₀ C.surface := C.edgeAt A
  let v : Piece x₀ C.surfaceᶜ := Piece.of hx₀ (.refl x₀)
  have hplus : C.plus e = v := by
    refine (C.side_edgeAt one_ne_zero ha (by norm_num) A).trans ?_
    refine (Piece.of_eq_of_iff.2 ⟨C.sidePath hx₀ ha σa, fun u => (σa u).2, ?_⟩).symm
    rw [Path.Homotopic.Quotient.refl_trans]
  have hminus : C.minus e = t • v := by
    have h : C.edgeAt (A.trans F.symm) = e := by
      have := C.edgeAt_trans A ((Path.refl s).prod (Path.segment (-1 : ℝ) 1).symm)
      exact this
    rw [← h, Piece.smul_of]
    refine (C.side_edgeAt (neg_ne_zero.2 one_ne_zero) hb (by norm_num) _).trans ?_
    refine (Piece.of_eq_of_iff.2 ⟨C.sidePath hx₀ hb σb, fun u => (σb u).2, ?_⟩).symm
    show A.trans F.symm = (((B.trans (F.trans A.symm)).symm).trans (.refl x₀)).trans B
    have hs : (B.trans (F.trans A.symm)).symm = A.trans (F.symm.trans B.symm) := by
      simp only [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm, A, B, F,
        Path.trans_symm, Path.symm_symm]
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
    rw [hs, Path.Homotopic.Quotient.trans_refl]
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
  have hall : ∀ e' : Piece x₀ C.surface, ∃ g : FundamentalGroup M x₀, g • e = e' := fun e' => by
    obtain ⟨x, hx, p, rfl⟩ := e'.exists_of
    obtain ⟨η⟩ := hS.joined s ⟨x, hx⟩
    let η' : Quotient (s : M) x := qmk (η.map continuous_subtype_val)
    let q : Quotient x₀ x := (A.trans (C.out s 1).symm).trans η'
    refine ⟨(FundamentalGroup.fromPath (p.trans q.symm))⁻¹, ?_⟩
    rw [show e = Piece.of s.2 (A.trans (C.out s 1).symm) from rfl, Piece.smul_of, inv_inv,
      Piece.of_eq_of_iff]
    refine ⟨η.map continuous_subtype_val, fun u => (η u).2, ?_⟩
    show p = (((p.trans q.symm)).trans (A.trans (C.out s 1).symm)).trans η'
    rw [Path.Homotopic.Quotient.trans_assoc (p.trans q.symm), Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]
  have hedge : (C.graph x₀).Adj v (t • v) := by
    rw [← hplus, ← C.plus_smul, C.plus_smul, hplus, ← hminus, ← hplus]
    exact (C.adj_ends hloc e).symm
  refine HNNExtension.lift_bijective_of_tree (C.isTree_graph hloc)
    (fun g x y h => C.preservesAdj g h) v t hedge ?_
    (fun g h1 h2 => C.noInversion hloc g hedge h1 h2) j hinj ?_ ?_ hconj
  · intro x y hxy
    rcases (C.graph_adj_iff hloc).1 hxy with ⟨e', rfl, rfl⟩ | ⟨e', rfl, rfl⟩ <;>
      obtain ⟨g, rfl⟩ := hall e'
    · exact ⟨g, Or.inr ⟨by rw [C.plus_smul, hplus], by rw [C.minus_smul, hminus]⟩⟩
    · exact ⟨g, Or.inl ⟨by rw [C.plus_smul, hplus], by rw [C.minus_smul, hminus]⟩⟩
  · refine Subgroup.ext fun g => ?_
    have h := Piece.smul_mk_eq_iff g hx₀ (Path.refl x₀)
    have hj : ∀ c, (FundamentalGroup.fundamentalGroupMulEquivOfPath (Path.refl x₀)).symm
        (j c) = j c := fun c => by
      rw [conj_symm_apply, ← Path.Homotopic.Quotient.mk_symm, Path.refl_symm,
        Path.Homotopic.Quotient.mk_refl]
      exact (Path.Homotopic.Quotient.refl_trans _).trans (Path.Homotopic.Quotient.trans_refl _)
    rw [MulAction.mem_stabilizer_iff]
    refine Iff.trans ?_ h.symm
    constructor
    · rintro ⟨c, rfl⟩; exact ⟨c, (hj c).trans rfl⟩
    · rintro ⟨c, rfl⟩; exact ⟨c, (hj c).symm⟩
  · intro k hk
    have hv : j k • v = v := by
      have : j k ∈ j.range := ⟨k, rfl⟩
      obtain ⟨c, hc⟩ := this
      rw [Piece.smul_of]
      induction k using Path.Homotopic.Quotient.ind with | mk l =>
      refine (Piece.of_eq_of_iff.2 ⟨l.map continuous_subtype_val, fun u => (l u).2, ?_⟩)
      show Path.Homotopic.Quotient.refl x₀ =
        ((qmk (l.map continuous_subtype_val)).symm.trans (.refl x₀)).trans
          (qmk (l.map continuous_subtype_val))
      simp
    have hke : j k • e = e := C.ends_injective hloc
      (by rw [C.minus_smul, hminus, hk]) (by rw [C.plus_smul, hplus, hv])
    let γ : Path x₀ (s : M) := (C.sidePath hx₀ ha σa).trans
      ((C.fibrePath s 0 1).cast (C.collar_zero s).symm rfl).symm
    have he : e = Piece.of s.2 (qmk γ) := by
      show Piece.of s.2 (A.trans (C.out s 1).symm) = _
      rw [C.out_eq, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
    obtain ⟨c, hc⟩ := (Piece.smul_mk_eq_iff (j k) s.2 γ).1 (he ▸ hke)
    refine ⟨c, hinj ?_⟩
    rw [← hc]
    induction c using Path.Homotopic.Quotient.ind with | mk l =>
    have h := C.out_trans_collar (l.prod (Path.refl (1 : ℝ)))
    set la : Quotient (C.collar (s, 1)) (C.collar (s, 1)) :=
      qmk ((l.prod (Path.refl (1 : ℝ))).map C.isOpenEmbedding.continuous)
    change (C.out s 1).trans la = (qmk (l.map continuous_subtype_val)).trans (C.out s 1) at h
    rw [complHom_sideHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, conj_symm_apply]
    show A.trans (la.trans A.symm) =
      (qmk γ).trans ((qmk (l.map continuous_subtype_val)).trans (qmk γ).symm)
    have hγ : qmk γ = A.trans (C.out s 1).symm := by
      rw [C.out_eq, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
    have hγ' : (qmk γ).symm = (C.out s 1).trans A.symm := by
      rw [C.out_eq, ← Path.Homotopic.Quotient.mk_symm, show γ.symm = _ from Path.trans_symm _ _,
        Path.symm_symm, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
    rw [hγ', hγ, ← Path.Homotopic.Quotient.trans_assoc (qmk (l.map continuous_subtype_val)), ← h]
    simp only [Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc (C.out s 1).symm (C.out s 1),
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

/-- **Splitting along a π₁-injective non-separating surface in a manifold.** -/
theorem exists_hnn_bijective_of_isPi1Injective (hM : IsTopologicalManifoldWithBoundary 3 M)
    (hinj : IsPi1Injective C.surface) :
    ∃ (φ : (C.sideHom hx₀ hb σb).range ≃* (C.sideHom hx₀ ha σa).range)
      (hconj : ∀ c : (C.sideHom hx₀ hb σb).range,
        C.crossing hx₀ ha hb σa σb * C.complHom hx₀ (c : _) =
          C.complHom hx₀ (φ c : _) * C.crossing hx₀ ha hb σa σb),
      (∀ c, (φ ⟨C.sideHom hx₀ hb σb c, c, rfl⟩ : _) = C.sideHom hx₀ ha σa c) ∧
      Bijective (HNNExtension.lift (C.complHom hx₀) (C.crossing hx₀ ha hb σa σb) hconj) :=
  C.exists_hnn_bijective hx₀ ha hb σa σb hb' ha' hloc hS
    (C.isPi1Injective_compl hM hinj ⟨x₀, hx₀⟩)

end Splitting

end Canon.TwoSidedCut

end
