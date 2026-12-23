import Canon.Lemmas.GroupTheory.TreeAction.ResiduallyFinite
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Tree

/-!
# Residual finiteness along a collared set

Let a compact connected space be cut along a compact collared set, as a 3-manifold is along
tori. Its fundamental group acts on the tree of the cut with finitely many orbits of vertices,
stabilised by the groups of the pieces, and edges stabilised by the groups of the components of
the set. So the group is residually finite as soon as each piece has, for most exponents `n`, finite
quotients that see the groups at its ends exactly modulo `n`-th powers and separate finitely
many given elements from them.

## Main results

* `Canon.TwoSidedCut.finite_orbits`: finitely many orbits of vertices.
* `Canon.TwoSidedCut.residuallyFinite_fundamentalGroup`: the criterion.
-/

noncomputable section

open Set Topology MulAction
open Path.Homotopic.Quotient renaming mk → qmk
open Path.Homotopic (Quotient)

namespace Canon.TwoSidedCut

variable {M : Type*} [TopologicalSpace M] (C : TwoSidedCut M) {x₀ : M}

/-- The subgroup of an end of a piece: the classes of loops in the set at a point `s`, moved to
the base point along the path to the piece, a path inside the piece to the point of the collar
next to `s`, and back along the fibre. -/
def IsEndSubgroup {x : M} (γ : Path x₀ x) (E : Subgroup (FundamentalGroup M x₀)) : Prop :=
  ∃ (s : C.surface) (a : ℝ) (η : Path x (C.collar (s, a))) (δ : Path x₀ (s : M)),
    (a = 1 ∨ a = -1) ∧ (∀ t, η t ∉ C.surface) ∧
      qmk δ = ((qmk γ).trans (qmk η)).trans (C.out s a).symm ∧
      E = CharacterVariety.pi1Image C.surface s δ

variable [T2Space M] [CompactSpace M] [PathConnectedSpace M] [LocallyPathConnectedSpace M]

/-- The pieces over the complement of the set form finitely many orbits. -/
theorem finite_orbits :
    Finite (orbitRel.Quotient (FundamentalGroup M x₀) (Piece x₀ C.surfaceᶜ)) := by
  classical
  -- what is left off the middle of the collar is compact and meets every piece
  set Q : Set M := (C.collar '' {q | q.2 ∈ Ioo (-1 : ℝ) 1})ᶜ
  have hQ : IsCompact Q := (C.isOpenEmbedding.isOpenMap _
    (isOpen_Ioo.preimage continuous_snd)).isClosed_compl.isCompact
  have hQS : Q ⊆ C.surfaceᶜ := fun y hy hyS =>
    hy ⟨(⟨y, hyS⟩, 0), by norm_num, C.collar_zero ⟨y, hyS⟩⟩
  have hopen : IsOpen C.surfaceᶜ := C.isCompact.isClosed.isOpen_compl
  obtain ⟨b, hbQ, hb, hcover⟩ := hQ.elim_finite_subcover_image
    (b := Q) (c := fun y => pathComponentIn C.surfaceᶜ y)
    (fun y _ => hopen.pathComponentIn y)
    (fun y hy => mem_iUnion₂.2 ⟨y, hy, mem_pathComponentIn_self (hQS hy)⟩)
  let Ω := orbitRel.Quotient (FundamentalGroup M x₀) (Piece x₀ C.surfaceᶜ)
  let f : b → Ω := fun y => Quotient.mk''
    (Piece.of (x := (y : M)) (hQS (hbQ y.2)) (qmk (PathConnectedSpace.somePath x₀ (y : M))))
  have := hb.to_subtype
  refine Finite.of_surjective f fun ω => ?_
  obtain ⟨v, rfl⟩ := Quotient.mk''_surjective ω
  obtain ⟨x, hx, p, rfl⟩ := v.exists_of
  -- a point of the piece in `Q`
  obtain ⟨z, hz, hxz⟩ : ∃ z ∈ Q, JoinedIn C.surfaceᶜ x z := by
    by_cases hxc : x ∈ Q
    · exact ⟨x, hxc, JoinedIn.refl hx⟩
    obtain ⟨⟨s, t⟩, ht, rfl⟩ := not_notMem.1 hxc
    have ht0 : t ≠ 0 := fun h => hx (C.collar_mem_surface_iff.2 h)
    refine ⟨C.collar (s, if 0 < t then 1 else -1), ?_, C.fibrePath s t _, fun u hu => ?_⟩
    · rintro ⟨q, hq, he⟩
      rw [C.isOpenEmbedding.injective he] at hq
      by_cases h : 0 < t
      · exact absurd hq.2 (by simp [h])
      · exact absurd hq.1 (by simp [h])
    · rw [fibrePath_apply, C.collar_mem_surface_iff, AffineMap.lineMap_apply_ring'] at hu
      obtain ⟨h0, h1⟩ := u.2
      by_cases h : 0 < t
      · rw [if_pos h] at hu
        have hu0 : (u : ℝ) = 0 := by nlinarith [mul_nonneg (sub_nonneg.2 h1) h.le]
        rw [hu0] at hu
        linarith
      · rw [if_neg h] at hu
        have : t < 0 := lt_of_le_of_ne (not_lt.1 h) ht0
        have hu0 : (u : ℝ) = 0 := by
          nlinarith [mul_nonneg (sub_nonneg.2 h1) (neg_nonneg.2 this.le)]
        rw [hu0] at hu
        linarith
  obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (hcover hz)
  obtain ⟨η, hη⟩ := hxz.trans hzy.symm
  refine ⟨⟨y, hy⟩, Quotient.sound' ?_⟩
  show Piece.of (x := y) _ (qmk (PathConnectedSpace.somePath x₀ y)) ∈
    orbit (FundamentalGroup M x₀) (Piece.of hx p)
  set q := qmk (PathConnectedSpace.somePath x₀ y)
  refine ⟨(FundamentalGroup.fromPath (q.trans ((p.trans (qmk η)).symm)))⁻¹, ?_⟩
  show _ • Piece.of hx p = _
  rw [Piece.smul_of, inv_inv, ← Piece.of_trans hx (hQS (hbQ hy)) _ η hη]
  congr 1
  show ((q.trans (p.trans (qmk η)).symm).trans p).trans (qmk η) = q
  rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]

variable (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
  l.Homotopic (Path.refl a))

include hloc

omit [CompactSpace M] in
/-- The stabiliser of a neighbouring pair of pieces is the subgroup of an end. -/
theorem exists_isEndSubgroup_of_adj {x : M} (hx : x ∉ C.surface) (γ : Path x₀ x)
    {w : Piece x₀ C.surfaceᶜ}
    (h : (C.graph x₀).Adj (Piece.of (W := C.surfaceᶜ) hx (qmk γ)) w) :
    ∃ E, C.IsEndSubgroup γ E ∧ ∀ g, g ∈ E ↔
      g • Piece.of (W := C.surfaceᶜ) hx (qmk γ) = Piece.of (W := C.surfaceᶜ) hx (qmk γ) ∧
        g • w = w := by
  -- the edge and its side towards the piece
  obtain ⟨a, ha, e, he, hfix⟩ : ∃ (a : ℝ) (ha : a = 1 ∨ a = -1) (e : Piece x₀ C.surface),
      C.side (show a ≠ 0 by rcases ha with rfl | rfl <;> norm_num) e =
        Piece.of (W := C.surfaceᶜ) hx (qmk γ) ∧
      ∀ g : FundamentalGroup M x₀, g • e = e ↔
        g • Piece.of (W := C.surfaceᶜ) hx (qmk γ) = Piece.of (W := C.surfaceᶜ) hx (qmk γ) ∧
          g • w = w := by
    rcases (C.graph_adj_iff hloc).1 h with ⟨e, h₁, h₂⟩ | ⟨e, h₁, h₂⟩
    · refine ⟨-1, Or.inr rfl, e, h₁, fun g => ?_⟩
      rw [← h₁, ← h₂, ← C.minus_smul, ← C.plus_smul]
      exact ⟨fun hg => by rw [hg]; exact ⟨rfl, rfl⟩, fun hg => C.ends_injective hloc hg.1 hg.2⟩
    · refine ⟨1, Or.inl rfl, e, h₂, fun g => ?_⟩
      rw [← h₁, ← h₂, ← C.minus_smul, ← C.plus_smul]
      exact ⟨fun hg => by rw [hg]; exact ⟨rfl, rfl⟩, fun hg => C.ends_injective hloc hg.2 hg.1⟩
  obtain ⟨y, hy, d, rfl⟩ := e.exists_of
  rw [side_of, Piece.of_eq_of_iff] at he
  obtain ⟨η, hη, hd⟩ := he
  obtain ⟨δ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective d
  refine ⟨CharacterVariety.pi1Image C.surface ⟨y, hy⟩ δ,
    ⟨⟨y, hy⟩, a, η.symm, δ, ha, fun t => hη (unitInterval.symm t), ?_, rfl⟩,
    fun g => (Piece.smul_mk_eq_iff g hy δ).symm.trans (hfix g)⟩
  rw [hd, Path.Homotopic.Quotient.mk_symm]
  simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl]

/-- **Residual finiteness along a collared set.** The fundamental group is residually finite
when each piece has, for most exponents, compatible finite quotients separating finitely many
elements from the subgroups of its ends. -/
theorem residuallyFinite_fundamentalGroup {l : Filter ℕ} [l.NeBot]
    (hpieces : ∀ (x : M) (hx : x ∈ C.surfaceᶜ) (γ : Path x₀ x) (S : Finset (FundamentalGroup M x₀))
      (P : Finset (Subgroup (FundamentalGroup M x₀) × FundamentalGroup M x₀)),
      (∀ s ∈ S, s ≠ 1 ∧ s ∈ CharacterVariety.pi1Image C.surfaceᶜ ⟨x, hx⟩ γ) →
      (∀ q ∈ P, C.IsEndSubgroup γ q.1 ∧
        q.2 ∈ CharacterVariety.pi1Image C.surfaceᶜ ⟨x, hx⟩ γ ∧ q.2 ∉ q.1) →
      ∀ᶠ n in l, ∃ K : Subgroup (FundamentalGroup M x₀),
        K ≤ CharacterVariety.pi1Image C.surfaceᶜ ⟨x, hx⟩ γ ∧
        (K.subgroupOf (CharacterVariety.pi1Image C.surfaceᶜ ⟨x, hx⟩ γ)).Normal ∧
        (K.subgroupOf (CharacterVariety.pi1Image C.surfaceᶜ ⟨x, hx⟩ γ)).FiniteIndex ∧
        (∀ E, C.IsEndSubgroup γ E → ∀ g, g ∈ K ∧ g ∈ E ↔ ∃ y ∈ E, y ^ n = g) ∧
        (∀ s ∈ S, s ∉ K) ∧ ∀ q ∈ P, ∀ g ∈ K, g⁻¹ * q.2 ∉ q.1) :
    Group.ResiduallyFinite (FundamentalGroup M x₀) := by
  classical
  have := C.finite_orbits (x₀ := x₀)
  refine TreeAction.residuallyFinite_of_eventually (l := l) (C.isTree_graph hloc)
    (fun g {a b} h => C.preservesAdj g h) (fun g a b h => C.noInversion hloc g h)
    fun v S P hS hP => ?_
  obtain ⟨x, hx, c, rfl⟩ := v.exists_of
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective c
  set H := CharacterVariety.pi1Image C.surfaceᶜ ⟨x, hx⟩ γ with hHdef
  have hH : ∀ g, g ∈ H ↔ g • Piece.of (W := C.surfaceᶜ) hx (qmk γ) = Piece.of hx (qmk γ) :=
    fun g => (Piece.smul_mk_eq_iff g hx γ).symm
  have hstab : stabilizer (FundamentalGroup M x₀) (Piece.of (W := C.surfaceᶜ) hx (qmk γ)) = H :=
    Subgroup.ext fun g => (hH g).symm
  choose E hE hEmem using
    fun (w) (h : (C.graph x₀).Adj (Piece.of (W := C.surfaceᶜ) hx (qmk γ)) w) =>
      C.exists_isEndSubgroup_of_adj hloc hx γ h
  let P' : Finset (Subgroup (FundamentalGroup M x₀) × FundamentalGroup M x₀) :=
    P.attach.image fun q : {q // q ∈ P} => (E q.1.1 (hP q.1 q.2).1, q.1.2)
  have hev := hpieces x hx γ S P' (fun s hs => ⟨(hS s hs).1, (hH s).2 (hS s hs).2⟩)
    (fun q hq => by
      obtain ⟨⟨q', hq'⟩, -, rfl⟩ := Finset.mem_image.1 hq
      exact ⟨hE _ _, (hH _).2 (hP q' hq').2.1,
        fun h => (hP q' hq').2.2 ((hEmem _ _ _).1 h).2⟩)
  refine hev.mono fun p hp => ?_
  obtain ⟨K, hKH, hKn, hKf, hKE, hKS, hKP⟩ := hp
  refine ⟨K, fun g hg => (hH g).1 (hKH hg), fun g hg y hy => ?_, hstab ▸ hKf, fun w hw g => ?_,
    hKS, fun q hq k hk he => ?_⟩
  · exact Subgroup.mem_subgroupOf.1 (hKn.conj_mem ⟨y, hKH hy⟩ hy ⟨g, (hH g).2 hg⟩)
  · constructor
    · rintro ⟨hg, hgw⟩
      obtain ⟨y, hy, hyg⟩ := (hKE _ (hE w hw) g).1
        ⟨hg, (hEmem w hw g).2 ⟨(hH g).1 (hKH hg), hgw⟩⟩
      exact ⟨y, ((hEmem w hw y).1 hy).1, ((hEmem w hw y).1 hy).2, hyg⟩
    · rintro ⟨y, hy₁, hy₂, hyg⟩
      obtain ⟨hg, hgE⟩ := (hKE _ (hE w hw) g).2 ⟨y, (hEmem w hw y).2 ⟨hy₁, hy₂⟩, hyg⟩
      exact ⟨hg, ((hEmem w hw g).1 hgE).2⟩
  · refine hKP _ (Finset.mem_image.2 ⟨⟨q, hq⟩, Finset.mem_attach _ _, rfl⟩) k hk ?_
    refine (hEmem q.1 (hP q hq).1 _).2 ⟨?_, by rw [mul_smul, ← he, inv_smul_smul]⟩
    rw [mul_smul, (hP q hq).2.1, inv_smul_eq_iff, (hH k).1 (hKH hk)]

end Canon.TwoSidedCut

end
