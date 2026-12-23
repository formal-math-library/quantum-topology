import Canon.Cluster.SurfaceMatrix
import Canon.Lemmas.Cluster.MutationFinite.BorderedSurface
import Canon.Lemmas.Cluster.MutationFinite.GluedMatrix

/-!
# A connected decomposable matrix is the matrix of a triangulated surface

The triangles glued from a block decomposition form a bordered surface with marked points whose
signed adjacency matrix is the given one.
-/

noncomputable section

namespace Cluster.Quiv

open ClusterAlgebra (BlockType)

-- the edges of the glued triangles are a nested sum of subtypes
set_option synthInstance.maxSize 512

variable {V : Type} [Fintype V] [DecidableEq V] {L : List (Block V)} {A : Matrix V V ℤ}

/-- Two glued triangles of a connected matrix without a side on the boundary have fewer than three
vertices after the gluing. -/
theorem card_vertices_lt_three [Nontrivial V] (hL : IsDecomposition L A) (hc : IsConnectedQuiver A)
    (hF : Nat.card (GluedFace L) = 2)
    (hb : ∀ f k, ¬ Surface.IdealRealization.IsBoundarySide (gluedSide L) f k) :
    Nat.card (Quot (Surface.CornerGlued (gluedSide L))) < 3 := by
  classical
  have hpos := slotSum_ne_zero hL hc
  have hsome : ∀ f k, ∃ v, gluedSide L f k = .inl v := fun f k =>
    (gluedSide_cases L f k).resolve_right fun h =>
      hb f k fun p hp => eq_of_gluedSide_eq_of_none L h hp
  obtain ⟨f, g, hfg, hall⟩ := Finset.card_eq_two.1
    (show (Finset.univ : Finset (GluedFace L)).card = 2 by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hF])
  have hfacecases : ∀ h : GluedFace L, h = f ∨ h = g := fun h => by
    have := Finset.mem_univ h
    rw [hall] at this
    simpa using this
  -- no triangle is folded: it would be a block of type III, IV or V, with too few triangles
  have hinj : ∀ h : GluedFace L, Function.Injective (gluedSide L h) := by
    intro h
    by_contra hni
    obtain ⟨k, hk⟩ : ∃ k, gluedSide L h k = gluedSide L h (k + 1) := by
      by_contra hno
      push Not at hno
      exact hni (Surface.injective_of_forall_ne_add_one hno)
    obtain ⟨v, hv⟩ := hsome h k
    rcases h with ⟨i, e⟩ | c
    · have hv' : gluedSide L (.inl ⟨i, e⟩) (k + 1) = .inl v := hk ▸ hv
      rw [gluedSide_eq_inl_iff, sideIndex_inl] at hv hv'
      obtain ⟨n, hn, hnl, hnv⟩ := hv
      obtain ⟨m, hm, hml, hmv⟩ := hv'
      have hbi := hL.valid _ (List.get_mem L i)
      obtain rfl : n = m := hbi.2.getElem_inj_iff.1 (hnv.trans hmv.symm)
      have hne := (blockFacesOK (L.get i).kind).2.1 e k n (hbi.1 ▸ hnl) hn hm
      have hlist : ∀ (t : BlockType) (n : ℕ), n < t.card → enclosingLabel t n ≠ n →
          (∃ (e : Fin (blockFaces t).length) (k : Fin 3), (blockFaces t).get e k = none) ∨
            3 ≤ (blockFaces t).length ∨ t = .four := by
        intro t n
        cases t <;> first | exact fun _ h => absurd rfl h | (intro _ _; decide +kernel)
      have hlen : (blockFaces (L.get i).kind).length ≤ 2 := by
        rw [← hF, ← Fintype.card_fin (blockFaces (L.get i).kind).length,
          ← Nat.card_eq_fintype_card]
        exact Nat.card_le_card_of_injective (fun e => (.inl ⟨i, e⟩ : GluedFace L)) fun a b h => by
          simpa using h
      rcases hlist _ n (hbi.1 ▸ hnl) hne with ⟨e', k', hnone⟩ | h | h
      · exact hb _ k' fun p hp =>
          eq_of_gluedSide_eq_of_none L ((sideIndex_inl_eq_none hL i e' k').2 hnone) hp
      · omega
      · -- the outlets of a block of type IV lie on one side only
        have hlen4 : (blockFaces (L.get i).kind).length = 2 := by rw [h]; rfl
        have hone : ∀ q : GluedFace L, ∃ e, q = .inl ⟨i, e⟩ := by
          intro q
          by_contra hq
          push Not at hq
          have hle : (Finset.univ.map ⟨fun e : Fin (blockFaces (L.get i).kind).length =>
              (.inl ⟨i, e⟩ : GluedFace L), fun a b h => by simpa using h⟩) ⊆
              Finset.univ.erase q := by
            intro x hx
            simp only [Finset.mem_map] at hx
            obtain ⟨e, -, rfl⟩ := hx
            exact Finset.mem_erase.2 ⟨fun h => hq e h.symm, Finset.mem_univ _⟩
          have := Finset.card_le_card hle
          rw [Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Finset.card_univ, Fintype.card_fin, ← Nat.card_eq_fintype_card, hF, hlen4] at this
          omega
        have h0 : 0 < (L.get i).vert.length := by rw [hbi.1, h]; decide
        have hout : (L.get i).slots (L.get i).vert[0] = 1 := by
          rw [Block.slots_getElem hbi h0, h]
          rfl
        have htwo := hpos (L.get i).vert[0]
        have hL1 : ∀ j : Fin L.length, j = i := by
          intro j
          have hj0 : 0 < (blockFaces (L.get j).kind).length := by
            cases (L.get j).kind <;> decide
          obtain ⟨e', he'⟩ := hone (.inl ⟨j, ⟨0, hj0⟩⟩)
          exact congrArg Sigma.fst (Sum.inl_injective he')
        have hone' : slotSum L (L.get i).vert[0] = 1 := by
          rw [slotSum_eq_sum_fin, Finset.sum_eq_single i (fun j _ hj => absurd (hL1 j) hj)
            (fun h => absurd (Finset.mem_univ i) h), hout]
        obtain ⟨e', he'⟩ := hone (.inr ⟨_, hone'⟩)
        exact Sum.inr_ne_inl he'
    · have hk' : ∀ k : Fin 3, k = 0 → k + 1 ≠ 0 := by decide
      have hv' : gluedSide L (.inr c) (k + 1) = .inl v := hk ▸ hv
      rw [gluedSide_eq_inl_iff, sideIndex] at hv hv'
      by_cases h0 : k = 0
      · rw [if_neg (hk' k h0)] at hv'
        simp at hv'
      · rw [if_neg h0] at hv
        simp at hv
  -- the second triangle reads the sides of the first in some order
  have hg : ∀ l, ∃ k, gluedSide L g l = gluedSide L f k := by
    intro l
    obtain ⟨v, hv⟩ := hsome g l
    have h2 := card_sides_inl hL hpos v
    have hmem : (g, l) ∈ (Finset.univ.filter fun p : GluedFace L × Fin 3 =>
        gluedSide L p.1 p.2 = Sum.inl v) := by simp [hv]
    obtain ⟨q, hq⟩ := Finset.card_pos.1 (show 0 < ((Finset.univ.filter
        fun p : GluedFace L × Fin 3 => gluedSide L p.1 p.2 = Sum.inl v).erase (g, l)).card by
      rw [Finset.card_erase_of_mem hmem]; omega)
    obtain ⟨hqne, hqv⟩ := Finset.mem_erase.1 hq
    rcases hfacecases q.1 with h | h
    · exact ⟨q.2, by rw [← h, (Finset.mem_filter.1 hqv).2, hv]⟩
    · exfalso
      refine hqne (Prod.ext h (hinj g ?_))
      rw [← h, (Finset.mem_filter.1 hqv).2, h, hv]
  choose σ hσ using hg
  have hσinj : Function.Injective σ := fun a b h =>
    hinj g ((hσ a).trans (h ▸ (hσ b).symm))
  have hcases : ∀ σ : Fin 3 → Fin 3, Function.Injective σ →
      (∀ k, σ (k + 1) = σ k + 1) ∨ ∀ k, σ (k + 1) = σ k + 2 := by decide +kernel
  rcases hcases σ hσinj with hrot | href
  · -- equal senses: all corners are one vertex
    have step : ∀ l, Quot.mk (Surface.CornerGlued (gluedSide L)) (f, σ l) =
          Quot.mk _ (g, l + 1) ∧
        Quot.mk (Surface.CornerGlued (gluedSide L)) (g, l) = Quot.mk _ (f, σ l + 1) := fun l =>
      ⟨Quot.sound (Surface.cornerGlued_of_side_eq _ (hσ l).symm
          fun h => hfg (congrArg Prod.fst h)),
        Quot.sound (Surface.cornerGlued_of_side_eq _ (hσ l)
          fun h => hfg (congrArg Prod.fst h).symm)⟩
    have hstep2 : ∀ l, Quot.mk (Surface.CornerGlued (gluedSide L)) (f, σ l) =
        Quot.mk _ (f, σ (l + 1 + 1)) := fun l => by
      rw [(step l).1, (step (l + 1)).2, hrot (l + 1)]
    have hsub : ∀ l, Quot.mk (Surface.CornerGlued (gluedSide L)) (g, l) =
        Quot.mk _ (f, σ (l + 1)) := fun l => by rw [(step l).2, hrot l]
    have hF' : ∀ k, Quot.mk (Surface.CornerGlued (gluedSide L)) (f, k) = Quot.mk _ (f, σ 0) := by
      intro k
      obtain ⟨l, rfl⟩ := (Finite.injective_iff_surjective.1 hσinj) k
      have e0 := hstep2 0
      have e2 := hstep2 2
      rcases (by decide : ∀ l : Fin 3, l = 0 ∨ l = 1 ∨ l = 2) l with rfl | rfl | rfl
      · rfl
      · exact ((show (2 : Fin 3) + 1 + 1 = 1 from rfl) ▸ e2).symm.trans
          ((show (0 : Fin 3) + 1 + 1 = 2 from rfl) ▸ e0).symm
      · exact ((show (0 : Fin 3) + 1 + 1 = 2 from rfl) ▸ e0).symm
    have : Subsingleton (Quot (Surface.CornerGlued (gluedSide L))) := by
      refine ⟨fun a b => ?_⟩
      have h1 : ∀ c, c = Quot.mk (Surface.CornerGlued (gluedSide L)) (f, σ 0) := by
        intro c
        induction c using Quot.ind with
        | mk p =>
          obtain ⟨h, k⟩ := p
          rcases hfacecases h with rfl | rfl
          · exact hF' k
          · rw [hsub k, hF']
      rw [h1 a, h1 b]
    exact lt_of_le_of_lt (Finite.card_le_one_iff_subsingleton.2 this) (by omega)
  · -- opposite senses: the matrix vanishes, against connectedness
    exfalso
    let T := Surface.IdealTriangulation.ofSide (gluedSide L) (gluedSide_surjective hL hpos)
      (sideLeTwo_gluedSide hL hpos)
    have harc : ∀ v : V, ¬ T.IsBoundaryEdge (.inl v) := fun v h =>
      (existsUnique_side_iff hL hpos (.inl v)).1 h v rfl
    have hid : ∀ v : V, T.standIn (.inl v) = .inl v := by
      intro v
      symm
      refine T.eq_standIn_iff.2 (Or.inr ⟨fun h k h1 h2 => ?_, rfl⟩)
      have h3 : ∀ k : Fin 3, k ≠ k + 1 := by decide
      exact h3 k (hinj h (h1.trans h2.symm))
    have hzero : ∀ v w, A v w = 0 := by
      intro v w
      rw [← signedAdjacency_gluedSide hL hpos T rfl v w ⟨_, harc v⟩ ⟨_, harc w⟩ rfl rfl,
        T.signedAdjacency_eq_sum, hall, Finset.sum_pair hfg]
      simp only [hid]
      have hsurj := Finite.injective_iff_surjective.1 hσinj
      by_cases hv : ∃ k, gluedSide L f k = .inl v
      · by_cases hw : ∃ k, gluedSide L f k = .inl w
        · obtain ⟨a, ha⟩ := hv
          obtain ⟨b, hb⟩ := hw
          obtain ⟨a', rfl⟩ := hsurj a
          obtain ⟨b', rfl⟩ := hsurj b
          change T.faceTerm f (.inl v) (.inl w) + T.faceTerm g (.inl v) (.inl w) = 0
          simp only [Surface.IdealTriangulation.faceTerm, show T.side = gluedSide L from rfl,
            ← ha, ← hb]
          simp only [hσ, (hinj f).eq_iff]
          have key : ∀ σ : Fin 3 → Fin 3, (∀ k, σ (k + 1) = σ k + 2) → ∀ a b : Fin 3,
              -(∑ k : Fin 3, ((if k = σ a ∧ k + 1 = σ b then (1 : ℤ) else 0) -
                (if k = σ b ∧ k + 1 = σ a then (1 : ℤ) else 0))) +
              -(∑ k : Fin 3, ((if σ k = σ a ∧ σ (k + 1) = σ b then (1 : ℤ) else 0) -
                (if σ k = σ b ∧ σ (k + 1) = σ a then (1 : ℤ) else 0))) = 0 := by
            decide +kernel
          exact key σ href a' b'
        · have h1 : ∀ h k, T.side h k ≠ .inl w := fun h k e => hw <| by
            rcases hfacecases h with rfl | rfl
            exacts [⟨k, e⟩, ⟨σ k, (hσ k).symm.trans e⟩]
          simp [Surface.IdealTriangulation.faceTerm, h1]
      · have h1 : ∀ h k, T.side h k ≠ .inl v := fun h k e => hv <| by
          rcases hfacecases h with rfl | rfl
          exacts [⟨k, e⟩, ⟨σ k, (hσ k).symm.trans e⟩]
        simp [Surface.IdealTriangulation.faceTerm, h1]
    obtain ⟨v, w, hvw⟩ := exists_pair_ne V
    obtain ⟨p⟩ := hc.preconnected v w
    cases p with
    | nil => exact hvw rfl
    | cons hab _ =>
      rw [SimpleGraph.fromRel_adj] at hab
      rcases hab.2 with h | h <;> exact h (hzero _ _)

end Cluster.Quiv

namespace Cluster

/-- **A connected block-decomposable matrix on at least three indices is the signed adjacency
matrix of a triangulated bordered surface with marked points.** -/
theorem Quiv.Decomposable.isSurfaceMatrix {W : Type*} [Fintype W] [DecidableEq W]
    {A : Matrix W W ℤ} (h : Quiv.Decomposable A) (hc : IsConnectedQuiver A) (h3 : 3 ≤ Fintype.card W) :
    IsSurfaceMatrix A := by
  classical
  obtain ⟨L₀, hL₀⟩ := h
  -- move to indices in `Type`
  let e₀ := Fintype.equivFin W
  let L := L₀.map (Quiv.Block.map e₀)
  let A' := Matrix.reindex e₀ e₀ A
  have hinj : ∀ b ∈ L₀, ∀ x, ∀ y ∈ b.vert, e₀ y = e₀ x → y = x :=
    fun b _ x y _ h => e₀.injective h
  have hL : Quiv.IsDecomposition L A' := by
    refine ⟨fun b hb => ?_, fun v => ?_, fun i j => ?_⟩
    · obtain ⟨b, hb', rfl⟩ := List.mem_map.1 hb
      exact (hL₀.valid b hb').map fun x _ y _ h => e₀.injective h
    · rw [← e₀.apply_symm_apply v, Quiv.slotSum_map _ fun b hb => hinj b hb _]
      exact hL₀.slots_le _
    · rw [← e₀.apply_symm_apply i, ← e₀.apply_symm_apply j,
        Quiv.blockSum_map _ (fun b hb => hinj b hb _) fun b hb => hinj b hb _, ← hL₀.sum_eq]
      simp [A']
  have hc' : IsConnectedQuiver A' := by
    let φ : (SimpleGraph.fromRel fun i j => A i j ≠ 0) →g
        (SimpleGraph.fromRel fun i j => A' i j ≠ 0) :=
      ⟨e₀, fun {a b} hab => by
        rw [SimpleGraph.fromRel_adj] at hab ⊢
        exact ⟨e₀.injective.ne hab.1, by simpa [A'] using hab.2⟩⟩
    exact hc.map φ e₀.surjective
  have : Nontrivial (Fin (Fintype.card W)) := Fin.nontrivial_iff_two_le.2 (by omega)
  have hpos := Quiv.slotSum_ne_zero hL hc'
  have hs := Quiv.sideLeTwo_gluedSide hL hpos
  have := Quiv.connectedSpace_gluedSide hL hc'
  have harcs : Nat.card {e : Quiv.GluedEdge L //
      ¬ ∃! p : Quiv.GluedFace L × Fin 3, Quiv.gluedSide L p.1 p.2 = e} = Fintype.card W := by
    refine (Nat.card_congr (Equiv.ofBijective
      (fun v => ⟨.inl v, fun h => (Quiv.existsUnique_side_iff hL hpos _).1 h v rfl⟩)
        ⟨?_, ?_⟩)).symm.trans (Nat.card_fin _)
    · exact fun a b h => Sum.inl_injective (congrArg Subtype.val h)
    · rintro ⟨e, he⟩
      rw [Quiv.existsUnique_side_iff hL hpos] at he
      push Not at he
      obtain ⟨v, rfl⟩ := he
      exact ⟨v, rfl⟩
  obtain ⟨S, i1, i2, i3, i4, i5, i6, o, M, T, hM, hT⟩ :=
    Surface.exists_isBordered_of_side (Quiv.gluedSide L) hs (Quiv.gluedSide_surjective hL hpos)
      (by omega) (Quiv.card_vertices_lt_three hL hc')
  have hTside : T.toIdealTriangulation.side = Quiv.gluedSide L := hT
  have hbe : ∀ e, T.toIdealTriangulation.IsBoundaryEdge e ↔
      ∀ v, e ≠ (Sum.inl v : Quiv.GluedEdge L) := fun e => by
    rw [Surface.IdealTriangulation.IsBoundaryEdge, hTside]
    exact Quiv.existsUnique_side_iff hL hpos e
  let arc : W → T.Arc := fun w => ⟨.inl (e₀ w), fun h => (hbe _).1 h _ rfl⟩
  have harc : Function.Bijective arc := by
    refine ⟨fun a b h => e₀.injective (Sum.inl_injective (congrArg Subtype.val h)), ?_⟩
    rintro ⟨e, he⟩
    rw [hbe] at he
    push Not at he
    obtain ⟨v, rfl⟩ := he
    exact ⟨e₀.symm v, Subtype.ext (by simp [arc])⟩
  refine ⟨S, i1, i2, i3, i4, i5, i6, o, M, _, _, inferInstance, T, hM,
    Equiv.ofBijective arc harc, ?_⟩
  refine Matrix.ext fun a b => ?_
  obtain ⟨v, rfl⟩ := harc.2 a
  obtain ⟨w, rfl⟩ := harc.2 b
  rw [Matrix.reindex_apply, Matrix.submatrix_apply,
    show (Equiv.ofBijective arc harc).symm (arc v) = v from
      (Equiv.ofBijective arc harc).symm_apply_apply v,
    show (Equiv.ofBijective arc harc).symm (arc w) = w from
      (Equiv.ofBijective arc harc).symm_apply_apply w]
  unfold Surface.PuncturedIdealTriangulation.signedAdjacency
  rw [show A v w = A' (e₀ v) (e₀ w) by simp [A']]
  convert (Quiv.signedAdjacency_gluedSide hL hpos T.toIdealTriangulation hTside (e₀ v) (e₀ w)
    (arc v) (arc w) rfl rfl).symm

end Cluster
