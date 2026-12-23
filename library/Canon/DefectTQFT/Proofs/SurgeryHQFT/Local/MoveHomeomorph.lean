/-
The homeomorphism that carries one side of a bistellar move to a model.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.StarEmbedding
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Topology.Covers

/-!
# The two sides of a bistellar move in one model

The triangulations before and after a bistellar move have the stars of the two faces as copies of
the two systems of a model ball on five vertices.  A homeomorphism homotopic to the identity, fixed
outside the ball and on the boundary, carries the second copy to the one that the first gives.

## Main results

* `DefectTQFT.NamedTriangulation.IsExchangeOf.exists_simplex_left`: the far simplices agree.
* `DefectTQFT.NamedTriangulation.IsExchangeOf.exists_move_homeomorph`: the homeomorphism.
-/

open Set Function CategoryTheory MonoidalCategory Filter
open DefectTQFT.Away (InFaces transfer)
open scoped Topology unitInterval

noncomputable section

universe v u

namespace DefectTQFT.NamedTriangulation

variable {W : Type} [TopologicalSpace W]

section Simplices

variable {V : Type*} [DecidableEq V] {p q : NamedTriangulation W V}

/-- A simplex whose names make a face of another triangulation, in the same order, is a simplex
there with the same names. -/
theorem exists_simplex_same_names {d : ℕ} (r : q.T.Simplex d)
    (hr : r.1.image q.name ∈ p.faces)
    (hlt : ∀ i j i' j', p.name i = q.name i' → p.name j = q.name j' → i < j → i' < j') :
    ∃ s : p.T.Simplex d, p.name ∘ s.vertex = q.name ∘ r.vertex := by
  obtain ⟨s, hs, hse⟩ := hr
  have hcard : s.card = d + 1 := by
    have := congrArg Finset.card hse
    rw [Finset.card_image_of_injective _ p.name.injective,
      Finset.card_image_of_injective _ q.name.injective, r.2.2] at this
    exact this
  have hface : s ∈ p.T.complex.faces := hs.resolve_left fun h => by simp [h] at hcard
  have hpre : ∀ j, ∃ i ∈ r.1, q.name i = p.name (s.orderEmbOfFin hcard j) := fun j => by
    have h := Finset.mem_image_of_mem p.name (Finset.orderEmbOfFin_mem s hcard j)
    rw [show s.image p.name = r.1.image q.name from hse] at h
    exact Finset.mem_image.1 h
  choose g hg hge using hpre
  have := Finset.orderEmbOfFin_unique (h := r.2.2) hg fun i j hij =>
    hlt _ _ _ _ (hge i).symm (hge j).symm ((s.orderEmbOfFin hcard).strictMono hij)
  exact ⟨⟨s, hface, hcard⟩, funext fun j => (hge j).symm.trans (congrArg q.name (congrFun this j))⟩

variable {A Q : Finset V} (h : p.IsExchangeOf q A Q)

include h in
theorem IsExchangeOf.lt_of_lt_left (i' j' : Fin q.T.numVertices) (i j : Fin p.T.numVertices)
    (hi : q.name i' = p.name i) (hj : q.name j' = p.name j) (hlt : i' < j') : i < j := by
  rcases lt_trichotomy i j with hc | rfl | hc
  · exact hc
  · exact absurd (q.name.injective (hi.trans hj.symm)) hlt.ne
  · exact absurd (h.lt_of_lt _ _ _ _ hj.symm hi.symm hc) hlt.not_gt

include h in
/-- A simplex after the move without the new face is one before the move. -/
theorem IsExchangeOf.exists_simplex_left {d : ℕ} (r : q.T.Simplex d)
    (hr : ¬Q ⊆ r.1.image q.name) :
    ∃ s : p.T.Simplex d, p.name ∘ s.vertex = q.name ∘ r.vertex ∧ ¬A ⊆ s.1.image p.name := by
  have hmem : r.1.image q.name ∈ Pachner.exchange p.faces A Q :=
    h.faces_eq ▸ ⟨r.1, Or.inr r.2.1, rfl⟩
  obtain ⟨hA, hK⟩ := hmem
  have hp : r.1.image q.name ∈ p.faces := by
    refine hK.elim id fun hK => p.isFiniteComplex_faces.mem_of_subset
      (h.exchange.union_mem (r.1.image q.name \ A) Finset.disjoint_sdiff
        (fun hQ => hr (hQ.trans Finset.sdiff_subset))
        (p.isFiniteComplex_faces.mem_of_subset hK
          (Finset.union_subset_union_right
            (Finset.sdiff_subset_sdiff Finset.sdiff_subset subset_rfl)))) ?_
    intro w hw
    rw [Finset.union_sdiff_self_eq_union]
    exact Finset.mem_union_right _ hw
  obtain ⟨s, hs⟩ := exists_simplex_same_names r hp h.lt_of_lt
  refine ⟨s, hs, fun hs' => hA ?_⟩
  rwa [← Finset.image_orderEmbOfFin_univ r.1 r.2.2, Finset.image_image,
    show q.name ∘ r.1.orderEmbOfFin r.2.2 = p.name ∘ s.vertex from hs.symm, ← Finset.image_image,
    show Finset.univ.image s.vertex = s.1 from Finset.image_orderEmbOfFin_univ s.1 s.2.2]

include h in
/-- A simplex before the move without the old face is one after the move. -/
theorem IsExchangeOf.exists_simplex_right {d : ℕ} (s : p.T.Simplex d)
    (hs : ¬A ⊆ s.1.image p.name) :
    ∃ r : q.T.Simplex d, q.name ∘ r.vertex = p.name ∘ s.vertex ∧ ¬Q ⊆ r.1.image q.name := by
  have hq : s.1.image p.name ∈ q.faces :=
    h.faces_eq ▸ ⟨hs, Or.inl ⟨s.1, Or.inr s.2.1, rfl⟩⟩
  obtain ⟨r, hr⟩ := exists_simplex_same_names s hq h.lt_of_lt_left
  refine ⟨r, hr, fun hr' => h.exchange.not_mem (p.isFiniteComplex_faces.mem_of_subset
    (show s.1.image p.name ∈ p.faces from ⟨s.1, Or.inr s.2.1, rfl⟩) ?_)⟩
  rwa [← Finset.image_orderEmbOfFin_univ s.1 s.2.2, Finset.image_image,
    show p.name ∘ s.1.orderEmbOfFin s.2.2 = q.name ∘ r.vertex from hr.symm, ← Finset.image_image,
    show Finset.univ.image r.vertex = r.1 from Finset.image_orderEmbOfFin_univ r.1 r.2.2]

include h in
/-- The far parts of the two sides of a move are one set. -/
theorem IsExchangeOf.farPart_eq : q.farPart Q = p.farPart A := by
  ext x
  simp only [mem_farPart]
  constructor
  · rintro ⟨r, hr, hx⟩
    obtain ⟨s, hs, hA⟩ := h.exists_simplex_left r hr
    exact ⟨s, hA, toSingular_eq_of_names p h.coincide hs ▸ hx⟩
  · rintro ⟨s, hs, hx⟩
    obtain ⟨r, hr, hQ⟩ := h.exists_simplex_right s hs
    exact ⟨r, hQ, toSingular_eq_of_names q h.coincide.symm hr ▸ hx⟩

end Simplices

variable [T2Space W] [CompactSpace W] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] {ι : Type} {n : ℕ} {M : ModelBall C ι n}
  {miss : ∀ i, Fin (M.system i).card ↪ Fin 5} (hM : M.FiveCoordinates miss) (i₀ i₁ : ι)
  {p q : NamedTriangulation W ℕ} {A Q : Finset ℕ} {v : Fin 5 ↪ ℕ}

include hM in
/-- **The two sides of a bistellar move in one model.**  With the five vertices named in their
order, the stars are copies of the two systems; one map carries the first system to the star
before the move, and a homeomorphism homotopic to the identity, fixed on the boundary and on the
far simplices, carries the star after the move to the second system. -/
theorem IsExchangeOf.exists_move_homeomorph (h : p.IsExchangeOf q A Q)
    (hadm : Pachner.IsAdmissible (some 4) p.faces A Q) {B : Set W}
    (hB : ∀ z, (∀ a ∈ A, p.coord z a ≠ 0) → p.T.toHomeomorph z ∉ B)
    (hv : A ∪ Q = Finset.univ.map v) (hQ : ∀ l, l ∈ range (miss i₀) ↔ v l ∈ Q)
    (hA : ∀ l, l ∈ range (miss i₁) ↔ v l ∈ A)
    (hop : ∀ i j a b, p.name i = v a → p.name j = v b → a < b → i < j)
    (hoq : ∀ i j a b, q.name i = v a → q.name j = v b → a < b → i < j)
    (hsp : ∀ x, ∃ (r : p.T.Simplex 3) (y : stdSimplex ℝ (Fin 4)), r.toSingular y = x)
    (hsq : ∀ x, ∃ (r : q.T.Simplex 3) (y : stdSimplex ℝ (Fin 4)), r.toSingular y = x) :
    ∃ (E : C(M.space, W)) (sp : Fin (M.system i₀).card → p.T.Simplex 3)
      (sq : Fin (M.system i₁).card → q.T.Simplex 3) (e : W ≃ₜ W)
      (H : (ContinuousMap.id W).Homotopy (e : C(W, W))),
      Injective E ∧ (∀ y : M.space, (y : ℝ × ℝ × ℝ) ∈ interior M.space → E y ∉ B) ∧
      (∀ t, p.name ∘ (sp t).vertex = v ∘ (miss i₀ t).succAbove) ∧
      (∀ t, q.name ∘ (sq t).vertex = v ∘ (miss i₁ t).succAbove) ∧
      (∀ t y, (sp t).toSingular y = E ((M.system i₀).cell t y)) ∧
      (∀ t y, e ((sq t).toSingular y) = E ((M.system i₁).cell t y)) ∧
      (∀ r : q.T.Simplex 3, ¬Q ⊆ r.1.image q.name → ∀ y, e (r.toSingular y) = r.toSingular y) ∧
      ∀ x ∈ B, e x = x ∧ ∀ t, H (t, x) = x := by
  classical
  have hp := p.isFiniteComplex_faces
  have hexq : Pachner.IsExchange q.faces Q A := h.faces_eq ▸ h.exchange.symm hp
  have hadmq : Pachner.IsAdmissible (some 4) q.faces Q A := fun d hd =>
    ⟨by rw [Nat.add_comm, (hadm d hd).1], fun w h1 h2 hm => (hadm d hd).2 w h2 h1
      ((h.exchange.union_mem_exchange_iff_of_disjoint hp h2 h1).1 (h.faces_eq ▸ hm))⟩
  have hv' : Q ∪ A = Finset.univ.map v := by rw [Finset.union_comm, hv]
  obtain ⟨sp, hspn⟩ := p.exists_star_simplices h.exchange hv hQ hop
  obtain ⟨sq, hsqn⟩ := q.exists_star_simplices hexq hv' hA hoq
  obtain ⟨Ep, hEp, hcp, hcovp, hintp⟩ :=
    p.exists_star_embedding hM i₀ hspn hadm hv hQ h.exchange.disjoint hsp
  obtain ⟨Eq', hEq, hcq, hcovq, hintq⟩ :=
    q.exists_star_embedding hM i₁ hsqn hadmq hv' hA h.exchange.disjoint.symm hsq
  obtain ⟨cp, -, hcp'⟩ := hM.exists_coord i₀
  obtain ⟨cq, -, hcq'⟩ := hM.exists_coord i₁
  have : CompactSpace M.space := isCompact_iff_compactSpace.1 M.isCompact_space
  -- the coordinates in the first triangulation of the line between the two copies
  let L : I × M.space → ℕ → ℝ := fun z => transfer Q A h.exchange.nonempty_right
    (extend v ((1 - (z.1 : ℝ)) • (cq z.2 : Fin 5 → ℝ) + (z.1 : ℝ) • (cp z.2 : Fin 5 → ℝ)) 0)
  have hLmem : ∀ z, L z ∈ range p.coord := by
    intro z
    obtain ⟨t, x⟩ := z
    set c : Fin 5 → ℝ := (1 - (t : ℝ)) • (cq x : Fin 5 → ℝ) + (t : ℝ) • (cp x : Fin 5 → ℝ) with hc
    have hcS : c ∈ stdSimplex ℝ (Fin 5) := (convex_stdSimplex ℝ (Fin 5)) (cq x).2 (cp x).2
      (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel _ _)
    set μ := Q.inf' h.exchange.nonempty_right (extend v c 0) with hμ
    have hc0 : ∀ w, 0 ≤ extend v c 0 w := fun w => by
      by_cases hw : ∃ a, v a = w
      · obtain ⟨a, rfl⟩ := hw
        exact (v.injective.extend_apply c 0 a).symm ▸ hcS.1 a
      · exact (Function.extend_apply' (f := v) c (0 : ℕ → ℝ) w hw).ge
    have hμ0 : 0 ≤ μ := Finset.le_inf' _ _ fun w _ => hc0 w
    obtain ⟨b, hb, hbμ⟩ := Q.exists_mem_eq_inf' h.exchange.nonempty_right (extend v c 0)
    have hbA : b ∉ A := fun hA' => Finset.disjoint_left.1 h.exchange.disjoint hA' hb
    refine p.exists_coord_eq ⟨(A ∪ Q).erase b, ?_, fun w => ?_, fun w hw => ?_, ?_⟩
    · rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hbA]
      refine h.exchange.union_mem _ (h.exchange.disjoint.mono_right (Finset.erase_subset _ _))
        (fun h' => (Finset.mem_erase.1 (h' hb)).1 rfl) ?_
      rw [Finset.sdiff_eq_empty_iff_subset.2 (Finset.erase_subset _ _), Finset.union_empty]
      exact h.exchange.mem
    · show 0 ≤ extend v c 0 w + μ * _
      by_cases hwQ : w ∈ Q
      · rw [if_pos hwQ, if_neg fun hwA => Finset.disjoint_left.1 h.exchange.disjoint hwA hwQ]
        have : μ ≤ extend v c 0 w := Finset.inf'_le _ hwQ
        linarith
      · rw [if_neg hwQ, sub_zero]
        split_ifs
        · exact add_nonneg (hc0 w) (mul_nonneg hμ0 (by positivity))
        · simpa using hc0 w
    · show extend v c 0 w + μ * _ = 0
      by_cases hwb : w = b
      · subst hwb
        rw [if_pos hb, if_neg hbA, zero_sub, hμ, hbμ]
        ring
      · have hw' : w ∉ A ∪ Q := fun h' => hw (Finset.mem_erase.2 ⟨hwb, h'⟩)
        rw [if_neg fun h' => hw' (Finset.mem_union_left _ h'),
          if_neg fun h' => hw' (Finset.mem_union_right _ h'), Function.extend_apply' (f := v) c
            (0 : ℕ → ℝ) w fun ⟨a, ha⟩ => hw' (hv.symm ▸ ha ▸ Finset.mem_map_of_mem _
              (Finset.mem_univ a))]
        simp
    · show ∑ w ∈ (A ∪ Q).erase b, (extend v c 0 w + μ * _) = 1
      rw [Finset.sum_erase _ (by
        rw [if_pos hb, if_neg hbA, zero_sub, hμ, hbμ]
        ring), Finset.sum_add_distrib, hv, Finset.sum_map]
      simp only [v.injective.extend_apply]
      rw [show ∑ a, c a = 1 from hcS.2, ← Finset.mul_sum, ← hv]
      have hA' : (A ∪ Q) ∩ A = A := Finset.inter_eq_right.2 Finset.subset_union_left
      have hQ' : (A ∪ Q) ∩ Q = Q := Finset.inter_eq_right.2 Finset.subset_union_right
      simp only [Finset.sum_sub_distrib, Finset.sum_ite_mem, hA', hQ', Finset.sum_const,
        nsmul_eq_mul, mul_one]
      have hAc : (0 : ℝ) < A.card := Nat.cast_pos.2 h.exchange.nonempty_left.card_pos
      field_simp
      ring
  have hLc : Continuous L := by
    refine (Away.continuous_transfer Q A _).comp (continuous_pi fun w => ?_)
    by_cases hw : ∃ a, v a = w
    · obtain ⟨a, rfl⟩ := hw
      simp only [v.injective.extend_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hca : ∀ c : C(M.space, stdSimplex ℝ (Fin 5)),
          Continuous fun z : I × M.space => (c z.2 : Fin 5 → ℝ) a := fun c =>
        (continuous_apply a).comp
          (continuous_subtype_val.comp (c.continuous.comp continuous_snd))
      have ht : Continuous fun z : I × M.space => (z.1 : ℝ) :=
        continuous_subtype_val.comp continuous_fst
      exact ((continuous_const.sub ht).mul (hca cq)).add (ht.mul (hca cp))
    · simp only [Function.extend_apply' _ _ _ hw]
      exact continuous_const
  let G : p.T.complex.stdRealization ≃ₜ range p.coord :=
    (p.continuous_coord.isClosedEmbedding p.coord_injective).isEmbedding.toHomeomorph
  let R : C(I × M.space, W) :=
    ⟨fun z => p.T.toHomeomorph (G.symm ⟨L z, hLmem z⟩),
      p.T.toHomeomorph.continuous.comp (G.symm.continuous.comp (hLc.subtype_mk hLmem))⟩
  have hR : ∀ z w, p.coord w = L z → R z = p.T.toHomeomorph w := fun z w hw => by
    refine congrArg p.T.toHomeomorph (G.symm_apply_eq.2 (Subtype.ext ?_))
    exact hw.symm
  have hR0 : ∀ x, R (0, x) = Eq' x := fun x => by
    obtain ⟨t, y, rfl⟩ := (M.system i₁).cell_surjective x
    obtain ⟨w, hw⟩ := p.T.toHomeomorph.surjective (Eq' ((M.system i₁).cell t y))
    obtain ⟨z, hz, hzw⟩ := h.apply_transfer w
    rw [← hw]
    refine hR _ w ?_
    have hzc := q.coord_star hsqn (hzw.trans (hw.trans (hcq t y)))
    simp only [L, Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero, hcq']
    rw [← hzc, hz, Away.transfer_transfer h.exchange hp (p.inFaces_coord w)]
  have hR1 : ∀ x, R (1, x) = Ep x := fun x => by
    obtain ⟨t, y, rfl⟩ := (M.system i₀).cell_surjective x
    obtain ⟨w, hw⟩ := p.T.toHomeomorph.surjective (Ep ((M.system i₀).cell t y))
    rw [← hw]
    refine hR _ w ?_
    have hwc := p.coord_star hspn (hw.trans (hcp t y))
    simp only [L, Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add, hcp', ← hwc]
    obtain ⟨b, hb, hb0⟩ := Away.exists_eq_zero_right h.exchange hp (p.inFaces_coord w)
    have h0 : Q.inf' h.exchange.nonempty_right (p.coord w) = 0 :=
      le_antisymm (hb0 ▸ Finset.inf'_le _ hb) (Finset.le_inf' _ _ fun a _ => by
        obtain ⟨s, -, hnn, -, -⟩ := p.inFaces_coord w
        exact hnn a)
    funext a
    simp [transfer, h0]
  have hfix : ∀ x : M.space, (x : ℝ × ℝ × ℝ) ∈ frontier M.space → ∀ t, R (t, x) = Eq' x := by
    intro x hx t
    have hc : cp x = cq x := by
      obtain ⟨t₀, y₀, rfl⟩ := (M.system i₀).cell_surjective x
      obtain ⟨t₁, y₁, hy₁⟩ := (M.system i₁).cell_surjective ((M.system i₀).cell t₀ y₀)
      have e₁ := hcp' t₀ y₀
      have e₂ := hcq' t₁ y₁
      rw [hy₁] at e₂
      rw [e₁, e₂]
      exact hM.point_eq_of_frontier i₀ i₁ t₀ t₁ y₀ y₁ hy₁.symm hx
    obtain ⟨w, hw⟩ : ∃ w, p.coord w = L (0, x) := hLmem _
    rw [← hR0 x, hR _ w hw]
    refine hR _ w (hw.trans ?_)
    simp only [L, hc, Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero, ← add_smul,
      sub_add_cancel]
  set F : Set M.space := Subtype.val ⁻¹' frontier M.space
  have hFc : IsClosed F := isClosed_frontier.preimage continuous_subtype_val
  set O : Set W := q.farPart Q ∪ Eq' '' F
  have hO : IsClosed O := (q.isClosed_farPart Q).union (hFc.isCompact.image Eq'.continuous).isClosed
  have hOF : ∀ x, Eq' x ∈ O → x ∈ F := by
    rintro x (hx | ⟨x', hx', e⟩)
    · exact by_contra fun hn => (hintq x hn).1 hx
    · exact hEq e ▸ hx'
  have hEF : ∀ x ∈ F, Ep x = Eq' x := fun x hx => (hR1 x).symm.trans (hfix x hx 1)
  obtain ⟨e, H, he, heO, hHO⟩ := exists_homeomorph_of_covers Ep Eq' R hR0 hR1 hEp hEq hO
    (by
      rw [eq_univ_iff_forall]
      intro x
      rcases eq_univ_iff_forall.1 hcovp x with hx | hx
      · exact Or.inl hx
      · exact Or.inr (Or.inl (h.farPart_eq ▸ hx)))
    (by
      rw [eq_univ_iff_forall]
      exact fun x => (eq_univ_iff_forall.1 hcovq x).imp id Or.inl)
    (fun x hx t => hfix x (hOF x hx) t)
    (fun x hx => by
      refine Or.inr ⟨x, ?_, rfl⟩
      rcases hx with hx | ⟨x', hx', e⟩
      · exact by_contra fun hn => (hintp x hn).1 (h.farPart_eq ▸ hx)
      · exact hEp ((hEF x' hx').trans e) ▸ hx')
  have hnotp : ∀ x : M.space, (x : ℝ × ℝ × ℝ) ∉ frontier M.space → Ep x ∉ B := fun x hx hb => by
    obtain ⟨z, hz⟩ := p.T.toHomeomorph.surjective (Ep x)
    exact hB z ((hintp x hx).2 z hz) (hz ▸ hb)
  have hnotq : ∀ x : M.space, (x : ℝ × ℝ × ℝ) ∉ frontier M.space → Eq' x ∉ B := fun x hx hb => by
    obtain ⟨w, hw⟩ := p.T.toHomeomorph.surjective (Eq' x)
    obtain ⟨z, hz, hzw⟩ := h.apply_transfer w
    refine hB w (fun a ha h0 => ?_) (hw ▸ hb)
    have hnn : ∀ a, 0 ≤ p.coord w a := by
      obtain ⟨s, -, hnn, -, -⟩ := p.inFaces_coord w
      exact hnn
    have hA0 : A.inf' h.exchange.nonempty_left (p.coord w) = 0 :=
      le_antisymm (h0 ▸ Finset.inf'_le _ ha) (Finset.le_inf' _ _ fun b _ => hnn b)
    have hzc : q.coord z = p.coord w := hz.trans (funext fun b => by simp [transfer, hA0])
    obtain ⟨b, hb, hb0⟩ := Away.exists_eq_zero_right h.exchange hp (p.inFaces_coord w)
    exact (hintq x hx).2 z (hzw.trans hw) b hb (hzc ▸ hb0)
  have hBO : B ⊆ O := fun x hb => by
    rcases eq_univ_iff_forall.1 hcovq x with ⟨y, rfl⟩ | hx
    · exact Or.inr ⟨y, by_contra fun hn => hnotq y hn hb, rfl⟩
    · exact Or.inl hx
  refine ⟨Ep, sp, sq, e, H, hEp, fun y hy => hnotp y ?_, hspn, hsqn,
    fun t y => (hcp t y).symm, fun t y => ?_, fun r hr y => ?_,
    fun x hx => ⟨heO x (hBO hx), hHO x (hBO hx)⟩⟩
  · exact fun hf => (mem_sdiff _).1 hf |>.2 hy
  · rw [← hcq t y]
    exact he _
  · exact heO _ (Or.inl ((q.mem_farPart).2 ⟨r, hr, y, rfl⟩))

end DefectTQFT.NamedTriangulation

end
