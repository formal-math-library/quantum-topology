/-
Cutting a cobordism along an embedded lower cobordism.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.CompositeSplit
import Canon.Lemmas.FiniteTypeFoundations.Topology.SideReparam

/-!
# Cutting along an embedding

A cobordism `N` embedded in `M` along the bottom and the lower half of the side is moved off a
collar of its own top by absorbing a product on top, fixing a given compact set of its interior.
The collar makes it a lower factor, so `M`, the heights on
its side moved, is a composite with `N` below.

## Main results

* `FiniteTypeFoundations.Cobordism.exists_isComposite_of_embedding`, and with the way back,
  `exists_isComposite_of_embedding_collar`.
-/

open Set Topology TopManifold

noncomputable section

namespace FiniteTypeFoundations.Cobordism

variable {g h f : ℕ}

/-- Moving twice is moving once. -/
theorem sideAt_sideAt (p : sideFaces) {a c : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) :
    sideAt (sideAt p a) c = sideAt p c := by
  obtain ⟨a0, a1, -⟩ := coe_sideAt p ha
  refine Subtype.ext (eq_iff_coord.2 ⟨?_, ?_, ?_⟩) <;> simp [sideAt] at a0 a1 ⊢

/-- The parametrisation moved by a homeomorphism of the cobordism fixing the top is one of the
same oriented manifold. -/
theorem exists_reparam (M : Cobordism g f) (E : M.carrier ≃ₜ M.carrier)
    (hE : ∀ x, E (M.top x) = M.top x) :
    ∃ (X : Cobordism g f) (F : X.carrier ≃ₜ M.carrier),
      X.orientation.PreservesOn M.orientation F univ ∧
        ∀ p, F (X.param p) = E (M.param p) := by
  have := M.compactSpace
  have := M.connectedSpace
  have hM := M.isTopologicalManifold
  let m : C(modelSurface g f, M.carrier) := (E : C(M.carrier, M.carrier)).comp M.param
  have hr : range m = manifoldBoundary 3 M.carrier := by
    show range (E ∘ M.param) = boundary 3 M.carrier
    rw [range_comp, M.range_param]
    ext z
    refine ⟨fun ⟨w, hw, e⟩ => e ▸ (mem_boundary_iff_of_isOpenEmbedding E.isOpenEmbedding w).2 hw,
      fun hz => ⟨E.symm z, ?_, E.apply_symm_apply z⟩⟩
    exact (mem_boundary_iff_of_isOpenEmbedding E.symm.isOpenEmbedding z).2 hz
  have ho : PreservesBoundaryOrientation M.orientation m := by
    obtain ⟨ψ, hψ, hc⟩ := preservesBoundaryOrientation_iff.1 M.preservesBoundaryOrientation
    refine preservesBoundaryOrientation_iff.2 ⟨ψ, ⟨hψ.continuousOn, hψ.isOpenEmbedding,
      fun p q h2 hpq => ?_⟩, hc⟩
    rw [← hψ.eq_param p q h2 hpq]
    show E (M.param p) = M.param p
    rcases modelSurface_cases' p with ⟨x, rfl⟩ | ⟨y, rfl⟩ | ⟨x, rfl⟩
    · exact hE x
    · exact absurd y.2.1 (ne_of_lt (by
        rw [show ((y : Space)) = (q : Space) from hpq]
        exact max_lt (abs_lt.2 ⟨q.2.1.1, q.2.1.2⟩) (abs_lt.2 ⟨by linarith [q.2.2.1.1], q.2.2.1.2⟩)))
    · exfalso
      have e2 := congrArg (fun z : Space => z 2) hpq
      simp only [(coe_modelBottom x).2.2, h2] at e2
      linarith [apply_two_le_third x.2]
  refine ⟨⟨M.carrier, hM, inferInstance, inferInstance, M.orientation, m,
    E.isEmbedding.comp M.isEmbedding_param, hr, ho⟩, Homeomorph.refl _, ?_, fun _ => rfl⟩
  exact FiniteTypeFoundations.preservesOn_of_param hM hM ho ho (Homeomorph.refl _) fun _ => rfl

/-- The lower half of the side is kept, the middle and upper quarters are stretched over it. -/
def cutHeight : C(ℝ, ℝ) :=
  ⟨fun z => max (2 * z - 1) (max ((z - 1) / 2) (z - 1 / 2)), by fun_prop⟩

theorem cutHeight_spec (z : ℝ) :
    (z ≤ 0 → cutHeight z = (z - 1) / 2) ∧
      (0 ≤ z → z ≤ 1 / 2 → cutHeight z = z - 1 / 2) ∧
      (1 / 2 ≤ z → cutHeight z = 2 * z - 1) := by
  refine ⟨fun h => ?_, fun h h' => ?_, fun h => ?_⟩ <;> simp only [cutHeight, ContinuousMap.coe_mk]
  · rw [max_eq_left (by linarith : z - 1 / 2 ≤ (z - 1) / 2), max_eq_right (by linarith)]
  · rw [max_eq_right (by linarith : (z - 1) / 2 ≤ z - 1 / 2), max_eq_right (by linarith)]
  · rw [max_eq_left (max_le (by linarith) (by linarith))]

theorem strictMono_cutHeight : StrictMono cutHeight := fun a b h =>
  max_lt_max (by linarith) (max_lt_max (by linarith) (by linarith))

/-- **Cutting along an embedding**, with the way back: the composite keeps the top of `M`, and in
the image of `N` the seam is pushed to the top of `N` through a collar off the given compact
set. -/
theorem exists_isComposite_of_embedding_collar (M : Cobordism g f) (N : Cobordism h f)
    (J : C(N.carrier, M.carrier)) (hJ : IsEmbedding J)
    (hb : ∀ x, J (N.bottom x) = M.bottom x)
    (hs : ∀ p q : sideFaces, (q : Space) 0 = (p : Space) 0 → (q : Space) 1 = (p : Space) 1 →
      (q : Space) 2 = 2 * (p : Space) 2 + 1 → M.side p = J (N.side q))
    (hi : ∀ a, J a ∈ range M.param → a ∈ range N.bottom ∪ range N.side)
    {K : Set N.carrier} (hK : IsCompact K) (hKi : K ⊆ manifoldInterior 3 N.carrier) :
    ∃ (M' : Cobordism g h) (X : Cobordism g f) (i : C(M'.carrier, X.carrier))
      (j : C(N.carrier, X.carrier)) (F : X.carrier ≃ₜ M.carrier),
      IsEmbedding i ∧ IsEmbedding j ∧ range i ∪ range j = univ ∧
      (∀ a b, i a = j b ↔ ∃ x, a = M'.bottom x ∧ b = N.top x) ∧
      (∀ x, X.top x = i (M'.top x)) ∧ (∀ x, X.bottom x = j (N.bottom x)) ∧
      (∀ p q : sideFaces, (q : Space) 0 = (p : Space) 0 → (q : Space) 1 = (p : Space) 1 →
        (q : Space) 2 = 2 * (p : Space) 2 - 1 → X.side p = i (M'.side q)) ∧
      (∀ p q : sideFaces, (q : Space) 0 = (p : Space) 0 → (q : Space) 1 = (p : Space) 1 →
        (q : Space) 2 = 2 * (p : Space) 2 + 1 → X.side p = j (N.side q)) ∧
      (∀ R : Cobordism g f, ∃ (R' : Cobordism g f) (e : R'.carrier ≃ₜ R.carrier),
        R'.Equivalent R ∧
          ∀ p, ∃ w, F (X.param p) = M.param w ∧ e (R'.param p) = R.param w) ∧
      X.orientation.PreservesOn M.orientation F univ ∧
      (∀ a ∈ K, F (j a) = J a) ∧ range (F ∘ j) ⊆ range J ∧ (∀ x, F (X.top x) = M.top x) ∧
      ∃ H : C(standardSurface h × Icc (-1 : ℝ) 1, N.carrier),
        (∀ x, F (j (N.top x)) = J (H (x, ⟨-1, by norm_num⟩))) ∧
        (∀ x, H (x, ⟨1, by norm_num⟩) = N.top x) ∧ ∀ u, H u ∉ K := by
  have := N.isTopologicalManifold.t2Space
  have := M.isTopologicalManifold.t2Space
  have := M.compactSpace
  have := M.connectedSpace
  have hb' : ∀ a, J a ∈ boundary 3 M.carrier → a ∈ range N.bottom ∪ range N.side :=
    fun a ha => hi a (M.range_param.symm.subset ha)
  have hNi : ∀ a, a ∈ range N.bottom ∪ range N.side → a ∈ boundary 3 N.carrier := by
    rintro a (⟨x, rfl⟩ | ⟨x, rfl⟩) <;> exact N.param_mem_boundary _
  -- a copy of `N` with a product on top
  obtain ⟨P, i₀, j₀, hi₀, hj₀, hc, hm, ht₀, hb₀, hu₀, hd₀⟩ := exists_isComposite (identity h) N
  obtain ⟨G, hG, hGK⟩ := exists_homeomorph_of_identity_left hi₀ hj₀ hc hm ht₀ hb₀ hu₀ hd₀
    hK.isClosed (disjoint_left.2 fun a ha => hKi ha)
  -- the heights moved
  have h₁ : cutHeight 1 = 1 := ((cutHeight_spec 1).2.2 (by norm_num)).trans (by norm_num)
  have h₂ : cutHeight (-1) = -1 := ((cutHeight_spec (-1)).1 (by norm_num)).trans (by norm_num)
  obtain ⟨E, hEt, hEb, hEs⟩ := M.exists_homeomorph_reparamSide cutHeight strictMono_cutHeight h₁ h₂
  obtain ⟨X, F₀, hFo, hF₀⟩ := exists_reparam M E hEt
  let J₀ : C(P.carrier, X.carrier) :=
    (F₀.symm : C(M.carrier, X.carrier)).comp (J.comp (G : C(P.carrier, N.carrier)))
  have hJ₀ : Function.Injective J₀ :=
    F₀.symm.injective.comp (hJ.injective.comp G.injective)
  have hlow : ∀ q : sideFaces, ((q : Space) 2 - 1) / 2 ∈ Icc (-1 : ℝ) 1 := fun q =>
    ⟨by linarith [(abs_le.1 q.2.2).1], by linarith [(abs_le.1 q.2.2).2]⟩
  have hcol : ∀ q : sideFaces, ((q : Space) 2 + 1) / 4 ∈ Icc (-1 : ℝ) 1 := fun q =>
    ⟨by linarith [(abs_le.1 q.2.2).1], by linarith [(abs_le.1 q.2.2).2]⟩
  have hup : ∀ q : sideFaces, ((q : Space) 2 + 1) / 2 ∈ Icc (-1 : ℝ) 1 := fun q =>
    ⟨by linarith [(abs_le.1 q.2.2).1], by linarith [(abs_le.1 q.2.2).2]⟩
  have hMs : ∀ (p : sideFaces), M.side (sideAt p (((p : Space) 2 - 1) / 2)) = J (N.side p) :=
    fun p => by
    obtain ⟨a0, a1, a2⟩ := coe_sideAt p (hlow p)
    exact hs _ _ a0.symm a1.symm (by rw [a2]; ring)
  have hPs : ∀ q : sideFaces,
      P.side (sideAt q (((q : Space) 2 - 1) / 2)) = j₀ (N.side q) ∧
      P.side (sideAt q (((q : Space) 2 + 1) / 2)) = i₀ ((identity h).side q) := fun q => by
    obtain ⟨a0, a1, a2⟩ := coe_sideAt q (hlow q)
    obtain ⟨b0, b1, b2⟩ := coe_sideAt q (hup q)
    exact ⟨hd₀ _ _ a0.symm a1.symm (by rw [a2]; ring),
      hu₀ _ _ b0.symm b1.symm (by rw [b2]; ring)⟩
  have hXside : ∀ (p : sideFaces),
      F₀ (X.side p) = M.side (sideAt p (cutHeight ((p : Space) 2))) :=
    fun p => (hF₀ _).trans (hEs p)
  have hJside : ∀ (q : sideFaces) (c d : ℝ), c ∈ Icc (-1 : ℝ) 1 → d ∈ Icc (-1 : ℝ) 1 →
      cutHeight d = (c - 1) / 2 → J₀ (P.side (sideAt q c)) = X.side (sideAt q d) :=
    fun q c d hc' hd' e => by
    show F₀.symm (J (G (P.param _))) = _
    rw [Homeomorph.symm_apply_eq, hG, hXside, (coe_sideAt q hd').2.2, sideAt_sideAt q hd', e]
    refine (hMs (sideAt q c)).symm.trans ?_
    rw [(coe_sideAt q hc').2.2, sideAt_sideAt q hc']
  have hJb : ∀ x, J₀ (P.bottom x) = X.bottom x := fun x => by
    show F₀.symm (J (G (P.param _))) = _
    rw [Homeomorph.symm_apply_eq, hG]
    exact (hb x).trans ((hEb x).symm.trans (hF₀ _).symm)
  have hJ₀b : ∀ z, J₀ z ∈ boundary 3 X.carrier → z ∈ range P.bottom ∪ range P.side := by
    intro z hz
    have := (mem_boundary_iff_of_isOpenEmbedding F₀.isOpenEmbedding _).2 hz
    rw [show F₀ (J₀ z) = J (G z) from F₀.apply_symm_apply _] at this
    rcases hb' _ this with ⟨x, hx⟩ | ⟨q, hq⟩
    · exact Or.inl ⟨x, G.injective ((hG _).trans hx)⟩
    · exact Or.inr ⟨q, G.injective ((hG _).trans hq)⟩
  have hsplit : ∀ (a : N.carrier), j₀ a ∈ range P.bottom ∪ range P.side →
      a ∈ range N.bottom ∪ range N.side := by
    rintro a (⟨x, hx⟩ | ⟨p, hp⟩)
    · exact Or.inl ⟨x, hj₀.injective ((hb₀ x).symm.trans hx)⟩
    · rcases le_or_gt ((p : Space) 2) 0 with hp0 | hp0
      · exact Or.inr ⟨_, hj₀.injective
          (((IsComposite.side_eq hu₀ hd₀ p).2 hp0).symm.trans hp)⟩
      · obtain ⟨x, hx, -⟩ :=
          (hm _ _).1 (((IsComposite.side_eq hu₀ hd₀ p).1 hp0.le).symm.trans hp)
        obtain ⟨e0, e1, e2⟩ := modelBottom_eq_modelSide_iff.1
          ((identity h).isEmbedding_param.injective hx.symm)
        rw [(coe_sideAt p ⟨by linarith, by linarith [(abs_le.1 p.2.2).2]⟩).2.2] at e2
        linarith
  have hsplit' : ∀ (u : (identity h).carrier), i₀ u ∈ range P.bottom ∪ range P.side →
      u ∈ range (identity h).side := by
    rintro u (⟨x, hx⟩ | ⟨p, hp⟩)
    · obtain ⟨y, -, hy⟩ := (hm u (N.bottom x)).1 (hx.symm.trans (hb₀ x))
      exact absurd (N.isEmbedding_param.injective hy.symm) (modelTop_ne_modelBottom y x)
    · rcases le_or_gt 0 ((p : Space) 2) with hp0 | hp0
      · exact ⟨_, hi₀.injective (((IsComposite.side_eq hu₀ hd₀ p).1 hp0).symm.trans hp)⟩
      · obtain ⟨x, -, hx⟩ :=
          (hm _ _).1 (hp.symm.trans ((IsComposite.side_eq hu₀ hd₀ p).2 hp0.le))
        obtain ⟨e0, e1, e2⟩ := modelTop_eq_modelSide_iff.1
          (N.isEmbedding_param.injective hx.symm)
        rw [(coe_sideAt p ⟨by linarith [(abs_le.1 p.2.2).1], by linarith⟩).2.2] at e2
        linarith
  have hcut : IsLowerFactor X N (J₀.comp j₀) (J₀.comp i₀) :=
    { injective_lower := hJ₀.comp hj₀.injective
      injective_collar := hJ₀.comp hi₀.injective
      collar_bottom := fun x => congrArg J₀ ((hm _ _).2 ⟨x, rfl, rfl⟩)
      meet := fun u a e => (hm u a).1 (hJ₀ e)
      bottom := fun x => (congrArg J₀ (hb₀ x).symm).trans (hJb x)
      side := fun q => by
        show J₀ (j₀ (N.side q)) = _
        rw [← (hPs q).1]
        refine hJside q _ _ (hlow q) (hlow q) ((cutHeight_spec _).1 ?_)
        linarith [(abs_le.1 q.2.2).2]
      collar_side := fun q => by
        show J₀ (i₀ ((identity h).side q)) = _
        rw [← (hPs q).2]
        refine hJside q _ _ (hup q) (hcol q) (((cutHeight_spec _).2.1 ?_ ?_).trans (by ring)) <;>
          linarith [(abs_le.1 q.2.2).1, (abs_le.1 q.2.2).2]
      lower_boundary := fun a ha => hsplit a (hJ₀b _ ha)
      collar_boundary := fun u hu' => hsplit' u (hJ₀b _ hu') }
  obtain ⟨M', i, hie, hcov, hmeet, htop, hside⟩ := hcut.exists_upper
  have := X.isTopologicalManifold.t2Space
  have := N.compactSpace
  have hje : IsEmbedding (J₀.comp j₀) :=
    ((J₀.comp j₀).continuous.isClosedEmbedding hcut.injective_lower).isEmbedding
  refine ⟨M', X, i, J₀.comp j₀, F₀, hie, hje, hcov, hmeet, htop, fun x => (hcut.bottom x).symm,
    hside, fun p q e0 e1 e2 => ?_, fun R => ?_, hFo, fun a ha => ?_, ?_,
    fun x => (hF₀ _).trans (hEt x), (G : C(P.carrier, N.carrier)).comp i₀, fun x => ?_,
    fun x => ?_, fun u hu' => ?_⟩
  · refine ((congrArg X.side (Subtype.ext (eq_iff_coord.2 ⟨?_, ?_, ?_⟩))).trans
      (hcut.side q).symm)
    · rw [(coe_sideAt q (hlow q)).1, e0]
    · rw [(coe_sideAt q (hlow q)).2.1, e1]
    · rw [(coe_sideAt q (hlow q)).2.2, e2]; ring
  · obtain ⟨E', hEt', hEb', hEs'⟩ :=
      R.exists_homeomorph_reparamSide cutHeight strictMono_cutHeight h₁ h₂
    obtain ⟨R', e, -, he⟩ := exists_reparam R E' hEt'
    refine ⟨R', e, equivalent_of_homeomorph (e.trans E'.symm) fun p => ?_, fun p => ?_⟩
    · show E'.symm (e (R'.param p)) = _
      rw [he, E'.symm_apply_apply]
    · rcases modelSurface_cases' p with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
      · exact ⟨_, (hF₀ _).trans (hEt x), (he _).trans (hEt' x)⟩
      · exact ⟨_, (hF₀ _).trans (hEs x), (he _).trans (hEs' x)⟩
      · exact ⟨_, (hF₀ _).trans (hEb x), (he _).trans (hEb' x)⟩
  · show F₀ (F₀.symm (J (G (j₀ a)))) = J a
    rw [F₀.apply_symm_apply, hGK a ha]
  · rintro _ ⟨a, rfl⟩
    exact ⟨G (j₀ a), (F₀.apply_symm_apply _).symm⟩
  · show F₀ (F₀.symm (J (G (j₀ (N.top x))))) = J (G (i₀ _))
    rw [F₀.apply_symm_apply]
    exact congrArg (fun z => J (G z))
      ((hm _ _).2 ⟨x, (productParam_bottom x).symm, rfl⟩).symm
  · show G (i₀ _) = _
    refine (congrArg G ?_).trans (hG (modelTop h f x))
    rw [show P.param (modelTop h f x) = P.top x from rfl, ht₀]
    exact congrArg i₀ (productParam_top x).symm
  · obtain ⟨x, -, hx⟩ := (hm u _).1 (G.injective (hGK _ hu').symm)
    exact hKi hu' (hx ▸ N.param_mem_boundary _)

/-- **Cutting along an embedding.**  The composite `X` is `M` with its heights on the side moved,
and so is a result of surgery on `X` for each one on `M`. -/
theorem exists_isComposite_of_embedding (M : Cobordism g f) (N : Cobordism h f)
    (J : C(N.carrier, M.carrier)) (hJ : IsEmbedding J)
    (hb : ∀ x, J (N.bottom x) = M.bottom x)
    (hs : ∀ p q : sideFaces, (q : Space) 0 = (p : Space) 0 → (q : Space) 1 = (p : Space) 1 →
      (q : Space) 2 = 2 * (p : Space) 2 + 1 → M.side p = J (N.side q))
    (hi : ∀ a, J a ∈ range M.param → a ∈ range N.bottom ∪ range N.side)
    {K : Set N.carrier} (hK : IsCompact K) (hKi : K ⊆ manifoldInterior 3 N.carrier) :
    ∃ (M' : Cobordism g h) (X : Cobordism g f) (i : C(M'.carrier, X.carrier))
      (j : C(N.carrier, X.carrier)) (F : X.carrier ≃ₜ M.carrier),
      IsEmbedding i ∧ IsEmbedding j ∧ range i ∪ range j = univ ∧
      (∀ a b, i a = j b ↔ ∃ x, a = M'.bottom x ∧ b = N.top x) ∧
      (∀ x, X.top x = i (M'.top x)) ∧ (∀ x, X.bottom x = j (N.bottom x)) ∧
      (∀ p q : sideFaces, (q : Space) 0 = (p : Space) 0 → (q : Space) 1 = (p : Space) 1 →
        (q : Space) 2 = 2 * (p : Space) 2 - 1 → X.side p = i (M'.side q)) ∧
      (∀ p q : sideFaces, (q : Space) 0 = (p : Space) 0 → (q : Space) 1 = (p : Space) 1 →
        (q : Space) 2 = 2 * (p : Space) 2 + 1 → X.side p = j (N.side q)) ∧
      (∀ R : Cobordism g f, ∃ (R' : Cobordism g f) (e : R'.carrier ≃ₜ R.carrier),
        R'.Equivalent R ∧
          ∀ p, ∃ w, F (X.param p) = M.param w ∧ e (R'.param p) = R.param w) ∧
      X.orientation.PreservesOn M.orientation F univ ∧
      (∀ a ∈ K, F (j a) = J a) ∧ range (F ∘ j) ⊆ range J := by
  obtain ⟨M', X, i, j, F, hi', hj', hc, hm, ht, hb', hu, hd, hR, hF, hK', hJ', -, -⟩ :=
    exists_isComposite_of_embedding_collar M N J hJ hb hs hi hK hKi
  exact ⟨M', X, i, j, F, hi', hj', hc, hm, ht, hb', hu, hd, hR, hF, hK', hJ'⟩

end FiniteTypeFoundations.Cobordism

end
