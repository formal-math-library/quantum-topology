/-
Composition of cobordisms is associative up to equivalence.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.CompositeUnique
import Canon.Lemmas.FiniteTypeFoundations.Topology.SideReparam

/-!
# Associativity of composites

The two ways of stacking three cobordisms are glued from the same three pieces and differ only in
the heights on the side, by `z ↦ min (2 z + 1) (z + 1/2) ((z + 1)/2)`, so they are equivalent.

## Main results

* `FiniteTypeFoundations.IsSeamGluing.exists_map`: maps given on the two pieces.
* `FiniteTypeFoundations.Cobordism.IsComposite.assoc`: associativity.
-/

open Set Topology TopManifold

noncomputable section

namespace FiniteTypeFoundations

/-- A map of a glued space is given by maps of the pieces which agree on the seam. -/
theorem IsSeamGluing.exists_map {F A B P Y : Type} [TopologicalSpace F] [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace P] [TopologicalSpace Y] {α : C(F, A)} {β : C(F, B)}
    {jA : C(A, P)} {jB : C(B, P)} (h : IsSeamGluing α β jA jB) (u : C(A, Y)) (v : C(B, Y))
    (huv : ∀ x, u (α x) = v (β x)) :
    ∃ G : C(P, Y), (∀ a, G (jA a) = u a) ∧ ∀ b, G (jB b) = v b := by
  have := h.left.compactSpace
  have := h.right.compactSpace
  have := h.t2Space
  let e := GluedSpace.homeomorphOfCover h.glue jA.continuous jB.continuous h.injective_left
    h.injective_right h.meet h.range_union
  refine ⟨⟨GluedSpace.desc u v huv ∘ e.symm,
    (GluedSpace.continuous_desc huv u.continuous v.continuous).comp e.symm.continuous⟩,
    fun a => ?_, fun b => ?_⟩
  · show GluedSpace.desc u v huv (e.symm (jA a)) = u a
    rw [show jA a = e (GluedSpace.inl α β a) from rfl, e.symm_apply_apply]
    rfl
  · show GluedSpace.desc u v huv (e.symm (jB b)) = v b
    rw [show jB b = e (GluedSpace.inr α β b) from rfl, e.symm_apply_apply]
    rfl

namespace Cobordism

variable {g h l f : ℕ} {M : Cobordism g h} {N : Cobordism h l} {K : Cobordism l f}
  {P₁ : Cobordism g l} {P : Cobordism g f} {Q₁ : Cobordism h f} {Q : Cobordism g f}

/-- **Associativity**: the two composites of three cobordisms are equivalent. -/
theorem IsComposite.assoc (hP₁ : IsComposite M N P₁) (hP : IsComposite P₁ K P)
    (hQ₁ : IsComposite N K Q₁) (hQ : IsComposite M Q₁ Q) : P.Equivalent Q := by
  obtain ⟨a, b, ha, hb, hab, habm, at', abo, au, ad⟩ := hP₁
  obtain ⟨i, j, hi, hj, hij, hijm, it, ib, iu, id'⟩ := hP
  obtain ⟨c, d, hc, hd, hcd, hcdm, ct, cb, cu, cd⟩ := hQ₁
  obtain ⟨k, m, hk, hm, hkm, hkmm, kt, kb, ku, kd⟩ := hQ
  have gP₁ := isSeamGluing_of_isComposite ha hb hab habm
  have gP := isSeamGluing_of_isComposite hi hj hij hijm
  have gQ₁ := isSeamGluing_of_isComposite hc hd hcd hcdm
  have gQ := isSeamGluing_of_isComposite hk hm hkm hkmm
  -- the four maps
  obtain ⟨u, hua, hub⟩ := gP₁.exists_map k (m.comp c)
    fun x => (gQ.glue x).trans (congrArg m (ct x))
  obtain ⟨G, hGi, hGj⟩ := gP.exists_map u (m.comp d) fun x => by
    rw [abo, hub]
    exact congrArg m (gQ₁.glue x)
  obtain ⟨v, hvc, hvd⟩ := gQ₁.exists_map (i.comp b) j fun x => by
    show i (b (N.bottom x)) = j (K.top x)
    rw [← abo x]
    exact gP.glue x
  obtain ⟨G', hGk, hGm⟩ := gQ.exists_map (i.comp a) v fun x => by
    rw [ct, hvc]
    exact congrArg i (gP₁.glue x)
  have hleft : ∀ z, G' (G z) = z := fun z => by
    rcases hij.symm.subset (mem_univ z) with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · rcases hab.symm.subset (mem_univ y) with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · rw [hGi, hua, hGk]; rfl
      · rw [hGi, hub, ContinuousMap.comp_apply, hGm, hvc]; rfl
    · rw [hGj, ContinuousMap.comp_apply, hGm, hvd]
  have hright : ∀ z, G (G' z) = z := fun z => by
    rcases hkm.symm.subset (mem_univ z) with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · rw [hGk, ContinuousMap.comp_apply, hGi, hua]
    · rcases hcd.symm.subset (mem_univ y) with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · rw [hGm, hvc, ContinuousMap.comp_apply, hGi, hub]; rfl
      · rw [hGm, hvd, hGj]; rfl
  let F : P.carrier ≃ₜ Q.carrier :=
    { toFun := G
      invFun := G'
      left_inv := hleft
      right_inv := hright
      continuous_toFun := G.continuous
      continuous_invFun := G'.continuous }
  let φ : C(ℝ, ℝ) := ⟨fun z => min (2 * z + 1) (min (z + 1 / 2) ((z + 1) / 2)), by fun_prop⟩
  have hφ : StrictMono φ := fun x y hxy => lt_min
    ((min_le_left _ _).trans_lt (by linarith))
    (lt_min ((min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith)))
      ((min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith))))
  refine equivalent_of_reparamSide φ hφ (by norm_num [φ]) (by norm_num [φ]) F (fun x => ?_)
    (fun x => ?_) fun p => ?_
  · show G (P.top x) = Q.top x
    rw [it, hGi, at', hua, kt]
  · show G (P.bottom x) = Q.bottom x
    rw [ib, hGj, kb, cb]
    rfl
  show G (P.side (sideAt p (φ ((p : Space) 2)))) = Q.side p
  set z := (p : Space) 2 with hz
  have hz1 : -1 ≤ z ∧ z ≤ 1 := abs_le.1 p.2.2
  have haff : ∀ {w w' : ℝ} {q : sideFaces}, w ∈ Icc (-1 : ℝ) 1 → w' ∈ Icc (-1 : ℝ) 1 →
      q = sideAt p w → sideAt q w' = sideAt p w' := fun hw hw' e => by
    subst e
    obtain ⟨a0, a1, -⟩ := coe_sideAt p hw
    obtain ⟨b0, b1, b2⟩ := coe_sideAt (sideAt p _) hw'
    obtain ⟨c0, c1, c2⟩ := coe_sideAt p hw'
    exact Subtype.ext (eq_iff_coord.2
      ⟨(b0.trans a0).trans c0.symm, (b1.trans a1).trans c1.symm, b2.trans c2.symm⟩)
  rcases le_or_gt 0 z with h0 | h0
  · -- the upper half of `Q` is `M`, the upper quarter of `P`
    have e : φ z = (z + 1) / 2 := by
      show min (2 * z + 1) (min (z + 1 / 2) ((z + 1) / 2)) = _
      rw [min_eq_right (b := (z + 1) / 2) (by linarith), min_eq_right (by linarith)]
    have hI : φ z ∈ Icc (-1 : ℝ) 1 := e ▸ ⟨by linarith, by linarith⟩
    obtain ⟨a0, a1, a2⟩ := coe_sideAt p hI
    have hq : (2 * φ z - 1) ∈ Icc (-1 : ℝ) 1 := e ▸ ⟨by linarith, by linarith⟩
    rw [(side_eq iu id' _).1 (by linarith), hGi, a2, haff hI hq rfl]
    obtain ⟨b0, b1, b2⟩ := coe_sideAt p hq
    rw [(side_eq au ad _).1 (by linarith), hua, b2, haff hq ⟨by linarith, by linarith⟩ rfl,
      (side_eq ku kd p).1 h0, ← hz, e, show 2 * (2 * ((z + 1) / 2) - 1) - 1 = 2 * z - 1 by ring]
  rcases le_or_gt (-1 / 2) z with h1 | h1
  · -- the third quarter of `Q` is `N`, as is the second of `P`
    have e : φ z = z + 1 / 2 := by
      show min (2 * z + 1) (min (z + 1 / 2) ((z + 1) / 2)) = _
      rw [min_eq_left (b := (z + 1) / 2) (by linarith), min_eq_right (by linarith)]
    have hI : φ z ∈ Icc (-1 : ℝ) 1 := e ▸ ⟨by linarith, by linarith⟩
    obtain ⟨a0, a1, a2⟩ := coe_sideAt p hI
    have hq : (2 * φ z - 1) ∈ Icc (-1 : ℝ) 1 := e ▸ ⟨by linarith, by linarith⟩
    rw [(side_eq iu id' _).1 (by linarith), hGi, a2, haff hI hq rfl]
    obtain ⟨b0, b1, b2⟩ := coe_sideAt p hq
    have hq' : (2 * z + 1) ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
    rw [(side_eq au ad _).2 (by linarith), hub, b2, haff hq ⟨by linarith, by linarith⟩ rfl,
      (side_eq ku kd p).2 h0.le]
    obtain ⟨c0, c1, c2⟩ := coe_sideAt p hq'
    rw [← hz, (side_eq cu cd _).1 (by linarith), c2, haff hq' ⟨by linarith, by linarith⟩ rfl, e,
      show 2 * (2 * (z + 1 / 2) - 1) + 1 = 2 * (2 * z + 1) - 1 by ring]
    rfl
  · -- the lower quarter of `Q` is `K`, the lower half of `P`
    have e : φ z = 2 * z + 1 := by
      show min (2 * z + 1) (min (z + 1 / 2) ((z + 1) / 2)) = _
      rw [min_eq_left (le_min (by linarith) (by linarith))]
    have hI : φ z ∈ Icc (-1 : ℝ) 1 := e ▸ ⟨by linarith, by linarith⟩
    obtain ⟨a0, a1, a2⟩ := coe_sideAt p hI
    have hq : (2 * φ z + 1) ∈ Icc (-1 : ℝ) 1 := e ▸ ⟨by linarith, by linarith⟩
    rw [(side_eq iu id' _).2 (by linarith), hGj, a2, haff hI hq rfl, (side_eq ku kd p).2 h0.le]
    have hq' : (2 * z + 1) ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
    obtain ⟨c0, c1, c2⟩ := coe_sideAt p hq'
    rw [← hz, (side_eq cu cd _).2 (by linarith), c2, haff hq' ⟨by linarith, by linarith⟩ rfl, e]
    rfl

end Cobordism

end FiniteTypeFoundations

end
