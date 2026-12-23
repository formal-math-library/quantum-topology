import Canon.Bridge.Proofs.Manifold3.SideSpaceBoundary
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Other.Proofs.Lemmas.Manifold.Collar
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.ProjIcc

/-!
# A collar of the surface in the manifold cut open along it

The boundary of the space of sides has a corner where the part over the surface meets the part
over the boundary of the manifold.  Brown's collars of the boundary and, in the two parts, of
their common boundary give a collar of the part over the surface which keeps the points over the
boundary of the manifold there.

## Main results

* `Manifold3.SideSpace.exists_collar`: the collar of the part over the surface.
-/

noncomputable section

open Set Filter Topology

namespace Manifold3

/-- Brown's collar of the whole boundary of a compact manifold, with the boundary given as a
set. -/
theorem exists_boundary_collar {n : ℕ} [NeZero n] {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (hX : TopManifold.IsTopologicalManifold n X) {B : Set X}
    (hB : ∀ x, x ∈ TopManifold.boundary n X ↔ x ∈ B) :
    ∃ c : B × Ico (0 : ℝ) 1 → X, IsOpenEmbedding c ∧ (∀ x : B, c (x, ⟨0, by simp⟩) = x) ∧
      ∀ q, c q ∈ B → (q.2 : ℝ) = 0 := by
  have hbd : B = Canon.manifoldBoundary n X := by
    rw [← hX.boundary_eq_other]
    exact Set.ext fun x => (hB x).symm
  obtain ⟨U, c, hU, hUC, hc, hc₀, hcb, -⟩ := hX.toOther.exists_collar isCompact_univ
  have hUu : U = univ := eq_univ_of_forall fun x => hUC x (mem_univ _)
  let i : B ≃ₜ U := (Homeomorph.setCongr hbd).trans
    ((Homeomorph.Set.univ _).symm.trans (Homeomorph.setCongr hUu.symm))
  refine ⟨c ∘ i.prodCongr (Homeomorph.refl _), hc.comp (Homeomorph.isOpenEmbedding _),
    fun x => ?_, fun q hq => hcb _ (hbd.subset hq)⟩
  exact hc₀ (i x)

namespace CornerBend

/-- The weight with which the height bends the edge coordinate: one near the edge and zero from
`3 / 4` on. -/
def weight (r : ℝ) : ℝ := max 0 (min 1 (3 - 4 * r))

/-- The bent edge coordinate. -/
def bend (r t : ℝ) : ℝ := r - t * weight r

theorem continuous_bend : Continuous fun p : ℝ × ℝ => bend p.1 p.2 := by
  unfold bend weight; fun_prop

theorem weight_nonneg (r : ℝ) : 0 ≤ weight r := le_max_left _ _

theorem weight_le_one (r : ℝ) : weight r ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem weight_of_le {r : ℝ} (h : r ≤ 1 / 2) : weight r = 1 := by
  rw [weight, min_eq_left (by linarith), max_eq_right zero_le_one]

theorem weight_of_ge {r : ℝ} (h : 3 / 4 ≤ r) : weight r = 0 := by
  rw [weight, max_eq_left]
  exact (min_le_right _ _).trans (by linarith)

/-- From the edge coordinate `t` on the bent coordinate is not negative. -/
theorem bend_nonneg {r t : ℝ} (ht : 0 ≤ t) (h : t ≤ r) : 0 ≤ bend r t := by
  have := mul_le_of_le_one_right ht (weight_le_one r)
  unfold bend
  linarith

/-- Below the height `t ≤ 1 / 2` the bent coordinate is `r - t`. -/
theorem bend_of_le {r t : ℝ} (h : r ≤ t) (ht : t ≤ 1 / 2) : bend r t = r - t := by
  rw [bend, weight_of_le (h.trans ht), mul_one]

theorem strictMono_bend {t : ℝ} (ht : 0 ≤ t) : StrictMono fun r => bend r t := by
  intro a b hab
  have hw : weight b ≤ weight a := by
    unfold weight
    exact max_le_max le_rfl (min_le_min le_rfl (by linarith))
  show bend a t < bend b t
  unfold bend
  have := mul_le_mul_of_nonneg_left hw ht
  linarith

theorem bend_mem {r t : ℝ} (hr : r ∈ Icc (0 : ℝ) (3 / 4)) (ht : t ∈ Icc (0 : ℝ) (1 / 4)) :
    bend r t ∈ Icc (-(1 / 4) : ℝ) (3 / 4) := by
  have h1 := mul_nonneg ht.1 (weight_nonneg r)
  have h2 := mul_le_of_le_one_right ht.1 (weight_le_one r)
  unfold bend
  constructor <;> linarith [hr.1, hr.2, ht.2]

/-- The height and the bent coordinate determine both coordinates. -/
theorem eq_of_bend_eq {r t r' t' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r') (ht : 0 ≤ t) (ht' : 0 ≤ t')
    (h2 : t ≤ 1 / 2) (h2' : t' ≤ 1 / 2) (h : bend r t = bend r' t')
    (hm : min r t = min r' t') : r = r' ∧ t = t' := by
  rcases le_total t r with hc | hc <;> rcases le_total t' r' with hc' | hc'
  · rw [min_eq_right hc, min_eq_right hc'] at hm
    subst hm
    exact ⟨(strictMono_bend ht).injective h, rfl⟩
  · rw [min_eq_right hc, min_eq_left hc'] at hm
    have e := bend_of_le hc' h2'
    have : 0 ≤ bend r t := bend_nonneg ht hc
    have he : t' = r' := by linarith
    subst he
    refine ⟨?_, hm⟩
    have e' : bend r t = bend t t := by rw [h, hm]
    exact (strictMono_bend ht).injective e' ▸ hm
  · rw [min_eq_left hc, min_eq_right hc'] at hm
    have e := bend_of_le hc h2
    have : 0 ≤ bend r' t' := bend_nonneg ht' hc'
    have he : t = r := by linarith
    subst he
    subst hm
    exact ⟨((strictMono_bend ht).injective h), rfl⟩
  · rw [min_eq_left hc, min_eq_left hc'] at hm
    rw [bend_of_le hc h2, bend_of_le hc' h2'] at h
    exact ⟨hm, by linarith⟩

/-- Every bent coordinate up to `3 / 4` is taken at each height up to `1 / 4`. -/
theorem exists_bend_eq {x t : ℝ} (hx : x ∈ Icc (0 : ℝ) (3 / 4)) (ht : t ∈ Icc (0 : ℝ) (1 / 4)) :
    ∃ r ∈ Icc t (3 / 4), bend r t = x := by
  refine intermediate_value_Icc (by linarith [ht.2])
    (continuous_bend.comp (continuous_id.prodMk continuous_const)).continuousOn ?_
  constructor
  · show bend t t ≤ x
    rw [bend_of_le le_rfl (by linarith [ht.2])]
    linarith [hx.1]
  · show x ≤ bend (3 / 4) t
    rw [bend, weight_of_ge le_rfl]
    linarith [hx.2]

end CornerBend

namespace SideSpace

open CornerBend

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] {S : Set M}

/-- **The collar of the part over the surface, straight at the corner**: an open embedding of
`overSurface S × [0, 1/4)` into the space of sides which is the inclusion at height zero, stays off
the part over the surface above it, and is over the boundary of the manifold exactly above its
points there. -/
theorem exists_collar (hM : TopManifold.IsTopologicalManifold 3 M) (hS : IsClosed S)
    (hch : ∀ y : M, ∃ e, IsSideChart S e ∧ y ∈ e.source) :
    ∃ H : overSurface S × Ico (0 : ℝ) (1 / 4) → SideSpace S, IsOpenEmbedding H ∧
      (∀ s : overSurface S, H (s, ⟨0, by norm_num⟩) = s) ∧
      (∀ q, H q ∈ overSurface S → (q.2 : ℝ) = 0) ∧
      ∀ q, H q ∈ overBoundary S ↔ q.1.1 ∈ overBoundary S := by
  classical
  have := compactSpace hch
  have := t2Space (S := S)
  have hScl := isClosed_overSurface hS (S := S)
  have hTcl := isClosed_overBoundary (S := S) hM
  have := isCompact_iff_compactSpace.1 hScl.isCompact
  have := isCompact_iff_compactSpace.1 hTcl.isCompact
  -- the three collars
  obtain ⟨c, hc, hc₀, hcb⟩ :=
    exists_boundary_collar (isTopologicalManifold hch) (mem_boundary_iff hch)
  obtain ⟨cS, hcS, hcS₀, hcSb⟩ := exists_boundary_collar
    (isTopologicalManifold_overSurface hch hS) (B := {G : overSurface S | G.1 ∈ overBoundary S})
    (mem_boundary_overSurface_iff hch)
  obtain ⟨cT, hcT, hcT₀, hcTb⟩ := exists_boundary_collar
    (isTopologicalManifold_overBoundary hch hM) (B := {G : overBoundary S | G.1 ∈ overSurface S})
    (mem_boundary_overBoundary_iff hch)
  let Edge := {G : overSurface S | G.1 ∈ overBoundary S}
  have : CompactSpace Edge := isCompact_iff_compactSpace.1
    ((hTcl.preimage continuous_subtype_val).isCompact)
  let aT : Edge × Ico (0 : ℝ) 1 → overBoundary S := fun q => cT (⟨⟨q.1.1.1, q.1.2⟩, q.1.1.2⟩, q.2)
  have haT : IsOpenEmbedding aT := hcT.comp (IsOpenEmbedding.prodMap
    (Homeomorph.isOpenEmbedding
      { toFun := fun b : Edge =>
          (⟨⟨b.1.1, b.2⟩, b.1.2⟩ : {G : overBoundary S | G.1 ∈ overSurface S})
        invFun := fun b => ⟨⟨b.1.1, b.2⟩, b.1.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }) IsOpenEmbedding.id)
  have haT₀ : ∀ b : Edge, (aT (b, ⟨0, by simp⟩) : SideSpace S) = b.1.1 := fun b =>
    congrArg Subtype.val (hcT₀ ⟨⟨b.1.1, b.2⟩, b.1.2⟩)
  have haTb : ∀ q, (aT q : SideSpace S) ∈ overSurface S → (q.2 : ℝ) = 0 := fun q hq => hcTb _ hq
  -- the edge coordinates in the part over the surface
  let φ := hcS.isEmbedding.toHomeomorph
  let K : Set (overSurface S) := cS '' {q | (q.2 : ℝ) ≤ 3 / 4}
  have hKcl : IsClosed K := by
    have hcomp : IsCompact ({q : Edge × Ico (0 : ℝ) 1 | (q.2 : ℝ) ≤ 3 / 4}) := by
      have : {q : Edge × Ico (0 : ℝ) 1 | (q.2 : ℝ) ≤ 3 / 4} =
          (univ : Set Edge) ×ˢ {r : Ico (0 : ℝ) 1 | (r : ℝ) ≤ 3 / 4} := by ext; simp
      rw [this]
      refine isCompact_univ.prod (IsEmbedding.subtypeVal.isCompact_iff.2 ?_)
      have hi : Subtype.val '' {r : Ico (0 : ℝ) 1 | (r : ℝ) ≤ 3 / 4} = Icc 0 (3 / 4) := by
        ext r
        exact ⟨fun ⟨u, hu, h⟩ => h ▸ ⟨u.2.1, hu⟩,
          fun h => ⟨⟨r, h.1, by linarith [h.2]⟩, h.2, rfl⟩⟩
      rw [hi]
      exact isCompact_Icc
    exact (hcomp.image hcS.continuous).isClosed
  -- the boundary of the space of sides in the coordinates of the edge
  let Bd := ↥(overSurface S ∪ overBoundary S)
  have h78 : (0 : ℝ) ≤ 7 / 8 := by norm_num
  let clamp : ℝ → Ico (0 : ℝ) 1 := fun x =>
    ⟨(projIcc 0 (7 / 8) h78 x : ℝ), (projIcc 0 (7 / 8) h78 x).2.1,
      (projIcc 0 (7 / 8) h78 x).2.2.trans_lt (by norm_num)⟩
  have hclampc : Continuous clamp :=
    (continuous_subtype_val.comp continuous_projIcc).subtype_mk _
  have hclamp0 : ∀ {x : ℝ}, x ≤ 0 → clamp x = ⟨0, by simp⟩ := fun {x} hx => by
    refine Subtype.ext ?_
    show ((projIcc 0 (7 / 8) h78 x : Icc (0 : ℝ) (7 / 8)) : ℝ) = 0
    rw [projIcc_of_le_left h78 hx]
  have hclampid : ∀ {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 7 / 8), (clamp x : ℝ) = x := fun {x} h0 h1 => by
    show ((projIcc 0 (7 / 8) h78 x : Icc (0 : ℝ) (7 / 8)) : ℝ) = x
    rw [projIcc_of_mem h78 ⟨h0, h1⟩]
  let edge : Edge × ℝ → Bd := fun q =>
    if 0 ≤ q.2 then ⟨(cS (q.1, clamp q.2)).1, Or.inl (cS _).2⟩
    else ⟨(aT (q.1, clamp (-q.2))).1, Or.inr (aT _).2⟩
  have hedge : Continuous edge := by
    refine continuous_if_le continuous_const continuous_snd ?_ ?_ fun q hq => Subtype.ext ?_
    · exact (((continuous_subtype_val.comp hcS.continuous).comp
        (continuous_fst.prodMk (hclampc.comp continuous_snd))).subtype_mk _).continuousOn
    · exact (((continuous_subtype_val.comp haT.continuous).comp
        (continuous_fst.prodMk (hclampc.comp continuous_snd.neg))).subtype_mk _).continuousOn
    · show (cS (q.1, clamp q.2)).1 = (aT (q.1, clamp (-q.2))).1
      rw [hclamp0 hq.symm.le, hclamp0 (by linarith), hcS₀, haT₀]
  -- the collar in coordinates
  have hφ : ∀ q, φ.symm ⟨cS q, mem_range_self q⟩ = q := fun q =>
    φ.injective (by rw [φ.apply_symm_apply]; rfl)
  have hKdef : ∀ q, cS q ∈ K ↔ (q.2 : ℝ) ≤ 3 / 4 := fun q =>
    hcS.injective.mem_set_image
  let D := overSurface S × Icc (0 : ℝ) (1 / 4)
  let bent : D → Bd × Ico (0 : ℝ) 1 := fun q =>
    if h : q.1 ∈ K then
      let p := φ.symm ⟨q.1, image_subset_range _ _ h⟩
      (edge (p.1, bend p.2 q.2), ⟨min (p.2 : ℝ) q.2, le_min p.2.2.1 q.2.2.1,
        (min_le_right _ _).trans_lt (q.2.2.2.trans_lt (by norm_num))⟩)
    else (⟨q.1.1, Or.inl q.1.2⟩, ⟨q.2, q.2.2.1, q.2.2.2.trans_lt (by norm_num)⟩)
  have hbent_mem : ∀ (p : Edge × Ico (0 : ℝ) 1) (t : Icc (0 : ℝ) (1 / 4)), (p.2 : ℝ) ≤ 3 / 4 →
      bent (cS p, t) = (edge (p.1, bend p.2 t), ⟨min (p.2 : ℝ) t, le_min p.2.2.1 t.2.1,
        (min_le_right _ _).trans_lt (t.2.2.trans_lt (by norm_num))⟩) := fun p t hp => by
    simp only [bent, (hKdef p).2 hp, dif_pos, hφ]
  have hbent_out : ∀ (s : overSurface S) (t : Icc (0 : ℝ) (1 / 4)), s ∉ K →
      bent (s, t) = (⟨s.1, Or.inl s.2⟩, ⟨t, t.2.1, t.2.2.trans_lt (by norm_num)⟩) := fun s t hs => by
    simp only [bent, hs, dif_neg, not_false_iff]
  have hbent : Continuous bent := by
    refine continuousOn_univ.1 ?_
    have hcov : (univ : Set D) = (Prod.fst ⁻¹' K) ∪ closure (Prod.fst ⁻¹' Kᶜ) :=
      (eq_univ_of_forall fun q => (em (q.1 ∈ K)).imp id fun h => subset_closure h).symm
    rw [hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (hKcl.preimage continuous_fst) isClosed_closure
    · rw [continuousOn_iff_continuous_domRestrict]
      have hp : Continuous fun q : Prod.fst ⁻¹' K =>
          φ.symm ⟨(q.1 : D).1, image_subset_range _ _ q.2⟩ :=
        φ.symm.continuous.comp ((continuous_fst.comp continuous_subtype_val).subtype_mk _)
      have hr : Continuous fun q : Prod.fst ⁻¹' K =>
          ((φ.symm ⟨(q.1 : D).1, image_subset_range _ _ q.2⟩).2 : ℝ) :=
        continuous_subtype_val.comp hp.snd
      have ht : Continuous fun q : Prod.fst ⁻¹' K => ((q.1 : D).2 : ℝ) :=
        continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
      refine (Continuous.prodMk (hedge.comp (hp.fst.prodMk (continuous_bend.comp (hr.prodMk ht))))
        ((hr.min ht).subtype_mk fun q => ⟨le_min (φ.symm _).2.2.1 q.1.2.2.1,
          (min_le_right _ _).trans_lt (q.1.2.2.2.trans_lt (by norm_num))⟩)).congr fun q => ?_
      simp only [Set.domRestrict_apply, bent, show (q.1 : D).1 ∈ K from q.2, dif_pos]
      rfl
    · refine ((((continuous_subtype_val.comp continuous_fst).subtype_mk fun q : D =>
        Or.inl q.1.2).prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk fun q : D =>
          ⟨q.2.2.1, q.2.2.2.trans_lt (by norm_num)⟩))).continuousOn.congr fun q hq => ?_
      by_cases hK : q.1 ∈ K
      · obtain ⟨p, hp, hpq⟩ := hK
        have hp34 : (p.2 : ℝ) = 3 / 4 := by
          refine le_antisymm hp (not_lt.1 fun hlt => ?_)
          have hopen : IsOpen (Prod.fst ⁻¹' (cS '' {u | (u.2 : ℝ) < 3 / 4}) : Set D) :=
            (hcS.isOpenMap _ (isOpen_lt (continuous_subtype_val.comp continuous_snd)
              continuous_const)).preimage continuous_fst
          obtain ⟨x, ⟨u, hu, hux⟩, hx⟩ :=
            mem_closure_iff.1 hq _ hopen ⟨p, hlt, hpq⟩
          exact hx ⟨u, (show (u.2 : ℝ) ≤ 3 / 4 from le_of_lt hu), hux⟩
        have hq' : q = (cS p, q.2) := Prod.ext hpq.symm rfl
        rw [hq', hbent_mem p q.2 hp]
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · show (edge (p.1, bend p.2 q.2)).1 = (cS p).1
          rw [hp34, bend, weight_of_ge le_rfl, mul_zero, sub_zero]
          simp only [edge, show (0 : ℝ) ≤ 3 / 4 by norm_num, if_true]
          rw [show clamp (3 / 4) = p.2 from Subtype.ext ((hclampid (by norm_num) (by norm_num)).trans
            hp34.symm)]
        · show min (p.2 : ℝ) q.2 = q.2
          exact min_eq_right (by linarith [q.2.2.2])
      · exact hbent_out q.1 q.2 hK
  -- the coordinates on the two parts of the boundary
  have hnn : ∀ (b : Edge) {x : ℝ}, 0 ≤ x →
      edge (b, x) = ⟨(cS (b, clamp x)).1, Or.inl (cS _).2⟩ := fun b x hx => by
    simp [edge, hx]
  have hneg : ∀ (b : Edge) {x : ℝ}, x < 0 →
      edge (b, x) = ⟨(aT (b, clamp (-x))).1, Or.inr (aT _).2⟩ := fun b x hx => by
    simp [edge, hx.not_ge]
  have hedge_surface : ∀ (b : Edge) {x : ℝ}, x ≤ 3 / 4 → -(1 / 4) ≤ x →
      (edge (b, x)).1 ∈ overSurface S → 0 ≤ x := fun b x hx hx' h => by
    by_contra hlt
    rw [hneg b (not_le.1 hlt)] at h
    have := haTb _ h
    rw [hclampid (by linarith) (by linarith)] at this
    linarith [not_le.1 hlt]
  have hedge_inj : ∀ (b b' : Edge) {x x' : ℝ}, x ∈ Icc (-(1 / 4) : ℝ) (3 / 4) →
      x' ∈ Icc (-(1 / 4) : ℝ) (3 / 4) → edge (b, x) = edge (b', x') → b = b' ∧ x = x' := by
    intro b b' x x' hx hx' h
    rcases le_or_gt 0 x with h0 | h0 <;> rcases le_or_gt 0 x' with h0' | h0'
    · rw [hnn b h0, hnn b' h0'] at h
      obtain ⟨h1, h2⟩ :=
        Prod.ext_iff.1 (hcS.injective (Subtype.ext (congrArg (fun z : Bd => z.1) h :)))
      refine ⟨h1, ?_⟩
      rw [← hclampid h0 (by linarith [hx.2]), ← hclampid h0' (by linarith [hx'.2])]
      exact congrArg Subtype.val h2
    · have h' := hedge_surface b' hx'.2 hx'.1 (h ▸ hnn b h0 ▸ (cS _).2)
      linarith
    · have h' := hedge_surface b hx.2 hx.1 (h.symm ▸ hnn b' h0' ▸ (cS _).2)
      linarith
    · rw [hneg b h0, hneg b' h0'] at h
      obtain ⟨h1, h2⟩ :=
        Prod.ext_iff.1 (haT.injective (Subtype.ext (congrArg (fun z : Bd => z.1) h :)))
      refine ⟨h1, ?_⟩
      have h3 := congrArg Subtype.val h2
      simp only at h3
      rw [hclampid (by linarith) (by linarith [hx.1]),
        hclampid (by linarith) (by linarith [hx'.1])] at h3
      linarith
  have hinj : Function.Injective bent := by
    rintro ⟨s, t⟩ ⟨s', t'⟩ h
    by_cases hs : s ∈ K <;> by_cases hs' : s' ∈ K
    · obtain ⟨p, hp, rfl⟩ := hs
      obtain ⟨p', hp', rfl⟩ := hs'
      rw [hbent_mem p t hp, hbent_mem p' t' hp', Prod.ext_iff] at h
      obtain ⟨h1, h2⟩ := hedge_inj p.1 p'.1 (bend_mem ⟨p.2.2.1, hp⟩ t.2)
        (bend_mem ⟨p'.2.2.1, hp'⟩ t'.2) h.1
      obtain ⟨h3, h4⟩ := eq_of_bend_eq p.2.2.1 p'.2.2.1 t.2.1 t'.2.1
        (by linarith [t.2.2]) (by linarith [t'.2.2]) h2 (congrArg Subtype.val h.2)
      rw [show p = p' from Prod.ext h1 (Subtype.ext h3), Subtype.ext h4]
    · obtain ⟨p, hp, rfl⟩ := hs
      rw [hbent_mem p t hp, hbent_out s' t' hs', Prod.ext_iff] at h
      have hx := bend_mem ⟨p.2.2.1, hp⟩ t.2
      have h0 := hedge_surface p.1 hx.2 hx.1 ((congrArg Subtype.val h.1).symm ▸ s'.2)
      have h1 := congrArg Subtype.val h.1
      rw [hnn _ h0] at h1
      refine absurd ?_ hs'
      rw [show s' = cS (p.1, clamp (bend p.2 t)) from Subtype.ext h1.symm, hKdef]
      rw [hclampid h0 (by linarith [hx.2])]
      exact hx.2
    · obtain ⟨p', hp', rfl⟩ := hs'
      rw [hbent_mem p' t' hp', hbent_out s t hs, Prod.ext_iff] at h
      have hx := bend_mem ⟨p'.2.2.1, hp'⟩ t'.2
      have h0 := hedge_surface p'.1 hx.2 hx.1 ((congrArg Subtype.val h.1) ▸ s.2)
      have h1 := congrArg Subtype.val h.1
      rw [hnn _ h0] at h1
      refine absurd ?_ hs
      rw [show s = cS (p'.1, clamp (bend p'.2 t')) from Subtype.ext h1, hKdef]
      rw [hclampid h0 (by linarith [hx.2])]
      exact hx.2
    · rw [hbent_out s t hs, hbent_out s' t' hs', Prod.ext_iff] at h
      exact Prod.ext (Subtype.ext (congrArg Subtype.val h.1 :))
        (Subtype.ext (congrArg Subtype.val h.2 :))
  -- below `1 / 4` the image is open
  let W : ℝ → Set Bd := fun a =>
    {p | p.1 ∈ overSurface S ∨ ∃ q : Edge × Ico (0 : ℝ) 1, (q.2 : ℝ) < a ∧ (aT q).1 = p.1}
  have hW : ∀ a, 0 < a → IsOpen (W a) := fun a ha => by
    refine isClosed_compl_iff.1 ?_
    have hcl : IsClosed (Subtype.val '' (aT '' {q | (q.2 : ℝ) < a})ᶜ : Set (SideSpace S)) :=
      hTcl.isClosedEmbedding_subtypeVal.isClosedMap _ (haT.isOpenMap _
        (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)).isClosed_compl
    convert hcl.preimage (continuous_subtype_val : Continuous (Subtype.val : Bd → SideSpace S))
      using 1
    ext p
    simp only [W, mem_compl_iff, mem_ofPred_eq, mem_preimage, not_or, not_exists, not_and]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨p.1, p.2.resolve_left h1⟩, fun ⟨q, hq, h⟩ => h2 q hq (congrArg Subtype.val h), rfl⟩
    · rintro ⟨u, hu, hup⟩
      refine ⟨fun hpS => hu ?_, fun q hq h => hu ⟨q, hq, Subtype.ext (h.trans hup.symm)⟩⟩
      refine ⟨(⟨⟨u.1, hup ▸ hpS⟩, u.2⟩, ⟨0, by simp⟩), ha, Subtype.ext (haT₀ _)⟩
  let Z : Set (Bd × Ico (0 : ℝ) 1) :=
    ⋃ a ∈ Ioo (0 : ℝ) (1 / 4 + 1), {p | p.1 ∈ W a ∧ (p.2 : ℝ) < 1 / 4 ∧ (p.2 : ℝ) + a < 1 / 4}
  have hZ : IsOpen Z := isOpen_biUnion fun a ha => ((hW a ha.1).preimage continuous_fst).inter
    ((isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const).inter
      (isOpen_lt ((continuous_subtype_val.comp continuous_snd).add continuous_const)
        continuous_const))
  have hmemZ : ∀ p, p ∈ Z ↔ ((p.2 : ℝ) < 1 / 4 ∧ (p.1.1 ∈ overSurface S ∨
      ∃ q : Edge × Ico (0 : ℝ) 1, (q.2 : ℝ) + p.2 < 1 / 4 ∧ (aT q).1 = p.1.1)) := fun p => by
    simp only [Z, mem_iUnion, mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨a, -, hW, hp, ha⟩
      exact ⟨hp, hW.imp id fun ⟨q, hq, h⟩ => ⟨q, by linarith, h⟩⟩
    · rintro ⟨hp, h⟩
      rcases h with h | ⟨q, hq, h⟩
      · exact ⟨(1 / 4 - p.2) / 2, ⟨by linarith, by linarith [p.2.2.1]⟩, Or.inl h, hp, by linarith⟩
      · exact ⟨(q.2 + (1 / 4 - p.2)) / 2, ⟨by linarith [q.2.2.1], by linarith [p.2.2.1]⟩,
          Or.inr ⟨q, by linarith, h⟩, hp, by linarith⟩
  have hto : ∀ q : D, (q.2 : ℝ) < 1 / 4 → bent q ∈ Z := by
    rintro ⟨s, t⟩ ht
    rw [hmemZ]
    by_cases hs : s ∈ K
    · obtain ⟨p, hp, rfl⟩ := hs
      rw [hbent_mem p t hp]
      refine ⟨(min_le_right _ _).trans_lt ht, ?_⟩
      rcases le_or_gt 0 (bend p.2 t) with h0 | h0
      · exact Or.inl (by rw [hnn _ h0]; exact (cS _).2)
      · refine Or.inr ⟨(p.1, clamp (-bend p.2 t)), ?_, by rw [hneg _ h0]⟩
        have hx := bend_mem ⟨p.2.2.1, hp⟩ t.2
        rw [hclampid (by linarith) (by linarith [hx.1])]
        have hle : (p.2 : ℝ) ≤ t := by
          by_contra hgt
          linarith [bend_nonneg t.2.1 (not_le.1 hgt).le]
        show -bend p.2 t + min (p.2 : ℝ) t < 1 / 4
        rw [bend_of_le hle (by linarith [t.2.2]), min_eq_left hle]
        linarith
    · rw [hbent_out s t hs]
      exact ⟨ht, Or.inl s.2⟩
  have hfrom : ∀ p ∈ Z, ∃ q : D, (q.2 : ℝ) < 1 / 4 ∧ bent q = p := by
    intro p hp
    obtain ⟨hp2, hp1⟩ := (hmemZ p).1 hp
    rcases hp1 with h | ⟨q, hq, h⟩
    · by_cases hK : (⟨p.1.1, h⟩ : overSurface S) ∈ K
      · obtain ⟨u, hu, hup⟩ := hK
        obtain ⟨r, hr, hrx⟩ :=
          exists_bend_eq (x := (u.2 : ℝ)) (t := (p.2 : ℝ)) ⟨u.2.2.1, hu⟩ ⟨p.2.2.1, hp2.le⟩
        refine ⟨(cS (u.1, ⟨r, p.2.2.1.trans hr.1, hr.2.trans_lt (by norm_num)⟩),
          ⟨p.2, p.2.2.1, hp2.le⟩), hp2, ?_⟩
        rw [hbent_mem _ _ hr.2]
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext (min_eq_right hr.1))
        show (edge (u.1, bend r p.2)).1 = _
        rw [hrx, hnn _ u.2.2.1, show clamp u.2 = u.2 from Subtype.ext
          (hclampid u.2.2.1 (by linarith [show (u.2 : ℝ) ≤ 3 / 4 from hu]))]
        exact congrArg (fun z : overSurface S => z.1) hup
      · exact ⟨(⟨p.1.1, h⟩, ⟨p.2, p.2.2.1, hp2.le⟩), hp2, by rw [hbent_out _ _ hK]⟩
    · have hle : (p.2 : ℝ) ≤ 3 / 4 := by linarith
      refine ⟨(cS (q.1, p.2), ⟨q.2 + p.2, add_nonneg q.2.2.1 p.2.2.1, hq.le⟩), hq, ?_⟩
      rw [hbent_mem _ _ hle]
      have hbq : bend p.2 ((q.2 : ℝ) + p.2) = -(q.2 : ℝ) := by
        rw [bend_of_le (by linarith [q.2.2.1]) (by linarith)]
        ring
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext (min_eq_left (by linarith [q.2.2.1])))
      show (edge (q.1, bend p.2 ((q.2 : ℝ) + p.2))).1 = _
      rw [hbq, ← h]
      rcases eq_or_lt_of_le q.2.2.1 with h0 | h0
      · rw [hnn _ (by linarith), hclamp0 (by linarith), hcS₀,
          show q = (q.1, ⟨0, by simp⟩) from Prod.ext rfl (Subtype.ext h0.symm), haT₀]
      · rw [hneg _ (by linarith), show clamp (- -(q.2 : ℝ)) = q.2 from Subtype.ext
          (by rw [neg_neg, hclampid q.2.2.1 (by linarith [p.2.2.1])])]
  -- the collar
  have hemb : IsEmbedding bent := by
    have : T2Space Bd := inferInstanceAs (T2Space ↥(overSurface S ∪ overBoundary S))
    exact (hbent.isClosedEmbedding hinj).isEmbedding
  let inc : overSurface S × Ico (0 : ℝ) (1 / 4) → D := fun q => (q.1, ⟨q.2, q.2.2.1, q.2.2.2.le⟩)
  have hinc : IsEmbedding inc := IsEmbedding.id.prodMap (IsEmbedding.inclusion Ico_subset_Icc_self)
  have hrange : range (bent ∘ inc) = Z := by
    refine Subset.antisymm (range_subset_iff.2 fun q => hto _ q.2.2.2) fun p hp => ?_
    obtain ⟨q, hq, rfl⟩ := hfrom p hp
    exact ⟨(q.1, ⟨q.2, q.2.2.1, hq⟩), rfl⟩
  have hopen : IsOpenEmbedding (bent ∘ inc) := ⟨hemb.comp hinc, hrange.symm ▸ hZ⟩
  have hstart : ∀ (s : overSurface S) (h : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 4)),
      bent (s, ⟨0, h⟩) = (⟨s.1, Or.inl s.2⟩, ⟨0, by simp⟩) := by
    intro s h
    by_cases hs : s ∈ K
    · obtain ⟨p, hp, rfl⟩ := hs
      rw [hbent_mem p _ hp]
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext (min_eq_right p.2.2.1))
      show (edge (p.1, bend p.2 0)).1 = (cS p).1
      rw [show bend p.2 0 = p.2 by simp [bend], hnn _ p.2.2.1, show clamp p.2 = p.2 from
        Subtype.ext (hclampid p.2.2.1 (by linarith [show (p.2 : ℝ) ≤ 3 / 4 from hp]))]
    · exact hbent_out s _ hs
  refine ⟨c ∘ (bent ∘ inc), hc.comp hopen, fun s => ?_, fun q hq => ?_, fun q => ?_⟩
  · show c (bent (s, ⟨0, _⟩)) = s
    rw [hstart s ⟨le_rfl, by norm_num⟩, hc₀]
  · have h0 := hcb _ (Or.inl hq)
    have hpre : c ((bent ∘ inc) q) = ((bent ∘ inc) q).1.1 := by
      conv_lhs => rw [show (bent ∘ inc) q = (((bent ∘ inc) q).1, ⟨0, by simp⟩) from
        Prod.ext rfl (Subtype.ext h0)]
      exact hc₀ _
    obtain ⟨s, t⟩ := q
    simp only [Function.comp_apply, inc] at hq hpre h0 ⊢
    by_cases hs : s ∈ K
    · obtain ⟨p, hp, rfl⟩ := hs
      rw [hbent_mem p _ hp] at h0 hq hpre
      rw [hpre] at hq
      have hm : min (p.2 : ℝ) t = 0 := h0
      have h1 := hedge_surface p.1 (bend_mem ⟨p.2.2.1, hp⟩ ⟨t.2.1, t.2.2.le⟩).2
        (bend_mem ⟨p.2.2.1, hp⟩ ⟨t.2.1, t.2.2.le⟩).1 hq
      rcases le_total (p.2 : ℝ) t with hpt | hpt
      · rw [min_eq_left hpt] at hm
        rw [hm, bend_of_le t.2.1 (by linarith [t.2.2])] at h1
        linarith [t.2.1]
      · rwa [min_eq_right hpt] at hm
    · rw [hbent_out s _ hs] at h0
      exact h0
  · obtain ⟨s, t⟩ := q
    show c (bent (inc (s, t))) ∈ overBoundary S ↔ s.1 ∈ overBoundary S
    rcases eq_or_lt_of_le t.2.1 with h0 | h0
    · rw [show inc (s, t) = (s, ⟨0, by norm_num⟩) from Prod.ext rfl (Subtype.ext h0.symm), hstart,
        hc₀]
    constructor
    · intro h
      have hm : ((bent (inc (s, t))).2 : ℝ) = 0 := hcb _ (Or.inr h)
      by_cases hs : s ∈ K
      · obtain ⟨p, hp, rfl⟩ := hs
        rw [hbent_mem p _ hp] at hm
        replace hm : min (p.2 : ℝ) t = 0 := hm
        rcases le_total (p.2 : ℝ) t with hpt | hpt
        · rw [min_eq_left hpt] at hm
          rw [show p = (p.1, ⟨0, by simp⟩) from Prod.ext rfl (Subtype.ext hm), hcS₀]
          exact p.1.2
        · rw [min_eq_right hpt] at hm
          linarith
      · rw [hbent_out s _ hs] at hm
        exact absurd hm h0.ne'
    · intro h
      obtain ⟨b, rfl⟩ : ∃ b : Edge, cS (b, ⟨0, by simp⟩) = s := ⟨⟨s, h⟩, hcS₀ _⟩
      rw [hbent_mem _ _ (by norm_num)]
      suffices h' : ∀ u : Ico (0 : ℝ) 1, (u : ℝ) = 0 →
          c (edge (b, bend 0 t), u) ∈ overBoundary S from h' _ (min_eq_left h0.le)
      intro u hu
      rw [show u = ⟨0, by simp⟩ from Subtype.ext hu, hc₀, bend_of_le h0.le (by linarith [t.2.2]),
        hneg _ (by linarith)]
      exact (aT _).2

end SideSpace

end Manifold3
