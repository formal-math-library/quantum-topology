/-
Each half of the corner at a vertex is a ball.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Chain.CollarBall
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.VertexPair.Cut

/-!
# The halves of a corner

The half of the piece of a vertex is a ball with the halves of the discs of the edges on its
sphere, two of which share the arc of their triangle at most; the near halves of the edge pieces
are collars on them.

## Main definitions

* `Canon.ShadowRow.cornerSphere`: the sphere of a half of a corner.

## Main results

* `Canon.ShadowRow.IsVertexCut.exists_cornerBall`: the half is a ball with this sphere.
-/

open Set Metric Function Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines
  Topology

noncomputable section

namespace Canon.ShadowRow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The sphere of the half of a corner on the side `b`: where it meets the other half, the far
discs of the edges and the tori of the triangles. -/
def cornerSphere (K : SimplicialComplex ℝ E) (X : Set E) (v : E) (A : Bool → Set E) (b : Bool) :
    Set E :=
  cornerPiece K X v ∩ A b ∩
    (A (!b) ∪ ((⋃ e ∈ facesAt K X v 2, levelFibre K X e) ∪ ⋃ t ∈ facesAt K X v 3, levelPiece K X t))

variable {K : SimplicialComplex ℝ E} {X : Set E} {v : E} {A : Bool → Set E} {e e' t : Finset E}
  {x : E}

/-- The near half of the piece of an edge starts in the piece of the vertex. -/
theorem farPlace_eq_zero_iff (hcard : ∀ r ∈ (restrict K X).faces, r.card ≤ 3)
    (he : e ∈ facesAt K X v 2) (hx : x ∈ levelPiece K X e) :
    farPlace K v e x = 0 ↔ x ∈ levelPiece K X {v} := by
  obtain ⟨w, hwv, rfl⟩ := exists_eq_pair he
  have hfar : farPlace K v {v, w} x = 2 * pieceWeight K {v, w} x w := by
    simp [farPlace, hwv.symm]
  rw [hfar, mul_eq_zero, or_iff_right two_ne_zero,
    pieceWeight_eq_zero_iff hcard he.1.2 ⟨v, he.2.1⟩ hx]
  refine ⟨fun h => ⟨hx.1, fun u hu => hx.2.1 u ?_, fun u huX hu => ?_⟩, fun h =>
    (h.2.2 w (he.1.2 (by simp)) (by simpa using hwv)).antisymm (hx.2.1 w (by simp))⟩
  · rw [Finset.mem_singleton.1 hu]
    exact he.2.1
  · by_cases huw : u = w
    · rw [huw, h]
    · exact hx.2.2 u huX (by simp_all)

/-- The near halves of the pieces of two edges meet only where they start. -/
theorem farPlace_eq_zero_of_ne (hcard : ∀ r ∈ (restrict K X).faces, r.card ≤ 3)
    (he : e ∈ facesAt K X v 2) (he' : e' ∈ facesAt K X v 2) (hne : e ≠ e')
    (hx : x ∈ levelPiece K X e) (hx' : x ∈ levelPiece K X e') : farPlace K v e x = 0 := by
  obtain ⟨w, hwv, rfl⟩ := exists_eq_pair he
  obtain ⟨w', hwv', rfl⟩ := exists_eq_pair he'
  refine (farPlace_eq_zero_iff hcard he hx).2
    ⟨hx.1, fun u hu => hx.2.1 u (by simp_all), fun u huX hu => ?_⟩
  by_cases huw : u = w
  · refine hx'.2.2 u huX ?_
    simp_all
    rintro rfl
    exact hne rfl
  · exact hx.2.2 u huX (by simp_all)

omit [DecidableEq E] in
theorem fibrePoint_self {s : Finset E} (hx : x ∈ levelFibre K X s) : fibrePoint K s x = x := by
  rw [fibrePoint, Finset.sum_eq_zero, add_zero]
  intro u hu
  rw [meanWeight, Finset.sum_congr rfl fun w hw => hx.2 w hw u hu, Finset.sum_const, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨u, hu⟩).ne'), sub_self, zero_smul]

/-- The far disc of an edge is at the far place. -/
theorem farPlace_of_mem_levelFibre (hcard : ∀ r ∈ (restrict K X).faces, r.card ≤ 3)
    (he : e ∈ facesAt K X v 2) (hx : x ∈ levelFibre K X e) : farPlace K v e x = 1 := by
  obtain ⟨w, hwv, rfl⟩ := exists_eq_pair he
  have h1 := sum_pieceWeight hcard he.1.2 ⟨v, he.2.1⟩ hx.1
  have h2 : pieceWeight K {v, w} x v = pieceWeight K {v, w} x w := by
    rw [pieceWeight, pieceWeight, hx.2 v (by simp) w (by simp)]
  rw [Finset.sum_pair hwv.symm, h2] at h1
  have hfar : farPlace K v {v, w} x = 2 * pieceWeight K {v, w} x w := by
    simp [farPlace, hwv.symm]
  linarith

namespace IsVertexCut

variable (h : IsVertexCut K X v A)
include h

/-- The other faces whose pieces meet the piece of the vertex are its edges and triangles. -/
theorem mem_of_other_piece {t : Finset E} (ht : t ∈ (restrict K X).faces) (hne : t ≠ {v})
    (hx : x ∈ levelPiece K X {v}) (hxt : x ∈ levelPiece K X t) :
    t ∈ facesAt K X v 2 ∨ t ∈ facesAt K X v 3 := by
  have hvt : v ∈ t := mem_of_lt_bary hxt h.vertex_mem
    (lt_bary_of_mem_levelFibre h.card_le h.mem.2 (levelFibre_singleton (K := K) ▸ hx)
      (Finset.mem_singleton_self v))
  have h1 : t.card ≠ 1 := fun h1 => hne (by
    obtain ⟨u, rfl⟩ := Finset.card_eq_one.1 h1
    rw [Finset.mem_singleton.1 hvt])
  have h0 := Finset.card_pos.2 ⟨v, hvt⟩
  have h3 := h.card_le t ht
  rcases (show t.card = 2 ∨ t.card = 3 by omega) with hc | hc
  exacts [.inl ⟨ht, hvt, hc⟩, .inr ⟨ht, hvt, hc⟩]

/-- Two edge pieces meet in the piece of the triangle of the two edges. -/
theorem union_mem_facesAt (he : e ∈ facesAt K X v 2) (he' : e' ∈ facesAt K X v 2) (hne : e ≠ e')
    (hx : x ∈ levelPiece K X e) (hx' : x ∈ levelPiece K X e') :
    e ∪ e' ∈ facesAt K X v 3 ∧ x ∈ levelPiece K X (e ∪ e') := by
  have hu := union_mem_restrict he.1 he'.1.2 hx hx'
  have h3 := h.card_le _ hu
  have hlt : e.card < (e ∪ e').card := Finset.card_lt_card
    (Finset.subset_union_left.ssubset_of_ne fun h' => hne
      (Finset.eq_of_subset_of_card_le (h'.symm ▸ Finset.subset_union_right)
        (by rw [he.2.2, he'.2.2])).symm)
  rw [he.2.2] at hlt
  refine ⟨⟨hu, Finset.mem_union_left _ he.2.1, by omega⟩, hx.1, fun u hu' => ?_, fun u huX hu' => ?_⟩
  · exact (Finset.mem_union.1 hu').elim (hx.2.1 u) (hx'.2.1 u)
  · exact hx.2.2 u huX fun h' => hu' (Finset.mem_union_left _ h')

variable [FiniteDimensional ℝ E]

/-- **Half a corner is a ball.** -/
theorem exists_cornerBall (b : Bool) :
    ∃ ψ : E3 → E, ContinuousOn ψ (closedBall 0 1) ∧
      BijOn ψ (closedBall 0 1) (cornerPiece K X v ∩ A b) ∧
      ψ '' sphere 0 1 = cornerSphere K X v A b := by
  classical
  obtain ⟨φ, hφc, hφ, hφs⟩ := h.exists_ballMap b
  have : Finite (facesAt K X v 2) := (h.finite_facesAt 2).to_subtype
  choose d hdc hd hds using fun e : facesAt K X v 2 => h.exists_discMap e.2 b
  let S : Finset E → Set E := fun e => cornerPiece K X v ∩ levelPiece K X e
  let g : Finset E → E → E × ℝ := fun e x => (fibrePoint K e x, farPlace K v e x)
  have hgb : ∀ e : facesAt K X v 2, BijOn (g e) (S e) (levelFibre K X e ×ˢ Icc (0 : ℝ) 1) :=
    fun e => bijOn_farPlace h.card_le e.2
  have hgc : ∀ e : facesAt K X v 2, ContinuousOn (g e) (S e) := fun e =>
    ((continuousOn_fibrePoint h.finite e).mono fun x hx => hx.2.1.1).prodMk
      ((continuousOn_const.mul (continuousOn_finsetSum _ fun u _ =>
        continuousOn_pieceWeight h.finite e.2.1.2 ⟨v, e.2.2.1⟩ h.card_le u)).mono inter_subset_right)
  have hSc : ∀ e, IsCompact (S e) := fun e =>
    h.isCompact_cornerPiece.inter_right (isCompact_levelPiece h.finite e).isClosed
  let c : facesAt K X v 2 → ℂ × ℝ → E := fun e p => invFunOn (g e) (S e) (d e p.1, p.2)
  have hdom : ∀ e : facesAt K X v 2, ∀ p ∈ collarDomain,
      (d e p.1, p.2) ∈ levelFibre K X e ×ˢ Icc (0 : ℝ) 1 := fun e p hp =>
    ⟨((hd e).mapsTo hp.1).1, hp.2⟩
  have hcS : ∀ e : facesAt K X v 2, ∀ p ∈ collarDomain, c e p ∈ S e := fun e p hp =>
    invFunOn_mem ((hgb e).surjOn (hdom e p hp))
  have hcg : ∀ e : facesAt K X v 2, ∀ p ∈ collarDomain, fibrePoint K e (c e p) = d e p.1 ∧
      farPlace K v e (c e p) = p.2 := fun e p hp =>
    Prod.mk.inj (invFunOn_eq ((hgb e).surjOn (hdom e p hp)))
  have hcA : ∀ e : facesAt K X v 2, ∀ p ∈ collarDomain, c e p ∈ A b := fun e p hp => by
    rw [← h.fibrePoint_iff b e e.2.1 e.2.2.1 _ (hcS e p hp).2, (hcg e p hp).1]
    exact ((hd e).mapsTo hp.1).2
  have hcc : ∀ e : facesAt K X v 2, ContinuousOn (c e) collarDomain := fun e =>
    ((Canon.continuousOn_invFunOn (hSc e) (hgc e) (hgb e).injOn).mono
      (hgb e).image_eq.superset).comp
      (((hdc e).comp continuous_fst.continuousOn fun p hp => hp.1).prodMk
        continuous_snd.continuousOn) fun p hp => hdom e p hp
  have hci : ∀ e : facesAt K X v 2, InjOn (c e) collarDomain := fun e p hp q hq he =>
    Prod.ext ((hd e).injOn hp.1 hq.1 (by rw [← (hcg e p hp).1, he, (hcg e q hq).1]))
      (by rw [← (hcg e p hp).2, he, (hcg e q hq).2])
  -- a point of a near half is where its coordinates say
  have hrec : ∀ e : facesAt K X v 2, ∀ x ∈ S e, x ∈ A b →
      ∃ p ∈ collarDomain, c e p = x := by
    intro e x hx hxA
    obtain ⟨hz, hu⟩ := (hgb e).mapsTo hx
    obtain ⟨z, hz', hzx⟩ := (hd e).surjOn
      ⟨hz, (h.fibrePoint_iff b e e.2.1 e.2.2.1 x hx.2).2 hxA⟩
    refine ⟨(z, farPlace K v e x), ⟨hz', hu⟩, ?_⟩
    show invFunOn (g e) (S e) (d e z, farPlace K v e x) = x
    rw [hzx]
    exact (hgb e).injOn.leftInvOn_invFunOn hx
  have hbot : ∀ e : facesAt K X v 2, ∀ z ∈ closedBall (0 : ℂ) 1,
      c e (z, 0) ∈ levelPiece K X {v} ∩ A b ∩
        (A (!b) ∪ {x | ∃ t ∈ (restrict K X).faces, t ≠ {v} ∧ x ∈ levelPiece K X t}) := by
    intro e z hz
    have hp : (z, (0 : ℝ)) ∈ collarDomain := ⟨hz, le_rfl, zero_le_one⟩
    refine ⟨⟨(farPlace_eq_zero_iff h.card_le e.2 (hcS e _ hp).2).1 (hcg e _ hp).2, hcA e _ hp⟩,
      .inr ⟨e, e.2.1, fun he => ?_, (hcS e _ hp).2⟩⟩
    have := e.2.2.2
    rw [he, Finset.card_singleton] at this
    omega
  let δ : facesAt K X v 2 → ℂ → TwoSphere := fun e z =>
    if hz : z ∈ closedBall (0 : ℂ) 1 then
      ⟨(hφs.superset (hbot e z hz)).choose, (hφs.superset (hbot e z hz)).choose_spec.1⟩
    else ⟨EuclideanSpace.single 0 1, by simp⟩
  have hδ : ∀ e, ∀ z ∈ closedBall (0 : ℂ) 1, φ (δ e z) = c e (z, 0) := fun e z hz => by
    simp only [δ, dif_pos hz]
    exact (hφs.superset (hbot e z hz)).choose_spec.2
  have hδd : ∀ e, IsDiscMap (δ e) := by
    intro e
    refine ⟨?_, fun z hz w hw he => congrArg Prod.fst (hci e ⟨hz, le_rfl, zero_le_one⟩
      ⟨hw, le_rfl, zero_le_one⟩
      (show c e (z, 0) = c e (w, 0) by rw [← hδ e z hz, ← hδ e w hw, he]))⟩
    rw [Topology.IsEmbedding.subtypeVal.continuousOn_iff]
    refine ((Canon.continuousOn_invFunOn (isCompact_closedBall _ _) hφc hφ.injOn).comp
      ((hcc e).comp (continuous_id.prodMk continuous_const).continuousOn
        fun z hz => ⟨hz, le_rfl, zero_le_one⟩) fun z hz => ?_).congr fun z hz => ?_
    · exact hφ.image_eq.superset (hbot e z hz).1
    · show (δ e z : E3) = invFunOn φ (closedBall 0 1) (c e (z, 0))
      rw [← hδ e z hz, hφ.injOn.leftInvOn_invFunOn (sphere_subset_closedBall (δ e z).2)]
  have hrim : ∀ e : facesAt K X v 2, ∀ z ∈ closedBall (0 : ℂ) 1, z ∈ sphere (0 : ℂ) 1 ↔
      d e z ∈ A (!b) ∪ ⋃ t ∈ facesAt K X v 3, levelPiece K X t := fun e z hz => by
    refine ⟨fun hz' => ((hds e).subset (mem_image_of_mem _ hz')).2, fun hd' => ?_⟩
    obtain ⟨w, hw, hwz⟩ := (hds e).superset ⟨(hd e).mapsTo hz, hd'⟩
    rwa [← (hd e).injOn (sphere_subset_closedBall hw) hz hwz]
  -- the rim of a collar is in the other half or over a triangle
  have hside : ∀ e : facesAt K X v 2, ∀ p ∈ collarDomain,
      c e p ∈ A (!b) ∪ (⋃ t ∈ facesAt K X v 3, levelPiece K X t) ↔ p.1 ∈ sphere (0 : ℂ) 1 := by
    intro e p hp
    rw [hrim e p.1 hp.1, ← (hcg e p hp).1]
    simp only [mem_union, mem_iUnion, exists_prop]
    refine or_congr (h.fibrePoint_iff _ e e.2.1 e.2.2.1 _ (hcS e p hp).2).symm
      ⟨fun ⟨t, ht, hxt⟩ => ⟨t, ht, ?_⟩, fun ⟨t, ht, hxt⟩ => ⟨t, ht, ?_⟩⟩
    · refine (fibrePoint_mem_levelPiece_iff e.2.1.2 ⟨v, e.2.2.1⟩ ?_ (hcS e p hp).2).2 hxt
      obtain ⟨w, hwv, hew⟩ := exists_eq_pair e.2
      have hu := union_mem_restrict e.2.1 ht.1.2 (hcS e p hp).2 hxt
      exact Finset.union_eq_right.1 (Finset.eq_of_subset_of_card_le Finset.subset_union_right
        ((h.card_le _ hu).trans_eq ht.2.2.symm)).symm
    · exact (fibrePoint_mem_levelPiece_iff e.2.1.2 ⟨v, e.2.2.1⟩ (subset_of_mem_levelFibre e.2.1 h.card_le 
        ⟨(fibrePoint_spec e.2.1.2 ⟨v, e.2.2.1⟩ (hcS e p hp).2).1, hxt⟩) (hcS e p hp).2).1 hxt
  have hapart : ∀ e f, e ≠ f → ∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ closedBall (0 : ℂ) 1, δ e z ≠ δ f w := by
    intro e f hef z hz w hw he
    have hp : (z, (0 : ℝ)) ∈ collarDomain := ⟨ball_subset_closedBall hz, le_rfl, zero_le_one⟩
    have hq : (w, (0 : ℝ)) ∈ collarDomain := ⟨hw, le_rfl, zero_le_one⟩
    have heq : c e (z, 0) = c f (w, 0) := by
      rw [← hδ e z hp.1, ← hδ f w hw, he]
    obtain ⟨htf, hxt⟩ := h.union_mem_facesAt e.2 f.2 (fun h' => hef (Subtype.ext h'))
      (hcS e _ hp).2 (heq ▸ (hcS f _ hq).2)
    exact (mem_ball_zero_iff.1 hz).ne (mem_sphere_zero_iff_norm.1 ((hside e _ hp).1
      (.inr (mem_iUnion₂.2 ⟨_, htf, hxt⟩))))
  obtain ⟨ψ, hψc, hψ, hψs⟩ := exists_collaredBall hφc hφ hδd hapart hcc hci
    (fun e z hz => (hδ e z hz).symm)
    (fun e p hp hQ => by
      rw [← (hcg e p hp).2]
      exact (farPlace_eq_zero_iff h.card_le e.2 (hcS e p hp).2).2 hQ.1)
    fun e f hef p hp q hq he => by
      rw [← (hcg e p hp).2]
      exact farPlace_eq_zero_of_ne h.card_le e.2 f.2 (fun h' => hef (Subtype.ext h'))
        (hcS e p hp).2 (he ▸ (hcS f q hq).2)
  refine ⟨ψ, hψc, ?_, hψs.trans (Subset.antisymm ?_ ?_)⟩
  · have hU : levelPiece K X {v} ∩ A b ∪ ⋃ e, c e '' collarDomain = cornerPiece K X v ∩ A b := by
      refine Subset.antisymm (union_subset (inter_subset_inter_left _
        (levelPiece_singleton_subset h.mem)) (iUnion_subset fun e => image_subset_iff.2
          fun p hp => ⟨(hcS e p hp).1, hcA e p hp⟩)) fun x hx => ?_
      rcases hx.1.2 with hxv | ⟨e, he, hxe⟩
      · exact .inl ⟨hxv, hx.2⟩
      · obtain ⟨p, hp, hpx⟩ := hrec ⟨e, he⟩ x ⟨hx.1, hxe⟩ hx.2
        exact .inr (mem_iUnion.2 ⟨⟨e, he⟩, p, hp, hpx⟩)
    exact hU ▸ hψ
  · rintro x (⟨_, ⟨s, hs, rfl⟩, rfl⟩ | hx)
    · obtain ⟨⟨hxv, hxA⟩, hxs⟩ := hφs.subset (mem_image_of_mem φ s.2)
      have hxC := levelPiece_singleton_subset h.mem hxv
      refine ⟨⟨hxC, hxA⟩, hxs.elim .inl fun ⟨t, ht, htne, hxt⟩ => ?_⟩
      rcases h.mem_of_other_piece ht htne hxv hxt with ht | ht
      · obtain ⟨p, hp, hpx⟩ := hrec ⟨t, ht⟩ _ ⟨hxC, hxt⟩ hxA
        have hp0 : p.2 = 0 := by
          rw [← (hcg ⟨t, ht⟩ p hp).2, hpx]
          exact (farPlace_eq_zero_iff h.card_le ht hxt).2 hxv
        obtain ⟨z, u⟩ := p
        subst hp0
        have hsd : δ ⟨t, ht⟩ z = s := Subtype.ext (hφ.injOn
          (sphere_subset_closedBall (δ _ z).2) (sphere_subset_closedBall s.2)
          ((hδ _ z hp.1).trans hpx))
        have hz : z ∈ sphere (0 : ℂ) 1 :=
          mem_sphere_zero_iff_norm.2 ((mem_closedBall_zero_iff.1 hp.1).antisymm
            (not_lt.1 fun hlt => hs (mem_iUnion.2 ⟨_, z, mem_ball_zero_iff.2 hlt, hsd⟩)))
        have hm := (hside ⟨t, ht⟩ _ hp).2 hz
        rw [hpx] at hm
        exact hm.imp id .inr
      · exact .inr (.inr (mem_iUnion₂.2 ⟨t, ht, hxt⟩))
    · obtain ⟨e, p, hp, rfl⟩ := mem_iUnion.1 hx
      have hp' : p ∈ collarDomain := hp.elim (fun h => ⟨sphere_subset_closedBall h.1, h.2⟩)
        fun h => ⟨h.1, by rw [h.2]; exact ⟨zero_le_one, le_rfl⟩⟩
      refine ⟨⟨(hcS e p hp').1, hcA e p hp'⟩, ?_⟩
      rcases hp with hp | hp
      · exact ((hside e p hp').2 hp.1).imp id .inr
      · refine .inr (.inl (mem_iUnion₂.2 ⟨e, e.2, ?_⟩))
        obtain ⟨hf, -⟩ := fibrePoint_spec e.2.1.2 ⟨v, e.2.2.1⟩ (hcS e p hp').2
        have hfC : fibrePoint K e (c e p) ∈ S e :=
          ⟨levelFibre_subset_cornerPiece e.2 hf, hf.1⟩
        rwa [(hgb e).injOn (hcS e p hp') hfC (Prod.ext (fibrePoint_self hf).symm ?_)]
        show farPlace K v e (c e p) = farPlace K v e (fibrePoint K e (c e p))
        rw [(hcg e p hp').2, show p.2 = 1 from hp.2, farPlace_of_mem_levelFibre h.card_le e.2 hf]
  · rintro x ⟨⟨hxC, hxA⟩, hx⟩
    rcases hxC.2 with hxv | ⟨e, he, hxe⟩
    · obtain ⟨y, hy, rfl⟩ := hφ.surjOn ⟨hxv, hxA⟩
      have hys : y ∈ sphere (0 : E3) 1 := by
        obtain ⟨z, hz, hzy⟩ := hφs.superset (show φ y ∈ _ from ⟨⟨hxv, hxA⟩, hx.imp id fun hx => by
          rcases hx with hx | hx
          · obtain ⟨e, he, hxe⟩ := mem_iUnion₂.1 hx
            exact ⟨e, he.1, fun h' => by simpa [h'] using he.2.2, hxe.1⟩
          · obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 hx
            exact ⟨t, ht.1, fun h' => by simpa [h'] using ht.2.2, hxt⟩⟩)
        rwa [← hφ.injOn (sphere_subset_closedBall hz) hy hzy]
      refine .inl ⟨y, ⟨⟨y, hys⟩, fun hm => ?_, rfl⟩, rfl⟩
      obtain ⟨e, z, hz, he⟩ := mem_iUnion.1 hm
      have hp : (z, (0 : ℝ)) ∈ collarDomain := ⟨ball_subset_closedBall hz, le_rfl, zero_le_one⟩
      have hce : c e (z, 0) = φ y := by rw [← hδ e z hp.1, he]
      have hin : c e (z, 0) ∈ A (!b) ∪ ⋃ t ∈ facesAt K X v 3, levelPiece K X t := by
        rw [hce]
        refine hx.imp id fun hx => hx.resolve_left fun hx' => ?_
        obtain ⟨f, hf, hxf⟩ := mem_iUnion₂.1 hx'
        have := Finset.card_le_card (subset_of_mem_levelFibre hf.1 h.card_le ⟨hxf, hxv⟩)
        rw [hf.2.2, Finset.card_singleton] at this
        omega
      exact (mem_ball_zero_iff.1 hz).ne (mem_sphere_zero_iff_norm.1 ((hside e _ hp).1 hin))
    · obtain ⟨p, hp, rfl⟩ := hrec ⟨e, he⟩ x ⟨hxC, hxe⟩ hxA
      refine .inr (mem_iUnion.2 ⟨⟨e, he⟩, p, ?_, rfl⟩)
      rcases hx with hx | hx | hx
      · exact .inl ⟨(hside _ p hp).1 (.inl hx), hp.2⟩
      · obtain ⟨f, hf, hxf⟩ := mem_iUnion₂.1 hx
        have hef : (⟨e, he⟩ : facesAt K X v 2) = ⟨f, hf⟩ := Subtype.ext
          (Finset.eq_of_subset_of_card_le (subset_of_mem_levelFibre hf.1 h.card_le ⟨hxf, hxe⟩)
            (by rw [he.2.2, hf.2.2])).symm
        refine .inr ⟨hp.1, show p.2 = 1 from ?_⟩
        rw [← (hcg ⟨e, he⟩ p hp).2, farPlace_of_mem_levelFibre h.card_le he (by cases hef; exact hxf)]
      · exact .inl ⟨(hside _ p hp).1 (.inr hx), hp.2⟩

end IsVertexCut

end Canon.ShadowRow

end
