import Canon.CobordismSingularities.Structured.Proofs.Excision.DecodeWalls

/-!
# The collars of decoded graphs

Where the strata of a configuration are the products with the cones on the links, the graphs of the
combinations of the vectors of their representatives are the cone graphs along the identification
of the wall read from the walls: a point of the cone is a point of the wall moved in the radial
direction, a vector likewise, and the value is that of the link.

## Main results

* `CobordismSingularities.Structured.Excision.boxComb_withRadial_linkDirection`: combinations of
  the box vectors at a direction of the link.
* `CobordismSingularities.Structured.Excision.IsWalls.exists_isOver`: values over offsets exist.
* `CobordismSingularities.Structured.Excision.IsWallData.mem_coneGraph_iff`: over a point where
  the values are those of the cone, the graph is the cone graph.
-/

open Set Bundle HigherBord Canon Canon.Bordism
open scoped Topology

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {n k l : ℕ}

/-- A direction of a link is, off its radial component, the components of the frame. -/
theorem linkDirection_eq_highBox {i : ℕ} (b : ℝ) (v : EuclideanSpace ℝ (Fin (n - (i + 1))))
    {d : Fin n} (hd : (d : ℕ) ≠ i) : linkDirection n i b v d = highBox (i + 1) v.ofLp d := by
  unfold linkDirection highBox
  by_cases h : i < (d : ℕ)
  · rw [dif_pos h, dif_pos (Nat.succ_le_of_lt h)]
  · rw [dif_neg h, dif_neg (show ¬ i + 1 ≤ (d : ℕ) by omega), if_neg hd]

/-- **Combinations of box vectors at a direction of the link**: the radial component along the
radial unit vector and the combination of the frame. -/
theorem boxComb_withRadial_linkDirection {i : ℕ} (hi : i < n) (vec : Fin n → Ambient n) (b : ℝ)
    (v : EuclideanSpace ℝ (Fin (n - (i + 1)))) :
    boxComb (i + 1) (withRadial k (i + 1) vec) (linkDirection n i b v) =
      ((Pi.single (radialCoord k i) b, 0) : Ambient n) + frameComb (i + 1) vec v.ofLp := by
  have hsum : linkDirection n i b v =
      Pi.single (⟨i, hi⟩ : Fin n) b + highBox (i + 1) v.ofLp := by
    funext d
    by_cases hd : (d : ℕ) = i
    · obtain rfl : d = ⟨i, hi⟩ := Fin.ext hd
      simp [linkDirection, highBox]
    · rw [linkDirection_eq_highBox b v hd, Pi.add_apply,
        Pi.single_eq_of_ne (fun h ↦ hd (congrArg Fin.val h)), zero_add]
  have hframe : frameComb (i + 1) (withRadial k (i + 1) vec) v.ofLp =
      frameComb (i + 1) vec v.ofLp := by
    show ∑ q : Fin (n - (i + 1)), v.ofLp q • withRadial k (i + 1) vec (q.castLE (Nat.sub_le _ _)) =
      ∑ q : Fin (n - (i + 1)), v.ofLp q • vec (q.castLE (Nat.sub_le _ _))
    refine Finset.sum_congr rfl fun q _ ↦ congrArg (v.ofLp q • ·) ?_
    exact if_neg (show ((q.castLE (Nat.sub_le _ _)) : ℕ) ≠ n - (i + 1) from q.isLt.ne)
  show boxCombₗ (i + 1) (withRadial k (i + 1) vec) _ = _
  rw [hsum, map_add]
  refine congrArg₂ (· + ·) ?_ ((boxComb_highBox _ _).trans hframe)
  show boxComb (i + 1) (withRadial k (i + 1) vec) (Pi.single ⟨i, hi⟩ b) = _
  rw [boxComb, Finset.sum_eq_single (⟨i, hi⟩ : Fin n)]
  · have hbox : boxFrame (i + 1) (withRadial k (i + 1) vec) ⟨i, hi⟩ =
        ((Pi.single (radialCoord k i) 1, 0) : Ambient n) := by
      unfold boxFrame
      rw [if_neg (by simp), dif_pos rfl]
      exact if_pos rfl
    rw [Pi.single_eq_same, hbox, Prod.smul_mk, smul_zero, ← Pi.single_smul, smul_eq_mul, mul_one]
  · intro d _ hd
    rw [Pi.single_eq_of_ne hd, zero_smul]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

variable {X' : ConfigShape n k} {i : Fin k}

/-- Walls zero on the radial vector do not see radial components. -/
theorem IsWalls.eq_of_eq_off_radial {β : StratumRep X' i.succ} (hβ : IsWalls i β) {j : ℕ}
    (hrad : ∀ e pt V (a : Fin n → ℝ), (∀ d : Fin n, (d : ℕ) ≠ i → a d = 0) →
      ((e, (0, a)), (pt, V)) ∈ β.walls j → V = 0)
    {e pt pt' V V' : ℕ → ℝ} {U U' : Ambient n} (h : ((e, U), (pt, V)) ∈ β.walls j)
    (h' : ((e, U'), (pt', V')) ∈ β.walls j) (h1 : U.1 = U'.1)
    (h2 : ∀ d : Fin n, (d : ℕ) ≠ i → U.2 d = U'.2 d) : pt = pt' ∧ V = V' := by
  obtain rfl := hβ.point_eq j e U U' pt pt' V V' h h'
  refine ⟨rfl, ?_⟩
  have hneg := hβ.smul_mem j e U' pt V' (-1) h'
  have hadd := hβ.add_mem j e U ((-1 : ℝ) • U') pt V ((-1 : ℝ) • V') h hneg
  have hU : U + (-1 : ℝ) • U' = (0, U.2 - U'.2) :=
    Prod.ext (by simp [h1]) (by simp [sub_eq_add_neg])
  rw [hU] at hadd
  have := hrad e pt _ _ (fun d hd ↦ by simp [h2 d hd]) hadd
  simpa [sub_eq_zero, ← sub_eq_add_neg] using this

/-- Over an offset of a point of the link there is a value for each of its representatives. -/
theorem IsWalls.exists_isOver {β : StratumRep X' i.succ} (hβ : IsWalls i β)
    {j : Fin ((i : ℕ) + 1)} {e pt : ℕ → ℝ}
    {rL : Rep (X'.Frame (j.castLE (Nat.succ_le_succ i.isLt.le))) n j}
    (hrL : (e, rL) ∈ X'.link i β.frame j) (hoff : ((e, 0), (pt, 0)) ∈ β.walls j) :
    ∃ r', IsOver (β.addRadial k) e rL pt r' := by
  have hex : ∀ d, ∃ o, ((e, rL.vec d), o) ∈ β.walls j := fun d ↦
    (hβ.domain j _ _).2 ⟨rL, hrL, Submodule.subset_span (mem_range_self d)⟩
  choose o ho using hex
  refine ⟨⟨rL.frame, fun d ↦ ((o d).2, 0) + boxComb (i.succ : ℕ) (β.addRadial k).vec (rL.vec d).2,
    compWalls (β.addRadial k).walls e rL⟩, hoff, rfl, fun d ↦ ⟨(o d).2, ?_, rfl⟩, rfl⟩
  rw [← hβ.point_eq j _ _ _ _ _ _ _ (ho d) hoff]
  exact ho d

variable (X : StructuredShape n k) (i : Fin k) (j : Fin ((i : ℕ) + 1))

/-- A value of the link read by a representative of the point of the link. -/
def IsLinkRead : Prop :=
  ∀ (f : OrthonormalFrameB (n - (i.succ : ℕ)) (X.bundle i.succ).Fiber), ∀ zE ∈ X.link i j,
    zE.1.2.2.proj = f.proj →
      ∃ rL, (zE.1.1.1, rL) ∈ (ofShape X).link i f j ∧ ∃ b v,
        (frameComb (j : ℕ) rL.vec b).1 = zE.1.1.2 ∧
          (frameComb (j : ℕ) rL.vec b).2 = linkDirection n i zE.1.2.1 v ∧
          zE.1.2.2 = ⟨f.proj, f.basis.repr.symm v⟩ ∧
          zE.2 = ⟨(labelOf X rL).proj, ∑ q, b q • (labelOf X rL).basis q⟩

namespace IsWallData

variable {X i j} {G : Set (X.Graph i.succ l)}
  {R : TotalInf n l → StratumRep (ofShape X) i.succ → Prop}

/-- **Over a collar the graph is the cone graph.** -/
theorem mem_coneGraph_iff (h : IsWallData X i j G R) (hin : (i : ℕ) < n)
    (hread : IsLinkRead X i j)
    (hrad : ∀ s r, R s r → ∀ e pt V (a : Fin n → ℝ), (∀ d : Fin n, (d : ℕ) ≠ i → a d = 0) →
      ((e, (0, a)), (pt, V)) ∈ r.walls j → V = 0)
    {Rj : TotalInf n l → StratumRep (ofShape X) (j.castLE (Nat.succ_le_succ i.isLt.le)) → Prop}
    {Gj : Set (X.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) l)}
    (hGj : IsGraphOf X (j.castLE (Nat.succ_le_succ i.isLt.le)) Rj Gj)
    {z : X.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) l}
    (hcol : ∀ r'', Rj z.1.1 r'' ↔ ∃ s r, R s r ∧ ∃ a : ℝ, 0 ≤ a ∧ ∃ e rL,
      (e, rL) ∈ (ofShape X).link i r.frame j ∧ ∃ pt r', IsOver (r.addRadial k) e rL pt r' ∧
        z.1.1 = (pt + (Pi.single (radialCoord k i) a + s.1), s.2) ∧
        mkValue (j.castLE (Nat.succ_le_succ i.isLt.le)) r'' =
          mkValue (j.castLE (Nat.succ_le_succ i.isLt.le)) r') :
    z ∈ Gj ↔ z ∈ X.coneGraph i j G (decodeWall X i j R) := by
  let : MulAction (Matrix.orthogonalGroup (Fin (n - (j : ℕ))) ℝ)
      ((ofShape X).Frame (j.castLE (Nat.succ_le_succ i.isLt.le))) :=
    (ofShape X).action (j.castLE (Nat.succ_le_succ i.isLt.le))
  rw [hGj z]
  constructor
  · rintro ⟨r'', hr'', c, hvec, hval⟩
    obtain ⟨s, r, hr, a, ha, e, rL₀, hrL₀, pt, r', hover₀, hpt, heq⟩ := (hcol r'').1 hr''
    have hW : IsWalls i (r.addRadial k) := (h.walls _ _ hr).congr rfl rfl
    obtain ⟨g, hg⟩ : ∃ g : Matrix.orthogonalGroup (Fin (n - (j : ℕ))) ℝ, g • r' = r'' :=
      mkValue_eq_iff.1 heq
    have hover : IsOver (r.addRadial k) e (g • rL₀) pt r'' := hg ▸ hover₀.smul hW g
    have hrL : (e, g • rL₀) ∈ (ofShape X).link i r.frame j :=
      (ofShape X).smul_mem_link i r.frame j g e rL₀ hrL₀
    obtain ⟨b, v, hv, hlink⟩ := hrL.2.2 c
    obtain ⟨V, hV, hsum⟩ := hW.exists_sum hover.offset Finset.univ c
      (U := fun q : Fin (n - (j : ℕ)) ↦ (g • rL₀).vec (q.castLE (Nat.sub_le _ _)))
      (E := fun q : Fin (n - (j : ℕ)) ↦ r''.vec (q.castLE (Nat.sub_le _ _)))
      fun q _ ↦ hover.vec _
    let u : ℕ → ℝ := (∑ q, c q • (g • rL₀).vec (q.castLE (Nat.sub_le _ _))).1
    obtain ⟨o, ho⟩ := ((h.walls _ _ hr).domain j e (u, highBox (i.succ : ℕ) v.ofLp)).2
      ((h.domain (labelOf X r) e u v.ofLp).2 ⟨_, hlink, rfl, rfl⟩)
    obtain ⟨h₁, h₂⟩ := (h.walls _ _ hr).eq_of_eq_off_radial (hrad _ _ hr) hV ho rfl fun d hd ↦
      (congrFun hv d).trans (linkDirection_eq_highBox b v hd)
    let vS : Ambient n := frameComb (i.succ : ℕ) r.vec v.ofLp
    refine ⟨((s, vS), ⟨(labelOf X r).proj, (labelOf X r).basis.repr.symm v⟩),
      (h.graph _).2 ⟨r, hr, v.ofLp, rfl, ?_⟩, _, hlink, (s.1 + pt, vS.1 + V),
      ⟨r, hr, v.ofLp, rfl, pt, V, ?_, rfl⟩, a, b, ha, rfl, ?_, ?_, ?_⟩
    · exact congrArg (TotalSpace.mk _) ((labelOf X r).basis.sum_repr_symm v).symm
    · rw [h₁, h₂]
      exact ho
    · rw [hpt]
      exact Prod.ext ((add_left_comm _ _ _).trans (congrArg _ (add_comm pt s.1))) rfl
    · have hz : z.1.2 = ((V, 0) : Ambient n) +
          boxComb (i.succ : ℕ) (withRadial k (i.succ : ℕ) r.vec) (linkDirection n i b v) := by
        rw [hvec, ← hv]
        exact hsum
      rw [hz]
      erw [boxComb_withRadial_linkDirection hin]
      refine Prod.ext ?_ ?_
      · show V + (Pi.single (radialCoord k i) b + vS.1) = Pi.single (radialCoord k i) b + (vS.1 + V)
        abel
      · show 0 + (0 + vS.2) = vS.2
        simp
    · rw [hval]
      show (⟨(labelOf X r'').proj, ∑ q, c q • (labelOf X r'').basis q⟩ :
          (X.bundle (j.castLE (Nat.succ_le_succ i.isLt.le))).Total) =
        ⟨(labelOf X (g • rL₀)).proj, ∑ q, c q • (labelOf X (g • rL₀)).basis q⟩
      rw [show labelOf X r'' = labelOf X (g • rL₀) from hover.frame]
  · rintro ⟨zS, hS, zE, hE, p, hp, a, b, ha, hb, hz₁, hz₂, hz₃⟩
    obtain ⟨r, hr, bS, hvS, hvalS⟩ := (h.graph zS).1 hS
    obtain ⟨b', hb', pt, V, hwall, hpe⟩ :=
      (h.mem_decodeWall_iff (w := ((zS.1, zE.1.1), p)) hr).1 hp
    dsimp only at hb' hwall hpe
    obtain rfl := h.injective_frameComb hr (hvS.symm.trans hb'.symm)
    have hproj : zE.1.2.2.proj = (labelOf X r).proj := by rw [hb, hvalS]
    obtain ⟨rL, hrL, c, v, hU₁, hU₂, hvE, hvalE⟩ := hread (labelOf X r) zE hE hproj
    have hW : IsWalls i (r.addRadial k) := (h.walls _ _ hr).congr rfl rfl
    -- the components at the frame are those of the vector of the stratum
    have hbv : v.ofLp = bS := by
      have heq : (⟨(labelOf X r).proj, (labelOf X r).basis.repr.symm v⟩ :
          (X.bundle i.succ).Total) =
            ⟨(labelOf X r).proj, ∑ q, bS q • (labelOf X r).basis q⟩ := by
        rw [← hvE, hb, hvalS]
      rw [TotalSpace.mk_inj, ← (labelOf X r).basis.sum_repr_symm] at heq
      have hli := (labelOf X r).basis.orthonormal.linearIndependent
      funext q
      have h0 : ∑ q, (v.ofLp q - bS q) • (labelOf X r).basis q = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib]
        exact sub_eq_zero.2 heq
      exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hli _ h0 q)
    subst hbv
    have hoff : ((zE.1.1.1, 0), (pt, 0)) ∈ r.walls j := by
      simpa using (h.walls _ _ hr).smul_mem j _ _ pt V 0 hwall
    obtain ⟨r', hover⟩ := (h.walls _ _ hr).exists_isOver hrL hoff
    obtain ⟨V₁, hV₁, hsum⟩ := hW.exists_sum hoff Finset.univ c
      (U := fun q : Fin (n - (j : ℕ)) ↦ rL.vec (q.castLE (Nat.sub_le _ _)))
      (E := fun q : Fin (n - (j : ℕ)) ↦ r'.vec (q.castLE (Nat.sub_le _ _)))
      fun q _ ↦ hover.vec _
    obtain ⟨-, rfl⟩ := (h.walls _ _ hr).eq_of_eq_off_radial (hrad _ _ hr) hV₁ hwall hU₁
      fun d hd ↦ by
        show (frameComb (j : ℕ) rL.vec c).2 d = _
        rw [hU₂]
        exact linkDirection_eq_highBox zE.1.2.1 v hd
    have hpe' : p = (zS.1.1.1 + pt, zS.1.2.1 + V₁) := hpe
    refine ⟨r', (hcol r').2 ⟨zS.1.1, r, hr, a, ha, _, rL, hrL, pt, r', hover, ?_, rfl⟩, c, ?_, ?_⟩
    · rw [hz₁, hpe']
      exact Prod.ext ((congrArg _ (add_comm _ pt)).trans (add_left_comm _ _ _)) rfl
    · have hz : frameComb (j : ℕ) r'.vec c = ((V₁, 0) : Ambient n) +
          boxComb (i.succ : ℕ) (withRadial k (i.succ : ℕ) r.vec)
            (linkDirection n i zE.1.2.1 v) := by
        rw [← hU₂]
        exact hsum
      show z.1.2 = frameComb (j : ℕ) r'.vec c
      rw [hz]
      erw [boxComb_withRadial_linkDirection hin]
      rw [hz₂, hpe', show zE.1.2.1 = b from congrArg Prod.fst hb]
      have hvS' : zS.1.2 = frameComb ((i : ℕ) + 1) r.vec v.ofLp := hvS
      refine Prod.ext ?_ ?_
      · show Pi.single (radialCoord k i) b + (zS.1.2.1 + V₁) =
          V₁ + (Pi.single (radialCoord k i) b + (frameComb ((i : ℕ) + 1) r.vec v.ofLp).1)
        rw [← hvS']
        abel
      · show zS.1.2.2 = 0 + (0 + (frameComb ((i : ℕ) + 1) r.vec v.ofLp).2)
        rw [← hvS', zero_add, zero_add]
    · rw [hz₃, hvalE]
      show _ = (⟨(labelOf X r').proj, ∑ q, c q • (labelOf X r').basis q⟩ :
        (X.bundle (j.castLE (Nat.succ_le_succ i.isLt.le))).Total)
      rw [show labelOf X r' = labelOf X rL from hover.frame]

end IsWallData

end CobordismSingularities.Structured.Excision
