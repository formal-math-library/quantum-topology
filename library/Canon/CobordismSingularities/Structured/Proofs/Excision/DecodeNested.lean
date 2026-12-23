import Canon.CobordismSingularities.Structured.Proofs.Excision.DecodeCollar

/-!
# Decoded identifications of walls at corners

Where the stratum `i' + 1` of a configuration is the product with the cones on the links of the
stratum `i + 1`, the walls over its points are those that the links give, and near the corners of
the links the walls move with the radial coordinate.  So the identifications of the walls read from
the walls agree with those inside the links.

## Main results

* `CobordismSingularities.Structured.Excision.IsWallData.mem_nested`: agreement at a corner.
-/

open Set Bundle HigherBord Canon Canon.Bordism
open scoped Topology

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {n k l : ℕ} {X : StructuredShape n k} {i : Fin k} {i' : Fin (i : ℕ)}
  {j : Fin ((i' : ℕ) + 1)}

/-- The components of a vector of a bundle in an orthonormal frame are unique. -/
theorem ofLp_eq_of_sum_eq {j : Fin (k + 1)}
    (f : OrthonormalFrameB (n - (j : ℕ)) (X.bundle j).Fiber)
    (v : EuclideanSpace ℝ (Fin (n - (j : ℕ)))) (b : Fin (n - (j : ℕ)) → ℝ)
    (h : (⟨f.proj, f.basis.repr.symm v⟩ : (X.bundle j).Total) =
      ⟨f.proj, ∑ q, b q • f.basis q⟩) : v.ofLp = b := by
  rw [TotalSpace.mk_inj, ← f.basis.sum_repr_symm] at h
  funext q
  have h0 : ∑ q, (v.ofLp q - b q) • f.basis q = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 h
  exact sub_eq_zero.1
    (Fintype.linearIndependent_iff.1 f.basis.orthonormal.linearIndependent _ h0 q)

variable {G : Set (X.Graph i.succ l)}
  {G' : Set (X.Graph (i'.castLE i.isLt.le).succ l)}
  {R : TotalInf n l → StratumRep (ofShape X) i.succ → Prop}
  {R' : TotalInf n l → StratumRep (ofShape X) (i'.castLE i.isLt.le).succ → Prop}

/-- **Agreement at a corner.**  If the values over the point of the wall of codimension `i' + 1`
above a point of the link, moved by the radial coordinate, are those of the cone, then the
identification of the wall agrees there with the one inside the link. -/
theorem IsWallData.mem_nested
    (hij : IsWallData X i (j.castLE (Nat.succ_le_succ i'.isLt.le)) G R)
    (hii' : IsWallData X i i'.succ G R) (hi'j : IsWallData X (i'.castLE i.isLt.le) j G' R')
    (hin : (i : ℕ) < n) (hread : IsLinkRead X i i'.succ)
    (hrad : ∀ s r, R s r → ∀ j' e pt V (a : Fin n → ℝ), (∀ d : Fin n, (d : ℕ) ≠ i → a d = 0) →
      ((e, (0, a)), (pt, V)) ∈ r.walls j' → V = 0)
    (hbox : ∀ (f : (ofShape X).Frame i.succ) e r'',
      (e, r'') ∈ (ofShape X).link i f (j.castLE (Nat.succ_le_succ i'.isLt.le)) →
        ∀ a : Fin n → ℝ, (∀ d : Fin n, (d : ℕ) < i → a d = 0) →
          ((0, a) : Ambient n) ∈ Submodule.span ℝ (range r''.vec))
    (hlw : ∀ w ∈ X.linkWall i i' j, ∀ w' ∈ X.linkWall i i' j, w.1 = w'.1 → w.2 = w'.2)
    (hlw₀ : ∀ w ∈ X.linkWall i i' j, w.2.1 (radialCoord i i') = 0)
    {zS : X.Graph i.succ l} (hS : zS ∈ G)
    {eS : (PointVector × (ℝ × (X.bundle i.succ).Total)) ×
      (X.bundle (i'.succ.castLE (Nat.succ_le_succ i.isLt.le))).Total}
    (heS : eS ∈ X.link i i'.succ) {y e' p p' : PointVector} {a a' b b' c : ℝ}
    (hb : eS.1.2 = (b, zS.2))
    (hcol : ∀ r rL pt r', R zS.1.1 r →
      (eS.1.1.1, rL) ∈ (ofShape X).link i r.frame i'.succ →
      IsOver (r.addRadial k) eS.1.1.1 rL pt r' →
      R' (pt + (Pi.single (radialCoord k i) a + zS.1.1.1), zS.1.1.2) r')
    (hc : ∀ r, R zS.1.1 r → IsTranslated i i' c r) (ha' : 0 ≤ a') (hac : a' < c)
    (hy : ((zS.1, eS.1.1), y) ∈ decodeWall X i i'.succ R)
    (hp : ((((Pi.single (radialCoord k i) a + y.1, zS.1.1.2),
      (Pi.single (radialCoord k i) b + y.2, zS.1.2.2)), e'), p) ∈
        decodeWall X (i'.castLE i.isLt.le) j R')
    (hp' : (((zS.2.proj, eS.1.1), e'), p') ∈ X.linkWall i i' j) :
    ((zS.1, (Pi.single (radialCoord i i') a' + p'.1, Pi.single (radialCoord i i') b' + p'.2)),
      (Pi.single (radialCoord k i') a' + p.1 - Pi.single (radialCoord k i) a,
        Pi.single (radialCoord k i') b' + p.2 - Pi.single (radialCoord k i) b)) ∈
      decodeWall X i (j.castLE (Nat.succ_le_succ i'.isLt.le)) R := by
  obtain ⟨r, hr, bS, hvS, hvalS⟩ := (hii'.graph zS).1 hS
  obtain ⟨b₁, hb₁, pt₀, V₀, hw₀, hye⟩ :=
    (hii'.mem_decodeWall_iff (w := ((zS.1, eS.1.1), y)) hr).1 hy
  dsimp only at hb₁ hw₀ hye
  obtain rfl := hii'.injective_frameComb hr (hvS.symm.trans hb₁.symm)
  have hproj : eS.1.2.2.proj = (labelOf X r).proj := by rw [hb, hvalS]
  obtain ⟨rL, hrL, cc, v, hU₁, hU₂, hvE, -⟩ := hread (labelOf X r) eS heS hproj
  obtain rfl : v.ofLp = bS := ofLp_eq_of_sum_eq (labelOf X r) v bS (by rw [← hvE, hb, hvalS])
  have hwalls := hii'.walls _ _ hr
  have hW : IsWalls i (r.addRadial k) := hwalls.congr rfl rfl
  have hoff : ((eS.1.1.1, 0), (pt₀, 0)) ∈ r.walls (i'.succ : ℕ) := by
    simpa using hwalls.smul_mem _ _ _ pt₀ V₀ 0 hw₀
  obtain ⟨r', hover⟩ := hwalls.exists_isOver hrL hoff
  have hR' := hcol r rL pt₀ r' hr hrL hover
  obtain ⟨V₁, hV₁, hsum⟩ := hW.exists_sum hoff Finset.univ cc
    (U := fun q : Fin (n - ((i' : ℕ) + 1)) ↦ rL.vec (q.castLE (Nat.sub_le _ _)))
    (E := fun q : Fin (n - ((i' : ℕ) + 1)) ↦ r'.vec (q.castLE (Nat.sub_le _ _)))
    fun q _ ↦ hover.vec _
  obtain ⟨-, rfl⟩ := hwalls.eq_of_eq_off_radial (hrad _ _ hr _) hV₁ hw₀ hU₁ fun d hd ↦
    (congrFun hU₂ d).trans (linkDirection_eq_highBox eS.1.2.1 v hd)
  -- the vector over the point of the wall of codimension `i' + 1`
  have hb₀ : eS.1.2.1 = b := congrArg Prod.fst hb
  have hvec : frameComb ((i' : ℕ) + 1) r'.vec cc =
      ((Pi.single (radialCoord k i) b + y.2, zS.1.2.2) : Ambient n) := by
    have hz : frameComb ((i' : ℕ) + 1) r'.vec cc = ((V₁, 0) : Ambient n) +
        boxComb (i.succ : ℕ) (withRadial k (i.succ : ℕ) r.vec)
          (linkDirection n i eS.1.2.1 v) := by
      rw [← hU₂]
      exact hsum
    rw [hz]
    erw [boxComb_withRadial_linkDirection hin]
    rw [hye, hb₀]
    have hvS' : zS.1.2 = frameComb ((i : ℕ) + 1) r.vec v.ofLp := hvS
    refine Prod.ext ?_ ?_
    · show V₁ + (Pi.single (radialCoord k i) b + (frameComb ((i : ℕ) + 1) r.vec v.ofLp).1) =
        Pi.single (radialCoord k i) b + (zS.1.2.1 + V₁)
      rw [← hvS']
      abel
    · show 0 + (0 + (frameComb ((i : ℕ) + 1) r.vec v.ofLp).2) = zS.1.2.2
      rw [← hvS', zero_add, zero_add]
  have hpoint : ((pt₀ + (Pi.single (radialCoord k i) a + zS.1.1.1), zS.1.1.2) : TotalInf n l) =
      (Pi.single (radialCoord k i) a + y.1, zS.1.1.2) := by
    rw [hye]
    exact Prod.ext ((add_left_comm _ _ _).trans (congrArg _ (add_comm _ _))) rfl
  rw [hpoint] at hR'
  obtain ⟨b₂, hb₂, pp, Vp, hwp, hpe⟩ := (hi'j.mem_decodeWall_iff
    (w := ((((Pi.single (radialCoord k i) a + y.1, zS.1.1.2),
      (Pi.single (radialCoord k i) b + y.2, zS.1.2.2)), e'), p)) hR').1 hp
  dsimp only at hb₂ hwp hpe
  obtain rfl := hi'j.injective_frameComb hR' (hb₂.trans hvec.symm)
  -- the walls there are those that the link gives
  rw [hover.walls] at hwp
  obtain ⟨q₂, u₂, pt', V', pt₁, W₁, hrwalls, hh₀, hh₁, hdiff⟩ := hwp
  have hcomb : boxComb ((i' : ℕ) + 1) rL.vec (highBox ((i' : ℕ) + 1) b₂) =
      frameComb ((i' : ℕ) + 1) rL.vec b₂ := boxComb_highBox _ _
  obtain ⟨hpt', hV'⟩ : pt' = pt₀ ∧ V' = V₁ := by
    have h' : ((eS.1.1.1, boxComb ((i' : ℕ) + 1) rL.vec (highBox ((i' : ℕ) + 1) b₂)), (pt', V')) ∈
        r.walls (i'.succ : ℕ) := hh₀
    rw [hcomb] at h'
    exact hwalls.eq_of_eq_off_radial (hrad _ _ hr _) h' hw₀ hU₁ fun d hd ↦
      (congrFun hU₂ d).trans (linkDirection_eq_highBox eS.1.2.1 v hd)
  subst pt' V'
  have hh₁' : ((eS.1.1.1 + q₂, (u₂, 0) + frameComb ((i' : ℕ) + 1) rL.vec b₂), (pt₁, W₁)) ∈
      r.walls (j : ℕ) := by
    rw [← hcomb]
    exact hh₁
  obtain ⟨-, i₂, j₂, hi₂, hj₂, hlink⟩ := (hrL.2.1 ▸ hrwalls :
    ((e'.1, (e'.2, highBox ((i' : ℕ) + 1) b₂)), (q₂, u₂)) ∈
      fibreWalls X i (labelOf X r).proj eS.1.1.1 (i'.succ : ℕ) rL.vec j)
  obtain rfl : i₂ = i' := Fin.ext (Nat.succ.inj hi₂)
  obtain rfl : j₂ = j := Fin.ext hj₂
  have hU₁' : (frameComb ((i₂ : ℕ) + 1) rL.vec b₂).1 = eS.1.1.2 := hU₁
  have hpeq : p' = (eS.1.1.1 + q₂, eS.1.1.2 + u₂) := by
    have hl : (((( (labelOf X r).proj, (eS.1.1.1,
        (boxComb ((i₂ : ℕ) + 1) rL.vec (highBox ((i₂ : ℕ) + 1) b₂)).1)), (e'.1, e'.2)),
        (eS.1.1.1 + q₂,
          (boxComb ((i₂ : ℕ) + 1) rL.vec (highBox ((i₂ : ℕ) + 1) b₂)).1 + u₂))) ∈
        X.linkWall i i₂ j₂ := hlink
    rw [hcomb, hU₁'] at hl
    refine hlw _ hp' _ hl ?_
    rw [show zS.2.proj = (labelOf X r).proj from congrArg TotalSpace.proj hvalS]
  -- the translation along the radial coordinate
  have htr := hc r hr (j₂ : ℕ) (Nat.lt_succ_iff.1 j₂.isLt) _ _ _ _ hh₁'
    (by
      have h0 := hlw₀ _ hp'
      rw [hpeq] at h0
      exact h0) a' b' ha' hac
  let E : ℕ → ℝ := Pi.single (radialCoord i i₂) a' + (eS.1.1.1 + q₂)
  let P : ℕ → ℝ := Pi.single (radialCoord k i₂) a' + pt₁
  let Q : ℕ → ℝ := Pi.single (radialCoord k i₂) b' + W₁
  let U : Ambient n := (Pi.single (radialCoord i i₂) b', 0) +
    ((u₂, 0) + frameComb ((i₂ : ℕ) + 1) rL.vec b₂)
  let U' : Ambient n := (Pi.single (radialCoord i i₂) b' + p'.2, highBox ((i : ℕ) + 1) v.ofLp)
  have h1 : U'.1 = U.1 := by
    show Pi.single (radialCoord i i₂) b' + p'.2 =
      Pi.single (radialCoord i i₂) b' + (u₂ + (frameComb ((i₂ : ℕ) + 1) rL.vec b₂).1)
    rw [hpeq, hU₁', add_comm u₂]
  have h2 : ∀ d : Fin n, (d : ℕ) ≠ i → U'.2 d = U.2 d := fun d hd ↦ by
    show _ = (0 + (0 + (frameComb ((i₂ : ℕ) + 1) rL.vec b₂).2)) d
    rw [zero_add, zero_add]
    exact ((congrFun hU₂ d).trans (linkDirection_eq_highBox eS.1.2.1 v hd)).symm
  obtain ⟨r'', hr'', hspan⟩ := (hwalls.domain (j₂.castLE (Nat.succ_le_succ i₂.isLt.le))
    E U).1 ⟨(P, Q), htr⟩
  have hspan' : U' ∈ Submodule.span ℝ (range r''.vec) := by
    have hU' : U' = U + (0, U'.2 - U.2) :=
      Prod.ext (by simp [h1]) (by simp)
    rw [hU']
    refine add_mem hspan (hbox _ _ r'' hr'' _ fun d hd ↦ ?_)
    show U'.2 d - U.2 d = 0
    rw [h2 d (ne_of_lt hd), sub_self]
  obtain ⟨o, ho⟩ := (hwalls.domain (j₂.castLE (Nat.succ_le_succ i₂.isLt.le))
    E U').2 ⟨r'', hr'', hspan'⟩
  obtain ⟨ho₁, ho₂⟩ := hwalls.eq_of_eq_off_radial (pt := o.1) (V := o.2)
    (pt' := P) (V' := Q) (hrad _ _ hr _) ho htr h1 h2
  refine ⟨r, hr, v.ofLp, hvS.symm, o.1, o.2, ?_, ?_⟩
  · have hpt : p'.1 = eS.1.1.1 + q₂ := congrArg Prod.fst hpeq
    show ((Pi.single (radialCoord i i₂) a' + p'.1, U'), o) ∈ _
    rw [hpt]
    exact ho
  · have hd₁ : pp = pt₁ - pt₀ := congrArg Prod.fst hdiff
    have hd₂ : Vp = W₁ - V₁ := congrArg Prod.snd hdiff
    rw [ho₁, ho₂]
    dsimp only
    rw [hpe, hye, hd₁, hd₂]
    refine Prod.ext ?_ ?_ <;> simp only [P, Q] <;> abel

end CobordismSingularities.Structured.Excision
