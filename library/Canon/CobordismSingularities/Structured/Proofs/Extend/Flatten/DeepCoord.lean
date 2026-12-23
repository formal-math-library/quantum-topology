import Canon.CobordismSingularities.Structured.Proofs.Excision.BundleFrames
import Canon.CobordismSingularities.Structured.Proofs.Extend.Flatten.CornerCoord
import Canon.CobordismSingularities.Structured.Proofs.Extend.Flatten.Correction
import Canon.CobordismSingularities.Structured.Proofs.Extend.Flatten.Defs

/-!
# The identification of a deeper wall after a step of flattening

The new identification of the wall of codimension `i + 1`, `i > i₀`, is that at the pushed
vector of the link with the coordinate and component of codimension `i₀ + 1` pushed back.

## Main definitions

* `CobordismSingularities.Extend.pushSource c W d q`: the pushed vector of the link.
* `CobordismSingularities.Extend.deepFun c c' W d ι`: the new identification.

## Main results

* `CobordismSingularities.Extend.deepFun_of_lt`: near the collapsed band.
* `CobordismSingularities.Extend.deepWall_eq`: the new wall is its graph.
-/

open Bundle Function HigherBord Set

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m l : ℕ}

/-- A source of an identification with the coordinate `c` of the link pushed. -/
def pushSource (c : ℕ) (W : ℝ) (d : ExtSimplex l → ℝ) (q : FamilyVector n l × PointVector) :
    FamilyVector n l × PointVector :=
  (q.1, pushPair c W (d q.1.1.2.2) q.2)

/-- The coordinate of a deeper wall after the push: that of the link up to the depth, beyond it
the inverse push of the old one. -/
def deepCoord (c c' : ℕ) (W : ℝ) (d : ExtSimplex l → ℝ)
    (ι : FamilyVector n l × PointVector → PointVector) (q : FamilyVector n l × PointVector) : ℝ :=
  if q.2.1 c' ≤ d q.1.1.2.2 then q.2.1 c'
  else pushInv W (d q.1.1.2.2) ((ι (pushSource c' W d q)).1 c)

/-- The identification at the pushed vector of the link, pushed back. -/
def deepFun (c c' : ℕ) (W : ℝ) (d : ExtSimplex l → ℝ)
    (ι : FamilyVector n l × PointVector → PointVector) (q : FamilyVector n l × PointVector) :
    PointVector :=
  (update (ι (pushSource c' W d q)).1 c (deepCoord c c' W d ι q),
    update (ι (pushSource c' W d q)).2 c
      ((pushRate W (d q.1.1.2.2) (deepCoord c c' W d ι q))⁻¹ * (ι (pushSource c' W d q)).2 c))

/-- The upward cast of a codimension of a stratum of a shorter link. -/
abbrev upIndex {i₀ i : Fin k} (hi : i₀ < i) (j : Fin ((i₀ : ℕ) + 1)) : Fin ((i : ℕ) + 1) :=
  j.castLE (Nat.succ_le_succ (Fin.le_def.1 hi.le))

/-- The depth of a parameter of a source is continuous. -/
theorem IsPushDepth.continuous_source {W : ℝ} {d : ExtSimplex l → ℝ} (hd : IsPushDepth W d) :
    Continuous fun q : FamilyVector n l × PointVector => d q.1.1.2.2 :=
  hd.continuous.comp
    (continuous_snd.comp (continuous_snd.comp (continuous_fst.comp continuous_fst)))

/-- The pushed source is continuous. -/
theorem continuous_pushSource (c : ℕ) {W : ℝ} {d : ExtSimplex l → ℝ} (hd : IsPushDepth W d) :
    Continuous (pushSource (n := n) c W d) := by
  have hc : Continuous fun q : FamilyVector n l × PointVector => q.2.1 c :=
    (continuous_apply c).comp (continuous_fst.comp continuous_snd)
  exact continuous_fst.prodMk (((continuous_fst.comp continuous_snd).update c
    ((continuous_push W).comp (hd.continuous_source.prodMk hc))).prodMk
    ((continuous_snd.comp continuous_snd).update c
      (((continuous_pushRate W).comp (hd.continuous_source.prodMk hc)).mul
        ((continuous_apply c).comp (continuous_snd.comp continuous_snd)))))

/-- Beyond the depth the push is positive. -/
theorem push_pos {W a y : ℝ} (hW : 0 < W) (ha : 0 ≤ a) (ha' : a ≤ 3 * W) (h : a < y) :
    0 < push W a y := by
  have := strictMono_pushLine hW ha h
  rwa [pushLine_of_le hW ha', sub_self, ← push_of_le ha h.le] at this

/-- Beyond the depth the push is injective. -/
theorem eq_of_push_eq {W a y y' : ℝ} (hW : 0 < W) (ha : 0 ≤ a) (ha' : a ≤ 3 * W) (h : a < y)
    (he : push W a y = push W a y') : y = y' := by
  rcases le_or_gt y' a with h' | h'
  · rw [push_eq_zero hW ha' h'] at he
    exact absurd he (push_pos hW ha ha' h).ne'
  · rw [push_of_le ha h.le, push_of_le ha h'.le] at he
    exact (strictMono_pushLine hW ha).injective he

variable {X : SingularityShape n k} {K : Fin n → ℕ} {p : X.toStructured.Tuple m K l}
  {β : Fin m} {i₀ i : Fin k} {W : ℝ} {d : ExtSimplex l → ℝ}

/-- The radial coordinates of the points of the strata are not negative. -/
theorem nonneg_of_mem_strata {j : Fin (k + 1)} {z : X.toStructured.Graph j l}
    (hz : z ∈ p.strata j β) {c : ℕ} (hc : c < k - (j : ℕ)) : 0 ≤ z.1.1.1 c := by
  obtain ⟨r, σ, -, hσ⟩ := p.2.1 j
  exact Structured.Excision.nonneg_of_mem_graphPoints (hσ β).2.2 ⟨z, hz, rfl⟩ c hc

variable (hX : ∀ i x, X.IsLink i x) (hi : i₀ < i) (j : Fin ((i₀ : ℕ) + 1))
  (hd : IsPushDepth W d)
  (hwide : ∀ z ∈ p.strata i.succ β, IsWideLink X i z.2.proj.ofTopology (4 * W))

include hX hwide in
/-- In a wide band of the link the coordinate is not negative and free, as is the component. -/
theorem wallSource_update {q : FamilyVector n l × PointVector}
    (hq : q ∈ wallSource p i (upIndex hi j) β) (h4 : q.2.1 (radialCoord i i₀) < 4 * W) :
    0 ≤ q.2.1 (radialCoord i i₀) ∧ ∀ a b : ℝ, 0 ≤ a → a < 4 * W →
      (q.1, (update q.2.1 (radialCoord i i₀) a, update q.2.2 (radialCoord i i₀) b)) ∈
        wallSource p i (upIndex hi j) β := by
  obtain ⟨zS, hS, e1, he⟩ := mem_wallSource_iff.1 hq
  refine ⟨?_, fun a b ha ha' => mem_wallSource_iff.2 ⟨zS, hS, e1,
    update_mem_linkVectors hX hi (hwide zS hS) he h4 ha ha' b⟩⟩
  obtain ⟨zE, hE, hv⟩ := he
  obtain ⟨hx, hv'⟩ := Prod.ext_iff.1 hv
  obtain ⟨-, -, -, -, hu, -⟩ := exists_corner_of_lt hX hi
    ((show zS.2.proj = zE.1.2.2.proj from hx.symm) ▸ hwide zS hS) hE
    (by rw [show zE.1.1 = q.2 from hv']; exact h4)
  rw [show zE.1.1 = q.2 from hv'] at hu
  exact hu

include hX hwide in
/-- The coordinate of the link at a source is not negative. -/
theorem coord_nonneg_of_mem {q : FamilyVector n l × PointVector} (hW : 0 < W)
    (hq : q ∈ wallSource p i (upIndex hi j) β) : 0 ≤ q.2.1 (radialCoord i i₀) := by
  rcases lt_or_ge (q.2.1 (radialCoord i i₀)) (4 * W) with h | h
  · exact (wallSource_update hX hi j hwide hq h).1
  · linarith

include hX hd hwide in
/-- The link is carried onto itself by the push. -/
theorem pushSource_mem_iff {q : FamilyVector n l × PointVector}
    (h0 : 0 ≤ q.2.1 (radialCoord i i₀)) :
    pushSource (radialCoord i i₀) W d q ∈ wallSource p i (upIndex hi j) β ↔
      q ∈ wallSource p i (upIndex hi j) β := by
  have hW := hd.pos
  obtain ⟨hd0, hd2⟩ := hd.mem q.1.1.2.2
  rcases lt_or_ge (q.2.1 (radialCoord i i₀)) (4 * W) with h4 | h4
  · have hp0 := push_nonneg W (d q.1.1.2.2) (q.2.1 (radialCoord i i₀))
    have hp4 := (push_le hd0 W h0).trans_lt h4
    refine ⟨fun h => ?_, fun h => (wallSource_update hX hi j hwide h h4).2 _ _ hp0 hp4⟩
    have := (wallSource_update hX hi j hwide h
      (by rw [pushSource, pushPair_fst_apply]; exact hp4)).2 _ (q.2.2 (radialCoord i i₀)) h0 h4
    convert this using 1
    simp [pushSource, pushPair]
  · rw [show pushSource (radialCoord i i₀) W d q = q from Prod.ext rfl (Prod.ext
      (by simp [pushSource, pushPair, push_of_ge hW hd0 (by linarith) h4])
      (by simp [pushSource, pushPair, pushRate_of_ge hW h4]))]

/-- The new identification of the wall. -/
abbrev deepIdent (W : ℝ) (d : ExtSimplex l → ℝ) (p : X.toStructured.Tuple m K l) (β : Fin m)
    (hi : i₀ < i) (j : Fin ((i₀ : ℕ) + 1)) : FamilyVector n l × PointVector → PointVector :=
  deepFun (radialCoord k i₀) (radialCoord i i₀) W d (wallFun p i (upIndex hi j) β)

variable (hk : k ≤ n)

include hX hd hwide in
/-- **Near the collapsed band** the coordinate and component are those of the link. -/
theorem deepFun_of_lt {δ : (Fin n → ℝ) × ExtSimplex l → ℝ}
    (hδ : ∀ t ∈ boxFamily p.intervals, 0 < δ t ∧ δ t ≤ W)
    (htr : ∀ q ∈ wallSource p i (upIndex hi j) β, q.2.1 (radialCoord i i₀) < δ q.1.1.2 →
      0 ≤ q.2.1 (radialCoord i i₀) ∧
        (wallFun p i (upIndex hi j) β q).1 (radialCoord k i₀) = q.2.1 (radialCoord i i₀) ∧
        (wallFun p i (upIndex hi j) β q).2 (radialCoord k i₀) = q.2.2 (radialCoord i i₀) ∧
        ∀ a b : ℝ, 0 ≤ a → a < δ q.1.1.2 →
          (q.1, (update q.2.1 (radialCoord i i₀) a, update q.2.2 (radialCoord i i₀) b)) ∈
              wallSource p i (upIndex hi j) β ∧
            wallFun p i (upIndex hi j) β
                (q.1, (update q.2.1 (radialCoord i i₀) a, update q.2.2 (radialCoord i i₀) b)) =
              (update (wallFun p i (upIndex hi j) β q).1 (radialCoord k i₀) a,
                update (wallFun p i (upIndex hi j) β q).2 (radialCoord k i₀) b))
    {q : FamilyVector n l × PointVector} (hq : q ∈ wallSource p i (upIndex hi j) β)
    (hlt : q.2.1 (radialCoord i i₀) < d q.1.1.2.2 + δ q.1.1.2) :
    deepCoord (radialCoord k i₀) (radialCoord i i₀) W d (wallFun p i (upIndex hi j) β) q =
        q.2.1 (radialCoord i i₀) ∧
      deepIdent W d p β hi j q =
        (update (wallFun p i (upIndex hi j) β (pushSource (radialCoord i i₀) W d q)).1
            (radialCoord k i₀) (q.2.1 (radialCoord i i₀)),
          update (wallFun p i (upIndex hi j) β (pushSource (radialCoord i i₀) W d q)).2
            (radialCoord k i₀) (q.2.2 (radialCoord i i₀))) := by
  have hW := hd.pos
  obtain ⟨hd0, hd2⟩ := hd.mem q.1.1.2.2
  have hb : q.1.1.2 ∈ boxFamily p.intervals := by
    obtain ⟨zS, hS, e, -⟩ := mem_wallSource_iff.1 hq
    rw [← e]
    exact p.subset_box i.succ β hS
  obtain ⟨hδ0, hδW⟩ := hδ _ hb
  have hu := coord_nonneg_of_mem hX hi j hwide hW hq
  have h3 : q.2.1 (radialCoord i i₀) ≤ 3 * W := by linarith
  have hpush := pushRate_of_le hW h3 (d q.1.1.2.2)
  have hlt' : (pushSource (radialCoord i i₀) W d q).2.1 (radialCoord i i₀) < δ q.1.1.2 := by
    rw [pushSource, pushPair_fst_apply, push, pushLine_of_le hW h3]
    exact max_lt hδ0 (by linarith)
  obtain ⟨-, h1, h2, -⟩ := htr _ ((pushSource_mem_iff hX hi j hd hwide hu).2 hq) hlt'
  have hH : deepCoord (radialCoord k i₀) (radialCoord i i₀) W d
      (wallFun p i (upIndex hi j) β) q = q.2.1 (radialCoord i i₀) := by
    unfold deepCoord
    split_ifs with hle
    · rfl
    · rw [h1, pushSource, pushPair_fst_apply, push_of_le hd0 (not_le.1 hle).le,
        pushInv_pushLine hW hd0]
  refine ⟨hH, ?_⟩
  rw [deepIdent, deepFun, hH, h2]
  simp [pushSource, hpush]

include hk hX hd hwide in
/-- **The pushed back identification lies over the old one.** -/
theorem deepFun_spec {q : FamilyVector n l × PointVector}
    (hq : q ∈ wallSource p i (upIndex hi j) β) :
    pushPair (radialCoord k i₀) W (d q.1.1.2.2) (deepIdent W d p β hi j q) =
        wallFun p i (upIndex hi j) β (pushSource (radialCoord i i₀) W d q) ∧
      (q.2.1 (radialCoord i i₀) ≤ d q.1.1.2.2 →
        (deepIdent W d p β hi j q).1 (radialCoord k i₀) = q.2.1 (radialCoord i i₀) ∧
          (deepIdent W d p β hi j q).2 (radialCoord k i₀) = q.2.2 (radialCoord i i₀)) ∧
      (d q.1.1.2.2 < q.2.1 (radialCoord i i₀) →
        d q.1.1.2.2 < (deepIdent W d p β hi j q).1 (radialCoord k i₀)) := by
  have hW := hd.pos
  obtain ⟨hd0, -⟩ := hd.mem q.1.1.2.2
  have h3 := hd.le_three q.1.1.2.2
  have hu := coord_nonneg_of_mem hX hi j hwide hW hq
  have hps := (pushSource_mem_iff hX hi j hd hwide hu).2 hq
  obtain ⟨δ, -, hδ, htr⟩ := exists_cornerTranslate hk hX hi (by linarith : 0 < W) (p := p) (β := β)
    (fun z hz => (hwide z hz).mono X (by linarith)) j
  have hb : q.1.1.2 ∈ boxFamily p.intervals := by
    obtain ⟨zS, hS, e, -⟩ := mem_wallSource_iff.1 hq
    rw [← e]
    exact p.subset_box i.succ β hS
  let y := wallFun p i (upIndex hi j) β (pushSource (radialCoord i i₀) W d q)
  have hH : push W (d q.1.1.2.2) (deepCoord (radialCoord k i₀) (radialCoord i i₀) W d
        (wallFun p i (upIndex hi j) β) q) = y.1 (radialCoord k i₀) ∧
      (d q.1.1.2.2 < q.2.1 (radialCoord i i₀) →
        d q.1.1.2.2 < deepCoord (radialCoord k i₀) (radialCoord i i₀) W d
          (wallFun p i (upIndex hi j) β) q) := by
    unfold deepCoord
    split_ifs with hle
    · refine ⟨?_, fun h => absurd h (not_lt.2 hle)⟩
      obtain ⟨-, h1, -, -⟩ := htr _ hps (by
        rw [pushSource, pushPair_fst_apply, push_eq_zero hW h3 hle]
        exact (hδ _ hb).1)
      rw [show y.1 (radialCoord k i₀) = _ from h1, pushSource, pushPair_fst_apply,
        push_eq_zero hW h3 hle]
    · have hne : y.1 (radialCoord k i₀) ≠ 0 := fun h0 => by
        have := coord_eq_zero_of_wallFun hk hX hi hps h0
        rw [pushSource, pushPair_fst_apply] at this
        exact (push_pos hW hd0 h3 (not_le.1 hle)).ne' this
      have hnn : 0 ≤ y.1 (radialCoord k i₀) := by
        obtain ⟨⟨z, hz, hzy⟩, -⟩ : wallImage p i (upIndex hi j) β
            (pushSource (radialCoord i i₀) W d q) ∈ wallVectors p i (upIndex hi j) β := by
          rw [← wallImage_image (isRegularLink_toStructured hk hX i _)]
          exact mem_image_of_mem _ hps
        have h := nonneg_of_mem_strata (p := p) hz (c := radialCoord k i₀) (by
          have := j.isLt
          have := i₀.isLt
          simp only [upIndex, Fin.val_castLE, radialCoord]
          omega)
        rw [hzy] at h
        exact h
      have hlt := lt_pushInv hW hd0 h3 (lt_of_le_of_ne hnn (Ne.symm hne))
      exact ⟨by rw [push_of_le hd0 hlt.le, pushLine_pushInv hW hd0], fun _ => hlt⟩
  refine ⟨?_, fun hle => ?_, fun hlt => ?_⟩
  · rw [deepIdent, deepFun]
    simp only [pushPair, update_self, update_idem]
    rw [hH.1, mul_inv_cancel_left₀ (one_pos.trans_le (one_le_pushRate hW hd0 _)).ne']
    simp [y]
  · have := (deepFun_of_lt hX hi j hd hwide hδ htr hq
      (lt_of_le_of_lt hle (lt_add_of_pos_right _ (hδ _ hb).1))).2
    rw [this]
    simp
  · simp only [deepIdent, deepFun, update_self]
    exact hH.2 hlt

include hk hX hd hwide in
/-- **The new wall is the graph of the new identification.** -/
theorem deepWall_eq :
    deepWall (radialCoord k i₀) (radialCoord i i₀) W d (p.walls i (upIndex hi j) β) =
      (fun q => (q, deepIdent W d p β hi j q)) '' wallSource p i (upIndex hi j) β := by
  have hW := hd.pos
  ext ⟨q, y⟩
  constructor
  · rintro ⟨h0, hold, hlow⟩
    obtain ⟨hps, hval⟩ := mem_walls_iff.1 hold
    have hq := (pushSource_mem_iff hX hi j hd hwide h0).1 hps
    obtain ⟨hpush, hdown, hup⟩ := deepFun_spec hX hi j hd hwide hk hq
    refine ⟨q, hq, Prod.ext rfl (eq_of_pushPair_eq hW (hd.mem q.1.1.2.2).1
      (hpush.trans hval) ?_)⟩
    rcases le_or_gt (q.2.1 (radialCoord i i₀)) (d q.1.1.2.2) with hle | hlt
    · exact (hdown hle).1.trans (hlow hle).1.symm
    · refine eq_of_push_eq hW (hd.mem _).1 (hd.le_three _) (hup hlt) ?_
      have h := congrArg (fun u : PointVector => u.1 (radialCoord k i₀)) (hpush.trans hval)
      simpa only [pushPair_fst_apply] using h
  · rintro ⟨q', hq', he⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
    obtain ⟨hpush, hdown, -⟩ := deepFun_spec hX hi j hd hwide hk hq'
    have hu := coord_nonneg_of_mem hX hi j hwide hW hq'
    exact ⟨hu, mem_walls_iff.2 ⟨(pushSource_mem_iff hX hi j hd hwide hu).2 hq', hpush.symm⟩,
      fun hle => hdown hle⟩

end CobordismSingularities.Extend
