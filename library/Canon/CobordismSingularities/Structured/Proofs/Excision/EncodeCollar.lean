import Canon.CobordismSingularities.Structured.Proofs.Excision.DecodeCollar
import Canon.CobordismSingularities.Structured.Proofs.Excision.EncodeStrata
import Canon.CobordismSingularities.Structured.Proofs.Excision.EncodeWalls
import Canon.CobordismSingularities.Structured.Proofs.Excision.ProductValues

/-!
# The collars of encoded bordisms with structured singularities

Where a radial coordinate is small a tuple of bordisms with structured singularities is the
product with the cones on the links, and at the corners its identifications of the walls agree
with those inside the links.  So there the representatives over its points are exactly the values
of the cones: the vectors by the product, the walls by the agreement at corners.

## Main definitions

* `CobordismSingularities.Structured.Excision.IsEncodeWidth p β i q c`: a width over a time and
  parameter for the collars and the corners of codimension `i + 1`.

## Main results

* `CobordismSingularities.Structured.Excision.IsRepAt.of_isOver`: values of cones are
  representatives.
* `CobordismSingularities.Structured.Excision.isRepAt_iff_exists_isOver`: the collars of a width.
* `CobordismSingularities.Structured.Excision.exists_collar_isRepAt`: the collars.
* `CobordismSingularities.Structured.Excision.hasCollars_encMembers`: the collars of the members.
-/

open Bundle Set Filter HigherBord Canon Canon.Bordism
open CobordismSingularities.Collar (sliceTime)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {n k l m : ℕ} {K : Fin n → ℕ} {X : StructuredShape n k}

/-! ### Identifications of walls of tuples -/

variable {p : X.Tuple m K l} {β : Fin m} {i : Fin k} {j : Fin ((i : ℕ) + 1)}

/-- The identification of a wall of a tuple is given on its whole domain. -/
theorem exists_tuple_walls {d : FamilyVector n l × PointVector}
    (h : d ∈ X.wallDomain i j (p.strata i.succ β)) : ∃ o, (d, o) ∈ p.walls i j β := by
  obtain ⟨ι, hW, -⟩ := p.2.2.2.1 i j β
  exact ⟨ι d, (Set.ext_iff.1 hW _).2 ⟨d, h, rfl⟩⟩

/-- The identification of a wall of a tuple is given on its domain only. -/
theorem mem_wallDomain_of_mem_tuple_walls {d : FamilyVector n l × PointVector} {o : PointVector}
    (h : (d, o) ∈ p.walls i j β) : d ∈ X.wallDomain i j (p.strata i.succ β) := by
  obtain ⟨ι, hW, -⟩ := p.2.2.2.1 i j β
  obtain ⟨d', hd', h'⟩ := (Set.ext_iff.1 hW _).1 h
  obtain rfl : d' = d := congrArg Prod.fst h'
  exact hd'

/-- The wall of a tuple has radial coordinate zero. -/
theorem tuple_walls_radial {w : WallGraph n l} (h : w ∈ p.walls i j β) :
    w.2.1 (radialCoord k i) = 0 ∧ w.2.2 (radialCoord k i) = 0 := by
  obtain ⟨ι, hW, -, -, hproj, -⟩ := p.2.2.2.1 i j β
  obtain ⟨d, hd, rfl⟩ := (Set.ext_iff.1 hW _).1 h
  exact (hproj d hd).2.2

/-- The point of a wall of a tuple depends on the points alone. -/
theorem tuple_walls_point {d d' : FamilyVector n l × PointVector} {o o' : PointVector}
    (h : (d, o) ∈ p.walls i j β) (h' : (d', o') ∈ p.walls i j β) (h₁ : d.1.1 = d'.1.1)
    (h₂ : d.2.1 = d'.2.1) : o.1 = o'.1 := by
  obtain ⟨ι, hW, -, -, -, hpt, -⟩ := p.2.2.2.1 i j β
  obtain ⟨d₁, hd₁, e₁⟩ := (Set.ext_iff.1 hW _).1 h
  obtain ⟨d₂, hd₂, e₂⟩ := (Set.ext_iff.1 hW _).1 h'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e₁
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e₂
  exact hpt _ hd₁ _ hd₂ h₁ h₂

/-! ### Vectors over points of cones -/

variable {s : TotalInf n l} {r : StratumRep (ofShape X) i.succ} {e pt : ℕ → ℝ}
  {rL r' : StratumRep (ofShape X) (j.castLE (Nat.succ_le_succ i.isLt.le))} {a : ℝ}

/-- A combination of the vectors over a point of a cone: the vector of the link, the identification
of the wall there and the vector of the stratum. -/
theorem IsRepAt.exists_isOver_comb (hin : (i : ℕ) < n) (hr : IsRepAt p β i.succ s r)
    (hw : IsWalls i r) (hrL : (e, rL) ∈ fibreLink X i r.frame j)
    (hover : IsOver (r.addRadial k) e rL pt r') (c : Fin (n - (j : ℕ)) → ℝ) :
    ∃ (b : ℝ) (v : EuclideanSpace ℝ (Fin (n - (i.succ : ℕ)))) (V : ℕ → ℝ),
      (frameComb (j : ℕ) rL.vec c).2 = linkDirection n i b v ∧
      (((e, (frameComb (j : ℕ) rL.vec c).1),
          (b, (⟨(labelOf X r).proj, (labelOf X r).basis.repr.symm v⟩ : (X.bundle i.succ).Total))),
        (⟨(labelOf X rL).proj, ∑ q, c q • (labelOf X rL).basis q⟩ :
          (X.bundle (j.castLE (Nat.succ_le_succ i.isLt.le))).Total)) ∈ X.link i j ∧
      ((e, frameComb (j : ℕ) rL.vec c), (pt, V)) ∈ r.walls j ∧
      (((s, frameComb (i.succ : ℕ) r.vec v.ofLp), (e, (frameComb (j : ℕ) rL.vec c).1)),
        (s.1 + pt, (frameComb (i.succ : ℕ) r.vec v.ofLp).1 + V)) ∈ p.walls i j β ∧
      ((s, frameComb (i.succ : ℕ) r.vec v.ofLp),
        (⟨(labelOf X r).proj, (labelOf X r).basis.repr.symm v⟩ : (X.bundle i.succ).Total)) ∈
          p.strata i.succ β ∧
      frameComb (j : ℕ) r'.vec c =
        (Pi.single (radialCoord k i) b + ((frameComb (i.succ : ℕ) r.vec v.ofLp).1 + V),
          (frameComb (i.succ : ℕ) r.vec v.ofLp).2) := by
  obtain ⟨b, v, hd, hlink⟩ := hrL.2.2 c
  obtain ⟨V, hV, hsum⟩ := (hw.congr rfl rfl : IsWalls i (r.addRadial k)).exists_sum hover.offset
    Finset.univ c (U := fun q : Fin (n - (j : ℕ)) ↦ rL.vec (q.castLE (Nat.sub_le _ _)))
    (E := fun q : Fin (n - (j : ℕ)) ↦ r'.vec (q.castLE (Nat.sub_le _ _))) fun q _ ↦ hover.vec _
  obtain ⟨jj, hjj, -, hW⟩ := hr.mem_walls_iff.1 hV
  obtain rfl : jj = j := Fin.ext hjj
  have hhigh : highPart (i.succ : ℕ) (frameComb (jj : ℕ) rL.vec c).2 = v.ofLp :=
    (congrArg (highPart (i.succ : ℕ)) hd).trans (highPart_linkDirection b v)
  refine ⟨b, v, V, hd, hlink, hV, ?_, (hr.mem_strata_iff _ _).2 ⟨v.ofLp, rfl, ?_⟩, ?_⟩
  · rw [← hhigh]
    exact hW
  · exact congrArg (TotalSpace.mk _) ((labelOf X r).basis.sum_repr_symm v).symm
  · have h' : frameComb (jj : ℕ) r'.vec c = ((V, 0) : Ambient n) +
        boxComb ((i : ℕ) + 1) (withRadial k ((i : ℕ) + 1) r.vec) (linkDirection n i b v) := by
      rw [← hd]
      exact hsum
    rw [h', boxComb_withRadial_linkDirection hin]
    refine Prod.ext ?_ ?_
    · exact (add_left_comm _ _ _).trans (congrArg _ (add_comm _ _))
    · show 0 + (0 + _) = _
      rw [zero_add, zero_add]
      rfl

/-- A vector beyond the frame over a point of a cone is zero. -/
theorem IsOver.vec_eq_zero (hw : IsWalls i r) (hrL : (e, rL) ∈ fibreLink X i r.frame j)
    (hover : IsOver (r.addRadial k) e rL pt r') (d : Fin n) (hd : n - (j : ℕ) ≤ d) :
    r'.vec d = 0 := by
  obtain ⟨V, hV, he⟩ := hover.vec d
  rw [hrL.1 d hd] at hV he
  obtain rfl := hw.snd_eq_zero hV
  rw [he]
  show (0 : Ambient n) + boxCombₗ _ _ 0 = 0
  rw [map_zero, add_zero]

/-- The point of a wall over a point of a stratum has radial coordinate zero. -/
theorem IsRepAt.radial_eq_zero (hr : IsRepAt p β i.succ s r)
    (hoff : ((e, 0), (pt, 0)) ∈ r.walls j) :
    s.1 (radialCoord k i) = 0 ∧ pt (radialCoord k i) = 0 := by
  have hs : s.1 (radialCoord k i) = 0 := by
    refine (hr.support ?_).1
    have := i.isLt
    rw [Fin.val_succ]
    unfold radialCoord
    rintro (h' | ⟨h', -⟩) <;> omega
  obtain ⟨jj, -, -, hW⟩ := hr.mem_walls_iff.1 hoff
  refine ⟨hs, ?_⟩
  simpa [hs] using (tuple_walls_radial hW).1

/-- **Vectors over the point of a cone are those of the graph.** -/
theorem IsRepAt.isVecAt_isOver (hin : (i : ℕ) < n) (hr : IsRepAt p β i.succ s r) (hw : IsWalls i r)
    (hrL : (e, rL) ∈ fibreLink X i r.frame j) (hover : IsOver (r.addRadial k) e rL pt r')
    {ε : (Fin n → ℝ) × ExtSimplex l → ℝ}
    (hcol : X.IsCollared i j ε (p.strata i.succ β)
      (p.strata (j.castLE (Nat.succ_le_succ i.isLt.le)) β) (p.walls i j β))
    (ha : 0 ≤ a) (haε : a < ε s.2) :
    IsVecAt (p.strata (j.castLE (Nat.succ_le_succ i.isLt.le)) β)
      (Pi.single (radialCoord k i) a + (s.1 + pt), s.2) r'.frame r'.vec := by
  obtain ⟨hs, hpt⟩ := hr.radial_eq_zero hover.offset
  have hG : ∀ c : Fin (n - (j : ℕ)) → ℝ,
      ((((Pi.single (radialCoord k i) a + (s.1 + pt), s.2) : TotalInf n l),
          frameComb (j : ℕ) r'.vec c),
        (⟨(labelOf X r').proj, ∑ q, c q • (labelOf X r').basis q⟩ :
          (X.bundle (j.castLE (Nat.succ_le_succ i.isLt.le))).Total)) ∈
        p.strata (j.castLE (Nat.succ_le_succ i.isLt.le)) β := by
    intro c
    obtain ⟨b, v, V, -, hlink, -, hW, hS, hvec⟩ := hr.exists_isOver_comb hin hw hrL hover c
    refine (hcol _ ?_).2 ⟨_, hS, _, hlink, _, hW, a, b, ha, rfl, rfl, hvec, ?_⟩
    · show (Pi.single (radialCoord k i) a + (s.1 + pt) : ℕ → ℝ) (radialCoord k i) < _
      simpa [hs, hpt] using haε
    · rw [show labelOf X r' = labelOf X rL from hover.frame]
  refine ⟨⟨_, hG 0, rfl, rfl⟩, fun d ↦ ?_⟩
  split_ifs with hd
  · simpa [frameComb, Pi.single_apply] using hG (Pi.single ⟨d, hd⟩ 1)
  · exact IsOver.vec_eq_zero hw hrL hover d (not_lt.1 hd)

/-! ### Walls over points of cones -/

/-- Agreement at the corners over points of cones: the walls of the value over a point of a link
are the identifications of the walls read through its vectors. -/
theorem IsRepAt.walls_isOver (hin : (i : ℕ) < n) (hf : ∀ i α, X.IsLinkFibre i α)
    (hr : IsRepAt p β i.succ s r) (hw : IsWalls i r)
    (hrL : (e, rL) ∈ fibreLink X i r.frame j) (hover : IsOver (r.addRadial k) e rL pt r')
    (hvec : IsVecAt (p.strata (j.castLE (Nat.succ_le_succ i.isLt.le)) β)
      (Pi.single (radialCoord k i) a + (s.1 + pt), s.2) r'.frame r'.vec)
    (ha : 0 ≤ a)
    (hnest : ∀ (i' : Fin (i : ℕ)) (jj : Fin ((i' : ℕ) + 1)),
      ∃ ε : (Fin n → ℝ) × ExtSimplex l → ℝ, a < ε s.2 ∧
        X.IsNested i i' jj ε (p.strata i.succ β)
          (p.walls i (jj.castLE (Nat.succ_le_succ i'.isLt.le)) β) (p.walls i i'.succ β)
          (p.walls (i'.castLE i.isLt.le) jj β)) :
    r'.walls = tupleWalls (fun i jj ↦ p.walls i jj β) (j.castLE (Nat.succ_le_succ i.isLt.le))
      (Pi.single (radialCoord k i) a + (s.1 + pt), s.2) r'.vec := by
  rw [hover.walls]
  funext j'
  ext ⟨⟨e', U⟩, ptN, VN⟩
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i', rfl⟩
  · refine iff_of_false ?_ ?_
    · rintro ⟨q, u, pt₀, V₀, pt₁, V₁, hq, -⟩
      rw [hrL.2.1] at hq
      obtain ⟨-, i₂, j₂, hi₂, -⟩ := hq
      exact Nat.succ_ne_zero _ hi₂
    · rintro ⟨i₂, jj, hi₂, -⟩
      exact Nat.succ_ne_zero _ (congrArg Fin.val hi₂)
  obtain ⟨ρ, σ, -, hσ⟩ := p.2.1 ((i'.succ).castLE (Nat.succ_le_succ i.isLt.le))
  obtain ⟨ρL, σL, -, hσL⟩ := (hf i r.frame).1 i'.succ
  let c : Fin (n - (i'.succ : ℕ)) → ℝ := highPart (i'.succ : ℕ) U.2
  have hcL : boxComb ((i' : ℕ) + 1) rL.vec U.2 = frameComb (i'.succ : ℕ) rL.vec c :=
    boxComb_eq_frameComb hrL.1 U.2
  have hcR : boxComb ((i' : ℕ) + 1) r'.vec U.2 = frameComb (i'.succ : ℕ) r'.vec c :=
    boxComb_eq_frameComb (IsOver.vec_eq_zero hw hrL hover) U.2
  obtain ⟨b, v, V, hd, hlink, hV, hW, hS, hvec'⟩ := hr.exists_isOver_comb hin hw hrL hover c
  let P : ℕ → ℝ := Pi.single (radialCoord k i) a + (s.1 + pt)
  let C : Ambient n := frameComb (i'.succ : ℕ) rL.vec c
  let f : Ambient n := frameComb (i.succ : ℕ) r.vec v.ofLp
  let T : (X.bundle ((i'.succ).castLE (Nat.succ_le_succ i.isLt.le))).Total :=
    ⟨(labelOf X r').proj, ∑ q, c q • (labelOf X r').basis q⟩
  have hT : (((((P, s.2) : TotalInf n l), frameComb (i'.succ : ℕ) r'.vec c), T)) ∈
      p.strata ((i'.succ).castLE (Nat.succ_le_succ i.isLt.le)) β := by
    refine (hvec.mem_iff (hσ β).2.2 _ _).2 ⟨_, rfl, ?_⟩
    show ∑ q, c q • _ = _
    exact Finset.sum_congr rfl fun q _ ↦ congrArg
      (fun t : ℝ ↦ t • r'.vec (q.castLE (Nat.sub_le _ _)))
      (congrFun (eq_of_sum_smul_eq (labelOf X r').basis ((labelOf X r').basis.sum_repr _)) q).symm
  let z₀ : (X.truncate i i.isLt.le).Graph i'.succ 0 :=
    (((e, (sliceTime n i, ExtSimplex.vertex 0)), C),
      (⟨(labelOf X rL).proj, ∑ q, c q • (labelOf X rL).basis q⟩ :
        (X.bundle (i'.succ.castLE (Nat.succ_le_succ i.isLt.le))).Total))
  have hz₀ : z₀ ∈ X.frameCylinder i r.frame i'.succ :=
    ⟨Collar.sliceTime_mem_box i _, fun d hd ↦ if_neg hd.ne, b, v, hd, hlink⟩
  -- agreement at the corner, for a point of the wall inside the link
  have corner : ∀ (jj : Fin ((i' : ℕ) + 1)) (p' o : PointVector),
      ((((labelOf X r).proj, (e, C.1)), (e', U.1)), p') ∈ X.linkWall i i' jj →
      ((((P, s.2), frameComb (i'.succ : ℕ) r'.vec c), (e', U.1)), o) ∈
        p.walls (i'.castLE i.isLt.le) jj β →
      (((s, f), p'), (o.1 - Pi.single (radialCoord k i) a, o.2 - Pi.single (radialCoord k i) b)) ∈
        p.walls i (jj.castLE (Nat.succ_le_succ i'.isLt.le)) β := by
    intro jj p' o hp' ho
    obtain ⟨ε, hε, hn⟩ := hnest i' jj
    have h := hn _ hS _ hlink (s.1 + pt, f.1 + V) (e', U.1) o p' a 0 b 0 ha hε le_rfl
      (ha.trans_lt hε) rfl hW (by
        rw [hvec'] at ho
        exact ho) hp'
    simpa [f] using h
  constructor
  · rintro ⟨q, u, pt₀, V₀, pt₁, V₁, hq, h₀, h₁, hdiff⟩
    rw [hrL.2.1] at hq
    obtain ⟨hlow, i₂, jj, hi₂, hjj, hlw⟩ := hq
    obtain rfl : i₂ = i' := Fin.ext (Nat.succ.inj hi₂)
    change ((e, boxComb ((i₂ : ℕ) + 1) rL.vec U.2), (pt₀, V₀)) ∈ _ at h₀
    change ((e + q, (u, 0) + boxComb ((i₂ : ℕ) + 1) rL.vec U.2), (pt₁, V₁)) ∈ _ at h₁
    change ((((labelOf X r).proj, (e, (boxComb ((i₂ : ℕ) + 1) rL.vec U.2).1)), (e', U.1)),
      (e + q, (boxComb ((i₂ : ℕ) + 1) rL.vec U.2).1 + u)) ∈ _ at hlw
    rw [hcL] at h₀ h₁ hlw
    obtain ⟨hpt₀, hV₀⟩ := Prod.mk.inj (hw.unique _ _ h₀ _ hV rfl)
    subst pt₀ V₀
    -- the point of the wall of codimension `i' + 1`
    let w₀ : WallGraph n 0 :=
      (((((e, (sliceTime n i, ExtSimplex.vertex 0)) : TotalInf n 0), C), (e', U.1)),
        (e + q, C.1 + u))
    have hw₀ : w₀ ∈ X.frameWalls i r.frame i₂ jj :=
      ⟨Collar.sliceTime_mem_box i _, fun d hdi ↦ ⟨if_neg hdi.ne,
        (congrFun hd d).trans (linkDirection_of_lt _ b v hdi)⟩, hlw⟩
    obtain ⟨ι, hι, -⟩ := (hf i r.frame).2.2.1 i₂ jj (0 : Fin 1)
    obtain ⟨d₀, ⟨zS₀, hzS₀, zE', hE', hproj, hd₀⟩, he₀⟩ := (Set.ext_iff.1 hι _).1 hw₀
    rw [show d₀ = w₀.1 from congrArg Prod.fst he₀] at hd₀
    have hlab : zS₀.2.proj = (labelOf X rL).proj := by
      obtain ⟨w, hw', -⟩ := ((isVecAt_of_mem_fibreLink hrL).mem_iff (hσL 0).2.2 zS₀.1.2 zS₀.2).1 (by
        rw [show ((e, (sliceTime n i, ExtSimplex.vertex 0)) : TotalInf n 0) = zS₀.1.1 from
          congrArg (fun x ↦ x.1.1) hd₀]
        exact hzS₀)
      rw [hw']
      rfl
    obtain ⟨o, ho⟩ := exists_tuple_walls (p := p) (β := β) (i := i₂.castLE i.isLt.le) (j := jj)
      (d := (((P, s.2), frameComb (i₂.succ : ℕ) r'.vec c), (e', U.1)))
      ⟨_, hT, zE', hE', hproj.trans (hlab.trans (congrArg (·.proj)
        (show labelOf X r' = labelOf X rL from hover.frame)).symm),
        Prod.ext rfl (congrArg Prod.snd hd₀ :)⟩
    have hn := corner jj _ o hlw ho
    obtain ⟨jj₁, hjj₁, -, hW₁⟩ := hr.mem_walls_iff.1 h₁
    obtain rfl : jj₁ = jj.castLE (Nat.succ_le_succ i₂.isLt.le) := Fin.ext (hjj₁.trans hjj.symm)
    have hhigh : highPart (i.succ : ℕ) (((u, 0) + C : Ambient n)).2 = v.ofLp := by
      rw [show ((u, 0) + C : Ambient n).2 = C.2 from zero_add _, show C.2 = _ from hd]
      exact highPart_linkDirection b v
    rw [hhigh, show ((u, 0) + C : Ambient n).1 = C.1 + u from add_comm u C.1] at hW₁
    obtain ⟨ho₁, ho₂⟩ := Prod.mk.inj (eq_of_mem_walls p hn hW₁)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hdiff
    refine ⟨i₂.castLE i.isLt.le, jj, Fin.ext rfl, hjj, hlow, ?_⟩
    show ((((P, s.2), boxComb ((i₂ : ℕ) + 1) r'.vec U.2), (e', U.1)),
      (P + (pt₁ - pt), (boxComb ((i₂ : ℕ) + 1) r'.vec U.2).1 + (V₁ - V))) ∈
        p.walls (i₂.castLE i.isLt.le) jj β
    rw [hcR]
    convert ho using 2
    refine Prod.ext ?_ ?_
    · show P + (pt₁ - pt) = o.1
      rw [← sub_add_cancel o.1 (Pi.single (radialCoord k i) a), ho₁]
      simp only [P]
      abel
    · show (frameComb (i₂.succ : ℕ) r'.vec c).1 + (V₁ - V) = o.2
      rw [← sub_add_cancel o.2 (Pi.single (radialCoord k i) b), ho₂, hvec']
      dsimp only [Fin.val_succ]
      abel
  · rintro ⟨i₂, jj, hi₂, hjj, hlow, ho⟩
    obtain rfl : i₂ = i'.castLE i.isLt.le :=
      Fin.ext (Nat.succ.inj (congrArg Fin.val hi₂))
    replace ho : ((((P, s.2), boxComb ((i' : ℕ) + 1) r'.vec U.2), (e', U.1)),
        (P + ptN, (boxComb ((i' : ℕ) + 1) r'.vec U.2).1 + VN)) ∈
          p.walls (i'.castLE i.isLt.le) jj β := ho
    rw [hcR] at ho
    obtain ⟨zS', hzS', zE', hE', hproj, hd'⟩ := mem_wallDomain_of_mem_tuple_walls ho
    have hlab : zS'.2.proj = (labelOf X r').proj := by
      obtain ⟨w, hw', -⟩ := (hvec.mem_iff (hσ β).2.2 zS'.1.2 zS'.2).1 (by
        rw [show ((Pi.single (radialCoord k i) a + (s.1 + pt), s.2) : TotalInf n l) = zS'.1.1 from
          congrArg (fun x ↦ x.1.1) hd']
        exact hzS')
      rw [hw']
    -- the point of the wall inside the link
    obtain ⟨ι, hι, -⟩ := (hf i r.frame).2.2.1 i' jj (0 : Fin 1)
    have hdom : ((z₀.1, (e', U.1)) : FamilyVector n 0 × PointVector) ∈
        (X.truncate i i.isLt.le).wallDomain i' jj (X.frameCylinder i r.frame i'.succ) :=
      ⟨z₀, hz₀, zE', hE', hproj.trans (hlab.trans (congrArg (·.proj)
        (show labelOf X r' = labelOf X rL from hover.frame))),
        Prod.ext rfl (congrArg Prod.snd hd' :)⟩
    have hmem : ((z₀.1, (e', U.1)), ι (z₀.1, (e', U.1))) ∈ X.frameWalls i r.frame i' jj :=
      (Set.ext_iff.1 hι _).2 ⟨_, hdom, rfl⟩
    obtain ⟨-, -, hlw⟩ := hmem
    let p' : PointVector := ι (z₀.1, (e', U.1))
    have hn := corner jj p' _ hlw ho
    refine ⟨p'.1 - e, p'.2 - C.1, pt, V,
      P + ptN - Pi.single (radialCoord k i) a - s.1,
      (frameComb (i'.succ : ℕ) r'.vec c).1 + VN - Pi.single (radialCoord k i) b - f.1, ?_, ?_, ?_,
      ?_⟩
    · rw [hrL.2.1]
      refine ⟨hlow, i', jj, rfl, hjj, ?_⟩
      show ((((labelOf X r).proj, (e, (boxComb ((i' : ℕ) + 1) rL.vec U.2).1)), (e', U.1)),
        (e + (p'.1 - e), (boxComb ((i' : ℕ) + 1) rL.vec U.2).1 + (p'.2 - C.1))) ∈ _
      rw [hcL, add_sub_cancel, add_sub_cancel]
      exact hlw
    · show ((e, boxComb ((i' : ℕ) + 1) rL.vec U.2), (pt, V)) ∈ _
      rw [hcL]
      exact hV
    · show ((e + (p'.1 - e), (p'.2 - C.1, 0) + boxComb ((i' : ℕ) + 1) rL.vec U.2), _) ∈ _
      rw [hcL, add_sub_cancel]
      refine hr.mem_walls_iff.2 ⟨jj.castLE (Nat.succ_le_succ i'.isLt.le), hjj, fun d hdi ↦ ?_, ?_⟩
      · show 0 + C.2 d = 0
        rw [zero_add, show C.2 = _ from hd]
        exact linkDirection_of_lt _ b v hdi
      · have hhigh : highPart (i.succ : ℕ) (((p'.2 - C.1, 0) + C : Ambient n)).2 = v.ofLp := by
          rw [show ((p'.2 - C.1, 0) + C : Ambient n).2 = C.2 from zero_add _,
            show C.2 = _ from hd]
          exact highPart_linkDirection b v
        rw [hhigh, show ((p'.2 - C.1, 0) + C : Ambient n).1 = p'.2 from sub_add_cancel _ _,
          add_sub_cancel, add_sub_cancel]
        exact hn
    · refine Prod.ext ?_ ?_
      · show ptN = P + ptN - Pi.single (radialCoord k i) a - s.1 - pt
        simp only [P]
        abel
      · show VN =
          (frameComb (i'.succ : ℕ) r'.vec c).1 + VN - Pi.single (radialCoord k i) b - f.1 - V
        rw [hvec']
        simp only [f]
        abel

/-! ### The collars -/

/-- Over the time and parameter `q` the radial coordinates below `c` are in the collars and at
the corners of codimension `i + 1` of the part. -/
def IsEncodeWidth (p : X.Tuple m K l) (β : Fin m) (i : Fin k)
    (q : (Fin n → ℝ) × ExtSimplex l) (c : ℝ) : Prop :=
  (∀ j : Fin ((i : ℕ) + 1), ∃ ε : (Fin n → ℝ) × ExtSimplex l → ℝ, c < ε q ∧
    X.IsCollared i j ε (p.strata i.succ β) (p.strata (j.castLE (Nat.succ_le_succ i.isLt.le)) β)
      (p.walls i j β)) ∧
  ∀ (i' : Fin (i : ℕ)) (jj : Fin ((i' : ℕ) + 1)),
    ∃ ε : (Fin n → ℝ) × ExtSimplex l → ℝ, c < ε q ∧
      X.IsNested i i' jj ε (p.strata i.succ β)
        (p.walls i (jj.castLE (Nat.succ_le_succ i'.isLt.le)) β) (p.walls i i'.succ β)
        (p.walls (i'.castLE i.isLt.le) jj β)

/-- Near every time and parameter of the box some positive width serves. -/
theorem exists_isEncodeWidth (p : X.Tuple m K l) (β : Fin m) (i : Fin k)
    {q₀ : (Fin n → ℝ) × ExtSimplex l} (hq₀ : q₀ ∈ boxFamily p.intervals) :
    ∃ c > 0, ∀ᶠ q in 𝓝 q₀, q ∈ boxFamily p.intervals → IsEncodeWidth p β i q c := by
  have hpos : ∀ ε : (Fin n → ℝ) × ExtSimplex l → ℝ, ContinuousOn ε (boxFamily p.intervals) →
      0 < ε q₀ → ∃ c > 0, ∀ᶠ q in 𝓝 q₀, q ∈ boxFamily p.intervals → c < ε q := fun ε hε h ↦
    ⟨ε q₀ / 2, half_pos h, eventually_nhdsWithin_iff.1
      ((hε q₀ hq₀).eventually (lt_mem_nhds (half_lt_self h)))⟩
  choose εc hεc hεc₀ hcol using fun j ↦ p.2.2.2.2.1 i j β
  choose εn hεn hεn₀ hnest using fun i' jj ↦ p.2.2.2.2.2.1 i i' jj β
  choose cc hcc hevc using fun j ↦ hpos (εc j) (hεc j) (hεc₀ j q₀ hq₀)
  choose cn hcn hevn using fun (x : Σ i' : Fin (i : ℕ), Fin ((i' : ℕ) + 1)) ↦
    hpos (εn x.1 x.2) (hεn x.1 x.2) (hεn₀ x.1 x.2 q₀ hq₀)
  classical
  refine ⟨Finset.univ.inf' Finset.univ_nonempty
    (fun o : Fin ((i : ℕ) + 1) ⊕ (Σ i' : Fin (i : ℕ), Fin ((i' : ℕ) + 1)) ↦ o.elim cc cn), ?_, ?_⟩
  · refine (Finset.lt_inf'_iff _).2 fun o _ ↦ ?_
    cases o with
    | inl j => exact hcc j
    | inr x => exact hcn x
  filter_upwards [eventually_all.2 hevc, eventually_all.2 hevn] with q hqc hqn hq
  exact ⟨fun j ↦ ⟨εc j, (Finset.inf'_le (fun o : Fin ((i : ℕ) + 1) ⊕
      (Σ i' : Fin (i : ℕ), Fin ((i' : ℕ) + 1)) ↦ o.elim cc cn)
        (Finset.mem_univ (Sum.inl j))).trans_lt (hqc j hq), hcol j⟩,
    fun i' jj ↦ ⟨εn i' jj, (Finset.inf'_le (fun o : Fin ((i : ℕ) + 1) ⊕
      (Σ i' : Fin (i : ℕ), Fin ((i' : ℕ) + 1)) ↦ o.elim cc cn)
        (Finset.mem_univ (Sum.inr (⟨i', jj⟩ : Σ i' : Fin (i : ℕ), Fin ((i' : ℕ) + 1))))).trans_lt
          (hqn ⟨i', jj⟩ hq), hnest i' jj⟩⟩

/-- **The values of cones are representatives.** -/
theorem IsRepAt.of_isOver (hin : (i : ℕ) < n) (hf : ∀ i α, X.IsLinkFibre i α)
    (hr : IsRepAt p β i.succ s r) (hw : IsWalls i r)
    (hrL : (e, rL) ∈ fibreLink X i r.frame j) (hover : IsOver (r.addRadial k) e rL pt r')
    {c : ℝ} (hc : IsEncodeWidth p β i s.2 c) (ha : 0 ≤ a) (hac : a < c) :
    IsRepAt p β (j.castLE (Nat.succ_le_succ i.isLt.le))
      (Pi.single (radialCoord k i) a + (s.1 + pt), s.2) r' := by
  obtain ⟨ε, hε, hcol⟩ := hc.1 j
  have hv := hr.isVecAt_isOver hin hw hrL hover hcol ha (hac.trans hε)
  exact ⟨hv, hr.walls_isOver hin hf hw hrL hover hv ha fun i' jj ↦
    let ⟨ε', hε', hn⟩ := hc.2 i' jj
    ⟨ε', hac.trans hε', hn⟩⟩

/-- **Below a width the representatives over the points are the values of the cones.** -/
theorem isRepAt_iff_exists_isOver (hk : k ≤ n) (hf : ∀ i α, X.IsLinkFibre i α)
    {q : (Fin n → ℝ) × ExtSimplex l} {y : ℕ → ℝ} {c : ℝ}
    (hwidth : q ∈ boxFamily p.intervals → IsEncodeWidth p β i q c)
    (hyc : y (radialCoord k i) < c)
    {r'' : StratumRep (ofShape X) (j.castLE (Nat.succ_le_succ i.isLt.le))} :
    IsRepAt p β (j.castLE (Nat.succ_le_succ i.isLt.le)) (y, q) r'' ↔
      ∃ s r, IsRepAt p β i.succ (s, q) r ∧ ∃ e rL, (e, rL) ∈ fibreLink X i r.frame j ∧
        ∃ a pt, 0 ≤ a ∧ IsOver (r.addRadial k) e rL pt r'' ∧
          y = pt + Pi.single (radialCoord k i) a + s := by
  have hin : (i : ℕ) < n := i.isLt.trans_le hk
  constructor
  · intro hr''
    obtain ⟨ε, hε, hcol⟩ := (hwidth hr''.mem_box).1 j
    have hz₀ := (hr''.mem_strata_iff (frameComb (j : ℕ) r''.vec 0) _).2 ⟨0, rfl, rfl⟩
    obtain ⟨zS, hS, zE, hE, o, ho, a, b, ha, hb, hz₁, -, -⟩ :=
      (hcol _ (show y (radialCoord k i) < ε q from hyc.trans hε)).1 hz₀
    have hq' : q = zS.1.1.2 := congrArg Prod.snd hz₁
    have hy : y = Pi.single (radialCoord k i) a + o.1 := congrArg Prod.fst hz₁
    have hac : a < c := by
      have h0 : o.1 (radialCoord k i) = 0 := (tuple_walls_radial ho).1
      rwa [hy, Pi.add_apply, Pi.single_eq_same, h0, add_zero] at hyc
    obtain ⟨r, hr⟩ := exists_isRepAt_of_mem hS
    have hw := hr.isWalls hk (hf i _)
    have hproj : zE.1.2.2.proj = (labelOf X r).proj := by
      rw [hb]
      obtain ⟨a', -, hv⟩ := (hr.mem_strata_iff zS.1.2 zS.2).1 hS
      exact congrArg TotalSpace.proj hv
    obtain ⟨rL, hrL, -⟩ := exists_span_of_mem_link (hf i r.frame) hin hE hproj
      (U := (zE.1.1.2, 0)) rfl fun _ _ ↦ rfl
    obtain ⟨pt, _, hover₀⟩ := hw.exists_offset_isOver (X := ofShape X) hrL
    obtain ⟨r', hover⟩ := hw.exists_isOver (X' := ofShape X) hrL hover₀.offset
    obtain ⟨jj, hjj, -, hoff⟩ := hr.mem_walls_iff.1 hover.offset
    obtain rfl : jj = j := Fin.ext hjj
    have hpt : zS.1.1.1 + pt = o.1 := tuple_walls_point hoff ho rfl rfl
    have hR := hr.of_isOver hin hf hw hrL hover (hq' ▸ hwidth hr''.mem_box) ha hac
    rw [hpt, ← hy, ← hq'] at hR
    obtain ⟨g, rfl⟩ := (isRepAt_iff_exists_smul hR).1 hr''
    refine ⟨zS.1.1.1, r, by rw [hq']; exact hr, _, _, smul_mem_fibreLink X _ g hrL, a, pt, ha,
      IsOver.smul (j := ((jj.castLE (Nat.succ_le_succ i.isLt.le) : Fin (k + 1)) : ℕ))
        (hw.congr rfl rfl : IsWalls i (r.addRadial k)) hover g, ?_⟩
    rw [hy, ← hpt]
    abel
  · rintro ⟨s, r, hr, e, rL, hrL, a, pt, ha, hover, rfl⟩
    obtain ⟨hs, hpt⟩ := hr.radial_eq_zero hover.offset
    have hac : a < c := by
      rwa [Pi.add_apply, Pi.add_apply, Pi.single_eq_same, show s _ = 0 from hs, hpt, zero_add,
        add_zero] at hyc
    have h := hr.of_isOver hin hf (hr.isWalls hk (hf i _)) hrL hover (hwidth hr.mem_box) ha hac
    rwa [show pt + Pi.single (radialCoord k i) a + s =
      Pi.single (radialCoord k i) a + (s + pt) by abel]

/-- **The collars.**  Near a time and parameter of the box, where the radial coordinate is small
the representatives over the points of the part are the values of the cones. -/
theorem exists_collar_isRepAt (hk : k ≤ n) (hf : ∀ i α, X.IsLinkFibre i α)
    (p : X.Tuple m K l) (β : Fin m) (i : Fin k) {q₀ : (Fin n → ℝ) × ExtSimplex l}
    (hq₀ : q₀ ∈ boxFamily p.intervals) :
    ∃ c > 0, ∀ᶠ q in 𝓝 q₀, ∀ z : Ambient n × ConfigValue (ofShape X),
      z.1.2 = q.1 → codim z.2 ≤ i → z.1.1 (radialCoord k i) < c →
        ((∃ j r, z.2 = mkValue j r ∧ IsRepAt p β j (z.1.1, q) r) ↔
          z ∈ coneAt i {z | ∃ j r, z.2 = mkValue j r ∧ IsRepAt p β j (z.1.1, z.1.2, q.2) r}) := by
  obtain ⟨c, hc₀, hev⟩ := exists_isEncodeWidth p β i hq₀
  refine ⟨c, hc₀, hev.mono fun q hq ↦ ?_⟩
  rintro ⟨⟨y, t⟩, u⟩ (rfl : t = q.1) hcodim (hyc : y (radialCoord k i) < c)
  constructor
  · rintro ⟨j₀, r'', rfl, hr''⟩
    obtain ⟨j, rfl⟩ : ∃ j : Fin ((i : ℕ) + 1), j₀ = j.castLE (Nat.succ_le_succ i.isLt.le) :=
      ⟨⟨j₀, Nat.lt_succ_iff.2 hcodim⟩, Fin.ext rfl⟩
    obtain ⟨s, r, hr, e, rL, hrL, a, pt, ha, hover, hy⟩ :=
      (isRepAt_iff_exists_isOver hk hf hq hyc).1 hr''
    exact ⟨((s, q.1), mkValue i.succ r), ⟨i.succ, r, rfl, hr⟩, r, rfl, a, ha, j, e, rL, hrL, pt,
      r'', hover, Prod.ext (hy.trans (add_assoc _ _ _)) rfl, rfl⟩
  · rintro ⟨⟨⟨s, t⟩, u'⟩, ⟨j₁, r₁, hu', hr₁⟩, r, hu, a, ha, j, e, rL, hrL, pt, r', hover, hz₁,
      hz₂⟩
    obtain ⟨hy, ht⟩ := Prod.mk.inj hz₁
    obtain rfl : q.1 = t := ht
    obtain rfl : i.succ = j₁ := congrArg Sigma.fst (hu.symm.trans hu')
    have hr : IsRepAt p β i.succ (s, q) r :=
      (isRepAt_iff_exists_smul hr₁).2 (mkValue_eq_iff.1 (hu.symm.trans hu'))
    exact ⟨_, r', hz₂, (isRepAt_iff_exists_isOver hk hf hq hyc).2
      ⟨s, r, hr, e, rL, hrL, a, pt, ha, hover, hy.trans (add_assoc _ _ _).symm⟩⟩

/-- **The collars of encoded members**, with widths that are locally constant. -/
theorem hasCollars_encMembers (hk : k ≤ n) (hf : ∀ i α, X.IsLinkFibre i α)
    (p : X.Tuple m K l) : HasCollars (encMembers hk p) := by
  intro β i q hq
  obtain ⟨c, hc, hev⟩ := exists_collar_isRepAt hk hf p β i
    (show q ∈ boxFamily p.intervals from hq)
  refine ⟨c, hc, hev.mono fun q' hq' z h₁ h₂ h₃ ↦ ?_⟩
  rw [show memberStrata (encMembers hk p q'.2) β =
      {z | ∃ j r, z.2 = mkValue j r ∧ IsRepAt p β j (z.1.1, z.1.2, q'.2) r} from
    Set.ext (mem_memberStrata_encMembers hk q'.2)]
  have h := hq' z h₁ h₂ h₃
  obtain ⟨t, s⟩ := q'
  obtain rfl : z.1.2 = t := h₁
  exact h

end CobordismSingularities.Structured.Excision
