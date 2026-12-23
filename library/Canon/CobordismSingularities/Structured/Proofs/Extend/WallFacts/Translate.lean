import Canon.CobordismSingularities.Structured.Proofs.Extend.WallFacts

/-!
# The identification of a wall along a deeper radial coordinate

Near the wall of codimension `i + 1` the identification of the wall of a smaller codimension
moves with its point along the radial coordinate of codimension `i + 1`, as it agrees with the
identification inside the link there.

## Main results

* `CobordismSingularities.Extend.exists_linkWall_of_isLinkFibre`: the identifications inside
  link fibres are defined everywhere.
* `CobordismSingularities.Extend.exists_mem_setCoord`, `wallFun_setCoord`: setting the deeper
  radial coordinate in an exact collar.
-/

open Bundle Function HigherBord Set

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m l : ℕ} {K : Fin n → ℕ} {X : StructuredShape n k} {i : Fin k} {i' : Fin (i : ℕ)}
  {j : Fin ((i' : ℕ) + 1)} {β : Fin m}

/-- In a link fibre the identification of the wall is defined at every vector of the deeper
stratum and every vector of the link at its label. -/
theorem exists_linkWall_of_isLinkFibre (h : ∀ α, X.IsLinkFibre i α) :
    ∀ eS ∈ X.link i i'.succ, ∀ e' : PointVector,
      (eS.2.proj, e') ∈ X.linkVectors (i'.castLE i.isLt.le) j →
        ∃ y, (((eS.1.2.2.proj, eS.1.1), e'), y) ∈ X.linkWall i i' j := by
  intro eS hS e' he
  obtain ⟨α, hα⟩ := exists_frame (i := i) (X.bundle i.succ) eS.1.2.2.proj
  obtain ⟨v, hv⟩ := mk_repr_symm_repr (α := α) hα.symm
  let z : (X.truncate i i.isLt.le).Graph i'.succ 0 :=
    (((eS.1.1.1, (Collar.sliceTime n i, ExtSimplex.vertex 0)),
      (eS.1.1.2, linkDirection n i eS.1.2.1 v)), eS.2)
  have hz : z ∈ X.frameCylinder i α i'.succ := by
    refine ⟨Collar.sliceTime_mem_box i _, fun d hd => if_neg hd.ne, _, v, rfl, ?_⟩
    show ((eS.1.1, (eS.1.2.1, _)), eS.2) ∈ X.link i i'.succ
    rw [← hv]
    exact hS
  obtain ⟨zE, hE, hzE⟩ := he
  obtain ⟨ι, hW, -⟩ := (h α).2.2.1 i' j (0 : Fin 1)
  have hdom : (z.1, e') ∈
      (X.truncate i i.isLt.le).wallDomain i' j (X.frameCylinder i α i'.succ) :=
    ⟨z, hz, zE, hE, congrArg Prod.fst hzE, Prod.ext rfl (congrArg Prod.snd hzE).symm⟩
  change X.frameWalls i α i' j = _ at hW
  have hmem : ((z.1, e'), ι (z.1, e')) ∈ X.frameWalls i α i' j := by
    rw [hW]
    exact ⟨_, hdom, rfl⟩
  refine ⟨ι (z.1, e'), ?_⟩
  rw [← hα]
  exact hmem.2.2

/-- A vector of a stratum with its coordinate `r` set to `a` in the point and `b` in the vector. -/
def setCoord (r : ℕ) (a b : ℝ) (y : FamilyVector n l) : FamilyVector n l :=
  ((update y.1.1 r a, y.1.2), (update y.2.1 r b, y.2.2))

/-- Adding a multiple of a coordinate vector to a sequence vanishing there sets the coordinate. -/
theorem single_add_eq_update {r : ℕ} {y : ℕ → ℝ} (hy : y r = 0) (a : ℝ) :
    Pi.single r a + y = update y r a := by
  funext q
  rcases eq_or_ne q r with rfl | hq
  · simp [hy]
  · simp [hq]

/-- In an exact collar a vector of the stratum stays one, with the same label, when the radial
coordinate of the collar of its point and vector is set. -/
theorem exists_mem_setCoord (p : X.Tuple m K l) (i : Fin k) (i' : Fin (i : ℕ)) (β : Fin m)
    (hreg : IsRegularLink X i i'.succ) {ε : (Fin n → ℝ) × ExtSimplex l → ℝ}
    (hcol : X.IsCollared i i'.succ ε (p.strata i.succ β)
      (p.strata (i'.succ.castLE (Nat.succ_le_succ i.isLt.le)) β) (p.walls i i'.succ β))
    {zS' : X.Graph (i'.succ.castLE (Nat.succ_le_succ i.isLt.le)) l}
    (hS' : zS' ∈ p.strata (i'.succ.castLE (Nat.succ_le_succ i.isLt.le)) β)
    (h1 : zS'.1.1.1 (radialCoord k i) < ε zS'.1.1.2) (a b : ℝ) (ha : 0 ≤ a)
    (ha2 : a < ε zS'.1.1.2) :
    ∃ z ∈ p.strata (i'.succ.castLE (Nat.succ_le_succ i.isLt.le)) β,
      z.1 = setCoord (radialCoord k i) a b zS'.1 ∧ z.2.proj = zS'.2.proj := by
  obtain ⟨zS, hS, eS, heS, y, hy, a₀, b₀, ha₀, hb₀, ept, evec, eval⟩ := (hcol zS' h1).1 hS'
  obtain ⟨hys, hyv⟩ := mem_walls_iff.1 hy
  obtain ⟨-, -, hy1, hy2⟩ := wallFun_proj hys
  rw [hyv] at hy1 hy2
  have htime : zS'.1.1.2 = zS.1.1.2 := (congrArg Prod.snd ept :)
  obtain ⟨v, hv⟩ := hreg.full eS heS b zS.2 (by rw [hb₀])
  have hproj : v.proj = eS.2.proj := hreg.proj_eq _ hv _ heS (by rw [hb₀]) rfl
  let z'' : X.Graph (i'.succ.castLE (Nat.succ_le_succ i.isLt.le)) l :=
    (((Pi.single (radialCoord k i) a + y.1, zS.1.1.2),
      (Pi.single (radialCoord k i) b + y.2, zS.1.2.2)), v)
  refine ⟨z'', (hcol z'' ?_).2 ⟨zS, hS, _, hv, y, hy, a, b, ha, rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
  · show (Pi.single (radialCoord k i) a : ℕ → ℝ) (radialCoord k i) + y.1 (radialCoord k i) <
      ε zS.1.1.2
    rw [Pi.single_eq_same, hy1, add_zero, ← htime]
    exact ha2
  · refine Eq.symm (Prod.ext (Prod.ext ?_ htime) (Prod.ext ?_ (congrArg Prod.snd evec :)))
    · show update zS'.1.1.1 _ a = Pi.single (radialCoord k i) a + y.1
      rw [show zS'.1.1.1 = Pi.single (radialCoord k i) a₀ + y.1 from congrArg Prod.fst ept,
        single_add_eq_update hy1, single_add_eq_update hy1, update_idem]
    · show update zS'.1.2.1 _ b = Pi.single (radialCoord k i) b + y.2
      rw [show zS'.1.2.1 = Pi.single (radialCoord k i) b₀ + y.2 from congrArg Prod.fst evec,
        single_add_eq_update hy2, single_add_eq_update hy2, update_idem]
  · exact hproj.trans (congrArg TotalSpace.proj eval).symm

/-- In an exact collar with exact nesting the identification of the wall of codimension `i' + 1`
commutes with setting the radial coordinate of codimension `i + 1`. -/
theorem wallFun_setCoord (p : X.Tuple m K l) (i : Fin k) (i' : Fin (i : ℕ))
    (j : Fin ((i' : ℕ) + 1)) (β : Fin m) (hreg : IsRegularLink X i i'.succ)
    (hw : ∀ eS ∈ X.link i i'.succ, ∀ e' : PointVector,
      (eS.2.proj, e') ∈ X.linkVectors (i'.castLE i.isLt.le) j →
        ∃ y, (((eS.1.2.2.proj, eS.1.1), e'), y) ∈ X.linkWall i i' j)
    {εc εn : (Fin n → ℝ) × ExtSimplex l → ℝ}
    (hcol : X.IsCollared i i'.succ εc (p.strata i.succ β)
      (p.strata (i'.succ.castLE (Nat.succ_le_succ i.isLt.le)) β) (p.walls i i'.succ β))
    (hnest : X.IsNested i i' j εn (p.strata i.succ β)
      (p.walls i (j.castLE (Nat.succ_le_succ i'.isLt.le)) β) (p.walls i i'.succ β)
      (p.walls (i'.castLE i.isLt.le) j β))
    (hnpos : ∀ q ∈ boxFamily p.intervals, 0 < εn q)
    {q : FamilyVector n l × PointVector} (hq : q ∈ wallSource p (i'.castLE i.isLt.le) j β)
    (hlt : q.1.1.1 (radialCoord k i) < min (εc q.1.1.2) (εn q.1.1.2)) (a b : ℝ) (ha : 0 ≤ a)
    (ha1 : a < min (εc q.1.1.2) (εn q.1.1.2)) :
    (setCoord (radialCoord k i) a b q.1, q.2) ∈ wallSource p (i'.castLE i.isLt.le) j β ∧
      wallFun p (i'.castLE i.isLt.le) j β (setCoord (radialCoord k i) a b q.1, q.2) =
        (update (wallFun p (i'.castLE i.isLt.le) j β q).1 (radialCoord k i) a,
          update (wallFun p (i'.castLE i.isLt.le) j β q).2 (radialCoord k i) b) := by
  obtain ⟨zS', hS', e1, hv'⟩ := mem_wallSource_iff.1 hq
  obtain ⟨h1, hh1⟩ := lt_min_iff.1 hlt
  obtain ⟨ha2, ha3⟩ := lt_min_iff.1 ha1
  rw [← e1] at h1 hh1 ha2 ha3 ⊢
  obtain ⟨zS, hS, eS, heS, y, hy, a₀, b₀, ha₀, hb₀, ept, evec, eval⟩ := (hcol zS' h1).1 hS'
  obtain ⟨hys, hyv⟩ := mem_walls_iff.1 hy
  obtain ⟨-, -, hy1, hy2⟩ := wallFun_proj hys
  rw [hyv] at hy1 hy2
  have htime : zS'.1.1.2 = zS.1.1.2 := (congrArg Prod.snd ept :)
  have hr1 : zS'.1.1.1 (radialCoord k i) = a₀ := by
    rw [show zS'.1.1.1 = Pi.single (radialCoord k i) a₀ + y.1 from congrArg Prod.fst ept]
    simp [hy1]
  obtain ⟨v, hv⟩ := hreg.full eS heS b zS.2 (by rw [hb₀])
  let z'' : X.Graph (i'.succ.castLE (Nat.succ_le_succ i.isLt.le)) l :=
    (((Pi.single (radialCoord k i) a + y.1, zS.1.1.2),
      (Pi.single (radialCoord k i) b + y.2, zS.1.2.2)), v)
  have hset : setCoord (radialCoord k i) a b zS'.1 = z''.1 := by
    refine Prod.ext (Prod.ext ?_ htime) (Prod.ext ?_ (congrArg Prod.snd evec :))
    · show update zS'.1.1.1 _ a = Pi.single (radialCoord k i) a + y.1
      rw [show zS'.1.1.1 = Pi.single (radialCoord k i) a₀ + y.1 from congrArg Prod.fst ept,
        single_add_eq_update hy1, single_add_eq_update hy1, update_idem]
    · show update zS'.1.2.1 _ b = Pi.single (radialCoord k i) b + y.2
      rw [show zS'.1.2.1 = Pi.single (radialCoord k i) b₀ + y.2 from congrArg Prod.fst evec,
        single_add_eq_update hy2, single_add_eq_update hy2, update_idem]
  obtain ⟨z, hz, hz1, hz2⟩ := exists_mem_setCoord p i i' β hreg hcol hS' h1 a b ha ha2
  have hq₁ : (z''.1, q.2) ∈ wallSource p (i'.castLE i.isLt.le) j β :=
    mem_wallSource_iff.2 ⟨z, hz, hz1.trans hset, by rw [hz2]; exact hv'⟩
  rw [hset]
  refine ⟨hq₁, ?_⟩
  obtain ⟨y', hy'⟩ := hw eS heS q.2 (by rw [← eval]; exact hv')
  rw [show eS.1.2.2.proj = zS.2.proj by rw [hb₀]] at hy'
  have key : ∀ (c d : ℝ) (e : PointVector × (ℝ × (X.bundle i.succ).Total))
      (w : (X.bundle (i'.succ.castLE (Nat.succ_le_succ i.isLt.le))).Total) (out : PointVector),
      (e, w) ∈ X.link i i'.succ → e = (eS.1.1, (d, zS.2)) → 0 ≤ c → c < εn zS.1.1.2 →
      ((((Pi.single (radialCoord k i) c + y.1, zS.1.1.2),
          (Pi.single (radialCoord k i) d + y.2, zS.1.2.2)), q.2), out) ∈
            p.walls (i'.castLE i.isLt.le) j β →
      ((zS.1, (Pi.single (radialCoord i i') 0 + y'.1, Pi.single (radialCoord i i') 0 + y'.2)),
        (Pi.single (radialCoord k i') 0 + out.1 - Pi.single (radialCoord k i) c,
          Pi.single (radialCoord k i') 0 + out.2 - Pi.single (radialCoord k i) d)) ∈
          p.walls i (j.castLE (Nat.succ_le_succ i'.isLt.le)) β := by
    intro c d e w out he hee hc hc1 hout
    subst hee
    exact hnest zS hS _ he y q.2 out y' c 0 d 0 hc hc1 le_rfl (hnpos _ (p.subset_box i.succ β hS))
      rfl hy hout hy'
  have hzero : zS'.1 = ((Pi.single (radialCoord k i) a₀ + y.1, zS.1.1.2),
      (Pi.single (radialCoord k i) b₀ + y.2, zS.1.2.2)) := Prod.ext ept evec
  have hw0 := key a₀ b₀ eS.1 eS.2 (wallFun p (i'.castLE i.isLt.le) j β q) heS
    (Prod.ext rfl hb₀) ha₀ (by rw [← htime, ← hr1]; exact hh1) (by
      rw [← hzero, e1]
      exact mem_walls_iff.2 ⟨hq, rfl⟩)
  have hw1 := key a b _ v (wallFun p (i'.castLE i.isLt.le) j β (z''.1, q.2)) hv rfl ha
    (by rw [← htime]; exact ha3) (mem_walls_iff.2 ⟨hq₁, rfl⟩)
  have heq := (mem_walls_iff.1 hw0).2.symm.trans (mem_walls_iff.1 hw1).2
  have hmem : radialCoord k i ∈ stratumCoords k (((i'.castLE i.isLt.le : Fin k) : ℕ) + 1) := by
    left
    have := i'.isLt
    have := i.isLt
    simp only [Fin.val_castLE, radialCoord]
    omega
  obtain ⟨p1, p2, -, -⟩ := wallFun_proj hq
  have hq0r : (wallFun p (i'.castLE i.isLt.le) j β q).1 (radialCoord k i) = a₀ ∧
      (wallFun p (i'.castLE i.isLt.le) j β q).2 (radialCoord k i) = b₀ := by
    constructor
    · have := congrFun p1 (radialCoord k i)
      rw [indicator_of_mem hmem] at this
      rw [this, ← e1, hr1]
    · have := congrFun p2 (radialCoord k i)
      rw [indicator_of_mem hmem] at this
      rw [this, ← e1, show zS'.1.2.1 = Pi.single (radialCoord k i) b₀ + y.2 from
        congrArg Prod.fst evec]
      simp [hy2]
  refine Prod.ext (funext fun c => ?_) (funext fun c => ?_)
  · have hc := congrFun (congrArg Prod.fst heq) c
    simp only [Pi.sub_apply, Pi.single_zero, zero_add] at hc
    rcases eq_or_ne c (radialCoord k i) with rfl | hne
    · simp only [Pi.single_eq_same, hq0r.1] at hc
      simp only [update_self]
      linarith
    · simp only [Pi.single_eq_of_ne hne, sub_zero] at hc
      simp only [update_of_ne hne]
      exact hc.symm
  · have hc := congrFun (congrArg Prod.snd heq) c
    simp only [Pi.sub_apply, Pi.single_zero, zero_add] at hc
    rcases eq_or_ne c (radialCoord k i) with rfl | hne
    · simp only [Pi.single_eq_same, hq0r.2] at hc
      simp only [update_self]
      linarith
    · simp only [Pi.single_eq_of_ne hne, sub_zero] at hc
      simp only [update_of_ne hne]
      exact hc.symm

end CobordismSingularities.Extend
