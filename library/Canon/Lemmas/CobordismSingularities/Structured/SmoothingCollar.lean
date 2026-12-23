import Canon.CobordismSingularities.Structured.Smoothing
import Canon.Lemmas.CobordismSingularities.Structured.LinkValues

/-!
# Collars of the fibres and of the moved fibres

Over one parameter, where a radial coordinate of a fibre is small its strata are invariant under
moves of that coordinate, and where it is small in the moved fibre a point is the moved image of a
point of the wall, moved along the coordinate; a vector at a point so moved comes from a vector of
the fibre with the same image in the bundle of the stratum.

## Main results

* `StructuredSingularityDatum.update_mem_linkVectors`: the collar of a fibre.
* `StructuredSingularityDatum.exists_update_of_mem_smoothing`: the collar of the moved fibre.
* `StructuredSingularityDatum.exists_wall_of_radial_lt`: every point near the wall is of that kind.
-/

open Bundle HigherBord

namespace CobordismSingularities.StructuredSingularityDatum

variable {n k l : ℕ} (X : StructuredSingularityDatum n (k + 1)) {β : C(ExtSimplex l, X.TopFrame)}
  {S : SmoothingGraph k l} (i : Fin k) (j : Fin ((i : ℕ) + 1)) {s : ExtSimplex l} {ε₀ ε₁ : ℝ}

/-- The graph of a move contains exactly one image of every vector of its domain, and no other
vector. -/
theorem exists_mem_iff_of_isSmoothingMap {D : Set (ExtSimplex l × PointVector)}
    {G : Set ((ExtSimplex l × PointVector) × PointVector)} (h : IsSmoothingMap k D G) :
    (∀ p, (∃ y, (p, y) ∈ G) ↔ p ∈ D) ∧ ∀ p y y', (p, y) ∈ G → (p, y') ∈ G → y = y' := by
  obtain ⟨σ, rfl, -⟩ := h
  refine ⟨fun p => ⟨?_, fun hp => ⟨σ p, p, hp, rfl⟩⟩, ?_⟩
  · rintro ⟨y, q, hq, he⟩
    have h0 : q = p := congrArg Prod.fst he
    exact h0 ▸ hq
  · rintro p y y' ⟨q, -, hq⟩ ⟨q', -, hq'⟩
    obtain rfl : q = p := congrArg Prod.fst hq
    obtain rfl : q' = q := congrArg Prod.fst hq'
    exact (congrArg Prod.snd hq :).symm.trans (congrArg Prod.snd hq' :)

/-- Where the radial coordinate of codimension `i + 1` of a fibre is less than the width of its
collar, the vectors of the stratum stay ones of the stratum when that coordinate of the point is
moved inside the collar and that of the vector to anything. -/
theorem update_mem_linkVectors
    (hcol : (X.toStructuredShape.truncate k (Nat.le_succ k)).IsCollared i j (fun _ => ε₀)
      (X.toStructuredShape.frameCylinder (Fin.last k) (β s) i.succ)
      (X.toStructuredShape.frameCylinder (Fin.last k) (β s)
        (j.castLE (Nat.succ_le_succ i.isLt.le)))
      (X.toStructuredShape.frameWalls (Fin.last k) (β s) i j))
    {e : PointVector}
    (he : ((β s).proj, e) ∈
      X.toStructuredShape.linkVectors (Fin.last k) (j.castLE (Nat.succ_le_succ i.isLt.le)))
    (hr : e.1 (radialCoord k i) < ε₀) {a : ℝ} (ha : 0 ≤ a) (haε : a < ε₀) (b' : ℝ) :
    ((β s).proj, ((Function.update e.1 (radialCoord k i) a,
      Function.update e.2 (radialCoord k i) b') : PointVector)) ∈
      X.toStructuredShape.linkVectors (Fin.last k) (j.castLE (Nat.succ_le_succ i.isLt.le)) := by
  obtain ⟨⟨⟨e', b, wtot⟩, y⟩, hl, he'⟩ := he
  obtain ⟨x, w⟩ := wtot
  obtain ⟨rfl, rfl⟩ : (β s).proj = x ∧ e = e' :=
    ⟨(congrArg Prod.fst he').symm, (congrArg Prod.snd he').symm⟩
  obtain ⟨t, hh, ht⟩ := exists_mem_boxFamily_linkIntervals n k
  let s₀ : ExtSimplex 0 := ⟨fun _ => 1, by simp⟩
  have hz := (X.mem_frameCylinder_iff (Fin.last k) (j.castLE (Nat.succ_le_succ i.isLt.le)) (β s)
    (ht s₀) hh e b ((β s).basis.repr w) y).2
    ((congrArg (fun v => ((e, (b, (⟨(β s).proj, v⟩ : X.topBundle.Total))), y) ∈
        X.link (Fin.last k) (j.castLE (Nat.succ_le_succ i.isLt.le)))
      (LinearIsometryEquiv.symm_apply_apply (β s).basis.repr w)).mpr hl)
  obtain ⟨zS, hS, zE, hE, p, hp, a₀, b₀, -, hv, h1, h2, h3⟩ := (hcol _ hr).1 hz
  obtain ⟨ι, hW, -, -, hproj, -⟩ := (X.isLink (Fin.last k) (β s)).2.2.1 i j 0
  obtain ⟨hp0, hp0'⟩ : p.1 (radialCoord k i) = 0 ∧ p.2 (radialCoord k i) = 0 := by
    have hp' := hp
    rw [show X.toStructuredShape.frameWalls (Fin.last k) (β s) i j = _ from hW] at hp'
    obtain ⟨q, hq, hq'⟩ := hp'
    exact (show ι q = p from congrArg Prod.snd hq') ▸ (hproj q hq).2.2
  obtain ⟨⟨e'', b₁, wS⟩, yE⟩ := zE
  obtain ⟨rfl, rfl⟩ : b₁ = b₀ ∧ wS = zS.2 := Prod.ext_iff.1 (hv :)
  obtain ⟨y', hy'⟩ := (X.exists_link_value (i.castSucc) j hE b' zS.2.2)
  have hz' : ((((Pi.single (radialCoord k i) a + p.1, zS.1.1.2),
      (Pi.single (radialCoord k i) b' + p.2, zS.1.2.2)), y') :
        (X.toStructuredShape.truncate k (Nat.le_succ k)).Graph
          (j.castLE (Nat.succ_le_succ i.isLt.le)) 0) ∈
      X.toStructuredShape.frameCylinder (Fin.last k) (β s)
        (j.castLE (Nat.succ_le_succ i.isLt.le)) := by
    refine (hcol _ ?_).2 ⟨zS, hS, _, hy', p, hp, a, b', ha, rfl, rfl, rfl, rfl⟩
    simpa [hp0] using haε
  obtain ⟨-, -, b₂, v₂, -, hl₂⟩ := hz'
  refine ⟨_, hl₂, Prod.ext rfl (Prod.ext ?_ ?_)⟩
  · show Pi.single (radialCoord k i) a + p.1 = Function.update e.1 (radialCoord k i) a
    rw [show e.1 = Pi.single (radialCoord k i) a₀ + p.1 from congrArg Prod.fst h1]
    funext c
    by_cases hc : c = radialCoord k i
    · subst hc; simp [hp0]
    · simp [hc]
  · show Pi.single (radialCoord k i) b' + p.2 = Function.update e.2 (radialCoord k i) b'
    rw [show e.2 = Pi.single (radialCoord k i) b₁ + p.2 from congrArg Prod.fst h2]
    funext c
    by_cases hc : c = radialCoord k i
    · subst hc; simp [hp0']
    · simp [hc]

/-- The moved image of a vector of the wall is one of the wall of the moved fibre; moved along
the radial coordinate it is the moved image of a vector with the image in the bundle of the
stratum that the fibre gives at the vector moved likewise. -/
theorem exists_update_of_mem_smoothing (hmap : ∀ j, IsSmoothingMap k (X.smoothingDomain β j) (S j))
    (hwall : IsWallMap k i (X.below.toStructuredShape.wallDomain i j
      (X.smoothedCylinder β S i.succ)) (X.smoothedWalls β S i j))
    {t : Fin n → ℝ} (ht : (t, s) ∈ boxFamily (linkIntervalsOver n k l))
    (ht₀ : ∀ s₀, (t, s₀) ∈ boxFamily (linkIntervals n k))
    (hh : ∀ d : Fin n, (d : ℕ) < k → t d = 1 / 2)
    (hcol : (X.toStructuredShape.truncate k (Nat.le_succ k)).IsCollared i j (fun _ => ε₀)
      (X.toStructuredShape.frameCylinder (Fin.last k) (β s) i.succ)
      (X.toStructuredShape.frameCylinder (Fin.last k) (β s)
        (j.castLE (Nat.succ_le_succ i.isLt.le)))
      (X.toStructuredShape.frameWalls (Fin.last k) (β s) i j))
    {ε : (Fin n → ℝ) × ExtSimplex l → ℝ} (hε : ε₁ ≤ ε (t, s))
    (hcol' : X.below.toStructuredShape.IsCollared i j ε (X.smoothedCylinder β S i.succ)
      (X.smoothedCylinder β S (j.castLE (Nat.succ_le_succ i.isLt.le))) (X.smoothedWalls β S i j))
    {e p : PointVector} (hep : ((s, e), p) ∈ S (j.castLE (Nat.succ_le_succ i.isLt.le)))
    (he1 : e.1 (radialCoord k i) = 0) (he2 : e.2 (radialCoord k i) = 0)
    {a : ℝ} (ha : 0 ≤ a) (ha₀ : a < ε₀) (ha₁ : a < ε₁) (b' b : ℝ)
    (v : EuclideanSpace ℝ (Fin (n - (k + 1))))
    {y : (X.bundle ((j.castLE (Nat.succ_le_succ i.isLt.le)).castLE
      (Nat.succ_le_succ (Nat.le_succ k)))).Total}
    (hy : ((((Function.update e.1 (radialCoord k i) a, Function.update e.2 (radialCoord k i) b') :
        PointVector), (b, (⟨(β s).proj, (β s).basis.repr.symm v⟩ : X.topBundle.Total))), y) ∈
      X.link (Fin.last k) (j.castLE (Nat.succ_le_succ i.isLt.le))) :
    p.1 (radialCoord k i) = 0 ∧ p.2 (radialCoord k i) = 0 ∧
    ∃ e₁ : PointVector,
      ((s, e₁), (Function.update p.1 (radialCoord k i) a, Function.update p.2 (radialCoord k i) b'))
          ∈ S (j.castLE (Nat.succ_le_succ i.isLt.le)) ∧
        ((e₁, (b, (⟨(β s).proj, (β s).basis.repr.symm v⟩ : X.topBundle.Total))), y) ∈
          X.link (Fin.last k) (j.castLE (Nat.succ_le_succ i.isLt.le)) := by
  let s₀ : ExtSimplex 0 := ⟨fun _ => 1, by simp⟩
  have hz := (X.mem_frameCylinder_iff (Fin.last k) (j.castLE (Nat.succ_le_succ i.isLt.le)) (β s)
    (ht₀ s₀) hh _ b v y).2 hy
  obtain ⟨zS, hS, zE, hE, w, hw, a₀, b₀, -, hv, h1, h2, h3⟩ :=
    (hcol _ (by simpa using ha₀)).1 hz
  obtain ⟨ι, hW, -, -, hproj, -⟩ := (X.isLink (Fin.last k) (β s)).2.2.1 i j 0
  obtain ⟨hw0, hw0'⟩ : w.1 (radialCoord k i) = 0 ∧ w.2 (radialCoord k i) = 0 := by
    have hw' := hw
    rw [show X.toStructuredShape.frameWalls (Fin.last k) (β s) i j = _ from hW] at hw'
    obtain ⟨q, hq, hq'⟩ := hw'
    exact (show ι q = w from congrArg Prod.snd hq') ▸ (hproj q hq).2.2
  have h1' : Function.update e.1 (radialCoord k i) a = Pi.single (radialCoord k i) a₀ + w.1 :=
    congrArg Prod.fst h1
  have h2' : Function.update e.2 (radialCoord k i) b' = Pi.single (radialCoord k i) b₀ + w.2 :=
    congrArg Prod.fst h2
  obtain rfl : a = a₀ := by simpa [hw0] using congrFun h1' (radialCoord k i)
  obtain rfl : b' = b₀ := by simpa [hw0'] using congrFun h2' (radialCoord k i)
  obtain rfl : w = e := by
    refine Prod.ext (funext fun c => ?_) (funext fun c => ?_) <;> by_cases hc : c = radialCoord k i
    · subst hc; rw [hw0, he1]
    · simpa [hc] using (congrFun h1' c).symm
    · subst hc; rw [hw0', he2]
    · simpa [hc] using (congrFun h2' c).symm
  have htime : zS.1.1.2.1 = t := (congrArg (fun z => z.2.1) h1).symm
  have hvec : zS.1.2.2 = linkDirection n k b v := (congrArg (fun z => z.2) h2).symm
  obtain ⟨-, -, bS, vS, hvS, hlS⟩ := hS
  obtain ⟨rfl, rfl⟩ := linkDirection_inj X.length_le (hvec.symm.trans hvS)
  obtain ⟨-, -, hlw⟩ := hw
  obtain ⟨pS, hpS⟩ := ((exists_mem_iff_of_isSmoothingMap (hmap i.succ)).1
    (s, (zS.1.1.1, zS.1.2.1))).2 ⟨_, hlS, rfl⟩
  let zS' : X.below.toStructuredShape.Graph i.succ l :=
    (((pS.1, (t, s)), (pS.2, linkDirection n k b v)), zS.2)
  have hS' : zS' ∈ X.smoothedCylinder β S i.succ := ⟨ht, hh, _, hpS, b, v, rfl, hlS⟩
  have hW' : ((zS'.1, zE.1.1), p) ∈ X.smoothedWalls β S i j := by
    refine ⟨ht, fun d hd => ⟨hh d hd, ?_⟩, _, _, hpS, hlw, hep⟩
    show linkDirection n k b v d = 0
    rw [linkDirection, dif_neg (by omega), if_neg (by omega)]
  obtain ⟨hp0, hp0'⟩ : p.1 (radialCoord k i) = 0 ∧ p.2 (radialCoord k i) = 0 := by
    obtain ⟨ι', hW'', -, -, hproj', -⟩ := hwall
    have := hW'
    rw [hW''] at this
    obtain ⟨q, hq, hq'⟩ := this
    exact (show ι' q = p from congrArg Prod.snd hq') ▸ (hproj' q hq).2.2
  have hz' : ((((Function.update p.1 (radialCoord k i) a, (t, s)),
      (Function.update p.2 (radialCoord k i) b', linkDirection n k b v)), y) :
        X.below.toStructuredShape.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) l) ∈
      X.smoothedCylinder β S (j.castLE (Nat.succ_le_succ i.isLt.le)) := by
    refine (hcol' _ ?_).2 ⟨zS', hS', zE, hE, p, hW', a, b', ha, hv, ?_, ?_, h3⟩
    · simpa using ha₁.trans_le hε
    all_goals
      refine Prod.ext (funext fun c => ?_) rfl
      by_cases hc : c = radialCoord k i
      · subst hc; simp [hp0, hp0']
      · simp [hc]
  obtain ⟨-, -, e₁, he₁, b₁, v₁, hv₁, hl₁⟩ := hz'
  obtain ⟨rfl, rfl⟩ := linkDirection_inj X.length_le hv₁
  exact ⟨hp0, hp0', e₁, he₁, hl₁⟩

/-- Every vector of the moved fibre where the radial coordinate is less than the width of its
collar is the moved image of one of the wall, moved along that coordinate. -/
theorem exists_wall_of_radial_lt (hmap : ∀ j, IsSmoothingMap k (X.smoothingDomain β j) (S j))
    (hwall : IsWallMap k i (X.below.toStructuredShape.wallDomain i j
      (X.smoothedCylinder β S i.succ)) (X.smoothedWalls β S i j))
    {t : Fin n → ℝ} (ht : (t, s) ∈ boxFamily (linkIntervalsOver n k l))
    (hh : ∀ d : Fin n, (d : ℕ) < k → t d = 1 / 2)
    {ε : (Fin n → ℝ) × ExtSimplex l → ℝ}
    (hcol' : X.below.toStructuredShape.IsCollared i j ε (X.smoothedCylinder β S i.succ)
      (X.smoothedCylinder β S (j.castLE (Nat.succ_le_succ i.isLt.le))) (X.smoothedWalls β S i j))
    {e p : PointVector} (hep : ((s, e), p) ∈ S (j.castLE (Nat.succ_le_succ i.isLt.le)))
    (hr : p.1 (radialCoord k i) < ε (t, s)) :
    0 ≤ p.1 (radialCoord k i) ∧ ∃ e₀ p₀ : PointVector,
      ((s, e₀), p₀) ∈ S (j.castLE (Nat.succ_le_succ i.isLt.le)) ∧
      e₀.1 (radialCoord k i) = 0 ∧ e₀.2 (radialCoord k i) = 0 ∧
      p = (Function.update p₀.1 (radialCoord k i) (p.1 (radialCoord k i)),
        Function.update p₀.2 (radialCoord k i) (p.2 (radialCoord k i))) := by
  obtain ⟨⟨⟨e', b₁, wtot⟩, y₁⟩, hl, he'⟩ :=
    ((exists_mem_iff_of_isSmoothingMap (hmap _)).1 (s, e)).1 ⟨p, hep⟩
  obtain ⟨x, w⟩ := wtot
  obtain ⟨rfl, rfl⟩ : (β s).proj = x ∧ e = e' :=
    ⟨(congrArg Prod.fst he').symm, (congrArg Prod.snd he').symm⟩
  have hz : ((((p.1, (t, s)), (p.2, linkDirection n k b₁ ((β s).basis.repr w))), y₁) :
      X.below.toStructuredShape.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) l) ∈
      X.smoothedCylinder β S (j.castLE (Nat.succ_le_succ i.isLt.le)) :=
    ⟨ht, hh, e, hep, b₁, _, rfl,
      (congrArg (fun v => ((e, (b₁, (⟨(β s).proj, v⟩ : X.topBundle.Total))), y₁) ∈
          X.link (Fin.last k) (j.castLE (Nat.succ_le_succ i.isLt.le)))
        (LinearIsometryEquiv.symm_apply_apply (β s).basis.repr w)).mpr hl⟩
  obtain ⟨zS, hS, zE, hE, q, hq, a, b, ha, hv, h1, h2, h3⟩ := (hcol' _ hr).1 hz
  obtain ⟨hq0, hq0'⟩ : q.1 (radialCoord k i) = 0 ∧ q.2 (radialCoord k i) = 0 := by
    obtain ⟨ι', hW'', -, -, hproj', -⟩ := hwall
    have := hq
    rw [hW''] at this
    obtain ⟨q', hq', hq''⟩ := this
    exact (show ι' q' = q from congrArg Prod.snd hq'') ▸ (hproj' q' hq').2.2
  have h1' : p.1 = Pi.single (radialCoord k i) a + q.1 := congrArg Prod.fst h1
  have h2' : p.2 = Pi.single (radialCoord k i) b + q.2 := congrArg Prod.fst h2
  have hs : zS.1.1.2.2 = s := (congrArg (fun z => z.2.2) h1).symm
  obtain ⟨-, hdir, eS, e₀, hpS, hlw, hqS⟩ := hq
  rw [hs] at hpS hlw hqS
  obtain ⟨ι, hW, -, -, hproj, -⟩ := (X.isLink (Fin.last k) (β s)).2.2.1 i j 0
  obtain ⟨he0, he0'⟩ : e₀.1 (radialCoord k i) = 0 ∧ e₀.2 (radialCoord k i) = 0 := by
    obtain ⟨t', hh', ht'⟩ := exists_mem_boxFamily_linkIntervals n k
    have hmem : ((((eS.1, (t', (⟨fun _ => 1, by simp⟩ : ExtSimplex 0))), (eS.2, 0)), zE.1.1),
        e₀) ∈ X.toStructuredShape.frameWalls (Fin.last k) (β s) i j :=
      ⟨ht' _, fun d hd => ⟨hh' d hd, rfl⟩, hlw⟩
    rw [show X.toStructuredShape.frameWalls (Fin.last k) (β s) i j = _ from hW] at hmem
    obtain ⟨q', hq', hq''⟩ := hmem
    exact (show ι q' = e₀ from congrArg Prod.snd hq'') ▸ (hproj q' hq').2.2
  refine ⟨by rw [h1']; simpa [hq0] using ha, e₀, q, hqS, he0, he0',
    Prod.ext (funext fun c => ?_) (funext fun c => ?_)⟩ <;> by_cases hc : c = radialCoord k i
  · subst hc; simp
  · simp [hc, h1']
  · subst hc; simp
  · simp [hc, h2']

end CobordismSingularities.StructuredSingularityDatum
