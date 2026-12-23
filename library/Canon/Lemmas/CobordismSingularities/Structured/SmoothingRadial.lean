import Canon.Lemmas.CobordismSingularities.Structured.SmoothingCollar
import Canon.Lemmas.CobordismSingularities.Structured.WallPoints
import Canon.Lemmas.CobordismSingularities.Structured.FixedPointsDense
import Canon.Lemmas.Bordism.Higher.EmbeddingImage

/-!
# Smoothings are radial near the walls

A smoothing moves a fibre so that the moved fibre has exact collars and the same structure.  So a
point of the wall and a radial coordinate determine a point of the fibre, the point that the
smoothing moves to the moved wall point pushed by that coordinate, and the vectors there have the
values of the vectors at the wall.  Near a pushed point it depends smoothly on its data; hence the
points of the wall at which it is the pushed point are dense (`exists_forall_eq_add_smul`), and so
they are all of the wall.

## Main results

* `StructuredSingularityDatum.smoothing_update_radial`: a smoothing moves a point of the wall
  pushed along the radial coordinate to the moved point pushed likewise.
-/

open Bundle HigherBord Filter Set

open scoped Topology ContDiff

namespace CobordismSingularities

/-- Extension by zero commutes with changing one coordinate. -/
theorem extendZero_update_fin {r : ℕ} (z : Fin r → ℝ) (c : Fin r) (a : ℝ) :
    extendZero r (Function.update z c a) = Function.update (extendZero r z) c a := by
  funext i
  rcases eq_or_ne i (c : ℕ) with rfl | h
  · simp [extendZero]
  · by_cases hi : i < r
    · have hne : (⟨i, hi⟩ : Fin r) ≠ c := fun e => h (congrArg Fin.val e)
      simp [extendZero, hi, Function.update_of_ne, h, hne]
    · simp [extendZero, hi, h]

/-- The change of the coordinate `c` to zero, as a linear map. -/
theorem exists_clm_update_zero {r : ℕ} (c : Fin r) :
    ∃ T : (Fin r → ℝ) →L[ℝ] Fin r → ℝ, ∀ z, T z = Function.update z c 0 := by
  refine ⟨ContinuousLinearMap.id ℝ _ -
    (ContinuousLinearMap.proj (R := ℝ) c).smulRight (Pi.single c (1 : ℝ) : Fin r → ℝ),
    fun z => funext fun i => ?_⟩
  rcases eq_or_ne i c with rfl | h <;> simp [*]

namespace StructuredSingularityDatum

variable {n k l : ℕ} (X : StructuredSingularityDatum n (k + 1)) {β : C(ExtSimplex l, X.TopFrame)}
  {S : SmoothingGraph k l} {s : ExtSimplex l}

/-- A vector of the double at a corner gives a vector of the fibre. -/
theorem mem_linkVectors_of_cornerBundle (j : Fin (k + 1)) {r : ℕ}
    {σ : PBordSimplex r (n - j) n (fun d => (morphismIndex n k d).len) 0}
    {F : cornerBundle σ.M (k - (j : ℕ)) →
      TotalSpace (EuclideanSpace ℝ (Fin (n - (j : ℕ)))) (X.bundle (j.castLE (by omega))).Fiber}
    (hG : X.toStructuredShape.frameCylinder (Fin.last k) (β s) j =
      range fun q : cornerBundle σ.M (k - (j : ℕ)) =>
        ((q.1.1.toInf, (extendZero r q.1.2.1, q.1.2.2)), F q))
    (q : cornerBundle σ.M (k - (j : ℕ))) :
    ((β s).proj, ((extendZero r q.1.1.1, extendZero r q.1.2.1) : PointVector)) ∈
      X.toStructuredShape.linkVectors (Fin.last k) j := by
  obtain ⟨-, -, b, v, -, hl⟩ := hG.symm ▸ (mem_range_self q :
    ((q.1.1.toInf, (extendZero r q.1.2.1, q.1.2.2)), F q) ∈ range _)
  exact ⟨_, hl, rfl⟩

/-- A vector of a fibre is one of the double at a corner at every time, with no component along
the times. -/
theorem exists_cornerBundle_of_mem_linkVectors (j : Fin (k + 1)) {r : ℕ}
    {σ : PBordSimplex r (n - j) n (fun d => (morphismIndex n k d).len) 0}
    {F : cornerBundle σ.M (k - (j : ℕ)) →
      TotalSpace (EuclideanSpace ℝ (Fin (n - (j : ℕ)))) (X.bundle (j.castLE (by omega))).Fiber}
    (hG : X.toStructuredShape.frameCylinder (Fin.last k) (β s) j =
      range fun q : cornerBundle σ.M (k - (j : ℕ)) =>
        ((q.1.1.toInf, (extendZero r q.1.2.1, q.1.2.2)), F q))
    {t : (Fin n → ℝ) × ExtSimplex 0} (ht : t ∈ boxFamily (linkIntervals n k))
    (hh : ∀ d : Fin n, (d : ℕ) < k → t.1 d = 1 / 2) {e : PointVector}
    (he : ((β s).proj, e) ∈ X.toStructuredShape.linkVectors (Fin.last k) j) :
    ∃ q : cornerBundle σ.M (k - (j : ℕ)),
      e = (extendZero r q.1.1.1, extendZero r q.1.2.1) ∧ q.1.1.2 = t ∧ q.1.2.2 = 0 := by
  obtain ⟨⟨⟨e', b, wtot⟩, y⟩, hl, he'⟩ := he
  obtain ⟨x, w⟩ := wtot
  obtain ⟨rfl, rfl⟩ : (β s).proj = x ∧ e = e' :=
    ⟨(congrArg Prod.fst he').symm, (congrArg Prod.snd he').symm⟩
  obtain ⟨y', hy'⟩ := X.exists_link_value (Fin.last k) j hl 0 0
  have hz := (X.mem_frameCylinder_iff (Fin.last k) j (β s) ht hh e 0 0 y').2
    ((congrArg (fun v => ((e, ((0 : ℝ), (⟨(β s).proj, v⟩ : X.topBundle.Total))), y') ∈
      X.link (Fin.last k) j) (map_zero (β s).basis.repr.symm)).mpr hy')
  rw [hG] at hz
  obtain ⟨q, hq⟩ := hz
  refine ⟨q, Prod.ext (congrArg (fun z => z.1.1.1) hq).symm (congrArg (fun z => z.1.2.1) hq).symm,
    congrArg (fun z => z.1.1.2) hq, (congrArg (fun z => z.1.2.2) hq :).trans (funext fun d => ?_)⟩
  show linkDirection n k 0 0 d = 0
  simp [linkDirection]

/-- Inside the collar of a fibre the structure of the double does not depend on the radial
coordinate of the point. -/
theorem exists_cornerBundle_update_radial {i : Fin k} {j : Fin ((i : ℕ) + 1)} {c₀ : ℝ}
    (hcol : (X.toStructuredShape.truncate k (Nat.le_succ k)).IsCollared i j (fun _ => c₀)
      (X.toStructuredShape.frameCylinder (Fin.last k) (β s) i.succ)
      (X.toStructuredShape.frameCylinder (Fin.last k) (β s)
        (j.castLE (Nat.succ_le_succ i.isLt.le)))
      (X.toStructuredShape.frameWalls (Fin.last k) (β s) i j))
    {r : ℕ}
    {σ : PBordSimplex r (n - (j.castLE (Nat.succ_le_succ i.isLt.le) : Fin (k + 1))) n
      (fun d => (morphismIndex n k d).len) 0}
    {F : cornerBundle σ.M (k - ((j.castLE (Nat.succ_le_succ i.isLt.le) : Fin (k + 1)) : ℕ)) →
      TotalSpace
        (EuclideanSpace ℝ (Fin (n - ((j.castLE (Nat.succ_le_succ i.isLt.le) : Fin (k + 1)) : ℕ))))
        (X.bundle ((j.castLE (Nat.succ_le_succ i.isLt.le)).castLE (by omega))).Fiber}
    (hG : X.toStructuredShape.frameCylinder (Fin.last k) (β s)
        (j.castLE (Nat.succ_le_succ i.isLt.le)) =
      range fun q => ((q.1.1.toInf, (extendZero r q.1.2.1, q.1.2.2)), F q))
    {R : Fin r} (hR : (R : ℕ) = radialCoord k i)
    (q : cornerBundle σ.M (k - ((j.castLE (Nat.succ_le_succ i.isLt.le) : Fin (k + 1)) : ℕ)))
    (hq : q.1.1.1 R < c₀) {a : ℝ} (ha : 0 ≤ a) (hac : a < c₀) :
    ∃ q' : cornerBundle σ.M (k - ((j.castLE (Nat.succ_le_succ i.isLt.le) : Fin (k + 1)) : ℕ)),
      q'.1.1 = (Function.update q.1.1.1 R a, q.1.1.2) ∧ q'.1.2 = q.1.2 ∧ F q' = F q := by
  have hz := hG.symm ▸ (mem_range_self q :
    ((q.1.1.toInf, (extendZero r q.1.2.1, q.1.2.2)), F q) ∈ range _)
  have hzR : extendZero r q.1.1.1 (radialCoord k i) = q.1.1.1 R := by
    rw [← hR]; simp [extendZero]
  obtain ⟨zS, hS, zE, hE, w, hw, a₀, b₀, -, hv, h1, h2, h3⟩ :=
    (hcol _ (hzR.trans_lt hq)).1 hz
  obtain ⟨ι, hW, -, -, hproj, -⟩ := (X.isLink (Fin.last k) (β s)).2.2.1 i j 0
  have hw0 : w.1 (radialCoord k i) = 0 := by
    have hw' := hw
    rw [show X.toStructuredShape.frameWalls (Fin.last k) (β s) i j = _ from hW] at hw'
    obtain ⟨q', hq', hq''⟩ := hw'
    exact (show ι q' = w from congrArg Prod.snd hq'') ▸ (hproj q' hq').2.2.1
  have hx : extendZero r q.1.1.1 = Pi.single (radialCoord k i) a₀ + w.1 := congrArg Prod.fst h1
  have hz' : ((((Pi.single (radialCoord k i) a + w.1, q.1.1.2),
      (extendZero r q.1.2.1, q.1.2.2)), F q) :
        (X.toStructuredShape.truncate k (Nat.le_succ k)).Graph
          (j.castLE (Nat.succ_le_succ i.isLt.le)) 0) ∈
      X.toStructuredShape.frameCylinder (Fin.last k) (β s)
        (j.castLE (Nat.succ_le_succ i.isLt.le)) := by
    refine (hcol _ ?_).2 ⟨zS, hS, zE, hE, w, hw, a, b₀, ha, hv,
      Prod.ext rfl (congrArg Prod.snd h1 :), h2, h3⟩
    simpa [hw0] using hac
  rw [hG] at hz'
  obtain ⟨q', hq'⟩ := hz'
  refine ⟨q', Prod.ext (extendZero_injective r ?_) (congrArg (fun z => z.1.1.2) hq'),
    Prod.ext (extendZero_injective r (congrArg (fun z => z.1.2.1) hq'))
      (congrArg (fun z => z.1.2.2) hq'), congrArg Prod.snd hq'⟩
  rw [extendZero_update_fin, hR, hx]
  refine (congrArg (fun z => z.1.1.1) hq' :).trans (funext fun c => ?_)
  rcases eq_or_ne c (radialCoord k i) with rfl | hc <;> simp [*]

variable (i : Fin k) (j : Fin ((i : ℕ) + 1))
  (hmap : ∀ j, IsSmoothingMap k (X.smoothingDomain β j) (S j))
  (hwall : IsWallMap k i (X.below.toStructuredShape.wallDomain i j
    (X.smoothedCylinder β S i.succ)) (X.smoothedWalls β S i j))
  {t : Fin n → ℝ} (ht : (t, s) ∈ boxFamily (linkIntervalsOver n k l))
  (ht₀ : ∀ s₀, (t, s₀) ∈ boxFamily (linkIntervals n k))
  (hh : ∀ d : Fin n, (d : ℕ) < k → t d = 1 / 2) {c₀ : ℝ}
  (hcol : ∀ (i : Fin k) (j : Fin ((i : ℕ) + 1)),
    (X.toStructuredShape.truncate k (Nat.le_succ k)).IsCollared i j (fun _ => c₀)
      (X.toStructuredShape.frameCylinder (Fin.last k) (β s) i.succ)
      (X.toStructuredShape.frameCylinder (Fin.last k) (β s)
        (j.castLE (Nat.succ_le_succ i.isLt.le)))
      (X.toStructuredShape.frameWalls (Fin.last k) (β s) i j))
  {ε : (Fin n → ℝ) × ExtSimplex l → ℝ} (hε : c₀ ≤ ε (t, s))
  (hcol' : X.below.toStructuredShape.IsCollared i j ε (X.smoothedCylinder β S i.succ)
    (X.smoothedCylinder β S (j.castLE (Nat.succ_le_succ i.isLt.le))) (X.smoothedWalls β S i j))
include hmap hwall ht ht₀ hh hcol hε hcol'

/-- In a fibre, over the wall of codimension `i + 1`, the radial coordinate is one of the finitely
many coordinates of the double, and of those of the moved fibre. -/
theorem radialCoord_lt_of_mem_collar {r r₂ : ℕ}
    {σM : PBordSimplex r (n - (j.castLE (Nat.succ_le_succ i.isLt.le) : Fin (k + 1))) n
      (fun d => (morphismIndex n k d).len) 0}
    {F : cornerBundle σM.M (k - ((j.castLE (Nat.succ_le_succ i.isLt.le) : Fin (k + 1)) : ℕ)) →
      TotalSpace
        (EuclideanSpace ℝ (Fin (n - ((j.castLE (Nat.succ_le_succ i.isLt.le) : Fin (k + 1)) : ℕ))))
        (X.bundle ((j.castLE (Nat.succ_le_succ i.isLt.le)).castLE (by omega))).Fiber}
    (hG : X.toStructuredShape.frameCylinder (Fin.last k) (β s)
        (j.castLE (Nat.succ_le_succ i.isLt.le)) =
      range fun q => ((q.1.1.toInf, (extendZero r q.1.2.1, q.1.2.2)), F q))
    (hS : ∀ e p : PointVector, ((s, e), p) ∈ S (j.castLE (Nat.succ_le_succ i.isLt.le)) →
      ∃ a : Fin r₂ → ℝ, p.1 = extendZero r₂ a)
    {p : ℕ → ℝ} (hp : ((β s).proj, ((p, 0) : PointVector)) ∈
      X.toStructuredShape.linkVectors (Fin.last k) (j.castLE (Nat.succ_le_succ i.isLt.le)))
    (hpr : p (radialCoord k i) < c₀) (hc₀ : 0 < c₀) :
    radialCoord k i < r ∧ radialCoord k i < r₂ := by
  have hw := X.update_mem_linkVectors i j (hcol i j) hp hpr le_rfl hc₀ 0
  have hc : 0 ≤ c₀ / 2 ∧ c₀ / 2 < c₀ := ⟨by linarith, by linarith⟩
  have hw' := X.update_mem_linkVectors i j (hcol i j) hp hpr hc.1 hc.2 0
  obtain ⟨q', hq', -, -⟩ :=
    X.exists_cornerBundle_of_mem_linkVectors _ hG (ht₀ ⟨fun _ => 1, by simp⟩) hh hw'
  refine ⟨?_, ?_⟩
  · by_contra h
    have := congrFun (congrArg Prod.fst hq') (radialCoord k i)
    simp [extendZero, h] at this
    linarith
  obtain ⟨⟨⟨e', b, wtot⟩, y⟩, hl, he'⟩ := hw'
  obtain ⟨x, w⟩ := wtot
  obtain ⟨rfl, rfl⟩ : (β s).proj = x ∧ _ = e' :=
    ⟨(congrArg Prod.fst he').symm, (congrArg Prod.snd he').symm⟩
  obtain ⟨p₀, hp₀⟩ := ((exists_mem_iff_of_isSmoothingMap (hmap _)).1 (s, _)).2 hw
  obtain ⟨-, -, e₁, he₁, -⟩ := X.exists_update_of_mem_smoothing i j hmap hwall ht ht₀ hh
    (hcol i j) hε hcol' hp₀ (by simp) (by simp) hc.1 hc.2 hc.2 0 b
    ((β s).basis.repr w) (y := y) (by
      simp only [Function.update_idem]
      exact (congrArg (fun v => ((_, (b, (⟨(β s).proj, v⟩ : X.topBundle.Total))), y) ∈
        X.link (Fin.last k) (j.castLE (Nat.succ_le_succ i.isLt.le)))
        (LinearIsometryEquiv.symm_apply_apply (β s).basis.repr w)).mpr hl)
  obtain ⟨a, ha⟩ := hS _ _ he₁
  by_contra h
  have := congrFun ha (radialCoord k i)
  simp [extendZero, h] at this
  linarith

/-- At a vector of the double over the collar of a fibre the collar of the moved fibre gives a
vector with the same image in the bundle of the stratum, which the smoothing moves to the image
moved along the radial coordinate. -/
theorem exists_collar_step {r r₂ : ℕ}
    {σM : PBordSimplex r (n - (j.castLE (Nat.succ_le_succ i.isLt.le) : Fin (k + 1))) n
      (fun d => (morphismIndex n k d).len) 0}
    {F : cornerBundle σM.M (k - ((j.castLE (Nat.succ_le_succ i.isLt.le) : Fin (k + 1)) : ℕ)) →
      TotalSpace
        (EuclideanSpace ℝ (Fin (n - ((j.castLE (Nat.succ_le_succ i.isLt.le) : Fin (k + 1)) : ℕ))))
        (X.bundle ((j.castLE (Nat.succ_le_succ i.isLt.le)).castLE (by omega))).Fiber}
    (hG : X.toStructuredShape.frameCylinder (Fin.last k) (β s)
        (j.castLE (Nat.succ_le_succ i.isLt.le)) =
      range fun q => ((q.1.1.toInf, (extendZero r q.1.2.1, q.1.2.2)), F q))
    {G : (Fin r → ℝ) → Fin r₂ → ℝ}
    (hσq : ∀ q :
      cornerBundle σM.M (k - ((j.castLE (Nat.succ_le_succ i.isLt.le) : Fin (k + 1)) : ℕ)),
      ((s, ((extendZero r q.1.1.1, extendZero r q.1.2.1) : PointVector)),
        ((extendZero r₂ (G q.1.1.1), extendZero r₂ (fderiv ℝ G q.1.1.1 q.1.2.1)) : PointVector)) ∈
          S (j.castLE (Nat.succ_le_succ i.isLt.le)))
    (hc₀ : 0 < c₀) {R : Fin r} (hR : (R : ℕ) = radialCoord k i) {R₂ : Fin r₂}
    (hR₂ : (R₂ : ℕ) = radialCoord k i)
    (q : cornerBundle σM.M (k - ((j.castLE (Nat.succ_le_succ i.isLt.le) : Fin (k + 1)) : ℕ)))
    (hq : q.1.1.1 R < c₀) :
    ∃ q' : cornerBundle σM.M (k - ((j.castLE (Nat.succ_le_succ i.isLt.le) : Fin (k + 1)) : ℕ)),
      q'.1.1.2 = q.1.1.2 ∧ q'.1.2.2 = q.1.2.2 ∧
      G q'.1.1.1 = Function.update (G (Function.update q.1.1.1 R 0)) R₂ (q.1.1.1 R) ∧
      fderiv ℝ G q'.1.1.1 q'.1.2.1 = Function.update
        (fderiv ℝ G (Function.update q.1.1.1 R 0) (Function.update q.1.2.1 R 0)) R₂ (q.1.2.1 R) ∧
      F q' = F q := by
  set jc : Fin (k + 1) := j.castLE (Nat.succ_le_succ i.isLt.le) with hjc
  let s₀ : ExtSimplex 0 := ⟨fun _ => 1, by simp⟩
  obtain ⟨hbox, hhq, b, v, hv, hl⟩ := hG.symm ▸ (mem_range_self q :
    ((q.1.1.toInf, (extendZero r q.1.2.1, q.1.2.2)), F q) ∈ range _)
  have hm := X.mem_linkVectors_of_cornerBundle jc hG q
  have hzR : ∀ z : Fin r → ℝ, extendZero r z (radialCoord k i) = z R := fun z => by
    rw [← hR]; simp [extendZero]
  have hq0 : 0 ≤ q.1.1.1 R := q.2.2 R (by
    rw [hR]
    simp only [radialCoord, Fin.val_castLE]
    omega)
  have hm₀ := X.update_mem_linkVectors i j (hcol i j) hm ((hzR _).trans_lt hq) le_rfl hc₀ 0
  obtain ⟨q₁, hq₁, -, -⟩ := X.exists_cornerBundle_of_mem_linkVectors jc hG (ht₀ s₀) hh hm₀
  have e1 : q₁.1.1.1 = Function.update q.1.1.1 R 0 := extendZero_injective r (by
    rw [extendZero_update_fin, hR]; exact (congrArg Prod.fst hq₁).symm)
  have e2 : q₁.1.2.1 = Function.update q.1.2.1 R 0 := extendZero_injective r (by
    rw [extendZero_update_fin, hR]; exact (congrArg Prod.snd hq₁).symm)
  have hσ₀ := hσq q₁
  rw [← hq₁, e1, e2] at hσ₀
  obtain ⟨-, -, e', he', hl'⟩ := X.exists_update_of_mem_smoothing i j hmap hwall ht ht₀ hh
    (hcol i j) hε hcol' hσ₀ (by simp) (by simp) hq0 hq hq (q.1.2.1 R) b v (y := F q) (by
      simp only [Function.update_idem, ← hzR]
      simp only [Function.update_eq_self]
      exact hl)
  have hz := (X.mem_frameCylinder_iff (Fin.last k) jc (β s)
    (s := q.1.1.2.2) (t := q.1.1.2.1) hbox hhq e' b v (F q)).2 hl'
  rw [hG] at hz
  obtain ⟨q', hq'⟩ := hz
  have hpe : (extendZero r q'.1.1.1, extendZero r q'.1.2.1) = e' :=
    Prod.ext (congrArg (fun z => z.1.1.1) hq' :) (congrArg (fun z => z.1.2.1) hq' :)
  have hval := hσq q'
  rw [hpe] at hval
  have he := (exists_mem_iff_of_isSmoothingMap (hmap _)).2 _ _ _ hval he'
  refine ⟨q', congrArg (fun z => z.1.1.2) hq', (congrArg (fun z => z.1.2.2) hq' :).trans hv.symm,
    extendZero_injective r₂ ?_, extendZero_injective r₂ ?_, congrArg Prod.snd hq'⟩
  · rw [extendZero_update_fin, hR₂]
    exact congrArg Prod.fst he
  · rw [extendZero_update_fin, hR₂]
    exact congrArg Prod.snd he

/-- A smoothing moves a point of the wall of codimension `i + 1`, pushed along the radial
coordinate inside the collars, to the moved point pushed likewise. -/
theorem smoothing_update_radial
    {σ : ExtSimplex l × PointVector → PointVector}
    (hσ : S (j.castLE (Nat.succ_le_succ i.isLt.le)) =
      (fun p => (p, σ p)) '' X.smoothingDomain β (j.castLE (Nat.succ_le_succ i.isLt.le)))
    (hinj : InjOn (fun p => (p.1, σ p))
      (X.smoothingDomain β (j.castLE (Nat.succ_le_succ i.isLt.le))))
    (hsm : ∃ (r r' : ℕ) (Ψ : (Fin r → ℝ) → (Fin r' → ℝ)), ContDiff ℝ ∞ Ψ ∧
      ∀ e, (s, e) ∈ X.smoothingDomain β (j.castLE (Nat.succ_le_succ i.isLt.le)) →
        ∃ a u : Fin r → ℝ, e = (extendZero r a, extendZero r u) ∧
          σ (s, e) = (extendZero r' (Ψ a), extendZero r' (fderiv ℝ Ψ a u)))
    {p : ℕ → ℝ} (hp : ((β s).proj, ((p, 0) : PointVector)) ∈
      X.toStructuredShape.linkVectors (Fin.last k) (j.castLE (Nat.succ_le_succ i.isLt.le)))
    (hp0 : p (radialCoord k i) = 0) {a : ℝ} (ha : 0 ≤ a) (hac : a < c₀) :
    (σ (s, (Function.update p (radialCoord k i) a, 0))).1 =
      Function.update (σ (s, (p, 0))).1 (radialCoord k i) a := by
  classical
  set jc : Fin (k + 1) := j.castLE (Nat.succ_le_succ i.isLt.le) with hjc
  set rad := radialCoord k i with hrad
  have hc₀ : 0 < c₀ := ha.trans_lt hac
  obtain ⟨r₁, r₂, Ψ, hΨ, hΨσ⟩ := hsm
  obtain ⟨r, σM, -, hσM⟩ := (X.isLink (Fin.last k) (β s)).1 jc
  obtain ⟨F, -, hlin, hG⟩ : ∃ F : cornerBundle (σM 0).M (k - (jc : ℕ)) →
      (X.bundle (jc.castLE (by omega))).Total,
      Continuous F ∧
      (∀ x ∈ (σM 0).M, (∀ c : Fin r, (c : ℕ) < k - (jc : ℕ) → 0 ≤ x.1 c) →
        ∃ (a : (X.bundle (jc.castLE (by omega))).Base)
          (L : verticalSpace (σM 0).M x ≃ₗ[ℝ] (X.bundle (jc.castLE (by omega))).Fiber a),
          ∀ q : cornerBundle (σM 0).M (k - (jc : ℕ)), ∀ hq : q.1.1 = x,
            F q = ⟨a, L ⟨q.1.2, hq ▸ q.2.1.2⟩⟩) ∧
      X.toStructuredShape.frameCylinder (Fin.last k) (β s) jc =
        range fun q : cornerBundle (σM 0).M (k - (jc : ℕ)) =>
          ((q.1.1.toInf, (extendZero r q.1.2.1, q.1.2.2)), F q) := (hσM 0).2.2
  -- the move in the coordinates of the double
  let ρ : (Fin r → ℝ) →L[ℝ] Fin r₁ → ℝ := ContinuousLinearMap.pi fun c =>
    if h : (c : ℕ) < r then ContinuousLinearMap.proj ⟨c, h⟩ else 0
  have hρ : ∀ (z : Fin r → ℝ) (a : Fin r₁ → ℝ), extendZero r z = extendZero r₁ a → ρ z = a :=
    fun z a h => funext fun c => by
      have h1 : ρ z c = extendZero r z c := by
        by_cases hc : (c : ℕ) < r <;> simp [ρ, extendZero, hc]
      rw [h1, h]
      simp [extendZero]
  set G : (Fin r → ℝ) → Fin r₂ → ℝ := Ψ ∘ ρ with hGdef
  have hGs : ContDiff ℝ ∞ G := hΨ.comp ρ.contDiff
  have hσq : ∀ q : cornerBundle (σM 0).M (k - (jc : ℕ)),
      σ (s, (extendZero r q.1.1.1, extendZero r q.1.2.1)) =
        (extendZero r₂ (G q.1.1.1), extendZero r₂ (fderiv ℝ G q.1.1.1 q.1.2.1)) := fun q => by
    obtain ⟨a, u, hau, hval⟩ := hΨσ _ (X.mem_linkVectors_of_cornerBundle jc hG q)
    have h1 := hρ _ _ (congrArg Prod.fst hau)
    have h2 := hρ _ _ (congrArg Prod.snd hau)
    rw [hval, hGdef, fderiv_comp _ (hΨ.differentiable (by simp) _) ρ.differentiableAt, ρ.fderiv,
      ContinuousLinearMap.comp_apply, h1, h2, Function.comp_apply, h1]
  have hσS : ∀ q : cornerBundle (σM 0).M (k - (jc : ℕ)),
      ((s, ((extendZero r q.1.1.1, extendZero r q.1.2.1) : PointVector)),
        ((extendZero r₂ (G q.1.1.1), extendZero r₂ (fderiv ℝ G q.1.1.1 q.1.2.1)) : PointVector)) ∈
          S jc := fun q => by
    rw [hσ, ← hσq q]
    exact ⟨_, X.mem_linkVectors_of_cornerBundle jc hG q, rfl⟩
  have hσinj : ∀ q q' : cornerBundle (σM 0).M (k - (jc : ℕ)),
      G q.1.1.1 = G q'.1.1.1 → fderiv ℝ G q.1.1.1 q.1.2.1 = fderiv ℝ G q'.1.1.1 q'.1.2.1 →
      q.1.1.1 = q'.1.1.1 ∧ q.1.2.1 = q'.1.2.1 := fun q q' h h' => by
    have he := hinj
      (show (s, ((extendZero r q.1.1.1, extendZero r q.1.2.1) : PointVector)) ∈
        X.smoothingDomain β jc from X.mem_linkVectors_of_cornerBundle jc hG q)
      (show (s, ((extendZero r q'.1.1.1, extendZero r q'.1.2.1) : PointVector)) ∈
        X.smoothingDomain β jc from X.mem_linkVectors_of_cornerBundle jc hG q')
      (Prod.ext rfl (show σ _ = σ _ by rw [hσq q, hσq q', h, h']))
    exact ⟨extendZero_injective r (congrArg (fun z => z.2.1) he),
      extendZero_injective r (congrArg (fun z => z.2.2) he)⟩
  obtain ⟨hradr, hradr₂⟩ := X.radialCoord_lt_of_mem_collar i j hmap hwall ht ht₀ hh hcol hε hcol'
    hG (r₂ := r₂) (fun e p' h => by
      rw [hσ] at h
      obtain ⟨q, hq, he⟩ := h
      obtain rfl : q = (s, e) := congrArg Prod.fst he
      obtain ⟨a, u, -, hval⟩ := hΨσ e hq
      exact ⟨Ψ a, congrArg Prod.fst ((congrArg Prod.snd he).symm.trans hval)⟩) hp
    (hp0.trans_lt hc₀) hc₀
  obtain ⟨R, hR⟩ : ∃ R : Fin r, (R : ℕ) = rad := ⟨⟨rad, hradr⟩, rfl⟩
  obtain ⟨R₂, hR₂⟩ : ∃ R : Fin r₂, (R : ℕ) = rad := ⟨⟨rad, hradr₂⟩, rfl⟩
  have hzR : ∀ z : Fin r → ℝ, extendZero r z rad = z R := fun z => by
    rw [← hR]; simp [extendZero]
  obtain ⟨T₀, hT₀⟩ := exists_clm_update_zero R
  obtain ⟨T₂, hT₂⟩ := exists_clm_update_zero R₂
  have hT₂' : ∀ (z : Fin r₂ → ℝ) a, T₂ z + a • Pi.single R₂ 1 = Function.update z R₂ a := by
    intro z a
    funext c
    rcases eq_or_ne c R₂ with rfl | h <;> simp [*]
  -- the image that the collar of the moved fibre asks for
  let H : (Fin r → ℝ) → Fin r₂ → ℝ := fun z => T₂ (G (T₀ z)) + z R • Pi.single R₂ 1
  have hHs : ContDiff ℝ ∞ H := by fun_prop
  have hH : ∀ z, H z = Function.update (G (Function.update z R 0)) R₂ (z R) := fun z => by
    rw [← hT₂', ← hT₀]
  have hH' : ∀ z w, fderiv ℝ H z w = Function.update
      (fderiv ℝ G (Function.update z R 0) (Function.update w R 0)) R₂ (w R) := by
    intro z w
    have h : HasFDerivAt H (T₂.comp ((fderiv ℝ G (T₀ z)).comp T₀) +
        (ContinuousLinearMap.proj (R := ℝ) R).smulRight (Pi.single R₂ (1 : ℝ) : Fin r₂ → ℝ)) z :=
      (T₂.hasFDerivAt.comp z ((hGs.differentiable (by simp) _).hasFDerivAt.comp z
        T₀.hasFDerivAt)).add
      ((hasFDerivAt_apply R z).smul_const (Pi.single R₂ (1 : ℝ) : Fin r₂ → ℝ))
    rw [h.fderiv, ← hT₂', ← hT₀, ← hT₀]
    rfl
  -- the points of the fibre over the time `t`
  let s₀ : ExtSimplex 0 := ⟨fun _ => 1, by simp⟩
  let P : Set (Fin r → ℝ) := {z | (z, (t, s₀)) ∈ (σM 0).M ∧
    ∀ c : Fin r, (c : ℕ) < k - (jc : ℕ) → 0 ≤ z c}
  have hRm : (R : ℕ) < k - (jc : ℕ) := by
    rw [hR, hrad]
    simp only [radialCoord, hjc, Fin.val_castLE]
    omega
  let q0 : ∀ z ∈ P, cornerBundle (σM 0).M (k - (jc : ℕ)) := fun z hz =>
    ⟨((z, (t, s₀)), 0), ⟨hz.1, Submodule.zero_mem _⟩, hz.2⟩
  have hP : ∀ q : cornerBundle (σM 0).M (k - (jc : ℕ)), q.1.1.2 = (t, s₀) → q.1.1.1 ∈ P :=
    fun q hq => ⟨(show q.1.1 = (q.1.1.1, (t, s₀)) from Prod.ext rfl hq) ▸ q.2.1.1, q.2.2⟩
  have hGinj : ∀ z ∈ P, ∀ z' ∈ P, G z = G z' → z = z' := fun z hz z' hz' h =>
    (hσinj (q0 z hz) (q0 z' hz') h (by simp [q0])).1
  have hvert : ∀ q : cornerBundle (σM 0).M (k - (jc : ℕ)), q.1.1.2 = (t, s₀) →
      ((q.1.2.1, 0) : (Fin r → ℝ) × (Fin n → ℝ)) ∈
        verticalSpace (σM 0).M (q.1.1.1, (t, s₀)) := by
    intro q hq
    obtain ⟨q', he, ht', hw⟩ := X.exists_cornerBundle_of_mem_linkVectors jc hG (ht₀ s₀) hh
      (X.mem_linkVectors_of_cornerBundle jc hG q)
    rw [extendZero_injective r (congrArg Prod.fst he),
      extendZero_injective r (congrArg Prod.snd he),
      show (q'.1.1.1, (t, s₀)) = q'.1.1 from Prod.ext rfl ht'.symm, ← hw]
    exact q'.2.1.2
  let W : Set (Fin r → ℝ) := {z ∈ P | z R = 0}
  set δ : Fin r → ℝ := Pi.single R 1 with hδdef
  have hadd : ∀ x : Fin r → ℝ, x R = 0 → ∀ b : ℝ, x + b • δ = Function.update x R b := by
    intro x hx b
    funext c
    rcases eq_or_ne c R with rfl | h <;> simp [δ, *]
  have hline : ∀ x ∈ W, ∀ b, 0 ≤ b → b < c₀ → x + b • δ ∈ P ∧ (x + b • δ) R = b := by
    intro x hx b hb hbc
    obtain ⟨q', h1, -, -⟩ :=
      X.exists_cornerBundle_update_radial (hcol i j) hG hR (q0 x hx.1) (hx.2.trans_lt hc₀) hb hbc
    rw [hadd x hx.2]
    refine ⟨?_, Function.update_self _ _ _⟩
    have h := hP q' (congrArg Prod.snd h1)
    rwa [show q'.1.1.1 = Function.update x R b from congrArg Prod.fst h1] at h
  have hproj : ∀ z ∈ P, z R < c₀ → Function.update z R 0 ∈ W := by
    intro z hz hzc
    obtain ⟨q', h1, -, -⟩ :=
      X.exists_cornerBundle_update_radial (hcol i j) hG hR (q0 z hz) hzc le_rfl hc₀
    refine ⟨?_, Function.update_self _ _ _⟩
    have h := hP q' (congrArg Prod.snd h1)
    rwa [show q'.1.1.1 = Function.update z R 0 from congrArg Prod.fst h1] at h
  have hGR : ∀ x ∈ W, G x R₂ = 0 := by
    intro x hx
    obtain ⟨-, -, b, v, -, hl⟩ := hG.symm ▸ (mem_range_self (q0 x hx.1) :
      (((q0 x hx.1).1.1.toInf, (extendZero r (q0 x hx.1).1.2.1, (q0 x hx.1).1.2.2)),
        F (q0 x hx.1)) ∈ range _)
    have he1 : extendZero r x rad = 0 := (hzR x).trans hx.2
    have he2 : extendZero r (0 : Fin r → ℝ) rad = 0 := by simp [extendZero]
    obtain ⟨h, -, -⟩ := X.exists_update_of_mem_smoothing i j hmap hwall ht ht₀ hh (hcol i j) hε
      hcol' (hσS (q0 x hx.1)) he1 he2 le_rfl hc₀ hc₀ 0 b v (y := F (q0 x hx.1))
      (by
        rw [Function.update_eq_self_iff.2 he1.symm, Function.update_eq_self_iff.2 he2.symm]
        exact hl)
    rw [show radialCoord k i = R₂ from hR₂.symm] at h
    simpa [extendZero, q0] using h
  have hHline : ∀ x ∈ W, ∀ b, H (x + b • δ) = Function.update (G x) R₂ b := by
    intro x hx b
    rw [hH, hadd x hx.2, Function.update_idem, Function.update_self,
      show Function.update x R 0 = x from Function.update_eq_self_iff.2 hx.2.symm]
  -- the transport of the collars
  have hstep : ∀ y ∈ P, y R < c₀ → ∀ q : cornerBundle (σM 0).M (k - (jc : ℕ)),
      q.1.1 = (y, (t, s₀)) →
      ∃ q' : cornerBundle (σM 0).M (k - (jc : ℕ)), q'.1.1.2 = (t, s₀) ∧ q'.1.2.2 = q.1.2.2 ∧
        G q'.1.1.1 = H y ∧ fderiv ℝ G q'.1.1.1 q'.1.2.1 = fderiv ℝ H y q.1.2.1 ∧ F q' = F q := by
    intro y hy hyc q hq
    have hqy : q.1.1.1 = y := congrArg Prod.fst hq
    obtain ⟨q', h1, h2, h3, h4, h5⟩ := X.exists_collar_step i j hmap hwall ht ht₀ hh hcol hε hcol'
      hG hσS hc₀ hR hR₂ q (hqy ▸ hyc)
    refine ⟨q', h1.trans (congrArg Prod.snd hq), h2, ?_, ?_, h5⟩
    · rw [h3, hH, hqy]
    · rw [h4, hH', hqy]
  let val : (Fin r → ℝ) → (Fin r → ℝ) → (X.bundle (jc.castLE (by omega))).Total → Prop :=
    fun z u y => ∃ q : cornerBundle (σM 0).M (k - (jc : ℕ)),
      q.1.1 = (z, (t, s₀)) ∧ q.1.2.1 = u ∧ F q = y
  let f : (Fin r → ℝ) × ℝ → Fin r → ℝ := fun p =>
    if h : ∃ z ∈ P, G z = H (p.1 + p.2 • δ) then h.choose else p.1
  have hfu : ∀ p : (Fin r → ℝ) × ℝ, ∀ z ∈ P, G z = H (p.1 + p.2 • δ) → f p = z := by
    intro p z hz hzG
    have h : ∃ z ∈ P, G z = H (p.1 + p.2 • δ) := ⟨z, hz, hzG⟩
    simp only [f, dif_pos h]
    exact hGinj _ h.choose_spec.1 _ hz (h.choose_spec.2.trans hzG.symm)
  have hfspec : ∀ x ∈ W, ∀ b, 0 ≤ b → b < c₀ →
      f (x, b) ∈ P ∧ G (f (x, b)) = H (x + b • δ) := by
    intro x hx b hb hbc
    obtain ⟨hy, hyR⟩ := hline x hx b hb hbc
    obtain ⟨q', h1, -, h3, -, -⟩ := hstep _ hy (hyR.trans_lt hbc) (q0 _ hy) rfl
    have h : f (x, b) = q'.1.1.1 := hfu (x, b) _ (hP q' h1) h3
    exact h ▸ ⟨hP q' h1, h3⟩
  have hfiff : ∀ x ∈ W, ∀ b, 0 ≤ b → b < c₀ →
      (f (x, b) = x + b • δ ↔ G (x + b • δ) = H (x + b • δ)) :=
    fun x hx b hb hbc => ⟨fun h => h ▸ (hfspec x hx b hb hbc).2,
      fun h => hfu (x, b) _ (hline x hx b hb hbc).1 h⟩
  have hdense : ∀ O ⊆ W, (∀ x ∈ O, O ∈ 𝓝[W] x) → O.Nonempty →
      ∃ x ∈ O, ∀ b ∈ Ico 0 c₀, f (x, b) = x + b • δ := by
    intro O hOW hO hne
    refine exists_forall_eq_add_smul (val := val) (proj := T₀) hOW hO hne ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro x hx
      rw [hT₀, Function.update_eq_self_iff.2 hx.2.symm]
    · rw [hT₀]
      funext c
      rcases eq_or_ne c R with rfl | h <;> simp [δ, *]
    · rintro x hx u v y ⟨q, hq, rfl, rfl⟩ ⟨q', hq', rfl, he⟩
      obtain ⟨b, L, hL⟩ := hlin (x, (t, s₀)) hx.1.1 hx.1.2
      rw [hL q hq, hL q' hq'] at he
      exact congrArg Prod.fst (congrArg Subtype.val (L.injective (TotalSpace.mk_inj.1 he))).symm
    · intro x hx v γ hγ hγ0 hγW
      have hv : ((v, 0) : (Fin r → ℝ) × (Fin n → ℝ)) ∈
          verticalSpace (σM 0).M (x, (t, s₀)) := by
        show (v, ((0 : Fin n → ℝ), 0)) ∈ tangentSpace (Total.toAmbient '' (σM 0).M) _
        refine mem_tangentSpace_of_hasDerivAt
          (γ := fun u => (γ u, (Total.toAmbient (x, (t, s₀))).2))
          (hγ.prodMk (hasDerivAt_const _ _)) (by rw [hγ0]; rfl) ?_
        filter_upwards [hγW] with u hu using ⟨_, hu.1.1, rfl⟩
      exact ⟨_, ⟨((x, (t, s₀)), (v, 0)), ⟨hx.1.1, hv⟩, hx.1.2⟩, rfl, rfl, rfl⟩
    · intro x hx
      have h := X.update_mem_linkVectors i j (hcol i j)
        (X.mem_linkVectors_of_cornerBundle jc hG (q0 x hx.1))
        (((hzR x).trans hx.2).trans_lt hc₀) le_rfl hc₀ 1
      obtain ⟨q, hq, hqt, -⟩ := X.exists_cornerBundle_of_mem_linkVectors jc hG (ht₀ s₀) hh h
      refine ⟨F q, q, Prod.ext (extendZero_injective r ?_) hqt, extendZero_injective r ?_, rfl⟩
      · refine (congrArg Prod.fst hq :).symm.trans ?_
        exact Function.update_eq_self_iff.2 ((hzR x).trans hx.2).symm
      · refine (congrArg Prod.snd hq :).symm.trans ?_
        rw [hδdef, Pi.single, extendZero_update_fin, hR]
        rfl
    · intro x hx
      refine hfu (x, 0) x hx.1 ?_
      rw [hHline x hx]
      exact (Function.update_eq_self_iff.2 (hGR x hx).symm).symm
    · intro x hx b hb
      have he : Icc 0 b ∩ {a | f (x, a) = x + a • δ} =
          Icc 0 b ∩ {a | G (x + a • δ) = H (x + a • δ)} := Set.ext fun u => and_congr_right
        fun hu => hfiff x hx u hu.1 (hu.2.trans_lt hb)
      rw [he]
      refine isClosed_Icc.inter (isClosed_eq (hGs.continuous.comp ?_) (hHs.continuous.comp ?_)) <;>
        fun_prop
    intro θ hθ τ hτ hfix
    obtain ⟨hz₀, hz₀R⟩ := hline θ hθ τ hτ.1 hτ.2
    set z₀ : Fin r → ℝ := θ + τ • δ
    -- a smooth left inverse of the move with the equation of the fibre
    obtain ⟨hzM, c, E₀, -, hE₀, -⟩ := (σM 0).submersion _ hz₀.1
    let ι : (Fin r → ℝ) → Ambient r n 0 := fun z => (z, (Total.toAmbient (z₀, (t, s₀))).2)
    have hι : ∀ z, ι z = Total.toAmbient (z, (t, s₀)) := fun z => rfl
    have hιs : ContDiff ℝ ∞ ι := contDiff_id.prodMk contDiff_const
    let Ĝ : (Fin r → ℝ) → (Fin r₂ → ℝ) × (Fin c → ℝ) := fun z => (G z, E₀ (ι z))
    have hĜs : ContDiff ℝ ∞ Ĝ := hGs.prodMk (hE₀.1.comp hιs)
    have hĜ' : ∀ z u, fderiv ℝ Ĝ z u = (fderiv ℝ G z u, fderiv ℝ E₀ (ι z) (u, 0)) := fun z u => by
      have h : HasFDerivAt Ĝ ((fderiv ℝ G z).prod ((fderiv ℝ E₀ (ι z)).comp
          ((ContinuousLinearMap.id ℝ _).prod 0))) z :=
        (hGs.differentiable (by simp) z).hasFDerivAt.prodMk
          ((hE₀.1.differentiable (by simp) (ι z)).hasFDerivAt.comp z
            ((hasFDerivAt_id z).prodMk (hasFDerivAt_const _ z)))
      rw [h.fderiv]
      rfl
    obtain ⟨U, hU, hzU, hMU⟩ := hE₀.2.2
    have hEz : ∀ z ∈ P, ι z ∈ U → ∀ u,
        ((u, 0) : (Fin r → ℝ) × (Fin n → ℝ)) ∈ verticalSpace (σM 0).M (z, (t, s₀)) →
        fderiv ℝ E₀ (ι z) (u, 0) = 0 := by
      intro z hz hzU' u hu
      obtain ⟨hzM', c', E', -, hE', -⟩ := (σM 0).submersion _ hz.1
      have hu' : ((u, 0) : Ambient r n 0) ∈
          tangentSpace (Total.toAmbient '' (σM 0).M) (ι z) := hu
      rw [hι, tangentSpace_eq_ker hE' hzM', LinearMap.mem_ker] at hu'
      obtain ⟨γ, hγ, hγ0, hγM⟩ := hE'.exists_curve hzM' hu'
      have h1 : HasDerivAt (E₀ ∘ γ) (fderiv ℝ E₀ (ι z) (u, 0)) 0 :=
        HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
          (hE₀.1.differentiable (by simp) _).hasFDerivAt hγ (hγ0.trans (hι z).symm).symm
      refine h1.unique ((hasDerivAt_const (0 : ℝ) (0 : Fin c → ℝ)).congr_of_eventuallyEq ?_)
      filter_upwards [hγM, hγ.continuousAt.preimage_mem_nhds
        (hU.mem_nhds (hγ0 ▸ (hι z ▸ hzU')))] with v hv hvU
      exact (hMU ▸ (⟨hv, hvU⟩ : γ v ∈ _ ∩ U) : γ v ∈ E₀ ⁻¹' {0} ∩ U).1
    have hĜinj : ∀ u, fderiv ℝ Ĝ z₀ u = 0 → u = 0 := by
      intro u hu
      rw [hĜ', Prod.mk_eq_zero] at hu
      have hv : ((u, 0) : (Fin r → ℝ) × (Fin n → ℝ)) ∈
          verticalSpace (σM 0).M (z₀, (t, s₀)) := by
        show ((u, 0) : Ambient r n 0) ∈ tangentSpace (Total.toAmbient '' (σM 0).M) _
        rw [tangentSpace_eq_ker hE₀ hzM, LinearMap.mem_ker]
        exact hu.2
      exact (hσinj ⟨((z₀, (t, s₀)), (u, 0)), ⟨hz₀.1, hv⟩, hz₀.2⟩ (q0 z₀ hz₀) rfl
        (hu.1.trans (map_zero _).symm)).2
    obtain ⟨Λ₀, hΛ₀⟩ := LinearMap.exists_leftInverse_of_injective
      (fderiv ℝ Ĝ z₀ : (Fin r → ℝ) →ₗ[ℝ] (Fin r₂ → ℝ) × (Fin c → ℝ))
      (LinearMap.ker_eq_bot'.2 hĜinj)
    let Λ : (Fin r₂ → ℝ) × (Fin c → ℝ) →L[ℝ] Fin r → ℝ := LinearMap.toContinuousLinearMap Λ₀
    obtain ⟨ζ, hζ, hζq, -⟩ := exists_smooth_localInverse (q := fun z => Λ (Ĝ z))
      (Λ.contDiff.comp hĜs) (x := z₀) fun v => by
        have h : HasFDerivAt (fun z => Λ (Ĝ z)) (Λ.comp (fderiv ℝ Ĝ z₀)) z₀ :=
          Λ.hasFDerivAt.comp z₀ (hĜs.differentiable (by simp) z₀).hasFDerivAt
        rw [h.fderiv]
        exact LinearMap.congr_fun hΛ₀ v
    let Φ : (Fin r₂ → ℝ) × (Fin c → ℝ) → Fin r → ℝ := ζ ∘ Λ
    have hΦ : ContDiff ℝ ∞ Φ := hζ.comp Λ.contDiff
    have hΦ' : ∀ᶠ z in 𝓝 z₀, ∀ u, fderiv ℝ Φ (Ĝ z) (fderiv ℝ Ĝ z u) = u := by
      filter_upwards [hζq.eventually_nhds] with z hz u
      have h : HasFDerivAt (Φ ∘ Ĝ) (ContinuousLinearMap.id ℝ _) z :=
        (hasFDerivAt_id z).congr_of_eventuallyEq hz
      exact DFunLike.congr_fun (((hΦ.differentiable (by simp) _).hasFDerivAt.comp z
        (hĜs.differentiable (by simp) z).hasFDerivAt).unique h) u
    let Y : (Fin r → ℝ) × ℝ → Fin r → ℝ := fun p => p.1 + p.2 • δ
    have hY : ContDiff ℝ ∞ Y := contDiff_fst.add (contDiff_snd.smul contDiff_const)
    let φ : (Fin r → ℝ) × ℝ → Fin r → ℝ := fun p => Φ (H (Y p), 0)
    let A : (Fin r → ℝ) × ℝ → (Fin r → ℝ) →L[ℝ] Fin r → ℝ := fun p =>
      (fderiv ℝ Φ (H (Y p), 0)).comp
        ((ContinuousLinearMap.inl ℝ (Fin r₂ → ℝ) (Fin c → ℝ)).comp (fderiv ℝ H (Y p)))
    have hHY : ContDiff ℝ ∞ fun p => ((H (Y p), 0) : (Fin r₂ → ℝ) × (Fin c → ℝ)) :=
      (hHs.comp hY).prodMk contDiff_const
    have hA : ContDiff ℝ 1 A :=
      ((hΦ.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).comp (hHY.of_le (by simp))).clm_comp
        ((contDiff_const (c := ContinuousLinearMap.inl ℝ (Fin r₂ → ℝ) (Fin c → ℝ))).clm_comp
          ((hHs.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).comp (hY.of_le (by simp))))
    refine ⟨φ, A, ((hΦ.comp hHY).of_le (by simp)).contDiffAt, hA.contDiffAt, ?_⟩
    -- the moved point tends to the pushed one
    let K : Set (Fin r → ℝ) := Prod.fst '' (((σM 0).M ∩ Prod.snd ⁻¹' {(t, s₀)}) ∩
      {x | ∀ c : Fin r, (c : ℕ) < k - (jc : ℕ) → 0 ≤ x.1 c})
    have hK : IsCompact K := by
      refine (((σM 0).proper _ ?_ isCompact_singleton).inter_right ?_).image continuous_fst
      · rintro _ rfl
        rw [(hσM 0).1]
        exact ht₀ s₀
      · simp only [Set.ofPred_forall]
        exact isClosed_iInter fun c => isClosed_iInter fun _ =>
          isClosed_le continuous_const ((continuous_apply c).comp continuous_fst)
    set dom : Set ((Fin r → ℝ) × ℝ) := W ×ˢ Ico 0 c₀
    have hlim : Tendsto f (𝓝[dom] (θ, τ)) (𝓝 z₀) := by
      have hspec : ∀ᶠ p in 𝓝[dom] (θ, τ), f p ∈ P ∧ G (f p) = H (Y p) :=
        eventually_nhdsWithin_of_forall fun p hp => hfspec p.1 hp.1 p.2 hp.2.1 hp.2.2
      refine hK.tendsto_nhds_of_unique_mapClusterPt
        (hspec.mono fun p hp => ⟨(f p, (t, s₀)), ⟨⟨hp.1.1, rfl⟩, hp.1.2⟩, rfl⟩) fun z hz hcl => ?_
      obtain ⟨⟨z', u⟩, ⟨⟨hzM', hu⟩, hzc⟩, rfl⟩ := hz
      obtain rfl : u = (t, s₀) := hu
      have hev : Tendsto (fun p => G (f p)) (𝓝[dom] (θ, τ)) (𝓝 (H (Y (θ, τ)))) :=
        (((hHs.continuous.comp hY.continuous).tendsto _).mono_left nhdsWithin_le_nhds).congr'
          (hspec.mono fun p hp => hp.2.symm)
      have hcl' := hcl.continuousAt_comp (f := G) hGs.continuous.continuousAt
      exact hGinj z' ⟨hzM', hzc⟩ z₀ hz₀ ((eq_of_nhds_neBot (hcl'.clusterPt.mono hev)).trans
        ((hfiff θ hθ τ hτ.1 hτ.2).1 hfix).symm)
    have hgood : ∀ᶠ p in 𝓝 (θ, τ), p.2 < c₀ ∧ (p.1 ∈ W → 0 ≤ p.2 →
        (∀ u, fderiv ℝ Φ (Ĝ (f p)) (fderiv ℝ Ĝ (f p) u) = u) ∧ Φ (Ĝ (f p)) = f p ∧
          ι (f p) ∈ U ∧ f p R < c₀) := by
      have h : ∀ᶠ z in 𝓝 z₀, (∀ u, fderiv ℝ Φ (Ĝ z) (fderiv ℝ Ĝ z u) = u) ∧ Φ (Ĝ z) = z ∧
          ι z ∈ U ∧ z R < c₀ :=
        hΦ'.and (hζq.and (((hιs.continuous.tendsto z₀).eventually (hU.mem_nhds hzU)).and
          (((continuous_apply R).tendsto z₀).eventually (gt_mem_nhds (hz₀R.trans_lt hτ.2)))))
      have hc : ∀ᶠ p : (Fin r → ℝ) × ℝ in 𝓝 (θ, τ), p.2 < c₀ :=
        (continuous_snd.tendsto (θ, τ)).eventually (gt_mem_nhds hτ.2)
      filter_upwards [hc, eventually_nhdsWithin_iff.1 (hlim.eventually h)] with p hpc hp
      exact ⟨hpc, fun h1 h2 => hp ⟨h1, h2, hpc⟩⟩
    filter_upwards [hgood] with p ⟨hpc, hp⟩
    refine ⟨fun v b => ?_, fun hx hb => ?_⟩
    · have hd : HasFDerivAt φ ((A p).comp (ContinuousLinearMap.fst ℝ (Fin r → ℝ) ℝ +
          (ContinuousLinearMap.snd ℝ (Fin r → ℝ) ℝ).smulRight δ)) p :=
        ((hΦ.differentiable (by simp) _).hasFDerivAt.comp (Y p)
          ((hHs.differentiable (by simp) _).hasFDerivAt.prodMk (hasFDerivAt_const _ _))).comp p
          (hasFDerivAt_fst.add (hasFDerivAt_snd.smul_const δ))
      rw [hd.fderiv]
      rfl
    obtain ⟨hd, hleft, hzU', hzc⟩ := hp hx hb
    obtain ⟨hfP, hfG⟩ := hfspec p.1 hx p.2 hb hpc
    have hE : E₀ (ι (f p)) = 0 :=
      (hMU ▸ (⟨⟨_, hfP.1, rfl⟩, hzU'⟩ : ι (f p) ∈ Total.toAmbient '' (σM 0).M ∩ U) :
        ι (f p) ∈ E₀ ⁻¹' {0} ∩ U).1
    have hĜf : Ĝ (f p) = (H (Y p), 0) := Prod.ext hfG hE
    have hφf : φ p = f p := (congrArg Φ hĜf).symm.trans hleft
    obtain ⟨hy, hyR⟩ := hline p.1 hx p.2 hb hpc
    have hback : T₀ (φ p) = Function.update (f p) R 0 := by rw [hT₀, hφf]
    refine ⟨hφf.symm, hback ▸ hproj _ hfP hzc, fun v y hv => ?_, fun u y hu => ?_⟩
    · obtain ⟨q, hq, rfl, rfl⟩ := hv
      obtain ⟨q₁, h11, h12, h13⟩ := X.exists_cornerBundle_update_radial (hcol i j) hG hR q
        (by rw [show q.1.1.1 = p.1 from congrArg Prod.fst hq, hx.2]; exact hc₀) hb hpc
      have hq₁ : q₁.1.1 = (Y p, (t, s₀)) := by
        rw [h11, show q.1.1.1 = p.1 from congrArg Prod.fst hq,
          show q.1.1.2 = (t, s₀) from congrArg Prod.snd hq]
        exact Prod.ext (hadd _ hx.2 _).symm rfl
      obtain ⟨q', h1, -, h3, h4, h5⟩ := hstep _ hy (hyR.trans_lt hpc) q₁ hq₁
      have hq' : q'.1.1.1 = f p := (hfu p _ (hP q' h1) h3).symm
      have hAv : A p q.1.2.1 = q'.1.2.1 := by
        have hv : fderiv ℝ E₀ (ι (f p)) (q'.1.2.1, 0) = 0 :=
          hEz _ hfP hzU' _ (hq' ▸ hvert q' h1)
        refine Eq.trans ?_ (hd q'.1.2.1)
        rw [hĜf, hĜ', hv, ← hq', h4, h12]
        rfl
      obtain ⟨q₂, h21, h22, h23⟩ := X.exists_cornerBundle_update_radial (hcol i j) hG hR q'
        (hq'.symm ▸ hzc) le_rfl hc₀
      refine ⟨q₂, ?_, (congrArg Prod.fst h22).trans hAv.symm, h23.trans (h5.trans h13)⟩
      rw [h21, h1, hback, hq']
    · obtain ⟨q, hq, -, rfl⟩ := hu
      have hqz : q.1.1.1 = Function.update (f p) R 0 :=
        (congrArg Prod.fst hq).trans hback
      have hfR : 0 ≤ f p R := hfP.2 R hRm
      obtain ⟨q', h11, -, h13⟩ := X.exists_cornerBundle_update_radial (hcol i j) hG hR q
        (by rw [hqz, Function.update_self]; exact hc₀) hfR hzc
      have hq' : q'.1.1 = (f p, (t, s₀)) := by
        rw [h11, hqz, show q.1.1.2 = (t, s₀) from congrArg Prod.snd hq, Function.update_idem,
          Function.update_eq_self]
      obtain ⟨q₀', h01, -, h03, -, h05⟩ := hstep _ hy (hyR.trans_lt hpc) (q0 _ hy) rfl
      obtain ⟨b, L, hL⟩ := hlin (Y p, (t, s₀)) hy.1 hy.2
      obtain ⟨b', L', hL'⟩ := hlin (f p, (t, s₀)) hfP.1 hfP.2
      have hq₀' : q₀'.1.1 = (f p, (t, s₀)) := Prod.ext (hfu p _ (hP _ h01) h03).symm h01
      obtain rfl : b' = b := by
        rw [hL' q₀' hq₀', hL (q0 _ hy) rfl] at h05
        exact congrArg TotalSpace.proj h05
      let ξ := L.symm (L' ⟨q'.1.2, hq' ▸ q'.2.1.2⟩)
      let q₁ : cornerBundle (σM 0).M (k - (jc : ℕ)) := ⟨((Y p, (t, s₀)), ξ.1), ⟨hy.1, ξ.2⟩, hy.2⟩
      have hF : F q₁ = F q' := by
        rw [hL' q' hq', hL q₁ rfl]
        exact congrArg (TotalSpace.mk b') (L.apply_symm_apply _)
      obtain ⟨q₂, h21, -, h23⟩ := X.exists_cornerBundle_update_radial (hcol i j) hG hR q₁
        (hyR.trans_lt hpc) le_rfl hc₀
      refine ⟨q₂.1.2.1, q₂, ?_, rfl, h23.trans (hF.trans h13)⟩
      rw [h21]
      refine Prod.ext ?_ rfl
      show Function.update (p.1 + p.2 • δ) R 0 = p.1
      rw [hadd _ hx.2, Function.update_idem, Function.update_eq_self_iff.2 hx.2.symm]
  -- so every point of the wall is pushed to its pushed image
  obtain ⟨q, hq, hqt, -⟩ := X.exists_cornerBundle_of_mem_linkVectors jc hG (ht₀ s₀) hh hp
  set x := q.1.1.1
  have hpx : p = extendZero r x := congrArg Prod.fst hq
  have hxW : x ∈ W := ⟨hP q hqt, by rw [← hzR x, ← hpx]; exact hp0⟩
  have hGH : G (x + a • δ) = H (x + a • δ) := by
    have hc : IsClosed {z : Fin r → ℝ | G (z + a • δ) = H (z + a • δ)} :=
      isClosed_eq (hGs.continuous.comp (by fun_prop)) (hHs.continuous.comp (by fun_prop))
    refine hc.closure_subset_iff.2 (Subset.refl _) (mem_closure_iff.2 fun o ho hxo => ?_)
    obtain ⟨z, hz, hzf⟩ := hdense (o ∩ W) inter_subset_right
      (fun z hz => mem_nhdsWithin.2 ⟨o, ho, hz.1, Subset.refl _⟩) ⟨x, hxo, hxW⟩
    exact ⟨z, hz.1, (hfiff z hz.2 a ha hac).1 (hzf a ⟨ha, hac⟩)⟩
  rw [hadd x hxW.2] at hGH
  have hy := (hline x hxW a ha hac).1
  rw [hadd x hxW.2] at hy
  have h1 := hσq (q0 _ hy)
  have h0 := hσq (q0 x hxW.1)
  have he0 : extendZero r (0 : Fin r → ℝ) = 0 := funext fun c => by simp [extendZero]
  simp only [q0, Prod.fst_zero, he0] at h0 h1
  rw [extendZero_update_fin, hR, ← hpx] at h1
  rw [← hpx] at h0
  rw [congrArg Prod.fst h1, congrArg Prod.fst h0, hGH, ← hadd x hxW.2, hHline x hxW,
    extendZero_update_fin, hR₂]

end StructuredSingularityDatum

end CobordismSingularities
