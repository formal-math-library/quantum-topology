import Canon.CobordismSingularities.Structured.Proofs.Extend.Flatten.LinkBand
import Canon.CobordismSingularities.Structured.Proofs.Extend.Flatten.Correction.Link

/-!
# The radial coordinate of a wall at the corners of its links

Near the corners the coordinate of codimension `i₀ + 1` of the wall of a larger codimension
`i + 1` is that of the vector of the link and moves with it; it vanishes at the corners alone.

## Main results

* `CobordismSingularities.Extend.exists_cornerTranslate`: the identification along the band.
* `CobordismSingularities.Extend.coord_eq_zero_of_wallFun`: the converse at the corner.
-/

open Bundle Function HigherBord Set

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m l : ℕ} {X : SingularityShape n k} {K : Fin n → ℕ} {i₀ i : Fin k}
  {p : X.toStructured.Tuple m K l} {β : Fin m}

/-- The identification inside a link is the product, with no radial part. -/
theorem mem_linkWall_toStructured (hX : ∀ i x, X.IsLink i x) (hi : i₀ < i)
    {j : Fin ((i₀ : ℕ) + 1)}
    {eS : (PointVector × (ℝ × (X.toStructured.bundle i.succ).Total)) ×
      (X.toStructured.bundle i₀.succ).Total}
    (hS : eS ∈ X.toStructured.link i (⟨i₀, hi⟩ : Fin (i : ℕ)).succ) {e : PointVector}
    (he : (eS.2.proj, e) ∈ X.toStructured.linkVectors i₀ j) :
    (((eS.1.2.2.proj, eS.1.1), e), productPoint i i₀ eS.1.1 e) ∈
        X.toStructured.linkWall i ⟨i₀, hi⟩ j ∧
      (productPoint i i₀ eS.1.1 e).1 (radialCoord i i₀) = 0 ∧
      (productPoint i i₀ eS.1.1 e).2 (radialCoord i i₀) = 0 := by
  obtain ⟨zS, hzS, hv, -, h2⟩ := hS
  obtain ⟨⟨⟨e', bw⟩, v⟩, ⟨zE, hE, hv', -, -⟩, he'⟩ := he
  obtain ⟨hx, rfl⟩ := Prod.ext_iff.1 he'
  refine ⟨⟨zS, hzS, hv, zE, ?_, hv', rfl⟩, hv ▸ productPoint_radialCoord X hX hi hzS _⟩
  exact (congrArg (fun x => zE ∈ X.link i₀ x.ofTopology j)
    ((congrArg TotalSpace.proj h2).trans hx.symm)).mpr hE

/-- **Along the band the coordinate and component of the wall are those of the link.** -/
theorem exists_cornerTranslate (hk : k ≤ n) (hX : ∀ i x, X.IsLink i x) (hi : i₀ < i) {W : ℝ}
    (hW : 0 < W) (hwide : ∀ z ∈ p.strata i.succ β, IsWideLink X i z.2.proj.ofTopology W)
    (j : Fin ((i₀ : ℕ) + 1)) :
    ∃ δ : (Fin n → ℝ) × ExtSimplex l → ℝ, ContinuousOn δ (boxFamily p.intervals) ∧
      (∀ t ∈ boxFamily p.intervals, 0 < δ t ∧ δ t ≤ W) ∧
      ∀ q ∈ wallSource p i (j.castLE (Nat.succ_le_succ (Fin.le_def.1 hi.le))) β,
        q.2.1 (radialCoord i i₀) < δ q.1.1.2 →
          0 ≤ q.2.1 (radialCoord i i₀) ∧
          (wallFun p i (j.castLE (Nat.succ_le_succ (Fin.le_def.1 hi.le))) β q).1
              (radialCoord k i₀) = q.2.1 (radialCoord i i₀) ∧
          (wallFun p i (j.castLE (Nat.succ_le_succ (Fin.le_def.1 hi.le))) β q).2
              (radialCoord k i₀) = q.2.2 (radialCoord i i₀) ∧
          ∀ a b : ℝ, 0 ≤ a → a < δ q.1.1.2 →
            (q.1, (update q.2.1 (radialCoord i i₀) a, update q.2.2 (radialCoord i i₀) b)) ∈
                wallSource p i (j.castLE (Nat.succ_le_succ (Fin.le_def.1 hi.le))) β ∧
              wallFun p i (j.castLE (Nat.succ_le_succ (Fin.le_def.1 hi.le))) β
                  (q.1, (update q.2.1 (radialCoord i i₀) a, update q.2.2 (radialCoord i i₀) b)) =
                (update (wallFun p i (j.castLE (Nat.succ_le_succ (Fin.le_def.1 hi.le))) β q).1
                    (radialCoord k i₀) a,
                  update (wallFun p i (j.castLE (Nat.succ_le_succ (Fin.le_def.1 hi.le))) β q).2
                    (radialCoord k i₀) b) := by
  obtain ⟨ε, hc, hpos, hnest⟩ := p.2.2.2.2.2.1 i ⟨i₀, hi⟩ j β
  refine ⟨fun t => min (ε t) W, hc.inf continuousOn_const,
    fun t ht => ⟨lt_min (hpos t ht) hW, min_le_right _ _⟩, fun q hq hlt => ?_⟩
  obtain ⟨zS, hS, zE, hE, hproj, rfl⟩ := hq
  obtain ⟨h1, h2⟩ := lt_min_iff.1 hlt
  have hwS : IsWideLink X i zE.1.2.2.proj.ofTopology W := hproj.symm ▸ hwide zS hS
  obtain ⟨eS₀, heS₀, e, b₀, hu, hbw, -, hev, -, -, hcorner, -⟩ :=
    exists_corner_of_lt hX hi hwS hE h2
  obtain ⟨v, hv⟩ := (isRegularLink_toStructured hk hX i _).full eS₀ heS₀ 0 zS.2
    (by rw [hbw, hproj])
  let eS : (PointVector × (ℝ × (X.toStructured.bundle i.succ).Total)) ×
      (X.toStructured.bundle i₀.succ).Total := ((eS₀.1.1, (0, zS.2)), v)
  have hlab : v.proj = eS₀.2.proj := (isRegularLink_toStructured hk hX i _).proj_eq _ hv _ heS₀
    (show zS.2.proj = eS₀.1.2.2.proj by rw [hbw, hproj]) rfl
  have hev' : (eS.2.proj, e) ∈ X.toStructured.linkVectors i₀ j := by
    show (v.proj, e) ∈ _
    rw [hlab]
    exact hev
  obtain ⟨hlw, hp1, hp2⟩ := mem_linkWall_toStructured hX hi (eS := eS) hv hev'
  have hy : (zS.1, eS.1.1) ∈ wallSource p i (⟨i₀, hi⟩ : Fin (i : ℕ)).succ β :=
    ⟨zS, hS, eS, hv, rfl, rfl⟩
  let y := wallFun p i (⟨i₀, hi⟩ : Fin (i : ℕ)).succ β (zS.1, eS.1.1)
  let zy : FamilyVector n l := ((Pi.single (radialCoord k i) 0 + y.1, zS.1.1.2),
    (Pi.single (radialCoord k i) 0 + y.2, zS.1.2.2))
  have hzy : (zy, e) ∈ wallSource p i₀ j β := mem_wallSource_iff.2
    ⟨_, mem_strata_of_mem_link (p := p) hS hv, by simp [zy, y, wallImage, eS], hev'⟩
  have hb : zS.1.1.2 ∈ boxFamily p.intervals := p.subset_box i.succ β hS
  have key : ∀ a b : ℝ, 0 ≤ a → a < ε zS.1.1.2 →
      (zS.1, cornerPoint i i₀ a b eS.1.1 e) ∈
          wallSource p i (j.castLE (Nat.succ_le_succ (Fin.le_def.1 hi.le))) β ∧
        wallFun p i (j.castLE (Nat.succ_le_succ (Fin.le_def.1 hi.le))) β
            (zS.1, cornerPoint i i₀ a b eS.1.1 e) =
          (update (wallFun p i₀ j β (zy, e)).1 (radialCoord k i₀) a,
            update (wallFun p i₀ j β (zy, e)).2 (radialCoord k i₀) b) := by
    intro a b ha ha'
    obtain ⟨-, -, hr1, hr2⟩ := wallFun_proj hzy
    have hm := hnest zS hS eS hv y e (wallFun p i₀ j β (zy, e)) (productPoint i i₀ eS.1.1 e)
      0 a 0 b le_rfl (hpos _ hb) ha ha' rfl (mem_walls_iff.2 ⟨hy, rfl⟩)
      (mem_walls_iff.2 ⟨hzy, rfl⟩) hlw
    obtain ⟨hm1, hm2⟩ := mem_walls_iff.1 hm
    refine ⟨hm1, hm2.trans ?_⟩
    simp only [Pi.single_zero, sub_zero, single_add_eq_update hr1, single_add_eq_update hr2]
  have hq : zE.1.1 = cornerPoint i i₀ (zE.1.1.1 (radialCoord i i₀)) b₀ eS.1.1 e := hcorner
  obtain ⟨-, hval⟩ := key _ b₀ hu h1
  rw [← hq] at hval
  refine ⟨hu, ?_, ?_, fun a b ha ha' => ?_⟩
  · show (wallFun p i _ β (zS.1, zE.1.1)).1 _ = _
    rw [hval]
    exact update_self ..
  · show (wallFun p i _ β (zS.1, zE.1.1)).2 _ = zE.1.1.2 (radialCoord i i₀)
    rw [hval]
    refine (update_self ..).trans ?_
    rw [hq, cornerPoint_eq_update ⟨hp1, hp2⟩]
    exact (update_self (f := (productPoint i i₀ eS.1.1 e).2) _ b₀).symm
  · have he' : ((update zE.1.1.1 (radialCoord i i₀) a, update zE.1.1.2 (radialCoord i i₀) b) :
        PointVector) = cornerPoint i i₀ a b eS.1.1 e := by
      rw [hq, cornerPoint_eq_update ⟨hp1, hp2⟩, cornerPoint_eq_update ⟨hp1, hp2⟩]
      simp only [update_idem]
    show (zS.1, _) ∈ _ ∧ wallFun p i _ β (zS.1, _) = _
    obtain ⟨hk1, hk2⟩ := key a b ha (lt_min_iff.1 ha').1
    rw [he', hval]
    simp only [update_idem]
    exact ⟨hk1, hk2⟩

/-- **The coordinate of the wall vanishes at the corners alone.** -/
theorem coord_eq_zero_of_wallFun (hk : k ≤ n) (hX : ∀ i x, X.IsLink i x) (hi : i₀ < i)
    {j : Fin ((i₀ : ℕ) + 1)} {q : FamilyVector n l × PointVector}
    (hq : q ∈ wallSource p i (j.castLE (Nat.succ_le_succ (Fin.le_def.1 hi.le))) β)
    (h0 : (wallFun p i (j.castLE (Nat.succ_le_succ (Fin.le_def.1 hi.le))) β q).1
      (radialCoord k i₀) = 0) : q.2.1 (radialCoord i i₀) = 0 := by
  obtain ⟨ε, -, hpos, hnest⟩ := p.2.2.2.2.2.1 i ⟨i₀, hi⟩ j β
  have hreg := isRegularLink_toStructured hk hX i
    (j.castLE (Nat.succ_le_succ (Fin.le_def.1 hi.le)))
  have hq0 := zero_mem_wallSource hreg hq
  let y₀ := wallFun p i (j.castLE (Nat.succ_le_succ (Fin.le_def.1 hi.le))) β
    ((q.1.1, 0), (q.2.1, 0))
  have hy1 : y₀.1 =
      (wallFun p i (j.castLE (Nat.succ_le_succ (Fin.le_def.1 hi.le))) β q).1 :=
    wallFun_fst_eq hq0 hq rfl rfl
  have hy2 : y₀.2 = 0 := by
    have := congrArg Prod.snd (wallFun_smul_add hreg hq0 hq0 rfl rfl 0 0).2
    simpa [y₀] using this
  obtain ⟨⟨z, hz, hzy⟩, hr1, hr2⟩ : wallImage p i
      (j.castLE (Nat.succ_le_succ (Fin.le_def.1 hi.le))) β ((q.1.1, 0), (q.2.1, 0)) ∈
      wallVectors p i (j.castLE (Nat.succ_le_succ (Fin.le_def.1 hi.le))) β := by
    rw [← wallImage_image hreg]
    exact mem_image_of_mem _ hq0
  have hz1 : z.1.1.1 (radialCoord k i₀) = 0 := by
    rw [hzy]
    show y₀.1 _ = 0
    rw [hy1, h0]
  have hz2 : z.1.2.1 (radialCoord k i₀) = 0 := by
    rw [hzy]
    show y₀.2 _ = 0
    rw [hy2]
    rfl
  obtain ⟨zy, hzyS, e, hev, hsrc, himg⟩ :=
    exists_mem_link_of_mem_strata (p := p) (i := i₀) (j := j) hz hz1 hz2
  have hmem : radialCoord k i ∈ stratumCoords k ((i₀ : ℕ) + 1) := by
    left
    have := i.isLt
    have : (i₀ : ℕ) < i := hi
    simp only [radialCoord]
    omega
  obtain ⟨h1, h2, -, -⟩ := wallFun_proj hsrc
  have hzy1 : zy.1.1.1 (radialCoord k i) = 0 := by
    rw [← h1, indicator_of_mem hmem,
      show (wallFun p i₀ j β (zy.1, e)).1 = y₀.1 from congrArg (fun y => y.1.1) (himg.trans hzy)]
    exact hr1
  have hzy2 : zy.1.2.1 (radialCoord k i) = 0 := by
    rw [← h2, indicator_of_mem hmem,
      show (wallFun p i₀ j β (zy.1, e)).2 = y₀.2 from congrArg (fun y => y.2.1) (himg.trans hzy)]
    exact hr2
  obtain ⟨zS, hS, eS₁, heS, hys, hyimg⟩ := exists_mem_link_of_mem_strata (p := p) (i := i)
    (j := (⟨i₀, hi⟩ : Fin (i : ℕ)).succ) hzyS hzy1 hzy2
  let eS : (PointVector × (ℝ × (X.toStructured.bundle i.succ).Total)) ×
      (X.toStructured.bundle i₀.succ).Total := ((eS₁, (0, zS.2)), zy.2)
  have hev' : (eS.2.proj, e) ∈ X.toStructured.linkVectors i₀ j :=
    ⟨_, hev, rfl⟩
  obtain ⟨hlw, hp1, -⟩ := mem_linkWall_toStructured hX hi (eS := eS) heS hev'
  have hb : zS.1.1.2 ∈ boxFamily p.intervals := p.subset_box i.succ β hS
  have hm := hnest zS hS eS heS (wallFun p i (⟨i₀, hi⟩ : Fin (i : ℕ)).succ β (zS.1, eS₁)) e
    (wallFun p i₀ j β (zy.1, e))
    (productPoint i i₀ eS₁ e) 0 0 0 0 le_rfl (hpos _ hb) le_rfl (hpos _ hb) rfl
    (mem_walls_iff.2 ⟨hys, rfl⟩) (by
      have : ((Pi.single (radialCoord k i) (0 : ℝ) +
            (wallFun p i (⟨i₀, hi⟩ : Fin (i : ℕ)).succ β (zS.1, eS₁)).1, zS.1.1.2),
          (Pi.single (radialCoord k i) (0 : ℝ) +
            (wallFun p i (⟨i₀, hi⟩ : Fin (i : ℕ)).succ β (zS.1, eS₁)).2, zS.1.2.2)) =
          zy.1 := by
        rw [← hyimg]
        simp [wallImage]
      rw [this]
      exact mem_walls_iff.2 ⟨hsrc, rfl⟩) hlw
  obtain ⟨hm1, hm2⟩ := mem_walls_iff.1 hm
  simp only [Pi.single_zero, zero_add, sub_zero] at hm1 hm2
  have heq : (zS.1, productPoint i i₀ eS₁ e) =
      ((q.1.1, (0 : (ℕ → ℝ) × (Fin n → ℝ))), (q.2.1, (0 : ℕ → ℝ))) := by
    refine injOn_wallImage hm1 hq0 ?_
    rw [← hzy, ← himg]
    unfold wallImage
    rw [hm2]
    exact Prod.ext (Prod.ext rfl (congrArg (fun y => y.1.2) hyimg :))
      (Prod.ext rfl (congrArg (fun y => y.2.2) hyimg :))
  rw [← show (productPoint i i₀ eS₁ e).1 = q.2.1 from congrArg (fun x => x.2.1) heq]
  exact hp1

end CobordismSingularities.Extend
