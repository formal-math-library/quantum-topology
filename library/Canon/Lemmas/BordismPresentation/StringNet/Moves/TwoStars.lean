import Canon.Lemmas.BordismPresentation.StringNet.Value.Invariants
import Canon.Lemmas.BordismPresentation.StringNet.Value.Marks
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.Twist

/-!
# Two vertices joined across the middle of a disc

If the lower and the upper half of a disc each hold one vertex with straight legs, one leg of
either running to the centre, the disc has as value the composite of the two colours along that
leg.

## Main result

* `BordismPresentation.StringNets.hasValue_two_stars`.
-/

namespace BordismPresentation.StringNets

open Set CategoryTheory MonoidalCategory
open _root_.BordismPresentation.StringNet
open scoped Manifold ComplexConjugate

universe s v u

/-- Vectors above the axis that follow the downward direction counterclockwise, seen from points
just above the origin, follow each other counterclockwise at the origin. -/
theorem cross_pos_of_ccwVec_down {β γ : ℂ} (hβ : 0 < β.im) (hγ : 0 < γ.im) (hne : cross β γ ≠ 0)
    (h : ∀ ε : ℝ, 0 < ε → ε < min β.im γ.im → ε < 1 / 2 →
      CcwVec (-(ε • Complex.I)) (β - ε • Complex.I) (γ - ε • Complex.I)) :
    0 < cross β γ := by
  by_contra hc
  have hX : cross β γ < 0 := lt_of_le_of_ne (not_lt.1 hc) hne
  obtain ⟨ε, hε, h1, h2, h3⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < min β.im γ.im ∧ ε < 1 / 2 ∧
      cross β γ - ε * (β.re - γ.re) < 0 := by
    have hd : 0 < |β.re - γ.re| + 1 := by positivity
    set c := min (min β.im γ.im) (min (1 / 2) (-cross β γ / (|β.re - γ.re| + 1)))
    have hc0 : 0 < c := lt_min (lt_min hβ hγ) (lt_min one_half_pos (div_pos (neg_pos.2 hX) hd))
    refine ⟨c / 2, half_pos hc0, (half_lt_self hc0).trans_le (min_le_left _ _),
      (half_lt_self hc0).trans_le ((min_le_right _ _).trans (min_le_left _ _)), ?_⟩
    have hle : c / 2 < -cross β γ / (|β.re - γ.re| + 1) :=
      (half_lt_self hc0).trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rw [lt_div_iff₀ hd] at hle
    nlinarith [abs_nonneg (β.re - γ.re), neg_abs_le (β.re - γ.re), half_pos hc0]
  rcases h ε hε h1 h2 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;>
    simp [cross] at a b <;> simp only [cross] at h3 hX <;>
    nlinarith [hβ, hγ, hε]

/-- The frontier points off the middle line of the lower or upper half of the square are frontier
points of the square. -/
theorem mem_frontier_unitSquare_of_half {T : Set ℂ} {q : ℂ}
    (hq : q ∈ frontier (unitSquare ∩ T)) (hT : T ∈ nhds q) : q ∈ frontier unitSquare := by
  refine ⟨closure_mono inter_subset_left hq.1, fun h => hq.2 ?_⟩
  exact mem_interior_iff_mem_nhds.2 (Filter.inter_mem (mem_interior_iff_mem_nhds.1 h) hT)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U U' : Set S} {h : ℂ → S}

omit [PivotalCategoryB C] [T2Space S] in
/-- The legs of a star in the upper half, after the one to the centre, follow each other
counterclockwise at the centre. -/
theorem pairwise_cross_of_star (δ : ℝ) (hδ : δ = 1 ∨ δ = -1) (G : ColouredGraph C σ U')
    (hd : IsEmbeddedDisc σ U h) {v : Fin G.numVertices} {m : ℂ} {q : List ℂ}
    (hs : G.toGraphData.IsStar h (unitSquare ∩ {z | 0 ≤ δ * (z.im - 1 / 2)}) v m
      (⟨1 / 2, 1 / 2⟩ :: q))
    (hnd : (((⟨1 / 2, 1 / 2⟩ : ℂ)) :: q).Nodup) (hq : ∀ z ∈ q, z.im ≠ 1 / 2) :
    q.Pairwise fun x y => (0 < δ * (x.im - 1 / 2) ∧ 0 < δ * (y.im - 1 / 2)) ∧
      0 < cross (x - ⟨1 / 2, 1 / 2⟩) (y - ⟨1 / 2, 1 / 2⟩) := by
  set T : Set ℂ := {z | 0 ≤ δ * (z.im - 1 / 2)}
  have hδ2 : δ * δ = 1 := by rcases hδ with rfl | rfl <;> norm_num
  have hδ0 : δ ≠ 0 := fun e => by simp [e] at hδ2
  have hQ : IsPiece (unitSquare ∩ T) := by
    have e : T = upperSide ((δ : ℂ) * Complex.I) (δ / 2) := by
      ext z
      simp [T]
      constructor <;> intro <;> linarith
    rw [e]
    exact isPiece_unitSquare.inter_upperSide _ _
  have hfr : ∀ z ∈ q, z ∈ frontier (unitSquare ∩ T) := fun z hz => hs.2.1 z (.tail _ hz)
  have hside : ∀ z ∈ q, 0 < δ * (z.im - 1 / 2) := fun z hz =>
    lt_of_le_of_ne (hQ.frontier_subset (hfr z hz)).2
      (mul_ne_zero hδ0 (sub_ne_zero.2 (hq z hz))).symm
  have hsq : ∀ z ∈ q, z ∈ frontier unitSquare := fun z hz =>
    mem_frontier_unitSquare_of_half (hfr z hz) (Filter.mem_of_superset
      ((isOpen_lt continuous_const (by fun_prop : Continuous fun z : ℂ => δ * (z.im - 1 / 2))
        ).mem_nhds (hside z hz)) fun w hw => le_of_lt (α := ℝ) hw)
  have hccw := isCcwList_of_isStar (G.ofSubset (subset_univ U')) (hd.mono (subset_univ U))
    (hQ.interior_subset_openUnitSquare hs.1) hs
  rw [IsCcwList, List.triplewise_cons] at hccw
  obtain ⟨hc, hnd'⟩ := List.nodup_cons.1 hnd
  refine (hccw.1.and hnd').imp_of_mem fun {x y} hx hy hxy => ⟨⟨hside x hx, hside y hy⟩, ?_⟩
  have hcentre : (⟨1 / 2, 1 / 2⟩ : ℂ) ∈ interior unitSquare := by
    rw [interior_unitSquare]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num
  have key : 0 < cross ((δ : ℂ) * (x - ⟨1 / 2, 1 / 2⟩)) ((δ : ℂ) * (y - ⟨1 / 2, 1 / 2⟩)) := by
    refine cross_pos_of_ccwVec_down (by simpa using hside x hx) (by simpa using hside y hy)
      (fun e => ?_) fun ε hε hεm hε2 => ?_
    · have e' : cross (x - ⟨1 / 2, 1 / 2⟩) (y - ⟨1 / 2, 1 / 2⟩) = 0 := by
        simp only [cross, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, add_zero] at e ⊢
        linear_combination e - ((x - ⟨1 / 2, 1 / 2⟩).re * (y - ⟨1 / 2, 1 / 2⟩).im -
          (x - ⟨1 / 2, 1 / 2⟩).im * (y - ⟨1 / 2, 1 / 2⟩).re) * hδ2
      have hne : x - (⟨1 / 2, 1 / 2⟩ : ℂ) ≠ 0 := fun e0 => (hsq x hx).2 (sub_eq_zero.1 e0 ▸ hcentre)
      obtain ⟨r, hr⟩ := exists_eq_smul_of_cross_eq_zero hne e'
      have hpos : 0 < r := by
        have hi : y.im - 1 / 2 = r * (x.im - 1 / 2) := by
          simpa using congrArg Complex.im hr
        have := hside y hy
        rw [hi, ← mul_assoc, mul_comm δ r, mul_assoc] at this
        exact pos_of_mul_pos_left this (hside x hx).le
      exact hxy.2 (eq_of_sameRay isPiece_unitSquare.convex hcentre (hsq x hx) (hsq y hy)
        (hr ▸ SameRay.sameRay_pos_smul_right _ hpos))
    · obtain ⟨h1, h2⟩ : ε < δ * (x.im - 1 / 2) ∧ ε < δ * (y.im - 1 / 2) := by
        simpa [lt_min_iff] using hεm
      set z : ℂ := ⟨1 / 2, 1 / 2 + δ * ε⟩
      have hz : z ∈ interior (unitSquare ∩ T) := by
        have hp : 0 < δ * (z.im - 1 / 2) := by simp [z, ← mul_assoc, hδ2, hε]
        have hs' : z ∈ interior unitSquare := by
          rw [interior_unitSquare]
          rcases hδ with rfl | rfl <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [z] <;> linarith
        rw [interior_inter]
        exact ⟨hs', mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset
          ((isOpen_lt continuous_const (by fun_prop : Continuous fun w : ℂ => δ * (w.im - 1 / 2))
            ).mem_nhds hp) fun w hw => le_of_lt (α := ℝ) hw)⟩
      have hz' := (ccw_iff_of_interior hQ.convex hs.1 hz (hs.2.1 _ List.mem_cons_self) (hfr x hx)
        (hfr y hy) (fun e => hc (by rw [e]; exact hx)) hxy.2
        (fun e => hc (by rw [e]; exact hy))).1 hxy.1
      rw [Ccw, ← ccwVec_div_iff (Complex.ofReal_ne_zero.2 hδ0)] at hz'
      have hu : ∀ w : ℂ, (w - z) / (δ : ℂ) = (δ : ℂ) * (w - ⟨1 / 2, 1 / 2⟩) - ε • Complex.I := by
        intro w
        rcases hδ with rfl | rfl <;> apply Complex.ext <;>
          simp [z, Complex.div_re, Complex.div_im] <;> ring
      rw [hu, hu, hu, sub_self, mul_zero, zero_sub] at hz'
      exact hz'
  have e : cross (x - ⟨1 / 2, 1 / 2⟩) (y - ⟨1 / 2, 1 / 2⟩) =
      cross ((δ : ℂ) * (x - ⟨1 / 2, 1 / 2⟩)) ((δ : ℂ) * (y - ⟨1 / 2, 1 / 2⟩)) := by
    rw [cross_mul_mul]
    simp [Complex.normSq_ofReal, hδ2]
  rwa [e]

/-- **The value of two vertices joined across the middle.**  The legs of the lower vertex after
the one to the centre, then those of the upper one, go counterclockwise round the disc. -/
theorem hasValue_two_stars (G : ColouredGraph C σ U') (hd : IsEmbeddedDisc σ U h)
    {vR vL : Fin G.numVertices} {mR mL : ℂ} {a : C × Bool} {V W : List (Leg C)}
    (heR : G.ends vR = a :: V.map Leg.colour)
    (heL : G.ends vL = opposite a :: W.map Leg.colour)
    (hR : G.toGraphData.IsStar h (unitSquare ∩ {z | z.im ≤ 1 / 2}) vR mR
      (⟨1 / 2, 1 / 2⟩ :: V.map Leg.point))
    (hL : G.toGraphData.IsStar h (unitSquare ∩ {z | 1 / 2 ≤ z.im}) vL mL
      (⟨1 / 2, 1 / 2⟩ :: W.map Leg.point))
    (hoff : ∀ x ∈ V ++ W, x.point.im ≠ 1 / 2) :
    HasValue G.toGraphData h unitSquare (V ++ W)
      (glueLines (V.map Leg.colour) [a] (W.map Leg.colour)
        (rotateLine a (V.map Leg.colour) (G.vertexColour vR ≫ castLine heR))
        (G.vertexColour vL ≫ castLine heL) ≫
          castLine (List.map_append (f := Leg.colour)).symm) := by
  set c : ℂ := ⟨1 / 2, 1 / 2⟩ with hcdef
  have hlow : {z : ℂ | (conj Complex.I * z).re ≤ 1 / 2} = {z | z.im ≤ 1 / 2} := by ext z; simp
  have hup : {z : ℂ | (1 / 2 : ℝ) ≤ (conj Complex.I * z).re} = {z | 1 / 2 ≤ z.im} := by ext z; simp
  have hpR : IsPiece (unitSquare ∩ {z : ℂ | z.im ≤ 1 / 2}) := by
    rw [← hlow]; exact isPiece_unitSquare.inter_lowerSide Complex.I (1 / 2)
  have hpL : IsPiece (unitSquare ∩ {z : ℂ | 1 / 2 ≤ z.im}) := by
    rw [← hup]; exact isPiece_unitSquare.inter_upperSide Complex.I (1 / 2)
  have vR' : HasValue G.toGraphData h (unitSquare ∩ {z | z.im ≤ 1 / 2}) (⟨c, a⟩ :: V)
      (G.vertexColour vR ≫ castLine heR) := .vertex (L := ⟨c, a⟩ :: V) vR mR heR hR
  have vL' : HasValue G.toGraphData h (unitSquare ∩ {z | 1 / 2 ≤ z.im})
      (⟨c, opposite a⟩ :: W) (G.vertexColour vL ≫ castLine heL) :=
    .vertex (L := ⟨c, opposite a⟩ :: W) vL mL heL hL
  have nR := (hasLegs_of_isStar G hd hpR (L := ⟨c, a⟩ :: V) heR hR).nodup
  have nL := (hasLegs_of_isStar G hd hpL (L := ⟨c, opposite a⟩ :: W) heL hL).nodup
  have cR : (V.map Leg.point).Pairwise fun x y =>
      (0 < (-1 : ℝ) * (x.im - 1 / 2) ∧ 0 < (-1 : ℝ) * (y.im - 1 / 2)) ∧
        0 < cross (x - c) (y - c) := by
    refine pairwise_cross_of_star (-1) (.inr rfl) G hd (v := vR) (m := mR) ?_ nR
      fun z hz => ?_
    · convert hR using 4 with z
      constructor <;> intro <;> linarith
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
      exact hoff x (List.mem_append_left _ hx)
  have cL : (W.map Leg.point).Pairwise fun x y =>
      (0 < (1 : ℝ) * (x.im - 1 / 2) ∧ 0 < (1 : ℝ) * (y.im - 1 / 2)) ∧
        0 < cross (x - c) (y - c) := by
    refine pairwise_cross_of_star 1 (.inl rfl) G hd (v := vL) (m := mL) ?_ nL
      fun z hz => ?_
    · convert hL using 4 with z
      constructor <;> intro <;> linarith
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
      exact hoff x (List.mem_append_right _ hx)
  have hV : ∀ z ∈ V.map Leg.point, z.im < 1 / 2 := fun z hz => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
    exact lt_of_le_of_ne (hpR.frontier_subset (hR.2.1 _ (.tail _ hz))).2
      (hoff x (List.mem_append_left _ hx))
  have hW : ∀ z ∈ W.map Leg.point, 1 / 2 < z.im := fun z hz => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
    exact lt_of_le_of_ne (hpL.frontier_subset (hL.2.1 _ (.tail _ hz))).2
      (hoff x (List.mem_append_right _ hx)).symm
  have hkey : ∀ z : ℂ, -((z - c) / ((⟨0, 1 / 2⟩ : ℂ) - c)) = ((2 : ℝ) : ℂ) * (z - c) := fun z => by
    rw [show (⟨0, 1 / 2⟩ : ℂ) - c = ((-(1 / 2) : ℝ) : ℂ) by apply Complex.ext <;> simp [hcdef]]
    push_cast
    field_simp
  have hrot : HasValue G.toGraphData h (unitSquare ∩ {z | z.im ≤ 1 / 2}) (V ++ [⟨c, a⟩])
      (rotateLine a (V.map Leg.colour) (G.vertexColour vR ≫ castLine heR) ≫
        castLine (by simp)) := .rotate vR'
  rw [← hlow] at hrot
  rw [← hup] at vL'
  have hcut := HasValue.cut (U := V) (X := [⟨c, a⟩]) (W := W) Complex.I (1 / 2)
    (L₁ := V ++ [⟨c, a⟩]) (L₂ := ⟨c, opposite a⟩ :: W) rfl rfl Complex.I_ne_zero
    (fun x hx => by
      rw [List.mem_singleton.1 hx, interior_unitSquare]
      refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩ <;> norm_num [hcdef])
    (fun x hx => by simpa using hoff x hx) (List.pairwise_singleton _ _)
    ⟨c, by rw [interior_unitSquare]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num [hcdef], ⟨0, 1 / 2⟩,
      ⟨subset_closure (show (_ : ℂ) ∈ unitSquare from
        ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩), by
        rw [interior_unitSquare]; exact fun hh => by simpa using hh.1.1⟩, ⟨1, 1 / 2⟩,
      ⟨subset_closure (show (_ : ℂ) ∈ unitSquare from
        ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩), by
        rw [interior_unitSquare]; exact fun hh => by simpa using hh.1.2⟩,
      by simp, by simp, by simp, ?_⟩ hrot vL'
  · convert hcut using 3
    all_goals first | rfl | simp
  · rw [List.pairwise_map, List.pairwise_append]
    refine ⟨cR.imp fun {x y} hxy => ?_, List.pairwise_cons.2 ⟨fun y hy => ?_,
      cL.imp fun {x y} hxy => ?_⟩, fun x hx y hy => ?_⟩
    · rw [hkey, hkey, Complex.arg_real_mul _ two_pos, Complex.arg_real_mul _ two_pos]
      refine (arg_lt_arg_iff_cross (.inr ⟨?_, ?_⟩)).2 hxy.2 <;> simp [hcdef] <;>
        linarith [hxy.1.1, hxy.1.2]
    · rw [hkey, hkey, Complex.arg_real_mul _ two_pos, Complex.arg_real_mul _ two_pos,
        show (⟨1, 1 / 2⟩ : ℂ) - c = ((1 / 2 : ℝ) : ℂ) by
          apply Complex.ext <;> simp [hcdef]; norm_num,
        Complex.arg_ofReal_of_nonneg (by norm_num)]
      refine (Complex.arg_nonneg_iff.2 ?_).lt_of_ne fun e => ?_
      · have := hW y hy; simp [hcdef]; linarith
      · have := hW y hy
        have h0 := (Complex.arg_eq_zero_iff.1 e.symm).2
        simp [hcdef] at h0
        linarith
    · rw [hkey, hkey, Complex.arg_real_mul _ two_pos, Complex.arg_real_mul _ two_pos]
      refine (arg_lt_arg_iff_cross (.inl ⟨?_, ?_⟩)).2 hxy.2 <;> simp [hcdef] <;>
        linarith [hxy.1.1, hxy.1.2]
    · have hneg : Complex.arg (-((x - c) / ((⟨0, 1 / 2⟩ : ℂ) - c))) < 0 := by
        rw [hkey, Complex.arg_real_mul _ two_pos, Complex.arg_neg_iff]
        have := hV x hx; simp [hcdef]; linarith
      refine hneg.trans_le ?_
      rcases List.mem_cons.1 hy with rfl | hy
      · rw [hkey, Complex.arg_real_mul _ two_pos, Complex.arg_nonneg_iff]
        simp [hcdef]
      · rw [hkey, Complex.arg_real_mul _ two_pos, Complex.arg_nonneg_iff]
        have := hW y hy; simp [hcdef]; linarith

end BordismPresentation.StringNets
