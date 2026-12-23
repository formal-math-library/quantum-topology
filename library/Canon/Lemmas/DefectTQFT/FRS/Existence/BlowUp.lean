/-
Trivalent decompositions of a surface into discs.
-/
import Canon.Lemmas.DefectTQFT.FRS.Existence.CircleCharts
import Canon.Lemmas.DefectTQFT.FRS.Net.CoreFaces
import Canon.Lemmas.DefectTQFT.FRS.Net.Existence
import Canon.Lemmas.DefectTQFT.FRS.Net.Generic

/-!
# Trivalent decompositions

The circles of a decomposition of a surface cross in the interior and meet the boundary one at a
time.  Every crossing and every marked point inside is blown up to a small circle: the new
decomposition has plane faces, three rays at each vertex and is straight elsewhere.

## Main definitions

* `DefectTQFT.Net.TrivalentNet P Q germ`: trivalent decompositions.

## Main results

* `DefectTQFT.Net.exists_trivalentNet`: trivalent decompositions exist.
-/

open Set Metric Topology Filter Real
open scoped Manifold ContDiff RealInnerProductSpace

namespace DefectTQFT.Net

noncomputable section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) ∞ X]

/-- A decomposition with vertices of valence three, the junctions inside and the feet on the
boundary away from the marks `Q`; around an interior mark in `P` a circle, the decomposition
outside it in the sectors around the germ, both read in the chart given for the mark. -/
structure TrivalentNet (P Q : Set X) (germ : X → Plane)
    (chart : X → OpenPartialHomeomorph X (EuclideanHalfSpace 2)) where
  /-- The decomposition. -/
  carrier : Set X
  net : IsNet carrier
  faces : ∀ x ∉ carrier, Nonempty (connectedComponentIn carrierᶜ x ≃ₜ ℝ × ℝ)
  /-- The interior vertices. -/
  junctions : Set X
  junctions_finite : junctions.Finite
  junctions_subset : junctions ⊆ carrier
  junctions_interior : ∀ x ∈ junctions, ¬ (𝓡∂ 2).IsBoundaryPoint x
  /-- The vertices on the boundary. -/
  feet : Set X
  feet_finite : feet.Finite
  feet_boundary : feet ⊆ (𝓡∂ 2).boundary X
  feet_marks : Disjoint feet Q
  trivalent : ∀ x ∈ junctions ∪ feet, ∃ (W : Disc X) (θ : Fin 3 → ℝ → ℝ),
    W.centrePt = x ∧ IsStar carrier W θ
  straight : ∀ x ∈ carrier \ (junctions ∪ feet), ∃ (W : Disc X) (t : ℝ),
    W.centrePt = x ∧ IsStar carrier W ![fun _ => t, fun _ => t + π]
  meets : ∀ x ∈ carrier, (connectedComponentIn carrier x ∩ (junctions ∪ feet)).Nonempty
  /-- The discs around the interior marks. -/
  disc : P → Disc X
  /-- The angles of the germs. -/
  angle : P → ℝ
  /-- The radii of the circles around the interior marks. -/
  rad : P → ℝ
  rad_pos : ∀ p, 0 < rad p
  rad_lt : ∀ p, 3 * rad p < (disc p).radius
  disc_chart : ∀ p : P, (disc p).chart = chart p
  disc_centre : ∀ p : P, (disc p).centrePt = p
  disc_off : ∀ p, (disc p).radius < (disc p).centre 0
  disc_apart : ∀ p p', p ≠ p' → Disjoint (disc p).carrier (disc p').carrier
  germ_eq : ∀ p : P, ∃ a > (0 : ℝ), germ p = a • dir (angle p)
  circle_subset : ∀ p, ∀ y ∈ (disc p).carrier,
    dist ((disc p).coord y) (disc p).centre = rad p → y ∈ carrier
  around : ∀ p, ∀ y ∈ (disc p).carrier, y ∈ carrier →
    dist ((disc p).coord y) (disc p).centre = rad p ∨
      rad p ≤ dist ((disc p).coord y) (disc p).centre ∧
        |⟪(disc p).coord y - (disc p).centre, dir (angle p + π / 2)⟫| ≤
          dist ((disc p).coord y) (disc p).centre / 4
  junctions_around : ∀ p, ∀ y ∈ (disc p).carrier, y ∈ junctions →
    |⟪(disc p).coord y - (disc p).centre, dir (angle p + π / 2)⟫| ≤
      dist ((disc p).coord y) (disc p).centre / 4

omit [IsManifold (𝓡∂ 2) ∞ X] in
/-- Two opposite constant rays along the boundary line. -/
theorem exists_line_boundary [T2Space X] (E : Disc X) (h0 : E.centre 0 = 0) :
    IsStar ((𝓡∂ 2).boundary X) E ![fun _ => π / 2, fun _ => π / 2 + π] := by
  have h := exists_star_boundary E h0
  have hdir : ∀ j : Fin 2, ∀ ρ : ℝ,
      dir ((![fun _ => π / 2, fun _ => π / 2 + π] : Fin 2 → ℝ → ℝ) j ρ) =
        dir (lineAngles j ρ) := fun j ρ => by
    ext i
    fin_cases j <;> fin_cases i <;> simp [lineAngles, cos_add_pi, sin_add_pi]
  refine ⟨two_pos, fun j => ?_, fun j => ?_, fun ρ hρ i j hij => h.separated ρ hρ ?_, ?_⟩
  · fin_cases j <;> exact continuous_const
  · fin_cases j <;> exact contDiffOn_const
  · simpa only [hdir] using hij
  · rw [h.image_eq]
    simp only [rays, polar, hdir]

omit [IsManifold (𝓡∂ 2) ∞ X] in
/-- A boundary point in a disc is on its straight side. -/
theorem Disc.centre_eq_zero (D : Disc X) {x : X} (hx : x ∈ D.carrier)
    (hb : (𝓡∂ 2).IsBoundaryPoint x) : D.centre 0 = 0 :=
  D.centred.resolve_right fun h => D.not_isBoundaryPoint h hx hb

namespace CircleFamily

variable {P Q : Set X} {germ : X → Plane}
  {chart : X → OpenPartialHomeomorph X (EuclideanHalfSpace 2)}
  (F : CircleFamily P Q germ chart)

/-- The boundary with the circles. -/
def carrier : Set X := (𝓡∂ 2).boundary X ∪ ⋃ i, (F.disc i).rim

/-- The points to blow up: the marks and the crossings. -/
def blown : Set X := P ∪ {x | ∃ i j, i ≠ j ∧ x ∈ (F.disc i).rim ∩ (F.disc j).rim}

omit [IsManifold (𝓡∂ 2) ∞ X] in
theorem finite_blown (hP : P.Finite) : F.blown.Finite := by
  refine hP.union ((finite_iUnion fun ij : {ij : Fin F.n × Fin F.n // ij.1 ≠ ij.2} =>
    F.crossings _ _ ij.2).subset ?_)
  rintro x ⟨i, j, hij, hx⟩
  exact mem_iUnion.2 ⟨⟨(i, j), hij⟩, hx⟩

omit [IsManifold (𝓡∂ 2) ∞ X] in
theorem blown_interior (hP : ∀ p ∈ P, ¬ (𝓡∂ 2).IsBoundaryPoint p) {x : X} (hx : x ∈ F.blown) :
    ¬ (𝓡∂ 2).IsBoundaryPoint x := by
  rcases hx with hx | ⟨i, j, hij, hx⟩
  · exact hP x hx
  · exact fun hb => disjoint_left.1 (F.ends_apart i j hij) ⟨hx.1, hb⟩ hx.2

omit [IsManifold (𝓡∂ 2) ∞ X] in
theorem mem_carrier_of_blown {x : X} (hx : x ∈ F.blown) : x ∈ F.carrier := by
  rcases hx with hx | ⟨i, j, -, hx⟩
  · obtain ⟨i, t, -, hx, -⟩ := F.through x hx
    exact Or.inr (mem_iUnion.2 ⟨i, hx.1⟩)
  · exact Or.inr (mem_iUnion.2 ⟨i, hx.1⟩)

omit [IsManifold (𝓡∂ 2) ∞ X] in
theorem isNet_carrier : IsNet F.carrier := F.net

omit [IsManifold (𝓡∂ 2) ∞ X] in
/-- The faces of a circle family are planes. -/
theorem planeFaces_carrier [T2Space X] :
    ∀ x ∉ F.carrier, Nonempty (connectedComponentIn F.carrierᶜ x ≃ₜ ℝ × ℝ) := by
  intro x hx
  obtain ⟨i, hxi, hcells⟩ := F.cells x
  have hwall : (F.disc i).wall ∩ (F.disc i).carrier ⊆ F.carrier := by
    rintro y ⟨hy | hy, -⟩
    exacts [Or.inr (mem_iUnion.2 ⟨i, hy⟩), Or.inl hy]
  obtain ⟨J, hJ, -, hsub, himg⟩ := (F.disc i).exists_jordan_face hwall hcells hxi hx
  exact (F.disc i).nonempty_homeomorph_of_picture hsub hJ himg

omit [IsManifold (𝓡∂ 2) ∞ X] in
/-- Near a point outside the discs of the other circles the carrier is the boundary and one
circle. -/
theorem inter_eq_of_notMem [T2Space X] (i : Fin F.n) {x : X} (hx : ∀ j ≠ i, x ∉ (F.disc j).rim) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ F.carrier ∩ U = ((𝓡∂ 2).boundary X ∪ (F.disc i).rim) ∩ U := by
  refine ⟨(⋃ j : {j // j ≠ i}, (F.disc j).rim)ᶜ,
    (isClosed_iUnion_of_finite fun j : {j // j ≠ i} => (F.disc j).isClosed_rim).isOpen_compl,
    fun h => ?_, ?_⟩
  · obtain ⟨⟨j, hj⟩, h⟩ := mem_iUnion.1 h
    exact hx j hj h
  · ext y
    refine ⟨fun hy => ⟨?_, hy.2⟩, fun hy => ⟨?_, hy.2⟩⟩
    · rcases hy.1 with h | h
      · exact Or.inl h
      · obtain ⟨j, hj⟩ := mem_iUnion.1 h
        by_cases hji : j = i
        · exact Or.inr (hji ▸ hj)
        · exact absurd (mem_iUnion.2 ⟨⟨j, hji⟩, hj⟩) hy.2
    · exact hy.1.imp id fun h => mem_iUnion.2 ⟨i, h⟩

/-- Around each point to blow up there is a small star, for a mark in the chart and the sectors of
its germ. -/
theorem exists_blownDisc [T2Space X] [CompactSpace X] (hP : ∀ p ∈ P, ¬ (𝓡∂ 2).IsBoundaryPoint p)
    (hchart : ∀ p ∈ P, chart p ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ X ∧ p ∈ (chart p).source)
    {q : X} (hq : q ∈ F.blown) {U : Set X} (hU : U ∈ 𝓝 q) :
    ∃ (E : Disc X) (n : ℕ) (θ : Fin n → ℝ → ℝ), E.centrePt = q ∧ E.carrier ⊆ U ∧
      E.radius < E.centre 0 ∧ IsStar F.carrier E θ ∧
      (q ∈ P → E.chart = chart q ∧ ∃ τ : ℝ,
        (∃ a > (0 : ℝ), germ q = a • dir τ) ∧
        ∀ j, ∀ ρ ∈ Icc 0 E.radius, |⟪dir (θ j ρ), dir (τ + π / 2)⟫| ≤ 1 / 4) := by
  have hqi := F.blown_interior hP hq
  obtain ⟨E₀, hE₀χ, -, hE₀q⟩ : ∃ E₀ : Disc X, (q ∈ P → E₀.chart = chart q) ∧ True ∧
      E₀.centrePt = q := by
    by_cases hqP : q ∈ P
    · obtain ⟨E₀, hc, -, he⟩ := Disc.exists_centred (hchart q hqP).1 (hchart q hqP).2
      exact ⟨E₀, fun _ => hc, trivial, he⟩
    · obtain ⟨E₀, -, -, he⟩ := Disc.exists_centred
        (IsManifold.chart_mem_maximalAtlas (I := 𝓡∂ 2) (n := ∞) q)
        (mem_chart_source (EuclideanHalfSpace 2) q)
      exact ⟨E₀, fun h => absurd h hqP, trivial, he⟩
  have h00 : E₀.centre 0 ≠ 0 := fun h =>
    hqi (hE₀q ▸ (E₀.isBoundaryPoint_centrePt_iff.2 h))
  have hoff : E₀.radius < E₀.centre 0 := E₀.centred.resolve_left h00
  obtain ⟨r₁, hr₁, hr₁E, hsub⟩ := E₀.exists_shrink_subset (hE₀q.symm ▸ hU)
  by_cases hqP : q ∈ P
  · have hE₀c := hE₀χ hqP
    obtain ⟨i, t₀, hic, ⟨hqr, hqt⟩, ⟨a, ha, hga⟩, honly⟩ := F.through q hqP
    obtain ⟨V, hV, hqV, hVe⟩ := F.inter_eq_of_notMem i honly
    obtain ⟨m, η, r₂, hr₂, hr₂E, -, hperp, hη⟩ :=
      exists_star_rim (F.disc i) E₀ (hE₀c.trans hic.symm) (hE₀q.symm ▸ hqr)
    have hW : V ∩ ((𝓡∂ 2).boundary X)ᶜ ∈ 𝓝 q :=
      inter_mem (hV.mem_nhds hqV) (((ModelWithCorners.isClosed_boundary (n := ∞) (M := X)
        (by simp)).isOpen_compl).mem_nhds hqi)
    obtain ⟨r₃, hr₃, hr₃E, hη'⟩ := (hη r₂ hr₂ hr₂E le_rfl).congr_nhds
      (U := V ∩ ((𝓡∂ 2).boundary X)ᶜ)
      (show _ ∈ 𝓝 E₀.centrePt from hE₀q.symm ▸ hW) (G' := F.carrier) (by
        ext y
        constructor
        · exact fun hy => ⟨(Set.ext_iff.1 hVe y).2 ⟨Or.inr hy.1, hy.2.1⟩ |>.1, hy.2⟩
        · exact fun hy => ⟨((Set.ext_iff.1 hVe y).1 ⟨hy.1, hy.2.1⟩).1.resolve_left hy.2.2, hy.2⟩)
    have hev : ∀ᶠ ρ in 𝓝 (0 : ℝ), ∀ j, |⟪dir (η j ρ), dir (t₀ + π / 2 + π / 2)⟫| < 1 / 4 := by
      refine eventually_all.2 fun j => Tendsto.eventually_lt_const
        (show (0 : ℝ) < 1 / 4 by norm_num) ?_
      have hc : Continuous fun ρ => |⟪dir (η j ρ), dir (t₀ + π / 2 + π / 2)⟫| :=
        ((continuous_dir.comp ((hη r₂ hr₂ hr₂E le_rfl).continuous j)).inner
          continuous_const).abs
      have h0 : ⟪dir (η j 0), dir (t₀ + π / 2 + π / 2)⟫ = 0 := by
        have h := hperp j
        rw [hE₀q, hqt, polar, add_sub_cancel_left, real_inner_smul_right] at h
        rw [show t₀ + π / 2 + π / 2 = t₀ + π by ring,
          show dir (t₀ + π) = -dir t₀ by ext l; fin_cases l <;> simp [cos_add_pi, sin_add_pi],
          inner_neg_right, (mul_eq_zero.1 h).resolve_left (F.disc i).radius_pos.ne', neg_zero]
      simpa [h0] using hc.tendsto 0
    obtain ⟨e, he, hesub⟩ := Metric.eventually_nhds_iff.1 hev
    set R := min (min r₁ r₃) (e / 2)
    have hR : 0 < R := lt_min (lt_min hr₁ hr₃) (half_pos he)
    have hR₃ : R ≤ r₃ := (min_le_left _ _).trans (min_le_right _ _)
    have hR₁ : R ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
    refine ⟨E₀.shrink R hR (hR₁.trans hr₁E), m, η, hE₀q, hsub R hR _ hR₁,
      (hR₁.trans hr₁E).trans_lt hoff, hη' R hR (hR₃.trans hr₃E) hR₃, fun _ =>
      ⟨hE₀c, t₀ + π / 2, ⟨a, ha, hga⟩, fun j ρ hρ => (hesub ?_ j).le⟩⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hρ.1]
    have hρR : ρ ≤ R := hρ.2
    linarith [min_le_right (min r₁ r₃) (e / 2)]
  · obtain ⟨E₁, n, θ₁, hE₁, hs⟩ := F.net.hasStar q (F.mem_carrier_of_blown hq)
    obtain ⟨θ, r₂, hr₂, hr₂E, hθ⟩ := hs.exists_star_in E₀ (hE₀q.trans hE₁.symm)
    exact ⟨E₀.shrink (min r₁ r₂) (lt_min hr₁ hr₂) ((min_le_left _ _).trans hr₁E), n, θ, hE₀q,
      hsub _ _ _ (min_le_left _ _), ((min_le_left _ _).trans hr₁E).trans_lt hoff,
      hθ _ _ ((min_le_left _ _).trans hr₁E) (min_le_right _ _), fun h => absurd h hqP⟩

end CircleFamily

variable [T2Space X]

omit [IsManifold (𝓡∂ 2) ∞ X] in
/-- The blown up carrier is closed. -/
theorem isClosed_blowUp {S : Type*} [Finite S] {G : Set X} (hG : IsClosed G) (C : S → Disc X) :
    IsClosed (G \ (⋃ q, (C q).openPart) ∪ ⋃ q, (C q).rim) :=
  (hG.sdiff (isOpen_iUnion fun q => (C q).isOpen_openPart)).union
    (isClosed_iUnion_of_finite fun q => (C q).isClosed_rim)

omit [IsManifold (𝓡∂ 2) ∞ X] in
/-- Blowing up finitely many points keeps the faces planes. -/
theorem planeFaces_blowUp {S : Type*} [Finite S] {G : Set X} (C : S → Disc X)
    (hfaces : ∀ x ∉ G, Nonempty (connectedComponentIn Gᶜ x ≃ₜ ℝ × ℝ))
    (hoff : ∀ q, (C q).radius < (C q).centre 0) (hne : ∀ q, (G ∩ (C q).rim).Nonempty)
    (hfin : ∀ q, (G ∩ (C q).rim).Finite)
    (hapart : ∀ q q', q ≠ q' → Disjoint (C q).carrier (C q').carrier) :
    ∀ x ∉ G \ (⋃ q, (C q).openPart) ∪ ⋃ q, (C q).rim,
      Nonempty (connectedComponentIn (G \ (⋃ q, (C q).openPart) ∪ ⋃ q, (C q).rim)ᶜ x ≃ₜ
        ℝ × ℝ) := by
  classical
  have := Fintype.ofFinite S
  suffices h : ∀ T : Finset S, ∀ x ∉ G \ (⋃ q ∈ T, (C q).openPart) ∪ ⋃ q ∈ T, (C q).rim,
      Nonempty (connectedComponentIn
        (G \ (⋃ q ∈ T, (C q).openPart) ∪ ⋃ q ∈ T, (C q).rim)ᶜ x ≃ₜ ℝ × ℝ) by
    have e : G \ (⋃ q ∈ (Finset.univ : Finset S), (C q).openPart) ∪
        ⋃ q ∈ (Finset.univ : Finset S), (C q).rim =
        G \ (⋃ q, (C q).openPart) ∪ ⋃ q, (C q).rim := by simp
    have hu := h Finset.univ
    rwa [e] at hu
  intro T
  induction T using Finset.induction_on with
  | empty =>
    have e : G \ (⋃ q ∈ (∅ : Finset S), (C q).openPart) ∪
        ⋃ q ∈ (∅ : Finset S), (C q).rim = G := by simp
    rw [e]
    exact hfaces
  | insert a T haT ih =>
    set GT := G \ (⋃ q ∈ T, (C q).openPart) ∪ ⋃ q ∈ T, (C q).rim with hGT
    have hout : ∀ q ∈ T, Disjoint (C a).carrier (C q).carrier := fun q hq =>
      hapart a q fun h => haT (h ▸ hq)
    have hrim : GT ∩ (C a).rim = G ∩ (C a).rim := by
      ext y
      constructor
      · rintro ⟨h | h, hy⟩
        · exact ⟨h.1, hy⟩
        · obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.1 h
          exact absurd ((C q).rim_subset_carrier hyq)
            ((hout q hq).notMem_of_mem_left ((C a).rim_subset_carrier hy))
      · rintro ⟨hG, hy⟩
        refine ⟨Or.inl ⟨hG, fun h => ?_⟩, hy⟩
        obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.1 h
        exact (hout q hq).notMem_of_mem_left ((C a).rim_subset_carrier hy)
          ((C q).openPart_subset_carrier hyq)
    have heq : G \ (⋃ q ∈ insert a T, (C q).openPart) ∪ ⋃ q ∈ insert a T, (C q).rim =
        GT \ (C a).openPart ∪ (C a).rim := by
      rw [Finset.set_biUnion_insert, Finset.set_biUnion_insert, hGT, union_sdiff_distrib,
        Set.sdiff_sdiff_comm, sdiff_eq_left.2 ((disjoint_iUnion₂_left.2 fun q hq =>
          (hout q hq).symm.mono (C q).rim_subset_carrier (C a).openPart_subset_carrier) :
          Disjoint (⋃ q ∈ T, (C q).rim) (C a).openPart), union_comm (C a).openPart,
        ← Set.sdiff_sdiff, union_comm (C a).rim, ← union_assoc, Set.sdiff_sdiff_comm]
    rw [heq]
    exact planeFaces_empty_rim (C a) (hoff a) ih (hrim ▸ hne a) (hrim ▸ hfin a)

omit [IsManifold (𝓡∂ 2) ∞ X] [T2Space X] in
/-- **A crossing of a circle blown up is trivalent.** -/
theorem exists_star_junction {G G' : Set X} {C : Disc X}
    (hcut : CutsCleanly ∅ G C) {x : X} (hx : x ∈ G ∩ C.rim)
    (hxi : ¬ (𝓡∂ 2).IsBoundaryPoint x) {U : Set X} (hU : U ∈ 𝓝 x)
    (hG' : G' ∩ U = (G \ C.openPart ∪ C.rim) ∩ U) :
    ∃ (W : Disc X) (θ : Fin 3 → ℝ → ℝ), W.centrePt = x ∧ IsStar G' W θ := by
  obtain ⟨E, θ, hEc, hEp, hs, hout, hin⟩ := hcut.crossing x hx
  subst hEp
  obtain ⟨r₁, hr₁, hr₁E, h1⟩ := exists_star_outward hEc hx.2 hs hout hin
  obtain ⟨m, η, r₂, hr₂, hr₂E, hm, hperp, h2⟩ := exists_star_rim C E hEc hx.2
  rw [if_neg fun h => hxi (E.isBoundaryPoint_centrePt_iff.2 h)] at hm
  subst hm
  set r := min r₁ r₂ with hr
  have hr0 : 0 < r := lt_min hr₁ hr₂
  have hrE : r ≤ E.radius := (min_le_left _ _).trans hr₁E
  obtain ⟨r₃, hr₃, hr₃E, h3⟩ := (h1 r hr0 hrE (min_le_left _ _)).exists_union
    (h2 r hr0 hrE (min_le_right _ _)) fun i j h => by
      rw [h, hperp j] at hout
      exact lt_irrefl _ hout
  obtain ⟨r₄, hr₄, hr₄E, h4⟩ := (h3 r₃ hr₃ hr₃E le_rfl).congr_nhds hU hG'.symm
  refine ⟨_, Fin.append (fun _ : Fin 1 => θ 0) η, ?_, h4 r₄ hr₄ hr₄E le_rfl⟩
  rfl

omit [IsManifold (𝓡∂ 2) ∞ X] [T2Space X] in
/-- **An end of a circle on the boundary is trivalent.** -/
theorem exists_star_foot {G' : Set X} {C : Disc X} {x : X} (hx : x ∈ C.rim)
    (hxb : (𝓡∂ 2).IsBoundaryPoint x) {U : Set X} (hU : U ∈ 𝓝 x)
    (hG' : G' ∩ U = ((𝓡∂ 2).boundary X ∪ C.rim) ∩ U) :
    ∃ (W : Disc X) (θ : Fin 3 → ℝ → ℝ), W.centrePt = x ∧ IsStar G' W θ := by
  obtain ⟨E, hEc, hEcen, hEp⟩ := Disc.exists_centred C.chart_mem hx.1
  subst hEp
  have h0 : E.centre 0 = 0 := E.isBoundaryPoint_centrePt_iff.1 hxb
  obtain ⟨m, η, r₁, hr₁, hr₁E, hm, hperp, h1⟩ := exists_star_rim C E hEc hx
  rw [if_pos h0] at hm
  subst hm
  have hC0 : C.centre 0 = 0 := C.centre_eq_zero (C.rim_subset_carrier hx) hxb
  obtain ⟨r₂, hr₂, hr₂E, h2⟩ := ((exists_star_boundary E h0).shrink hr₁ hr₁E).exists_union
    (h1 r₁ hr₁ hr₁E le_rfl) fun i j h => by
      set u := C.coord E.centrePt - C.centre with hu
      have hu0 : u 0 = 0 := by
        rw [hu, PiLp.sub_apply, hC0, show C.coord E.centrePt = E.centre from hEcen.symm, h0,
          sub_zero]
      have hu1 : u 1 ≠ 0 := fun h1' => by
        have hn : ‖u‖ = C.radius := by rw [hu, ← dist_eq_norm]; exact mem_sphere.1 hx.2
        have : u = 0 := by ext l; fin_cases l <;> simp [hu0, h1']
        rw [this, norm_zero] at hn
        exact C.radius_pos.ne hn
      have hp := hperp j
      rw [← h] at hp
      fin_cases i <;> simp [lineAngles, PiLp.inner_apply, Fin.sum_univ_two, hu0] at hp <;>
        exact hu1 hp
  obtain ⟨r₃, hr₃, hr₃E, h3⟩ := (h2 r₂ hr₂ hr₂E le_rfl).congr_nhds hU hG'.symm
  refine ⟨_, Fin.append lineAngles η, ?_, h3 r₃ hr₃ hr₃E le_rfl⟩
  rfl

variable [CompactSpace X]

/-- **Trivalent decompositions exist.** -/
theorem exists_trivalentNet {P Q : Set X} (hPfin : P.Finite) (hQfin : Q.Finite)
    (hP : ∀ p ∈ P, ¬ (𝓡∂ 2).IsBoundaryPoint p) (hQ : Q ⊆ (𝓡∂ 2).boundary X) {germ : X → Plane}
    (hgerm : ∀ p ∈ P, germ p ≠ 0) {chart : X → OpenPartialHomeomorph X (EuclideanHalfSpace 2)}
    (hchart : ∀ p ∈ P, chart p ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ X ∧ p ∈ (chart p).source) :
    Nonempty (TrivalentNet P Q germ chart) := by
  classical
  obtain ⟨F⟩ := exists_circleFamily hPfin hQfin hP hQ hgerm hchart
  have hSfin := F.finite_blown hPfin
  set S := {x // x ∈ F.blown}
  have : Finite S := hSfin.to_subtype
  obtain ⟨U, hU, hUd⟩ := hSfin.t2_separation
  choose E n θ hEp hEU hEoff hEs hEP using fun q : S =>
    F.exists_blownDisc hP hchart q.2 ((hU q).2.mem_nhds (hU q).1)
  have hEd : ∀ q q' : S, q ≠ q' → Disjoint (E q).carrier (E q').carrier := fun q q' h =>
    (hUd q.2 q'.2 fun e => h (Subtype.ext e)).mono (hEU q) (hEU q')
  choose r hr0 hrle hr hcut using fun q : S =>
    F.isNet_carrier.exists_radius finite_empty (E q) le_rfl
      (show (0 : ℝ) < (E q).radius / 3 by linarith [(E q).radius_pos])
      (show (E q).radius / 3 ≤ (E q).radius by linarith [(E q).radius_pos])
  set C : S → Disc X := fun q => (E q).shrink (r q) (hr0 q) (hrle q) with hC
  have hCsub : ∀ q, (C q).carrier ⊆ (E q).carrier := fun q => (E q).carrier_shrink_subset _ _
  have hCd : ∀ q q', q ≠ q' → Disjoint (C q).carrier (C q').carrier := fun q q' h =>
    (hEd q q' h).mono (hCsub q) (hCsub q')
  have hCoff : ∀ q, (C q).radius < (C q).centre 0 := fun q => (hrle q).trans_lt (hEoff q)
  have hCi : ∀ q, ∀ y ∈ (C q).carrier, ¬ (𝓡∂ 2).IsBoundaryPoint y := fun q y hy =>
    (C q).not_isBoundaryPoint (hCoff q) hy
  have hCne : ∀ q, (F.carrier ∩ (C q).rim).Nonempty := fun q => by
    obtain ⟨y, hy, hyr⟩ := ((hEs q).shrink (hr0 q) (hrle q)).exists_mem_rim
    exact ⟨y, hy.1, hyr⟩
  set G := F.carrier \ (⋃ q, (C q).openPart) ∪ ⋃ q, (C q).rim with hG
  have hGc : IsClosed G := isClosed_blowUp F.isNet_carrier.isClosed C
  have hbd : (𝓡∂ 2).boundary X ⊆ G := fun y hy => Or.inl ⟨Or.inl hy, fun h => by
    obtain ⟨q, hq⟩ := mem_iUnion.1 h
    exact hCi q y ((C q).openPart_subset_carrier hq) hy⟩
  have hSnot : ∀ x ∈ F.blown, x ∉ G := fun x hx h => by
    have hm : x ∈ (C ⟨x, hx⟩).openPart := by
      have := (C ⟨x, hx⟩).centrePt_mem_openPart
      rwa [show (C ⟨x, hx⟩).centrePt = x from hEp ⟨x, hx⟩] at this
    rcases h with h | h
    · exact h.2 (mem_iUnion.2 ⟨_, hm⟩)
    · obtain ⟨q, hq⟩ := mem_iUnion.1 h
      by_cases he : q = ⟨x, hx⟩
      · subst he
        exact (mem_ball.1 hm.2).ne (mem_sphere.1 hq.2)
      · exact (hCd q _ he).notMem_of_mem_left ((C q).rim_subset_carrier hq)
          ((C _).openPart_subset_carrier hm)
  -- the vertices
  set J := ⋃ q, F.carrier ∩ (C q).rim with hJ
  set B := ⋃ i, (F.disc i).rim ∩ (𝓡∂ 2).boundary X with hB
  -- near the new circles
  have hnearC : ∀ q, G ∩ ((E q).openPart) =
      (F.carrier \ (C q).openPart ∪ (C q).rim) ∩ (E q).openPart := by
    intro q
    ext y
    refine ⟨fun hy => ⟨?_, hy.2⟩, fun hy => ⟨?_, hy.2⟩⟩
    · rcases hy.1 with h | h
      · exact Or.inl ⟨h.1, fun ho => h.2 (mem_iUnion.2 ⟨q, ho⟩)⟩
      · obtain ⟨q', hq'⟩ := mem_iUnion.1 h
        by_cases he : q' = q
        · exact Or.inr (he ▸ hq')
        · exact absurd (hCsub q' ((C q').rim_subset_carrier hq'))
            ((hEd q q' (Ne.symm he)).notMem_of_mem_left ((E q).openPart_subset_carrier hy.2))
    · rcases hy.1 with h | h
      · refine Or.inl ⟨h.1, fun ho => ?_⟩
        obtain ⟨q', hq'⟩ := mem_iUnion.1 ho
        by_cases he : q' = q
        · exact h.2 (he ▸ hq')
        · exact (hEd q q' (Ne.symm he)).notMem_of_mem_left ((E q).openPart_subset_carrier hy.2)
            (hCsub q' ((C q').openPart_subset_carrier hq'))
      · exact Or.inr (mem_iUnion.2 ⟨q, h⟩)
  have hrimE : ∀ q, (C q).rim ⊆ (E q).openPart := fun q y hy => ⟨hy.1, by
    have h : dist ((E q).coord y) (E q).centre = r q := mem_sphere.1 hy.2
    exact mem_ball.2 (by linarith [(hr q).2, (E q).radius_pos])⟩
  -- away from the new circles
  have hnearF : ∀ x ∈ G, x ∉ ⋃ q, (C q).rim →
      ∃ V, IsOpen V ∧ x ∈ V ∧ G ∩ V = F.carrier ∩ V := by
    intro x hx hxr
    have hxC : x ∉ ⋃ q, (C q).carrier := fun h => by
      obtain ⟨q, hq⟩ := mem_iUnion.1 h
      rw [← (C q).openPart_union_rim] at hq
      rcases hq with hq | hq
      · exact (hx.resolve_right hxr).2 (mem_iUnion.2 ⟨q, hq⟩)
      · exact hxr (mem_iUnion.2 ⟨q, hq⟩)
    refine ⟨_, (isClosed_iUnion_of_finite fun q => (C q).isClosed_carrier).isOpen_compl, hxC, ?_⟩
    ext y
    refine ⟨fun hy => ⟨?_, hy.2⟩, fun hy => ⟨Or.inl ⟨hy.1, fun h => hy.2 ?_⟩, hy.2⟩⟩
    · exact (hy.1.resolve_right fun h => hy.2
        (iUnion_mono (fun q => (C q).rim_subset_carrier) h)).1
    · exact iUnion_mono (fun q => (C q).openPart_subset_carrier) h
  have hone : ∀ x ∈ G, ∀ i, x ∈ (F.disc i).rim → ∀ j ≠ i, x ∉ (F.disc j).rim :=
    fun x hx i hi j hj hxj => hSnot x (Or.inr ⟨j, i, hj, hxj, hi⟩) hx
  have hstar3 : ∀ x ∈ J ∪ B,
      ∃ (W : Disc X) (η : Fin 3 → ℝ → ℝ), W.centrePt = x ∧ IsStar G W η := by
    rintro x (hx | hx)
    · obtain ⟨q, hx⟩ := mem_iUnion.1 hx
      exact exists_star_junction (hcut q) hx (hCi q x ((C q).rim_subset_carrier hx.2))
        ((E q).isOpen_openPart.mem_nhds (hrimE q hx.2)) (hnearC q)
    · obtain ⟨i, hxi, hxb⟩ := mem_iUnion.1 hx
      have hxG := hbd hxb
      obtain ⟨V, hV, hxV, hVe⟩ := hnearF x hxG fun h => by
        obtain ⟨q, hq⟩ := mem_iUnion.1 h
        exact hCi q x ((C q).rim_subset_carrier hq) hxb
      obtain ⟨V', hV', hxV', hV'e⟩ := F.inter_eq_of_notMem i (hone x hxG i hxi)
      refine exists_star_foot hxi hxb ((hV.inter hV').mem_nhds ⟨hxV, hxV'⟩) ?_
      rw [← inter_assoc, hVe, inter_right_comm, hV'e, inter_right_comm, inter_assoc]
  have hstraight : ∀ x ∈ G \ (J ∪ B), ∃ (W : Disc X) (t : ℝ),
      W.centrePt = x ∧ IsStar G W ![fun _ => t, fun _ => t + π] := by
    rintro x ⟨hx, hxJB⟩
    have key : ∀ (H : Set X) (W : Disc X) (t : ℝ) (V : Set X), IsOpen V → x ∈ V → G ∩ V = H ∩ V →
        W.centrePt = x → IsStar H W ![fun _ => t, fun _ => t + π] →
        ∃ (W : Disc X) (t : ℝ), W.centrePt = x ∧
          IsStar G W ![fun _ => t, fun _ => t + π] := by
      intro H W t V hV hxV hVe hWx hW
      obtain ⟨ρ, hρ, hρW, h⟩ := hW.congr_nhds (hWx.symm ▸ hV.mem_nhds hxV) hVe.symm
      exact ⟨W.shrink ρ hρ hρW, t, hWx, h ρ hρ hρW le_rfl⟩
    by_cases hxr : x ∈ ⋃ q, (C q).rim
    · obtain ⟨q, hxq⟩ := mem_iUnion.1 hxr
      have hxi : ¬ (𝓡∂ 2).IsBoundaryPoint x := hCi q x ((C q).rim_subset_carrier hxq)
      have hxF : x ∉ F.carrier := fun h => hxJB (Or.inl (mem_iUnion.2 ⟨q, h, hxq⟩))
      obtain ⟨W, t, hWx, hW⟩ := (C q).exists_straight_rim hxq hxi
      refine key _ W t ((E q).openPart ∩ F.carrierᶜ)
        ((E q).isOpen_openPart.inter F.isNet_carrier.isClosed.isOpen_compl)
        ⟨hrimE q hxq, hxF⟩ ?_ hWx hW
      rw [← inter_assoc, hnearC q]
      ext y
      exact ⟨fun hy => ⟨hy.1.1.resolve_left fun h => hy.2 h.1, hy.1.2, hy.2⟩,
        fun hy => ⟨⟨Or.inr hy.1, hy.2.1⟩, hy.2.2⟩⟩
    · obtain ⟨V, hV, hxV, hVe⟩ := hnearF x hx hxr
      by_cases hxb : (𝓡∂ 2).IsBoundaryPoint x
      · obtain ⟨W, hWc, hWcen, hWx⟩ := Disc.exists_centred
          (IsManifold.chart_mem_maximalAtlas (I := 𝓡∂ 2) (n := ∞) x)
          (mem_chart_source (EuclideanHalfSpace 2) x)
        have hW0 : W.centre 0 = 0 := by
          rw [← W.isBoundaryPoint_centrePt_iff, hWx]
          exact hxb
        have hxR : x ∉ ⋃ i, (F.disc i).rim := fun h => by
          obtain ⟨i, hi⟩ := mem_iUnion.1 h
          exact hxJB (Or.inr (mem_iUnion.2 ⟨i, hi, hxb⟩))
        refine key _ W (π / 2) (V ∩ (⋃ i, (F.disc i).rim)ᶜ)
          (hV.inter (isClosed_iUnion_of_finite fun i => (F.disc i).isClosed_rim).isOpen_compl)
          ⟨hxV, hxR⟩ ?_ hWx (exists_line_boundary W hW0)
        rw [← inter_assoc, hVe]
        ext y
        exact ⟨fun hy => ⟨hy.1.1.resolve_right hy.2, hy.1.2, hy.2⟩,
          fun hy => ⟨⟨Or.inl hy.1, hy.2.1⟩, hy.2.2⟩⟩
      · have hxF : x ∈ F.carrier := (hx.resolve_right hxr).1
        obtain ⟨i, hxi⟩ := mem_iUnion.1 (hxF.resolve_left hxb)
        obtain ⟨V', hV', hxV', hV'e⟩ := F.inter_eq_of_notMem i (hone x hx i hxi)
        obtain ⟨W, t, hWx, hW⟩ := (F.disc i).exists_straight_rim hxi hxb
        refine key _ W t (V ∩ V' ∩ ((𝓡∂ 2).boundary X)ᶜ) ((hV.inter hV').inter
          (ModelWithCorners.isClosed_boundary (n := ∞) (M := X) (by simp)).isOpen_compl)
          ⟨⟨hxV, hxV'⟩, hxb⟩ ?_ hWx hW
        ext y
        refine ⟨fun hy => ⟨?_, hy.2⟩, fun hy => ⟨?_, hy.2⟩⟩
        · have hyF : y ∈ F.carrier := ((Set.ext_iff.1 hVe y).1 ⟨hy.1, hy.2.1.1⟩).1
          exact ((Set.ext_iff.1 hV'e y).1 ⟨hyF, hy.2.1.2⟩).1.resolve_left hy.2.2
        · exact ((Set.ext_iff.1 hVe y).2
            ⟨Or.inr (mem_iUnion.2 ⟨i, hy.1⟩), hy.2.1.1⟩).1
  have hnet : IsNet G := by
    refine ⟨hGc, hbd, fun x hx => ?_⟩
    by_cases hxv : x ∈ J ∪ B
    · obtain ⟨W, η, hWx, hW⟩ := hstar3 x hxv
      exact ⟨W, 3, η, hWx, hW⟩
    · obtain ⟨W, t, hWx, hW⟩ := hstraight x ⟨hx, hxv⟩
      exact ⟨W, 2, _, hWx, hW⟩
  have hJG : J ⊆ G := iUnion_subset fun q y hy => Or.inr (mem_iUnion.2 ⟨q, hy.2⟩)
  have hmeets : ∀ x ∈ G, (connectedComponentIn G x ∩ (J ∪ B)).Nonempty := by
    intro x hx
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    set K := connectedComponentIn G x with hK
    have hKG : K ⊆ G := connectedComponentIn_subset _ _
    have hKV : ∀ y ∈ K, y ∉ J ∪ B := fun y hy hV => (hne ▸ ⟨hy, hV⟩ : y ∈ (∅ : Set X))
    have hgrow : ∀ (T : Set X) (y : X), IsPreconnected T → y ∈ T → T ⊆ G → y ∈ K → T ⊆ K :=
      fun T y hT hyT hTG hy =>
        (hT.subset_connectedComponentIn hyT hTG).trans (connectedComponentIn_eq hy).ge
    have hKC : ∀ y ∈ K, y ∉ ⋃ q, (C q).rim := fun y hy h => by
      obtain ⟨q, hq⟩ := mem_iUnion.1 h
      obtain ⟨z, hz⟩ := hCne q
      exact hKV z (hgrow _ y (C q).isPreconnected_rim hq
        (fun w hw => Or.inr (mem_iUnion.2 ⟨q, hw⟩)) hy hz.2) (Or.inl (mem_iUnion.2 ⟨q, hz⟩))
    have hKb : ∀ y ∈ K, ¬ (𝓡∂ 2).IsBoundaryPoint y := fun y hy hb => by
      obtain ⟨i, hyi, -⟩ := F.cells y
      set D := F.disc i
      have hy' := D.openPart_subset_carrier hyi
      have h0 : D.centre 0 = 0 := D.centre_eq_zero hy' hb
      set σ := closedBall D.centre D.radius ∩ {z : Plane | z 0 = 0} with hσ
      have hσu : σ ⊆ closedBall D.centre D.radius ∩ upper := fun z hz => ⟨hz.1, hz.2.ge⟩
      have hσc : IsPreconnected σ := ((convex_closedBall _ _).inter
        ((convex_singleton (0 : ℝ)).linear_preimage
          (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).toLinearMap)).isPreconnected
      have hsrc : ∀ z ∈ σ, D.coord.symm z ∈ D.chart.source ∧ D.coord (D.coord.symm z) = z :=
        fun z hz => ⟨D.coord_source ▸ D.coord.map_target (D.mem_target hz.1 hz.2.ge),
          D.coord.right_inv (D.mem_target hz.1 hz.2.ge)⟩
      have hσb : ∀ z ∈ σ, (𝓡∂ 2).IsBoundaryPoint (D.coord.symm z) := fun z hz =>
        (isBoundaryPoint_iff_zero D.chart (hsrc z hz).1).2 <|
          (congrArg (fun w : Plane => w 0) (hsrc z hz).2).trans hz.2
      have hT := hgrow (D.coord.symm '' σ) y
        (hσc.image _ (D.continuousOn_coord_symm.mono hσu))
        ⟨D.coord y, ⟨hy'.2, (isBoundaryPoint_iff_zero D.chart hy'.1).1 hb⟩,
          D.coord.left_inv (D.coord_source.symm ▸ hy'.1)⟩
        (image_subset_iff.2 fun z hz => hbd (hσb z hz)) hy
      set z₁ : Plane := D.centre + D.radius • dir (π / 2)
      have hd₁ : dist z₁ D.centre = D.radius := (dist_polar D.centre D.radius (π / 2)).trans
        (abs_of_pos D.radius_pos)
      have hz₁ : z₁ ∈ σ := ⟨mem_closedBall.2 hd₁.le,
        show z₁ 0 = 0 by simp [z₁, h0]⟩
      refine hKV _ (hT ⟨z₁, hz₁, rfl⟩) (Or.inr (mem_iUnion.2 ⟨i, ⟨(hsrc z₁ hz₁).1, ?_⟩,
        hσb z₁ hz₁⟩))
      rw [mem_preimage, (hsrc z₁ hz₁).2]
      exact mem_sphere.2 hd₁
    -- the component is a whole circle
    have hxK : x ∈ K := mem_connectedComponentIn hx
    obtain ⟨i, hxi⟩ := mem_iUnion.1 ((hx.resolve_right (hKC x hxK)).1.resolve_left (hKb x hxK))
    have hKc : IsClosed K := by
      rw [hK, connectedComponentIn_eq_image hx]
      exact hGc.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
    have hopen : ∀ y ∈ K, y ∈ (F.disc i).rim →
        ∃ V, IsOpen V ∧ y ∈ V ∧ (F.disc i).rim ∩ V ⊆ K := by
      intro y hy hyi
      obtain ⟨V, hV, hyV, hVe⟩ := hnearF y (hKG hy) (hKC y hy)
      obtain ⟨W, n', η, hWy, hW⟩ := hnet.hasStar y (hKG hy)
      refine ⟨V ∩ W.openPart, hV.inter W.isOpen_openPart,
        ⟨hyV, hWy ▸ W.centrePt_mem_openPart⟩, fun z hz => ?_⟩
      have hzG : z ∈ G := ((Set.ext_iff.1 hVe z).2
        ⟨Or.inr (mem_iUnion.2 ⟨i, hz.1⟩), hz.2.1⟩).1
      exact hgrow _ y hW.isConnected_inter_carrier.isPreconnected
        ⟨hKG hy, hWy ▸ W.openPart_subset_carrier W.centrePt_mem_openPart⟩ inter_subset_left hy
        ⟨hzG, W.openPart_subset_carrier hz.2.2⟩
    choose! V hVo hVm hVs using hopen
    have hall : (F.disc i).rim ⊆ K := by
      by_contra hnot
      obtain ⟨z, hz, hzK⟩ := not_subset.1 hnot
      obtain ⟨w, hw, hwO, hwK⟩ := (F.disc i).isPreconnected_rim
        (⋃ y ∈ K ∩ (F.disc i).rim, V y) Kᶜ (isOpen_biUnion fun y hy => hVo y hy.1 hy.2)
        hKc.isOpen_compl (fun w hw => by
          by_cases hwK : w ∈ K
          · exact Or.inl (mem_biUnion ⟨hwK, hw⟩ (hVm w hwK hw))
          · exact Or.inr hwK)
        ⟨x, hxi, mem_biUnion ⟨hxK, hxi⟩ (hVm x hxK hxi)⟩ ⟨z, hz, hzK⟩
      obtain ⟨y, hy, hwy⟩ := mem_iUnion₂.1 hwO
      exact hwK (hVs y hy.1 hy.2 ⟨hw, hwy⟩)
    obtain ⟨z, hzi, hz⟩ := F.meets i
    rcases hz with hz | hz
    · exact hKb z (hall hzi) hz
    · obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.1 hz
      exact hSnot z (Or.inr ⟨i, j, Ne.symm hj, hzi, hzj⟩) (hKG (hall hzi))
  choose hPc τ hgermτ hbound using fun p : P => hEP ⟨p, Or.inl p.2⟩ p.2
  have haround : ∀ p : P, ∀ y ∈ (E ⟨p, Or.inl p.2⟩).carrier, y ∈ F.carrier →
      |⟪(E ⟨p, Or.inl p.2⟩).coord y - (E ⟨p, Or.inl p.2⟩).centre, dir (τ p + π / 2)⟫| ≤
        dist ((E ⟨p, Or.inl p.2⟩).coord y) (E ⟨p, Or.inl p.2⟩).centre / 4 := by
    intro p y hy hyF
    rcases mem_insert_iff.1 (((hEs _).mem_iff hy).1 hyF) with h | h
    · simp [h]
    · obtain ⟨j, ρ, hρ, h⟩ := mem_iUnion.1 h
      have h' : (E ⟨p, Or.inl p.2⟩).coord y = (E ⟨p, Or.inl p.2⟩).centre +
          ρ • dir (θ _ j ρ) := h.symm
      rw [h', dist_self_add_left, norm_smul, norm_dir, mul_one, Real.norm_eq_abs,
        add_sub_cancel_left, real_inner_smul_left, abs_mul, abs_of_nonneg hρ.1]
      have := mul_le_mul_of_nonneg_left (hbound p j ρ hρ) hρ.1
      linarith
  refine ⟨⟨G, hnet, planeFaces_blowUp C F.planeFaces_carrier hCoff hCne
      (fun q => (hcut q).finite) hCd, J, finite_iUnion fun q => (hcut q).finite, hJG,
    fun x hx => ?_, B, finite_iUnion fun i => F.ends i,
    iUnion_subset fun i => inter_subset_right, ?_, hstar3, hstraight, hmeets,
    fun p => E ⟨p, Or.inl p.2⟩, τ, fun p => r ⟨p, Or.inl p.2⟩, fun p => hr0 _,
    fun p => by linarith [(hr ⟨p, Or.inl p.2⟩).2], hPc, fun p => hEp _, fun p => hEoff _,
    fun p p' h => hEd _ _ fun e => h (Subtype.ext (congrArg Subtype.val e :)), hgermτ,
    fun p y hy hd => ?_, fun p y hy hyG => ?_, fun p y hy hyJ => ?_⟩⟩
  · obtain ⟨q, hq⟩ := mem_iUnion.1 hx
    exact hCi q x ((C q).rim_subset_carrier hq.2)
  · refine disjoint_left.2 fun y hy hyQ => ?_
    obtain ⟨i, hi, -⟩ := mem_iUnion.1 hy
    exact F.avoid y hyQ i hi
  · exact Or.inr (mem_iUnion.2 ⟨_, hy.1, mem_sphere.2 hd⟩)
  · rcases hyG with h | h
    · exact Or.inr ⟨not_lt.1 fun hlt => h.2 (mem_iUnion.2 ⟨_, hy.1, mem_ball.2 hlt⟩),
        haround p y hy h.1⟩
    · obtain ⟨q, hq⟩ := mem_iUnion.1 h
      by_cases he : q = ⟨p, Or.inl p.2⟩
      · subst he
        exact Or.inl (mem_sphere.1 hq.2)
      · exact absurd hy
          ((hEd q _ he).notMem_of_mem_left (hCsub q ((C q).rim_subset_carrier hq)))
  · obtain ⟨q, hq⟩ := mem_iUnion.1 hyJ
    exact haround p y hy hq.1

end

end DefectTQFT.Net
