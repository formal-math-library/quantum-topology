/-
The pieces of a network whose coupons are shrunk to points.
-/
import Canon.Lemmas.DefectTQFT.FRS.Triangulation.Arms
import Canon.Lemmas.DefectTQFT.FRS.Triangulation.CellDecomposition
import Canon.Lemmas.DefectTQFT.FRS.Triangulation.Depth

/-!
# Networks whose coupons are shrunk to points

A deformation which shrinks the coupons of a network of the prescription to points takes its planar
part to a graph.  The pieces of the network, its coupons and the inner points of its lines, become
the different points of this graph.

## Main definitions

* `DefectTQFT.FRS.Network.place N H`: the points to which the pieces go.

## Main results

* `DefectTQFT.FRS.Network.IsShrinking.injOn_place`: different pieces go to different points.
* `DefectTQFT.FRS.Network.IsShrinking.mem_image_place_iff`: the image of the shadow.
* `DefectTQFT.FRS.Network.IsShrinking.faces`: the faces of the graph are open discs.
-/

open CategoryTheory MonoidalCategory Set Function
open RibbonGraphB (level unitSquare)
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.Network

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {N : Network X}
  {c : Fin N.graph.coupons} {r : Fin N.graph.ribbons}

/-- The pieces of the triangulation: the coupons and the inner points of the lines. -/
def pieces (N : Network X) : Set N.Piece :=
  {a | ∀ r s, a = .inl (r, s) → N.IsLine r ∧ s ∈ Ioo (0 : ℝ) 1}

theorem inr_mem_pieces (c : Fin N.graph.coupons) : .inr c ∈ N.pieces :=
  fun _ _ h => nomatch h

theorem inl_mem_pieces (hr : N.IsLine r) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    .inl (r, s) ∈ N.pieces := by
  intro r' s' h
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Sum.inl_injective h)
  exact ⟨hr, hs⟩

/-- The inner pieces of the edges of the triangulation are pieces of it. -/
theorem IsAssembled.edgePieces_subset (hA : N.IsAssembled) (e : N.TEdge) :
    N.edgePieces e ⊆ N.pieces := by
  have hl : ∀ {r}, N.IsLine r → N.linePieces r ⊆ N.pieces := by
    rintro r hr _ ⟨s, hs, rfl⟩
    exact inl_mem_pieces hr hs
  match e with
  | .inl c =>
    rintro a (rfl | ⟨r, hr, h | ⟨r', hb, h⟩ | ⟨q, p, rfl, -⟩⟩)
    · exact inr_mem_pieces _
    · exact hl (EndsAtEdge.isLine ⟨c.1, c.2, hr⟩) h
    · obtain ⟨p, h'⟩ := hA.endsAtBulk_of_isBefore hb
      exact hl h'.isLine h
    · exact inr_mem_pieces _
  | .inr r => exact hl r.2.isLine

/-- The points to which the pieces of a network go when its coupons are shrunk. -/
def place (N : Network X) (H : ℝ → X.carrier → X.carrier) : N.Piece → X.carrier :=
  Sum.elim (fun z => H 1 (N.strand z.1 z.2).1) fun c => H 1 (N.plaque c 0)

variable {d : X.carrier → ℝ} {π : X.carrier → X.carrier} {h : X.carrier → ℝ}
  {H : ℝ → X.carrier → X.carrier} (hA : N.IsAssembled) (hP : N.IsPlacedIn h)
  (hS : N.IsShiftedBoundary d π) (hH : N.IsShrinking d H)

theorem zero_mem_unitSquare : (0 : ℝ × ℝ) ∈ unitSquare :=
  ⟨left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩

section Shifted

include hA hP hS

/-- The lines are not in the collar. -/
theorem IsShiftedBoundary.one_le_depth_line (hr : N.IsLine r) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    1 ≤ d (N.strand r s).1 := by
  by_cases hm : N.EndsAsModule r
  · exact (hS.2.1 r hm s hs).ge
  · exact (hS.one_lt_depth_line hA hP hr hm hs).le

/-- Every coupon begins beyond the collar. -/
theorem IsShiftedBoundary.one_lt_depth_zero (c : Fin N.graph.coupons) : 1 < d (N.plaque c 0) := by
  by_cases hk : N.IsOuter c
  · obtain ⟨x₀, hx₀, hcr, -⟩ := hS.2.2.1 c hk
    have h0 := hcr 0 zero_mem_unitSquare
    exact (not_lt.1 fun h => (h0.2.1 h).not_gt hx₀.1).lt_of_ne fun h => hx₀.1.ne (h0.1.1 h.symm)
  · exact hS.one_lt_depth_plaque hA hP hk zero_mem_unitSquare

end Shifted

/-- An inner point of a planar ribbon is on no coupon. -/
theorem IsPlacedIn.notMem_plaque (hP : N.IsPlacedIn h) (hr : N.IsPlanar r) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (c : Fin N.graph.coupons) :
    (N.strand r s).1 ∉ N.plaque c '' unitSquare := by
  rintro ⟨q, hq, e⟩
  have hs' := Ioo_subset_Icc_self hs
  obtain ⟨i, -, -, rfl, -⟩ := N.strand_plaque r c s hs' q hq
    (Prod.ext e.symm ((hP.1 r hr).1 s hs'))
  cases i <;> simp [level] at hs

theorem IsShrinking.continuousOn_one (hH : N.IsShrinking d H) :
    ContinuousOn (H 1) {x | 1 ≤ d x} :=
  hH.continuousOn.comp (f := fun x => ((1 : ℝ), x)) (by fun_prop) fun x hx => ⟨by simp, hx⟩

namespace IsShrinking

include hA hP hS hH

/-- A coupon goes to one point. -/
theorem eq_place {x : X.carrier} (hx : x ∈ N.plaque c '' unitSquare) (hd : 1 ≤ d x) :
    H 1 x = N.place H (.inr c) :=
  (hH.eq_iff x _ hd (hS.one_lt_depth_zero hA hP c).le).2
    (.inr ⟨c, hx, mem_image_of_mem _ zero_mem_unitSquare⟩)

theorem isPutOn_iff {S : Set X.carrier} : N.IsPutOn d H c S ↔ N.place H (.inr c) ∈ S :=
  ⟨fun ⟨_, hx, hd, h⟩ => hH.eq_place hA hP hS hx hd ▸ h,
    fun h => ⟨_, mem_image_of_mem _ zero_mem_unitSquare, (hS.one_lt_depth_zero hA hP c).le, h⟩⟩

/-- The images of the lines. -/
theorem exists_isCourse (hr : N.IsLine r) {c c' : Fin N.graph.coupons}
    (hc : (r, false) ∈ N.graph.legs c true) (hc' : (r, true) ∈ N.graph.legs c' false) :
    ∃ γ σ, IsCourse (N.place H) (.inr c) (N.linePieces r) (.inr c') γ σ := by
  refine ⟨fun t => H 1 (N.strand r t).1, fun t => .inl (r, t), hH.continuousOn_one.comp
    (N.strand_contMDiffOn r).continuousOn.fst fun t ht => hS.one_le_depth_line hA hP hr ht,
    hH.eq_place hA hP hS (N.strand_mem_plaque hc) (hS.one_le_depth_line hA hP hr (by simp)),
    hH.eq_place hA hP hS (N.strand_mem_plaque hc') (hS.one_le_depth_line hA hP hr (by simp)),
    ⟨fun t ht => ⟨t, ht, rfl⟩, fun s _ t _ h => (Prod.ext_iff.1 (Sum.inl_injective h)).2, ?_⟩,
    fun t _ => rfl⟩
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨t, ht, rfl⟩

/-- Different pieces go to different points. -/
theorem injOn_place : InjOn (N.place H) N.pieces := by
  have hl := fun c => (hS.one_lt_depth_zero hA hP c).le
  have hm : ∀ c, N.plaque c 0 ∈ N.plaque c '' unitSquare := fun c =>
    mem_image_of_mem _ zero_mem_unitSquare
  have hne : ∀ {r s}, N.IsLine r → s ∈ Ioo (0 : ℝ) 1 → ∀ c,
      H 1 (N.strand r s).1 ≠ H 1 (N.plaque c 0) := by
    intro r s hr hs c h
    rcases (hH.eq_iff _ _ (hS.one_le_depth_line hA hP hr (Ioo_subset_Icc_self hs)) (hl c)).1 h with
      h | ⟨c', h', -⟩
    exacts [hP.notMem_plaque hr.1 hs c (h ▸ hm c), hP.notMem_plaque hr.1 hs c' h']
  rintro (⟨r, s⟩ | c) h₁ (⟨r', s'⟩ | c') h₂ h
  · obtain ⟨hr, hs⟩ := h₁ r s rfl
    obtain ⟨hr', hs'⟩ := h₂ r' s' rfl
    rcases (hH.eq_iff _ _ (hS.one_le_depth_line hA hP hr (Ioo_subset_Icc_self hs))
      (hS.one_le_depth_line hA hP hr' (Ioo_subset_Icc_self hs'))).1 h with e | ⟨c, h', -⟩
    · obtain ⟨rfl, rfl⟩ := N.strand_injective r r' s (Ioo_subset_Icc_self hs) s'
        (Ioo_subset_Icc_self hs') (Prod.ext e (((hP.1 r hr.1).1 s (Ioo_subset_Icc_self hs)).trans
          ((hP.1 r' hr'.1).1 s' (Ioo_subset_Icc_self hs')).symm))
      rfl
    · exact absurd h' (hP.notMem_plaque hr.1 hs c)
  · exact absurd h (hne (h₁ r s rfl).1 (h₁ r s rfl).2 c')
  · exact absurd h.symm (hne (h₂ r' s' rfl).1 (h₂ r' s' rfl).2 c)
  · have hi := fun c c' q hq q' hq' h => (N.plaque_injective c c' q hq q' hq' h).1
    rcases (hH.eq_iff _ _ (hl c) (hl c')).1 h with e | ⟨c'', ⟨q₁, hq₁, e₁⟩, q₂, hq₂, e₂⟩
    · rw [hi c c' 0 zero_mem_unitSquare 0 zero_mem_unitSquare e]
    · rw [← hi c'' c q₁ hq₁ 0 zero_mem_unitSquare e₁, hi c'' c' q₂ hq₂ 0 zero_mem_unitSquare e₂]

/-- **The image of the shadow.** -/
theorem mem_image_place_iff {x : X.carrier} (hx : 1 ≤ d x) (hc : IsCollar d π) :
    H 1 x ∈ N.place H '' N.pieces ↔ x ∈ N.shadow := by
  constructor
  · rintro ⟨⟨r, s⟩ | c, ha, h⟩
    · obtain ⟨hr, hs⟩ := ha r s rfl
      rcases (hH.eq_iff _ _ (hS.one_le_depth_line hA hP hr (Ioo_subset_Icc_self hs)) hx).1 h with
        rfl | ⟨c, h', -⟩
      · exact .inr (mem_iUnion₂.2 ⟨r, hr.1, mem_image_of_mem _ (Ioo_subset_Icc_self hs)⟩)
      · exact absurd h' (hP.notMem_plaque hr.1 hs c)
    · rcases (hH.eq_iff _ x (hS.one_lt_depth_zero hA hP c).le hx).1 h with rfl | ⟨c', -, h'⟩
      · exact .inl (mem_iUnion.2 ⟨c, mem_image_of_mem _ zero_mem_unitSquare⟩)
      · exact .inl (mem_iUnion.2 ⟨c', h'⟩)
  · have hcp : ∀ c, x ∈ N.plaque c '' unitSquare → H 1 x ∈ N.place H '' N.pieces := fun c h =>
      ⟨.inr c, inr_mem_pieces c, (hH.eq_place hA hP hS h hx).symm⟩
    rintro (h | h)
    · obtain ⟨c, h⟩ := mem_iUnion.1 h
      exact hcp c h
    · obtain ⟨r, hr, s, hs, rfl⟩ := mem_iUnion₂.1 h
      have hl : N.IsLine r := ⟨hr, fun b hb =>
        (hS.depth_boundaryLeg_lt_one hA hP hc hb hs).not_ge hx⟩
      rcases hs.1.eq_or_lt with rfl | h0
      · obtain ⟨c, h⟩ := hA.exists_root hl
        exact hcp c (N.strand_mem_plaque h)
      rcases hs.2.eq_or_lt with rfl | h1
      · obtain ⟨c, h⟩ := hA.exists_tip r
        exact hcp c (N.strand_mem_plaque h)
      · exact ⟨.inl (r, s), inl_mem_pieces hl ⟨h0, h1⟩, rfl⟩

/-- The coupons which go to the boundary. -/
theorem place_mem_boundary_iff :
    N.place H (.inr c) ∈ (𝓡∂ 2).boundary X.carrier ↔ N.IsOuter c := by
  have h0 := hS.one_lt_depth_zero hA hP c
  rw [← hH.boundary]
  constructor
  · rintro ⟨y, hy, e⟩
    have hy : d y = 1 := hy
    rcases (hH.eq_iff y _ hy.ge h0.le).1 e with rfl | ⟨c', ⟨q, hq, rfl⟩, q', hq', e'⟩
    · exact absurd hy h0.ne'
    · obtain rfl := (N.plaque_injective c' c q' hq' 0 zero_mem_unitSquare e').1
      by_contra hc
      exact (hS.one_lt_depth_plaque hA hP hc hq).ne' hy
  · intro hc
    obtain ⟨x₀, hx₀, hcr, -⟩ := hS.2.2.1 c hc
    have hq : (x₀, (0 : ℝ)) ∈ unitSquare := ⟨Ioo_subset_Icc_self hx₀, by simp⟩
    have h1 : d (N.plaque c (x₀, 0)) = 1 := (hcr _ hq).1.2 rfl
    exact ⟨_, h1, hH.eq_place hA hP hS (mem_image_of_mem _ hq) h1.ge⟩

omit hA hP in
/-- **The faces of the triangulation** are discs when those of the network are. -/
theorem faces (hc : IsCollar d π) (hF : HasDiscFaces d N.shadow) {T : Set X.carrier}
    (hT : ∀ x, 1 ≤ d x → (H 1 x ∈ T ↔ x ∈ N.shadow)) {z : X.carrier} (hz : z ∉ T) :
    Nonempty (connectedComponentIn Tᶜ z ≃ₜ ℝ × ℝ) := by
  obtain ⟨x, hx, rfl⟩ := hH.surjOn (mem_univ z)
  have hx : 1 ≤ d x := hx
  have hxS : x ∉ N.shadow := fun h => hz ((hT x hx).2 h)
  have hd := hc.1.contMDiff.continuous
  have hlt : ∀ {y}, 1 ≤ d y → y ∉ N.shadow → 1 < d y := fun {y} hy hyS => by
    refine hy.lt_of_ne fun h => hyS ?_
    rcases hS.1 y h.symm with ⟨r, hr, h⟩ | ⟨c, -, h⟩
    exacts [.inr (mem_iUnion₂.2 ⟨r, hr.isLine.1, h⟩), .inl (mem_iUnion.2 ⟨c, h⟩)]
  obtain ⟨e⟩ := hF x hxS (hlt hx hxS)
  refine (nonempty_homeomorph_connectedComponentIn (isClosed_le continuous_const hd).isCompact
    hH.continuousOn_one hH.surjOn hT (fun y hy y' hy' h => ?_) ?_ ?_ ⟨hx, hxS⟩).map
      fun e' => e'.symm.trans e
  · rcases (hH.eq_iff y y' hy.1 hy'.1).1 h with h | ⟨c, h, -⟩
    exacts [h, absurd (.inl (mem_iUnion.2 ⟨c, h⟩)) hy.2]
  · convert (isOpen_lt continuous_const hd).sdiff N.isClosed_shadow using 1
    ext y
    exact ⟨fun hy => ⟨hlt hy.1 hy.2, hy.2⟩, fun hy => ⟨(show 1 < d y from hy.1).le, hy.2⟩⟩
  · exact (isClosed_le continuous_const hd).isOpen_compl.sdiff N.isClosed_shadow

end IsShrinking

end DefectTQFT.FRS.Network

end
