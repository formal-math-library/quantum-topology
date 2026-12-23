/-
A handle on the wall over a circle.
-/
import Canon.Lemmas.BarNatan.DiskCob3.AddDisc
import Canon.Lemmas.BarNatan.DiskCob3l.Forget
import Canon.Lemmas.BarNatan.DiskCob3l.Window
import Canon.Lemmas.BarNatan.Reading.Connected

/-!
# A handle on the wall over a circle

The wall over a single circle with a tube between two of its points is a torus with two holes.

## Main results

* `BarNatan.DiskCob3.IsWindow.exists_isTube`: the surface with a tube between the two sides of a
  window.
* `BarNatan.DiskCob3.AddsDisc.exists_handle`: the torus with two holes.
-/

open Set Metric Topology AlgebraicTopology FurtherNotions

noncomputable section

namespace BarNatan.DiskCob3

open CylinderCobordism (solidCylinder)
open EmbeddedCob3 (curtain mem_curtain)

/-- The tube between the two sides of a window. -/
theorem IsWindow.exists_isTube {S D : Set ℂ} {φ : ℂ → ℂ} (hφ : IsWindow S D φ) :
    ∃ ψ, IsTube ψ (curtain S) (windowSurface S φ
      (windowSolid ∅ (Icc (-3) 3 ×ℂ Icc (3 / 2) 2) (Icc (1 / 4) (3 / 4)))) := by
  set V := windowSolid ∅ (Icc (-3) 3 ×ℂ Icc (3 / 2) 2) (Icc (1 / 4) (3 / 4)) with hV
  let f : ℂ × ℝ → ℂ × ℝ := Prod.map φ id
  have hf : IsOpenEmbedding f := hφ.isOpenEmbedding.prodMap .id
  have himg : ∀ X, f ∘ turn '' (turn ⁻¹' X) = f '' X := fun X => by
    rw [image_comp, turn.image_preimage]
  have key : ∀ {C F : Set (ℂ × ℝ)}, (∀ w, ∀ t ∈ Ioo (0 : ℝ) 1, (φ w, t) ∈ C ↔ (w, t) ∈ F) →
      C ∩ f '' (univ ×ˢ Ioo 0 1) = f '' (univ ×ˢ Ioo 0 1 ∩ F) := fun h => by
    ext p
    constructor
    · rintro ⟨hp, ⟨w, t⟩, ht, rfl⟩
      exact ⟨(w, t), ⟨ht, (h w t ht.2).1 hp⟩, rfl⟩
    · rintro ⟨⟨w, t⟩, ⟨ht, hp⟩, rfl⟩
      exact ⟨(h w t ht.2).2 hp, (w, t), ht, rfl⟩
  have hlevel : ∀ z, ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Ioo (0 : ℝ) 1 →
      ((z, t) ∈ windowSurface S φ V ↔ z ∈ S) := fun z t ht ht' => by
    have h1 : t ∈ Iio (1 / 4 : ℝ) ∪ Ioi (3 / 4) := by
      by_contra! h
      rw [mem_union, mem_Iio, mem_Ioi, not_or, not_lt, not_lt] at h
      exact ht' ⟨by linarith, by linarith⟩
    refine (hφ.mem_windowSurface_iff_of_level (isOpen_Iio.union isOpen_Ioi) (p := False)
      (fun _ _ => Iff.rfl) (fun s hs hs' => ?_) h1 ht z).trans (or_iff_left And.right)
    rcases hs with hs | hs
    exacts [hs'.1.not_gt hs, hs'.2.not_gt hs]
  refine (BarNatan.exists_isTube (hf.comp turn.isOpenEmbedding)
    (A := turn ⁻¹' (sides ×ˢ univ)) (s := Icc (3 / 2) 2 ×ℂ Icc (1 / 4) (3 / 4)) (a := -2) (b := 2)
    (a' := -3) (b' := 3)
    (B := turn ⁻¹' (univ ×ˢ Ioo 0 1)) (C := curtain S) (C' := windowSurface S φ V)
    ((isClosed_sides.prod isClosed_univ).preimage turn.continuous)
    (convex_reProdIm (convex_Icc _ _) (convex_Icc _ _)) (isCompact_Icc.reProdIm isCompact_Icc)
    ⟨⟨7 / 4, 1 / 2⟩, by
      rw [Complex.interior_reProdIm, interior_Icc, interior_Icc]
      constructor <;> constructor <;> norm_num⟩ (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ ?_).imp fun ψ h => h.1
  · ext ⟨⟨x, y⟩, t⟩
    simp only [sides, turn_apply, mem_preimage, mem_inter_iff, mem_union, mem_prod,
      Complex.mem_reProdIm, mem_Icc, mem_Ici, mem_Iic, mem_univ, and_true]
    grind
  · rintro ⟨⟨x, y⟩, t⟩ ⟨⟨-, h1⟩, -⟩
    have h1 : y ∈ Icc (1 / 4 : ℝ) (3 / 4) := h1
    have h2 : y ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [h1.1], by linarith [h1.2]⟩
    exact ⟨mem_univ _, h2⟩
  · rw [himg, ← turn.preimage_frontier, ← preimage_inter, himg]
    refine key fun w t ht => ?_
    rw [mem_curtain, hφ.mem_iff, frontier_prod_univ_eq, mem_prod, mem_frontier_sides]
    exact ⟨fun h => ⟨h.1, mem_univ _⟩, fun h => ⟨h.1, ht.1.le, ht.2.le⟩⟩
  · have h1 : turn ⁻¹' (sides ×ˢ univ) ∪ (Icc (3 / 2) 2 ×ℂ Icc (1 / 4) (3 / 4)) ×ˢ Icc (-3) 3 =
        turn ⁻¹' V := by
      ext ⟨⟨x, y⟩, t⟩
      simp only [hV, windowSolid, turn_apply, mem_preimage, mem_union, mem_prod,
        Complex.mem_reProdIm, mem_Icc, mem_empty_iff_false, and_false, or_false]
      grind
    rw [h1, himg, ← turn.preimage_frontier, ← preimage_inter, himg]
    exact key fun w t ht => (apply_mem_windowSurface hφ.injective).trans
      (and_iff_right ⟨ht.1.le, ht.2.le⟩)
  · rw [himg]
    ext ⟨z, t⟩
    refine and_congr_left fun hz => ?_
    by_cases hzφ : z ∈ range φ
    · obtain ⟨w, rfl⟩ := hzφ
      have ht : t ∉ Ioo (0 : ℝ) 1 := fun ht => hz ⟨(w, t), ⟨mem_univ _, ht⟩, rfl⟩
      by_cases ht' : t ∈ Icc (0 : ℝ) 1
      · rw [hlevel _ t ht' ht, mem_curtain]
        exact and_iff_left ht'
      · exact iff_of_false (fun h => ht' (mem_curtain.1 h).2) fun h => ht' h.1
    · exact mem_curtain.trans (and_comm.trans (mem_windowSurface_of_notMem hzφ).symm)

open BarNatan (Cobordism)

variable {E S : DiskCob3 (circlePoints 0)} {D : Set ℂ}

/-- The circles between two smoothings without boundary points are their loops. -/
theorem circleCount_univ (O O' : BarNatan.Smoothing 0) :
    circleCount O O' Finset.univ = Fintype.card O.Loop + Fintype.card O'.Loop := by
  simp [circleCount]

variable {O : BarNatan.Smoothing 0} {c : O.Loop → Set ℂ}

/-- A smoothing without points has no loops. -/
theorem card_loop_of_curve_eq_empty (hO : S.IsReading O c) (hS : S.curve = ∅) :
    Fintype.card O.Loop = 0 := by
  refine Fintype.card_eq_zero_iff.2 ⟨fun l => ?_⟩
  obtain ⟨⟨x, hx, -⟩, -⟩ := hO.loop_mem l
  exact notMem_empty x (hS ▸ hx)

/-- A single added circle is one loop. -/
theorem AddsDisc.card_loop (h : AddsDisc E S D) (hE : E.curve = ∅) (hO : S.IsReading O c) :
    Fintype.card O.Loop = 1 := by
  obtain ⟨g, rfl⟩ := h.isDisc
  have hc : S.curve = g '' sphere 0 1 := by
    rw [h.curve_eq, hE, empty_union, ← g.image_frontier, frontier_closedBall _ one_ne_zero]
  have hcon : IsConnected S.curve := by
    rw [hc]
    exact (isConnected_sphere (by simp) 0 zero_le_one).image g g.continuous.continuousOn
  have hr : range c = {S.curve} := by
    rw [hO.range_loop, FurtherNotions.pieces_of_isConnected hcon]
    refine sep_eq_self_iff_mem_true.2 fun K hK => ?_
    rw [mem_singleton_iff.1 hK, disjoint_iff_inter_eq_empty, hO.inter_sphere]
    exact range_eq_empty _
  rw [← Nat.card_eq_fintype_card, ← Set.ncard_range_of_injective hO.injective_loop, hr,
    ncard_singleton]

/-- **A handle on the wall over a circle.** -/
theorem AddsDisc.exists_handle (h : AddsDisc E S D) (hE : E.curve = ∅) :
    ∃ (C : Set (ℂ × ℝ)) (hC : IsCobordism S S C), abstract hC = Cobordism.gather Finset.univ 1 := by
  have hl := h.card_loop hE (isReading_type S)
  obtain ⟨l⟩ : Nonempty S.type.Loop := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨g, rfl⟩ := h.isDisc
  have hS : S.curve = g '' sphere 0 1 := by
    rw [h.curve_eq, hE, empty_union, ← g.image_frontier, frontier_closedBall _ one_ne_zero]
  have hS' : IsConnected S.curve := hS ▸
    (isConnected_sphere (by simp) 0 zero_le_one).image g g.continuous.continuousOn
  -- a disc inside the circle, and a window about it
  let n : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ (2⁻¹ : ℂ) (by norm_num)).trans g
  have hn : n '' closedBall 0 1 ⊆ g '' ball 0 1 := by
    rintro _ ⟨z, hz, rfl⟩
    refine mem_image_of_mem g (mem_ball_zero_iff.2 ?_)
    have := mem_closedBall_zero_iff.1 hz
    change ‖(2⁻¹ : ℂ) * z‖ < 1
    rw [norm_mul, norm_inv, Complex.norm_ofNat]
    linarith
  obtain ⟨T, hT⟩ := exists_addsDisc S n
    (hn.trans ((image_mono ball_subset_closedBall).trans h.subset)) (by
      rw [hS]
      exact (disjoint_image_iff g.injective).2 sphere_disjoint_ball |>.mono_right hn)
  obtain ⟨φ, hφ⟩ := hT.exists_isWindow hS'.nonempty
  have hC := hT.isCobordism_tube hφ
  obtain ⟨ψ, hψ⟩ := hφ.exists_isTube
  refine ⟨_, hC, ?_⟩
  set C := windowSurface S.curve φ
    (windowSolid ∅ (Icc (-3) 3 ×ℂ Icc (3 / 2) 2) (Icc (1 / 4) (3 / 4)))
  -- the surface is connected, and its Euler characteristic is that of the wall less two
  have hW := isCobordism_curtain S
  have hWc : IsConnected (curtain S.curve) := hS'.prod (isConnected_Icc zero_le_one)
  have := hW.isSurface.locallyConnectedSpace
  have := hC.isSurface.locallyConnectedSpace
  obtain ⟨K, hK, L, hL, L', hL', -, -, hp, -, hχ⟩ := hψ.exists_pieces hW.isCompact hC.isCompact
    (fun P hP _ => hW.isNbhdRetract S.finite hP) fun P hP _ => hC.isNbhdRetract S.finite hP
  rw [pieces_of_isConnected hWc, mem_singleton_iff] at hL hL'
  subst hL hL'
  rw [pieces_of_isConnected hWc, pair_eq_singleton, Set.sdiff_self] at hp
  have hKc : IsConnected K := by
    obtain ⟨q, hq, rfl⟩ := hK
    exact isConnected_connectedComponentIn_iff.2 hq
  have hKC : K = C := (subset_of_mem_pieces hK).antisymm fun p hpC => by
    have h1 : connectedComponentIn C p = K := by
      by_contra h1
      exact notMem_empty _ (hp.subset ⟨⟨p, hpC, rfl⟩, h1⟩)
    exact h1 ▸ mem_connectedComponentIn hpC
  have hW0 : eulerCharacteristic ↥(curtain S.curve) = 0 := by
    have h1 : curtain S.curve =
        g.prodCongr (Homeomorph.refl ℝ) '' (sphere 0 1 ×ˢ Icc (0 : ℝ) 1) := by
      rw [hS]
      exact (prodMap_image_prod g id _ _).trans (congrArg _ (image_id _)) |>.symm
    rw [h1, ← eulerCharacteristic_eq_of_homeomorph (Homeomorph.image _ _),
      eulerCharacteristic_sphere_prod_Icc]
  rw [union_self, hW0, hKC] at hχ
  refine (isUnderlying_underlying _ _ hC).unique (hC.isSurface.isUnderlying_gather
    (isReading_type S) (isReading_type S) (hKC ▸ hKc)
    (Sum.inr (Sum.inl l)) ?_)
  rw [circleCount_univ, hl]
  push_cast
  linarith

end BarNatan.DiskCob3
