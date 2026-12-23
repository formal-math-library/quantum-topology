/-
Every disoriented surface can be cut open along its seams.
-/
import Canon.Lemmas.Checks.DisorientedCobordism.ArcEnds
import Canon.Lemmas.Checks.DisorientedCobordism.MarkedPiece

/-!
# Cutting a disoriented surface open

The surface cut open along its seams is a neat piece of the orientation double cover.  With collars
of the seams and of the ends it is a marked surface.

## Main results

* `ClarkMorrisonWalker.SmoothCobordism.nonempty_cut`: every smooth disoriented surface can be cut
  open along its seams.
-/

open Set Filter Function Topology Module Manifold Sum Checks TwistedIBundle
open scoped Manifold ContDiff

noncomputable section

namespace ClarkMorrisonWalker.SmoothCobordism

variable {S T : DisorientedSmoothing} {M : SmoothCobordism S T}

/-- Over a seam point lie the two sides of the seam. -/
theorem exists_eq_of_proj_eq {x y : M.piece.Surface} (h : Cover.proj (M.piece.val x) =
    Cover.proj (M.piece.val y)) : x = y ∨ Cover.proj (M.piece.val x) ∈ M.seam ∧
      M.piece.val y = Cover.deck (M.piece.val x) := by
  rcases Cover.eq_or_eq_deck_of_proj_eq h.symm with h1 | h1
  · exact .inl (NeatPiece.injective_val h1.symm)
  · refine .inr ⟨by_contra fun h2 => ?_, h1⟩
    exact (deck_mem_piece_iff h2).1 (h1 ▸ NeatPiece.val_mem y) (NeatPiece.val_mem x)

/-- The surface cut open, with collars of the seams and of the ends. -/
theorem nonempty_cut_of_collars (C : M.SeamCollars) (E : M.EndCollars)
    (harc : ∀ i p c q, C.arc i p ≠ E.circle c q) (hloop : ∀ i p c q, C.loop i p ≠ E.circle c q) :
    Nonempty M.Cut := by
  choose start hstart using C.exists_start E
  choose finish hfinish using C.exists_finish E
  let Φ := overQuarterPlane M.piece.Surface
  let v : OverQuarterPlane M.piece.Surface → Cover (𝓡∂ 2) M.carrier := fun x =>
    M.piece.val (Φ.symm x)
  have hv : Continuous v := NeatPiece.contMDiff_val.continuous.comp Φ.symm.continuous
  have hvp : ∀ x, v x ∈ M.piece.carrier := fun x => NeatPiece.val_mem _
  have hseam : ∀ x, Cover.proj (v x) ∈ M.seam ↔ (∃ i s, x = Φ (C.arc i (halfLineMk 0, s))) ∨
      ∃ i z, x = Φ (C.loop i (halfLineMk 0, z)) := fun x => by
    obtain ⟨x, rfl⟩ := Φ.surjective x
    constructor
    · intro h
      rcases C.exists_eq x (mem_edge_piece_iff.2 h) with ⟨i, s, hi⟩ | ⟨i, z, hi⟩
      exacts [.inl ⟨i, s, congrArg Φ hi.symm⟩, .inr ⟨i, z, congrArg Φ hi.symm⟩]
    · rintro (⟨i, s, hi⟩ | ⟨i, z, hi⟩)
      · rw [hi]
        exact (C.isSide_arc i.1 i.2 s).mem_seam
      · rw [hi]
        exact (C.isSide_loop i.1 i.2 z).mem_seam
  refine ⟨{
    Arc := C.Arc
    Loop := C.Loop
    finite_arc := C.finite_arc
    finite_loop := C.finite_loop
    surface := C.markedSurface E harc hloop
    glue := fun x => Cover.proj (v x)
    continuous_glue := Cover.continuous_proj.comp hv
    surjective_glue := ?_
    glue_arc := fun a b s => (Cover.proj_deck _).symm.trans (congrArg Cover.proj (C.deck_arc a b s))
    glue_loop := fun l b z =>
      (Cover.proj_deck _).symm.trans (congrArg Cover.proj (C.deck_loop l b z))
    eq_or_of_glue_eq := ?_
    glue_mem_seam_iff := ?_
    isLocalDiffeomorphAt_glue := ?_
    orient_glue := ?_
    side_arc := ?_
    side_loop := ?_
    start := start
    finish := finish
    glue_start := fun a b => (hstart a).1 b
    glue_finish := fun a b => (hfinish a).1 b
    isEntry_start := fun a => (hstart a).2
    isEntry_finish := fun a => (hfinish a).2
    glue_circle := fun c z => E.proj_circle c z
    freeCollar := fun i => Φ ∘ E.interval i
    isLocalDiffeomorph_freeCollar := fun i p =>
      (E.isLocalDiffeomorph_interval i p).comp quarterPlane _ (Φ.isLocalDiffeomorph _)
    injective_freeCollar := ?_
    disjoint_freeCollar := ?_
    glue_freeCollar_zero := fun i s => E.proj_interval i s
    glue_freeCollar_mem_seam_iff := fun i p => mem_edge_piece_iff.symm.trans
      (E.interval_mem_edgeFace_iff i p) }⟩
  · intro x
    obtain ⟨ξ, rfl⟩ := Cover.surjective_proj (I := 𝓡∂ 2) x
    by_cases h : ξ ∈ M.piece.carrier
    · exact ⟨Φ ⟨ξ, h⟩, rfl⟩
    · have h1 : Cover.proj ξ ∉ M.seam := fun h1 => h (mem_piece_of_mem_seam h1)
      exact ⟨Φ ⟨Cover.deck ξ, (deck_mem_piece_iff h1).2 h⟩, Cover.proj_deck ξ⟩
  · intro x y h
    rcases exists_eq_of_proj_eq (x := Φ.symm x) (y := Φ.symm y) h with h1 | ⟨h1, h2⟩
    · exact .inl (Φ.symm.injective h1)
    · refine .inr ?_
      rcases (hseam x).1 h1 with ⟨i, s, rfl⟩ | ⟨i, z, rfl⟩
      · exact .inl ⟨i.1, i.2, s, rfl, Φ.symm.injective (NeatPiece.injective_val
          (h2.trans (C.deck_arc i.1 i.2 s)))⟩
      · exact .inr ⟨i.1, i.2, z, rfl, Φ.symm.injective (NeatPiece.injective_val
          (h2.trans (C.deck_loop i.1 i.2 z)))⟩
  · exact fun x => (hseam x).trans (or_congr Prod.exists Prod.exists)
  · intro x h
    have h1 : M.piece.carrier ∈ 𝓝 (v x) := by_contra fun h1 => h (mem_edge_piece_iff.1 ⟨hvp x, h1⟩)
    exact ((Φ.symm.isLocalDiffeomorph x).comp (𝓡∂ 2) _ (NeatPiece.isLocalDiffeomorphAt_val h1)).comp
      (𝓡∂ 2) _ (Cover.isLocalDiffeomorph_proj _)
  · intro x h
    have hvd : MDifferentiable (𝓠 2) (𝓡∂ 2) M.piece.val :=
      NeatPiece.contMDiff_val.mdifferentiable (by simp)
    obtain ⟨A, hA, hAo⟩ :
        (C.markedSurface E harc hloop).orientation.PreservesAt Cover.orientation v x :=
      (ModelChange.preserves_comp_equiv_symm_iff _ _ hvd).2 (M.piece.preserves_val _) x
    refine ⟨A, fun w => (hA w).trans ?_, hAo.trans ((mem_piece_iff h).1 (hvp x))⟩
    have h1 := mfderiv_comp x ((Cover.contMDiff_proj (n := 1) (v x)).mdifferentiableAt one_ne_zero)
      ((hvd _).comp x (Φ.symm.contMDiff.mdifferentiable (by simp) x))
    refine (DFunLike.congr_fun (Cover.mfderiv_proj (v x)) _).symm.trans ?_
    exact (DFunLike.congr_fun h1 w).symm
  · intro a b s φ hφ
    filter_upwards [hv.continuousAt.eventually ((C.isSide_arc a b s).eventually_pos_iff hφ)]
      with x hx
    exact hx (hvp x)
  · intro a b s φ hφ
    filter_upwards [hv.continuousAt.eventually ((C.isSide_loop a b s).eventually_pos_iff hφ)]
      with x hx
    exact hx (hvp x)
  · exact fun i => Φ.injective.comp fun p q h =>
      (Prod.mk.inj (inl_injective (E.injective (a₁ := inl (i, p)) (a₂ := inl (i, q)) h))).2
  · intro i i' hi
    refine disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    exact hi (Prod.mk.inj (inl_injective (E.injective (a₁ := inl (i, p)) (a₂ := inl (i', q))
      (Φ.injective hq.symm)))).1

variable (M) in
/-- **Cutting.**  Every smooth disoriented surface can be cut open along its seams. -/
theorem nonempty_cut : Nonempty M.Cut := by
  let q : M.piece.Surface → M.carrier := fun x => Cover.proj (M.piece.val x)
  have hq : Continuous q := Cover.continuous_proj.comp NeatPiece.contMDiff_val.continuous
  have h1 : IsClosed (⋃ c, range (M.circle c)) := isClosed_iUnion_of_finite fun c =>
    (isCompact_range (M.contMDiff_circle c).continuous).isClosed
  have h2 : Disjoint (M.seam) (⋃ c, range (M.circle c)) := by
    refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨c, z, rfl⟩ := mem_iUnion.1 hx'
    exact M.circle_notMem_seam c z hx
  obtain ⟨U, V, hU, hV, hsU, hcV, hUV⟩ := normal_separation M.isClosed_seam h1 h2
  obtain ⟨C, hCa, hCl⟩ := exists_seamCollars (hU.preimage hq) fun x hx =>
    hsU (mem_edge_piece_iff.1 hx)
  obtain ⟨E, hE⟩ := exists_endCollars (hV.preimage hq) fun x c z h =>
    hcV (mem_iUnion.2 ⟨c, z, h.symm⟩)
  exact nonempty_cut_of_collars C E (fun i p c p' h => disjoint_left.1 hUV (hCa i p) (h ▸ hE c p'))
    fun i p c p' h => disjoint_left.1 hUV (hCl i p) (h ▸ hE c p')

end ClarkMorrisonWalker.SmoothCobordism
