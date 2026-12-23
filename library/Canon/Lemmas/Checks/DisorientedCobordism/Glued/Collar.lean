/-
The ends of a disoriented surface have a collar off the seams.
-/
import Canon.Lemmas.Checks.DisorientedCobordism.NonemptyCut
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds

/-!
# A collar of the ends off the seams

## Main result

* `ClarkMorrisonWalker.SmoothCobordism.exists_isOpenEmbedding_collar`: some of the circles and of
  the open intervals of the ends have an open collar off the seams.
-/

open Set Filter Function Topology Module Manifold Sum Checks TwistedIBundle
open scoped Manifold ContDiff

noncomputable section

namespace ClarkMorrisonWalker.SmoothCobordism

variable {S T : DisorientedSmoothing}

/-- Open intervals and circles, one for each element of `α` and of `β`. -/
abbrev OpenCurve (α β : Type) : Type := (Σ _ : α, Ioo (0 : ℝ) 1) ⊕ Σ _ : β, Circle

/-- **The ends have an open collar off the seams.** -/
theorem exists_isOpenEmbedding_collar (M : SmoothCobordism S T) {α β : Type}
    {a : α → EndInterval S T} {b : β → S.Circle ⊕ T.Circle} (ha : Injective a) (hb : Injective b) :
    ∃ κ : EuclideanHalfSpace 1 × OpenCurve α β → M.carrier, IsOpenEmbedding κ ∧
      (∀ p, κ p ∉ M.seam) ∧ (∀ i s, κ (halfLineMk 0, inl ⟨i, s⟩) = M.interval (a i) s) ∧
      ∀ c z, κ (halfLineMk 0, inr ⟨c, z⟩) = M.circle (b c) z := by
  let q : M.piece.Surface → M.carrier := fun x => Cover.proj (M.piece.val x)
  have hq : Continuous q := Cover.continuous_proj.comp NeatPiece.contMDiff_val.continuous
  obtain ⟨C, hC⟩ := exists_endCollars (M := M) (M.isClosed_seam.preimage hq).isOpen_compl
    fun x c z h h' => M.circle_notMem_seam c z (h ▸ h')
  have hqn : ∀ x, q x ∉ M.seam → map q (𝓝 x) = 𝓝 (q x) := fun x h => by
    have h1 : M.piece.carrier ∈ 𝓝 (M.piece.val x) :=
      by_contra fun h1 => h (mem_edge_piece_iff.1 ⟨NeatPiece.val_mem _, h1⟩)
    exact IsLocalDiffeomorphAt.map_nhds_eq' ((NeatPiece.isLocalDiffeomorphAt_val h1).comp (𝓡∂ 2) _
      (Cover.isLocalDiffeomorph_proj _))
  let σ : β → Circle ≃ₜ OverHalfSpace 1 Circle := fun c =>
    (if (b c).isRight then .inv Circle else .refl Circle : Circle ≃ₜ Circle).trans
      (OverHalfSpace.diffeomorph 1 Circle ∞).toHomeomorph
  let k : EuclideanHalfSpace 1 × OpenCurve α β → M.piece.Surface := fun p =>
    Sum.elim (fun i => C.interval (a i.1) (p.1, ⟨i.2, Ioo_subset_Icc_self i.2.2⟩))
      (fun c => C.circle (b c.1) (p.1, σ c.1 c.2)) p.2
  have hk : ∀ p, q (k p) ∉ M.seam := by
    rintro ⟨t, ⟨i, s⟩ | ⟨c, z⟩⟩ h
    · rcases (C.interval_mem_edgeFace_iff _ _).1 (mem_edge_piece_iff.2 h) with h | h
      · exact s.2.1.ne' (congrArg Subtype.val h)
      · exact s.2.2.ne (congrArg Subtype.val h)
    · exact hC _ _ h
  have hinj : Injective k := by
    rintro ⟨t, ⟨i, s⟩ | ⟨c, z⟩⟩ ⟨t', ⟨i', s'⟩ | ⟨c', z'⟩⟩ h
    · obtain ⟨h1, h2⟩ := Prod.mk.inj
        (inl_injective (C.injective (a₁ := inl (a i, _)) (a₂ := inl (a i', _)) h))
      obtain rfl := ha h1
      obtain ⟨rfl, h3⟩ := Prod.mk.inj h2
      obtain rfl : s = s' := Subtype.ext (congrArg (fun x : Icc (0 : ℝ) 1 => (x : ℝ)) h3)
      rfl
    · exact (inl_ne_inr (C.injective (a₁ := inl (a i, _)) (a₂ := inr (b c', _)) h)).elim
    · exact (inr_ne_inl (C.injective (a₁ := inr (b c, _)) (a₂ := inl (a i', _)) h)).elim
    · obtain ⟨h1, h2⟩ := Prod.mk.inj
        (inr_injective (C.injective (a₁ := inr (b c, _)) (a₂ := inr (b c', _)) h))
      obtain rfl := hb h1
      obtain ⟨rfl, h3⟩ := Prod.mk.inj h2
      obtain rfl : z = z' := (σ c).injective h3
      rfl
  have hnhds : ∀ p, map k (𝓝 p) = 𝓝 (k p) := by
    have key : ∀ {Z : Type} [TopologicalSpace Z] {e : Z → OpenCurve α β}, IsOpenEmbedding e →
        ∀ t z, map k (𝓝 (t, e z)) =
          map (fun p : EuclideanHalfSpace 1 × Z => k (p.1, e p.2)) (𝓝 (t, z)) := fun he t z =>
      (congrArg (map k) ((IsOpenEmbedding.id.prodMap he).map_nhds_eq (t, z)).symm).trans
        Filter.map_map
    rintro ⟨t, ⟨i, s⟩ | ⟨c, z⟩⟩
    · have h := (IsOpenEmbedding.id (X := EuclideanHalfSpace 1)).prodMap (IsOpenEmbedding.inclusion
        (Ioo_subset_Icc_self (a := (0 : ℝ)) (b := 1))
        (isOpen_Ioo.preimage continuous_subtype_val)) |>.map_nhds_eq (t, s)
      exact (key (IsOpenEmbedding.inl.comp .sigmaMk) t s).trans
        ((Filter.map_map.symm.trans (congrArg (map (C.interval (a i))) h)).trans
          (C.isLocalDiffeomorph_interval (a i) _).map_nhds_eq')
    · have h := (IsOpenEmbedding.id (X := EuclideanHalfSpace 1)).prodMap
        (σ c).isOpenEmbedding |>.map_nhds_eq (t, z)
      exact (key (IsOpenEmbedding.inr.comp .sigmaMk) t z).trans
        ((Filter.map_map.symm.trans (congrArg (map (C.circle (b c))) h)).trans
          (C.isLocalDiffeomorph_circle (b c) _).map_nhds_eq')
  refine ⟨q ∘ k, .of_continuous_injective_isOpenMap ?_ ?_ ?_, hk, fun i s => C.proj_interval _ _,
    fun c z => ?_⟩
  · refine hq.comp (continuous_iff_continuousAt.2 fun p => (hnhds p).le)
  · intro p p' h
    rcases exists_eq_of_proj_eq h with h | h
    · exact hinj h
    · exact (hk p h.1).elim
  · refine isOpenMap_iff_nhds_le.2 fun p => ?_
    rw [← Filter.map_map, hnhds, hqn _ (hk p)]
    rfl
  · refine (C.proj_circle (b c) _).trans (congrArg _ ?_)
    cases (b c).isRight
    exacts [rfl, inv_inv z]

end ClarkMorrisonWalker.SmoothCobordism
