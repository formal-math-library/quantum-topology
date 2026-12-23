import Canon.Bridge.Proofs.Manifold3.ResiduallyFinite.BasePresentation
import Canon.Bridge.Proofs.Manifold3.ResiduallyFinite.Piece
import Canon.Manifold3.TorusDecomposition.Proofs.SeifertTrees.FibreClass

/-!
# The outer region of a Seifert piece

The points of the space of fibres outside the closed half discs form a connected set, over which
the piece is path connected; loops over it lie, modulo the fibre, in the free part of the base
presentation, which has no torsion.

## Main results

* `Manifold3.BasePresentation.exists_path_outer`: paths over the outer region.
* `Manifold3.BasePresentation.mk_mem_range_free`: loops over it.
-/

open Set Topology FundamentalGroup NormalSurfaces NormalSurfaces.SeifertBase
open scoped unitInterval

noncomputable section

namespace Manifold3

variable {X : Type} [TopologicalSpace X] {S : Manifold3.SeifertFibration X}

/-- The part over a connected set of fibres is connected. -/
theorem isPreconnected_preimage_fibreMk {R : Set (Quotient S.fibres)} (hc : IsPreconnected R) :
    IsPreconnected (S.fibreMk ⁻¹' R) := by
  intro u v hu hv huv ⟨x, hxR, hxu⟩ ⟨y, hyR, hyv⟩
  obtain ⟨b, hbR, ⟨x', hx', rfl⟩, ⟨y', hy', hxy⟩⟩ :=
    hc (S.fibreMk '' u) (S.fibreMk '' v) (S.isOpenMap_fibreMk u hu)
      (S.isOpenMap_fibreMk v hv) (fun b hb => by
        obtain ⟨z, rfl⟩ := S.fibreMk_surjective b
        exact (huv hb).imp (mem_image_of_mem _) (mem_image_of_mem _))
      ⟨_, hxR, x, hxu, rfl⟩ ⟨_, hyR, y, hyv, rfl⟩
  have hsub : {z | S.fibres.r z x'} ⊆ S.fibreMk ⁻¹' R := fun z hz => by
    rw [mem_preimage, S.fibreMk_eq_iff.2 hz]
    exact hbR
  obtain ⟨z, hz, hzu, hzv⟩ := (S.isConnected_fibre x').2 u v hu hv (hsub.trans huv)
    ⟨x', S.fibres.refl x', hx'⟩ ⟨y', S.fibreMk_eq_iff.1 hxy, hy'⟩
  exact ⟨z, hsub hz, hzu, hzv⟩

/-- The space of fibres outside the closed half discs is connected. -/
theorem isPreconnected_outerRegion [ConnectedSpace X] {r : ℕ} {j : HalfPlane → Quotient S.fibres}
    (hj : IsOpenEmbedding j) :
    IsPreconnected (j '' {z | ∃ k : Fin r, radius k z ≤ 3 / 8})ᶜ := by
  have : ConnectedSpace (Quotient S.fibres) :=
    S.fibreMk_surjective.connectedSpace S.continuous_fibreMk
  obtain ⟨L, hL0, hLj, hLout⟩ := exists_push (r := r) hj
  set O := (j '' {z | ∃ k : Fin r, radius k z ≤ 3 / 8})ᶜ
  have hLO : ∀ t, ∀ c ∈ O, L (t, c) ∈ O := fun t c hc => by
    by_cases hcj : c ∈ range j
    · obtain ⟨z, rfl⟩ := hcj
      rw [hLj, mem_outerRegion_iff hj]
      exact lift_mem_outer (q := (t, z)) ((mem_outerRegion_iff hj).1 hc)
    · rwa [hLout t c hcj]
  have hL1 : ∀ c, L (1, c) ∈ O := fun c => by
    by_cases hcj : c ∈ range j
    · obtain ⟨z, rfl⟩ := hcj
      rw [hLj, mem_outerRegion_iff hj]
      exact lift_one_mem_outer z
    · rw [hLout 1 c hcj]
      exact fun hc => hcj (image_subset_range _ _ hc)
  obtain ⟨b⟩ := (inferInstance : Nonempty (Quotient S.fibres))
  -- every point is joined inside the region to the connected image of the push
  refine isPreconnected_of_forall (L (1, b)) fun c hc =>
    ⟨range (fun t => L (t, c)) ∪ range (fun b => L (1, b)), ?_, Or.inr ⟨_, rfl⟩,
      Or.inl ⟨0, hL0 c⟩, ?_⟩
  · exact union_subset (range_subset_iff.2 fun t => hLO t c hc) (range_subset_iff.2 hL1)
  · exact IsPreconnected.union (L (1, c)) ⟨1, rfl⟩ ⟨c, rfl⟩
      (isPreconnected_range (L.continuous.comp (Continuous.prodMk_left c)))
      (isPreconnected_range (L.continuous.comp (Continuous.prodMk_right 1)))

namespace BasePresentation

variable {x : X} (P : BasePresentation S x)

/-- The points of the space of fibres outside the closed half discs. -/
def outer : Set (Quotient S.fibres) :=
  (P.j '' {z | ∃ k : Fin P.r, radius k z ≤ 3 / 8})ᶜ

variable (hX : NormalSurfaces.TorusUniqueness.IsToralPiece X)
include hX

/-- The outer region is connected. -/
theorem isPreconnected_outer : IsPreconnected P.outer :=
  have := hX.connectedSpace
  isPreconnected_outerRegion P.isOpenEmbedding

/-- Every point over the outer region is joined to the base point over it. -/
theorem exists_path_outer {y : X} (hy : S.fibreMk y ∈ P.outer) :
    ∃ p : Path x y, ∀ t, S.fibreMk (p t) ∈ P.outer := by
  have := hX.isOrientableManifold.1.locallyPathConnectedSpace
  have hc : IsConnected (S.fibreMk ⁻¹' P.outer) :=
    ⟨⟨x, P.outer_mem⟩, isPreconnected_preimage_fibreMk (P.isPreconnected_outer hX)⟩
  have hopen : IsOpen (S.fibreMk ⁻¹' P.outer) :=
    (isOpen_outerRegion P.isOpenEmbedding).preimage S.continuous_fibreMk
  obtain ⟨p, hp⟩ :=
    (hopen.isConnected_iff_isPathConnected.1 hc).joinedIn x P.outer_mem y hy
  exact ⟨p, hp⟩

omit hX

/-- A loop over the outer region lies in the free part modulo the fibre. -/
theorem mk_mem_range_free [(Subgroup.zpowers P.fibre).Normal] (l : Path x x)
    (hl : ∀ t, S.fibreMk (l t) ∈ P.outer) :
    QuotientGroup.mk' (Subgroup.zpowers P.fibre) (fromPath (Path.Homotopic.Quotient.mk l)) ∈
      P.free.range := by
  rw [P.range_free]
  refine Subgroup.mem_map_of_mem _ ?_
  let W := S.fibreMk ⁻¹' P.outer
  let l' : Path (⟨x, P.outer_mem⟩ : W) ⟨x, P.outer_mem⟩ :=
    { toFun := fun t => ⟨l t, hl t⟩
      continuous_toFun := l.continuous.subtype_mk _
      source' := Subtype.ext l.source
      target' := Subtype.ext l.target }
  refine ⟨fromPath (Path.Homotopic.Quotient.mk l'), ?_⟩
  show (fundamentalGroupMulEquivOfPath (Path.refl x)).symm _ = _
  rw [MulEquiv.symm_apply_eq, fundamentalGroupMulEquivOfPath_refl]
  exact congrArg (fun l : Path x x => fromPath (Path.Homotopic.Quotient.mk l)) (Path.ext rfl)

/-- The class in the base group of the loop out along `p` and back along `q` of two paths over
the outer region is free. -/
theorem mk_trans_symm_mem_range_free [(Subgroup.zpowers P.fibre).Normal] {y : X} (p q : Path x y)
    (hp : ∀ t, S.fibreMk (p t) ∈ P.outer) (hq : ∀ t, S.fibreMk (q t) ∈ P.outer) :
    QuotientGroup.mk' (Subgroup.zpowers P.fibre)
        (fromPath (Path.Homotopic.Quotient.mk (p.trans q.symm))) ∈ P.free.range := by
  refine P.mk_mem_range_free _ fun t => ?_
  have : (p.trans q.symm) t ∈ range p ∪ range q := by
    rw [← q.symm_range, ← Path.trans_range]; exact mem_range_self t
  rcases this with ⟨s, hs⟩ | ⟨s, hs⟩ <;> rw [← hs]
  exacts [hp s, hq s]

/-- A class of finite order modulo the fibre that is free is trivial there. -/
theorem eq_one_of_mem_range_free [(Subgroup.zpowers P.fibre).Normal]
    {g : FundamentalGroup X x ⧸ Subgroup.zpowers P.fibre} (hg : g ∈ P.free.range)
    (hfin : IsOfFinOrder g) : g = 1 := by
  obtain ⟨b, rfl⟩ := hg
  obtain ⟨n, hn, hb⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
  rw [← map_pow] at hb
  have hb' : b ^ n = 1 := P.injective_free (hb.trans (map_one _).symm)
  rw [(pow_eq_one_iff_left hn.ne').1 hb', map_one]

end BasePresentation

end Manifold3
