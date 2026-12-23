/-
Digging along bottom-top tangles with both faces parametrised by their evident maps.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.TangleUnique
import Canon.Lemmas.FiniteTypeFoundations.Examples.TopReparametrisation
import Canon.Lemmas.FiniteTypeFoundations.Topology.AttachHandles

/-!
# Evident digging

A cobordism is dug evidently from a tangle when it is the exterior of the tangle with both dug
faces parametrised by their evident maps: the square by itself and a handle by the side of its
tube.  Every tangle digs evidently to some cobordism and every cobordism is so dug from some
tangle.  With the top parametrised after an exchange of meridians and parallels the tangle
presents it.

## Main definitions and results

* `FiniteTypeFoundations.BottomTopTangle.IsEvidentDig`.
* `FiniteTypeFoundations.BottomTopTangle.exists_isEvidentDig`,
  `FiniteTypeFoundations.Cobordism.exists_isEvidentDig`.
* `FiniteTypeFoundations.BottomTopTangle.IsEvidentDig.presents_reparametrise`.
-/

open Set Topology
open scoped unitInterval

noncomputable section

namespace FiniteTypeFoundations

variable {g f : ℕ}

namespace BottomTopTangle

/-- The map `j` shows `M` as the exterior of `T` with both faces parametrised by their evident
maps, the top handles running against the components. -/
structure IsEvidentDig (T : BottomTopTangle g f) (M : Cobordism g f)
    (j : C(M.carrier, T.carrier)) : Prop where
  /-- The exterior is embedded. -/
  isEmbedding : IsEmbedding j
  /-- Its image is the exterior. -/
  range_eq : range j = T.exterior
  /-- The vertical faces correspond. -/
  side_eq : ∀ p, j (M.side p) = T.side p
  /-- The flat part of the top goes to the top face. -/
  top_flat : ∀ x ∈ flatPart g, j (M.top x) = T.param (faceUnder true x)
  /-- A top handle goes to the side of the tube of its component, backwards. -/
  top_tube : ∀ k t ζ, j (M.top (handleTube g (k, t, ζ))) = T.tube (.inl k) (sideParam (σ t) ζ)
  /-- The flat part of the bottom goes to the bottom face. -/
  bottom_flat : ∀ x ∈ flatPart f, j (M.bottom x) = T.param (faceUnder false x)
  /-- A bottom handle goes to the side of the tube of its component. -/
  bottom_tube : ∀ k t ζ, j (M.bottom (handleTube f (k, t, ζ))) = T.tube (.inr k) (sideParam t ζ)

variable {T : BottomTopTangle g f} {M : Cobordism g f} {j : C(M.carrier, T.carrier)}

/-- The evident maps of the dug faces are read by the embedding. -/
theorem IsEvidentDig.top_eq (h : T.IsEvidentDig M j) {D : C(standardSurface g, T.exterior)}
    (hf : ∀ x ∈ flatPart g, (D x : T.carrier) = T.param (faceUnder true x))
    (ht : ∀ k t ζ, (D (handleTube g (k, t, ζ)) : T.carrier) = T.tube (.inl k) (sideParam (σ t) ζ))
    (x : standardSurface g) : j (M.top x) = D x := by
  rcases (range_handleTube_union_flatPart g).symm.subset (mem_univ x) with ⟨⟨k, t, ζ⟩, rfl⟩ | hx
  · rw [h.top_tube, ht]
  · rw [h.top_flat x hx, hf x hx]

/-- The evident maps of the dug faces are read by the embedding. -/
theorem IsEvidentDig.bottom_eq (h : T.IsEvidentDig M j) {D : C(standardSurface f, T.exterior)}
    (hf : ∀ x ∈ flatPart f, (D x : T.carrier) = T.param (faceUnder false x))
    (ht : ∀ k t ζ, (D (handleTube f (k, t, ζ)) : T.carrier) = T.tube (.inr k) (sideParam t ζ))
    (x : standardSurface f) : j (M.bottom x) = D x := by
  rcases (range_handleTube_union_flatPart f).symm.subset (mem_univ x) with ⟨⟨k, t, ζ⟩, rfl⟩ | hx
  · rw [h.bottom_tube, ht]
  · rw [h.bottom_flat x hx, hf x hx]

/-- **Every tangle digs evidently to a cobordism.** -/
theorem exists_isEvidentDig (T : BottomTopTangle g f) :
    ∃ (M : Cobordism g f) (j : C(M.carrier, T.carrier)), T.IsEvidentDig M j := by
  obtain ⟨M, j, hj, hr, hs, hjf, hjt, hjT, -⟩ := T.exists_presents
  obtain ⟨D, hDi, hDf, hDt, -, hDR⟩ := T.isFaceArcs_top.exists_map T
  obtain ⟨a, ha⟩ := T.exists_topHomeomorph hj hjT
  have : CompactSpace (standardSurface g) :=
    isCompact_iff_compactSpace.1 (isCompact_standardSurface g)
  have := T.isTopologicalManifold.t2Space
  let b : standardSurface g ≃ₜ T.dugFace true :=
    ((continuous_subtype_val.comp D.continuous).isClosedEmbedding
      (Subtype.val_injective.comp hDi)).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hDR)
  have hk : ∀ x, j (M.top (a.symm (b x))) = D x := fun x => by
    rw [← ha, a.apply_symm_apply]
    rfl
  have hrim : ∀ x : standardSurface g, max |(x : Space) 0| |(x : Space) 1| = 1 →
      b.trans a.symm x = x := fun x hx => by
    have hx2 := apply_two_eq_zero_of_rim x.2 hx
    let y : sideFaces := ⟨!₂[(x : Space) 0, (x : Space) 1, 1], hx, abs_one.le⟩
    refine M.isEmbedding_param.injective.comp modelTop_injective (hj.injective ?_)
    show j (M.top _) = j (M.top x)
    rw [Homeomorph.trans_apply, hk, hDf x hx2,
      show M.top x = M.side y from
        congrArg M.param (modelTop_eq_modelSide_iff.2 ⟨rfl, rfl, rfl⟩), hs]
    refine congrArg T.param (Subtype.ext ?_)
    rw [coe_faceUnder]
    rfl
  refine ⟨M.reparametrise (b.trans a.symm) hrim, j, ⟨hj, hr, fun p => ?_, fun x hx => ?_,
    fun k t ζ => ?_, fun x hx => ?_, fun k t ζ => ?_⟩⟩
  · rw [M.reparametrise_side]; exact hs p
  · rw [M.reparametrise_top, Homeomorph.trans_apply]; exact (hk x).trans (hDf x hx)
  · rw [M.reparametrise_top, Homeomorph.trans_apply]; exact (hk _).trans (hDt k t ζ)
  · rw [M.reparametrise_bottom]; exact (bottom_eq_of_presents hjf hjt x).2 hx
  · rw [M.reparametrise_bottom]; exact (bottom_eq_of_presents hjf hjt _).1 (k, t, ζ) rfl

/-- **Presentation.** With the top parametrised after a homeomorphism exchanging the based loops,
what is dug evidently is presented. -/
theorem IsEvidentDig.presents_reparametrise (h : T.IsEvidentDig M j)
    {H : standardSurface g ≃ₜ standardSurface g}
    (hH : ∀ x : standardSurface g, max |(x : Space) 0| |(x : Space) 1| = 1 → H x = x)
    (hHbase : H (surfaceBasepoint g) = surfaceBasepoint g)
    (hloops : ∀ i : Fin g,
        (∀ P : Path (surfaceBasepoint g) (surfaceBasepoint g),
          (∀ s, P s = H (alphaLoop i s)) → P.Homotopic
            (((footApproach i false).trans (handleParallel i).symm).trans
              (footApproach i true).symm)) ∧
        (∀ P : Path (surfaceBasepoint g) (surfaceBasepoint g),
          (∀ s, P s = H (betaLoop i s)) → P.Homotopic
            (((footApproach i true).trans (footCircleRight i)).trans
              (footApproach i true).symm))) :
    T.Presents (M.reparametrise H hH) := by
  refine T.presents_of_faceMaps (M.reparametrise H hH) j h.isEmbedding h.range_eq (fun p => ?_)
    hHbase hloops (fun x hx => ?_) (fun k t ζ => ?_) (fun x hx => ?_) fun k t ζ => ?_
  · rw [M.reparametrise_side]; exact h.side_eq p
  · rw [M.reparametrise_top, H.apply_symm_apply]; exact h.top_flat x hx
  · rw [M.reparametrise_top, H.apply_symm_apply]; exact h.top_tube k t ζ
  · rw [M.reparametrise_bottom]; exact h.bottom_flat x hx
  · rw [M.reparametrise_bottom]; exact h.bottom_tube k t ζ

end BottomTopTangle

/-- **Every cobordism is dug evidently from a tangle.** -/
theorem Cobordism.exists_isEvidentDig (M : Cobordism g f) :
    ∃ (T : BottomTopTangle g f) (j : C(M.carrier, T.carrier)), T.IsEvidentDig M j := by
  let H := Homeomorph.refl (standardSurface g)
  obtain ⟨X, _, j, τ, hX, _, hn, ho, h⟩ := M.exists_isAttached H
  have := hX.t2Space
  obtain ⟨m, hmi, hmr, hend, hms, hflatT, hflatB⟩ := h.exists_param fun _ _ _ => rfl
  have hm : IsEmbedding m := (m.continuous.isClosedEmbedding hmi).isEmbedding
  obtain ⟨o, hop⟩ := exists_preservesBoundaryOrientation hX hm hmr ho
  let T : BottomTopTangle g f :=
    { carrier := X
      isTopologicalManifold := hX
      compactSpace := inferInstance
      connectedSpace := hn
      orientation := o
      param := m
      isEmbedding_param := hm
      range_param := hmr
      preservesBoundaryOrientation := hop
      tube := τ
      isEmbedding_tube := h.isEmbedding_tube
      tube_zero := fun a w => hend a false w
      tube_one := fun a w => hend a true w
      tube_notMem := fun a t w h0 h1 h' => ((h.tube_mem_boundary_iff a _).1 h').elim h0 h1 }
  exact ⟨T, j, h.isEmbedding, h.range_eq, fun p => (hms p).symm, fun x hx => (hflatT x hx).symm,
    fun k t ζ => (h.tube_top k t ζ).symm, fun x hx => (hflatB x hx).symm,
    fun k t ζ => (h.tube_bottom k t ζ).symm⟩

end FiniteTypeFoundations

end
