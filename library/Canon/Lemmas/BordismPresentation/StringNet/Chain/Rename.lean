import Canon.Lemmas.BordismPresentation.StringNet.Chain.Layout
import Canon.Lemmas.BordismPresentation.StringNet.Moves.Refine
import Canon.Lemmas.CombinatorialMap.Renaming

/-!
# Layouts and decompositions under other names

A layout of a combinatorial map is one of every map that is the same up to the names of its darts
and cells, and so is a decomposition of the surface.

## Main results

* `BordismPresentation.StringNets.Layout.exists_rename`: the layout with other names.
* `BordismPresentation.StringNets.exists_decomposition_of_isRenaming`: the decomposition with other
  names.
-/

namespace BordismPresentation.StringNets

open Set Function BordismPresentation.StringNet
open scoped Manifold

universe s t t'

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {D V E F : Type t} {D' V' E' F' : Type t'} [Finite D] [Finite D'] {M : CombinatorialMapB D V E F}
  {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {q : ℕ}

/-- A layout with other names for the darts and cells. -/
theorem Layout.exists_rename (L : Layout σ M q) (h : M.IsRenaming M' ι) :
    ∃ L' : Layout σ M' q, ∀ x t, L'.path x t = L.path (ι x) t := by
  let φ : F' → F := fun f => M.face (ι (surjInv M'.face_surjective f))
  have hφ : ∀ x, φ (M'.face x) = M.face (ι x) := fun x =>
    (h.face_eq_iff _ x).1 (surjInv_eq M'.face_surjective _)
  have hφi : ∀ f f', φ f = φ f' → f = f' := fun f f' e => by
    obtain ⟨x, rfl⟩ := M'.face_surjective f
    obtain ⟨y, rfl⟩ := M'.face_surjective f'
    rw [hφ, hφ] at e
    exact (h.face_eq_iff x y).2 e
  have hmem : ∀ f x, M'.face x = f ↔ M.face (ι x) = φ f := fun f x =>
    ⟨fun e => e ▸ (hφ x).symm, fun e => hφi _ _ ((hφ x).trans e)⟩
  let e : D' × Fin q → D × Fin q := Prod.map ι id
  have he : Bijective e := h.bijective.prodMap bijective_id
  have hpart : ∀ a, e (nextPart (nextDart M') a) = nextPart (nextDart M) (e a) := fun a => by
    have h1 : ι (nextDart M' a.1) = nextDart M (ι a.1) := h.faceStep_apply a.1
    simp only [nextPart, e, Prod.map_fst, Prod.map_snd, id_eq]
    split_ifs
    exacts [rfl, Prod.ext h1 rfl]
  have hparts : ∀ f a, a ∈ faceParts M' q f ↔ e a ∈ faceParts M q (φ f) := fun f a => by
    rw [mem_faceParts, mem_faceParts]
    exact hmem f a.1
  have hsurj : ∀ f b, b ∈ faceParts M q (φ f) → ∃ a ∈ faceParts M' q f, e a = b := fun f b hb => by
    obtain ⟨a, rfl⟩ := he.surjective b
    exact ⟨a, (hparts f a).2 hb, rfl⟩
  let pos : D' × Fin q → ℂ := L.pos ∘ e
  have hheight : ∀ a z, sideHeight (nextPart (nextDart M')) pos a z =
      sideHeight (nextPart (nextDart M)) L.pos (e a) z := fun a z => by
    simp only [sideHeight, pos, comp_apply, hpart]
  have hcurve : ∀ x t, sideCurve M' pos x t = sideCurve M L.pos (ι x) t := fun x t => by
    simp only [sideCurve, sidePoint, pos, comp_apply, hpart]
    rfl
  have hpoly : ∀ f, facePolygon M' pos f = facePolygon M L.pos (φ f) := fun f => by
    ext z
    refine ⟨fun hz b hb => ?_, fun hz a ha => (hheight a z).symm ▸ hz _ ((hparts f a).1 ha)⟩
    obtain ⟨a, ha, rfl⟩ := hsurj f b hb
    exact hheight a z ▸ hz a ha
  have hopen : ∀ f, openFacePolygon M' pos f = openFacePolygon M L.pos (φ f) := fun f => by
    ext z
    refine ⟨fun hz b hb => ?_, fun hz a ha => (hheight a z).symm ▸ hz _ ((hparts f a).1 ha)⟩
    obtain ⟨a, ha, rfl⟩ := hsurj f b hb
    exact hheight a z ▸ hz a ha
  have hpath : ∀ x t, L.chart (φ (M'.face x)) (sideCurve M' pos x t) = L.path (ι x) t :=
    fun x t => by rw [hφ, hcurve, Layout.path]
  refine ⟨{
    chart := fun f => L.chart (φ f)
    pos := pos
    parts_pos := L.parts_pos
    isPolygon := fun f => ?_
    isPLMap := fun f => hpoly f ▸ L.isPLMap (φ f)
    positive := fun f z hz => L.positive _ z (hopen f ▸ hz)
    seam := fun x t ht => ?_
    vert_eq := fun x y hxy => ?_
    eq_of_open := fun f f' z hz z' hz' hzz => ?_
    eq_of_side := fun x f' t ht z' hz' hzz => ?_
    cover := fun x => ?_ }, hpath⟩
  · have hP := L.isPolygon (φ f)
    refine ⟨Set.toFinite _, ?_, mapsTo_nextPart M' q f, (injective_nextPart M' q).injOn,
      fun a ha b hb hab => he.injective (hP.injOn ((hparts f a).1 ha) ((hparts f b).1 hb) hab),
      fun a ha b hb => ?_, fun a ha => ?_⟩
    · obtain ⟨b, hb⟩ := hP.nonempty
      obtain ⟨a, ha, -⟩ := hsurj f b hb
      exact ⟨a, ha⟩
    · rw [hheight]
      exact hP.weak _ ((hparts f a).1 ha) _ ((hparts f b).1 hb)
    · obtain ⟨c, hc, hlt⟩ := hP.strict _ ((hparts f a).1 ha)
      obtain ⟨b, hb, rfl⟩ := hsurj f c hc
      exact ⟨b, hb, by rw [hheight]; exact hlt⟩
  · rw [hpath, hpath, h.flip_apply, L.path_flip _ ht]
  · rw [hpath, hpath] at hxy
    exact (h.vert_eq_iff x y).2 (L.vert_eq _ _ hxy)
  · obtain ⟨h1, h2⟩ := L.eq_of_open _ _ z (hopen f ▸ hz) z' (hpoly f' ▸ hz') hzz
    exact ⟨hφi _ _ h1, h2⟩
  · rw [hpath] at hzz
    rcases L.eq_of_side (ι x) (φ f') t ht z' (hpoly f' ▸ hz') hzz with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨((hmem f' x).2 h1.symm).symm, by rw [hcurve, h2]⟩
    · rw [← h.flip_apply] at h1 h2
      exact .inr ⟨((hmem f' _).2 h1.symm).symm, by rw [hcurve, h2]⟩
  · obtain ⟨f, z, hz, rfl⟩ := L.cover x
    obtain ⟨y, rfl⟩ := M.face_surjective f
    obtain ⟨x, rfl⟩ := h.bijective.surjective y
    rw [← hφ] at hz ⊢
    exact ⟨M'.face x, z, (hpoly _).symm ▸ hz, rfl⟩

/-- **A decomposition with other names** for the darts and cells. -/
theorem exists_decomposition_of_isRenaming [T2Space S] {base : {b : F → D // ∀ f, M.face (b f) = f}}
    (Δ : CellDecomposition σ M base) (h : M.IsRenaming M' ι)
    (base' : {b : F' → D' // ∀ f, M'.face (b f) = f}) : ∃ Δ' : CellDecomposition σ M' base',
      (∀ x, ∀ t ∈ Icc (0 : ℝ) 1, Δ'.arc x t = Δ.arc (ι x) t) ∧
      (∀ x, Δ'.point (M'.vert x) = Δ.point (M.vert (ι x))) ∧
      ∀ x, Δ'.cell (M'.face x) '' openUnitSquare = Δ.cell (M.face (ι x)) '' openUnitSquare := by
  obtain ⟨L, hL⟩ := exists_layout_of_decomposition Δ
  obtain ⟨L', hL'⟩ := L.exists_rename h
  obtain ⟨Δ', hΔ'⟩ := L'.exists_decomposition base'
  have harc : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, Δ'.arc x t = Δ.arc (ι x) t := fun x t ht => by
    rw [hΔ' x t ht, hL', hL _ t ht]
  have hpt : ∀ x, Δ'.point (M'.vert x) = Δ.point (M.vert (ι x)) := fun x => by
    rw [← Δ'.arc_zero, ← Δ.arc_zero, harc x 0 (left_mem_Icc.2 zero_le_one)]
  have hsk : Δ'.skeleton = Δ.skeleton := by
    refine congrArg₂ (· ∪ ·) ?_ ?_
    · rw [← M'.vert_surjective.range_comp, ← M.vert_surjective.range_comp,
        ← h.bijective.surjective.range_comp]
      exact congrArg range (funext hpt)
    · rw [← h.bijective.surjective.iUnion_comp]
      exact iUnion_congr fun x => image_congr (harc x)
  refine ⟨Δ', harc, hpt, fun x => subset_antisymm ?_ ?_⟩
  · exact cell_image_subset hsk.ge (φ := id) rfl strictMonoOn_id continuousOn_id (mapsTo_id _)
      fun t ht => (harc x t ht).symm
  · exact cell_image_subset hsk.le (φ := id) rfl strictMonoOn_id continuousOn_id (mapsTo_id _)
      fun t ht => harc x t ht

end BordismPresentation.StringNets
