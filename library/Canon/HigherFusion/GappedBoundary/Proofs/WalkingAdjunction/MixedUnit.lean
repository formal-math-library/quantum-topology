import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.MixedFaces
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.InvertibleSimplices

/-!
# Edges and triangles starting with an invertible edge

In a complete Segal space an invertible edge is determined by its source, and a triangle with
invertible first edge by its long edge. So mixed maps with invertible value at an edge out of the
left part are determined by the lift of its source, and at the first edge of a triangle by the two
edges out of the first vertex.

## Main results

* `HigherFusion.rlp_unitEdge`
* `HigherFusion.goodRestricts_unitTriangle`
-/

open Canon Canon.SimplicialSpace
open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open SSet.stdSimplex (face)
open SSet.Subcomplex (range homOfLE)

namespace HigherFusion

variable {C₀ C₁ : SimplicialSpace.{0}} (F : C₀ ⟶ C₁)

/-- The mixed maps with invertible value at an edge. -/
abbrev invertibleAt {K : SSet.{0}} (L : K.Subcomplex) {P : K.Subcomplex}
    (g : SSet.stdSimplex.obj ⦋1⦌ ⟶ K) (hg : range g ≤ P) :
    Set (SSet.π₀ (mixedMaps F L P)) :=
  SSet.mapπ₀ (pullback.snd _ _ ≫ faceValue C₁ g hg) ⁻¹' C₁.invertibleClasses

variable {n : ℕ} {x y z : Fin (n + 1)}

/-- The condition at the first edge: its value is invertible. -/
abbrev unitClasses (Λ : Finset (Fin (n + 1))) (hxy : x < y) :
    Set (SSet.π₀ (mixedMaps F (face Λ) (face {x, y}))) :=
  invertibleAt F (face Λ) (SSet.stdSimplex.map (edgeAt hxy.le)) (range_edgeAt hxy).le

variable {Λ : Finset (Fin (n + 1))}

/-- The lift at a vertex of the left part. -/
noncomputable abbrev sourceValue {P : (Δ[n] : SSet.{0}).Subcomplex} (x : Fin (n + 1))
    (h : range (SSet.stdSimplex.map (cornerVertex x)) ≤ face Λ ⊓ P) :
    mixedMaps F (face Λ) P ⟶ C₀ _⦋0⦌ :=
  pullback.fst _ _ ≫ faceValue C₀ (SSet.stdSimplex.map (cornerVertex x)) h

/-- A vertex of the left part lies in the left part of every subcomplex containing it. -/
theorem vertex_le (hx : x ∈ Λ) {P : (Δ[n] : SSet.{0}).Subcomplex}
    (hP : face {x} ≤ P) : range (SSet.stdSimplex.map (cornerVertex x)) ≤ face Λ ⊓ P :=
  (range_vertexAt x).le.trans
    (le_inf ((SSet.stdSimplex.face_le_face_iff _ _).2 (by simpa using hx)) hP)

/-- At a vertex of the left part mixed maps are lifts. -/
theorem isIso_sourceValue (hx : x ∈ Λ) {P : (Δ[n] : SSet.{0}).Subcomplex} (hP : P = face {x}) :
    IsIso (sourceValue F x (vertex_le hx hP.ge) : mixedMaps F (face Λ) P ⟶ _) := by
  subst hP
  have e : (face Λ ⊓ face {x} : (Δ[n] : SSet.{0}).Subcomplex) = face {x} := by
    rw [inf_eq_right]
    exact (SSet.stdSimplex.face_le_face_iff _ _).2 (by simpa using hx)
  have := mono_stdSimplexMap (cornerVertex x)
  have := isIso_faceValue C₀ (SSet.stdSimplex.map (cornerVertex x))
    ((range_vertexAt x).trans e.symm)
  have key : ∀ (P Q : (Δ[n] : SSet.{0}).Subcomplex) (h : P ≤ Q), P = Q →
      IsIso (mapSpace.precomp (discreteSpaceMap (homOfLE h)) C₁) := by
    rintro P _ h rfl
    exact (show IsIso (mapSpace.precomp (𝟙 (discreteSpace (P : SSet.{0}))) C₁) by
      rw [mapSpace.precomp_id]
      infer_instance)
  have := key _ _ (inf_le_right : face Λ ⊓ face {x} ≤ face {x}) e
  exact inferInstanceAs (IsIso (_ ≫ _))

/-- The value at an edge from the left part with the lift of its source is an isomorphism. -/
theorem isIso_edgeValue (hxy : x < y) (hx : x ∈ Λ) (hy : y ∉ Λ) :
    ∃ hu : range (SSet.stdSimplex.{0}.map (SimplexCategory.δ (1 : Fin 2)) ≫
        SSet.stdSimplex.map (edgeAt hxy.le)) ≤ face Λ ⊓ face {x, y},
      IsIso (mixedValue F (face Λ) (SSet.stdSimplex.map (edgeAt hxy.le))
        (SimplexCategory.δ (1 : Fin 2)) (range_edgeAt hxy).le hu) := by
  have := mono_edgeAt hxy
  have := mono_stdSimplexMap (edgeAt hxy.le)
  have e : range (SSet.stdSimplex.{0}.map (SimplexCategory.δ (1 : Fin 2)) ≫
      SSet.stdSimplex.map (edgeAt hxy.le)) = face Λ ⊓ face {x, y} := by
    rw [stdSimplexMap_comp, (δ_edgeAt hxy.le).1, range_vertexAt,
      SSet.stdSimplex.face_inter_face]
    refine congrArg face (Finset.ext fun w ↦ ?_)
    simp only [Finset.inf_eq_inter, Finset.mem_inter, Finset.mem_singleton, Finset.mem_insert]
    exact ⟨by rintro rfl; exact ⟨hx, Or.inl rfl⟩,
      fun ⟨hw, e⟩ ↦ e.resolve_right fun e ↦ hy (e ▸ hw)⟩
  exact ⟨e.le, isIso_mixedValue _ _ _ _ (range_edgeAt hxy) e⟩

variable (hF₁ : C₁.IsDiscretelyFibrant) (h₁ : C₁.IsCompleteSegalSpace)

include hF₁ h₁

/-- An edge with invertible value is determined by the lift of its source. -/
theorem rlp_unitEdge (hxy : x < y) (hx : x ∈ Λ) (hy : y ∉ Λ)
    {P : (Δ[n] : SSet.{0}).Subcomplex} (hP : P = face {x}) (h : P ≤ face {x, y}) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp
      ((componentsSubcomplex _ (unitClasses F Λ hxy)).ι ≫ mixedRestrict F (face Λ) h) := by
  obtain ⟨hu, _⟩ := isIso_edgeValue F hxy hx hy
  have := isIso_sourceValue F hx hP
  let v := mixedValue F (face Λ) (SSet.stdSimplex.map (edgeAt hxy.le))
    (SimplexCategory.δ (1 : Fin 2)) (range_edgeAt hxy).le hu
  have hinv : (MorphismProperty.monomorphisms SSet.{0}).rlp
      (C₁.invertibleEdges.ι ≫ C₁.face₁ 1) := by
    have := h₁.isKan (op ⦋0⦌)
    have := h₁.isKan (op ⦋1⦌)
    have : Fibration (C₁.face₁ 1) := hF₁.fibration_map (SimplexCategory.δ (1 : Fin 2))
    have : Fibration C₁.invertibleEdges.ι := fibration_componentsSubcomplex_ι _ _
    have : SSet.KanComplex (C₁.invertibleEdges : SSet.{0}) :=
      isFibrant_of_fibration C₁.invertibleEdges.ι
    refine IsWeakEquivalence.rlp_of_fibration
      ((IsWeakEquivalence.comp_iff_right h₁.complete).1 ?_)
    rw [show C₁.toInvertibleEdges ≫ C₁.invertibleEdges.ι ≫ C₁.face₁ 1 = C₁.deg₀ ≫ C₁.face₁ 1 from
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (SSet.Subcomplex.lift_ι _ _))]
    exact σ_δ_one.symm ▸ IsWeakEquivalence.id _
  have sq : IsPullback (v ≫ pullback.snd _ _) (v ≫ pullback.fst _ _) (C₁.face₁ 1)
      (F.app (op ⦋0⦌)) :=
    (IsPullback.of_hasPullback (F.app (op ⦋0⦌))
      (C₁.map (SimplexCategory.δ (1 : Fin 2)).op)).flip.of_iso (asIso v).symm
      (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  let m : (componentsSubcomplex _ (unitClasses F Λ hxy) : SSet.{0}) ⟶
      (C₁.invertibleEdges : SSet.{0}) :=
    componentsRestrict (v ≫ pullback.snd _ _) (T := unitClasses F Λ hxy)
      (S := C₁.invertibleClasses) (fun c hc ↦ by
        rw [Set.mem_preimage, mixedValue_snd]
        exact hc)
  have top : IsPullback m (componentsSubcomplex _ (unitClasses F Λ hxy)).ι
      C₁.invertibleEdges.ι (v ≫ pullback.snd _ _) :=
    isPullback_componentsRestrict _ (by rw [mixedValue_snd])
  have hP' : mixedRestrict F (face Λ) h ≫ sourceValue F x (vertex_le hx hP.ge) =
      v ≫ pullback.fst _ _ := by
    have e : SSet.stdSimplex.{0}.map (SimplexCategory.δ (1 : Fin 2)) ≫
        SSet.stdSimplex.map (edgeAt hxy.le) = SSet.stdSimplex.map (cornerVertex x) :=
      (stdSimplexMap_comp _ _).trans (congrArg _ (δ_edgeAt hxy.le).1)
    refine Eq.trans ?_ (mixedValue_fst _ _ _ _ _ hu).symm
    rw [mixedRestrict_fst_assoc, precomp_faceValue]
    exact congrArg (pullback.fst _ _ ≫ ·) (faceValue_congr C₀ e hu).symm
  refine (MorphismProperty.rlp _).arrow_mk_iso_iff (Arrow.isoMk (f := Arrow.mk
    ((componentsSubcomplex _ (unitClasses F Λ hxy)).ι ≫ mixedRestrict F (face Λ) h))
    (g := Arrow.mk ((componentsSubcomplex _ (unitClasses F Λ hxy)).ι ≫ v ≫ pullback.fst _ _))
    (Iso.refl _) (asIso (sourceValue F x (vertex_le hx hP.ge) : mixedMaps F (face Λ) P ⟶ _)) ?_)
      |>.2 (MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{0}).rlp)
        (top.paste_vert sq) hinv)
  simp only [Arrow.mk_hom, Iso.refl_hom, Category.id_comp, asIso_hom, Category.assoc, hP']

/-- The mixed maps out of a triangle with invertible first edge are those out of its long edge, up
to a weak equivalence. -/
theorem isWeakEquivalence_unitLong (hxy : x < y) (hyz : y < z) (hx : x ∈ Λ) (hy : y ∉ Λ)
    (hz : z ∉ Λ) (hG : (face {x, y} : (Δ[n] : SSet.{0}).Subcomplex) ≤ face {x, y, z})
    (hE : (face {x, z} : (Δ[n] : SSet.{0}).Subcomplex) ≤ face {x, y, z}) :
    IsWeakEquivalence ((componentsSubcomplex _
      (goodClasses F (face Λ) (unitClasses F Λ hxy) hG)).ι ≫
        mixedRestrict F (face Λ) hE) := by
  have hxz := hxy.trans hyz
  let T : (Δ[n] : SSet.{0}).Subcomplex := face {x, y, z}
  obtain ⟨huE, _⟩ := isIso_edgeValue F hxz hx hz
  let vE := mixedValue F (face Λ) (SSet.stdSimplex.map (edgeAt hxz.le))
    (SimplexCategory.δ (1 : Fin 2)) (range_edgeAt hxz).le huE
  let t := triangleAt hxy.le hyz.le
  let u : (⦋0⦌ : SimplexCategory) ⟶ ⦋2⦌ := cornerVertex 0
  have hu' : u ≫ t = cornerVertex x := SimplexCategory.const_comp ⦋0⦌ _ 0
  have hl : range (SSet.stdSimplex.{0}.map u ≫ SSet.stdSimplex.map t) = face Λ ⊓ T := by
    rw [stdSimplexMap_comp, hu', range_vertexAt, SSet.stdSimplex.face_inter_face]
    refine congrArg face (Finset.ext fun w ↦ ?_)
    simp only [Finset.inf_eq_inter, Finset.mem_inter, Finset.mem_singleton, Finset.mem_insert]
    constructor
    · rintro rfl
      exact ⟨hx, Or.inl rfl⟩
    · rintro ⟨hw, e | e | e⟩
      exacts [e, absurd (e ▸ hw) hy, absurd (e ▸ hw) hz]
  have := mono_triangleAt hxy hyz
  have := mono_stdSimplexMap t
  let vT := mixedValue F (face Λ) (SSet.stdSimplex.map t) u (range_triangleAt hxy hyz).le hl.le
  have : IsIso vT := isIso_mixedValue _ _ _ _ (range_triangleAt hxy hyz) hl
  -- the triangles with invertible first edge
  let long := pullback.fst (C₁.face₂ 2) C₁.invertibleEdges.ι ≫ C₁.face₂ 1
  have hlong : (MorphismProperty.monomorphisms SSet.{0}).rlp long := by
    have := h₁.isKan (op ⦋1⦌)
    have := h₁.isKan (op ⦋2⦌)
    have : Fibration C₁.invertibleEdges.ι := fibration_componentsSubcomplex_ι _ _
    have : Fibration (C₁.face₂ 1) := hF₁.fibration_map (SimplexCategory.δ (1 : Fin 3))
    have : Fibration (pullback.fst (C₁.face₂ 2) C₁.invertibleEdges.ι) :=
      fibration_pullback_fst _ _
    have : Fibration long := inferInstanceAs (Fibration (_ ≫ _))
    have : SSet.KanComplex (pullback (C₁.face₂ 2) C₁.invertibleEdges.ι) :=
      isFibrant_of_fibration (pullback.fst (C₁.face₂ 2) C₁.invertibleEdges.ι)
    exact IsWeakEquivalence.rlp_of_fibration (hF₁.isWeakEquivalence_longEdge h₁).1
  have hc₁ : SSet.stdSimplex.{0}.map (SimplexCategory.δ (1 : Fin 3)) ≫ SSet.stdSimplex.map t =
      SSet.stdSimplex.map (edgeAt hxz.le) :=
    (stdSimplexMap_comp _ _).trans (congrArg _ (δ_triangleAt hxy.le hyz.le).2.1)
  have hc₂ : SSet.stdSimplex.{0}.map (SimplexCategory.δ (2 : Fin 3)) ≫ SSet.stdSimplex.map t =
      SSet.stdSimplex.map (edgeAt hxy.le) :=
    (stdSimplexMap_comp _ _).trans (congrArg _ (δ_triangleAt hxy.le hyz.le).1)
  have hv₂ : vT ≫ pullback.snd _ _ ≫ C₁.face₂ 2 =
      mixedRestrict F (face Λ) hG ≫
        pullback.snd _ _ ≫ faceValue C₁ _ (range_edgeAt hxy).le := by
    rw [mixedRestrict_snd_assoc, precomp_faceValue, mixedValue_snd_assoc]
    exact congrArg (pullback.snd _ _ ≫ ·) ((faceValue_map C₁ _ _ (SimplexCategory.δ (2 : Fin 3))
      (hc₂.symm ▸ (range_edgeAt hxy).le.trans hG)).trans
        (faceValue_congr C₁ hc₂ _))
  let p : goodMaps F (face Λ) (unitClasses F Λ hxy) hG ⟶
      pullback (C₁.face₂ 2) C₁.invertibleEdges.ι :=
    pullback.lift ((componentsSubcomplex _ _).ι ≫ vT ≫ pullback.snd _ _)
      (componentsRestrict (mixedRestrict F (face Λ) hG ≫
          pullback.snd _ _ ≫ faceValue C₁ _ (range_edgeAt hxy).le)
        (S := C₁.invertibleClasses)
        (fun c hc ↦ by rw [Set.mem_preimage, SSet.mapπ₀_comp_apply]; exact hc)) (by
      refine Eq.trans ?_ (componentsRestrict_ι _ _).symm
      rw [Category.assoc, Category.assoc, hv₂])
  have hp₁ : p ≫ pullback.fst _ _ = (componentsSubcomplex _ _).ι ≫ vT ≫ pullback.snd _ _ :=
    pullback.lift_fst _ _ _
  have hp₂ : p ≫ pullback.snd _ _ ≫ C₁.invertibleEdges.ι =
      (componentsSubcomplex _ _).ι ≫ vT ≫ pullback.snd _ _ ≫ C₁.face₂ 2 := by
    rw [← pullback.condition, ← Category.assoc, hp₁]
    simp only [Category.assoc]
  have hvE : mixedRestrict F (face Λ) hE ≫ vE ≫
      pullback.fst _ _ = vT ≫ pullback.fst _ _ := by
    have e : SSet.stdSimplex.{0}.map (SimplexCategory.δ (1 : Fin 2)) ≫
        SSet.stdSimplex.map (edgeAt hxz.le) = SSet.stdSimplex.map u ≫ SSet.stdSimplex.map t := by
      rw [stdSimplexMap_comp, stdSimplexMap_comp, (δ_edgeAt hxz.le).1, hu']
    rw [mixedValue_fst, mixedValue_fst, mixedRestrict_fst_assoc, precomp_faceValue]
    exact congrArg (pullback.fst _ _ ≫ ·) (faceValue_congr C₀ e _)
  have hvE' : mixedRestrict F (face Λ) hE ≫ vE ≫
      pullback.snd _ _ = vT ≫ pullback.snd _ _ ≫ C₁.face₂ 1 := by
    rw [mixedValue_snd, mixedValue_snd_assoc, mixedRestrict_snd_assoc, precomp_faceValue]
    exact congrArg (pullback.snd _ _ ≫ ·) ((faceValue_map C₁ _ _ (SimplexCategory.δ (1 : Fin 3))
      (hc₁.symm ▸ (range_edgeAt hxz).le.trans hE)).trans
        (faceValue_congr C₁ hc₁ _)).symm
  have hcl : goodClasses F (face Λ) (unitClasses F Λ hxy) hG =
      SSet.mapπ₀ (vT ≫ pullback.snd _ _ ≫ C₁.face₂ 2) ⁻¹' C₁.invertibleClasses := by
    ext c
    simp only [Set.mem_preimage, hv₂, SSet.mapπ₀_comp_apply]
  have sqT : IsPullback (vT ≫ pullback.snd _ _) (mixedRestrict F (face Λ) hE ≫ vE)
      (C₁.face₂ 1) (pullback.snd _ _) := by
    refine IsPullback.of_bot ?_ ?_ (IsPullback.of_hasPullback (F.app (op ⦋0⦌))
      (C₁.map (SimplexCategory.δ (1 : Fin 2)).op)).flip
    · have e : C₁.face₂ 1 ≫ C₁.map (SimplexCategory.δ (1 : Fin 2)).op = C₁.map u.op := by
        change C₁.map (SimplexCategory.δ (1 : Fin 3)).op ≫
          C₁.map (SimplexCategory.δ (1 : Fin 2)).op = C₁.map u.op
        rw [← C₁.map_comp, ← op_comp]
        refine congrArg (fun f ↦ C₁.map (Quiver.Hom.op f)) ?_
        ext i
        fin_cases i
        rfl
      rw [e, Category.assoc, hvE]
      exact (IsPullback.of_hasPullback (F.app (op ⦋0⦌)) (C₁.map u.op)).flip.of_iso
        (asIso vT).symm (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp)
        (by simp)
    · rw [Category.assoc, Category.assoc, hvE']
  have sqG : IsPullback p (componentsSubcomplex _ _).ι (pullback.fst _ _)
      (vT ≫ pullback.snd _ _) := by
    refine IsPullback.of_right ?_ hp₁ (IsPullback.of_hasPullback (C₁.face₂ 2)
      C₁.invertibleEdges.ι).flip
    have e : p ≫ pullback.snd _ _ =
        componentsRestrict (vT ≫ pullback.snd _ _ ≫ C₁.face₂ 2) hcl.le :=
      (cancel_mono C₁.invertibleEdges.ι).1 ((Category.assoc _ _ _).trans
        (hp₂.trans (componentsRestrict_ι _ _).symm))
    rw [e, Category.assoc]
    exact isPullback_componentsRestrict _ hcl
  have hsq := sqG.paste_vert sqT
  refine (IsWeakEquivalence.comp_iff_left (IsWeakEquivalence.of_isIso vE)).1 ?_
  rw [Category.assoc]
  exact .of_rlp (MorphismProperty.of_isPullback hsq hlong)

/-- In a triangle with invertible first edge, the two edges out of the first vertex determine the
mixed maps. -/
theorem goodRestricts_unitTriangle (hF₀ : C₀.IsDiscretelyFibrant) (hxy : x < y) (hyz : y < z)
    (hx : x ∈ Λ) (hy : y ∉ Λ) (hz : z ∉ Λ) :
    GoodRestricts F (face Λ) (unitClasses F Λ hxy) (face {x, y} ⊔ face {x, z})
      (face {x, y, z}) := by
  have hxz := hxy.trans hyz
  let T : (Δ[n] : SSet.{0}).Subcomplex := face {x, y, z}
  let G : (Δ[n] : SSet.{0}).Subcomplex := face {x, y}
  let E : (Δ[n] : SSet.{0}).Subcomplex := face {x, z}
  have hE : G ⊔ E ≤ T :=
    sup_le ((SSet.stdSimplex.face_le_face_iff _ _).2 (by simp [Finset.subset_iff]))
      ((SSet.stdSimplex.face_le_face_iff _ _).2 (by simp [Finset.subset_iff]))
  refine ⟨le_sup_left, hE, ?_⟩
  let S := unitClasses F Λ hxy
  have hP : (G ⊓ E : (Δ[n] : SSet.{0}).Subcomplex) = face {x} := by
    rw [SSet.stdSimplex.face_inter_face]
    refine congrArg face (Finset.ext fun w ↦ ?_)
    simp only [Finset.inf_eq_inter, Finset.mem_inter, Finset.mem_singleton, Finset.mem_insert]
    exact ⟨fun ⟨h, h'⟩ ↦ h.elim id fun e ↦ h'.resolve_right fun e' ↦ hyz.ne (e ▸ e'),
      fun e ↦ ⟨Or.inl e, Or.inl e⟩⟩
  let q : goodMaps F (face Λ) S (le_sup_left : G ≤ G ⊔ E) ⟶ mixedMaps F (face Λ) E :=
    (componentsSubcomplex _ _).ι ≫ mixedRestrict F (face Λ) (le_sup_right : E ≤ G ⊔ E)
  have hq : IsWeakEquivalence q := by
    let w : goodMaps F (face Λ) S (le_sup_left : G ≤ G ⊔ E) ⟶
        (componentsSubcomplex _ S : SSet.{0}) :=
      componentsRestrict (mixedRestrict F (face Λ) (le_sup_left : G ≤ G ⊔ E)) (subset_refl _)
    exact .of_rlp (MorphismProperty.of_isPullback
      (P := (MorphismProperty.monomorphisms SSet.{0}).rlp)
      ((isPullback_componentsRestrict _ (T := goodClasses F (face Λ) S le_sup_left) rfl).paste_vert
        (isPullback_mixedRestrict F (face Λ) G E))
      (rlp_unitEdge F hF₁ h₁ hxy hx hy hP inf_le_left))
  have := fibration_goodRestrict (F := F) (L := face Λ) (S := S) hF₀ hF₁
    (le_sup_left : G ≤ G ⊔ E) hE
  have := kanComplex_goodMaps (F := F) (L := face Λ) (S := S) hF₀ hF₁
    (le_sup_left : G ≤ G ⊔ E)
  refine IsWeakEquivalence.rlp_of_fibration ((IsWeakEquivalence.comp_iff_left hq).1 ?_)
  have hcomp : goodRestrict F (face Λ) S (le_sup_left : G ≤ G ⊔ E) hE ≫ q =
      (componentsSubcomplex _ _).ι ≫ mixedRestrict F (face Λ) ((le_sup_right).trans hE) := by
    simp only [q, goodRestrict_ι_assoc, mixedRestrict_comp]
  rw [hcomp]
  exact isWeakEquivalence_unitLong F hF₁ h₁ hxy hyz hx hy hz (le_sup_left.trans hE)
    (le_sup_right.trans hE)

end HigherFusion
