import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.MixedFaces
import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.UniversalTriangle

/-!
# Edges and triangles ending in a universal arrow

An edge from the left part out of it has as value an arrow out of the image of the left adjoint.
When that of the last edge of a triangle is universal, the mixed maps are determined by the two
edges into the last vertex; an edge with universal value is determined by its target.

## Main results

* `HigherFusion.goodRestricts_counitEdge`
* `HigherFusion.goodRestricts_counitTriangle`
-/

open Canon Canon.SimplicialSpace
open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open SSet.stdSimplex (face)
open SSet.Subcomplex (range homOfLE)

namespace HigherFusion

variable {C₀ C₁ : SimplicialSpace.{0}} (A : SegalAdjunction C₀ C₁) {K : SSet.{0}}
  (L : K.Subcomplex)

/-- The arrow out of the image of the left adjoint at an edge with source in the left part. -/
noncomputable abbrev arrowValue {P : K.Subcomplex} (g : SSet.stdSimplex.obj ⦋1⦌ ⟶ K)
    (hg : range g ≤ P)
    (hu : range (SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ g) ≤ L ⊓ P) :
    mixedMaps A.left L P ⟶ A.arrows :=
  mixedValue A.left L g (SimplexCategory.δ (1 : Fin 2)) hg hu

/-- The mixed maps with universal value at an edge. -/
abbrev universalAt {P : K.Subcomplex} (g : SSet.stdSimplex.obj ⦋1⦌ ⟶ K) (hg : range g ≤ P)
    (hu : range (SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ g) ≤ L ⊓ P) :
    Set (SSet.π₀ (mixedMaps A.left L P)) :=
  SSet.mapπ₀ (arrowValue A L g hg hu) ⁻¹' A.universalClasses

/-- An edge spanning the face on its ends, with the first in the left part. -/
theorem source_le {n : ℕ} {Λ : Finset (Fin (n + 1))} {a b : Fin (n + 1)} (h : a ≤ b)
    (ha : a ∈ Λ) :
    range (SSet.stdSimplex.{0}.map (SimplexCategory.δ (1 : Fin 2)) ≫
        SSet.stdSimplex.map (edgeAt h)) ≤ face Λ ⊓ face {a, b} := by
  rw [stdSimplexMap_comp, (δ_edgeAt h).1, range_vertexAt, SSet.stdSimplex.face_inter_face,
    SSet.stdSimplex.face_le_face_iff]
  simp [ha]

variable {n : ℕ} {Λ : Finset (Fin (n + 1))} {x y z : Fin (n + 1)}

/-- The condition at the last edge: its value is universal. -/
abbrev counitClasses (hyz : y < z) (hy : y ∈ Λ) :
    Set (SSet.π₀ (mixedMaps A.left (face Λ) (face {y, z}))) :=
  universalAt A (face Λ) (SSet.stdSimplex.map (edgeAt hyz.le)) (range_edgeAt hyz).le
    (source_le hyz.le hy)

/-- The value at an edge between the left part and a vertex outside is an isomorphism. -/
theorem isIso_arrowValue (hyz : y < z) (hy : y ∈ Λ) (hz : z ∉ Λ) :
    IsIso (arrowValue A (face Λ) (SSet.stdSimplex.map (edgeAt hyz.le)) (range_edgeAt hyz).le
      (source_le hyz.le hy)) := by
  have := mono_edgeAt hyz
  have := mono_stdSimplexMap (edgeAt hyz.le)
  refine isIso_mixedValue _ _ _ _ (range_edgeAt hyz) ?_
  rw [stdSimplexMap_comp, (δ_edgeAt hyz.le).1, range_vertexAt, SSet.stdSimplex.face_inter_face]
  refine congrArg face (Finset.ext fun w ↦ ?_)
  simp only [Finset.inf_eq_inter, Finset.mem_inter, Finset.mem_singleton, Finset.mem_insert]
  exact ⟨by rintro rfl; exact ⟨hy, Or.inl rfl⟩,
    fun ⟨hw, e⟩ ↦ e.resolve_right fun e ↦ hz (e ▸ hw)⟩

/-- The value at a vertex outside the left part. -/
noncomputable abbrev pointValue (Λ : Finset (Fin (n + 1))) {P : (Δ[n] : SSet.{0}).Subcomplex}
    (z : Fin (n + 1)) (h : range (SSet.stdSimplex.map (cornerVertex z)) ≤ P) :
    mixedMaps A.left (face Λ) P ⟶ C₁ _⦋0⦌ :=
  pullback.snd _ _ ≫ faceValue C₁ (SSet.stdSimplex.map (cornerVertex z)) h

/-- At a vertex outside the left part it is an isomorphism. -/
theorem isIso_pointValue (hz : z ∉ Λ) {P : (Δ[n] : SSet.{0}).Subcomplex} (hP : P = face {z}) :
    IsIso (pointValue A Λ (P := P) z (hP ▸ (range_vertexAt z).le)) := by
  subst hP
  have := mono_stdSimplexMap (cornerVertex z)
  have := isIso_faceValue C₁ (SSet.stdSimplex.map (cornerVertex z)) (range_vertexAt z)
  have he : Λ ⊓ {z} = ∅ := Finset.eq_empty_of_forall_notMem fun w hw ↦ by
    simp only [Finset.inf_eq_inter, Finset.mem_inter, Finset.mem_singleton] at hw
    exact hz (hw.2 ▸ hw.1)
  have := isIso_mixedMaps_snd A.left (face Λ) (A := face {z})
    (by rw [SSet.stdSimplex.face_inter_face, he, SSet.stdSimplex.face_empty])
  exact inferInstanceAs (IsIso (_ ≫ _))

/-- The target of the arrow at an edge is the value at its end. -/
theorem arrowValue_target {P Q : (Δ[n] : SSet.{0}).Subcomplex} (hyz : y ≤ z)
    (hg : range (SSet.stdSimplex.map (edgeAt hyz)) ≤ P)
    (hu : range (SSet.stdSimplex.{0}.map (SimplexCategory.δ (1 : Fin 2)) ≫
      SSet.stdSimplex.map (edgeAt hyz)) ≤ face Λ ⊓ P)
    (hz : range (SSet.stdSimplex.map (cornerVertex z)) ≤ Q) (h : Q ≤ P) :
    arrowValue A (face Λ) (SSet.stdSimplex.map (edgeAt hyz)) hg hu ≫ A.arrowTarget =
      mixedRestrict A.left (face Λ) h ≫ pointValue A Λ z hz := by
  have e : SSet.stdSimplex.{0}.map (SimplexCategory.δ (0 : Fin 2)) ≫
      SSet.stdSimplex.map (edgeAt hyz) = SSet.stdSimplex.map (cornerVertex z) :=
    (stdSimplexMap_comp _ _).trans (congrArg _ (δ_edgeAt hyz).2)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ C₁.face₁ 0)
    (mixedValue_snd _ _ _ _ hg hu)).trans ((Category.assoc _ _ _).trans ?_))
  rw [mixedRestrict_snd_assoc, precomp_faceValue]
  refine congrArg (pullback.snd _ _ ≫ ·) ?_
  exact (faceValue_map C₁ _ hg (SimplexCategory.δ (0 : Fin 2))
    (e.symm ▸ hz.trans h)).trans (faceValue_congr C₁ e _)

variable (h₀ : C₀.IsCompleteSegalSpace) (h₁ : C₁.IsCompleteSegalSpace)
  (hF₀ : C₀.IsDiscretelyFibrant) (hF₁ : C₁.IsDiscretelyFibrant)

include h₀ h₁ hF₀ hF₁

/-- An edge with universal value is determined by its end. -/
theorem goodRestricts_counitEdge (hyz : y < z) (hy : y ∈ Λ) (hz : z ∉ Λ) :
    ∃ h : face {z} ≤ face {y, z}, (MorphismProperty.monomorphisms SSet.{0}).rlp
      ((componentsSubcomplex _ (counitClasses A hyz hy)).ι ≫
        mixedRestrict A.left (face Λ) h) := by
  have h : (face {z} : (Δ[n] : SSet.{0}).Subcomplex) ≤ face {y, z} :=
    (SSet.stdSimplex.face_le_face_iff _ _).2 (by simp)
  refine ⟨h, ?_⟩
  have := isIso_arrowValue A hyz hy hz
  have := isIso_pointValue A hz (P := face {z}) rfl
  let m : (componentsSubcomplex _ (counitClasses A hyz hy) : SSet.{0}) ⟶ A.universalArrows :=
    componentsRestrict _ (subset_refl _)
  have : IsIso m :=
    (isPullback_componentsRestrict (arrowValue A (face Λ) _ _ _) rfl).isIso_fst_of_isIso
  refine (MorphismProperty.rlp _).arrow_mk_iso_iff (Arrow.isoMk (f := Arrow.mk
    ((componentsSubcomplex _ (counitClasses A hyz hy)).ι ≫ mixedRestrict A.left (face Λ) h))
    (g := Arrow.mk A.universalTarget) (asIso m)
    (asIso (pointValue A Λ z (range_vertexAt z).le)) ?_) |>.2
      (A.rlp_universalTarget h₀ h₁ hF₀ hF₁)
  simp only [Arrow.mk_hom, asIso_hom, SegalAdjunction.universalTarget, m]
  rw [componentsRestrict_ι_assoc, arrowValue_target A hyz.le _ _ (range_vertexAt z).le h,
    Category.assoc]

/-- In a triangle whose last edge has universal value, the two edges into the last vertex
determine the mixed maps. -/
theorem goodRestricts_counitTriangle (hxy : x < y) (hyz : y < z) (hx : x ∈ Λ) (hy : y ∈ Λ)
    (hz : z ∉ Λ) :
    GoodRestricts A.left (face Λ) (counitClasses A hyz hy) (face {x, z} ⊔ face {y, z})
      (face {x, y, z}) := by
  have hxz := hxy.trans hyz
  let T : (Δ[n] : SSet.{0}).Subcomplex := face {x, y, z}
  let E₁ : (Δ[n] : SSet.{0}).Subcomplex := face {x, z}
  let E₀ : (Δ[n] : SSet.{0}).Subcomplex := face {y, z}
  have hE : E₁ ⊔ E₀ ≤ T :=
    sup_le ((SSet.stdSimplex.face_le_face_iff _ _).2 (by simp [Finset.subset_iff]))
      ((SSet.stdSimplex.face_le_face_iff _ _).2 (by simp [Finset.subset_iff]))
  refine ⟨le_sup_right, hE, ?_⟩
  have hi₁ : IsIso (arrowValue A (face Λ) _ (range_edgeAt hxz).le (source_le hxz.le hx)) :=
    isIso_arrowValue A hxz hx hz
  have hi₀ : IsIso (arrowValue A (face Λ) _ (range_edgeAt hyz).le (source_le hyz.le hy)) :=
    isIso_arrowValue A hyz hy hz
  have hP : (E₁ ⊓ E₀ : (Δ[n] : SSet.{0}).Subcomplex) = face {z} := by
    rw [SSet.stdSimplex.face_inter_face]
    refine congrArg face (Finset.ext fun w ↦ ?_)
    simp only [Finset.inf_eq_inter, Finset.mem_inter, Finset.mem_singleton, Finset.mem_insert]
    exact ⟨fun ⟨h, h'⟩ ↦ h.elim (fun e ↦ h'.resolve_left fun e' ↦ hxy.ne (e ▸ e')) id,
      fun e ↦ ⟨Or.inr e, Or.inr e⟩⟩
  have hzP : range (SSet.stdSimplex.map (cornerVertex z)) ≤ E₁ ⊓ E₀ := hP ▸ (range_vertexAt z).le
  have := isIso_pointValue A hz hP
  let v₁ := arrowValue A (face Λ) _ (range_edgeAt hxz).le (source_le hxz.le hx)
  let v₀ := arrowValue A (face Λ) _ (range_edgeAt hyz).le (source_le hyz.le hy)
  have pA : IsPullback (mixedRestrict A.left (face Λ) (le_sup_left : E₁ ≤ E₁ ⊔ E₀) ≫ v₁)
      (mixedRestrict A.left (face Λ) (le_sup_right : E₀ ≤ E₁ ⊔ E₀) ≫ v₀)
      A.arrowTarget A.arrowTarget :=
    (isPullback_mixedRestrict A.left (face Λ) E₁ E₀).of_iso (Iso.refl _) (asIso v₁) (asIso v₀)
      (asIso (pointValue A Λ z hzP)) (Category.id_comp _).symm (Category.id_comp _).symm
      (arrowValue_target A hxz.le _ _ hzP inf_le_left).symm
      (arrowValue_target A hyz.le _ _ hzP inf_le_right).symm
  let t := triangleAt hxy.le hyz.le
  have hedge : SSet.stdSimplex.{0}.map (SimplexCategory.δ (2 : Fin 3)) ≫ SSet.stdSimplex.map t =
      SSet.stdSimplex.map (edgeAt hxy.le) :=
    (stdSimplexMap_comp _ _).trans (congrArg _ (δ_triangleAt hxy.le hyz.le).1)
  have hl : range (SSet.stdSimplex.{0}.map (SimplexCategory.δ (2 : Fin 3)) ≫
      SSet.stdSimplex.map t) = face Λ ⊓ T := by
    rw [hedge, range_edgeAt hxy, SSet.stdSimplex.face_inter_face]
    refine congrArg face (Finset.ext fun w ↦ ?_)
    simp only [Finset.inf_eq_inter, Finset.mem_inter, Finset.mem_singleton, Finset.mem_insert]
    constructor
    · rintro (rfl | rfl)
      exacts [⟨hx, Or.inl rfl⟩, ⟨hy, Or.inr (Or.inl rfl)⟩]
    · rintro ⟨hw, e | e | e⟩
      exacts [Or.inl e, Or.inr e, absurd (e ▸ hw) hz]
  have : Mono t := mono_triangleAt hxy hyz
  have := mono_stdSimplexMap t
  let vT : mixedMaps A.left (face Λ) T ⟶ A.triangleArrows :=
    mixedValue A.left (face Λ) _ (SimplexCategory.δ (2 : Fin 3))
      (range_triangleAt hxy hyz).le hl.le
  have : Mono (SimplexCategory.δ (2 : Fin 3)) := inferInstance
  have : IsIso vT := isIso_mixedValue _ _ _ _ (range_triangleAt hxy hyz) hl
  let e := pA.isoPullback
  -- the two edges out of the value at the triangle
  have edge : ∀ (a b : Fin (n + 1)) (hab : a ≤ b) (i : Fin 2) (i' : Fin 3)
      (hg : range (SSet.stdSimplex.map (edgeAt hab)) ≤ T)
      (hu : range (SSet.stdSimplex.{0}.map (SimplexCategory.δ (1 : Fin 2)) ≫
        SSet.stdSimplex.map (edgeAt hab)) ≤ face Λ ⊓ T)
      (m : A.triangleArrows ⟶ A.arrows),
      SimplexCategory.δ i' ≫ t = edgeAt hab → SimplexCategory.δ i ≫ edgeAt hxy.le = cornerVertex a →
      m ≫ pullback.fst _ _ = pullback.fst _ _ ≫ C₀.map (SimplexCategory.δ i).op →
      m ≫ pullback.snd _ _ = pullback.snd _ _ ≫ C₁.map (SimplexCategory.δ i').op →
        vT ≫ m = arrowValue A (face Λ) (SSet.stdSimplex.map (edgeAt hab)) hg hu := by
    intro a b hab i i' hg hu m e₁ e₀ m₀ m₁
    refine pullback.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (vT ≫ ·) m₀).trans
        ((Category.assoc _ _ _).symm.trans ?_))
      refine (congrArg (· ≫ _) (mixedValue_fst _ _ _ _ _ _)).trans ((Category.assoc _ _ _).trans
        (Eq.trans ?_ (mixedValue_fst _ _ _ _ _ _).symm))
      have es : SSet.stdSimplex.{0}.map (SimplexCategory.δ i) ≫
          SSet.stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫ SSet.stdSimplex.map t =
            SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
              SSet.stdSimplex.map (edgeAt hab) := by
        rw [hedge, stdSimplexMap_comp, stdSimplexMap_comp, e₀, (δ_edgeAt hab).1]
      exact congrArg (pullback.fst _ _ ≫ ·) ((faceValue_map C₀ _ hl.le (SimplexCategory.δ i)
        (es.symm ▸ hu)).trans (faceValue_congr C₀ es _))
    · refine (Category.assoc _ _ _).trans ((congrArg (vT ≫ ·) m₁).trans
        ((Category.assoc _ _ _).symm.trans ?_))
      refine (congrArg (· ≫ _) (mixedValue_snd _ _ _ _ _ _)).trans ((Category.assoc _ _ _).trans
        (Eq.trans ?_ (mixedValue_snd _ _ _ _ _ _).symm))
      have es : SSet.stdSimplex.{0}.map (SimplexCategory.δ i') ≫ SSet.stdSimplex.map t =
          SSet.stdSimplex.map (edgeAt hab) := by
        rw [stdSimplexMap_comp, e₁]
      exact congrArg (pullback.snd _ _ ≫ ·) ((faceValue_map C₁ _ (range_triangleAt hxy hyz).le
        (SimplexCategory.δ i') (es.symm ▸ hg)).trans (faceValue_congr C₁ es _))
  have hsq : mixedRestrict A.left (face Λ) hE ≫ e.hom = vT ≫ A.arrowPair := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, IsPullback.isoPullback_hom_fst, mixedRestrict_comp_assoc,
        Category.assoc, SegalAdjunction.arrowPair_fst]
      refine (mixedRestrict_mixedValue _ _ _ _ _ _ _).trans ?_
      exact (edge x z hxz.le 1 1 _ _ _ (δ_triangleAt hxy.le hyz.le).2.1 (δ_edgeAt hxy.le).1
        A.longArrow_fst A.longArrow_snd).symm
    · rw [Category.assoc, IsPullback.isoPullback_hom_snd, mixedRestrict_comp_assoc,
        Category.assoc, SegalAdjunction.arrowPair_snd]
      refine (mixedRestrict_mixedValue _ _ _ _ _ _ _).trans ?_
      exact (edge y z hyz.le 0 0 _ _ _ (δ_triangleAt hxy.le hyz.le).2.2 (δ_edgeAt hxy.le).2
        A.lastArrow_fst A.lastArrow_snd).symm
  have sqT : IsPullback (mixedRestrict A.left (face Λ) hE) vT e.hom A.arrowPair :=
    IsPullback.of_vert_isIso ⟨hsq⟩
  have := fibration_mixedRestrict (F := A.left) (L := face Λ) hF₀ hF₁ hE
  have : Fibration A.arrowPair := (SSet.modelCategoryQuillen.fibration_iff _).2
    ((J.rlp.arrow_mk_iso_iff (Arrow.isoMk (asIso vT) e hsq.symm)).1
      ((SSet.modelCategoryQuillen.fibration_iff _).1 this))
  -- base change along the pairs with universal second arrow
  let k : goodMaps A.left (face Λ) (counitClasses A hyz hy) (le_sup_right : E₀ ≤ E₁ ⊔ E₀) ⟶
      pullback A.arrowTarget A.universalTarget :=
    pullback.lift ((componentsSubcomplex _ _).ι ≫ e.hom ≫ pullback.fst _ _)
      (componentsRestrict (mixedRestrict A.left (face Λ) (le_sup_right : E₀ ≤ E₁ ⊔ E₀) ≫ v₀)
        (fun c hc ↦ by rw [Set.mem_preimage, SSet.mapπ₀_comp_apply]; exact hc)) (by
      refine Eq.trans ?_ (componentsRestrict_ι_assoc _ _ _).symm
      rw [IsPullback.isoPullback_hom_fst]
      simp only [Category.assoc]
      exact congrArg (_ ≫ ·) (((Category.assoc _ _ _).symm.trans pA.w).trans
        (Category.assoc _ _ _)))
  have hk : k ≫ A.universalPairs = (componentsSubcomplex _ _).ι ≫ e.hom := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, SegalAdjunction.universalPairs_fst, pullback.lift_fst, Category.assoc]
    · rw [Category.assoc, SegalAdjunction.universalPairs_snd, pullback.lift_snd_assoc]
      refine (componentsRestrict_ι _ _).trans ?_
      rw [Category.assoc, IsPullback.isoPullback_hom_snd]
  let q := goodRestrict A.left (face Λ) (counitClasses A hyz hy)
    (le_sup_right : E₀ ≤ E₁ ⊔ E₀) hE
  have outer : IsPullback q ((componentsSubcomplex _ _).ι ≫ vT)
      ((componentsSubcomplex _ _).ι ≫ e.hom) A.arrowPair :=
    (isPullback_goodRestrict A.left (face Λ) _ hE).paste_vert sqT
  let m : goodMaps A.left (face Λ) (counitClasses A hyz hy)
      ((le_sup_right : E₀ ≤ E₁ ⊔ E₀).trans hE) ⟶ pullback A.arrowPair A.universalPairs :=
    pullback.lift ((componentsSubcomplex _ _).ι ≫ vT) (q ≫ k) (by
      rw [Category.assoc q, hk, outer.w])
  refine MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{0}).rlp)
    (IsPullback.of_right (h₁₁ := m) (h₁₂ := pullback.fst _ _) (h₂₁ := k)
      (h₂₂ := A.universalPairs) ?_ (pullback.lift_snd _ _ _)
      (IsPullback.of_hasPullback A.arrowPair A.universalPairs))
    (A.rlp_arrowPair h₀ h₁ hF₀ hF₁)
  rw [pullback.lift_fst, hk]
  exact outer.flip

end HigherFusion
