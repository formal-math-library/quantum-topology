/-
The belt of the counit of the disc in the middle of three circles of a seam.
-/
import Canon.Lemmas.Bordism.Oriented.TwoClassSum
import Canon.Lemmas.BordismPresentation.Model.StructureDiffeos
import Canon.Lemmas.BordismPresentation.Generation.Handle.Standard.JoinBelt
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.InteriorPieces
import Canon.Lemmas.BordismPresentation.Model.UnitSegments
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The counit of the disc on the middle circle of a seam

A marked cell keeps its mark next to an identity class.  By the unitors of the cylinder the
counit of the disc has such a cell with its feet in planes, also without whiskering.  So, tensored
with two identities and whiskered into a seam of three circles, it is a handle of index one whose
belt is isotopic to the middle circle of the seam.

## Main results

* `BordismPresentation.Generation.HasMarkedCell.sum_id_left`, `HasMarkedCell.sum_id_right`.
* `BordismPresentation.Generation.exists_hasBelt_seamMu`: the belt.
* `BordismPresentation.Generation.tensorIdIso_three`: its class as a tensor of cells.
-/

open CategoryTheory Bicategory

noncomputable section

namespace BordismPresentation.Generation

/-- A 2-cell is its double whiskering by identities, between the unitors. -/
theorem eq_unitors_whisker {C : Type*} [Bicategory C] {a b : C} {f g : a ⟶ b} (η : f ⟶ g) :
    η = ((ρ_ f).inv ≫ (λ_ f).inv ▷ 𝟙 b) ≫ (𝟙 a ◁ η) ▷ 𝟙 b ≫
      ((λ_ g).hom ▷ 𝟙 b ≫ (ρ_ g).hom) := by
  bicategory

end BordismPresentation.Generation

open scoped Manifold ContDiff unitInterval
open Set Function Metric Topology BordismB BordismB.TwoBordism
open Oriented Oriented.CobBicat
open Manifold (halfLineMk halfLineMap halfLineCoord)
open BordismPresentation.Model

namespace BordismPresentation.Generation

section Sums

variable {m : ℕ} {M N M' N' : ClosedOrientedManifold m} {B : Type*} [TopologicalSpace B]
  {A B₀ : Set B} {S T : BordismB M N}

/-- A class with a marked cell keeps it next to an identity on the left. -/
theorem HasMarkedCell.sum_id_left {a : Class S T} {g : A → S.carrier} {C : Set T.carrier}
    (h : HasMarkedCell a A g B₀ C) (U : BordismB M' N') :
    HasMarkedCell (Class.sum (Class.id U) a) A (fun x => (Sum.inr (g x) : (U.sum S).carrier)) B₀
      (Sum.inr '' C : Set (U.sum T).carrier) := by
  obtain ⟨V, c, b, rfl, hc, hb, hC⟩ := h
  obtain ⟨c', hc', hcs⟩ := exists_slab_of_id (V := TwoBordism.cylinder U) rfl
  let Z := (TwoBordism.cylinder U).sum V
  let d : (U.sum S).carrier × I → Z.carrier :=
    Sum.map c' c ∘ Homeomorph.sumProdDistrib
  have hdc : Continuous d :=
    (hc'.continuous.sumMap hc.continuous).comp Homeomorph.sumProdDistrib.continuous
  have hdr : range d = range (Sum.map c' c) := Homeomorph.sumProdDistrib.surjective.range_comp _
  refine ⟨Z, d, Sum.inr ∘ b, rfl, ⟨hdc,
      (hc'.injective.sumMap hc.injective).comp Homeomorph.sumProdDistrib.injective,
      ?_, ?_, ?_⟩, ⟨continuous_inr.comp hb.continuous, Sum.inr_injective.comp hb.injective,
      ?_, fun x => congrArg Sum.inr (hb.attach x), ?_⟩, ?_⟩
  · rintro (x | x)
    exacts [congrArg Sum.inl (hc'.apply_zero x), congrArg Sum.inr (hc.apply_zero x)]
  · rintro u (x | x)
    exacts [congrArg Sum.inl (hc'.inSide u x), congrArg Sum.inr (hc.inSide u x)]
  · rintro u (x | x)
    exacts [congrArg Sum.inl (hc'.outSide u x), congrArg Sum.inr (hc.outSide u x)]
  · rw [hdr]
    refine eq_univ_of_forall ?_
    rintro (z | z)
    · obtain ⟨q, rfl⟩ := hcs z
      exact .inl ⟨Sum.inl q, rfl⟩
    · rcases (hb.cover.symm ▸ mem_univ z : z ∈ range c ∪ range b) with ⟨q, rfl⟩ | ⟨q, rfl⟩
      exacts [.inl ⟨Sum.inr q, rfl⟩, .inr ⟨q, rfl⟩]
  · rw [hdr]
    rintro x ⟨q | q, e⟩
    · exact absurd e Sum.inl_ne_inr
    · exact hb.mem x ⟨q, Sum.inr_injective e⟩
  · exact (image_comp Sum.inr b B₀).trans ((congrArg (image Sum.inr) hC).trans
      ((image_image _ _ C).trans
        (image_image (fun p => Z.targetCollar (halfLineMk 0, p)) Sum.inr C).symm))

/-- A class with a marked cell keeps it next to an identity on the right. -/
theorem HasMarkedCell.sum_id_right {a : Class S T} {g : A → S.carrier} {C : Set T.carrier}
    (h : HasMarkedCell a A g B₀ C) (U : BordismB M' N') :
    HasMarkedCell (Class.sum a (Class.id U)) A (fun x => (Sum.inl (g x) : (S.sum U).carrier)) B₀
      (Sum.inl '' C : Set (T.sum U).carrier) := by
  obtain ⟨V, c, b, rfl, hc, hb, hC⟩ := h
  obtain ⟨c', hc', hcs⟩ := exists_slab_of_id (V := TwoBordism.cylinder U) rfl
  let Z := V.sum (TwoBordism.cylinder U)
  let d : (S.sum U).carrier × I → Z.carrier :=
    Sum.map c c' ∘ Homeomorph.sumProdDistrib
  have hdc : Continuous d :=
    (hc.continuous.sumMap hc'.continuous).comp Homeomorph.sumProdDistrib.continuous
  have hdr : range d = range (Sum.map c c') := Homeomorph.sumProdDistrib.surjective.range_comp _
  refine ⟨Z, d, Sum.inl ∘ b, rfl, ⟨hdc,
      (hc.injective.sumMap hc'.injective).comp Homeomorph.sumProdDistrib.injective,
      ?_, ?_, ?_⟩, ⟨continuous_inl.comp hb.continuous, Sum.inl_injective.comp hb.injective,
      ?_, fun x => congrArg Sum.inl (hb.attach x), ?_⟩, ?_⟩
  · rintro (x | x)
    exacts [congrArg Sum.inl (hc.apply_zero x), congrArg Sum.inr (hc'.apply_zero x)]
  · rintro u (x | x)
    exacts [congrArg Sum.inl (hc.inSide u x), congrArg Sum.inr (hc'.inSide u x)]
  · rintro u (x | x)
    exacts [congrArg Sum.inl (hc.outSide u x), congrArg Sum.inr (hc'.outSide u x)]
  · rw [hdr]
    refine eq_univ_of_forall ?_
    rintro (z | z)
    · rcases (hb.cover.symm ▸ mem_univ z : z ∈ range c ∪ range b) with ⟨q, rfl⟩ | ⟨q, rfl⟩
      exacts [.inl ⟨Sum.inl q, rfl⟩, .inr ⟨q, rfl⟩]
    · obtain ⟨q, rfl⟩ := hcs z
      exact .inl ⟨Sum.inr q, rfl⟩
  · rw [hdr]
    rintro x ⟨q | q, e⟩
    · exact hb.mem x ⟨q, Sum.inl_injective e⟩
    · exact absurd e.symm Sum.inl_ne_inr
  · exact (image_comp Sum.inl b B₀).trans ((congrArg (image Sum.inl) hC).trans
      ((image_image _ _ C).trans
        (image_image (fun p => Z.targetCollar (halfLineMk 0, p)) Sum.inl C).symm))

end Sums

/-- The two unitors of a bordism, glued. -/
def bothUnitorsDiffeo {M N : ClosedOrientedManifold 1} (S : BordismB M N) :
    CollarDiffeo (glue (glue (BordismB.cylinder M) S) (BordismB.cylinder N)) S :=
  (glueDiffeo (leftUnitDiffeo S 1 one_pos) (CollarDiffeo.refl (BordismB.cylinder N))).trans
    (rightUnitDiffeo S 1 one_pos)

/-- A class is its double gluing with cylinders, between the unitors. -/
theorem eq_vcomp_bothUnitorsDiffeo {M N : ClosedOrientedManifold 1} {S T : BordismB M N}
    (a : Class S T) :
    a = Class.vcomp (Class.ofDiffeo (bothUnitorsDiffeo S).symm)
      (Class.vcomp (Class.hglue (Class.hglue (Class.id (BordismB.cylinder M)) a)
        (Class.id (BordismB.cylinder N))) (Class.ofDiffeo (bothUnitorsDiffeo T))) := by
  have h := eq_unitors_whisker (C := CobBicat 1) (a := CobBicat.of M) (b := CobBicat.of N)
    (f := S) (g := T) a
  have hT : Class.vcomp (Class.hglue (Class.ofDiffeo (leftUnitDiffeo T 1 one_pos))
        (Class.id (BordismB.cylinder N))) (Class.ofDiffeo (rightUnitDiffeo T 1 one_pos)) =
      Class.ofDiffeo (bothUnitorsDiffeo T) := by
    rw [← Class.ofDiffeo_refl, Class.hglue_ofDiffeo, Class.vcomp_ofDiffeo]
    rfl
  have hS : Class.vcomp (Class.ofDiffeo (rightUnitDiffeo S 1 one_pos).symm)
      (Class.hglue (Class.ofDiffeo (leftUnitDiffeo S 1 one_pos).symm)
        (Class.id (BordismB.cylinder N))) = Class.ofDiffeo (bothUnitorsDiffeo S).symm := by
    rw [← Class.ofDiffeo_refl, Class.hglue_ofDiffeo, Class.vcomp_ofDiffeo]
    refine congrArg Class.ofDiffeo (CollarDiffeo.ext fun x => ?_)
    obtain ⟨y, rfl⟩ : ∃ y, bothUnitorsDiffeo S y = x :=
      (bothUnitorsDiffeo S).toDiffeomorph.surjective x
    rw [CollarDiffeo.symm_apply_apply]
    simp only [bothUnitorsDiffeo, CollarDiffeo.trans_apply, CollarDiffeo.symm_apply_apply]
    exact glueDiffeo_symm_apply_glueDiffeo (leftUnitDiffeo S 1 one_pos)
      (CollarDiffeo.refl (BordismB.cylinder N)) y
  exact h.trans (congrArg₂ Class.vcomp hS (congrArg (Class.vcomp _) hT))

/-- The unitors take a level of the middle cylinder to a level of the cylinder. -/
theorem bothUnitorsDiffeo_cylinder (u : I) (w : Circle) :
    bothUnitorsDiffeo (BordismB.cylinder circle) (glueL _ _ (glueR _ (BordismB.cylinder circle)
        ((cylinderDiffeomorph circle).symm (u, w)))) =
      (cylinderDiffeomorph circle).symm
        (segmentSqueezeOut 1 Unoriented.BordismB.stdShift
          (segmentSqueezeIn 1 Unoriented.BordismB.stdShift u), w) := by
  rw [bothUnitorsDiffeo, CollarDiffeo.trans_apply, glueDiffeo_glueL,
    leftUnitDiffeo_cylinder_glueR, rightUnitDiffeo_cylinder_glueL]
  simp only [Diffeomorph.apply_symm_apply]

/-- The isomorphism of the three cylinders onto the cylinder of three circles. -/
def threeCylindersDiffeo :
    CollarDiffeo ((BordismB.cylinder circle).sum
      ((BordismB.cylinder circle).sum (BordismB.cylinder circle)))
      (BordismB.cylinder (circle.sum (circle.sum circle))) :=
  ((CollarDiffeo.refl (BordismB.cylinder circle)).sum (cylinderSumIso circle circle)).trans
    (cylinderSumIso circle (circle.sum circle))

/-- The isomorphism keeps the levels of the middle cylinder. -/
theorem threeCylindersDiffeo_middle (u : I) (w : Circle) :
    threeCylindersDiffeo (Sum.inr (Sum.inl ((cylinderDiffeomorph circle).symm (u, w)))) =
      (cylinderDiffeomorph (circle.sum (circle.sum circle))).symm (u, Sum.inr (Sum.inl w)) := by
  refine (congrArg (fun z => cylinderSumIso circle (circle.sum circle) (Sum.inr z))
    (cylinderSumIso_inl circle circle _)).trans ((cylinderSumIso_inr _ _ _).trans ?_)
  simp only [Diffeomorph.apply_symm_apply]

/-- A cell of the circle tensored with two identities, into the identity of the three circles, is
the disjoint union with two cylinders followed by the isomorphism of cylinders. -/
theorem tensorIdIso_three {S : CobBicat.of circle ⟶ CobBicat.of circle}
    (x : S ⟶ 𝟙 (CobBicat.of circle)) :
    CategoryStruct.comp
      (tensorMap₂ (BordismBicat 1).monoidal.tensor (𝟙 (𝟙 (CobBicat.of circle)))
        (tensorMap₂ (BordismBicat 1).monoidal.tensor x (𝟙 (𝟙 (CobBicat.of circle)))))
      (CategoryStruct.comp
        (tensorMap₂ (BordismBicat 1).monoidal.tensor (𝟙 (𝟙 (CobBicat.of circle)))
          ((BordismBicat 1).monoidal.tensorIdIso (CobBicat.of circle) (CobBicat.of circle)).hom)
        ((BordismBicat 1).monoidal.tensorIdIso (CobBicat.of circle) _).hom) =
      Class.vcomp (Class.sum (Class.id (BordismB.cylinder circle))
        (Class.sum x (Class.id (BordismB.cylinder circle))))
          (Class.ofDiffeo threeCylindersDiffeo) := by
  have e := tensorIdIso_eq (m := 1) (CobBicat.of circle) (CobBicat.of (circle.sum circle))
  refine (congrArg₂ (fun u v => CategoryStruct.comp _ (CategoryStruct.comp u v)) (congrArg
    (fun z => tensorMap₂ (BordismBicat 1).monoidal.tensor (𝟙 (𝟙 (CobBicat.of circle))) (Iso.hom z))
      (tensorIdIso_eq (CobBicat.of circle) (CobBicat.of circle))) (congrArg Iso.hom e)).trans ?_
  show Class.vcomp _ (Class.vcomp (Class.sum (Class.id (BordismB.cylinder circle))
    (Class.ofDiffeo (cylinderSumIso circle circle)))
      (Class.ofDiffeo (cylinderSumIso circle (circle.sum circle)))) = _
  rw [← Class.ofDiffeo_refl, Class.sum_ofDiffeo, Class.vcomp_ofDiffeo]
  rfl

variable {J : Model.BuildInput} {M P : ClosedOrientedManifold 1} [IsEmpty M.carrier]
  [IsEmpty P.carrier] {T : BordismB M P}

/-- **The belt of the counit of the disc on the middle circle of a seam.**  Tensored with the
identities of two circles and whiskered into the seam of `f` and `g`, it is, read through the
unitor and any isomorphism after, a handle of index one whose belt is isotopic to every level of
the middle circle in the collar of the seam. -/
theorem exists_hasBelt_seamMu (hJ : J.IsCircleInput)
    (f : BordismB M (circle.sum (circle.sum circle)))
    (g : BordismB (circle.sum (circle.sum circle)) P)
    (q : CollarDiffeo (glue f g) T)
    {W : BordismB (toSurface (glue (glue f ((BordismB.cylinder circle).sum
      ((glue (BordismB.reverse J.unit) J.unit : BordismB circle circle).sum
        (BordismB.cylinder circle)))) g)) (toSurface T)}
    (hW : toClass (Hom.mk W) = Class.vcomp (Class.vcomp
      (Class.hglue (Class.hglue (Class.id f) (Class.vcomp
        (Class.sum (Class.id (BordismB.cylinder circle))
          (Class.sum J.mu (Class.id (BordismB.cylinder circle))))
            (Class.ofDiffeo threeCylindersDiffeo)))
        (Class.id g))
      (Class.ofDiffeo (glueDiffeo (rightUnitDiffeo f 1 one_pos) (CollarDiffeo.refl g))))
      (Class.ofDiffeo q)) :
    ∃ c, Handle.HasBelt W c ∧ ∀ t : ℝ, 0 ≤ t → Surface.IsotopicWithCompactSupport c
      (surfaceEquiv T '' range fun w : Circle =>
        q (glueL f g (f.outCollar (halfLineMk t, Sum.inr (Sum.inl w))))) := by
  obtain ⟨d, hd, hdl, hdi, -⟩ :=
    hasMarkedCell_mu hJ (BordismB.cylinder circle) (BordismB.cylinder circle)
  let S₀ : BordismB circle circle := glue (BordismB.reverse J.unit) J.unit
  let p₀ := (bothUnitorsDiffeo S₀).symm
  have h₀ := (hd.vcomp_ofDiffeo (bothUnitorsDiffeo (BordismB.cylinder circle))).ofDiffeo_vcomp p₀
  replace h₀ := (congrArg (fun a : Class S₀ (BordismB.cylinder circle) =>
    HasMarkedCell a handleEnds (fun x => p₀.symm (footMap d x)) beltSet
      ((fun q => bothUnitorsDiffeo (BordismB.cylinder circle) q) ''
        (glueL _ _ '' (glueR (BordismB.cylinder circle) (BordismB.cylinder circle) ''
          middleCircle))))
    (eq_vcomp_bothUnitorsDiffeo (J.mu : Class S₀ (BordismB.cylinder circle)))).mpr h₀
  have h := ((((((h₀.sum_id_right (BordismB.cylinder circle)).sum_id_left
    (BordismB.cylinder circle)).vcomp_ofDiffeo threeCylindersDiffeo).hglue_id_left f).hglue_id_right
      g).vcomp_ofDiffeo
        (glueDiffeo (rightUnitDiffeo f 1 one_pos) (CollarDiffeo.refl g))).vcomp_ofDiffeo q
  let S₁ := (BordismB.cylinder circle).sum (S₀.sum (BordismB.cylinder circle))
  let j : S₀.carrier → S₁.carrier := fun x => Sum.inr (Sum.inl x)
  let R := glue (glue f S₁) g
  let F : S₀.carrier → R.carrier := fun x => glueL (glue f S₁) g (glueR f S₁ (j x))
  have hj : IsInteriorPiece S₀ S₁ j :=
    ⟨continuous_inr.comp continuous_inl, Sum.inr_injective.comp Sum.inl_injective,
      fun x _ => (isLocalDiffeomorphAt_inl (M' := (BordismB.cylinder circle).carrier) x).comp
        _ _ (isLocalDiffeomorphAt_inr _)⟩
  have hF : IsInteriorPiece S₀ R F :=
    (isInteriorPiece_glueL _ g).comp ((isInteriorPiece_glueR f S₁).comp hj)
  have hint : ∀ i z, (𝓡∂ (1 + 1)).IsInteriorPoint (p₀.symm (d i z)) := fun i z =>
    (((hdl i z).comp _ _ (p₀.symm.toDiffeomorph.isLocalDiffeomorph _)).isInteriorPoint_iff
      (by simp)).1 BoundarylessManifold.isInteriorPoint
  have hB := hasBelt_of_hasMarkedCell (d := fun i z => F (p₀.symm (d i z))) (hW ▸ h)
    ⟨fun i => (Diffeomorph.isLocalDiffeomorph_diffeomorph_comp_iff (surfaceEquiv R)).2
      fun z => ((hdl i z).comp _ _ (p₀.symm.toDiffeomorph.isLocalDiffeomorph _)).comp _ _
        (hF.isLocalDiffeomorphAt _ (hint i z)),
    fun _ _ e => hdi (p₀.symm.toDiffeomorph.injective
      (hF.injective ((surfaceEquiv R).injective e)))⟩
  refine ⟨_, hB, fun t ht => ?_⟩
  let k := segmentSqueezeOut 1 Unoriented.BordismB.stdShift
    (segmentSqueezeIn 1 Unoriented.BordismB.stdShift ⟨1 / 2, by norm_num, by norm_num⟩)
  have hpt : ∀ (v : I), v = ⟨1 / 2, by norm_num, by norm_num⟩ → ∀ w : Circle,
      glueDiffeo (rightUnitDiffeo f 1 one_pos) (CollarDiffeo.refl g)
        (glueL _ g (glueR f _ (threeCylindersDiffeo (Sum.inr (Sum.inl
          (bothUnitorsDiffeo (BordismB.cylinder circle) (glueL _ _
            (glueR _ (BordismB.cylinder circle) ((cylinderDiffeomorph circle).symm (v, w)))))))))) =
        glueL f g (f.outCollar (halfLineMk (turnHeight k), Sum.inr (Sum.inl w))) := by
    rintro v rfl w
    rw [bothUnitorsDiffeo_cylinder, threeCylindersDiffeo_middle, glueDiffeo_glueL,
      rightUnitDiffeo_glueR, Diffeomorph.apply_symm_apply]
    change glueL f g (f.outCollar (halfLineMap (SmoothReparam.shrink 1)
      (halfLineMk (1 - Unoriented.BordismB.stdReparam k)), Sum.inr (Sum.inl w))) = _
    rw [halfLineMap, Manifold.halfLineCoord_mk_of_nonneg
      (sub_nonneg.2 (Unoriented.BordismB.isCylinderReparam_stdReparam.le_one k.2.2))]
    rfl
  refine (congrArg (fun C => Surface.IsotopicWithCompactSupport (surfaceEquiv T '' C) _)
    (?_ : _ = range fun w : Circle =>
      q (glueL f g (f.outCollar (halfLineMk (turnHeight k), Sum.inr (Sum.inl w)))))).mpr ?_
  · ext y
    constructor
    · rintro ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨⟨v, w⟩, hv, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩,
        rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      exact ⟨w, congrArg q (hpt v (Subtype.ext hv) w).symm⟩
    · rintro ⟨w, rfl⟩
      exact ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨(⟨1 / 2, by norm_num, by norm_num⟩, w), rfl,
        rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, congrArg q (hpt _ rfl w)⟩
  have hi := (isotopicWithCompactSupport_seamLevels f g
    (j := fun w : Circle => (Sum.inr (Sum.inl w) : (circle.sum (circle.sum circle)).carrier))
    (IsOpenEmbedding.inr.comp IsOpenEmbedding.inl) (turnHeight_nonneg k.2.2) ht).image
      (((surfaceEquiv (glue f g)).symm.toHomeomorph.trans q.toDiffeomorph.toHomeomorph).trans
        (surfaceEquiv T).toHomeomorph)
  rw [← range_comp, ← range_comp] at hi ⊢
  rw [← range_comp, ← range_comp] at hi
  convert hi using 3 <;>
    exact funext fun w => congrArg (fun x => surfaceEquiv T (q x))
      ((surfaceEquiv (glue f g)).symm_apply_apply _).symm

end BordismPresentation.Generation
