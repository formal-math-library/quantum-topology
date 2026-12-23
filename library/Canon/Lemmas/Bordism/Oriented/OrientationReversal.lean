/-
Reversal of all orientations, as an endomorphism of the oriented bordism bicategory.
-/
import Canon.Bordism.CobBicat
import Canon.Bordism.Reverse
import Canon.Lemmas.Manifold.Orientation.Prod
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-!
# Reversing all orientations in the oriented bordism bicategory

Reversing the orientation of a manifold, of a bordism and of a bordism between bordisms, with all
collars kept, respects gluings and cylinders: it is a pseudofunctor from the oriented bordism
bicategory to itself.  It serves as a comparison for tests which must tell orientations apart.

## Main definitions

* `BordismB.reversed W`: the bordism `W : M → N` as a bordism `M̄ → N̄`.
* `Oriented.CobBicat.orientationReversal m`: the pseudofunctor.
-/

open scoped Manifold ContDiff
open CategoryTheory Set Function

noncomputable section

namespace BordismB

variable {m : ℕ} {M N P : ClosedOrientedManifold m}

/-- A bordism with the orientations of its manifold and of both ends reversed. -/
def reversed (W : BordismB M N) : BordismB M.reverse N.reverse where
  carrier := W.carrier
  orientation := -W.orientation
  inCollar := W.inCollar
  outCollar := W.outCollar
  isLocalDiffeomorph_inCollar := W.isLocalDiffeomorph_inCollar
  injective_inCollar := W.injective_inCollar
  preserves_inCollar := by
    change (halfLine.prod (-M.orientation)).Preserves (-W.orientation) W.inCollar
    rw [Manifold.Orientation.prod_neg]
    exact Manifold.Orientation.preserves_neg_neg_iff.2 W.preserves_inCollar
  isLocalDiffeomorph_outCollar := W.isLocalDiffeomorph_outCollar
  injective_outCollar := W.injective_outCollar
  reverses_outCollar := by
    change (halfLine.prod (-N.orientation)).Preserves (-(-W.orientation)) W.outCollar
    rw [Manifold.Orientation.prod_neg]
    exact Manifold.Orientation.preserves_neg_neg_iff.2 W.reverses_outCollar
  disjoint_range := W.disjoint_range
  boundary_eq := W.boundary_eq

variable {S T U : BordismB M N} {S' T' : BordismB N P}

/-- An isomorphism of bordisms is one of the bordisms with all orientations reversed. -/
def CollarDiffeo.reversed (p : CollarDiffeo S T) : CollarDiffeo S.reversed T.reversed :=
  ⟨p.toDiffeomorph, Manifold.Orientation.preserves_neg_neg_iff.2 p.preserves, p.inCollar,
    p.outCollar⟩

/-- Reversing all orientations keeps gluings. -/
theorem IsGluing.reversed {X : BordismB M P} {j₁ : S.carrier → X.carrier}
    {j₂ : S'.carrier → X.carrier} (h : IsGluing S S' X j₁ j₂) :
    IsGluing S.reversed S'.reversed X.reversed j₁ j₂ := by
  obtain ⟨hc, hi, hu, hl, hr, hb, hin, hout⟩ := h
  exact ⟨hc, hi, hu, fun w hw => ⟨(hl w hw).1,
      Manifold.Orientation.preservesAt_neg_neg_iff.2 (hl w hw).2⟩,
    fun w hw => ⟨(hr w hw).1, Manifold.Orientation.preservesAt_neg_neg_iff.2 (hr w hw).2⟩,
    hb, hin, hout⟩

/-- The cylinder with all orientations reversed is the cylinder over the reversed manifold. -/
def cylinderOppositeDiffeo (M : ClosedOrientedManifold m) :
    CollarDiffeo (cylinder M).reversed (cylinder M.reverse) :=
  ⟨(cylinderDiffeomorph M).trans (cylinderDiffeomorph M.reverse).symm, by
    have h : (-(cylinder M).orientation).Preserves
        ((Manifold.Orientation.icc 0 1).prod (-M.orientation)) (cylinderDiffeomorph M) := by
      rw [Manifold.Orientation.prod_neg]
      exact Manifold.Orientation.preserves_neg_neg_iff.2 (preserves_cylinderDiffeomorph M)
    exact h.diffeomorph_trans (preserves_cylinderDiffeomorph_symm M.reverse),
    ⟨1, one_pos, fun _ _ => rfl⟩, ⟨1, one_pos, fun _ _ => rfl⟩⟩

/-- Gluing commutes with the reversal of all orientations. -/
theorem exists_glueOppositeDiffeo (S : BordismB M N) (S' : BordismB N P) :
    ∃ p : CollarDiffeo (glue S S').reversed (glue S.reversed S'.reversed),
      (∀ w, p (glueL S S' w) = glueL S.reversed S'.reversed w) ∧
      ∀ w, p (glueR S S' w) = glueR S.reversed S'.reversed w :=
  (isGluing_glueL_glueR S S').reversed.exists_collarDiffeo
    (isGluing_glueL_glueR S.reversed S'.reversed) (CollarDiffeo.refl _) (CollarDiffeo.refl _)

/-- The isomorphism which respects both pieces from a reversed gluing to the gluing of the
reversed bordisms. -/
def glueOppositeDiffeo (S : BordismB M N) (S' : BordismB N P) :
    CollarDiffeo (glue S S').reversed (glue S.reversed S'.reversed) :=
  Classical.choose (exists_glueOppositeDiffeo S S')

theorem glueOppositeDiffeo_glueL (S : BordismB M N) (S' : BordismB N P) (w : S.carrier) :
    glueOppositeDiffeo S S' (glueL S S' w) = glueL S.reversed S'.reversed w :=
  (Classical.choose_spec (exists_glueOppositeDiffeo S S')).1 w

theorem glueOppositeDiffeo_glueR (S : BordismB M N) (S' : BordismB N P) (w : S'.carrier) :
    glueOppositeDiffeo S S' (glueR S S' w) = glueR S.reversed S'.reversed w :=
  (Classical.choose_spec (exists_glueOppositeDiffeo S S')).2 w

namespace TwoBordism

/-- A bordism between bordisms with all orientations reversed. -/
def reversed (W : TwoBordism S T) : TwoBordism S.reversed T.reversed where
  carrier := W.carrier
  orientation := -W.orientation
  sourceCollar := W.sourceCollar
  targetCollar := W.targetCollar
  inCollar := W.inCollar
  outCollar := W.outCollar
  isLocalDiffeomorph_sourceCollar := W.isLocalDiffeomorph_sourceCollar
  injective_sourceCollar := W.injective_sourceCollar
  preserves_sourceCollar := by
    change (halfLine.prod (-S.orientation)).Preserves (-W.orientation) W.sourceCollar
    rw [Manifold.Orientation.prod_neg]
    exact Manifold.Orientation.preserves_neg_neg_iff.2 W.preserves_sourceCollar
  isLocalDiffeomorph_targetCollar := W.isLocalDiffeomorph_targetCollar
  injective_targetCollar := W.injective_targetCollar
  reverses_targetCollar := by
    change (halfLine.prod (-T.orientation)).Preserves (-(-W.orientation)) W.targetCollar
    rw [Manifold.Orientation.prod_neg]
    exact Manifold.Orientation.preserves_neg_neg_iff.2 W.reverses_targetCollar
  isLocalDiffeomorph_inCollar := W.isLocalDiffeomorph_inCollar
  injective_inCollar := W.injective_inCollar
  isLocalDiffeomorph_outCollar := W.isLocalDiffeomorph_outCollar
  injective_outCollar := W.injective_outCollar
  disjoint_range_sourceCollar_targetCollar := W.disjoint_range_sourceCollar_targetCollar
  disjoint_range_inCollar_outCollar := W.disjoint_range_inCollar_outCollar
  exists_sourceCollar_inCollar := W.exists_sourceCollar_inCollar
  exists_sourceCollar_outCollar := W.exists_sourceCollar_outCollar
  exists_targetCollar_inCollar := W.exists_targetCollar_inCollar
  exists_targetCollar_outCollar := W.exists_targetCollar_outCollar
  boundary_eq := W.boundary_eq

/-- Equivalent bordisms stay equivalent when all orientations are reversed. -/
theorem Equiv.reversed {W W' : TwoBordism S T} (h : W.Equiv W') :
    W.reversed.Equiv W'.reversed := by
  obtain ⟨ψ, hψ, ε, hε, hs, ht, hi, ho⟩ := h
  exact ⟨ψ, Manifold.Orientation.preserves_neg_neg_iff.2 hψ, ε, hε, hs, ht, hi, ho⟩

namespace Class

/-- A class with all orientations reversed. -/
def reversed (η : Class S T) : Class S.reversed T.reversed :=
  Quotient.map (sb := setoid S.reversed T.reversed) TwoBordism.reversed
    (fun _ _ h => TwoBordism.Equiv.reversed h) η

theorem preserves_prod_opposite (S : BordismB M N) :
    (-((Manifold.Orientation.icc 0 1).prod S.orientation)).Preserves
      ((Manifold.Orientation.icc 0 1).prod (-S.orientation))
      (_root_.id : Icc (0 : ℝ) 1 × S.carrier → Icc (0 : ℝ) 1 × S.carrier) := by
  rw [Manifold.Orientation.prod_neg]
  exact Manifold.Orientation.Preserves.id _

/-- Reversal carries the class of the cylinder to the class of the cylinder. -/
theorem opposite_id (S : BordismB M N) : reversed (Class.id S) = Class.id S.reversed :=
  mk_eq_mk_iff.2 ⟨Diffeomorph.refl _ _ _, preserves_prod_opposite S, 1, one_pos,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Reversal carries mapping cylinders to mapping cylinders. -/
theorem opposite_ofDiffeo (p : CollarDiffeo S T) :
    reversed (ofDiffeo p) = ofDiffeo p.reversed :=
  mk_eq_mk_iff.2 ⟨Diffeomorph.refl _ _ _, preserves_prod_opposite S, 1, one_pos,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Reversal commutes with the vertical composition. -/
theorem opposite_vcomp (η : Class S T) (θ : Class T U) :
    reversed (vcomp η θ) = vcomp (reversed η) (reversed θ) := by
  obtain ⟨W₁, W₂, X, j₁, j₂, rfl, rfl, hX, ⟨hc, hi, hu, hl, hr, hb⟩, hrest⟩ :=
    isVComp_vcomp η θ
  rw [← hX]
  exact IsVComp.eq_vcomp ⟨W₁.reversed, W₂.reversed, X.reversed, j₁, j₂, rfl, rfl, rfl,
    ⟨hc, hi, hu, fun w hw => ⟨(hl w hw).1,
        Manifold.Orientation.preservesAt_neg_neg_iff.2 (hl w hw).2⟩,
      fun w hw => ⟨(hr w hw).1, Manifold.Orientation.preservesAt_neg_neg_iff.2 (hr w hw).2⟩,
      hb⟩, hrest⟩

variable {A B : BordismB M P} {a₁ : S.carrier → A.carrier} {a₂ : S'.carrier → A.carrier}
  {b₁ : T.carrier → B.carrier} {b₂ : T'.carrier → B.carrier}

/-- Reversal commutes with the horizontal composition. -/
theorem opposite_hcomp (hA : IsGluing S S' A a₁ a₂) (hB : IsGluing T T' B b₁ b₂)
    (η : Class S T) (θ : Class S' T') :
    reversed (hcomp hA hB η θ) =
      hcomp hA.reversed hB.reversed (reversed η) (reversed θ) := by
  obtain ⟨W, W', X, j, j', rfl, rfl, hX, -, -, ⟨hc, hi, hu, hl, hr, hb⟩, hrest⟩ :=
    isHComp_hcomp hA hB η θ
  rw [← hX]
  exact IsHComp.eq_hcomp ⟨W.reversed, W'.reversed, X.reversed, j, j', rfl, rfl, rfl,
    hA.reversed, hB.reversed,
    ⟨hc, hi, hu, fun w hw => ⟨(hl w hw).1,
        Manifold.Orientation.preservesAt_neg_neg_iff.2 (hl w hw).2⟩,
      fun w hw => ⟨(hr w hw).1, Manifold.Orientation.preservesAt_neg_neg_iff.2 (hr w hw).2⟩,
      hb⟩, hrest⟩ _ _

/-- Reversal of a horizontal composite, conjugated by the isomorphisms of the gluings. -/
theorem opposite_hglue (η : Class S T) (θ : Class S' T') :
    reversed (hglue η θ) = vcomp (ofDiffeo (glueOppositeDiffeo S S'))
      (vcomp (hglue (reversed η) (reversed θ)) (ofDiffeo (glueOppositeDiffeo T T').symm)) :=
  eq_vcomp_vcomp_ofDiffeo_symm ((congrArg (fun c => vcomp c _) (opposite_hcomp
      (isGluing_glueL_glueR S S') (isGluing_glueL_glueR T T') η θ)).trans
    (hcomp_comm_ofDiffeo (isGluing_glueL_glueR S S').reversed
      (isGluing_glueL_glueR T T').reversed (isGluing_glueL_glueR S.reversed S'.reversed)
      (isGluing_glueL_glueR T.reversed T'.reversed)
      (glueOppositeDiffeo S S') (glueOppositeDiffeo_glueL S S') (glueOppositeDiffeo_glueR S S')
      (glueOppositeDiffeo T T') (glueOppositeDiffeo_glueL T T') (glueOppositeDiffeo_glueR T T')
      (reversed η) (reversed θ)))

end Class

end TwoBordism

variable {Q : ClosedOrientedManifold m}

/-- The reversed associativity isomorphism is that of the reversed bordisms. -/
theorem assocDiffeo_opposite (f : BordismB M N) (g : BordismB N P) (h : BordismB P Q)
    (x : (glue (glue f g) h).carrier) :
    glueOppositeDiffeo f (glue g h) (assocDiffeo f g h x) =
      (glueDiffeo (CollarDiffeo.refl f.reversed) (glueOppositeDiffeo g h).symm)
        (assocDiffeo f.reversed g.reversed h.reversed
          (glueDiffeo (glueOppositeDiffeo f g) (CollarDiffeo.refl h.reversed)
            (glueOppositeDiffeo (glue f g) h x))) := by
  let A := assocDiffeo f.reversed g.reversed h.reversed
  let C := glueDiffeo (glueOppositeDiffeo f g) (CollarDiffeo.refl h.reversed)
  let E := glueDiffeo (CollarDiffeo.refl f.reversed) (glueOppositeDiffeo g h).symm
  change _ = E (A (C _))
  rcases glue_cases (glue f g) h x with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · have hC : C (glueOppositeDiffeo (glue f g) h (glueL (glue f g) h w)) =
        glueL (glue f.reversed g.reversed) h.reversed (glueOppositeDiffeo f g w) :=
      (congrArg C (glueOppositeDiffeo_glueL (glue f g) h w)).trans
        (glueDiffeo_glueL (glueOppositeDiffeo f g) (CollarDiffeo.refl h.reversed) w)
    rcases glue_cases f g w with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · rw [hC]
      refine ((congrArg _ (assocDiffeo_left f g h u)).trans
        (glueOppositeDiffeo_glueL f (glue g h) u)).trans
        ?_
      refine (Eq.trans ?_ (glueDiffeo_glueL (CollarDiffeo.refl f.reversed)
        (glueOppositeDiffeo g h).symm u).symm).trans
        ((congrArg E (assocDiffeo_left f.reversed g.reversed h.reversed u)).symm.trans ?_)
      · rfl
      · exact congrArg (fun v => E (A (glueL _ h.reversed v)))
          (glueOppositeDiffeo_glueL f g u).symm
    · rw [hC]
      refine ((congrArg _ (assocDiffeo_middle f g h u)).trans
        (glueOppositeDiffeo_glueR f (glue g h) (glueL g h u))).trans ?_
      refine ((congrArg (glueR f.reversed (glue g h).reversed) ?_).trans
        (glueDiffeo_glueR (CollarDiffeo.refl f.reversed) (glueOppositeDiffeo g h).symm
          (glueL g.reversed h.reversed u)).symm).trans
        ((congrArg E (assocDiffeo_middle f.reversed g.reversed h.reversed u)).symm.trans ?_)
      · exact ((glueOppositeDiffeo g h).toDiffeomorph.symm_apply_apply _).symm.trans
          (congrArg (glueOppositeDiffeo g h).symm (glueOppositeDiffeo_glueL g h u))
      · exact congrArg (fun v => E (A (glueL _ h.reversed v)))
          (glueOppositeDiffeo_glueR f g u).symm
  · have hC : C (glueOppositeDiffeo (glue f g) h (glueR (glue f g) h w)) =
        glueR (glue f.reversed g.reversed) h.reversed w :=
      (congrArg C (glueOppositeDiffeo_glueR (glue f g) h w)).trans
        (glueDiffeo_glueR (glueOppositeDiffeo f g) (CollarDiffeo.refl h.reversed) w)
    rw [hC]
    refine ((congrArg _ (assocDiffeo_right f g h w)).trans
      (glueOppositeDiffeo_glueR f (glue g h) (glueR g h w))).trans ?_
    refine ((congrArg (glueR f.reversed (glue g h).reversed) ?_).trans
      (glueDiffeo_glueR (CollarDiffeo.refl f.reversed) (glueOppositeDiffeo g h).symm
        (glueR g.reversed h.reversed w)).symm).trans
      (congrArg E (assocDiffeo_right f.reversed g.reversed h.reversed w)).symm
    exact ((glueOppositeDiffeo g h).toDiffeomorph.symm_apply_apply _).symm.trans
      (congrArg (glueOppositeDiffeo g h).symm (glueOppositeDiffeo_glueR g h w))

/-- The reversed squeeze of a cylinder into an incoming collar is that of the reversed
bordisms. -/
theorem leftUnitDiffeo_opposite (f : BordismB M N) (x : (glue (cylinder M) f).carrier) :
    leftUnitDiffeo f 1 one_pos x = leftUnitDiffeo f.reversed 1 one_pos
      (glueDiffeo (cylinderOppositeDiffeo M) (CollarDiffeo.refl f.reversed)
        (glueOppositeDiffeo (cylinder M) f x)) := by
  let C := glueDiffeo (cylinderOppositeDiffeo M) (CollarDiffeo.refl f.reversed)
  rcases glue_cases (cylinder M) f x with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · have hC : C (glueOppositeDiffeo (cylinder M) f (glueL (cylinder M) f w)) =
        glueL (cylinder M.reverse) f.reversed (cylinderOppositeDiffeo M w) :=
      (congrArg C (glueOppositeDiffeo_glueL (cylinder M) f w)).trans
        (glueDiffeo_glueL (cylinderOppositeDiffeo M) (CollarDiffeo.refl f.reversed) w)
    refine (leftUnitDiffeo_glueL f one_pos w).trans ?_
    refine Eq.trans ?_ ((congrArg (leftUnitDiffeo f.reversed 1 one_pos) hC).trans
      (leftUnitDiffeo_glueL f.reversed one_pos _)).symm
    exact (congrArg (fun c => Manifold.shrunkCollar f.inCollar 1
        (cylinderChartUp Unoriented.BordismB.stdReparam M.carrier c))
      ((cylinderDiffeomorph M.reverse).apply_symm_apply (cylinderDiffeomorph M w))).symm
  · have hC : C (glueOppositeDiffeo (cylinder M) f (glueR (cylinder M) f w)) =
        glueR (cylinder M.reverse) f.reversed w :=
      (congrArg C (glueOppositeDiffeo_glueR (cylinder M) f w)).trans
        (glueDiffeo_glueR (cylinderOppositeDiffeo M) (CollarDiffeo.refl f.reversed) w)
    exact (leftUnitDiffeo_glueR f one_pos w).trans
      ((congrArg (leftUnitDiffeo f.reversed 1 one_pos) hC).trans
        (leftUnitDiffeo_glueR f.reversed one_pos w)).symm

/-- The reversed squeeze of a cylinder into an outgoing collar is that of the reversed
bordisms. -/
theorem rightUnitDiffeo_opposite (f : BordismB M N) (x : (glue f (cylinder N)).carrier) :
    rightUnitDiffeo f 1 one_pos x = rightUnitDiffeo f.reversed 1 one_pos
      (glueDiffeo (CollarDiffeo.refl f.reversed) (cylinderOppositeDiffeo N)
        (glueOppositeDiffeo f (cylinder N) x)) := by
  let C := glueDiffeo (CollarDiffeo.refl f.reversed) (cylinderOppositeDiffeo N)
  rcases glue_cases f (cylinder N) x with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · have hC : C (glueOppositeDiffeo f (cylinder N) (glueL f (cylinder N) w)) =
        glueL f.reversed (cylinder N.reverse) w :=
      (congrArg C (glueOppositeDiffeo_glueL f (cylinder N) w)).trans
        (glueDiffeo_glueL (CollarDiffeo.refl f.reversed) (cylinderOppositeDiffeo N) w)
    exact (rightUnitDiffeo_glueL f one_pos w).trans
      ((congrArg (rightUnitDiffeo f.reversed 1 one_pos) hC).trans
        (rightUnitDiffeo_glueL f.reversed one_pos w)).symm
  · have hC : C (glueOppositeDiffeo f (cylinder N) (glueR f (cylinder N) w)) =
        glueR f.reversed (cylinder N.reverse) (cylinderOppositeDiffeo N w) :=
      (congrArg C (glueOppositeDiffeo_glueR f (cylinder N) w)).trans
        (glueDiffeo_glueR (CollarDiffeo.refl f.reversed) (cylinderOppositeDiffeo N) w)
    refine (rightUnitDiffeo_glueR f one_pos w).trans ?_
    refine Eq.trans ?_ ((congrArg (rightUnitDiffeo f.reversed 1 one_pos) hC).trans
      (rightUnitDiffeo_glueR f.reversed one_pos _)).symm
    exact (congrArg
      (fun c => Manifold.shrunkCollar f.outCollar 1
        (cylinderChartDown Unoriented.BordismB.stdReparam N.carrier c))
      ((cylinderDiffeomorph N.reverse).apply_symm_apply (cylinderDiffeomorph N w))).symm

end BordismB

namespace Oriented.CobBicat

open BordismB BordismB.TwoBordism Bicategory

/-- **Reversal of all orientations** as a pseudofunctor of the oriented bordism bicategory. -/
def orientationReversal (m : ℕ) : CobBicat m ⥤ᵖ CobBicat m where
  obj X := CobBicat.of X.as.reverse
  map f := BordismB.reversed f
  map₂ η := Class.reversed η
  map₂_id f := Class.opposite_id f
  map₂_comp η θ := Class.opposite_vcomp η θ
  mapId X := mapCyl (cylinderOppositeDiffeo X.as)
  mapComp f g := mapCyl (glueOppositeDiffeo f g)
  map₂_whisker_left {_ _ _} f {g h} η := by
    refine (Class.opposite_hglue (Class.id f) η).trans ?_
    rw [Class.opposite_id]
    rfl
  map₂_whisker_right {_ _ _ f g} η h := by
    refine (Class.opposite_hglue η (Class.id h)).trans ?_
    rw [Class.opposite_id]
    rfl
  map₂_associator f g h := by
    change Class.reversed (Class.ofDiffeo (assocDiffeo f g h)) =
      Class.vcomp (Class.ofDiffeo (glueOppositeDiffeo (glue f g) h))
        (Class.vcomp (Class.hglue (Class.ofDiffeo (glueOppositeDiffeo f g))
            (Class.id (BordismB.reversed h)))
          (Class.vcomp (Class.ofDiffeo (assocDiffeo (BordismB.reversed f) (BordismB.reversed g)
              (BordismB.reversed h)))
            (Class.vcomp (Class.hglue (Class.id (BordismB.reversed f))
                (Class.ofDiffeo (glueOppositeDiffeo g h).symm))
              (Class.ofDiffeo (glueOppositeDiffeo f (glue g h)).symm))))
    simp only [← Class.ofDiffeo_refl, Class.hglue_ofDiffeo, Class.opposite_ofDiffeo,
      Class.vcomp_ofDiffeo]
    refine congrArg Class.ofDiffeo (CollarDiffeo.ext fun x => ?_)
    simp only [CollarDiffeo.trans_apply]
    refine (((glueOppositeDiffeo f (glue g h)).toDiffeomorph.symm_apply_eq).2 ?_).symm
    exact (assocDiffeo_opposite f g h x).symm
  map₂_left_unitor {X Y} f := by
    change Class.reversed (Class.ofDiffeo (leftUnitDiffeo f 1 one_pos)) =
      Class.vcomp (Class.ofDiffeo (glueOppositeDiffeo (cylinder X.as) f))
        (Class.vcomp (Class.hglue (Class.ofDiffeo (cylinderOppositeDiffeo X.as))
            (Class.id (BordismB.reversed f)))
          (Class.ofDiffeo (leftUnitDiffeo (BordismB.reversed f) 1 one_pos)))
    simp only [← Class.ofDiffeo_refl, Class.hglue_ofDiffeo, Class.opposite_ofDiffeo,
      Class.vcomp_ofDiffeo]
    exact congrArg Class.ofDiffeo (CollarDiffeo.ext fun x => leftUnitDiffeo_opposite f x)
  map₂_right_unitor {X Y} f := by
    change Class.reversed (Class.ofDiffeo (rightUnitDiffeo f 1 one_pos)) =
      Class.vcomp (Class.ofDiffeo (glueOppositeDiffeo f (cylinder Y.as)))
        (Class.vcomp (Class.hglue (Class.id (BordismB.reversed f))
            (Class.ofDiffeo (cylinderOppositeDiffeo Y.as)))
          (Class.ofDiffeo (rightUnitDiffeo (BordismB.reversed f) 1 one_pos)))
    simp only [← Class.ofDiffeo_refl, Class.hglue_ofDiffeo, Class.opposite_ofDiffeo,
      Class.vcomp_ofDiffeo]
    exact congrArg Class.ofDiffeo (CollarDiffeo.ext fun x => rightUnitDiffeo_opposite f x)

end Oriented.CobBicat

end
