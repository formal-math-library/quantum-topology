import Canon.Bridge.Proofs.CGP.State.Reflect.CollarOrientation
import Canon.Bridge.Proofs.CGP.State.Reflect.Graph
import Canon.Bridge.Proofs.CGP.State.Reflect.Surface

/-!
# Reflected decorated cobordisms

The reflection of a decorated cobordism is the same manifold with the opposite orientation and the
same collars, the graph turned around, the same class and the opposite weight; it runs between the
reflected surfaces. A meridian keeps its sense, as both the orientation and the strand turn.

## Main definitions

* `Canon.Bordism.reflect`, `Canon.DecoratedCobordism.reflect`.

## Main results

* `Canon.DecoratedCobordism.IsDiffeomorphic.reflect`.
-/

noncomputable section

open Set Function Module CategoryTheory
open scoped Manifold ContDiff

namespace Canon

/-- The bordism with the opposite orientation and the same collars, between the surfaces with the
opposite orientations. -/
@[reducible]
def Bordism.reflect {d : ℕ} {X Y : ClosedOrientedManifold d} (W : Bordism X Y) :
    Bordism X.reverse Y.reverse where
  carrier := W.carrier
  orientation := -W.orientation
  inCollar := W.inCollar
  outCollar := W.outCollar
  isOpenEmbedding_inCollar := W.isOpenEmbedding_inCollar
  isOpenEmbedding_outCollar := W.isOpenEmbedding_outCollar
  isLocalDiffeomorph_inCollar := W.isLocalDiffeomorph_inCollar
  isLocalDiffeomorph_outCollar := W.isLocalDiffeomorph_outCollar
  isOrientationPreserving_inCollar := by
    rw [ClosedOrientedManifold.collarOrientation_reverse]
    exact isOrientationPreserving_neg_neg_iff.2 W.isOrientationPreserving_inCollar
  isOrientationReversing_outCollar := by
    rw [ClosedOrientedManifold.collarOrientation_reverse]
    exact isOrientationPreserving_neg_neg_iff.2 W.isOrientationReversing_outCollar
  disjoint_collars := W.disjoint_collars
  boundary_eq := W.boundary_eq

namespace Bordism

variable {d : ℕ} {X Y : ClosedOrientedManifold d} (W : Bordism X Y)

lemma inFace_reflect (x : X.carrier) : W.reflect.inFace x = W.inFace x :=
  (rfl : W.reflect.inFace x = W.inCollar (x, 0)).trans rfl

lemma outFace_reflect (y : Y.carrier) : W.reflect.outFace y = W.outFace y :=
  (rfl : W.reflect.outFace y = W.outCollar (y, 0)).trans rfl

end Bordism

namespace DecoratedCobordism

variable {r : ℕ} [r.AtLeastTwo] {S T : DecoratedSurface r} (M : DecoratedCobordism S T)

/-- The complement of the turned graph as that of the graph. -/
def reflectComplement : C(↥M.graph.turnAround.imageᶜ, M.Complement) :=
  ContinuousMap.inclusion (compl_subset_compl.2 M.graph.image_turnAround.symm.subset)

lemma coe_reflectComplement (p : ↥M.graph.turnAround.imageᶜ) :
    (M.reflectComplement p : M.Carrier) = p :=
  coe_inclusion (compl_subset_compl.2 M.graph.image_turnAround.symm.subset) p

/-- The complement of the graph as that of the turned graph. -/
def complementReflect : C(M.Complement, ↥M.graph.turnAround.imageᶜ) :=
  ContinuousMap.inclusion (compl_subset_compl.2 M.graph.image_turnAround.subset)

lemma coe_complementReflect (p : M.Complement) : (M.complementReflect p : M.Carrier) = p :=
  coe_inclusion (compl_subset_compl.2 M.graph.image_turnAround.subset) p

lemma reflectComplement_comp {X : Type} [TopologicalSpace X] (g : C(X, M.Complement)) :
    M.reflectComplement.comp (M.complementReflect.comp g) = g :=
  ContinuousMap.ext fun x ↦ Subtype.ext
    ((M.coe_reflectComplement _).trans (M.coe_complementReflect (g x)))

/-- The reflected bordism has the same base points. -/
lemma basePoints_bordism_reflect :
    M.bordism.reflect.inFace '' range S.reflect.basePoint ∪
      M.bordism.reflect.outFace '' range T.reflect.basePoint = M.basePoints :=
  congrArg₂ (· ∪ ·) (image_congr fun x _ ↦ M.bordism.inFace_reflect x)
    (image_congr fun y _ ↦ M.bordism.outFace_reflect y)

lemma mapsTo_reflectComplement :
    MapsTo M.reflectComplement
      (Subtype.val ⁻¹' (M.bordism.reflect.inFace '' range S.reflect.basePoint ∪
        M.bordism.reflect.outFace '' range T.reflect.basePoint))
      (Subtype.val ⁻¹' M.basePoints) :=
  fun _ hp ↦ M.basePoints_bordism_reflect.subset hp

/-- A meridian of a turned strand for the opposite orientation is one of the strand. -/
lemma isMeridianLoop_turnAround (e : M.graph.Strand)
    {γ : C(Circle, ↥M.graph.turnAround.imageᶜ)}
    (h : IsMeridianLoop (-M.bordism.orientation) M.graph.turnAround.image
      (M.graph.turnAround.curve e) (M.graph.turnAround.domain e) γ) :
    IsMeridianLoop M.bordism.orientation M.graph.image (M.graph.curve e) (M.graph.domain e)
      (M.reflectComplement.comp γ) := by
  obtain ⟨φ, hφ, hinj, hor, hK, ⟨s, hs, hsc, hsa⟩, hw⟩ := h
  obtain ⟨c, hc, hdom⟩ := M.graph.exists_curve_turnAround e
  refine ⟨φ ∘ axisFlip, fun x ↦ ?_, hinj.comp axisFlip.injective, ?_, fun x ↦ ?_,
    ⟨fun z ↦ c - s (-z), fun a b hab ↦ sub_lt_sub_left (hs (neg_lt_neg hab)) _,
      continuous_const.sub (hsc.comp continuous_neg), fun z ↦ ⟨?_, ?_⟩⟩, fun w ↦ ?_⟩
  · exact (axisFlip.toDiffeomorph.isLocalDiffeomorph x).comp _ _ (hφ _)
  · have h1 : IsOrientationPreserving (-standardOrientation 3) M.bordism.orientation φ := by
      have h2 := isOrientationPreserving_neg_neg_iff.2 hor
      rwa [neg_neg] at h2
    exact h1.comp isOrientationReversing_axisFlip (fun x ↦ (hφ x).mdifferentiableAt (by simp))
      (axisFlip.toDiffeomorph.mdifferentiable (by simp))
  · rw [← M.graph.image_turnAround]
    simp [hK, axisFlip_apply]
  · exact hdom (hsa (-z)).1
  · show φ (axisFlip !₂[0, 0, z]) = M.graph.curve e (c - s (-z))
    rw [axisFlip_apply, ← hc]
    exact (by simpa using (hsa (-z)).2)
  · refine (M.coe_reflectComplement (γ w)).trans ((hw w).trans (congrArg φ ?_))
    rw [axisFlip_apply]
    simp

/-- The reflection of a decorated cobordism: the opposite orientation and weight, the same collars
and class, the graph turned around. -/
def reflect : DecoratedCobordism S.reflect T.reflect where
  bordism := M.bordism.reflect
  weight := -M.weight
  graph := M.graph.turnAround
  endEquiv := M.endEquiv
  isMarkedEnd i b e he := by
    have h0 := M.isMarkedEnd i b.rev e (by
      cases h' : M.graph.endpoint (i, b.rev) <;> simp_all)
    have hflag : decide (b = 1) = !decide (b.rev = 1) ∧ decide (b = 0) = !decide (b.rev = 0) := by
      fin_cases b <;> decide
    have hbr : (1 : ℝ) - ((b : ℕ) : ℝ) = ((b.rev : ℕ) : ℝ) := by fin_cases b <;> norm_num
    have hbI : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, by exact_mod_cast Nat.le_of_lt_succ b.isLt⟩
    have key : ∀ {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
        (face : X → M.Carrier) (p : TangentBundle (𝓡 2) X) (s : Bool) (c : UnrolledWeightModule r),
        IsMarkedEnd M.graph face p s c i b.rev →
          IsMarkedEnd M.graph.turnAround face p (!s) c i b := by
      intro X _ _ face p s c ⟨hcol, hp, hv, a, ha, hband⟩
      refine ⟨hcol, ?_, fun hv' ↦ hv ?_, a, ha, ?_⟩
      · show (M.graph.edge i (1 - ((b : ℕ) : ℝ))).proj = _
        rw [hbr]; exact hp
      · obtain ⟨u, hu⟩ := hv'
        refine ⟨-u, (map_neg _ u).trans ((congrArg Neg.neg hu).trans ?_)⟩
        show -(mfderivWithin 𝓘(ℝ) (collarModel 2) (fun u ↦ (M.graph.edge i (1 - u)).proj)
          (Icc 0 1) ((b : ℕ) : ℝ) (1 : ℝ)) = _
        rw [M.graph.mfderivWithin_edge_one_sub i hbI, ← hbr]
        exact neg_neg _
      · show (negVector (collarModel 2) (M.graph.edge i (1 - ((b : ℕ) : ℝ)))).2 = _
        rw [hbr]
        refine (congrArg Neg.neg hband).trans ?_
        refine (smul_neg a _).symm.trans (congrArg (a • ·) ((map_neg _ _).symm.trans ?_))
        congr 1
        cases s
        · simp only [Bool.false_eq_true, if_false, neg_smul, one_smul, Bool.not_false, if_true]
          exact neg_neg (p.2 : EuclideanSpace ℝ (Fin 2))
        · simp only [Bool.not_true, Bool.false_eq_true, if_false, neg_smul, one_smul, if_true]
          rfl
    revert h0
    rcases hE : M.endEquiv e with p | p <;> rintro ⟨h1, h2⟩
    · exact ⟨key M.bordism.inFace _ _ _ h1, hflag.1.trans (congrArg (!·) h2)⟩
    · exact ⟨key M.bordism.outFace _ _ _ h1, hflag.2.trans (congrArg (!·) h2)⟩
  image_inter_boundary :=
    (congrArg (· ∩ _) M.graph.image_turnAround).trans M.image_inter_boundary
  omega := RelativeCohomologyOne.map M.reflectComplement M.mapsTo_reflectComplement M.omega
  omega_inFace f h hf := (RelativeCohomologyOne.map_map _ _ _ _ _).trans
    (M.omega_inFace (M.reflectComplement.comp f) (M.mapsTo_reflectComplement.comp h)
      fun x ↦ (M.coe_reflectComplement (f x)).trans ((hf x).trans (M.bordism.inFace_reflect x)))
  omega_outFace f h hf := (RelativeCohomologyOne.map_map _ _ _ _ _).trans
    (M.omega_outFace (M.reflectComplement.comp f) (M.mapsTo_reflectComplement.comp h)
      fun y ↦ (M.coe_reflectComplement (f y)).trans ((hf y).trans (M.bordism.outFace_reflect y)))
  omega_meridian e γ hγ := by
    refine (congrArg (UnrolledWeightModule.weightDegree · (M.graph.strandColour e)) ?_).mpr
      (M.omega_meridian e _ (M.isMeridianLoop_turnAround e hγ))
    exact (RelativeCohomologyOne.toHomologyHom_map _ _ _ _).trans
      (congrArg _ (singularHomologyMap_loopHomologyClass _ γ))
  admissible x hx := by
    rcases M.admissible x hx with ⟨e, he, hc⟩ | ⟨γ, hγ, hm⟩
    · obtain ⟨c, hcu, hdom⟩ := M.graph.exists_curve_turnAround e
      refine Or.inl ⟨e, he, ?_⟩
      show M.graph.turnAround.curve e 0 ∈ _
      rw [hcu, sub_zero]
      rcases e with i | i
      · have hl : Continuous (M.graph.curve (Sum.inl i)) :=
          (FiberBundle.continuous_proj _ _).comp (M.graph.isFramedLinkBand.smooth i).continuous
        exact connectedComponent_eq hc ▸ (isPreconnected_range hl).subset_connectedComponent
          ⟨0, rfl⟩ ⟨c, rfl⟩
      · have hp : ContinuousOn (fun t ↦ (M.graph.edge i t).proj) (Icc 0 1) :=
          (FiberBundle.continuous_proj _ _).comp_continuousOn
            (M.graph.smooth_edge i).continuousOn
        have hcI : c ∈ Icc (0 : ℝ) 1 := by
          have h0 : c - 0 ∈ Icc (0 : ℝ) 1 := hdom (left_mem_Icc.2 zero_le_one)
          rwa [sub_zero] at h0
        exact connectedComponent_eq hc ▸ (isPreconnected_Icc.image _ hp).subset_connectedComponent
          ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩ ⟨c, hcI, rfl⟩
    · refine Or.inr ⟨M.complementReflect.comp γ, (M.coe_complementReflect (γ 1)).symm ▸ hγ,
        fun m hm' ↦ hm m (Eq.trans ?_ hm')⟩
      symm
      refine (RelativeCohomologyOne.toHomologyHom_map _ _ _ _).trans (congrArg _ ?_)
      exact (singularHomologyMap_loopHomologyClass _ _).trans
        (congrArg loopHomologyClass (M.reflectComplement_comp γ))

lemma mem_basePoints_reflect {x : M.Carrier} : x ∈ M.reflect.basePoints ↔ x ∈ M.basePoints :=
  Set.ext_iff.1 M.basePoints_bordism_reflect x

lemma mapsTo_complementReflect :
    MapsTo M.complementReflect (Subtype.val ⁻¹' M.basePoints)
      (Subtype.val ⁻¹' M.reflect.basePoints) :=
  fun _ hp ↦ M.mem_basePoints_reflect.2 hp

/-- A map to the complement of the graph pulls a class back as it does after the reflection. -/
lemma map_complementReflect {X : Type} [TopologicalSpace X] {A : Set X} (g : C(X, M.Complement))
    {B : Set M.Complement} {B' : Set ↥M.graph.turnAround.imageᶜ}
    (hB : MapsTo M.reflectComplement B' B) (h : MapsTo (M.complementReflect.comp g) A B')
    (h' : MapsTo g A B)
    (c : RelativeCohomologyOne M.Complement (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) B) :
    RelativeCohomologyOne.map (M.complementReflect.comp g) h
      (RelativeCohomologyOne.map M.reflectComplement hB c) = RelativeCohomologyOne.map g h' c :=
  (RelativeCohomologyOne.map_map _ _ _ _ _).trans
    (RelativeCohomologyOne.map_congr (M.reflectComplement_comp g) _ _ _)

variable {M}

/-- Reflection respects diffeomorphisms. -/
theorem IsDiffeomorphic.reflect {N : DecoratedCobordism S T} (h : M.IsDiffeomorphic N) :
    M.reflect.IsDiffeomorphic N.reflect := by
  obtain ⟨hw, φ, hφ, hin, hout, hg, f, hf, hfv, hm⟩ := h
  have h' : MapsTo (f.comp M.reflectComplement) (Subtype.val ⁻¹' M.reflect.basePoints)
      (Subtype.val ⁻¹' N.basePoints) := fun _ hp ↦ hf (M.mapsTo_reflectComplement hp)
  refine ⟨congrArg Neg.neg hw, φ, isOrientationPreserving_neg_neg_iff.2 hφ,
    fun x ↦ (congrArg φ (M.bordism.inFace_reflect x)).trans
      ((hin x).trans (N.bordism.inFace_reflect x).symm),
    fun y ↦ (congrArg φ (M.bordism.outFace_reflect y)).trans
      ((hout y).trans (N.bordism.outFace_reflect y).symm),
    hg.turnAround, N.complementReflect.comp (f.comp M.reflectComplement),
    fun _ hp ↦ N.mapsTo_complementReflect (h' hp),
    fun p ↦ (N.coe_complementReflect _).trans
      ((hfv _).trans (congrArg φ (M.coe_reflectComplement p))), ?_⟩
  exact (N.map_complementReflect _ N.mapsTo_reflectComplement _ h' N.omega).trans
    ((RelativeCohomologyOne.map_map M.reflectComplement _ f hf N.omega).symm.trans
      (congrArg (RelativeCohomologyOne.map M.reflectComplement _) hm))

end DecoratedCobordism

end Canon

end
