/-
Parts of disjoint unions and of cylinders.
-/
import Canon.Bordism.Cylinder
import Canon.CGP.DecoratedCobordism
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.FieldTheoryResults.RTDefect.ClassSplit.PartMaps

/-!
# Parts of disjoint unions and of cylinders

The part of a disjoint union where a locally constant function has one value is the disjoint
union of the parts of the two summands, for manifolds and, with the collars, for bordisms.  The
part of a cylinder is the cylinder over the part.

## Main definitions

* `FieldTheoryResults.RTDefect.fiberSumDiffeomorph`: fibres on a disjoint union.
* `FieldTheoryResults.RTDefect.cylinderPartDiffeomorph`: the part of a cylinder.

## Main results

* `FieldTheoryResults.RTDefect.isBordismEquiv_cylinderPartDiffeomorph`: the collars of a cylinder.
-/

open scoped Manifold ContDiff Topology
open Set Function TopologicalSpace BordismB

noncomputable section

namespace FieldTheoryResults.RTDefect

variable {K : Type*}

section Fiber

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X Y : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [TopologicalSpace Y] [ChartedSpace H Y]
  {cX : LocallyConstant X K} {cY : LocallyConstant Y K} {c : LocallyConstant (X ⊕ Y) K}
  (hl : ∀ x, c (Sum.inl x) = cX x) (hr : ∀ y, c (Sum.inr y) = cY y) (r : K)

/-- The map of the fibres on the summands into the fibre on the disjoint union. -/
def fiberSumMap : fiberOpens cX r ⊕ fiberOpens cY r → fiberOpens c r :=
  Sum.elim (fun x => ⟨Sum.inl x.1, (hl x.1).trans x.2⟩)
    fun y => ⟨Sum.inr y.1, (hr y.1).trans y.2⟩

/-- The map of the fibres on the summands is bijective. -/
theorem bijective_fiberSumMap : Bijective (fiberSumMap hl hr r) := by
  constructor
  · rintro (x | x) (y | y) h
    · exact congrArg Sum.inl (Subtype.ext (Sum.inl_injective (congrArg Subtype.val h)))
    · exact (Sum.inl_ne_inr (congrArg Subtype.val h)).elim
    · exact (Sum.inr_ne_inl (congrArg Subtype.val h)).elim
    · exact congrArg Sum.inr (Subtype.ext (Sum.inr_injective (congrArg Subtype.val h)))
  · rintro ⟨x | y, h⟩
    · exact ⟨Sum.inl ⟨x, (hl x).symm.trans h⟩, rfl⟩
    · exact ⟨Sum.inr ⟨y, (hr y).symm.trans h⟩, rfl⟩

/-- The map of the fibres on the summands is a local diffeomorphism. -/
theorem isLocalDiffeomorph_fiberSumMap : IsLocalDiffeomorph I I ∞ (fiberSumMap hl hr r) :=
  isLocalDiffeomorph_sum_iff.2
    ⟨fun _ => isLocalDiffeomorphAt_restrict_of_eq continuous_inl (fun _ => rfl)
        (isLocalDiffeomorphAt_inl _),
      fun _ => isLocalDiffeomorphAt_restrict_of_eq continuous_inr (fun _ => rfl)
        (isLocalDiffeomorphAt_inr _)⟩

/-- **The fibre on a disjoint union is the disjoint union of the fibres.** -/
def fiberSumDiffeomorph :
    (fiberOpens cX r ⊕ fiberOpens cY r) ≃ₘ^∞⟮I, I⟯ fiberOpens c r :=
  (isLocalDiffeomorph_fiberSumMap (I := I) hl hr r).diffeomorphOfBijective
    (bijective_fiberSumMap hl hr r)

/-- On the first summand the identification is the inclusion. -/
@[simp]
theorem fiberSumDiffeomorph_inl (x : fiberOpens cX r) :
    (fiberSumDiffeomorph (I := I) hl hr r (Sum.inl x) : X ⊕ Y) = Sum.inl x.1 :=
  rfl

/-- On the second summand the identification is the inclusion. -/
@[simp]
theorem fiberSumDiffeomorph_inr (y : fiberOpens cY r) :
    (fiberSumDiffeomorph (I := I) hl hr r (Sum.inr y) : X ⊕ Y) = Sum.inr y.1 :=
  rfl

/-- The identification of the fibres keeps the orientations. -/
theorem preserves_fiberSumDiffeomorph [IsManifold I ∞ X] [IsManifold I ∞ Y]
    (o : Manifold.Orientation I X) (o' : Manifold.Orientation I Y) :
    ((o.restrictOpens (fiberOpens cX r)).sum (o'.restrictOpens (fiberOpens cY r))).Preserves
      ((o.sum o').restrictOpens (fiberOpens c r)) (fiberSumDiffeomorph (I := I) hl hr r) :=
  (Manifold.Orientation.preserves_sum_iff _ _ _ _).2
    ⟨fun _ => preservesAt_restrict_of_eq continuous_inl (fun _ => rfl) (isLocalDiffeomorphAt_inl _)
        (Manifold.Orientation.preserves_inl o o' _),
      fun _ => preservesAt_restrict_of_eq continuous_inr (fun _ => rfl) (isLocalDiffeomorphAt_inr _)
        (Manifold.Orientation.preserves_inr o o' _)⟩

end Fiber

variable {m : ℕ}

section Union

variable {M N M' N' : ClosedOrientedManifold m} {W : BordismB M N} {W' : BordismB M' N'}
  {cW : LocallyConstant W.carrier K} {cW' : LocallyConstant W'.carrier K}
  {c : LocallyConstant (W.sum W').carrier K}
  {cM : LocallyConstant M.carrier K} {cN : LocallyConstant N.carrier K}
  {cM' : LocallyConstant M'.carrier K} {cN' : LocallyConstant N'.carrier K}
  {cs : LocallyConstant (M.sum M').carrier K} {ct : LocallyConstant (N.sum N').carrier K}
  (hM : ∀ x, cW (W.inEnd x) = cM x) (hN : ∀ y, cW (W.outEnd y) = cN y)
  (hM' : ∀ x, cW' (W'.inEnd x) = cM' x) (hN' : ∀ y, cW' (W'.outEnd y) = cN' y)
  (hs : ∀ x, c ((W.sum W').inEnd x) = cs x) (ht : ∀ y, c ((W.sum W').outEnd y) = ct y)
  (hl : ∀ w, c (Sum.inl w) = cW w) (hr : ∀ w, c (Sum.inr w) = cW' w)
  (hsl : ∀ x, cs (Sum.inl x) = cM x) (hsr : ∀ x, cs (Sum.inr x) = cM' x)
  (htl : ∀ y, ct (Sum.inl y) = cN y) (htr : ∀ y, ct (Sum.inr y) = cN' y) (r : K)

end Union

section Cylinder

variable (M : ClosedOrientedManifold m) (cM : LocallyConstant M.carrier K)
  {c : LocallyConstant (cylinder M).carrier K} (hin : ∀ x, c ((cylinder M).inEnd x) = cM x)
  (hout : ∀ x, c ((cylinder M).outEnd x) = cM x)

include hin in
/-- A function on a cylinder has everywhere the value at the foot. -/
theorem apply_cylinder_eq (w : (cylinder M).carrier) :
    c w = cM (cylinderDiffeomorph M w).2 := by
  have hc : IsLocallyConstant fun s : Icc (0 : ℝ) 1 =>
      c ((cylinderDiffeomorph M).symm (s, (cylinderDiffeomorph M w).2)) :=
    c.isLocallyConstant.comp_continuous
      ((cylinderDiffeomorph M).symm.continuous.comp (continuous_id.prodMk continuous_const))
  have h := hc.apply_eq_of_preconnectedSpace (cylinderDiffeomorph M w).1 ⟨0, by simp⟩
  rw [Prod.mk.eta, Diffeomorph.symm_apply_apply] at h
  rw [h, ← hin]
  exact congrArg c (congrArg (cylinderDiffeomorph M).symm
    (Prod.ext (Subtype.ext ((cylinderInCollar_fst_eq_zero_iff (X := M.carrier)
      (Manifold.halfLineMk 0, (cylinderDiffeomorph M w).2)).2
        (Manifold.halfLineCoord_mk_of_nonneg le_rfl)).symm) rfl))

variable {M cM} (r : K)

/-- The part of a cylinder where the function has one value, as the cylinder over the part. -/
def cylinderPartDiffeomorph :
    (bordismPart (cylinder M) c hin hout r).carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯
      (cylinder (manifoldPart M cM r)).carrier where
  toFun w := (cylinderDiffeomorph (manifoldPart M cM r)).symm ((cylinderDiffeomorph M w.1).1,
    ⟨(cylinderDiffeomorph M w.1).2, (apply_cylinder_eq M cM hin w.1).symm.trans w.2⟩)
  invFun v := ⟨(cylinderDiffeomorph M).symm ((cylinderDiffeomorph (manifoldPart M cM r) v).1,
      (cylinderDiffeomorph (manifoldPart M cM r) v).2.1),
    (apply_cylinder_eq M cM hin _).trans ((cylinderDiffeomorph (manifoldPart M cM r) v).2.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := (cylinderDiffeomorph (manifoldPart M cM r)).symm.contMDiff.comp
    (((contMDiff_fst.comp (cylinderDiffeomorph M).contMDiff).comp contMDiff_subtype_val).prodMk
      (Manifold.contMDiff_opens_iff.2
        ((contMDiff_snd.comp (cylinderDiffeomorph M).contMDiff).comp contMDiff_subtype_val)))
  contMDiff_invFun := Manifold.contMDiff_opens_iff.2
    ((cylinderDiffeomorph M).symm.contMDiff.comp
      ((contMDiff_fst.comp (cylinderDiffeomorph _).contMDiff).prodMk
        (contMDiff_subtype_val.comp (contMDiff_snd.comp (cylinderDiffeomorph _).contMDiff))))

/-- **The part of a cylinder is the cylinder over the part**, with its collars. -/
theorem isBordismEquiv_cylinderPartDiffeomorph :
    CGP.IsBordismEquiv (bordismPart (cylinder M) c hin hout r) (cylinder (manifoldPart M cM r))
      (cylinderPartDiffeomorph hin hout r) := by
  refine ⟨fun w => ?_, ⟨1, one_pos, fun p _ => rfl⟩, ⟨1, one_pos, fun p _ => rfl⟩⟩
  let e := cylinderPartDiffeomorph hin hout r
  let f : (cylinder (manifoldPart M cM r)).carrier → (cylinder M).carrier := fun v =>
    (cylinderDiffeomorph M).symm (Prod.map id (manifoldPartIncl M cM r)
      (cylinderDiffeomorph (manifoldPart M cM r) v))
  have hd : MDifferentiable ((𝓡∂ 1).prod (𝓡 m)) ((𝓡∂ 1).prod (𝓡 m))
      (Prod.map id (manifoldPartIncl M cM r) :
        Icc (0 : ℝ) 1 × (manifoldPart M cM r).carrier → Icc (0 : ℝ) 1 × M.carrier) :=
    mdifferentiable_id.prodMap ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero)
  have h₀ := Manifold.Orientation.Preserves.prodMap (o₁ := Manifold.Orientation.icc (0 : ℝ) 1)
    (fun t => (Manifold.Orientation.icc (0 : ℝ) 1).preservesAt_id t)
    (preserves_manifoldPartIncl M cM r) mdifferentiable_id
    ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero)
  have hf : (cylinder (manifoldPart M cM r)).orientation.Preserves (cylinder M).orientation f :=
    fun v => Manifold.Orientation.PreservesAt.comp (g := (cylinderDiffeomorph M).symm)
      (Manifold.ModelChange.preserves_equiv (M := Icc (0 : ℝ) 1 × M.carrier) _ _ _ _)
      (Manifold.Orientation.PreservesAt.comp (h₀ _)
        (Manifold.ModelChange.preserves_equiv_symm
          (M := Icc (0 : ℝ) 1 × (manifoldPart M cM r).carrier) _ _ _ v) (hd _)
        ((cylinderDiffeomorph _).mdifferentiable (by simp) _))
      ((cylinderDiffeomorph M).symm.mdifferentiable (by simp) _)
      ((hd _).comp v ((cylinderDiffeomorph _).mdifferentiable (by simp) v))
  refine Manifold.Orientation.PreservesAt.of_comp_left (g := f) (hf _) ?_
    (((contMDiff_subtype_val (n := 1)).comp
      (e.symm.contMDiff.of_le (by simp))).mdifferentiable one_ne_zero _)
    (e.mdifferentiable (by simp) _)
  exact (cylinder M).orientation.restrictOpens_preserves _ w

end Cylinder

end FieldTheoryResults.RTDefect

end
