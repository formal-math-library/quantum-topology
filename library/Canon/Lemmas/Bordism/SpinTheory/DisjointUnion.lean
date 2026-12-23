/-
Disjoint unions of spin surfaces and of classes of spin bordisms.
-/
import Canon.Lemmas.Bordism.SpinTheory.CylinderMap
import Canon.Lemmas.Supplements.SpinP1.DisjointUnion

/-!
# Disjoint unions in the spin bordism category

The disjoint union of two spin surfaces has one spin structure that restricts exactly to those of
the two parts, and the canonical diffeomorphisms of disjoint unions carry these structures to each
other.

## Main definitions

* `BordismB.SpinSurface.union`: the disjoint union of spin surfaces.
* `BordismB.SpinSurface.Diffeo.sumAssoc` and its like: the canonical diffeomorphisms.
-/

open Set Manifold Manifold.OrientedFrameBundle Module Topology
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

namespace SpinSurface

instance : IsEmpty SpinSurface.empty.surface.carrier :=
  ExtendedSurface.isEmpty_surface_empty

variable {S T U S' T' X : SpinSurface}

variable (S T) in
/-- The **disjoint union of two spin surfaces**. -/
abbrev union : SpinSurface :=
  ⟨S.surface.sum T.surface, (exists_sum S T).choose⟩

variable (S T) in
/-- The spin structure of a disjoint union restricts to that of the first part. -/
theorem isPullback_inl : S.spin.IsPullback (M' := (S.surface.sum T.surface).carrier) Sum.inl
    (S.union T).spin univ :=
  (exists_sum S T).choose_spec.1

variable (S T) in
/-- The spin structure of a disjoint union restricts to that of the second part. -/
theorem isPullback_inr : T.spin.IsPullback (M' := (S.surface.sum T.surface).carrier) Sum.inr
    (S.union T).spin univ :=
  (exists_sum S T).choose_spec.2

/-- A map of a disjoint union carries the spin structure if its restrictions to the two parts do. -/
theorem isPullback_union {f : (S.surface.sum T.surface).carrier → X.surface.carrier}
    (hf : (S.surface.sum T.surface).orientation.Preserves X.surface.orientation f)
    (hc : ContMDiff (𝓡 2) (𝓡 2) 1 f) (h₁ : S.spin.IsPullback (f ∘ Sum.inl) X.spin univ)
    (h₂ : T.spin.IsPullback (f ∘ Sum.inr) X.spin univ) :
    (S.union T).spin.IsPullback f X.spin univ := by
  have hl := Orientation.preserves_inl S.surface.orientation T.surface.orientation
  have hr := Orientation.preserves_inr S.surface.orientation T.surface.orientation
  have hτ := RigidSpinStructure.isPullback_comap hf hc X.spin
  have h₁' := RigidSpinStructure.IsPullback.of_comp hl hf ContMDiff.inl hc h₁ hτ
  have h₂' := RigidSpinStructure.IsPullback.of_comp hr hf ContMDiff.inr hc h₂ hτ
  have e : (S.union T).spin = .comap hf hc X.spin :=
    (existsUnique_comap_of_disjoint hl hr ContMDiff.inl ContMDiff.inr .inl .inr
      range_inl_union_range_inr range_inl_inter_range_inr S.spin T.spin).unique
      ⟨(isPullback_inl S T).comap_eq hl ContMDiff.inl,
        (isPullback_inr S T).comap_eq hr ContMDiff.inr⟩
      ⟨h₁'.comap_eq hl ContMDiff.inl, h₂'.comap_eq hr ContMDiff.inr⟩
  exact e ▸ hτ

namespace Diffeo

/-- The disjoint union of two diffeomorphisms of spin surfaces. -/
def sumCongr (f : S.Diffeo S') (g : T.Diffeo T') : (S.union T).Diffeo (S'.union T') where
  toDiffeomorph := ClosedOrientedManifold.sumCongr f.toDiffeomorph g.toDiffeomorph
  preserves := ClosedOrientedManifold.preserves_sumCongr f.preserves g.preserves
  isPullback := isPullback_union (X := S'.union T')
    (ClosedOrientedManifold.preserves_sumCongr f.preserves g.preserves)
    ((ClosedOrientedManifold.sumCongr f.toDiffeomorph g.toDiffeomorph).contMDiff.of_le (by simp))
    (RigidSpinStructure.IsPullback.comp_univ (M'' := (S'.surface.sum T'.surface).carrier)
      (g := Sum.inl) f.preserves (Orientation.preserves_inl _ _)
      (f.toDiffeomorph.contMDiff.of_le (by simp)) ContMDiff.inl f.isPullback (isPullback_inl S' T'))
    (RigidSpinStructure.IsPullback.comp_univ (M'' := (S'.surface.sum T'.surface).carrier)
      (g := Sum.inr) g.preserves (Orientation.preserves_inr _ _)
      (g.toDiffeomorph.contMDiff.of_le (by simp)) ContMDiff.inr g.isPullback (isPullback_inr S' T'))

variable (S T) in
/-- The exchange of the parts of a disjoint union. -/
def sumComm : (S.union T).Diffeo (T.union S) where
  toDiffeomorph := ClosedOrientedManifold.sumComm S.surface T.surface
  preserves := ClosedOrientedManifold.preserves_sumComm _ _
  isPullback := isPullback_union (X := T.union S) (ClosedOrientedManifold.preserves_sumComm _ _)
    ((ClosedOrientedManifold.sumComm S.surface T.surface).contMDiff.of_le (by simp))
    (isPullback_inr T S) (isPullback_inl T S)

variable (S T U) in
/-- The change of brackets in a disjoint union. -/
def sumAssoc : ((S.union T).union U).Diffeo (S.union (T.union U)) where
  toDiffeomorph := ClosedOrientedManifold.sumAssoc S.surface T.surface U.surface
  preserves := ClosedOrientedManifold.preserves_sumAssoc _ _ _
  isPullback := by
    have hc : ContMDiff (𝓡 2) (𝓡 2) 1
        (ClosedOrientedManifold.sumAssoc S.surface T.surface U.surface) :=
      (ClosedOrientedManifold.sumAssoc S.surface T.surface U.surface).contMDiff.of_le (by simp)
    have h := ClosedOrientedManifold.preserves_sumAssoc S.surface T.surface U.surface
    have hr : (T.surface.sum U.surface).orientation.Preserves
        (S.surface.sum (T.surface.sum U.surface)).orientation Sum.inr :=
      Orientation.preserves_inr _ _
    have h₁ := RigidSpinStructure.IsPullback.comp_univ (o' := (T.surface.sum U.surface).orientation)
      (Orientation.preserves_inl _ _) hr ContMDiff.inl ContMDiff.inr (isPullback_inl T U)
      (isPullback_inr S (T.union U))
    have h₂ := RigidSpinStructure.IsPullback.comp_univ (o' := (T.surface.sum U.surface).orientation)
      (Orientation.preserves_inr _ _) hr ContMDiff.inr ContMDiff.inr (isPullback_inr T U)
      (isPullback_inr S (T.union U))
    exact isPullback_union (S := S.union T) (X := S.union (T.union U)) h hc
      (isPullback_union (X := S.union (T.union U)) (h.comp (Orientation.preserves_inl _ _)
        (hc.mdifferentiable one_ne_zero) (ContMDiff.inl.mdifferentiable one_ne_zero))
        (hc.comp ContMDiff.inl) (isPullback_inl S (T.union U)) h₁) h₂

variable (S) in
/-- The left unit diffeomorphism. -/
def emptySum : (SpinSurface.empty.union S).Diffeo S where
  toDiffeomorph := ClosedOrientedManifold.emptySum S.surface
  preserves := ClosedOrientedManifold.preserves_emptySum _
  isPullback := isPullback_union (S := SpinSurface.empty)
    (ClosedOrientedManifold.preserves_emptySum _)
    ((ClosedOrientedManifold.emptySum S.surface).contMDiff.of_le (by simp))
    ⟨fun _ => 1, fun _ _ => rfl, fun p _ _ => isEmptyElim p.1.1⟩ S.spin.isPullback_refl

variable (S) in
/-- The right unit diffeomorphism. -/
def sumEmpty : (S.union SpinSurface.empty).Diffeo S where
  toDiffeomorph := ClosedOrientedManifold.sumEmpty S.surface
  preserves := ClosedOrientedManifold.preserves_sumEmpty _
  isPullback := isPullback_union (T := SpinSurface.empty)
    (ClosedOrientedManifold.preserves_sumEmpty _)
    ((ClosedOrientedManifold.sumEmpty S.surface).contMDiff.of_le (by simp))
    S.spin.isPullback_refl ⟨fun _ => 1, fun _ _ => rfl, fun p _ _ => isEmptyElim p.1.1⟩

end Diffeo

end SpinSurface

namespace SpinBordism

open Supplements.SpinP1 (isPullback_of_summands spin_isPullback_sumMap)

variable {S T S' T' : SpinSurface}

/-- The **disjoint union of two spin bordisms**. -/
def union (W : SpinBordism S T) (W' : SpinBordism S' T') :
    SpinBordism (S.union S') (T.union T') :=
  have h := W.exists_sum W' (S.exists_sum S').choose_spec (T.exists_sum T').choose_spec
  ⟨W.toBordismB.sum W'.toBordismB, h.choose, h.choose_spec.1, h.choose_spec.2.1⟩

/-- The spin structure of a disjoint union restricts to that of the first part. -/
theorem isPullback_inl (W : SpinBordism S T) (W' : SpinBordism S' T') :
    W.spin.IsPullback (M' := (W.union W').toBordismB.carrier) Sum.inl (W.union W').spin univ :=
  (W.exists_sum W' (S.exists_sum S').choose_spec (T.exists_sum T').choose_spec).choose_spec.2.2.1

/-- The spin structure of a disjoint union restricts to that of the second part. -/
theorem isPullback_inr (W : SpinBordism S T) (W' : SpinBordism S' T') :
    W'.spin.IsPullback (M' := (W.union W').toBordismB.carrier) Sum.inr (W.union W').spin univ :=
  (W.exists_sum W' (S.exists_sum S').choose_spec (T.exists_sum T').choose_spec).choose_spec.2.2.2

/-- A map of a disjoint union carries the spin structure, relative to the frames of the ends, if its
restrictions to the two parts do. -/
theorem isPullback_union (W : SpinBordism S T) (W' : SpinBordism S' T')
    {M N : ClosedOrientedManifold 2} {Y : BordismB M N}
    {ψ : (W.toBordismB.sum W'.toBordismB).carrier → Y.carrier}
    (hψ : (W.toBordismB.sum W'.toBordismB).orientation.Preserves Y.orientation ψ)
    (hc : ContMDiff (𝓡∂ 3) (𝓡∂ 3) 1 ψ) {r : RigidSpinStructure Y.orientation}
    (h : W.spin.IsPullback (ψ ∘ Sum.inl) r W.toBordismB.endFrames)
    (h' : W'.spin.IsPullback (ψ ∘ Sum.inr) r W'.toBordismB.endFrames) :
    (W.union W').spin.IsPullback ψ r (W.toBordismB.sum W'.toBordismB).endFrames :=
  isPullback_of_summands W W' hψ hc ((W.isPullback_inl W').mono (subset_univ _))
    ((W.isPullback_inr W').mono (subset_univ _)) h h'

/-- The disjoint union of two maps of spin bordisms carries the spin structures if both do. -/
theorem isPullback_sumMap {X Y X' Y' : SpinSurface} {V : SpinBordism X Y} {V' : SpinBordism X' Y'}
    (W : SpinBordism S T) (W' : SpinBordism S' T')
    {j : W.toBordismB.carrier → V.toBordismB.carrier}
    {j' : W'.toBordismB.carrier → V'.toBordismB.carrier}
    (hj : W.toBordismB.orientation.Preserves V.toBordismB.orientation j)
    (hj' : W'.toBordismB.orientation.Preserves V'.toBordismB.orientation j')
    (hc : ContMDiff (𝓡∂ 3) (𝓡∂ 3) 1 j) (hc' : ContMDiff (𝓡∂ 3) (𝓡∂ 3) 1 j')
    (h : W.spin.IsPullback j V.spin W.toBordismB.endFrames)
    (h' : W'.spin.IsPullback j' V'.spin W'.toBordismB.endFrames) :
    (W.union W').spin.IsPullback (M' := (V.union V').toBordismB.carrier) (Sum.map j j')
      (V.union V').spin (W.union W').toBordismB.endFrames :=
  spin_isPullback_sumMap W W' hj hj' hc hc' ((W.isPullback_inl W').mono (subset_univ _))
    ((W.isPullback_inr W').mono (subset_univ _)) (V.isPullback_inl V') (V.isPullback_inr V') h h'
    (fun _ _ => trivial) fun _ _ => trivial

end SpinBordism

end BordismB
