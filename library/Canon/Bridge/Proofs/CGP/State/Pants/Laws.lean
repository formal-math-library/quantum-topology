import Canon.Bridge.Proofs.CGP.State.Pants.Conjugate

/-!
# The laws of the image of pants

A transport of surfaces and cobordisms that respects composites, disjoint sums and relabellings,
and takes the two iterated pants, the pants with a ball in a hole and the snakes to cobordisms that
act alike up to the scalars of the theory, gives, read between grading spheres through mutually
inverse adaptors, cobordisms that act as pants times a normalised cocycle of degrees.

## Main definitions

* `Canon.CobordismTransport`: the transports.

## Main results

* `Canon.CobordismTransport.exists_pantsScalar`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

open DecoratedCobordism DecoratedSurface IsStatePairing

variable {r : ℕ} [r.AtLeastTwo]

variable (r) in
/-- A transport of decorated surfaces and cobordisms that respects diffeomorphisms, composites,
identity cylinders, relabellings and, through relabellings `pair` and `empty`, disjoint sums. -/
structure CobordismTransport where
  /-- The image of a surface. -/
  obj : DecoratedSurface r → DecoratedSurface r
  /-- The image of a cobordism. -/
  map : ∀ {S T : DecoratedSurface r}, DecoratedCobordism S T → DecoratedCobordism (obj S) (obj T)
  map_isDiffeomorphic : ∀ {S T} {M N : DecoratedCobordism S T}, M.IsDiffeomorphic N →
    (map M).IsDiffeomorphic (map N)
  map_isComposite : ∀ {S T U} {M : DecoratedCobordism S T} {N : DecoratedCobordism T U} {K},
    IsComposite M N K → IsComposite (map M) (map N) (map K)
  map_identity : ∀ S, (map S.identityCylinder).IsDiffeomorphic (obj S).identityCylinder
  /-- The image of a relabelling. -/
  mapLabel : ∀ {S T : DecoratedSurface r}, Relabelling S T → Relabelling (obj S) (obj T)
  map_relabelIn : ∀ {R S T} (M : DecoratedCobordism S T) (L : Relabelling R S),
    (map (M.relabelIn L)).IsDiffeomorphic ((map M).relabelIn (mapLabel L))
  map_relabel : ∀ {R S T} (M : DecoratedCobordism R S) (L : Relabelling S T),
    (map (M.relabel L)).IsDiffeomorphic ((map M).relabel (mapLabel L))
  /-- The image of a disjoint union. -/
  pair : ∀ S T, Relabelling ((obj S).disjointUnion (obj T)) (obj (S.disjointUnion T))
  /-- The image of the empty surface. -/
  empty : Relabelling (DecoratedSurface.empty r) (obj (DecoratedSurface.empty r))
  map_disjointSum : ∀ {S T S' T'} (M : DecoratedCobordism S T) (N : DecoratedCobordism S' T'),
    ((map (M.disjointSum N)).relabelIn (pair S S')).IsDiffeomorphic
      (((map M).disjointSum (map N)).relabel (pair T T'))
  pair_sumAssoc : ∀ R S T x,
    ((((pair R S).sum (Relabelling.refl (obj T))).trans (pair (R.disjointUnion S) T)).trans
        (mapLabel (Relabelling.sumAssoc R S T))).toDiffeomorph x =
      ((Relabelling.sumAssoc (obj R) (obj S) (obj T)).trans
        (((Relabelling.refl (obj R)).sum (pair S T)).trans
          (pair R (S.disjointUnion T)))).toDiffeomorph x
  pair_sumAssoc_symm : ∀ R S T x,
    ((pair R (S.disjointUnion T)).trans
        (mapLabel (Relabelling.sumAssoc R S T).symm)).toDiffeomorph
      ((((Relabelling.refl (obj R)).sum (pair S T))).toDiffeomorph x) =
      ((Relabelling.sumAssoc (obj R) (obj S) (obj T)).symm.trans
        (((pair R S).sum (Relabelling.refl (obj T))).trans
          (pair (R.disjointUnion S) T))).toDiffeomorph x
  pair_sumEmpty_symm : ∀ S x,
    (mapLabel (Relabelling.sumEmpty S (DecoratedSurface.empty r)).symm).toDiffeomorph x =
      ((Relabelling.sumEmpty (obj S) (DecoratedSurface.empty r)).symm.trans
        (((Relabelling.refl (obj S)).sum empty).trans
          (pair S (DecoratedSurface.empty r)))).toDiffeomorph x
  pair_ofEmptyLeft : ∀ S x,
    (mapLabel (Relabelling.ofEmptyLeft (DecoratedSurface.empty r) S)).toDiffeomorph x =
      ((Relabelling.ofEmptyLeft (DecoratedSurface.empty r) (obj S)).trans
        ((empty.sum (Relabelling.refl (obj S))).trans
          (pair (DecoratedSurface.empty r) S))).toDiffeomorph x

namespace ActsClass

variable {P : StatePairing r} {hr : ¬ 4 ∣ r} {hP : IsStatePairing P}
  {R S T R' S' T' : DecoratedSurface r}

theorem label_congr {L L' : Relabelling S T} (h : ∀ x, L.toDiffeomorph x = L'.toDiffeomorph x) :
    label hr hP L = label hr hP L' := by
  rw [← comp_one (label hr hP L), ← comp_one (label hr hP L'), one, ← mk_relabelIn,
    ← mk_relabelIn]
  exact sound (isDiffeomorphic_relabelIn_congr _ h)

theorem label_refl : label hr hP (Relabelling.refl S) = one hr hP S :=
  label_eq_one _ fun _ ↦ rfl

theorem label_sum (L : Relabelling S T) (L' : Relabelling S' T') :
    ActsClass.sum (label hr hP L) (label hr hP L') = label hr hP (L.sum L') := by
  have h : label hr hP (L.sum L') = mk hr hP
      ((S.identityCylinder.disjointSum S'.identityCylinder).relabel (L.sum L')) :=
    sound ((isDisjointUnion_identityCylinder S S').isDiffeomorphic_disjointSum.relabel _)
  rw [h]
  exact sound (isDiffeomorphic_disjointSum_relabel _ L _ L')

end ActsClass

namespace CobordismTransport

open ActsClass

variable {P : StatePairing r} {hr : ¬ 4 ∣ r} {hP : IsStatePairing P}
  {F : CobordismTransport r} {R S T S' T' : DecoratedSurface r}

variable (hr hP F) in
/-- The class of the image of a cobordism. -/
def cls (M : DecoratedCobordism S T) : ActsClass hr hP (F.obj S) (F.obj T) :=
  ActsClass.mk hr hP (F.map M)

theorem cls_composite {M : DecoratedCobordism R S} {N : DecoratedCobordism S T} {K}
    (h : IsComposite M N K) : cls hr hP F K = cls hr hP F M * cls hr hP F N :=
  mk_composite (F.map_isComposite h)

theorem cls_identity : cls hr hP F S.identityCylinder = one hr hP (F.obj S) :=
  sound (F.map_identity S)

theorem cls_relabelIn (M : DecoratedCobordism S T) (L : Relabelling R S) :
    cls hr hP F (M.relabelIn L) = label hr hP (F.mapLabel L) * cls hr hP F M :=
  (sound (F.map_relabelIn M L)).trans (mk_relabelIn _ _)

theorem cls_relabel (M : DecoratedCobordism R S) (L : Relabelling S T) :
    cls hr hP F (M.relabel L) = cls hr hP F M * label hr hP (F.mapLabel L) :=
  (sound (F.map_relabel M L)).trans (mk_relabel _ _)

theorem label_pair_comp_cls (M : DecoratedCobordism S T) (N : DecoratedCobordism S' T') :
    label hr hP (F.pair S S') * cls hr hP F (M.disjointSum N) =
      ActsClass.sum (cls hr hP F M) (cls hr hP F N) * label hr hP (F.pair T T') :=
  ((mk_relabelIn _ _).symm.trans (sound (F.map_disjointSum M N))).trans (mk_relabel _ _)

theorem label_pair_sumAssoc (R S T : DecoratedSurface r) :
    ActsClass.sum (label hr hP (F.pair R S)) (one hr hP (F.obj T)) *
        label hr hP (F.pair (R.disjointUnion S) T) *
        label hr hP (F.mapLabel (Relabelling.sumAssoc R S T)) =
      label hr hP (Relabelling.sumAssoc (F.obj R) (F.obj S) (F.obj T)) *
        (ActsClass.sum (one hr hP (F.obj R)) (label hr hP (F.pair S T)) *
          label hr hP (F.pair R (S.disjointUnion T))) := by
  simp only [← label_refl, label_sum, label_comp_label]
  exact label_congr (F.pair_sumAssoc R S T)

theorem label_pair_sumAssoc_symm (R S T : DecoratedSurface r) :
    ActsClass.sum (one hr hP (F.obj R)) (label hr hP (F.pair S T)) *
        label hr hP (F.pair R (S.disjointUnion T)) *
        label hr hP (F.mapLabel (Relabelling.sumAssoc R S T).symm) =
      label hr hP (Relabelling.sumAssoc (F.obj R) (F.obj S) (F.obj T)).symm *
        (ActsClass.sum (label hr hP (F.pair R S)) (one hr hP (F.obj T)) *
          label hr hP (F.pair (R.disjointUnion S) T)) := by
  simp only [← label_refl, label_sum, label_comp_label]
  exact label_congr fun x ↦ F.pair_sumAssoc_symm R S T x

theorem label_pair_sumEmpty (S : DecoratedSurface r) :
    label hr hP (F.mapLabel (Relabelling.sumEmpty S (DecoratedSurface.empty r)).symm) =
      label hr hP (Relabelling.sumEmpty (F.obj S) (DecoratedSurface.empty r)).symm *
        (ActsClass.sum (one hr hP (F.obj S)) (label hr hP F.empty) *
          label hr hP (F.pair S (DecoratedSurface.empty r))) := by
  simp only [← label_refl, label_sum, label_comp_label]
  exact label_congr (F.pair_sumEmpty_symm S)

theorem label_pair_ofEmptyLeft (S : DecoratedSurface r) :
    label hr hP (F.mapLabel (Relabelling.ofEmptyLeft (DecoratedSurface.empty r) S)) =
      label hr hP (Relabelling.ofEmptyLeft (DecoratedSurface.empty r) (F.obj S)) *
        (ActsClass.sum (label hr hP F.empty) (one hr hP (F.obj S)) *
          label hr hP (F.pair (DecoratedSurface.empty r) S)) := by
  simp only [← label_refl, label_sum, label_comp_label]
  exact label_congr (F.pair_ofEmptyLeft S)

/-- Images of iterated pants that act alike make the image of pants associative. -/
theorem image_assoc {S₁ S₂ S₃ S₁₂ S₂₃ S₀ : DecoratedSurface r}
    {Q₁ : DecoratedCobordism (S₁.disjointUnion S₂) S₁₂}
    {Q₂ : DecoratedCobordism (S₁₂.disjointUnion S₃) S₀}
    {Q₁' : DecoratedCobordism (S₂.disjointUnion S₃) S₂₃}
    {Q₂' : DecoratedCobordism (S₁.disjointUnion S₂₃) S₀} {R R'}
    (hR : IsComposite (Q₁.disjointSum S₃.identityCylinder) Q₂ R)
    (hR' : IsComposite (S₁.identityCylinder.disjointSum Q₁') Q₂' R')
    (h : cls hr hP F R = cls hr hP F (R'.relabelIn (Relabelling.sumAssoc S₁ S₂ S₃))) :
    ActsClass.sum (label hr hP (F.pair S₁ S₂) * cls hr hP F Q₁) (one hr hP (F.obj S₃)) *
        (label hr hP (F.pair S₁₂ S₃) * cls hr hP F Q₂) =
      label hr hP (Relabelling.sumAssoc (F.obj S₁) (F.obj S₂) (F.obj S₃)) *
        (ActsClass.sum (one hr hP (F.obj S₁)) (label hr hP (F.pair S₂ S₃) * cls hr hP F Q₁') *
          (label hr hP (F.pair S₁ S₂₃) * cls hr hP F Q₂')) := by
  have e₁ : ActsClass.sum (label hr hP (F.pair S₁ S₂) * cls hr hP F Q₁) (one hr hP (F.obj S₃)) *
      (label hr hP (F.pair S₁₂ S₃) * cls hr hP F Q₂) =
      ActsClass.sum (label hr hP (F.pair S₁ S₂)) (one hr hP (F.obj S₃)) *
        label hr hP (F.pair (S₁.disjointUnion S₂) S₃) * cls hr hP F R := by
    rw [cls_composite hR, ← comp_assoc _ (cls hr hP F (Q₁.disjointSum S₃.identityCylinder)),
      comp_assoc (ActsClass.sum (label hr hP (F.pair S₁ S₂)) _), label_pair_comp_cls, cls_identity,
      ← comp_assoc, ← comp_assoc, sum_comp, one_comp]
  have e₂ : ActsClass.sum (one hr hP (F.obj S₁)) (label hr hP (F.pair S₂ S₃) * cls hr hP F Q₁') *
      (label hr hP (F.pair S₁ S₂₃) * cls hr hP F Q₂') =
      ActsClass.sum (one hr hP (F.obj S₁)) (label hr hP (F.pair S₂ S₃)) *
        label hr hP (F.pair S₁ (S₂.disjointUnion S₃)) * cls hr hP F R' := by
    rw [cls_composite hR', ← comp_assoc _ (cls hr hP F (S₁.identityCylinder.disjointSum Q₁')),
      comp_assoc (ActsClass.sum (one hr hP (F.obj S₁)) (label hr hP (F.pair S₂ S₃))),
      label_pair_comp_cls,
      cls_identity, ← comp_assoc, ← comp_assoc, sum_comp, one_comp]
  rw [e₁, e₂, h, cls_relabelIn, ← comp_assoc, label_pair_sumAssoc]
  simp only [comp_assoc]

/-- An image of pants with a ball in a hole that acts as the cylinder makes the image of the ball a
unit. -/
theorem image_unit {S₁ S₀ : DecoratedSurface r}
    {Bu : DecoratedCobordism (DecoratedSurface.empty r) S₀}
    {Q : DecoratedCobordism (S₁.disjointUnion S₀) S₁} {R}
    (hR : IsComposite (S₁.identityCylinder.disjointSum Bu) Q R)
    (h : cls hr hP F (R.relabelIn
      (Relabelling.sumEmpty S₁ (DecoratedSurface.empty r)).symm) = one hr hP (F.obj S₁)) :
    label hr hP (Relabelling.sumEmpty (F.obj S₁) (DecoratedSurface.empty r)).symm *
      (ActsClass.sum (one hr hP (F.obj S₁)) (label hr hP F.empty * cls hr hP F Bu) *
        (label hr hP (F.pair S₁ S₀) * cls hr hP F Q)) = one hr hP (F.obj S₁) := by
  refine Eq.trans ?_ h
  rw [cls_relabelIn, label_pair_sumEmpty, cls_composite hR]
  simp only [← comp_assoc]
  rw [comp_assoc _ (label hr hP (F.pair S₁ (DecoratedSurface.empty r))), label_pair_comp_cls,
    cls_identity]
  simp only [← comp_assoc]
  rw [comp_assoc _ (ActsClass.sum (one hr hP (F.obj S₁)) (label hr hP F.empty)), sum_comp, one_comp]

/-- An image of a snake that acts as a multiple of the image of the cylinder is a snake. -/
theorem image_snake {S₁ S₂ S₀ : DecoratedSurface r}
    {Q : DecoratedCobordism (S₁.disjointUnion S₂) S₀}
    {C : DecoratedCobordism S₀ (DecoratedSurface.empty r)}
    {E : DecoratedCobordism (DecoratedSurface.empty r) (S₂.disjointUnion S₁)} {R S} {a : ℂ}
    (hR : IsComposite Q C R)
    (hS : IsComposite ((S₁.identityCylinder.disjointSum E).relabelIn
        (Relabelling.sumEmpty S₁ (DecoratedSurface.empty r)).symm)
      ((R.disjointSum S₁.identityCylinder).relabelIn
        (Relabelling.sumAssoc S₁ S₂ S₁).symm) S)
    (h : Acts a (cls hr hP F S) (cls hr hP F (S₁.identityCylinder.relabel
      (Relabelling.ofEmptyLeft (DecoratedSurface.empty r) S₁)))) :
    Acts a
      (label hr hP (Relabelling.sumEmpty (F.obj S₁) (DecoratedSurface.empty r)).symm *
        (ActsClass.sum (one hr hP (F.obj S₁)) (label hr hP F.empty * cls hr hP F E *
          label hr hP (F.pair S₂ S₁).symm)) *
        (label hr hP (Relabelling.sumAssoc (F.obj S₁) (F.obj S₂) (F.obj S₁)).symm *
          (ActsClass.sum (label hr hP (F.pair S₁ S₂) * cls hr hP F Q *
            (cls hr hP F C * label hr hP F.empty.symm)) (one hr hP (F.obj S₁)))))
      (label hr hP (Relabelling.ofEmptyLeft (DecoratedSurface.empty r) (F.obj S₁))) := by
  have key := (h.comp_right (label hr hP (F.pair (DecoratedSurface.empty r) S₁).symm)).comp_right
    (ActsClass.sum (label hr hP F.empty.symm) (one hr hP (F.obj S₁)))
  have eR : cls hr hP F (S₁.identityCylinder.relabel
      (Relabelling.ofEmptyLeft (DecoratedSurface.empty r) S₁)) *
        label hr hP (F.pair (DecoratedSurface.empty r) S₁).symm *
        (ActsClass.sum (label hr hP F.empty.symm) (one hr hP (F.obj S₁))) =
      label hr hP (Relabelling.ofEmptyLeft (DecoratedSurface.empty r) (F.obj S₁)) := by
    rw [cls_relabel, cls_identity, one_comp, label_pair_ofEmptyLeft]
    simp only [← comp_assoc]
    rw [comp_assoc _ (label hr hP (F.pair (DecoratedSurface.empty r) S₁)), label_comp_symm,
      comp_one, comp_assoc, sum_comp, one_comp, label_comp_symm, one_sum_one, comp_one]
  have eC : cls hr hP F ((S₁.identityCylinder.disjointSum E).relabelIn
        (Relabelling.sumEmpty S₁ (DecoratedSurface.empty r)).symm) =
      label hr hP (Relabelling.sumEmpty (F.obj S₁) (DecoratedSurface.empty r)).symm *
        (ActsClass.sum (one hr hP (F.obj S₁)) (label hr hP F.empty * cls hr hP F E)) *
        label hr hP (F.pair S₁ (S₂.disjointUnion S₁)) := by
    rw [cls_relabelIn, label_pair_sumEmpty]
    simp only [comp_assoc]
    rw [label_pair_comp_cls, cls_identity, ← comp_assoc (ActsClass.sum (one hr hP (F.obj S₁)) _),
      sum_comp, one_comp]
  have eV : label hr hP (F.pair S₁ (S₂.disjointUnion S₁)) *
        cls hr hP F ((R.disjointSum S₁.identityCylinder).relabelIn
          (Relabelling.sumAssoc S₁ S₂ S₁).symm) =
      ActsClass.sum (one hr hP (F.obj S₁)) (label hr hP (F.pair S₂ S₁).symm) *
        label hr hP (Relabelling.sumAssoc (F.obj S₁) (F.obj S₂) (F.obj S₁)).symm *
        (ActsClass.sum (label hr hP (F.pair S₁ S₂) * cls hr hP F R) (one hr hP (F.obj S₁))) *
        label hr hP (F.pair (DecoratedSurface.empty r) S₁) := by
    have hα : label hr hP (F.pair S₁ (S₂.disjointUnion S₁)) *
        label hr hP (F.mapLabel (Relabelling.sumAssoc S₁ S₂ S₁).symm) =
        ActsClass.sum (one hr hP (F.obj S₁)) (label hr hP (F.pair S₂ S₁).symm) *
          (label hr hP (Relabelling.sumAssoc (F.obj S₁) (F.obj S₂) (F.obj S₁)).symm *
            (ActsClass.sum (label hr hP (F.pair S₁ S₂)) (one hr hP (F.obj S₁)) *
              label hr hP (F.pair (S₁.disjointUnion S₂) S₁))) := by
      rw [← label_pair_sumAssoc_symm, ← comp_assoc, ← comp_assoc, sum_comp, one_comp,
        label_symm_comp, one_sum_one, one_comp]
    rw [cls_relabelIn, ← comp_assoc, hα]
    simp only [comp_assoc]
    rw [label_pair_comp_cls, cls_identity,
      ← comp_assoc (ActsClass.sum (label hr hP (F.pair S₁ S₂)) (one hr hP (F.obj S₁))), sum_comp,
      one_comp]
  have eL : cls hr hP F S * label hr hP (F.pair (DecoratedSurface.empty r) S₁).symm *
        (ActsClass.sum (label hr hP F.empty.symm) (one hr hP (F.obj S₁))) =
      label hr hP (Relabelling.sumEmpty (F.obj S₁) (DecoratedSurface.empty r)).symm *
        (ActsClass.sum (one hr hP (F.obj S₁)) (label hr hP F.empty * cls hr hP F E *
          label hr hP (F.pair S₂ S₁).symm)) *
        (label hr hP (Relabelling.sumAssoc (F.obj S₁) (F.obj S₂) (F.obj S₁)).symm *
          (ActsClass.sum (label hr hP (F.pair S₁ S₂) * cls hr hP F Q *
            (cls hr hP F C * label hr hP F.empty.symm)) (one hr hP (F.obj S₁)))) := by
    rw [cls_composite hS, eC, comp_assoc _ _ (cls hr hP F _), eV, cls_composite hR]
    simp only [comp_assoc]
    rw [← comp_assoc (label hr hP (F.pair (DecoratedSurface.empty r) S₁)) _ _, label_comp_symm,
      one_comp, sum_comp, comp_one, ← comp_assoc (ActsClass.sum (one hr hP (F.obj S₁)) _)
        (ActsClass.sum (one hr hP (F.obj S₁)) _), sum_comp, one_comp]
    simp only [comp_assoc]
  rwa [eL, eR] at key

variable (hr hP) in
include hr hP in
/-- **The scalars of the image of pants.** If the transport `F` takes iterated pants, pants with a
ball in a hole and snakes of non-zero degree to cobordisms acting alike, then its images of pants of
degrees `k'` and `l'`, read between grading spheres through mutually inverse adaptors `A` and `B`
from the images of the spheres to the spheres of opposite degree, act as `c k l` times the pants of
degrees `k = -k'` and `l = -l'` for a non-vanishing normalised cocycle `c`, and `c 0 0` is the
inverse of the multiple `β` of the class of a unit ball that the image of the ball has. -/
theorem exists_pantsScalar (F : CobordismTransport r)
    (A : ∀ k' k : ℤ, k = -k' →
      DecoratedCobordism (F.obj (gradingSphere r k')) (gradingSphere r k))
    (B : ∀ k' k : ℤ, k = -k' →
      DecoratedCobordism (gradingSphere r k) (F.obj (gradingSphere r k')))
    (hAB : ∀ k' k (h : k = -k') K, IsComposite (A k' k h) (B k' k h) K →
      ActsAs P 1 K (F.obj (gradingSphere r k')).identityCylinder)
    (hBA : ∀ k' k (h : k = -k') K, IsComposite (B k' k h) (A k' k h) K →
      ActsAs P 1 K (gradingSphere r k).identityCylinder)
    (hassoc : ∀ {k l p kl lp n : ℤ}
      {Q₁ : DecoratedCobordism ((gradingSphere r k).disjointUnion (gradingSphere r l))
        (gradingSphere r kl)}
      {Q₂ : DecoratedCobordism ((gradingSphere r kl).disjointUnion (gradingSphere r p))
        (gradingSphere r n)}
      {Q₁' : DecoratedCobordism ((gradingSphere r l).disjointUnion (gradingSphere r p))
        (gradingSphere r lp)}
      {Q₂' : DecoratedCobordism ((gradingSphere r k).disjointUnion (gradingSphere r lp))
        (gradingSphere r n)} {R R'},
      Q₁.IsPants k l → Q₂.IsPants kl p → Q₁'.IsPants l p → Q₂'.IsPants k lp →
      IsComposite (Q₁.disjointSum (gradingSphere r p).identityCylinder) Q₂ R →
      IsComposite ((gradingSphere r k).identityCylinder.disjointSum Q₁') Q₂' R' →
      ActsAs P 1 (F.map R) (F.map (R'.relabelIn (Relabelling.sumAssoc _ _ _))))
    (hunit : ∀ {k : ℤ} {Bu : DecoratedCobordism (DecoratedSurface.empty r) (gradingSphere r 0)}
      {Q : DecoratedCobordism ((gradingSphere r k).disjointUnion (gradingSphere r 0))
        (gradingSphere r k)} {R},
      Bu.IsUnitBall → Q.IsPants k 0 →
      IsComposite ((gradingSphere r k).identityCylinder.disjointSum Bu) Q R →
      ActsAs P 1
        (F.map (R.relabelIn (Relabelling.sumEmpty (gradingSphere r k)
          (DecoratedSurface.empty r)).symm))
        (F.map (gradingSphere r k).identityCylinder))
    (hsnake : ∀ {l : ℤ}, l ≠ 0 → ∀ {Q : DecoratedCobordism
      ((gradingSphere r l).disjointUnion (gradingSphere r (-l))) (gradingSphere r 0)},
      Q.IsPants l (-l) → ∃ (C : DecoratedCobordism (gradingSphere r 0) (DecoratedSurface.empty r))
        (E : DecoratedCobordism (DecoratedSurface.empty r)
          ((gradingSphere r (-l)).disjointUnion (gradingSphere r l))) (a : ℂ), a ≠ 0 ∧
        ∀ {R S}, IsComposite Q C R →
          IsComposite (((gradingSphere r l).identityCylinder.disjointSum E).relabelIn
              (Relabelling.sumEmpty (gradingSphere r l) (DecoratedSurface.empty r)).symm)
            ((R.disjointSum (gradingSphere r l).identityCylinder).relabelIn
              (Relabelling.sumAssoc (gradingSphere r l) (gradingSphere r (-l))
                (gradingSphere r l)).symm) S →
          ActsAs P a (F.map S) (F.map ((gradingSphere r l).identityCylinder.relabel
            (Relabelling.ofEmptyLeft (DecoratedSurface.empty r) (gradingSphere r l)))))
    {Bu Bu' : DecoratedCobordism (DecoratedSurface.empty r) (gradingSphere r 0)}
    (hBu : Bu.IsUnitBall)
    (hBu' : IsComposite ((F.map Bu).relabelIn F.empty) (A 0 0 neg_zero.symm) Bu') :
    ∃ (c : ℤ → ℤ → ℂ) (β : ℂ), (∀ k l, c k l ≠ 0) ∧
      (∀ k l m, c k l * c (k + l) m = c l m * c k (l + m)) ∧
      (∀ k, c k 0 = c 0 0) ∧ (∀ l, c 0 l = c 0 0) ∧ c 0 0 * β = 1 ∧
      universalSpace.vector (P (gradingSphere r 0)) Bu' =
        β • universalSpace.vector (P (gradingSphere r 0)) Bu ∧
      ∀ {k' l' n' k l n : ℤ} (hk : k = -k') (hl : l = -l') (hn : n = -n') (_ : n = k + l)
        {Q' : DecoratedCobordism ((gradingSphere r k').disjointUnion (gradingSphere r l'))
          (gradingSphere r n')} {Q : DecoratedCobordism
          ((gradingSphere r k).disjointUnion (gradingSphere r l)) (gradingSphere r n)},
        Q'.IsPants k' l' → Q.IsPants k l → ∀ {K X},
          IsComposite ((B k' k hk).disjointSum (B l' l hl))
            ((F.map Q').relabelIn (F.pair (gradingSphere r k') (gradingSphere r l'))) K →
          IsComposite K (A n' n hn) X → ActsAs P (c k l) X Q := by
  have hab : ∀ k' k h, ActsClass.mk hr hP (A k' k h) * ActsClass.mk hr hP (B k' k h) =
      one hr hP (F.obj (gradingSphere r k')) := fun k' k h ↦ by
    obtain ⟨K, hK⟩ := exists_isComposite (A k' k h) (B k' k h)
    rw [← mk_composite hK]
    exact mk_eq_iff.2 (hAB k' k h K hK)
  have hba : ∀ k' k h, ActsClass.mk hr hP (B k' k h) * ActsClass.mk hr hP (A k' k h) =
      one hr hP (gradingSphere r k) := fun k' k h ↦ by
    obtain ⟨K, hK⟩ := exists_isComposite (B k' k h) (A k' k h)
    rw [← mk_composite hK]
    exact mk_eq_iff.2 (hBA k' k h K hK)
  choose Q hQ using fun k' l' n' (h : n' = k' + l') ↦ exists_isPants_degrees r k' l' n' h
  have hneg : ∀ k : ℤ, k = -(-k) := fun k ↦ (neg_neg k).symm
  have hsum : ∀ k l n : ℤ, n = k + l → -n = -k + -l := fun k l n h ↦ by rw [h, neg_add]
  choose K hK using fun k l n (h : n = k + l) ↦ exists_isComposite
    ((B (-k) k (hneg k)).disjointSum (B (-l) l (hneg l)))
    ((F.map (Q (-k) (-l) (-n) (hsum k l n h))).relabelIn
      (F.pair (gradingSphere r (-k)) (gradingSphere r (-l))))
  choose X hX using fun k l n (h : n = k + l) ↦ exists_isComposite (K k l n h) (A (-n) n (hneg n))
  have eX : ∀ {k' l' n' : ℤ} k l n (h : n = k + l) (hk : k = -k') (hl : l = -l') (hn : n = -n')
      (h' : n' = k' + l'), ActsClass.mk hr hP (X k l n h) =
      ActsClass.sum (ActsClass.mk hr hP (B k' k hk)) (ActsClass.mk hr hP (B l' l hl)) *
        (label hr hP (F.pair (gradingSphere r k') (gradingSphere r l')) *
          cls hr hP F (Q k' l' n' h')) * ActsClass.mk hr hP (A n' n hn) := by
    intro k' l' n' k l n h hk hl hn h'
    obtain rfl : k' = -k := by omega
    obtain rfl : l' = -l := by omega
    obtain rfl : n' = -n := by omega
    rw [mk_composite (hX k l n h), mk_composite (hK k l n h), mk_disjointSum, mk_relabelIn]
    rfl
  obtain ⟨β, hβ⟩ : ∃ β : ℂ, universalSpace.vector (P (gradingSphere r 0)) Bu' =
      β • universalSpace.vector (P (gradingSphere r 0)) Bu := by
    obtain ⟨Bd, hcut⟩ := hP.exists_test_cut_gradingSphere_zero hr
    have hspan := IsStatePairing.span_vector_eq_top_of_cut exists_isComposite composite_unique
      composite_assoc hP (existsUnique_isZValue_of_not_dvd hr)
      (ColouredTriple.IsExtendedCGPInvariant.of_isDiffeomorphic (r := r) hr) (hcut hBu)
    obtain ⟨β, hβ⟩ := Submodule.mem_span_singleton.1
      (hspan.ge (Submodule.mem_top (x := universalSpace.vector (P (gradingSphere r 0)) Bu')))
    exact ⟨β, hβ.symm⟩
  have hXA : ∀ {k l p kl lp n : ℤ} (h₁ : kl = k + l) (h₂ : n = kl + p) (h₃ : lp = l + p)
      (h₄ : n = k + lp) {R R'},
      IsComposite ((X k l kl h₁).disjointSum (gradingSphere r p).identityCylinder)
        (X kl p n h₂) R →
      IsComposite ((gradingSphere r k).identityCylinder.disjointSum (X l p lp h₃))
        (X k lp n h₄) R' →
      ActsAs P 1 R (R'.relabelIn (Relabelling.sumAssoc _ _ _)) := by
    intro k l p kl lp n h₁ h₂ h₃ h₄ R R' hR hR'
    obtain ⟨R₀, hR₀⟩ := exists_isComposite
      ((Q (-k) (-l) (-kl) (hsum _ _ _ h₁)).disjointSum
        (gradingSphere r (-p)).identityCylinder) (Q (-kl) (-p) (-n) (hsum _ _ _ h₂))
    obtain ⟨R₀', hR₀'⟩ := exists_isComposite
      ((gradingSphere r (-k)).identityCylinder.disjointSum (Q (-l) (-p) (-lp) (hsum _ _ _ h₃)))
      (Q (-k) (-lp) (-n) (hsum _ _ _ h₄))
    refine (mk_eq_iff (hr := hr) (hP := hP)).1 ?_
    rw [mk_composite hR, mk_relabelIn, mk_composite hR', mk_disjointSum, mk_disjointSum,
      eX k l kl h₁ (hneg k) (hneg l) (hneg kl) (hsum _ _ _ h₁),
      eX kl p n h₂ (hneg kl) (hneg p) (hneg n) (hsum _ _ _ h₂),
      eX l p lp h₃ (hneg l) (hneg p) (hneg lp) (hsum _ _ _ h₃),
      eX k lp n h₄ (hneg k) (hneg lp) (hneg n) (hsum _ _ _ h₄)]
    exact conjugate_assoc (hab _ _ _) (hab _ _ _) (image_assoc hR₀ hR₀'
      (mk_eq_iff.2 (hassoc (hQ _ _ _ _) (hQ _ _ _ _) (hQ _ _ _ _) (hQ _ _ _ _) hR₀ hR₀')))
  have hXR : ∀ {k : ℤ} {R}, IsComposite ((gradingSphere r k).identityCylinder.disjointSum Bu')
      (X k 0 k (add_zero k).symm) R →
        ActsAs P 1 (R.relabelIn (Relabelling.sumEmpty (gradingSphere r k)
          (DecoratedSurface.empty r)).symm) (gradingSphere r k).identityCylinder := by
    intro k R hR
    obtain ⟨R₀, hR₀⟩ := exists_isComposite
      ((gradingSphere r (-k)).identityCylinder.disjointSum Bu) (Q (-k) 0 (-k) (add_zero _).symm)
    refine (mk_eq_iff (hr := hr) (hP := hP)).1 ?_
    rw [mk_relabelIn, mk_composite hR, mk_disjointSum,
      eX k 0 k (add_zero k).symm (hneg k) neg_zero.symm (hneg k) (add_zero _).symm,
      mk_composite hBu', mk_relabelIn]
    exact conjugate_unit (hba _ _ _) (hab _ _ _) (image_unit hR₀
      ((mk_eq_iff.2 (hunit hBu (hQ (-k) 0 (-k) _) hR₀)).trans cls_identity))
  have hXS : ∀ l : ℤ, l ≠ 0 → ∃
      (C : DecoratedCobordism (gradingSphere r 0) (DecoratedSurface.empty r))
      (E : DecoratedCobordism (DecoratedSurface.empty r)
        ((gradingSphere r (-l)).disjointUnion (gradingSphere r l))) (a : ℂ), a ≠ 0 ∧
      ∀ {R S}, IsComposite (X l (-l) 0 (add_neg_cancel l).symm) C R →
        IsComposite (((gradingSphere r l).identityCylinder.disjointSum E).relabelIn
            (Relabelling.sumEmpty (gradingSphere r l) (DecoratedSurface.empty r)).symm)
          ((R.disjointSum (gradingSphere r l).identityCylinder).relabelIn
            (Relabelling.sumAssoc (gradingSphere r l) (gradingSphere r (-l))
              (gradingSphere r l)).symm) S →
        ActsAs P a S ((gradingSphere r l).identityCylinder.relabel
          (Relabelling.ofEmptyLeft (DecoratedSurface.empty r) (gradingSphere r l))) := by
    intro l hl
    obtain ⟨C, E, a, ha, hs⟩ :=
      hsnake (neg_ne_zero.2 hl) (hQ (-l) (- -l) 0 (add_neg_cancel (-l)).symm)
    obtain ⟨R₀, hR₀⟩ := exists_isComposite (Q (-l) (- -l) 0 (add_neg_cancel (-l)).symm) C
    obtain ⟨S₀, hS₀⟩ := exists_isComposite
      (((gradingSphere r (-l)).identityCylinder.disjointSum E).relabelIn
        (Relabelling.sumEmpty (gradingSphere r (-l)) (DecoratedSurface.empty r)).symm)
      ((R₀.disjointSum (gradingSphere r (-l)).identityCylinder).relabelIn
        (Relabelling.sumAssoc (gradingSphere r (-l)) (gradingSphere r (- -l))
          (gradingSphere r (-l))).symm)
    obtain ⟨C', hC'⟩ := exists_isComposite (B 0 0 neg_zero.symm)
      ((F.map C).relabel F.empty.symm)
    obtain ⟨E', hE'⟩ := exists_isComposite
      (((F.map E).relabelIn F.empty).relabel
        (F.pair (gradingSphere r (- -l)) (gradingSphere r (-l))).symm)
      ((A (- -l) (-l) (hneg _)).disjointSum (A (-l) l (hneg l)))
    refine ⟨C', E', a, ha, fun {R S} hR hS ↦ (acts_mk (hr := hr) (hP := hP)).1 ?_⟩
    rw [mk_composite hS, mk_relabelIn, mk_relabelIn, mk_disjointSum, mk_disjointSum,
      mk_composite hR, eX l (-l) 0 (add_neg_cancel l).symm (hneg l) (hneg (-l)) neg_zero.symm
        (add_neg_cancel (-l)).symm, mk_composite hC', mk_composite hE', mk_relabel, mk_relabel,
      mk_relabelIn, mk_relabel, mk_disjointSum]
    show Acts a _ (one hr hP _ * _)
    rw [one_comp]
    exact conjugate_snake (hba _ _ _) (hab _ _ _) (hab _ _ _)
      (image_snake hR₀ hS₀ (acts_mk.2 (hs hR₀ hS₀)))
  obtain ⟨c, hne, hco, hr0, hl0, hc0, hact⟩ :=
    IsStatePairing.exists_pantsScalar hr hP hXA hBu hβ hXR hXS
  refine ⟨c, β, hne, hco, hr0, hl0, hc0, hβ,
    fun {k' l' n' k l n} hk hl hn h {Q' Q₀} hQ' hQ₀ {K' X'} hK' hX' ↦ ?_⟩
  have h' : n' = k' + l' := by omega
  have e : ActsClass.mk hr hP X' = ActsClass.mk hr hP (X k l n h) := by
    rw [eX k l n h hk hl hn h', mk_composite hX', mk_composite hK', mk_disjointSum, mk_relabelIn]
    exact congrArg (fun y ↦ _ * (_ * y) * _)
      (sound (F.map_isDiffeomorphic (hQ'.isDiffeomorphic (hQ k' l' n' h'))))
  simpa using (mk_eq_iff.1 e).trans exists_isComposite (hact h hQ₀)

end CobordismTransport

end Canon

end
