/-
The value of a disk algebra at a surface from the partitions of planes in comodules.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Beta.DiskAlgebra
import Canon.Bridge.Proofs.FactorizationHomology.Configurations.Coordinates
import Canon.Bridge.Proofs.FactorizationHomology.Reading.UnionProducts

/-!
# Universal cocones from partitions of planes

When, in coordinates by comodules, the partitions of planes of a disk algebra associate, commute
and absorb the empty part, a bicolimit of the representations of powers over a copy of a surface
is the vertex of a universal cocone of the functor that the algebra gives on unions of disks.

## Main results

* `FactorizationHomology.Bridge.PlanesProduct.IsCoherent`: the three conditions on partitions.
* `FactorizationHomology.Bridge.isUniversal_coordsInv`: the coordinates, backwards, are universal.
* `FactorizationHomology.Bridge.exists_universal_of_planesProduct`: the universal cocone.
-/

universe w

open CategoryTheory Limits MonoidalCategory InfinityCat PrTensor PrTensor.PrOp.Fam
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace FactorizationHomology.Bridge

open Disk2Op

/-- Coordinates read by projections to the only member of a family are universal. -/
theorem isUniversal_of_projections_of_eq {k : Type w} [CommRing k] {X Y : PrOp.Fam.{w} k}
    {A B : Pr.{w, w, w + 1} k} {n : ℕ} (hn : X.1 = n) (eY : Y = single B)
    (p : Fin n → (X ⟶ Y)) (hp : ∀ i j, Hom.index (p i) j ≠ none ↔ Fin.cast hn j = i)
    (one : A.carrier ⥤ Y.total) (hone : (one ⋙ oneEval eY).IsEquivalence)
    (hone' : Canon.IsCocontinuousLinear k (one ⋙ oneEval eY))
    (T : (Fin n → A.carrier) ⥤ X.total)
    (e : ∀ i, T ⋙ Hom.functor (p i) ≅ Pi.eval (fun _ => A.carrier) i ⋙ one)
    (hff : (Functor.pi' fun i => Hom.functor (p i)).FullyFaithful) :
    IsUniversal (piTests fun _ : Fin n => idTests A) (piTests fun i => idTests (X.2 i)) T := by
  subst eY hn
  have hp' : ∀ i j, Hom.index (p i) j = if j = i then some 0 else none := fun i j => by
    by_cases h : j = i
    · rw [if_pos h]
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 ((hp i j).2 (by simp [h]))
      exact ha.trans (congrArg some (Subsingleton.elim (α := Fin 1) a 0))
    · rw [if_neg h]
      exact not_not.1 fun hne => h (by simpa using (hp i j).1 hne)
  choose η hη hpη using fun i => exists_multi_eq_eval (p i) i (hp' i)
  have := isEquivalence_oneEval (k := k) (rfl : single B = single B)
  have hff' : (Functor.pi η).FullyFaithful :=
    ((congrArg Functor.pi' (funext hpη)).trans rfl :
      (Functor.pi' fun i => Hom.multi (p i)) = Functor.pi η) ▸
      (hff.comp (Functor.FullyFaithful.ofFullyFaithful
        (Functor.pi fun _ : Fin X.1 => oneEval (k := k) (rfl : single B = single B))))
  have := hff'.full
  have := hff'.faithful
  exact isUniversal_of_projections η (one ⋙ oneEval (rfl : single B = single B)) T
    (fun i => eqToIso (congrArg (T ⋙ ·) (hpη i).symm) ≪≫
      Functor.isoWhiskerRight (e i) (oneEval (rfl : single B = single B))) hη hone'

section Coherent

variable {hC : ContinuousComp
    (OperadicNerve.Fam (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false))}
  {P : OperadicNerve.Fam (Surface.forget.{w + 1} false)
    (Surface.continuous_comp.{w + 1} false) → Prop}
  {F : DiskFunctor.{w, w + 1} hC P} {hP : ∀ n, P (planes.{w + 1} n)}
  {k : Type w} [Field k] {H : Type w} [CommRing H] [HopfAlgebra k H]
  {hF : PlanesLaws F hP} {u : F.obj (planesObj hP 1) ⥤ Comod.{w, w, w} k H} [u.IsEquivalence]

/-- The partitions of planes associate, commute and absorb the empty part. -/
structure PlanesProduct.IsCoherent (Q : PlanesProduct hF u) : Prop where
  assoc : ∀ y : Fin 3 → Comod.{w, w, w} k H,
    (Q.split Finset.univ {0, 1} {2} (by decide) (by decide)).hom.app y ≫
        ((Q.split {0, 1} {0} {1} (by decide) (by decide)).hom.app y ▷ _) ≫ (α_ _ _ _).hom =
      (Q.split Finset.univ {0} {1, 2} (by decide) (by decide)).hom.app y ≫
        (_ ◁ (Q.split {1, 2} {1} {2} (by decide) (by decide)).hom.app y)
  comm : ∀ y : Fin 2 → Comod.{w, w, w} k H,
    (Q.split Finset.univ {0} {1} (by decide) (by decide)).hom.app y ≫ (β_ _ _).hom =
      (Q.split Finset.univ {1} {0} (by decide) (by decide)).hom.app y
  unit : ∀ y : Fin 1 → Comod.{w, w, w} k H,
    (Q.split {0} {0} ∅ (by decide) (by decide)).hom.app y ≫ (_ ◁ (Q.empty ∅ rfl).hom.app y) ≫
      (ρ_ _).hom = 𝟙 _

end Coherent

variable {k : Type w} [Field k]
  {A : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶ PrOp.{w} k}
  {hF : PlanesLaws (readFunctor (diskData A)) isDiskFamily_planes.{w}}
  {H : Type w} [CommRing H] [HopfAlgebra k H]
  {u : (readFunctor (diskData A)).obj (planesObj isDiskFamily_planes.{w} 1) ⥤
    Comod.{w, w, w} k H} [u.IsEquivalence]

/-- The coordinates of the planes, backwards, are universal to the members of their family. -/
theorem isUniversal_coordsInv (hA : IsDiskAlgebra false false (PrOp.proj k) A)
    {B : Pr.{w, w, w + 1} k}
    (eB : readObj (diskData A) (planesObj isDiskFamily_planes.{w} 1) = single B)
    (hu : (u.inv ⋙ oneEval eB).IsEquivalence)
    (hu' : Canon.IsCocontinuousLinear k (M := (comodPr k H).carrier) (N := B.carrier)
      (u.inv ⋙ oneEval eB)) (n : ℕ) :
    IsUniversal (piTests fun _ : Fin n => idTests (comodPr k H))
      (piTests fun i =>
        idTests ((readObj (diskData A) (planesObj isDiskFamily_planes.{w} n)).2 i))
      (PlanesProduct.coordsInv u hF n) := by
  have : (Functor.pi' fun i : Fin n => Hom.functor (readHom (diskData A)
      (X := planesObj isDiskFamily_planes.{w} n) (Y := planesObj isDiskFamily_planes.{w} 1)
        (projectHom i))).IsEquivalence := hF.isEquivalence_projections n
  refine isUniversal_of_projections_of_eq (A := comodPr k H) (n := n)
    (card_readObj (diskData_proj hA) _) eB
    (fun i => readHom (diskData A) (X := planesObj isDiskFamily_planes.{w} n)
      (Y := planesObj isDiskFamily_planes.{w} 1) (projectHom i))
    (fun i j => (ne_none_iff_of_readHom (diskData_proj hA) _ j).trans ?_) u.inv hu hu'
    (PlanesProduct.coordsInv u hF n) (fun i => ?_) (Functor.FullyFaithful.ofFullyFaithful _)
  · have key : ∀ l : Fin n, OperadicNerve.Fam.Hom.index (projectHom.{w + 1} i) l ≠ none ↔ l = i :=
      fun l => by
        rw [index_projectHom]
        by_cases h : l = i <;> simp [h]
    exact key _
  · exact (Functor.rightUnitor _).symm ≪≫
      Functor.isoWhiskerLeft _ u.asEquivalence.unitIso ≪≫ (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (Functor.isoWhiskerRight (PlanesProduct.coordsCounit hF u n)
          (Pi.eval (fun _ : Fin n => Comod.{w, w, w} k H) i)) u.inv

/-- **The universal cocone of a disk algebra at a surface** from partitions of planes that
associate, commute and absorb the empty part. -/
theorem exists_universal_of_planesProduct (hA : IsDiskAlgebra false false (PrOp.proj k) A)
    {B : Pr.{w, w, w + 1} k}
    (eB : readObj (diskData A) (planesObj isDiskFamily_planes.{w} 1) = single B)
    (hu : (u.inv ⋙ oneEval eB).IsEquivalence)
    (hu' : Canon.IsCocontinuousLinear k (M := (comodPr k H).carrier) (N := B.carrier)
      (u.inv ⋙ oneEval eB))
    (Q : PlanesProduct hF u) (hQ : Q.IsCoherent)
    {M : Surface.{w + 1} false} [BoundarylessManifold M.corners M] {M₀ : Type w}
    [TopologicalSpace M₀] (q : M ≃ₜ M₀) {D : Canon.PresentableLinearCategory.{w, w, w + 1} k}
    {hobj : ∀ U : Canon.DiscOpens 2 M₀, IsLocallyPresentable.{w} (Canon.AlgebraicRep
      (Canon.groupFunctorPi k (Canon.affineGroupPoints k H) U.components))}
    {hmap : ∀ ⦃U V : Canon.DiscOpens 2 M₀⦄ (h : U ≤ V),
      PreservesColimitsOfSize.{w, w} (Canon.discRestrict (Canon.affineGroupPoints k H) 2 M₀ h)}
    {σ : Canon.repDiscPseudofunctor (Canon.affineGroupPoints k H) 2 M₀ hobj hmap ⟶
      Canon.constPseudofunctor _ D}
    (hσ : Canon.IsBicolimit σ) :
    ∃ K : (diskReading hA).PathCocone M D.carrier, (diskReadingLinear hA).IsUniversal K :=
  exists_universal_of_diskAlgebra hA (PlanesProduct.coordsInv u hF)
    (Q.subsetTensor hQ.assoc hQ.comm hQ.unit)
    (isUniversal_coordsInv hA eB hu hu') (fun φ σ hσ => Q.reading hQ.assoc hQ.comm hQ.unit φ σ hσ)
    (fun σ hσ υ hυ y => (Q.reading_id hQ.assoc hQ.comm hQ.unit _ rfl σ hσ υ hυ y).trans (by simp))
    (fun φ ψ χ hχ σ σ' σ'' hσ hσ' hσ'' υ hυ y =>
      Q.reading_comp hQ.assoc hQ.comm hQ.unit φ ψ χ hχ σ σ' σ'' hσ hσ' hσ'' υ hυ y) q hσ

end FactorizationHomology.Bridge

end
