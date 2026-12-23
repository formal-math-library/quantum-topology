import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.Exact
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.ModelDual
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.Universal

/-!
# Universal pairings with the two labels exchanged

In a symmetric monoidal Segal space a universal arrow to the unit whose first object has a dual
is the evaluation of an exact pairing, and the braiding exchanges the two objects of an exact
pairing.  So it stays universal when the two labels are exchanged.

## Main definitions

* `CobordismProgram.Walls.swapBase`: the diagram of a pairing with the two points exchanged.

## Main results

* `CobordismProgram.Walls.isUniversalArrow_swap`
* `CobordismProgram.Walls.isUniversalArrow_swapBase`: universal pairings exchange.
* `CobordismProgram.Walls.isDualizable_second`
-/

open CategoryTheory Limits MonoidalCategory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace CobordismLow.Local
open CobordismLow (IsDualizable)
open Canon (mapSpace)
open CobordismLow.DimensionOne (IsUniversalArrow isUniversalArrow_of_exactPairing
  exists_exactPairing_congr)

noncomputable section

namespace CobordismProgram.Walls

/-- The exchange of two labels. -/
abbrev swapLabels : @Quiver.Hom SegalGamma _ (2 : ℕ) (2 : ℕ) :=
  SegalGamma.ofFun ![2, 1]

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 1)}

/-- The fold does not see the exchange. -/
theorem fold_swapLabels_obj (T : hoCat (A.obj (2 : ℕ))) :
    (hoCat.map (A.map (SegalGamma.ofFun (m' := 1) ![1, 1]))).obj
        ((hoCat.map (A.map swapLabels)).obj T) =
      (hoCat.map (A.map (SegalGamma.ofFun (m' := 1) ![1, 1]))).obj T := by
  have e : swapLabels ≫ SegalGamma.ofFun (m' := 1) ![1, 1] = SegalGamma.ofFun ![1, 1] :=
    SegalGamma.hom_ext (by decide)
  conv_rhs => rw [← e, A.map_comp, hoCat.map_comp]
  rfl

/-- The first part after the exchange is the second. -/
theorem segalMorphism_zero_swapLabels_obj (T : hoCat (A.obj (2 : ℕ))) :
    (hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).obj
        ((hoCat.map (A.map swapLabels)).obj T) =
      (hoCat.map (A.map (SegalGamma.segalMorphism 2 1))).obj T := by
  have e : swapLabels ≫ SegalGamma.segalMorphism 2 0 = SegalGamma.segalMorphism 2 1 :=
    SegalGamma.hom_ext (by decide)
  conv_rhs => rw [← e, A.map_comp, hoCat.map_comp]
  rfl

/-- The second part after the exchange is the first. -/
theorem segalMorphism_one_swapLabels_obj (T : hoCat (A.obj (2 : ℕ))) :
    (hoCat.map (A.map (SegalGamma.segalMorphism 2 1))).obj
        ((hoCat.map (A.map swapLabels)).obj T) =
      (hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).obj T := by
  have e : swapLabels ≫ SegalGamma.segalMorphism 2 1 = SegalGamma.segalMorphism 2 0 :=
    SegalGamma.hom_ext (by decide)
  conv_rhs => rw [← e, A.map_comp, hoCat.map_comp]
  rfl

section Algebra

universe v u

variable {D : Type u} [Category.{v} D] [MonoidalCategory D]

/-- Transport of an evaluation along equalities of the objects. -/
theorem exists_exactPairing_of_eq {x y x' y' : D} (p : ExactPairing y x) (hx : x' = x)
    (hy : y' = y) :
    ∃ q : ExactPairing y' x', q.evaluation' = (eqToHom hx ⊗ₘ eqToHom hy) ≫ p.evaluation' :=
  exists_exactPairing_congr p (eqToIso hx) (eqToIso hy)

end Algebra

variable [MonoidalCategory (hoCat (A.obj (1 : ℕ)))] [SymmetricCategory (hoCat (A.obj (1 : ℕ)))]
  {T : hoCat (A.obj (2 : ℕ))} {U : hoCat (A.obj (1 : ℕ))}
  {f : (hoCat.map (A.map (SegalGamma.ofFun (m' := 1) ![1, 1]))).obj T ⟶ U}

/-- The comparison at the exchanged object is the braiding followed by the comparison. -/
theorem tensorIso_swapLabels (h : InducedComparisons A) (T : hoCat (A.obj (2 : ℕ))) :
    h.tensorIso.hom.app ((hoCat.map (A.map swapLabels)).obj T) ≫
        eqToHom (fold_swapLabels_obj T) =
      (eqToHom (segalMorphism_zero_swapLabels_obj T) ⊗ₘ
          eqToHom (segalMorphism_one_swapLabels_obj T)) ≫
        (β_ _ _).hom ≫ h.tensorIso.hom.app T := by
  have e := h.braiding_eq T
  simp only [tensorIsoAt, hoGammaCompIso, Iso.trans_hom, tensorIso_hom, eqToIso.hom,
    Iso.app_hom, Iso.symm_hom, eqToIso.inv] at e
  rw [← e, SymmetricCategory.symmetry_assoc, tensorHom_comp_tensorHom_assoc, eqToHom_trans,
    eqToHom_trans, eqToHom_refl, eqToHom_refl, id_tensorHom_id, Category.id_comp]

/-- **A universal arrow to the unit on an object with a dual stays universal with the labels
exchanged.** -/
theorem isUniversalArrow_swap_of_comparisons (h : InducedComparisons A)
    (υ : U ≅ 𝟙_ (hoCat (A.obj (1 : ℕ)))) (hf : IsUniversalArrow A f)
    (hd : Nonempty (HasRightDual ((hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).obj T))) :
    IsUniversalArrow A (eqToHom (fold_swapLabels_obj T) ≫ f) := by
  obtain ⟨p, hp⟩ := hf.exists_exactPairing h υ h.isSymmetricMonoidal hd
  obtain ⟨q, hq⟩ := exists_exactPairing_of_eq (@BraidedCategory.exactPairing_swap _ _ _ _ _ _ p)
    (segalMorphism_zero_swapLabels_obj T) (segalMorphism_one_swapLabels_obj T)
  refine isUniversalArrow_of_exactPairing h υ h.isSymmetricMonoidal q (hq.trans ?_)
  show _ ≫ (β_ _ _).hom ≫ p.evaluation' = _
  rw [hp, Category.assoc, reassoc_of% (tensorIso_swapLabels h T)]

omit [MonoidalCategory (hoCat (A.obj (1 : ℕ)))] [SymmetricCategory (hoCat (A.obj (1 : ℕ)))] in
/-- **A universal arrow to the image of an object over no label, with a dualizable first object,
stays universal with the labels exchanged.** -/
theorem isUniversalArrow_swap (hA : IsSymmetricMonoidal A) {T : hoCat (A.obj (2 : ℕ))}
    {u : hoCat (A.obj (0 : ℕ))}
    {f : (hoCat.map (A.map (SegalGamma.ofFun (m' := 1) ![1, 1]))).obj T ⟶
      (hoCat.map (A.map (SegalGamma.ofFun (m' := 1) ![]))).obj u}
    (hf : IsUniversalArrow A f)
    (hd : IsDualizable hA (objMap (A.map (SegalGamma.segalMorphism 2 0)) T.as)) :
    IsUniversalArrow A (eqToHom (fold_swapLabels_obj T) ≫ f) := by
  let m := (hoSymmMonoidal hA).1
  let s := (hoSymmMonoidal hA).2
  obtain ⟨h⟩ := hoSymmMonoidal_nonempty_comparisons hA
  have e : SegalGamma.unitHom (1 : ℕ) = SegalGamma.ofFun (m' := 1) ![] :=
    SegalGamma.hom_ext (by decide)
  exact isUniversalArrow_swap_of_comparisons h
    (eqToIso (congrArg (fun g => (hoCat.map (A.map g)).obj u) e.symm) ≪≫ (h.unitIso.app u).symm)
    hf hd

omit [MonoidalCategory (hoCat (A.obj (1 : ℕ)))] [SymmetricCategory (hoCat (A.obj (1 : ℕ)))] in
/-- The second object of a universal arrow to the image of an object over no label is dualizable
when the first is. -/
theorem isDualizable_second (hA : IsSymmetricMonoidal A) {T : hoCat (A.obj (2 : ℕ))}
    {u : hoCat (A.obj (0 : ℕ))}
    {f : (hoCat.map (A.map (SegalGamma.ofFun (m' := 1) ![1, 1]))).obj T ⟶
      (hoCat.map (A.map (SegalGamma.ofFun (m' := 1) ![]))).obj u}
    (hf : IsUniversalArrow A f)
    (hd : IsDualizable hA (objMap (A.map (SegalGamma.segalMorphism 2 0)) T.as)) :
    IsDualizable hA (objMap (A.map (SegalGamma.segalMorphism 2 1)) T.as) := by
  let m := (hoSymmMonoidal hA).1
  let s := (hoSymmMonoidal hA).2
  obtain ⟨h⟩ := hoSymmMonoidal_nonempty_comparisons hA
  have e : SegalGamma.unitHom (1 : ℕ) = SegalGamma.ofFun (m' := 1) ![] :=
    SegalGamma.hom_ext (by decide)
  obtain ⟨p, -⟩ := hf.exists_exactPairing h
    (eqToIso (congrArg (fun g => (hoCat.map (A.map g)).obj u) e.symm) ≪≫ (h.unitIso.app u).symm)
    hA hd
  exact ⟨{ rightDual := (hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).obj T, exact := p }⟩

section Pairing

open CobordismLow.DimensionOne (dualBase Diagram foldTwo unitArrow endArrow pairingEnds
  pairingAttach pairingHom pairingPoints pairingArrow levelsOf pairingHom_eq_edgeMorphism)

/-- The exchange of two labels, on objects. -/
def swapIndex : CobordismLow.DimensionOne.Index.mk 2 0 ⟶ CobordismLow.DimensionOne.Index.mk 2 0 :=
  (swapLabels, 𝟙 _)

/-- The fold of two points does not see the exchange. -/
theorem swapIndex_foldTwo : swapIndex ≫ foldTwo = foldTwo :=
  Prod.ext (SegalGamma.hom_ext (by decide)) (Category.id_comp _)

/-- **The diagram of a pairing with the two points exchanged.** -/
def swapBase : dualBase ⟶ dualBase :=
  pushout.desc dualBase.arrow (coprod.desc (corepMap swapIndex ≫ dualBase.points) dualBase.unit)
    (coprod.hom_ext
      (by simp only [pairingEnds, pairingAttach, coprod.inl_desc_assoc, coprod.inl_map_assoc,
            coprod.inl_desc]
          rw [dualBase.source_arrow, ← Category.assoc, corepMap_comp, swapIndex_foldTwo])
      (by simp only [pairingEnds, pairingAttach, coprod.inr_desc_assoc, coprod.inr_map_assoc,
            coprod.inr_desc]
          exact dualBase.target_arrow))

/-- The arrow is unchanged. -/
theorem arrow_swapBase : dualBase.arrow ≫ swapBase = dualBase.arrow :=
  pushout.inl_desc _ _ _

/-- The points are exchanged. -/
theorem points_swapBase : dualBase.points ≫ swapBase = corepMap swapIndex ≫ dualBase.points := by
  unfold dualBase.points swapBase
  exact (Category.assoc _ _ _).trans
    ((congrArg (coprod.inl ≫ ·) (pushout.inr_desc _ _ _)).trans (coprod.inl_desc _ _))

/-- The unit is unchanged. -/
theorem unit_swapBase : dualBase.unit ≫ swapBase = dualBase.unit := by
  unfold dualBase.unit swapBase
  exact (Category.assoc _ _ _).trans
    ((congrArg (coprod.inr ≫ ·) (pushout.inr_desc _ _ _)).trans (coprod.inr_desc _ _))

variable {G : Diagram} (Z : (mapSpace dualBase G) _⦋0⦌)

/-- Values after a map are values of the composite. -/
theorem eval_precomp_swapBase {i : CobordismLow.DimensionOne.Index} {f g : corep i ⟶ dualBase}
    (e : f ≫ swapBase = g) :
    (mapSpace.precomp f G ≫ (mapSpace.evalCorep i G).hom).app (op ⦋0⦌)
        ((mapSpace.precomp swapBase G).app (op ⦋0⦌) Z) =
      (mapSpace.precomp g G ≫ (mapSpace.evalCorep i G).hom).app (op ⦋0⦌) Z := by
  subst e
  rw [Canon.mapSpace.precomp_comp]
  rfl

/-- The points of the exchanged pairing. -/
theorem pairingPoints_swapBase :
    pairingPoints ((mapSpace.precomp swapBase G).app (op ⦋0⦌) Z) =
      objMap ((levelsOf G).map swapLabels) (pairingPoints Z) := by
  refine (eval_precomp_swapBase Z points_swapBase).trans ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app ((congrArg (· ≫ _)
      (Canon.mapSpace.precomp_comp (corepMap swapIndex) dualBase.points G)).trans
    ((Category.assoc _ _ _).trans ((congrArg (mapSpace.precomp dualBase.points G ≫ ·)
      (Canon.mapSpace.precomp_corepMap swapIndex G)).trans (Category.assoc _ _ _).symm))) _) Z

/-- The arrow of the exchanged pairing. -/
theorem pairingArrow_swapBase :
    pairingArrow ((mapSpace.precomp swapBase G).app (op ⦋0⦌) Z) = pairingArrow Z :=
  eval_precomp_swapBase Z arrow_swapBase

/-- **Universal pairings with a dualizable point stay so with the points exchanged.** -/
theorem isUniversalArrow_swapBase (hA : IsSymmetricMonoidal (levelsOf G))
    (hu : IsUniversalArrow (levelsOf G) (pairingHom Z))
    (hd : IsDualizable hA
      (objMap ((levelsOf G).map (SegalGamma.segalMorphism 2 0)) (pairingPoints Z))) :
    IsUniversalArrow (levelsOf G) (pairingHom ((mapSpace.precomp swapBase G).app (op ⦋0⦌) Z)) ∧
      IsDualizable hA (objMap ((levelsOf G).map (SegalGamma.segalMorphism 2 0))
        (pairingPoints ((mapSpace.precomp swapBase G).app (op ⦋0⦌) Z))) := by
  refine ⟨?_, ?_⟩
  · exact (isUniversalArrow_swap hA hu hd).of_edge
      (congrArg hoCat.mk (pairingPoints_swapBase Z)) (pairingArrow_swapBase Z).symm
      ((congrArg (eqToHom _ ≫ ·) (pairingHom_eq_edgeMorphism Z)).trans (eqToHom_trans_assoc _ _ _))
      (pairingHom_eq_edgeMorphism _)
  · rw [pairingPoints_swapBase]
    have e := segalMorphism_zero_swapLabels_obj (A := levelsOf G) (hoCat.mk (pairingPoints Z))
    exact (congrArg (fun t ↦ IsDualizable hA t.as) e).mpr (isDualizable_second hA hu hd)

end Pairing

end CobordismProgram.Walls
