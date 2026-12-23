import Canon.Bordism.Higher.PointEvaluation
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.CoherentLift
import Canon.HigherCat.DualizableCore
import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.Lemmas.HigherCat.HoCatSegalSpace

/-!
# From targets with duals to all targets, in every dimension

Suppose every target contains, as a union of path components, a target with duals that holds all
values of all framed field theories, and every fully dualizable object comes from a complete
object with duals. If evaluation at the point is a weak equivalence for targets with duals, then
the objects of that part are exactly the fully dualizable ones, theories in the target are those
in the part, and evaluation is a weak equivalence onto the fully dualizable objects.

## Main results

* `CobordismGeneral.DualPart.exists_equivalence_fullyDualizableCore`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord
  CobordismLow.DualLink

namespace CobordismGeneral.DualPart

open CobordismLow.DimensionTwo.DualPart (isIso_postcomp)

variable {n : ℕ}

/-- The value at the point of a theory pushed forward along a natural map is the image of the
value of the theory. -/
theorem evalPoint_postcomp {C D : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (F : D ⟶ C) :
    coherentNat.postcomp (Functor.uncurry.obj (PBordFrGamma n n) ⊗
        (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
          (NUpleSimplicialSpace.cell.{0} n).obj (zeroIndex n))) (Functor.uncurry.map F) ≫
        PBordFrGamma.evalPoint n C =
      PBordFrGamma.evalPoint n D ≫ (F.app (1 : ℕ)).app (op (zeroIndex n)) := by
  rw [PBordFrGamma.evalPoint, PBordFrGamma.evalPoint, symmMonoidalFun.evalObj_eq,
    symmMonoidalFun.evalObj_eq]
  exact coherentNat.postcomp_evalAt (Functor.uncurry.map F) _ _

/-- **Fully dualizable objects from targets with duals.** Assume that evaluation at the point is
a weak equivalence for targets with duals, that, up to a path, the image of an object of
a symmetric monoidal object with duals is the image of one of a complete such object, and that
every target has a part with duals made of path components which holds all the values of its
framed field theories. Then evaluation at the point factors, for every target, through a weak
equivalence onto the fully dualizable objects. -/
theorem exists_equivalence_fullyDualizableCore
    (h : ∀ C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n, IsSymmetricMonoidalComplete C →
      HasDuals C → IsWeakEquivalence (PBordFrGamma.evalPoint n C))
    (hcompl : ∀ C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n, IsSymmetricMonoidalComplete C →
      ∀ (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (F : B ⟶ C) (b : (B.obj (1 : ℕ)).Obj),
        IsSymmetricMonoidal B → HasDuals B →
        ∃ (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (G : D ⟶ C) (d : (D.obj (1 : ℕ)).Obj),
          IsSymmetricMonoidalComplete D ∧ HasDuals D ∧
            SSet.π₀.mk (((G.app (1 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌) d) =
              SSet.π₀.mk (((F.app (1 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌) b))
    (hpart : ∀ C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n, IsSymmetricMonoidalComplete C →
      ∃ (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (ι : D ⟶ C),
        (∀ m K, IsComponentInclusion ((ι.app m).app K)) ∧
        IsSymmetricMonoidalComplete D ∧ HasDuals D ∧
        ∀ (Z : (symmMonoidalFun (PBordFrGamma n n) C).Obj) m K
          (p : (((PBordFrGamma n n).obj m).obj K) _⦋0⦌),
          (coherentHom.evalAt (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ)
            (F := Functor.uncurry.obj (PBordFrGamma n n)) (G := Functor.uncurry.obj C)
            ((m, K) : SegalGamma × _) p).app (op ⦋0⦌) Z ∈
              Set.range (((ι.app m).app K).app (op ⦋0⦌)))
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (hC : IsSymmetricMonoidalComplete C) :
    ∃ φ : (symmMonoidalFun (PBordFrGamma n n) C).core ⟶ (fullyDualizableCore C hC : SSet.{0}),
      φ ≫ (fullyDualizableCore C hC).ι = PBordFrGamma.evalPoint n C ∧ IsWeakEquivalence φ := by
  obtain ⟨D, ι, hι, hD, hd, hland⟩ := hpart C hC
  let P := CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ
  let post : (symmMonoidalFun (PBordFrGamma n n) D).core ⟶
      (symmMonoidalFun (PBordFrGamma n n) C).core :=
    coherentNat.postcomp (Functor.uncurry.obj (PBordFrGamma n n) ⊗
      (P ⋙ (NUpleSimplicialSpace.cell.{0} n).obj (zeroIndex n))) (Functor.uncurry.map ι)
  have hpost : IsIso post := by
    refine isIso_postcomp (fun d ↦ hι d.1 d.2) fun Z d x ↦ ?_
    obtain ⟨m, K⟩ := d
    obtain ⟨p, ⟨c⟩⟩ := x
    obtain ⟨f, rfl⟩ := Quot.mk_surjective c
    obtain rfl : f = toZero K.unop := hom_zeroIndex_ext _ _
    exact hland Z m K p
  let ι₀ : (D.obj (1 : ℕ)).core ⟶ (C.obj (1 : ℕ)).core := (ι.app (1 : ℕ)).app (op (zeroIndex n))
  have hobj : ∀ x, x ∈ Set.range (ι₀.app (op ⦋0⦌)) ↔ IsFullyDualizable C x := fun x ↦ by
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨d, rfl⟩
      exact ⟨D, ι, d, hD.1, hd, isEquivalentObj_of_nonempty_edge _ ⟨SSet.Edge.id _⟩⟩
    · obtain ⟨B₀, F₀, b₀, hB₀, hBd₀, e₀⟩ := hx
      obtain ⟨B, F, b, hB, hBd, e⟩ := hcompl C hC B₀ F₀ b₀ hB₀ hBd₀
      replace e := e.trans ((isEquivalentObj_iff_of_isCompleteNFoldSegal (hC.2 _) _ _).1 e₀)
      obtain ⟨c, hc⟩ := (h B hB hBd).bijective_mapπ₀.2 (SSet.π₀.mk b)
      obtain ⟨Z, rfl⟩ := c.mk_surjective
      rw [SSet.mapπ₀_mk] at hc
      refine ((hι (1 : ℕ) (op (zeroIndex n))).mem_range_of_π₀_eq ?_).1
        (hland ((coherentNat.postcomp _ (Functor.uncurry.map F)).app (op ⦋0⦌) Z) (1 : ℕ)
          (op (zeroIndex n)) (PBordFrGamma.point n))
      refine Eq.trans ?_ e
      refine Eq.trans ?_ ((SSet.mapπ₀_mk ((F.app (1 : ℕ)).app (op (zeroIndex n))) _).symm.trans
        ((congrArg _ hc).trans (SSet.mapπ₀_mk _ b)))
      refine congrArg SSet.π₀.mk ?_
      have hv := congrArg (fun t ↦ t.app (op ⦋0⦌) Z) (evalPoint_postcomp F)
      rw [PBordFrGamma.evalPoint.eq_def n C, symmMonoidalFun.evalObj_eq] at hv
      exact hv
  have hle : SSet.Subcomplex.range ι₀ ≤ fullyDualizableCore C hC := by
    rintro Δ _ ⟨z, rfl⟩ v
    exact (hobj _).1 ⟨(D.obj (1 : ℕ)).core.map v.op z, NatTrans.naturality_apply ι₀ v.op z⟩
  let j : (D.obj (1 : ℕ)).core ⟶ (fullyDualizableCore C hC : SSet.{0}) :=
    SSet.Subcomplex.lift ι₀ hle
  have hj : IsComponentInclusion j := by
    refine ⟨fun l a b h' ↦ (hι _ _).injective l (congrArg Subtype.val h'), fun s v h' ↦ ?_⟩
    obtain ⟨a, ha⟩ := h'
    obtain ⟨c, hc⟩ := (hι (1 : ℕ) _).mem_range s.1 v ⟨a, congrArg Subtype.val ha⟩
    exact ⟨c, Subtype.ext hc⟩
  have : IsIso j := hj.isIso fun x ↦ by
    have hx := x.2 (𝟙 _)
    rw [op_id, Functor.map_id_apply] at hx
    obtain ⟨a, ha⟩ := (hobj x.1).2 hx
    exact ⟨a, Subtype.ext ha⟩
  have hsquare : PBordFrGamma.evalPoint n D ≫ ι₀ = post ≫ PBordFrGamma.evalPoint n C :=
    (evalPoint_postcomp ι).symm
  refine ⟨inv post ≫ PBordFrGamma.evalPoint n D ≫ j, ?_,
    (isWeakEquivalence_of_isIso _).comp ((h D hD hd).comp (isWeakEquivalence_of_isIso j))⟩
  rw [Category.assoc, Category.assoc, SSet.Subcomplex.lift_ι, IsIso.inv_comp_eq, hsquare]

end CobordismGeneral.DualPart
