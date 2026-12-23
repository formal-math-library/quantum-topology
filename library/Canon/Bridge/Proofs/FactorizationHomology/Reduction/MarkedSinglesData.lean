/-
Coherent functors on marked surfaces from coherent data on all their families.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.SinglesData
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedSingles

/-!
# Coherent data on all families of marked surfaces, on one-member families

* `coveredClass`: the class of the paths of one-member families of a class of paths of embeddings
  that hit the marks.
* `FamPseudoOn.coveredData`: the coherent functors on marked surfaces of
  coherent data on all families.
* `FamPseudoOn.classTri_coveredData`: their triangles are those of the data.
-/

open CategoryTheory InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

universe w

open PrTensor PrTensor.PrOp.Fam DiskFunctor DiskFunctor.LinearStructure

variable {M N O : CoveredSurface.{w + 1}}

/-- The class of the paths of one-member families of a class of paths. -/
def coveredClass {f : M ⟶ N} {g : N ⟶ O} {h : M ⟶ O}
    (c : Path.Homotopic.Quotient h (f ≫ g)) :
    Path.Homotopic.Quotient (coveredSingle.map h) (coveredSingle.map f ≫ coveredSingle.map g) :=
  (c.map ⟨_, continuous_coveredSingle_map M O⟩).cast rfl (coveredSingle.map_comp f g).symm

theorem index_coveredSingle_map_ne_none (f : M ⟶ N) (i : Fin 1) :
    OperadicNerve.Fam.Hom.index (coveredSingle.map f).1 i ≠ none :=
  fun h => Option.some_ne_none (0 : Fin 1) ((Fam.Hom.index_ofCopies (fun _ => (0 : Fin 1))
    (fun _ : Fin 1 => f.1) (fun _ => injective_markedForget_map f.1)
    (fun l l' hne => absurd (Subsingleton.elim l l') hne) i).symm.trans h)

namespace FamPseudoOn

variable {k : Type w} [CommRing k] (W : FamPseudoOn k coveringClass.{w + 1} fun _ => True)

/-- A marked surface as a one-member family with the trivial property. -/
abbrev coveredIn (M : CoveredSurface.{w + 1}) : coveringClass.{w + 1}.In fun _ => True :=
  ⟨coveredSingle.obj M, fun _ => trivial⟩

theorem index_val_coveredSingle (f : M ⟶ N) (i : Fin 1) :
    PrOp.Fam.Hom.index ((W.val (coveredIn M) (coveredIn N)).obj ⟨coveredSingle.map f⟩) i ≠ none :=
  fun h => index_coveredSingle_map_ne_none f i
    ((congrFun (W.index_val (X := coveredIn M) (Y := coveredIn N) (coveredSingle.map f))
      i).symm.trans h)

/-- The functor on all marked surfaces of the data. -/
abbrev coveredFunctor : DiskFunctor.{w, w + 1} (C := CoveredSurface.{w + 1})
    CoveredSurface.continuous_comp fun _ => True :=
  W.markedFunctor (R := fun _ => True) fun _ _ => trivial

/-- Its linear structure. -/
abbrev coveredStructure : W.coveredFunctor.LinearStructure k :=
  W.markedStructure (R := fun _ => True) fun _ _ => trivial

/-- The coherent functors on marked surfaces. -/
def coveredData : LinearData k CoveredSurface.{w + 1} CoveredSurface.continuous_comp :=
  linearData (L := W.coveredStructure) (Large := fun _ => False) (fun _ h => h)
    fun M => DiskFunctor.LinearStructure.Pick.taut ⟨M, trivial⟩ id

/-- The triangle of the data at one-member families. -/
abbrev coveredTri {f : M ⟶ N} {g : N ⟶ O} {h : M ⟶ O}
    (c : Path.Homotopic.Quotient h (f ≫ g)) : Tri k :=
  ⟨_, _, _, (W.val (coveredIn M) (coveredIn N)).obj ⟨coveredSingle.map f⟩,
    (W.val (coveredIn N) (coveredIn O)).obj ⟨coveredSingle.map g⟩,
    (W.val (coveredIn M) (coveredIn O)).obj ⟨coveredSingle.map h⟩,
    W.triangleCell (coveredClass c)⟩

/-- The triangles of the coherent functors are those of the data at one-member families. -/
theorem classTri_coveredData {f : M ⟶ N} {g : N ⟶ O} {h : M ⟶ O}
    (c : Path.Homotopic.Quotient h (f ≫ g)) : W.coveredData.classTri c = W.coveredTri c := by
  refine ((tri_linearData_out (L := W.coveredStructure) (Large := fun _ => False) (fun _ h => h)
    (fun M => DiskFunctor.LinearStructure.Pick.taut ⟨M, trivial⟩ id) (D := ⟨M, trivial⟩)
    (D' := ⟨N, trivial⟩) id id (W.isStrictId_markedFunctor _) rfl rfl c)).trans (Eq.symm ?_)
  refine (tri_eq_membTri (A := W.value M.marked trivial) (B := W.value N.marked trivial)
    (D := W.value O.marked trivial) rfl rfl rfl (W.index_val_coveredSingle f)
    (W.index_val_coveredSingle g) (W.index_val_coveredSingle h)
    (W.triangleCell (coveredClass c))).trans ?_
  induction c using Quotient.ind with | _ γ =>
  refine tri_compCell_eq _ _ _ _ _ _ _ _ rfl rfl rfl (NatTrans.ext (funext fun x => ?_))
  refine (membTri_app (A := W.value M.marked trivial) (B := W.value N.marked trivial)
    (D := W.value O.marked trivial) rfl rfl rfl rfl (W.triangleCell (X := coveredIn M)
      (Y := coveredIn N) (Z := coveredIn O) (coveredClass (Path.Homotopic.Quotient.mk γ))) x).trans
      (Eq.trans ?_ (FamPseudo.valuesTri_single.sandwich_app _ _ _ _).symm)
  let x₀ := (oneIncl (rfl : PrOp.Fam.single (W.value M.marked trivial) = _)).obj x
  have hc : W.triangleCell (X := coveredIn M) (Y := coveredIn N) (Z := coveredIn O)
      (coveredClass (Path.Homotopic.Quotient.mk γ)) =
      ((W.val (coveredIn M) (coveredIn O)).map (X := ⟨coveredSingle.map h⟩)
          (Y := ⟨coveredSingle.map (f ≫ g)⟩)
          (Path.Homotopic.Quotient.mk (γ.map (continuous_coveredSingle_map M O))) ≫
        eqToHom (W.val_congr (coveredSingle.map_comp f g))) ≫ W.comp (X := coveredIn M)
          (Y := coveredIn N) (Z := coveredIn O) (coveredSingle.map f) (coveredSingle.map g) := by
    refine congrArg (· ≫ _) ?_
    exact (W.val_map_cast _ rfl (coveredSingle.map_comp f g).symm).trans (Category.id_comp _)
  refine classTri_singlesData.paste (oneEval (rfl : PrOp.Fam.single (W.value O.marked trivial) = _))
    ((congrArg (cellApp · x₀) hc).trans ((cellApp_comp _ _ x₀).trans
      (congrArg (· ≫ _) (cellApp_comp _ _ x₀)))) (cellApp_eqToHom _ x₀)
    (eqToHom_app (congrArg PrOp.Fam.Hom.functor
      (W.val_congr (X := coveredIn M) (Y := coveredIn O) (coveredSingle.map_comp f g))) x₀) ?_
  exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (eqToHom_app
    (membTriComp_eq (A := W.value M.marked trivial) (B := W.value N.marked trivial)
      (D := W.value O.marked trivial) rfl rfl rfl
      ((W.val (coveredIn M) (coveredIn N)).obj ⟨coveredSingle.map f⟩)
      ((W.val (coveredIn N) (coveredIn O)).obj ⟨coveredSingle.map g⟩)) x))

end FamPseudoOn

end FactorizationHomology.Bridge

end
