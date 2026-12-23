import Canon.DerivedGeometry.DG.LineConnection
import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# Connections on the line are complexes of modules over the Weyl algebra

Reading a module with connection along `d/dx` as a complex of modules over the Weyl algebra is
fully faithful: a map of complexes is glued from its degrees, and linearity over the Weyl
algebra says that it is linear over the polynomials and commutes with the connections.

## Main results

* `DerivedGeometry.DeRhamLine.toWeylComplex_full`, `DerivedGeometry.DeRhamLine.toWeylComplex_faithful`.
-/

universe u

open CategoryTheory DirectSum

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

attribute [local instance] ConnectionModule.polynomialModule

namespace ConnectionModule

variable {M N : ConnectionModule (lineDerivation k)}

/-- Induction over the homogeneous elements of a module with connection. -/
theorem homogeneous_induction {P : M.toSemifree.toDGModule.carrier → Prop} (zero : P 0)
    (homogeneous : ∀ (n : ℤ) x, x ∈ M.toSemifree.toDGModule.deg n → P x)
    (add : ∀ a b, P a → P b → P (a + b)) (x : M.toSemifree.toDGModule.carrier) : P x := by
  let := M.toSemifree.toDGModule.isInternal.chooseDecomposition
  exact DirectSum.Decomposition.inductionOn M.toSemifree.toDGModule.deg zero
    (fun {n} y => homogeneous n y.1 y.2) add x

variable (φ : (toWeylComplex k).obj M ⟶ (toWeylComplex k).obj N)

/-- The component of a map of complexes of Weyl modules in one degree, on the pieces. -/
def pieceHom (n : ℤ) : M.piece n →+ N.piece n where
  toFun x := (show N.piece n from (φ.f n).hom ((M.pieceConnection n).sectionOf x))
  map_zero' := (φ.f n).hom.map_zero
  map_add' _ _ := (φ.f n).hom.map_add _ _

theorem pieceHom_smul (n : ℤ) (p : MvPolynomial (Fin 1) k) (x : M.piece n) :
    pieceHom φ n (p • x) = p • pieceHom φ n x := by
  have h := (φ.f n).hom.map_smul (WeylAlgebra.ofPolynomial p) ((M.pieceConnection n).sectionOf x)
  exact (congrArg (φ.f n).hom ((M.pieceConnection n).ofPolynomial_smul_section p x).symm).trans
    (h.trans ((N.pieceConnection n).ofPolynomial_smul_section p (pieceHom φ n x)))

theorem pieceHom_del (n : ℤ) (x : M.piece n) :
    pieceHom φ n ((M.pieceConnection n).del 0 x) =
      (N.pieceConnection n).del 0 (pieceHom φ n x) := by
  have h := (φ.f n).hom.map_smul (WeylAlgebra.D 0 : WeylAlgebra k (Fin 1))
    ((M.pieceConnection n).sectionOf x)
  exact (congrArg (φ.f n).hom ((M.pieceConnection n).D_smul_section 0 x).symm).trans
    (h.trans ((N.pieceConnection n).D_smul_section 0 (pieceHom φ n x)))

theorem pieceHom_d (n : ℤ) (x : M.piece (n + 1)) :
    N.toSemifree.toDGModule.d (pieceHom φ (n + 1) x).1 =
      (pieceHom φ n ⟨M.toSemifree.toDGModule.d x.1, by
        simpa using M.toSemifree.toDGModule.d_mem x.2⟩).1 := by
  have h := φ.comm (n + 1) n
  change φ.f (n + 1) ≫ ChainComplex.of.d N.weylPiece N.weylBoundary (n + 1) n =
    ChainComplex.of.d M.weylPiece M.weylBoundary (n + 1) n ≫ φ.f n at h
  rw [ChainComplex.of_d, ChainComplex.of_d] at h
  exact congrArg Subtype.val (ConcreteCategory.congr_hom h ((M.pieceConnection (n + 1)).sectionOf x))

/-- The component in one degree, as a map of additive groups into the module. -/
def valueHom (n : ℤ) : M.toSemifree.toDGModule.deg n →+ N.toSemifree.toDGModule.carrier where
  toFun x := (pieceHom φ n x).1
  map_zero' := congrArg Subtype.val (pieceHom φ n).map_zero
  map_add' x y := congrArg Subtype.val ((pieceHom φ n).map_add x y)

/-- The map glued from the degrees of a map of complexes of Weyl modules. -/
def gluedHom : M.toSemifree.toDGModule.carrier →+ N.toSemifree.toDGModule.carrier :=
  let := M.toSemifree.toDGModule.isInternal.chooseDecomposition
  (DirectSum.toAddMonoid fun n => valueHom φ n).comp
    (decomposeAddEquiv M.toSemifree.toDGModule.deg).toAddMonoidHom

theorem gluedHom_apply {n : ℤ} {x : M.toSemifree.toDGModule.carrier}
    (hx : x ∈ M.toSemifree.toDGModule.deg n) :
    gluedHom φ x = (pieceHom φ n ⟨x, hx⟩).1 := by
  let := M.toSemifree.toDGModule.isInternal.chooseDecomposition
  change DirectSum.toAddMonoid (valueHom φ) (decompose M.toSemifree.toDGModule.deg x) = _
  rw [decompose_of_mem _ hx, toAddMonoid_of]
  rfl

/-- A map of complexes of Weyl modules, as a map of modules with connection. -/
def ofWeylHom : M ⟶ N where
  toLinearMap :=
    { toFun := gluedHom φ
      map_add' := (gluedHom φ).map_add
      map_smul' := fun p x => by
        induction x using ConnectionModule.homogeneous_induction with
        | zero => simp
        | add x y hx hy => simp only [smul_add, map_add, hx, hy]
        | homogeneous n x hx =>
          have hp : p • x ∈ M.toSemifree.toDGModule.deg n := by
            simpa using M.toSemifree.toDGModule.smul_mem (CommDGAlgCat.mem_degreeZeroDeg_zero p) hx
          rw [gluedHom_apply φ hp, RingHom.id_apply, gluedHom_apply φ hx]
          exact congrArg Subtype.val (pieceHom_smul φ n p ⟨x, hx⟩) }
  map_mem {n x} hx := by
    show gluedHom φ x ∈ _
    rw [gluedHom_apply φ hx]
    exact (pieceHom φ n ⟨x, hx⟩).2
  map_d x := by
    show gluedHom φ _ = N.toSemifree.toDGModule.d (gluedHom φ x)
    induction x using ConnectionModule.homogeneous_induction with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | homogeneous n x hx =>
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (sub_add_cancel n 1).symm⟩
      have hd : M.toSemifree.toDGModule.d x ∈ M.toSemifree.toDGModule.deg m := by
        simpa using M.toSemifree.toDGModule.d_mem hx
      rw [gluedHom_apply φ hx, gluedHom_apply φ hd]
      exact (pieceHom_d φ m ⟨x, hx⟩).symm
  map_del x := by
    show gluedHom φ _ = N.del (gluedHom φ x)
    induction x using ConnectionModule.homogeneous_induction with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | homogeneous n x hx =>
      rw [gluedHom_apply φ hx, gluedHom_apply φ (M.del_mem hx)]
      exact congrArg Subtype.val (pieceHom_del φ n ⟨x, hx⟩)

/-- The glued map gives back the map of complexes. -/
theorem toWeylComplex_map_ofWeylHom : (toWeylComplex k).map (ofWeylHom φ) = φ :=
  HomologicalComplex.Hom.ext (funext fun n => ModuleCat.hom_ext (LinearMap.ext fun x =>
    Subtype.ext (gluedHom_apply φ (show M.piece n from x).2)))

end ConnectionModule

namespace DeRhamLine

/-- A map of modules with connection is determined by the map of Weyl complexes. -/
instance toWeylComplex_faithful : (toWeylComplex k).Faithful where
  map_injective {M N} {f g} h := by
    refine ConnectionModule.Hom.ext (LinearMap.ext fun x => ?_)
    induction x using ConnectionModule.homogeneous_induction with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | homogeneous n x hx =>
      exact congrArg Subtype.val (ConcreteCategory.congr_hom
        (congrArg (fun F => HomologicalComplex.Hom.f F n) h)
          ((M.pieceConnection n).sectionOf (⟨x, hx⟩ : M.piece n)))

/-- A map of Weyl complexes comes from a map of modules with connection. -/
instance toWeylComplex_full : (toWeylComplex k).Full where
  map_surjective φ := ⟨ConnectionModule.ofWeylHom φ, ConnectionModule.toWeylComplex_map_ofWeylHom φ⟩

end DeRhamLine

end DerivedGeometry
