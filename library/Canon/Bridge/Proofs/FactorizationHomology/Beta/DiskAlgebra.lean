/-
The value of a disk algebra at a surface from its readings on families of planes in coordinates.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Beta.Adapter
import Canon.Bridge.Proofs.FactorizationHomology.Configurations.ReadingProjections
import Canon.Bridge.Proofs.FactorizationHomology.Products.SymMon
import Canon.Bridge.Proofs.FactorizationHomology.Reading.Surfaces

/-!
# Universal cocones of disk algebras

For a disk algebra whose readings on families of planes are, in coordinates, coherently the
tensor products over the fibres, a bicolimit of the representations of powers over a copy of a
surface is the vertex of a universal cocone of the functor that the algebra gives on unions of
disks.

## Main results

* `FactorizationHomology.Bridge.isUniversal_coverFunctor`: a disk algebra takes covers to
  universal functors.
* `FactorizationHomology.Bridge.exists_universal_of_diskAlgebra`: the universal cocone.
-/

universe w

open CategoryTheory Limits InfinityCat InfinityCat.OperadicNerve PrTensor PrTensor.PrOp.Fam
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace FactorizationHomology.Bridge

/-- A morphism with universal coordinates to a one-member family that uses every variable gives,
at the only member, a universal functor of several variables. -/
theorem IsUniversalHom.isUniversal_oneEval {k : Type w} [CommRing k] {X Y : PrOp.Fam.{w} k}
    {P : Pr.{w, w, w + 1} k} (eY : Y = single P) {f : X ⟶ Y} (hf : IsUniversalHom f)
    (hi : ∀ i, Hom.index f i ≠ none) :
    IsUniversal (piTests fun i => idTests (X.2 i)) (idTests P)
      (Hom.functor f ⋙ oneEval eY) := by
  subst eY
  exact hf.isUniversal_multi fun i =>
    (Option.ne_none_iff_exists'.1 (hi i)).choose_spec.trans
      (congrArg some (Subsingleton.elim _ _))

variable {k : Type w} [Field k] {H : Type w} [CommRing H] [HopfAlgebra k H]
  {A : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶ PrOp.{w} k}
  (hA : IsDiskAlgebra false false (PrOp.proj k) A)
  (c : ∀ n, Variables k H n ⥤ (readFunctor (diskData A)).obj ⟨_, isDiskFamily_planes n⟩)

/-- The member of a one-member family of the reading. -/
abbrev diskEval (D : {D : Surface.{w + 1} false // D.IsDiskUnion false}) :
    (readFunctor (diskData A)).obj (DiskFunctor.comapObj surfaceSingle isDiskFamily_singleObj D) ⥤
      (diskReading hA).obj D :=
  oneEval (readObj_singlePart (diskData_proj hA) isDiskFamily_singleObj D)

/-- A disk algebra takes the covers of unions of disks to universal functors of the coordinates
of the planes. -/
theorem isUniversal_coverFunctor
    (hc : ∀ n, IsUniversal (piTests fun _ : Fin n => idTests (comodPr k H))
      (piTests fun i => idTests ((readObj (diskData A) ⟨_, isDiskFamily_planes n⟩).2 i)) (c n))
    (D : {D : Surface.{w + 1} false // D.IsDiskUnion false}) (b : DiskCover D.1) :
    IsUniversal (piTests fun _ : Fin b.card => idTests (comodPr k H))
      (idTests (valuePr (diskReadingLinear hA) D))
      (coverFunctor (readFunctor (diskData A)) isDiskFamily_planes
        (fun D => isDiskFamily_singleObj D.1 D.2)
        (diskReadingLinear hA) (diskEval hA) c D b) := by
  refine (hc b.card).comp (T' := ((readFunctor (diskData A)).map
      ⟨_, isDiskFamily_planes b.card⟩
        (DiskFunctor.comapObj surfaceSingle isDiskFamily_singleObj D)).obj ⟨b.unionHom⟩ ⋙
        diskEval hA D) ?_
  have hA' : A.app _ ⟨edge b.unionHom, b.edge_unionHom_mem D.2⟩ =
      PrOp.edge (readHom (diskData A) (X := ⟨_, isDiskFamily_planes b.card⟩)
        (Y := DiskFunctor.comapObj surfaceSingle isDiskFamily_singleObj D) b.unionHom) :=
    (ConcreteCategory.congr_hom (congr_app (CellMap.toHom_ofHom A).symm _) _).trans
      ((diskData A).toHom_app_edge (partEdge (X := ⟨_, isDiskFamily_planes b.card⟩)
        (Y := DiskFunctor.comapObj surfaceSingle isDiskFamily_singleObj D) b.unionHom))
  exact (isUniversalHom_of_isSymMonFunctor hA.2 (b.isCoCartesianEdge_unionHom_disk D.2) _ hA'
    ).isUniversal_oneEval _ (index_readHom_ne_none (diskData_proj hA) _ fun _ =>
      Option.some_ne_none _)

/-- **The universal cocone of a disk algebra at a surface**: the readings on families of planes
being coherently the tensor products over the fibres in the coordinates `c`, a bicolimit of the
representations of powers is its vertex. -/
theorem exists_universal_of_diskAlgebra (T : SubsetTensor k H)
    (hc : ∀ n, IsUniversal (piTests fun _ : Fin n => idTests (comodPr k H))
      (piTests fun i => idTests ((readObj (diskData A) ⟨_, isDiskFamily_planes n⟩).2 i)) (c n))
    (κ : ∀ {l n} (φ : Disk2Op.planes.{w + 1} l ⟶ Disk2Op.planes n) (σ : Fin l → Fin n),
      (∀ a, OperadicNerve.Fam.Hom.index φ a = some (σ a)) →
        (c l ⋙ ((readFunctor (diskData A)).map ⟨_, isDiskFamily_planes l⟩
          ⟨_, isDiskFamily_planes n⟩).obj ⟨φ⟩ ≅ T.fibreValue σ ⋙ c n))
    (κ_id : ∀ {n} (σ : Fin n → Fin n)
      (hσ : ∀ a, OperadicNerve.Fam.Hom.index (𝟙 (Disk2Op.planes.{w + 1} n)) a = some (σ a))
      (υ : T.fibreValue σ ≅ 𝟭 _),
      (∀ x v j, Comod.Hom.toLinearMap (υ.hom.app x j) (T.fibrePure σ x v j) = v j) →
      ∀ y, (κ (𝟙 (Disk2Op.planes.{w + 1} n)) σ hσ).hom.app y ≫ (c n).map (υ.hom.app y) =
        ((readFunctor (diskData A)).mapId ⟨_, isDiskFamily_planes n⟩).hom.app ((c n).obj y))
    (κ_comp : ∀ {l m n} (φ : Disk2Op.planes.{w + 1} l ⟶ Disk2Op.planes m)
      (ψ : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes n)
      (χ : Disk2Op.planes.{w + 1} l ⟶ Disk2Op.planes n) (hχ : φ ≫ ψ = χ) (σ : Fin l → Fin m)
      (σ' : Fin m → Fin n) (σ'' : Fin l → Fin n)
      (hσ : ∀ a, OperadicNerve.Fam.Hom.index φ a = some (σ a))
      (hσ' : ∀ a, OperadicNerve.Fam.Hom.index ψ a = some (σ' a))
      (hσ'' : ∀ a, OperadicNerve.Fam.Hom.index χ a = some (σ'' a))
      (υ : T.fibreValue σ'' ≅ T.fibreValue σ ⋙ T.fibreValue σ'),
      (∀ x v j, Comod.Hom.toLinearMap (υ.hom.app x j) (T.fibrePure σ'' x v j) =
        T.fibrePure σ' _ (T.fibrePure σ x v) j) →
      ∀ y, (κ χ σ'' hσ'').hom.app y ≫ (c n).map (υ.hom.app y) =
        ((readFunctor (diskData A)).mapComp (D := ⟨_, isDiskFamily_planes l⟩)
            (D' := ⟨_, isDiskFamily_planes m⟩) (D'' := ⟨_, isDiskFamily_planes n⟩)
            φ ψ χ hχ).hom.app ((c l).obj y) ≫
          (((readFunctor (diskData A)).map ⟨_, isDiskFamily_planes m⟩
              ⟨_, isDiskFamily_planes n⟩).obj ⟨ψ⟩).map ((κ φ σ hσ).hom.app y) ≫
            (κ ψ σ' hσ').hom.app ((T.fibreValue σ).obj y))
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
  exists_universal_of_readings_single T (readFunctor (diskData A)) isDiskFamily_planes c κ κ_id
    κ_comp (continuous_singleFunctor_map fun j => Surface.Hom.injective j) isDiskFamily_singleObj
    (fun c => Cat.of (unaryValue (diskData_proj hA) isDiskFamily_singleObj c).carrier)
    (fun c => oneIncl (readObj_singlePart (diskData_proj hA) isDiskFamily_singleObj c))
    (diskEval hA) (fun _ => oneIncl_comp_oneEval _) (fun _ => oneEval_comp_oneIncl _)
    (diskReadingLinear hA) (isUniversal_coverFunctor hA c hc) q hσ

end FactorizationHomology.Bridge

end
