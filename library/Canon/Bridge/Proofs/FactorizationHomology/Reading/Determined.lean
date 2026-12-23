/-
The triangles of a disk algebra are those of the functor read from it.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Extension.DiskRestriction
import Canon.Bridge.Proofs.FactorizationHomology.Reading.Surfaces
import Canon.Bridge.Proofs.FactorizationHomology.Reading.UnarySimplices

/-!
# A disk algebra and its reading

* `tri_eq_compCell`: a triangle of families that have one member is that of the functors of the
  members.
* `imageTri_eq_sideTriangle_diskReading`: on a 2-simplex of surfaces over the disks a disk algebra
  has the triangle of the functor read from it.
-/

open CategoryTheory CategoryTheory.Limits Simplicial Opposite InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam DiskFunctor LinearStructure

universe w

variable {k : Type w} [CommRing k]

/-- A triangle of families that have one member is that of the functors of the members. -/
theorem tri_eq_compCell {X Y Z : PrOp.Fam.{w} k} {A B D : Pr.{w, w, w + 1} k}
    (eX : X = single A) (eY : Y = single B) (eZ : Z = single D) (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : X ⟶ Z) (hf : ∀ i, Hom.index f i ≠ none) (hg : ∀ i, Hom.index g i ≠ none)
    (hh : ∀ i, Hom.index h i ≠ none) (a : h ⟶ f ≫ g) (hF hG hH)
    (θ : (oneIncl eX ⋙ Hom.functor h) ⋙ oneEval eZ ≅
      ((oneIncl eX ⋙ Hom.functor f) ⋙ oneEval eY) ⋙ (oneIncl eY ⋙ Hom.functor g) ⋙ oneEval eZ)
    (p : ∀ x, (oneEval eZ).obj ((Hom.functor (f ≫ g)).obj ((oneIncl eX).obj x)) =
      (((oneIncl eX ⋙ Hom.functor f) ⋙ oneEval eY) ⋙
        (oneIncl eY ⋙ Hom.functor g) ⋙ oneEval eZ).obj x)
    (hθ : ∀ x, θ.hom.app x =
      (oneEval eZ).map (cellApp a ((oneIncl eX).obj x)) ≫ eqToHom (p x)) :
    (⟨X, Y, Z, f, g, h, a⟩ : Tri k) =
      ⟨single A, single B, single D, Hom.ofFunctor _ hF, Hom.ofFunctor _ hG, Hom.ofFunctor _ hH,
        compCell hH hF hG θ⟩ := by
  subst eX eY eZ
  have hi : ∀ {E E' : Pr.{w, w, w + 1} k} (m : single E ⟶ single E'),
      (∀ i, Hom.index m i ≠ none) → Hom.index m (0 : Fin 1) = some 0 := fun m hm => by
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hm (0 : Fin 1))
    exact hj.trans (congrArg some (Subsingleton.elim _ _))
  refine OrderData.tri_mk_eq (Hom.ofFunctor_toFunctor f (hi f hf)).symm
    (Hom.ofFunctor_toFunctor g (hi g hg)).symm (Hom.ofFunctor_toFunctor h (hi h hh)).symm ?_
  refine cell_ext fun x => funext fun i => ?_
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim _ _
  obtain ⟨x, rfl⟩ : ∃ y, x = (oneIncl (rfl : single A = single A)).obj y :=
    ⟨x (0 : Fin 1), funext fun j => by obtain rfl : j = (0 : Fin 1) := Subsingleton.elim _ _; rfl⟩
  refine Eq.trans ?_ (hθ x).symm
  rw [cellApp_comp, cellApp_comp, cellApp_eqToHom, cellApp_eqToHom]
  refine (congrArg₂ (· ≫ ·) (eqToHom_apply _ _)
    (congrArg (_ ≫ ·) (eqToHom_apply _ _))).trans ?_
  exact Category.id_comp _

section Unary

variable {C : Type (w + 2)} [Category.{w + 1} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type (w + 1)} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {Q : OperadicNerve.Fam U hC → Prop} {P : C → Prop}
  {D : CellMap k (familyPart Q : SSet.{w + 2})}
  (hD : D.toHom ≫ PrOp.proj k = (familyPart Q).ι ≫ OperadicNerve.proj U hC)
  (hU : ∀ {X Y : C} (f : X ⟶ Y), Function.Injective (U.map f))
  (hQ : ∀ c, P c → Q (OperadicNerve.Fam.singleObj U hC c)) {X Y Z : {X : C // P X}}

theorem unaryFunctor_map_mk_app {f g : X.1 ⟶ Y.1} (γ : Path f g)
    (x : (unaryValue hD hQ X).carrier) :
    (((unaryFunctor hD hU hQ).map X Y).map (X := ⟨f⟩) (Y := ⟨g⟩)
        (Path.Homotopic.Quotient.mk γ)).app x =
      (oneEval (readObj_singlePart hD hQ Y)).map
        (cellApp (readPath D (X := singlePart hQ X) (Y := singlePart hQ Y)
            (γ.map (continuous_singleFunctor_map (hC := hC) hU _ _)))
          ((oneIncl (readObj_singlePart hD hQ X)).obj x)) :=
  rfl

theorem unaryFunctor_mapComp_app (f : X.1 ⟶ Y.1) (g : Y.1 ⟶ Z.1) (h : X.1 ⟶ Z.1)
    (w₀ : f ≫ g = h) (x : (unaryValue hD hQ X).carrier) :
    ((unaryFunctor hD hU hQ).mapComp f g h w₀).hom.app x =
      (oneEval (readObj_singlePart hD hQ Z)).map
        (cellApp (readComp D (X := singlePart hQ X) (Y := singlePart hQ Y) (Z := singlePart hQ Z)
            ((singleFunctor (hC := hC) hU).map f) ((singleFunctor hU).map g)
            ((singleFunctor hU).map h)
            (((singleFunctor hU).map_comp f g).symm.trans (congrArg _ w₀)))
          ((oneIncl (readObj_singlePart hD hQ X)).obj x)) ≫
        eqToHom (congrArg (fun Φ => Φ.obj x) (congrArg
          (fun Ψ => ((oneIncl (readObj_singlePart hD hQ X) ⋙
            Hom.functor (readHom D (X := singlePart hQ X) (Y := singlePart hQ Y)
              ((singleFunctor (hC := hC) hU).map f))) ⋙ Ψ) ⋙
              Hom.functor (readHom D (X := singlePart hQ Y) (Y := singlePart hQ Z)
                ((singleFunctor (hC := hC) hU).map g)) ⋙
                oneEval (readObj_singlePart hD hQ Z))
          (oneEval_comp_oneIncl (readObj_singlePart hD hQ Y)).symm)) := by
  refine (NatTrans.comp_app _ _ x).trans ?_
  rw [eqToIso.hom]
  refine congrArg₂ (· ≫ ·) ?_ ?_
  · rfl
  · exact eqToHom_app _ x

end Unary

variable {A : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶ PrOp.{w} k}

/-- The triangle of data at two morphisms of one-member families and a path to their composite. -/
theorem tri_partTriangle_eq_sideTriangle (hA : IsDiskAlgebra false false (PrOp.proj k) A)
    {S T R : {S : Surface.{w + 1} false // S.IsDiskUnion false}} {f : S.1 ⟶ T.1} {g : T.1 ⟶ R.1}
    {h : S.1 ⟶ R.1} (c : Path h (f ≫ g)) (hR : ¬ IsLargeSurface.{w + 1, w} R.1) :
    (diskData A).tri
        (partTriangle (X := singlePart isDiskFamily_singleObj S)
          (Y := singlePart isDiskFamily_singleObj T) (Z := singlePart isDiskFamily_singleObj R)
          ((singleFunctor (hC := Surface.continuous_comp.{w + 1} false)
            (fun j => Surface.Hom.injective j)).map f)
          ((singleFunctor (fun j => Surface.Hom.injective j)).map g)
          ((c.map (continuous_singleFunctor_map (fun j => Surface.Hom.injective j) _ _)).cast rfl
            ((singleFunctor (fun j => Surface.Hom.injective j)).map_comp _ _).symm)) =
      sideTriangle (D := S) (D' := T)
        (Pick.taut (L := diskReadingLinear hA) (Large := IsLargeSurface.{w + 1, w}) R hR)
        (Path.Homotopic.Quotient.mk c) := by
  let Φ := singleFunctor (U := Surface.forget.{w + 1} false)
    (hC := Surface.continuous_comp.{w + 1} false) (fun j => Surface.Hom.injective j)
  let hD := diskData_proj hA
  let w₀ : Φ.map f ≫ Φ.map g = Φ.map (f ≫ g) := (Φ.map_comp f g).symm
  let S' := singlePart (Q := IsDiskFamily.{w}) isDiskFamily_singleObj S
  let T' := singlePart (Q := IsDiskFamily.{w}) isDiskFamily_singleObj T
  let R' := singlePart (Q := IsDiskFamily.{w}) isDiskFamily_singleObj R
  let f' : S'.1 ⟶ T'.1 := Φ.map f
  let g' : T'.1 ⟶ R'.1 := Φ.map g
  let h' : S'.1 ⟶ R'.1 := Φ.map h
  refine tri_eq_compCell (readObj_singlePart hD isDiskFamily_singleObj S)
    (readObj_singlePart hD isDiskFamily_singleObj T)
    (readObj_singlePart hD isDiskFamily_singleObj R) _ _ _
    (index_readHom_ne_none hD f' fun _ => Option.some_ne_none _)
    (index_readHom_ne_none hD g' fun _ => Option.some_ne_none _)
    (index_readHom_ne_none hD h' fun _ => Option.some_ne_none _) _ _ _ _ _
    (fun x => congrArg (fun Φ => Φ.obj x) (congrArg
      (fun Ψ => ((oneIncl (readObj_singlePart hD isDiskFamily_singleObj S) ⋙
        Hom.functor (readHom (diskData A) f')) ⋙ Ψ) ⋙
          Hom.functor (readHom (diskData A) g') ⋙
            oneEval (readObj_singlePart hD isDiskFamily_singleObj R))
      (oneEval_comp_oneIncl (readObj_singlePart hD isDiskFamily_singleObj T)).symm))
    fun x => ?_
  have hcell := readCell_eq (diskData A) (X := singlePart isDiskFamily_singleObj S)
    (Y := singlePart isDiskFamily_singleObj T) (Z := singlePart isDiskFamily_singleObj R) w₀
    ((c.map (continuous_singleFunctor_map (fun j => Surface.Hom.injective j) _ _)).cast rfl w₀)
    (c.map (continuous_singleFunctor_map (fun j => Surface.Hom.injective j) _ _))
    (Path.Homotopic.refl _)
  refine Eq.symm ((congrArg (fun m => (oneEval (readObj_singlePart hD isDiskFamily_singleObj R)).map
    (cellApp m ((oneIncl (readObj_singlePart hD isDiskFamily_singleObj S)).obj x)) ≫ _)
      hcell).trans ?_)
  refine Eq.trans ?_ ((NatTrans.comp_app _ _ x).trans (congrArg₂ (· ≫ ·)
    (unaryFunctor_map_mk_app hD (fun j => Surface.Hom.injective j) isDiskFamily_singleObj c x)
    (unaryFunctor_mapComp_app hD (fun j => Surface.Hom.injective j) isDiskFamily_singleObj f g
      (f ≫ g) rfl x))).symm
  exact (congrArg (· ≫ _) ((congrArg (oneEval _).map (cellApp_comp _ _ _)).trans
    ((oneEval _).map_comp _ _))).trans (Category.assoc _ _ _)

/-- On a 2-simplex of surfaces over the disks a disk algebra has the triangle of the functor read
from it. -/
theorem imageTri_eq_sideTriangle_diskReading (hA : IsDiskAlgebra false false (PrOp.proj k) A)
    (σ : (disksInSurfaces.{w} : SSet.{w + 2}) _⦋2⦌) :
    imageTri ((Disk2Op.{w + 1} false false).fromPreimage _ ≫ A) σ (i := 0) (j := 1) (l := 2)
        (by decide) (by decide) =
      sideTriangle (D := ⟨_, mem_disks_vertexMember σ ⟨0⟩⟩)
        (D' := ⟨_, mem_disks_vertexMember σ ⟨1⟩⟩)
        (Pick.taut (L := diskReadingLinear hA) (Large := IsLargeSurface.{w + 1, w})
          ⟨_, mem_disks_vertexMember σ ⟨2⟩⟩ (not_isLargeSurface_of_isDiskUnion
            (mem_disks_vertexMember σ ⟨2⟩)))
        ((isUnarySimplex_simplexFunctor (disksInSurfaces.ι.app (op ⦋2⦌) σ)).triangleClass
          (show (⟨0⟩ : ULift.{w + 1} (Fin 3)) ≤ ⟨1⟩ from (show (0 : Fin 3) ≤ 1 by decide))
          (show (⟨1⟩ : ULift.{w + 1} (Fin 3)) ≤ ⟨2⟩ from (show (1 : Fin 3) ≤ 2 by decide))) := by
  obtain ⟨c, hc, hσ⟩ := exists_eq_triangle_components (fun j => Surface.Hom.injective j)
    (disksInSurfaces.ι.app (op ⦋2⦌) σ).1
    (isUnarySimplex_simplexFunctor (disksInSurfaces.ι.app (op ⦋2⦌) σ))
    (show (0 : Fin 3) ≤ 1 by decide) (show (1 : Fin 3) ≤ 2 by decide)
  refine Eq.trans ?_ ((tri_partTriangle_eq_sideTriangle hA
    (S := ⟨_, mem_disks_vertexMember σ ⟨0⟩⟩) (T := ⟨_, mem_disks_vertexMember σ ⟨1⟩⟩)
    (R := ⟨_, mem_disks_vertexMember σ ⟨2⟩⟩) c _).trans (congrArg (fun q => sideTriangle _ q) hc))
  refine Eq.trans ?_ (tri_ofHom A _).symm
  exact congrArg (fun τ => imageTri A τ (i := 0) (j := 1) (l := 2) (by decide) (by decide))
    (Subtype.ext hσ)

end FactorizationHomology.Bridge

end
