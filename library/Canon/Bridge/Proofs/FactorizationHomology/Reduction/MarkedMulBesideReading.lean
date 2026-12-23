/-
Forgetting the marked plane after multiplying two discs beside it, read.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedModuleReading
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedSites

/-!
# Multiplying beside the marked plane and forgetting it

When a map on marked surfaces gives the marked plane a braided module category, the two triangles
of the square that forgets the marked plane and multiplies two planes beside it read as the
projections and the tensor product, with identities for their isomorphisms.

* `tri_markedMul_forget`, `tri_forget_planesMul`: the triangles.
* `arr_inertTo_one`, `arr_keepLastTwo`, `arr_planesMulHom`: the morphisms.
* `readObj_plane`, `readObj_twoPlanes`: one and two planes read as one and two copies of the
  category.
-/

universe u w

open CategoryTheory MonoidalCategory Simplicial Opposite InfinityCat InfinityCat.OperadicNerve
  PrTensor PrTensor.PrOp.Fam

noncomputable section

namespace FactorizationHomology.Bridge

open MarkedPointSurface Mkd2Op

/-- Morphisms of marked families over morphisms of families, member by member. -/
theorem heq_forgetFam_map_of {m n : ℕ} {P : Fin m → MarkedPointSurface.{u}}
    {Q : Fin n → MarkedPointSurface.{u}} {P' : Fin m → Surface.{u} false}
    {Q' : Fin n → Surface.{u} false} (hP : ∀ i, (P i).surface = P' i)
    (hQ : ∀ j, (Q j).surface = Q' j) (F : @Quiver.Hom Families.{u} _ ⟨m, P⟩ ⟨n, Q⟩)
    (F' : @Quiver.Hom SurfaceFamilies.{u} _ ⟨m, P'⟩ ⟨n, Q'⟩)
    (h : ∀ i, (F.1 i = Sum.inl PUnit.unit ∧ F'.1 i = Sum.inl PUnit.unit) ∨
      ∃ (j : Fin n) (c : P i ⟶ Q j) (c' : P' i ⟶ Q' j), F.1 i = Sum.inr ⟨j, c⟩ ∧
        F'.1 i = Sum.inr ⟨j, c'⟩ ∧ c.1 ≍ c') : forgetFam.map F ≍ F' := by
  obtain rfl : (fun i => (P i).surface) = P' := funext hP
  obtain rfl : (fun j => (Q j).surface) = Q' := funext hQ
  refine heq_of_eq (Subtype.ext (funext fun i => ?_))
  rcases h i with ⟨h₁, h₂⟩ | ⟨j, c, c', h₁, h₂, h₃⟩
  · refine Eq.trans ?_ h₂.symm
    exact congrArg (mapComponent (hC := MarkedPointSurface.continuous_comp.{u})
      (hC' := Surface.continuous_comp.{u} false) (U' := Surface.forget.{u} false)
      forgetMarksFunctor) h₁
  · obtain rfl := eq_of_heq h₃
    refine Eq.trans ?_ h₂.symm
    exact congrArg (mapComponent (hC := MarkedPointSurface.continuous_comp.{u})
      (hC' := Surface.continuous_comp.{u} false) (U' := Surface.forget.{u} false)
      forgetMarksFunctor) h₁

theorem forgetFam_obj_plane :
    forgetFam.obj (markedOne MarkedPointSurface.plane.{u}).fam =
      Mfld2Op.single (Surface.plane false) :=
  rfl

theorem forgetFam_obj_twoPlanes :
    forgetFam.obj (markedPair MarkedPointSurface.plane.{u} MarkedPointSurface.plane).fam =
      Fam.copies _ _ 2 (Surface.plane.{u} false) :=
  congrArg (Sigma.mk 2) (funext fun i => by fin_cases i <;> rfl)

theorem forgetFam_markedPair_inertTo_one :
    forgetFam.map (inertTo (markedPair markedPlane.{w + 1} plane) (1 : Fin 2)).1 ≍
      Fam.memberHom (Mfld2Op.withDisk (Surface.plane.{w + 1} false)) 1 := by
  rw [inertTo_val]
  refine heq_forgetFam_map_of (fun i => by fin_cases i <;> rfl) (fun _ => rfl) _ _ fun i => ?_
  fin_cases i
  · exact Or.inl ⟨Fam.memberHom_apply_of_ne (markedPair markedPlane plane).fam
      (show (0 : Fin 2) ≠ 1 by decide),
      Fam.memberHom_apply_of_ne (Mfld2Op.withDisk (Surface.plane.{w + 1} false))
        (show (0 : Fin 2) ≠ 1 by decide)⟩
  · exact Or.inr ⟨(0 : Fin 1), _, _,
      Fam.memberHom_apply_self (markedPair markedPlane plane).fam (1 : Fin 2),
      Fam.memberHom_apply_self (Mfld2Op.withDisk (Surface.plane.{w + 1} false)) (1 : Fin 2),
      HEq.rfl⟩

theorem forgetFam_keepLastTwo :
    forgetFam.map (keepLastTwo markedPlane.{w + 1} plane plane).1 ≍
      Mfld2Op.forgetFirstHom (Surface.plane.{w + 1} false) := by
  refine heq_forgetFam_map_of (fun i => by fin_cases i <;> rfl)
    (fun j => by fin_cases j <;> rfl) _ _ fun i => ?_
  fin_cases i
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨(0 : Fin 2), _, _, rfl, rfl, HEq.rfl⟩
  · exact Or.inr ⟨(1 : Fin 2), _, _, rfl, rfl, HEq.rfl⟩

theorem forgetFam_planesMulHom :
    forgetFam.map planesMulHom.{u}.1 ≍ Disk2Op.mulMap.toHom.{u} := by
  refine heq_forgetFam_map_of (fun i => by fin_cases i <;> rfl) (fun _ => rfl) _ _ fun i => ?_
  fin_cases i
  · exact Or.inr ⟨(0 : Fin 1), _, _, rfl, rfl, HEq.rfl⟩
  · exact Or.inr ⟨(0 : Fin 1), _, _, rfl, rfl, HEq.rfl⟩

/-- A plane, as a family of the part. -/
abbrev planeObj : {_X : coveringClass.{w + 1}.Wide // True} :=
  ⟨markedOne plane, trivial⟩

/-- Two planes, as a family of the part. -/
abbrev twoPlanes : {_X : coveringClass.{w + 1}.Wide // True} :=
  ⟨markedPair plane plane, trivial⟩

section Readings

variable {k : Type w} [CommRing k] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k}
  {A M : CategoryTheory.Pr.{w, w, w + 1} k} [MonoidalCategory A.carrier]
  [BraidedCategory A.carrier] [MonoidalRightAction A.carrier M.carrier]
  {E : TensorCat.BraidedModuleCategory A.carrier M.carrier}
  (hM : IsMarkedPointModuleOf ((Disk2MkdOp.{w + 1}).ι ≫ 𝔾) A M E)

include hM

/-- Multiplying beside the marked plane and forgetting it reads as the tensor product on the
last two factors. -/
theorem tri_markedMul_forget :
    (⟨readObj (markedData 𝔾) markedPlaneDisks, readObj (markedData 𝔾) markedPlaneDisk,
      readObj (markedData 𝔾) planeObj, readHom (markedData 𝔾) markedMulBeside,
      readHom (markedData 𝔾) (X := markedPlaneDisk) (Y := planeObj)
        (inertTo (markedPair markedPlane plane) (1 : Fin 2)),
      readHom (markedData 𝔾) (X := markedPlaneDisks) (Y := planeObj)
        (markedMulBeside ≫ inertTo (markedPair markedPlane plane) (1 : Fin 2)),
      readComp (markedData 𝔾) (X := markedPlaneDisks) (Y := markedPlaneDisk) (Z := planeObj)
        markedMulBeside (inertTo (markedPair markedPlane plane) (1 : Fin 2)) _ rfl⟩ : Tri k) =
      ⟨_, _, _, actionTensorHom A M hM.tensor, Hom.proj (pair M A) 1, _,
        𝟙 (actionTensorHom A M hM.tensor ≫ Hom.proj (pair M A) 1)⟩ := by
  obtain ⟨-, ⟨⟨x, _⟩, y, ⟨hx, -⟩, _, hxe, -⟩, -⟩ := hM
  change 𝔾.app _ x = _ at hxe
  obtain ⟨e, γ, hγ, rfl⟩ := exists_partTriangle_of_liftUpTo
    (A := markedTriple markedPlane plane plane)
    (B := markedPair markedPlane plane) (C := markedOne plane) (n := 2)
    (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)
    (fun i => by fin_cases i; rfl) forgetFam_obj_triple forgetFam_obj_pair forgetFam_obj_plane
    forgetFam_markedMulBeside forgetFam_markedPair_inertTo_one hx
  obtain rfl : e = markedMulBeside ≫ inertTo (markedPair markedPlane plane) (1 : Fin 2) :=
    FamClass.wide_ext (injective_famFunctor_map _ _ (eq_of_heq
      (((congrArg (fun m => forgetFam.map m.1) γ.source.symm).heq).trans ((hγ 0).trans
        ((heq_forgetFam_comp forgetFam_obj_triple forgetFam_obj_pair forgetFam_obj_plane
          forgetFam_markedMulBeside forgetFam_markedPair_inertTo_one).symm)))))
  obtain rfl : γ = Path.refl _ := Path.ext (funext fun t => path_lift_unique γ (Path.refl _) hγ
    (fun _ => heq_forgetFam_comp forgetFam_obj_triple forgetFam_obj_pair forgetFam_obj_plane
      forgetFam_markedMulBeside forgetFam_markedPair_inertTo_one) t)
  exact CellMap.tri_eq_of_app_triangle 𝔾 _ _ _ _ hxe

/-- Forgetting the marked plane and multiplying reads as the tensor product on the last two
factors. -/
theorem tri_forget_planesMul :
    (⟨readObj (markedData 𝔾) markedPlaneDisks, readObj (markedData 𝔾) twoPlanes,
      readObj (markedData 𝔾) planeObj,
      readHom (markedData 𝔾) (X := markedPlaneDisks) (Y := twoPlanes)
        (keepLastTwo markedPlane plane plane),
      readHom (markedData 𝔾) (X := twoPlanes) (Y := planeObj) planesMulHom,
      readHom (markedData 𝔾) (X := markedPlaneDisks) (Y := planeObj)
        (keepLastTwo markedPlane plane plane ≫ planesMulHom),
      readComp (markedData 𝔾) (X := markedPlaneDisks) (Y := twoPlanes) (Z := planeObj)
        (keepLastTwo markedPlane plane plane) planesMulHom _ rfl⟩ : Tri k) =
      ⟨_, _, _, Hom.tripleSndThd M A A, tensorHom A hM.tensor, _,
        𝟙 (Hom.tripleSndThd M A A ≫ tensorHom A hM.tensor)⟩ := by
  obtain ⟨-, ⟨x, ⟨y, _⟩, ⟨-, hy⟩, _, -, hye⟩, -⟩ := hM
  change 𝔾.app _ y = _ at hye
  obtain ⟨e, γ, hγ, rfl⟩ := exists_partTriangle_of_liftUpTo
    (A := markedTriple markedPlane plane plane)
    (B := markedPair plane plane) (C := markedOne plane) (n := 1)
    (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)
    (fun i => by fin_cases i; rfl) forgetFam_obj_triple forgetFam_obj_twoPlanes forgetFam_obj_plane
    forgetFam_keepLastTwo forgetFam_planesMulHom hy
  obtain rfl : e = keepLastTwo markedPlane plane plane ≫ planesMulHom :=
    FamClass.wide_ext (injective_famFunctor_map _ _ (eq_of_heq
      (((congrArg (fun m => forgetFam.map m.1) γ.source.symm).heq).trans ((hγ 0).trans
        ((heq_forgetFam_comp forgetFam_obj_triple forgetFam_obj_twoPlanes forgetFam_obj_plane
          forgetFam_keepLastTwo forgetFam_planesMulHom).symm)))))
  obtain rfl : γ = Path.refl _ := Path.ext (funext fun t => path_lift_unique γ (Path.refl _) hγ
    (fun _ => heq_forgetFam_comp forgetFam_obj_triple forgetFam_obj_twoPlanes forgetFam_obj_plane
      forgetFam_keepLastTwo forgetFam_planesMulHom) t)
  exact CellMap.tri_eq_of_app_triangle 𝔾 _ _ _ _ hye

/-- Keeping the disc reads as the second projection. -/
theorem arr_inertTo_one :
    (⟨_, _, readHom (markedData 𝔾) (X := markedPlaneDisk) (Y := planeObj)
      (inertTo (markedPair markedPlane plane) (1 : Fin 2))⟩ : Arr k) =
      ⟨_, _, Hom.proj (pair M A) 1⟩ :=
  congrArg (fun T : Tri k => (⟨T.pt₁, T.pt₂, T.hom₁₂⟩ : Arr k)) (tri_markedMul_forget hM)

/-- Forgetting the marked plane reads as the last two projections. -/
theorem arr_keepLastTwo :
    (⟨_, _, readHom (markedData 𝔾) (X := markedPlaneDisks) (Y := twoPlanes)
      (keepLastTwo markedPlane plane plane)⟩ : Arr k) = ⟨_, _, Hom.tripleSndThd M A A⟩ :=
  congrArg (fun T : Tri k => (⟨T.pt₀, T.pt₁, T.hom₀₁⟩ : Arr k)) (tri_forget_planesMul hM)

/-- The product of two planes reads as the tensor product. -/
theorem arr_planesMulHom :
    (⟨_, _, readHom (markedData 𝔾) (X := twoPlanes) (Y := planeObj) planesMulHom⟩ : Arr k) =
      ⟨_, _, tensorHom A hM.tensor⟩ :=
  congrArg (fun T : Tri k => (⟨T.pt₁, T.pt₂, T.hom₁₂⟩ : Arr k)) (tri_forget_planesMul hM)

/-- One plane reads as the category. -/
theorem readObj_plane : readObj (markedData 𝔾) planeObj.{w} = single A :=
  congrArg Arr.tgt (arr_planesMulHom hM)

/-- Two planes read as two copies of the category. -/
theorem readObj_twoPlanes : readObj (markedData 𝔾) twoPlanes.{w} = pair A A :=
  congrArg Arr.src (arr_planesMulHom hM)

end Readings

end FactorizationHomology.Bridge

end
