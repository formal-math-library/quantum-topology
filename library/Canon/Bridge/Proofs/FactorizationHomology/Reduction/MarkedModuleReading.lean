/-
The braided module category of the marked plane, read from a map on marked surfaces.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Configurations.ReadingTransport
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedLifts

/-!
# Reading the braided module category at a marked point

When a map on marked surfaces gives the marked plane the braided module category `(M, E)`, its
reading has the categories of the action at the marked plane alone and beside one and two discs,
the attachment and its companions read as the functors of the action, and isotopies over those of
associativity, of the unit and of the loop around the marked point read as the associator, the
unitor and the monodromy.

* `readObj_markedPlane`, `readObj_markedPlaneDisk`, `readObj_markedPlaneDisks`: the categories.
* `exists_tri_markedAssoc`, `tri_markedLoop`: the isomorphisms.
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite InfinityCat InfinityCat.OperadicNerve
  PrTensor PrTensor.PrOp.Fam

noncomputable section

namespace FactorizationHomology.Bridge

open MarkedPointSurface Mkd2Op

section Readings

variable {k : Type w} [CommRing k] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k}

/-- The marked plane, as a family of the part. -/
abbrev markedPlaneObj : {_X : coveringClass.{w + 1}.Wide // True} :=
  ⟨markedOne markedPlane, trivial⟩

/-- The marked plane and a plane. -/
abbrev markedPlaneDisk : {_X : coveringClass.{w + 1}.Wide // True} :=
  ⟨markedPair markedPlane plane, trivial⟩

/-- The marked plane and two planes. -/
abbrev markedPlaneDisks : {_X : coveringClass.{w + 1}.Wide // True} :=
  ⟨markedTriple markedPlane plane plane, trivial⟩

section Lift

variable {A B C : {_X : coveringClass.{w + 1}.Wide // True}} (hA : IsFirstMarked A.1.fam)
  (hB : IsFirstMarked B.1.fam) (hC : IsFirstMarked C.1.fam) {X Y Z : SurfaceFamilies.{w + 1}}
  (eA : forgetFam.obj A.1.fam = X) (eB : forgetFam.obj B.1.fam = Y)
  (eC : forgetFam.obj C.1.fam = Z) {A₀ B₀ C₀ : PrOp.Fam.{w} k} {x : (Mkd2Op.{w + 1}).1 _⦋2⦌}

include hA hB hC eA eB eC

/-- A lifted triangle of a composite, read. -/
theorem tri_readComp_of_lift {f : A.1 ⟶ B.1} {g : B.1 ⟶ C.1} {f₀ : X ⟶ Y} {g₀ : Y ⟶ Z}
    (hf : forgetFam.map f.1 ≍ f₀) (hg : forgetFam.map g.1 ≍ g₀)
    (hx : IsFirstMarkedLift x (OperadicNerve.triangle f₀ g₀ (Path.refl _)))
    {f' : A₀ ⟶ B₀} {g' : B₀ ⟶ C₀} {h' : A₀ ⟶ C₀} {a' : h' ⟶ f' ≫ g'}
    (hS : 𝔾.app (op ⦋2⦌) x = PrOp.triangle f' g' a') :
    (markedData 𝔾).tri (partTriangle f g ((Path.refl (f ≫ g)).cast rfl rfl)) =
      ⟨A₀, B₀, C₀, f', g', h', a'⟩ := by
  obtain ⟨h, γ, hγ, rfl⟩ := exists_partTriangle_of_lift hA hB hC eA eB eC hf hg hx
  obtain rfl : h = f ≫ g := FamClass.wide_ext (injective_famFunctor_map _ _ (eq_of_heq
    (((congrArg (fun m : A.1 ⟶ C.1 => forgetFam.map m.1) γ.source.symm).heq).trans
      ((hγ 0).trans (heq_forgetFam_comp eA eB eC hf hg).symm))))
  obtain rfl : γ = Path.refl (f ≫ g) := Path.ext (funext fun t => path_lift_unique γ
    (Path.refl _) hγ (fun _ => heq_forgetFam_comp eA eB eC hf hg) t)
  exact CellMap.tri_eq_of_app_triangle 𝔾 _ f' g' a' hS

omit hB eB in
/-- A lifted homotopy, read. -/
theorem tri_of_lift_homotopy {e h : A.1 ⟶ C.1} (γ : Path e h) {e₀ h₀ : X ⟶ Z}
    {γ₀ : Path e₀ h₀} (hγ : ∀ t, forgetFam.map (γ t).1 ≍ γ₀ t)
    (hx : IsFirstMarkedLift x (OperadicNerve.homotopy γ₀)) {h' e' : A₀ ⟶ C₀} {p' : e' ⟶ h'}
    (hT : 𝔾.app (op ⦋2⦌) x = PrOp.homotopy p') :
    (markedData 𝔾).tri (partTriangle h (𝟙 C.1) (γ.cast rfl (Category.comp_id h))) =
      ⟨A₀, C₀, C₀, h', 𝟙 C₀, e', p' ≫ eqToHom (Category.comp_id h').symm⟩ := by
  have hh : forgetFam.map h.1 ≍ h₀ := by
    have := hγ 1
    rwa [γ.target, γ₀.target] at this
  obtain ⟨h₁, γ₁, hγ₁, rfl⟩ :=
    exists_partTriangle_of_lift hA hC hC eA eC eC hh (heq_forgetFam_id eC) hx
  obtain rfl : h₁ = e := FamClass.wide_ext (injective_famFunctor_map _ _ (eq_of_heq
    (((congrArg (fun m : A.1 ⟶ C.1 => forgetFam.map m.1) γ₁.source.symm).heq).trans
      ((hγ₁ 0).trans ((hγ 0).symm.trans
        (congrArg (fun m : A.1 ⟶ C.1 => forgetFam.map m.1) γ.source).heq)))))
  obtain rfl : γ₁ = γ.cast rfl (Category.comp_id h) := Path.ext (funext fun t =>
    path_lift_unique γ₁ (γ.cast rfl (Category.comp_id h)) hγ₁ hγ t)
  exact CellMap.tri_eq_of_app_triangle 𝔾 _ _ _ _ (hT.trans
    (congrArg (fun q => PrOp.triangle h' (𝟙 C₀) q)
      ((Category.comp_id p').symm.trans (congrArg (p' ≫ ·) (eqToHom_refl _ rfl).symm))))

end Lift

variable {A M : CategoryTheory.Pr.{w, w, w + 1} k} [MonoidalCategory A.carrier]
  [BraidedCategory A.carrier] [MonoidalRightAction A.carrier M.carrier]
  {E : TensorCat.BraidedModuleCategory A.carrier M.carrier}
  (hM : IsMarkedPointModuleOf ((Disk2MkdOp.{w + 1}).ι ≫ 𝔾) A M E)

include hM

/-- The tensor product is cocontinuous and linear in each variable. -/
theorem _root_.FactorizationHomology.IsMarkedPointModuleOf.tensor :
    IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier)) := by
  obtain ⟨⟨_, _, _, _, _, _, -, ⟨h, -⟩, -⟩, -⟩ := hM
  exact h

/-- The action is cocontinuous and linear in each variable. -/
theorem _root_.FactorizationHomology.IsMarkedPointModuleOf.act : IsCocontinuousMultilinear k
    (uncurry₂ (MonoidalRightAction.curriedAction A.carrier M.carrier).flip) := by
  obtain ⟨⟨_, _, _, _, _, _, -, ⟨-, h, -⟩, -⟩, -⟩ := hM
  exact h

/-- Multiplying beside the marked plane before attaching, and an isotopy over that of
associativity followed by attaching twice, read as triangles over the associator. -/
theorem exists_tri_markedAssoc
    (γ : Path (markedMulBeside.{w + 1} ≫ dotHom) (markedDotBeside ≫ dotHom))
    (hγ : ∀ t, forgetFam.map (γ t).1 ≍
      Mfld2Op.attachAssocPath _ Surface.isProperAtEnd_id t) :
    ∃ (h : triple M A A ⟶ single M)
      (a : h ⟶ actionTensorHom A M hM.tensor ≫ actionHom A M hM.act),
      (⟨readObj (markedData 𝔾) markedPlaneDisks, readObj (markedData 𝔾) markedPlaneDisk,
        readObj (markedData 𝔾) markedPlaneObj, readHom (markedData 𝔾) markedMulBeside,
        readHom (markedData 𝔾) dotHom, readHom (markedData 𝔾) (markedMulBeside ≫ dotHom),
        readComp (markedData 𝔾) (X := markedPlaneDisks) (Y := markedPlaneDisk)
          (Z := markedPlaneObj) markedMulBeside dotHom _ rfl⟩ : Tri k) =
        ⟨_, _, _, actionTensorHom A M hM.tensor, actionHom A M hM.act, h, a⟩ ∧
      (⟨readObj (markedData 𝔾) markedPlaneDisks, readObj (markedData 𝔾) markedPlaneDisk,
        readObj (markedData 𝔾) markedPlaneObj, readHom (markedData 𝔾) markedDotBeside,
        readHom (markedData 𝔾) dotHom, readHom (markedData 𝔾) (markedMulBeside ≫ dotHom),
        readPath (markedData 𝔾) (X := markedPlaneDisks) (Y := markedPlaneObj) γ ≫
          readComp (markedData 𝔾) (X := markedPlaneDisks) (Y := markedPlaneDisk)
            (Z := markedPlaneObj) markedDotBeside dotHom _ rfl⟩ : Tri k) =
        ⟨_, _, _, actionLeftHom A M hM.act, actionHom A M hM.act, h,
          a ≫ actionAssocCell A M hM.tensor hM.act⟩ := by
  obtain ⟨⟨_, _, _, _, _, _, ⟨xt, xl, xa, -⟩, ⟨_, _, ⟨h, a, hm, h', a', p, hl, hp, e⟩, -⟩, -⟩, -⟩ := hM
  refine ⟨h, a, tri_readComp_of_lift (A := markedPlaneDisks) (B := markedPlaneDisk)
    (C := markedPlaneObj) isFirstMarked_triple isFirstMarked_pair isFirstMarked_one
    forgetFam_obj_triple forgetFam_obj_pair forgetFam_obj_one forgetFam_markedMulBeside
    forgetFam_dotHom xt hm, ?_⟩
  exact (tri_readPath_readComp (markedData 𝔾) (X := markedPlaneDisks) (Y := markedPlaneDisk)
    (Z := markedPlaneObj) rfl γ rfl (γ.cast rfl (Category.comp_id _)) (fun _ => rfl)
    (tri_readComp_of_lift (A := markedPlaneDisks) (B := markedPlaneDisk) (C := markedPlaneObj)
      isFirstMarked_triple isFirstMarked_pair isFirstMarked_one forgetFam_obj_triple
      forgetFam_obj_pair forgetFam_obj_one forgetFam_markedDotBeside forgetFam_dotHom xl hl)
    (tri_of_lift_homotopy (A := markedPlaneDisks) (C := markedPlaneObj) isFirstMarked_triple
      isFirstMarked_one forgetFam_obj_triple forgetFam_obj_one γ hγ xa hp)).trans
      (congrArg (fun q => (⟨_, _, _, actionLeftHom A M _, actionHom A M _, _, q⟩ : Tri k)) e)

/-- An isotopy over the loop of a disc around the marked point reads as the monodromy. -/
theorem tri_markedLoop (γ : Path dotHom.{w + 1} dotHom)
    (hγ : ∀ t : unitInterval, forgetFam.map (γ t).1 ≍ Mfld2Op.centreLoop.{w + 1} t) :
    (markedData 𝔾).tri (partTriangle (X := markedPlaneDisk) (Y := markedPlaneObj)
        (Z := markedPlaneObj) dotHom (𝟙 _) (γ.cast rfl (Category.comp_id _))) =
      ⟨_, _, _, actionHom A M hM.act, 𝟙 (single M), actionHom A M hM.act,
        monodromyCell A M hM.act E ≫ eqToHom (Category.comp_id _).symm⟩ := by
  obtain ⟨⟨_, _, _, _, _, _, ⟨-, -, -, -, -, γ₀, hγ₀, xl⟩, -, ⟨_, hl⟩⟩, -⟩ := hM
  exact tri_of_lift_homotopy (A := markedPlaneDisk) (C := markedPlaneObj) isFirstMarked_pair
    isFirstMarked_one forgetFam_obj_pair forgetFam_obj_one γ
    (fun t => (hγ t).trans (heq_of_eq (hγ₀ t).symm)) xl hl

/-- The attachment reads as the action. -/
theorem arr_dotHom :
    (⟨_, _, readHom (markedData 𝔾) (X := markedPlaneDisk) (Y := markedPlaneObj) dotHom⟩ : Arr k) =
      ⟨_, _, actionHom A M hM.act⟩ := by
  obtain ⟨⟨_, _, _, _, _, _, ⟨xt, -⟩, ⟨_, _, ⟨h, a, hm, -⟩, -⟩, -⟩, -⟩ := hM
  exact congrArg (fun T : Tri k => (⟨T.pt₁, T.pt₂, T.hom₁₂⟩ : Arr k))
    (tri_readComp_of_lift (A := markedPlaneDisks) (B := markedPlaneDisk) (C := markedPlaneObj)
      isFirstMarked_triple isFirstMarked_pair isFirstMarked_one forgetFam_obj_triple
      forgetFam_obj_pair forgetFam_obj_one forgetFam_markedMulBeside forgetFam_dotHom xt hm)

/-- Multiplying beside the marked plane reads as the tensor product beside the module. -/
theorem arr_markedMulBeside :
    (⟨_, _, readHom (markedData 𝔾) (X := markedPlaneDisks) (Y := markedPlaneDisk)
      markedMulBeside⟩ : Arr k) = ⟨_, _, actionTensorHom A M hM.tensor⟩ := by
  obtain ⟨⟨_, _, _, _, _, _, ⟨xt, -⟩, ⟨_, _, ⟨h, a, hm, -⟩, -⟩, -⟩, -⟩ := hM
  exact congrArg (fun T : Tri k => (⟨T.pt₀, T.pt₁, T.hom₀₁⟩ : Arr k))
    (tri_readComp_of_lift (A := markedPlaneDisks) (B := markedPlaneDisk) (C := markedPlaneObj)
      isFirstMarked_triple isFirstMarked_pair isFirstMarked_one forgetFam_obj_triple
      forgetFam_obj_pair forgetFam_obj_one forgetFam_markedMulBeside forgetFam_dotHom xt hm)

/-- Attaching the first disc reads as acting by the first object. -/
theorem arr_markedDotBeside :
    (⟨_, _, readHom (markedData 𝔾) (X := markedPlaneDisks) (Y := markedPlaneDisk)
      markedDotBeside⟩ : Arr k) = ⟨_, _, actionLeftHom A M hM.act⟩ := by
  obtain ⟨⟨_, _, _, _, _, _, ⟨-, xl, -⟩, ⟨_, _, ⟨_, _, -, _, _, _, hl, -⟩, -⟩, -⟩, -⟩ := hM
  exact congrArg (fun T : Tri k => (⟨T.pt₀, T.pt₁, T.hom₀₁⟩ : Arr k))
    (tri_readComp_of_lift (A := markedPlaneDisks) (B := markedPlaneDisk) (C := markedPlaneObj)
      isFirstMarked_triple isFirstMarked_pair isFirstMarked_one forgetFam_obj_triple
      forgetFam_obj_pair forgetFam_obj_one forgetFam_markedDotBeside forgetFam_dotHom xl hl)

/-- An empty disc beside the marked plane reads as the unit beside the module. -/
theorem arr_markedEmptyBeside :
    (⟨_, _, readHom (markedData 𝔾) (X := markedPlaneObj) (Y := markedPlaneDisk)
      markedEmptyBeside⟩ : Arr k) = ⟨_, _, actionUnitHom A M⟩ := by
  obtain ⟨⟨_, _, _, _, _, _, ⟨-, -, -, xu, -⟩, ⟨_, _, -, _, _, _, hu, -⟩, -⟩, -⟩ := hM
  exact congrArg (fun T : Tri k => (⟨T.pt₀, T.pt₁, T.hom₀₁⟩ : Arr k))
    (tri_readComp_of_lift (A := markedPlaneObj) (B := markedPlaneDisk) (C := markedPlaneObj)
      isFirstMarked_one isFirstMarked_pair isFirstMarked_one forgetFam_obj_one
      forgetFam_obj_pair forgetFam_obj_one forgetFam_markedEmptyBeside forgetFam_dotHom xu hu)

/-- The marked plane reads as the module. -/
theorem readObj_markedPlane : readObj (markedData 𝔾) markedPlaneObj.{w} = single M :=
  congrArg Arr.tgt (arr_dotHom hM)

/-- The marked plane beside a disc reads as the module and the category. -/
theorem readObj_markedPlaneDisk : readObj (markedData 𝔾) markedPlaneDisk.{w} = pair M A :=
  congrArg Arr.src (arr_dotHom hM)

/-- The marked plane beside two discs reads as the module and two copies of the category. -/
theorem readObj_markedPlaneDisks : readObj (markedData 𝔾) markedPlaneDisks.{w} = triple M A A :=
  congrArg Arr.src (arr_markedMulBeside hM)

end Readings

end FactorizationHomology.Bridge

end
