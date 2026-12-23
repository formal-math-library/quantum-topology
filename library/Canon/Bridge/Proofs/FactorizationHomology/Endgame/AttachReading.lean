/-
The attachment of discs to a surface, read from a map on surfaces.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Configurations.ReadingTransport
import Canon.Bridge.Proofs.FactorizationHomology.Reading.FamiliesReading
import Canon.FactorizationHomology.MarkedSurface

/-!
# Reading the attachment of discs

When a map on surfaces sends the attachment of discs along a collar to an action, its reading at
all families has the categories of the action at the surface, beside one and two discs, and at
one and two planes; the standard morphisms read as the functors of the action and of the tensor
product, and the isotopy of associativity reads as the associator.

## Main definitions

* `FactorizationHomology.Bridge.castBack`: equal morphisms of families, from the given products.

## Main results

* `readObj_single`, `readObj_withDisk`, `readObj_withTwoDisks`: the categories.
* `exists_tri_attachAssoc`: the two composites of the isotopy of associativity.
* `tri_attachMul_forget`, `tri_forget_mulMap`: multiplying beside the surface.
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite InfinityCat InfinityCat.OperadicNerve
  PrTensor PrTensor.PrOp.Fam

noncomputable section

namespace FactorizationHomology.Bridge

open Mfld2Op

section Cast

variable {k : Type w} [CommRing k] {X X₀ Y Y₀ Z Z₀ : PrOp.Fam.{w} k}

/-- The functors of equal morphisms, from the products of the given families. -/
def castBack {f : X ⟶ Y} {f₀ : X₀ ⟶ Y₀} (h : (⟨X, Y, f⟩ : Arr k) = ⟨X₀, Y₀, f₀⟩) (hX : X = X₀)
    (hY : Y = Y₀) :
    totalCast hX.symm ⋙ Hom.functor f ≅ Hom.functor f₀ ⋙ totalCast hY.symm :=
  (castIso h.symm hX.symm hY.symm).symm

/-- A functor into the product of a given family, followed by an equal morphism. -/
def castIn {C : Type*} [Category C] {f : X ⟶ Y} {f₀ : X₀ ⟶ Y₀}
    (h : (⟨X, Y, f⟩ : Arr k) = ⟨X₀, Y₀, f₀⟩) (hX : X = X₀) (hY : Y = Y₀) {G : C ⥤ X₀.total}
    {H : C ⥤ Y₀.total} (hG : G ⋙ Hom.functor f₀ = H) :
    (G ⋙ totalCast hX.symm) ⋙ Hom.functor f ≅ H ⋙ totalCast hY.symm :=
  Functor.isoWhiskerLeft G (castBack h hX hY) ≪≫
    Functor.isoWhiskerRight (eqToIso hG) (totalCast hY.symm)

theorem castBack_app_refl {f : X ⟶ Y} (h : (⟨X, Y, f⟩ : Arr k) = ⟨X, Y, f⟩) (x : X.total) :
    (castBack h rfl rfl).hom.app x = 𝟙 ((Hom.functor f).obj x) :=
  rfl

/-- One of these after another is one comparison of the composite and an equality. -/
theorem map_castIn_comp_castIn {C C' : Type*} [Category C] [Category C'] {f : X ⟶ Y} {g : Y ⟶ Z}
    {f₀ : X₀ ⟶ Y₀} {g₀ : Y₀ ⟶ Z₀} (hX : X = X₀) (hY : Y = Y₀) (hZ : Z = Z₀)
    (hf : (⟨X, Y, f⟩ : Arr k) = ⟨X₀, Y₀, f₀⟩) (hg : (⟨Y, Z, g⟩ : Arr k) = ⟨Y₀, Z₀, g₀⟩)
    {G : C ⥤ X₀.total} {N : C ⥤ C'} {G' : C' ⥤ Y₀.total} {H : C' ⥤ Z₀.total}
    (hG : G ⋙ Hom.functor f₀ = N ⋙ G') (hH : G' ⋙ Hom.functor g₀ = H) (p : C) :
    (Hom.functor g).map ((castIn hf hX hY hG).hom.app p) ≫
        (castIn hg hY hZ hH).hom.app (N.obj p) =
      (Hom.functor g).map ((castBack hf hX hY).hom.app (G.obj p)) ≫
        (castBack hg hY hZ).hom.app ((Hom.functor f₀).obj (G.obj p)) ≫
          (totalCast hZ.symm).map (eqToHom ((congrArg (Hom.functor g₀).obj
            (Functor.congr_obj hG p)).trans (Functor.congr_obj hH (N.obj p)))) := by
  subst hX hY hZ hH
  obtain rfl : f = f₀ := by simpa using hf
  obtain rfl : g = g₀ := by simpa using hg
  rw [castBack_app_refl hf, castBack_app_refl hg]
  change (Hom.functor g).map (𝟙 _ ≫ (eqToHom hG).app p) ≫ 𝟙 _ ≫
    (eqToHom (Eq.refl (G' ⋙ Hom.functor g))).app (N.obj p) = _
  simp [eqToHom_map, totalCast]

/-- Two triangles on the same long side that differ by a given cell, from the given products. -/
theorem cellApp_castBack {f f' : X ⟶ Y} {g : Y ⟶ Z} {e : X ⟶ Z} {a : e ⟶ f ≫ g}
    {a' : e ⟶ f' ≫ g} {f₀ f₀' : X₀ ⟶ Y₀} {g₀ : Y₀ ⟶ Z₀} {e₀ : X₀ ⟶ Z₀} {a₀ : e₀ ⟶ f₀ ≫ g₀}
    {κ : f₀ ≫ g₀ ⟶ f₀' ≫ g₀}
    (h : (⟨X, Y, Z, f, g, e, a⟩ : Tri k) = ⟨X₀, Y₀, Z₀, f₀, g₀, e₀, a₀⟩)
    (h' : (⟨X, Y, Z, f', g, e, a'⟩ : Tri k) = ⟨X₀, Y₀, Z₀, f₀', g₀, e₀, a₀ ≫ κ⟩)
    (hX : X = X₀) (hY : Y = Y₀) (hZ : Z = Z₀) (hf : (⟨X, Y, f⟩ : Arr k) = ⟨X₀, Y₀, f₀⟩)
    (hf' : (⟨X, Y, f'⟩ : Arr k) = ⟨X₀, Y₀, f₀'⟩) (hg : (⟨Y, Z, g⟩ : Arr k) = ⟨Y₀, Z₀, g₀⟩)
    (x : X₀.total) :
    cellApp a' ((totalCast hX.symm).obj x) ≫ (Hom.functor g).map ((castBack hf' hX hY).hom.app x) ≫
        (castBack hg hY hZ).hom.app ((Hom.functor f₀').obj x) =
      cellApp a ((totalCast hX.symm).obj x) ≫ (Hom.functor g).map ((castBack hf hX hY).hom.app x) ≫
        (castBack hg hY hZ).hom.app ((Hom.functor f₀).obj x) ≫
          (totalCast hZ.symm).map (cellApp κ x) := by
  subst hX hY hZ
  obtain rfl : f = f₀ := by simpa using hf
  obtain rfl : f' = f₀' := by simpa using hf'
  obtain rfl : g = g₀ := by simpa using hg
  obtain ⟨rfl, ha⟩ : e = e₀ ∧ HEq a a₀ := by simpa using h
  obtain rfl := eq_of_heq ha
  obtain rfl : a' = a ≫ κ := by simpa using h'
  change cellApp (a ≫ κ) x ≫ (Hom.functor g).map (𝟙 _) ≫ 𝟙 _ =
    cellApp a x ≫ (Hom.functor g).map (𝟙 _) ≫ 𝟙 _ ≫ cellApp κ x
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, cellApp_comp]
  exact ((congrArg ((cellApp a x ≫ cellApp κ x) ≫ ·) (Category.id_comp _)).trans
    (Category.comp_id _)).trans
    (congrArg (cellApp a x ≫ ·) ((Category.id_comp _).trans (Category.id_comp _)).symm)

/-- A triangle equal to one with the identity for its isomorphism, from the given products. -/
theorem cellApp_castBack_id {f : X ⟶ Y} {g : Y ⟶ Z} {e : X ⟶ Z} {a : e ⟶ f ≫ g} {f₀ : X₀ ⟶ Y₀}
    {g₀ : Y₀ ⟶ Z₀}
    (h : (⟨X, Y, Z, f, g, e, a⟩ : Tri k) = ⟨X₀, Y₀, Z₀, f₀, g₀, f₀ ≫ g₀, 𝟙 (f₀ ≫ g₀)⟩)
    (hX : X = X₀) (hY : Y = Y₀) (hZ : Z = Z₀) (hf : (⟨X, Y, f⟩ : Arr k) = ⟨X₀, Y₀, f₀⟩)
    (hg : (⟨Y, Z, g⟩ : Arr k) = ⟨Y₀, Z₀, g₀⟩)
    (he : (⟨X, Z, e⟩ : Arr k) = ⟨X₀, Z₀, f₀ ≫ g₀⟩) (x : X₀.total) :
    cellApp a ((totalCast hX.symm).obj x) ≫ (Hom.functor g).map ((castBack hf hX hY).hom.app x) ≫
        (castBack hg hY hZ).hom.app ((Hom.functor f₀).obj x) =
      (castBack he hX hZ).hom.app x := by
  subst hX hY hZ
  obtain rfl : f = f₀ := by simpa using hf
  obtain rfl : g = g₀ := by simpa using hg
  obtain rfl : e = f ≫ g := by simpa using he
  obtain rfl : a = 𝟙 (f ≫ g) := by simpa using h
  rw [castBack_app_refl hf, castBack_app_refl hg, castBack_app_refl he]
  change 𝟙 _ ≫ (Hom.functor g).map (𝟙 _) ≫ 𝟙 _ = 𝟙 _
  simp

end Cast

variable {k : Type w} [CommRing k] (𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k)

/-- The categories read at a family of surfaces. -/
abbrev familiesReadObj (X : OperadicNerve.Fam (Surface.forget.{w + 1} false)
    (Surface.continuous_comp.{w + 1} false)) : PrOp.Fam.{w} k :=
  readObj (familiesData 𝔽) ⟨X, trivial⟩

/-- The morphism read at a morphism of families of surfaces. -/
abbrev familiesReadHom {X Y : OperadicNerve.Fam (Surface.forget.{w + 1} false)
    (Surface.continuous_comp.{w + 1} false)} (f : X ⟶ Y) :
    familiesReadObj 𝔽 X ⟶ familiesReadObj 𝔽 Y :=
  readHom (familiesData 𝔽) (X := ⟨X, trivial⟩) (Y := ⟨Y, trivial⟩) f

variable {𝔽}

/-- The triangle of a constant path, read as the given triangle. -/
theorem tri_readComp_of_app_triangle {X Y Z : OperadicNerve.Fam (Surface.forget.{w + 1} false)
      (Surface.continuous_comp.{w + 1} false)} (f : X ⟶ Y) (g : Y ⟶ Z)
    {X₀ Y₀ Z₀ : PrOp.Fam.{w} k} {f₀ : X₀ ⟶ Y₀} {g₀ : Y₀ ⟶ Z₀} {h₀ : X₀ ⟶ Z₀} {a₀ : h₀ ⟶ f₀ ≫ g₀}
    (hS : 𝔽.app (op ⦋2⦌) (OperadicNerve.triangle f g (Path.refl _)) = PrOp.triangle f₀ g₀ a₀) :
    (⟨familiesReadObj 𝔽 X, familiesReadObj 𝔽 Y, familiesReadObj 𝔽 Z, familiesReadHom 𝔽 f,
      familiesReadHom 𝔽 g, familiesReadHom 𝔽 (f ≫ g),
      readComp (familiesData 𝔽) (X := ⟨X, trivial⟩) (Y := ⟨Y, trivial⟩) (Z := ⟨Z, trivial⟩) f g
        (f ≫ g) rfl⟩ : Tri k) = ⟨X₀, Y₀, Z₀, f₀, g₀, h₀, a₀⟩ := by
  refine CellMap.tri_eq_of_app_triangle ((familyPart IsFamily.{w}).ι ≫ 𝔽) _ f₀ g₀ a₀
    (Eq.trans ?_ hS)
  refine congrArg (fun z => 𝔽.app (op ⦋2⦌) z) ?_
  exact congrArg (OperadicNerve.triangle f g) (Path.ext (funext fun _ => rfl))

/-- The triangle of an isotopy, read as the given isomorphism. -/
theorem tri_of_app_homotopy {X Y : OperadicNerve.Fam (Surface.forget.{w + 1} false)
      (Surface.continuous_comp.{w + 1} false)} {e h : X ⟶ Y} (γ : Path e h)
    {X₀ Z₀ : PrOp.Fam.{w} k} {h₀ e₀ : X₀ ⟶ Z₀} {p₀ : e₀ ⟶ h₀}
    (hT : 𝔽.app (op ⦋2⦌) (OperadicNerve.homotopy γ) = PrOp.homotopy p₀) :
    (familiesData 𝔽).tri (partTriangle (X := ⟨X, trivial⟩) (Y := ⟨Y, trivial⟩) (Z := ⟨Y, trivial⟩)
        h (𝟙 Y) (γ.cast rfl (Category.comp_id h))) =
      ⟨X₀, Z₀, Z₀, h₀, 𝟙 Z₀, e₀, p₀ ≫ eqToHom (Category.comp_id h₀).symm⟩ := by
  refine CellMap.tri_eq_of_app_triangle ((familyPart IsFamily.{w}).ι ≫ 𝔽) _ _ _ _
    (Eq.trans ?_ (hT.trans (congrArg (fun q => PrOp.triangle h₀ (𝟙 Z₀) q) ?_)))
  · refine congrArg (fun z => 𝔽.app (op ⦋2⦌) z) ?_
    exact congrArg (OperadicNerve.triangle h (𝟙 Y)) (Path.ext (funext fun _ => rfl))
  · exact (Category.comp_id p₀).symm.trans (congrArg (p₀ ≫ ·) (eqToHom_refl _ rfl).symm)

section Attachments

variable {S : Surface.{w + 1} false} {c : Surface.plane.{w + 1} false ⟶ S}
  {A M : CategoryTheory.Pr.{w, w, w + 1} k} [MonoidalCategory A.carrier]
  [MonoidalRightAction A.carrier M.carrier] (hS : SendsAttachmentsTo 𝔽 c A M)
  (hc : Surface.IsProperAtEnd c)

include hS

/-- The tensor product is cocontinuous and linear in each variable. -/
theorem _root_.FactorizationHomology.SendsAttachmentsTo.tensor :
    IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier)) :=
  hS.choose_spec.1.choose

/-- The action is cocontinuous and linear in each variable. -/
theorem _root_.FactorizationHomology.SendsAttachmentsTo.act : IsCocontinuousMultilinear k
    (uncurry₂ (MonoidalRightAction.curriedAction A.carrier M.carrier).flip) :=
  hS.choose_spec.1.choose_spec.choose

/-- The multiplication beside the surface before the attachment, and the isotopy of
associativity followed by attaching twice, read as triangles over the associator. -/
theorem exists_tri_attachAssoc :
    ∃ (h : triple M A A ⟶ single M)
      (a : h ⟶ actionTensorHom A M hS.tensor ≫ actionHom A M hS.act),
      (⟨familiesReadObj 𝔽 (withTwoDisks S), familiesReadObj 𝔽 (withDisk S),
        familiesReadObj 𝔽 (single S), familiesReadHom 𝔽 (attachMulHom S),
        familiesReadHom 𝔽 (attachHom c hc), familiesReadHom 𝔽 (attachMulHom S ≫ attachHom c hc),
        readComp (familiesData 𝔽) (X := ⟨withTwoDisks S, trivial⟩) (Y := ⟨withDisk S, trivial⟩)
          (Z := ⟨single S, trivial⟩) (attachMulHom S) (attachHom c hc) _ rfl⟩ : Tri k) =
        ⟨_, _, _, actionTensorHom A M hS.tensor, actionHom A M hS.act, h, a⟩ ∧
      (⟨familiesReadObj 𝔽 (withTwoDisks S), familiesReadObj 𝔽 (withDisk S),
        familiesReadObj 𝔽 (single S), familiesReadHom 𝔽 (attachLeftHom c hc),
        familiesReadHom 𝔽 (attachHom c hc), familiesReadHom 𝔽 (attachMulHom S ≫ attachHom c hc),
        readPath (familiesData 𝔽) (X := ⟨withTwoDisks S, trivial⟩) (Y := ⟨single S, trivial⟩)
            (attachAssocPath c hc) ≫
          readComp (familiesData 𝔽) (X := ⟨withTwoDisks S, trivial⟩) (Y := ⟨withDisk S, trivial⟩)
            (Z := ⟨single S, trivial⟩) (attachLeftHom c hc) (attachHom c hc) _ rfl⟩ : Tri k) =
        ⟨_, _, _, actionLeftHom A M hS.act, actionHom A M hS.act, h,
          a ≫ actionAssocCell A M hS.tensor hS.act⟩ := by
  obtain ⟨_, ⟨_, _, ⟨h, a, hm, h', a', p, hl, hp, e⟩, -⟩, -⟩ := hS
  refine ⟨h, a, tri_readComp_of_app_triangle (attachMulHom S) (attachHom c hc) hm, ?_⟩
  exact (tri_readPath_readComp (familiesData 𝔽) (X := ⟨withTwoDisks S, trivial⟩)
    (Y := ⟨withDisk S, trivial⟩) (Z := ⟨single S, trivial⟩) rfl (attachAssocPath c hc) rfl
    ((attachAssocPath c hc).cast rfl (Category.comp_id _)) (fun _ => rfl)
    (tri_readComp_of_app_triangle (attachLeftHom c hc) (attachHom c hc) hl)
    (tri_of_app_homotopy (attachAssocPath c hc) hp)).trans
      (congrArg (fun q => (⟨_, _, _, actionLeftHom A M _, actionHom A M _, _, q⟩ : Tri k)) e)

/-- Adding an empty disc and attaching it, read. -/
theorem exists_tri_attachUnit : ∃ (h : single M ⟶ single M)
    (a : h ⟶ actionUnitHom A M ≫ actionHom A M hS.act),
    (⟨familiesReadObj 𝔽 (single S), familiesReadObj 𝔽 (withDisk S), familiesReadObj 𝔽 (single S),
      familiesReadHom 𝔽 (besideDiskHom S), familiesReadHom 𝔽 (attachHom c hc),
      familiesReadHom 𝔽 (besideDiskHom S ≫ attachHom c hc),
      readComp (familiesData 𝔽) (X := ⟨single S, trivial⟩) (Y := ⟨withDisk S, trivial⟩)
        (Z := ⟨single S, trivial⟩) (besideDiskHom S) (attachHom c hc) _ rfl⟩ : Tri k) =
      ⟨_, _, _, actionUnitHom A M, actionHom A M hS.act, h, a⟩ := by
  obtain ⟨_, ⟨_, _, -, h, a, p, hu, -, -⟩, -⟩ := hS
  exact ⟨h, a, tri_readComp_of_app_triangle (besideDiskHom S) (attachHom c hc) hu⟩

/-- Multiplying beside the surface and forgetting it reads as the tensor product on the last
two factors. -/
theorem tri_attachMul_forget :
    (⟨familiesReadObj 𝔽 (withTwoDisks S), familiesReadObj 𝔽 (withDisk S),
      familiesReadObj 𝔽 (Disk2Op.planes 1), familiesReadHom 𝔽 (attachMulHom S),
      familiesReadHom 𝔽 (Y := Disk2Op.planes 1) (Fam.memberHom (withDisk S) 1),
      familiesReadHom 𝔽 (Y := Disk2Op.planes 1)
        (attachMulHom S ≫ Fam.memberHom (withDisk S) 1),
      readComp (familiesData 𝔽) (X := ⟨withTwoDisks S, trivial⟩) (Y := ⟨withDisk S, trivial⟩)
        (Z := ⟨Disk2Op.planes 1, trivial⟩) (attachMulHom S) (Fam.memberHom (withDisk S) 1) _
        rfl⟩ : Tri k) =
      ⟨_, _, _, actionTensorHom A M hS.tensor, Hom.proj (pair M A) 1, _,
        𝟙 (actionTensorHom A M hS.tensor ≫ Hom.proj (pair M A) 1)⟩ := by
  obtain ⟨_, -, _, hm, -⟩ := hS
  exact tri_readComp_of_app_triangle (attachMulHom S) (Fam.memberHom (withDisk S) 1) hm

/-- Forgetting the surface and multiplying reads as the tensor product on the last two
factors. -/
theorem tri_forget_mulMap :
    (⟨familiesReadObj 𝔽 (withTwoDisks S), familiesReadObj 𝔽 (Disk2Op.planes 2),
      familiesReadObj 𝔽 (Disk2Op.planes 1), familiesReadHom 𝔽 (Y := Disk2Op.planes 2)
        (forgetFirstHom S), familiesReadHom 𝔽 Disk2Op.mulMap.toHom,
      familiesReadHom 𝔽 (Y := Disk2Op.planes 1) (forgetFirstHom S ≫ Disk2Op.mulMap.toHom),
      readComp (familiesData 𝔽) (X := ⟨withTwoDisks S, trivial⟩)
        (Y := ⟨Disk2Op.planes 2, trivial⟩) (Z := ⟨Disk2Op.planes 1, trivial⟩) (forgetFirstHom S)
        Disk2Op.mulMap.toHom _ rfl⟩ : Tri k) =
      ⟨_, _, _, Hom.tripleSndThd M A A, tensorHom A hS.tensor, _,
        𝟙 (Hom.tripleSndThd M A A ≫ tensorHom A hS.tensor)⟩ := by
  obtain ⟨_, -, _, -, hm⟩ := hS
  exact tri_readComp_of_app_triangle (forgetFirstHom S) Disk2Op.mulMap.toHom hm

/-- Multiplying beside the surface reads as the tensor product beside the module. -/
theorem arr_attachMulHom :
    (⟨_, _, familiesReadHom 𝔽 (attachMulHom S)⟩ : Arr k) =
      ⟨_, _, actionTensorHom A M hS.tensor⟩ :=
  congrArg (fun T : Tri k => (⟨T.pt₀, T.pt₁, T.hom₀₁⟩ : Arr k)) (tri_attachMul_forget hS)

/-- Keeping the disc reads as the second projection. -/
theorem arr_memberHom_one :
    (⟨_, _, familiesReadHom 𝔽 (Y := Disk2Op.planes 1) (Fam.memberHom (withDisk S) 1)⟩ : Arr k) =
      ⟨_, _, Hom.proj (pair M A) 1⟩ :=
  congrArg (fun T : Tri k => (⟨T.pt₁, T.pt₂, T.hom₁₂⟩ : Arr k)) (tri_attachMul_forget hS)

/-- Forgetting the surface reads as the last two projections. -/
theorem arr_forgetFirstHom :
    (⟨_, _, familiesReadHom 𝔽 (Y := Disk2Op.planes 2) (forgetFirstHom S)⟩ : Arr k) =
      ⟨_, _, Hom.tripleSndThd M A A⟩ :=
  congrArg (fun T : Tri k => (⟨T.pt₀, T.pt₁, T.hom₀₁⟩ : Arr k)) (tri_forget_mulMap hS)

/-- The multiplication of two planes reads as the tensor product. -/
theorem arr_mulMap_families :
    (⟨_, _, familiesReadHom 𝔽 Disk2Op.mulMap.toHom⟩ : Arr k) = ⟨_, _, tensorHom A hS.tensor⟩ :=
  congrArg (fun T : Tri k => (⟨T.pt₁, T.pt₂, T.hom₁₂⟩ : Arr k)) (tri_forget_mulMap hS)

/-- The attachment reads as the action. -/
theorem arr_attachHom :
    (⟨_, _, familiesReadHom 𝔽 (attachHom c hc)⟩ : Arr k) = ⟨_, _, actionHom A M hS.act⟩ :=
  congrArg (fun T : Tri k => (⟨T.pt₁, T.pt₂, T.hom₁₂⟩ : Arr k))
    (exists_tri_attachAssoc hS hc).choose_spec.choose_spec.1

/-- Attaching the first disc reads as acting by the first object. -/
theorem arr_attachLeftHom :
    (⟨_, _, familiesReadHom 𝔽 (attachLeftHom c hc)⟩ : Arr k) =
      ⟨_, _, actionLeftHom A M hS.act⟩ :=
  congrArg (fun T : Tri k => (⟨T.pt₀, T.pt₁, T.hom₀₁⟩ : Arr k))
    (exists_tri_attachAssoc hS hc).choose_spec.choose_spec.2

/-- An empty disc beside the surface reads as the unit beside the module. -/
theorem arr_besideDiskHom :
    (⟨_, _, familiesReadHom 𝔽 (besideDiskHom S)⟩ : Arr k) = ⟨_, _, actionUnitHom A M⟩ :=
  congrArg (fun T : Tri k => (⟨T.pt₀, T.pt₁, T.hom₀₁⟩ : Arr k))
    (exists_tri_attachUnit hS hS.choose).choose_spec.choose_spec

/-- The surface reads as the module. -/
theorem readObj_single : familiesReadObj 𝔽 (single S) = single M :=
  congrArg Arr.tgt (arr_attachHom hS hS.choose)

/-- The surface beside a disc reads as the module and the category. -/
theorem readObj_withDisk : familiesReadObj 𝔽 (withDisk S) = pair M A :=
  congrArg Arr.tgt (arr_attachMulHom hS)

/-- The surface beside two discs reads as the module and two copies of the category. -/
theorem readObj_withTwoDisks : familiesReadObj 𝔽 (withTwoDisks S) = triple M A A :=
  congrArg Arr.src (arr_attachMulHom hS)

/-- One plane reads as the category. -/
theorem readObj_planes_one : familiesReadObj 𝔽 (Disk2Op.planes 1) = single A :=
  congrArg Arr.tgt (arr_mulMap_families hS)

/-- Two planes read as two copies of the category. -/
theorem readObj_planes_two : familiesReadObj 𝔽 (Disk2Op.planes 2) = pair A A :=
  congrArg Arr.src (arr_mulMap_families hS)

end Attachments

end FactorizationHomology.Bridge

end
