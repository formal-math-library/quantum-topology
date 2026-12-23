/-
The map of coherent data on a class of morphisms at the standard simplices.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.PseudoTriangles
import Canon.Bridge.Proofs.FactorizationHomology.Families.Restricted

/-!
# Coherent data on a class at triangles

* `FamPseudoOn.toMap_app_triangle`, `FamPseudoOn.toMap_app_homotopy`: the map at a triangle and
  at a homotopy of morphisms of the class.
* `FamPseudoOn.tri_ofHom_toMap`: the data of the map at a triangle of the simplicial set over one.
-/

universe w

open CategoryTheory Simplicial Opposite InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge.FamPseudoOn

open PrTensor PrTensor.PrOp.Fam OperadicNerve FamClass

variable {k : Type w} [CommRing k] {C : Type (w + 2)} [Category.{w + 1} C]
  [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {U : C ⥤ Type (w + 1)}
  {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {Q : FamClass U hC} {P : C → Prop} (V : FamPseudoOn k Q P)

/-- The diagram of the simplex of two morphisms of the class and a path to their composite. -/
theorem tri_orderData_triangle {X Y Z : Q.In P} (f : X.1 ⟶ Y.1) (g : Y.1 ⟶ Z.1)
    {h : X.1 ⟶ Z.1} (γ : Path h.1 (f ≫ g).1)
    (hS : ∀ i l, P (((OperadicNerve.triangle f.1 g.1 γ :
      EnrichedFunctor SSet.{w + 1} (SimplicialThickening (ULift.{w + 1} (Fin 3)))
        (OperadicNerve.Fam U hC)).obj i).2 l))
    (hE : ∀ {i j : ULift.{w + 1} (Fin 3)} (hij : i ≤ j), Q.mem (pointHom
      (show EnrichedFunctor SSet.{w + 1} (SimplicialThickening (ULift.{w + 1} (Fin 3)))
        (OperadicNerve.Fam U hC) from OperadicNerve.triangle f.1 g.1 γ)
      (CoherentNerve.edgePath i j hij))) :
    (V.orderData (OperadicNerve.triangle f.1 g.1 γ) hS hE).tri (i := ⟨0⟩) (j := ⟨1⟩) (l := ⟨2⟩)
        (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2) =
      ⟨V.obj X, V.obj Y, V.obj Z, (V.val X Y).obj ⟨f⟩, (V.val Y Z).obj ⟨g⟩, (V.val X Z).obj ⟨h⟩,
        V.triangleCell (liftClass (F := h) (G := f ≫ g) (Path.Homotopic.Quotient.mk γ))⟩ :=
  V.tri_congr (X := X) (Y := Y) (Z := Z)
    (wide_ext (FamPseudo.pointHom_triangle₀₁ f.1 g.1 γ))
    (wide_ext (FamPseudo.pointHom_triangle₁₂ f.1 g.1 γ))
    (wide_ext (FamPseudo.pointHom_triangle₀₂ f.1 g.1 γ))
    (class_ext ((valClass_liftClass _).trans ((FamPseudo.triangleClass_triangle f.1 g.1 γ).trans
      (Eq.symm <| (valClass_cast (liftClass (F := h) (G := f ≫ g) (Path.Homotopic.Quotient.mk γ))
        (wide_ext (FamPseudo.pointHom_triangle₀₂ f.1 g.1 γ))
        (congrArg₂ (· ≫ ·) (wide_ext (FamPseudo.pointHom_triangle₀₁ f.1 g.1 γ))
          (wide_ext (FamPseudo.pointHom_triangle₁₂ f.1 g.1 γ)))).trans
            (congrArg (fun q => Path.Homotopic.Quotient.cast q _ _) (valClass_liftClass _))))))

variable {K : SSet.{w + 2}} (j : K ⟶ OperadicNerve U hC)
  (hj : ∀ (v : K _⦋0⦌) (l : Fin (OperadicNerve.family (j.app _ v)).1),
    P ((OperadicNerve.family (j.app _ v)).2 l))
  (hjE : ∀ e : K _⦋1⦌, Q.mem ((CoherentNerve.underlying (j.app _ e)).map
    (CoherentNerve.edgePath (⟨0⟩ : ULift.{w + 1} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)))))

/-- The map at the simplex of two morphisms of the class and a path to their composite. -/
theorem toMap_app_triangle (σ : K _⦋2⦌) {X Y Z : Q.In P} (f : X.1 ⟶ Y.1) (g : Y.1 ⟶ Z.1)
    {h : X.1 ⟶ Z.1} (γ : Path h.1 (f ≫ g).1)
    (hσ : j.app _ σ = OperadicNerve.triangle f.1 g.1 γ) :
    (V.toMap j hj hjE).app (op ⦋2⦌) σ = PrOp.triangle ((V.val X Y).obj ⟨f⟩)
      ((V.val Y Z).obj ⟨g⟩)
      (V.triangleCell (liftClass (F := h) (G := f ≫ g) (Path.Homotopic.Quotient.mk γ))) := by
  have hS : ∀ i l, P (((OperadicNerve.triangle f.1 g.1 γ :
      EnrichedFunctor SSet.{w + 1} (SimplicialThickening (ULift.{w + 1} (Fin 3)))
        (OperadicNerve.Fam U hC)).obj i).2 l) := by
    rw [← hσ]
    exact FamPseudo.mem_simplex j hj σ
  have hE : ∀ {a b : ULift.{w + 1} (Fin 3)} (hab : a ≤ b), Q.mem (pointHom
      (show EnrichedFunctor SSet.{w + 1} (SimplicialThickening (ULift.{w + 1} (Fin 3)))
        (OperadicNerve.Fam U hC) from OperadicNerve.triangle f.1 g.1 γ)
      (CoherentNerve.edgePath a b hab)) := by
    rw [← hσ]
    exact fun hab => mem_edge_simplex j hjE σ hab
  refine (congrArg OrderData.toFunctor (Eq.trans (V.orderData_congr _ _ _ hS hE hσ)
    (OrderData.ext_three ((V.tri_orderData_triangle f g γ hS hE).trans
      (OrderData.tri_ofFunctor_triangle _ _ _).symm)))).trans ?_
  exact OrderData.toFunctor_ofFunctor (k := k) _

/-- The data of the map at a triangle over the simplex of two morphisms and a path. -/
theorem tri_ofHom_toMap {a b c : K _⦋0⦌} {e₀₁ : SSet.Edge a b} {e₁₂ : SSet.Edge b c}
    {e₀₂ : SSet.Edge a c} (t : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂) {X Y Z : Q.In P}
    (f : X.1 ⟶ Y.1) (g : Y.1 ⟶ Z.1) {h : X.1 ⟶ Z.1} (γ : Path h.1 (f ≫ g).1)
    (ht : j.app _ t.simplex = OperadicNerve.triangle f.1 g.1 γ) :
    (CellMap.ofHom (V.toMap j hj hjE)).tri t =
      ⟨V.obj X, V.obj Y, V.obj Z, (V.val X Y).obj ⟨f⟩, (V.val Y Z).obj ⟨g⟩, (V.val X Z).obj ⟨h⟩,
        V.triangleCell (liftClass (F := h) (G := f ≫ g) (Path.Homotopic.Quotient.mk γ))⟩ :=
  CellMap.tri_eq_of_app_triangle _ t _ _ _ (V.toMap_app_triangle j hj hjE t.simplex f g γ ht)

/-- The map at the simplex of a path of morphisms of the class. -/
theorem toMap_app_homotopy (σ : K _⦋2⦌) {X Y : Q.In P} {e h : X.1 ⟶ Y.1} (γ : Path e.1 h.1)
    (hσ : j.app _ σ = OperadicNerve.homotopy γ) :
    (V.toMap j hj hjE).app (op ⦋2⦌) σ = PrOp.homotopy
      ((V.val X Y).map (X := ⟨e⟩) (Y := ⟨h⟩) (liftClass (Path.Homotopic.Quotient.mk γ))) := by
  refine (V.toMap_app_triangle j hj hjE σ h (𝟙 Y.1) (γ.cast rfl (Category.comp_id h.1)) hσ).trans
    ((triangle_congr_right _ (V.val_id Y) _).trans ?_)
  refine congrArg (fun a => PrOp.triangle ((V.val X Y).obj ⟨h⟩) (𝟙 (V.obj Y))
    (h := (V.val X Y).obj ⟨e⟩) a) ?_
  have hc : liftClass (F := e) (G := h ≫ 𝟙 Y.1)
      (Path.Homotopic.Quotient.mk (γ.cast rfl (Category.comp_id h.1))) =
      (liftClass (F := e) (G := h) (Path.Homotopic.Quotient.mk γ)).cast rfl (Category.comp_id h) :=
    class_ext (by rw [valClass_cast, valClass_liftClass, valClass_liftClass]; rfl)
  rw [triangleCell, V.comp_id_right, hc, V.val_map_cast]
  simp only [eqToHom_refl, Category.id_comp, Category.assoc, eqToHom_trans]
  exact Category.comp_id _

end FactorizationHomology.Bridge.FamPseudoOn

end
