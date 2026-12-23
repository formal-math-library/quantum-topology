/-
The map of coherent data on families at the standard simplices of two morphisms and a path.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.Pseudo
import Canon.Bridge.Proofs.FactorizationHomology.Nerve.UnderTriangle

/-!
# Coherent data at triangles

* `FamPseudo.tri_orderData_triangle`: the diagram of the simplex of two morphisms and a path.
* `FamPseudo.toMap_app_triangle`, `toMap_app_homotopy`, `toMap_app_edge`: the map at a triangle, a
  homotopy and an edge.
-/

universe w

open CategoryTheory Simplicial Opposite InfinityCat OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam

variable {k : Type w} [CommRing k] {C : Type (w + 2)} [Category.{w + 1} C]
  [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {U : C ⥤ Type (w + 1)}
  {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2} {P : C → Prop}

namespace FamPseudo

section Triangle

variable {X Y Z : OperadicNerve.Fam U hC} (f : X ⟶ Y) (g : Y ⟶ Z) {h : X ⟶ Z}
  (γ : Path h (f ≫ g))

theorem pointHom_triangle₀₁ : pointHom
    (show EnrichedFunctor SSet.{w + 1} (SimplicialThickening (ULift.{w + 1} (Fin 3)))
      (OperadicNerve.Fam U hC) from OperadicNerve.triangle f g γ)
      (CoherentNerve.edgePath ⟨0⟩ ⟨1⟩ (by decide : (0 : Fin 3) ≤ 1)) = f :=
  CoherentNerve.underlying_triangleFunctor_map_of_not (CoherentNerve.triangleChain f g)
    (a := ⟨0⟩) (c := ⟨1⟩) (b := ⟨2⟩) (Fam.pathEdge γ) CoherentNerve.up_zero_lt_one.{w + 1}
    CoherentNerve.up_one_lt_two.{w + 1} CoherentNerve.up_le_zero_or_eq_one_or_two_le.{w + 1}
    (Fam.δ_zero_pathEdge γ) (fun h => absurd h.2 (by decide : ¬ (2 : Fin 3) ≤ 1)) _

theorem pointHom_triangle₁₂ : pointHom
    (show EnrichedFunctor SSet.{w + 1} (SimplicialThickening (ULift.{w + 1} (Fin 3)))
      (OperadicNerve.Fam U hC) from OperadicNerve.triangle f g γ)
      (CoherentNerve.edgePath ⟨1⟩ ⟨2⟩ (by decide : (1 : Fin 3) ≤ 2)) = g :=
  CoherentNerve.underlying_triangleFunctor_map_of_not (CoherentNerve.triangleChain f g)
    (a := ⟨0⟩) (c := ⟨1⟩) (b := ⟨2⟩) (Fam.pathEdge γ) CoherentNerve.up_zero_lt_one.{w + 1}
    CoherentNerve.up_one_lt_two.{w + 1} CoherentNerve.up_le_zero_or_eq_one_or_two_le.{w + 1}
    (Fam.δ_zero_pathEdge γ) (fun h => absurd h.1 (by decide : ¬ (1 : Fin 3) ≤ 0)) _

theorem pointHom_triangle₀₂ : pointHom
    (show EnrichedFunctor SSet.{w + 1} (SimplicialThickening (ULift.{w + 1} (Fin 3)))
      (OperadicNerve.Fam U hC) from OperadicNerve.triangle f g γ)
      (CoherentNerve.edgePath ⟨0⟩ ⟨2⟩ (by decide : (0 : Fin 3) ≤ 2)) = h := by
  refine (CoherentNerve.underlying_triangleFunctor_map_of_not_mem
    (CoherentNerve.triangleChain f g)
    (a := ⟨0⟩) (c := ⟨1⟩) (b := ⟨2⟩) (Fam.pathEdge γ) CoherentNerve.up_zero_lt_one.{w + 1}
    CoherentNerve.up_one_lt_two.{w + 1} CoherentNerve.up_le_zero_or_eq_one_or_two_le.{w + 1}
    (Fam.δ_zero_pathEdge γ) ⟨le_rfl, le_rfl⟩ _ CoherentNerve.one_not_mem_shortPath).trans ?_
  exact ((congrArg (fun q => q ≫ _) ((CoherentNerve.triangleChain f g).map_id _)).trans
    (Category.id_comp _)).trans (((congrArg (fun q => _ ≫ q)
      ((CoherentNerve.triangleChain f g).map_id _)).trans (Category.comp_id _)).trans
        ((Equiv.symm_apply_eq _).2 (Fam.δ_one_pathEdge γ)))

/-- The class of paths of the simplex of two morphisms and a path is that of the path. -/
theorem triangleClass_triangle : triangleClass
    (show EnrichedFunctor SSet.{w + 1} (SimplicialThickening (ULift.{w + 1} (Fin 3)))
      (OperadicNerve.Fam U hC) from OperadicNerve.triangle f g γ)
      (show (⟨0⟩ : ULift.{w + 1} (Fin 3)) ≤ ⟨1⟩ from (by decide : (0 : Fin 3) ≤ 1))
      (show (⟨1⟩ : ULift.{w + 1} (Fin 3)) ≤ ⟨2⟩ from (by decide : (1 : Fin 3) ≤ 2)) =
    (Path.Homotopic.Quotient.mk γ).cast (pointHom_triangle₀₂ f g γ)
      (congrArg₂ (· ≫ ·) (pointHom_triangle₀₁ f g γ) (pointHom_triangle₁₂ f g γ)) := by
  let S : EnrichedFunctor SSet.{w + 1} (SimplicialThickening (ULift.{w + 1} (Fin 3)))
    (OperadicNerve.Fam U hC) := OperadicNerve.triangle f g γ
  have hs : pointHom S CoherentNerve.longPath.{w + 1} = f ≫ g :=
    (pointHom_comp S _ _).trans
      (congrArg₂ (· ≫ ·) (pointHom_triangle₀₁ f g γ) (pointHom_triangle₁₂ f g γ))
  have hv : pathSimplex S (OrderData.pathHom (OrderData.edgePath_subset_comp
      (show (⟨0⟩ : ULift.{w + 1} (Fin 3)) ≤ ⟨1⟩ from (by decide : (0 : Fin 3) ≤ 1))
      (show (⟨1⟩ : ULift.{w + 1} (Fin 3)) ≤ ⟨2⟩ from (by decide : (1 : Fin 3) ≤ 2)))) =
        Fam.pathEdge γ := by
    refine Eq.trans (congrArg (pathSimplex S)
      (OrderData.subsingleton_pathHom _ CoherentNerve.shortToLong.{w + 1})) ?_
    exact CoherentNerve.twoCell_triangle f g (Fam.pathEdge γ) (Fam.δ_zero_pathEdge γ)
  have hc : thickClass S (OrderData.pathHom (OrderData.edgePath_subset_comp
      (show (⟨0⟩ : ULift.{w + 1} (Fin 3)) ≤ ⟨1⟩ from (by decide : (0 : Fin 3) ≤ 1))
      (show (⟨1⟩ : ULift.{w + 1} (Fin 3)) ≤ ⟨2⟩ from (by decide : (1 : Fin 3) ≤ 2)))) =
        Path.Homotopic.Quotient.mk (γ.cast (pointHom_triangle₀₂ f g γ) hs) :=
    Path.Homotopic.Quotient.eq.2
      (edgeOfSimplex_cast_of_eq γ hv _ _ (pointHom_triangle₀₂ f g γ) hs)
  unfold triangleClass
  rw [hc]
  exact Path.Homotopic.Quotient.eq.2 (homotopic_of_forall_eq fun _ => rfl)

end Triangle

variable (V : FamPseudo k U hC P)

/-- The diagram of the simplex of two morphisms and a path to their composite. -/
theorem tri_orderData_triangle {X Y Z : FamIn U hC P} (f : X.1 ⟶ Y.1) (g : Y.1 ⟶ Z.1)
    {h : X.1 ⟶ Z.1} (γ : Path h (f ≫ g))
    (hS : ∀ i l, P (((OperadicNerve.triangle f g γ :
      EnrichedFunctor SSet.{w + 1} (SimplicialThickening (ULift.{w + 1} (Fin 3)))
        (OperadicNerve.Fam U hC)).obj i).2 l)) :
    (V.orderData (OperadicNerve.triangle f g γ) hS).tri (i := ⟨0⟩) (j := ⟨1⟩) (l := ⟨2⟩)
        (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2) =
      ⟨V.obj X, V.obj Y, V.obj Z, (V.val X Y).obj ⟨f⟩, (V.val Y Z).obj ⟨g⟩, (V.val X Z).obj ⟨h⟩,
        V.triangleCell (Path.Homotopic.Quotient.mk γ)⟩ := by
  exact V.tri_congr (X := X) (Y := Y) (Z := Z) (pointHom_triangle₀₁ f g γ)
    (pointHom_triangle₁₂ f g γ) (pointHom_triangle₀₂ f g γ) (triangleClass_triangle f g γ)

variable {K : SSet.{w + 2}} (j : K ⟶ OperadicNerve U hC)
  (hj : ∀ (v : K _⦋0⦌) (l : Fin (OperadicNerve.family (j.app _ v)).1),
    P ((OperadicNerve.family (j.app _ v)).2 l))

/-- The map at the simplex of two morphisms and a path to their composite. -/
theorem toMap_app_triangle (σ : K _⦋2⦌) {X Y Z : FamIn U hC P} (f : X.1 ⟶ Y.1) (g : Y.1 ⟶ Z.1)
    {h : X.1 ⟶ Z.1} (γ : Path h (f ≫ g)) (hσ : j.app _ σ = OperadicNerve.triangle f g γ) :
    (V.toMap j hj).app (op ⦋2⦌) σ = PrOp.triangle ((V.val X Y).obj ⟨f⟩) ((V.val Y Z).obj ⟨g⟩)
      (V.triangleCell (Path.Homotopic.Quotient.mk γ)) := by
  have hS : ∀ i l, P (((OperadicNerve.triangle f g γ :
      EnrichedFunctor SSet.{w + 1} (SimplicialThickening (ULift.{w + 1} (Fin 3)))
        (OperadicNerve.Fam U hC)).obj i).2 l) := by
    rw [← hσ]
    exact mem_simplex j hj σ
  refine (congrArg OrderData.toFunctor (Eq.trans (V.orderData_congr _ _ hS hσ)
    (OrderData.ext_three ((V.tri_orderData_triangle f g γ hS).trans
      (OrderData.tri_ofFunctor_triangle _ _ _).symm)))).trans ?_
  exact OrderData.toFunctor_ofFunctor (k := k) _

/-- A triangle of the nerve with an equal second morphism. -/
theorem _root_.FactorizationHomology.Bridge.triangle_congr_right {X Y Z : PrOp.Fam.{w} k}
    (f : X ⟶ Y) {g g' : Y ⟶ Z} (hg : g = g') {h : X ⟶ Z} (a : h ⟶ f ≫ g) :
    PrOp.triangle f g a = PrOp.triangle f g' (a ≫ eqToHom (congrArg (f ≫ ·) hg)) := by
  subst hg
  simp

/-- The map at the simplex of a path. -/
theorem toMap_app_homotopy (σ : K _⦋2⦌) {X Y : FamIn U hC P} {e h : X.1 ⟶ Y.1} (γ : Path e h)
    (hσ : j.app _ σ = OperadicNerve.homotopy γ) :
    (V.toMap j hj).app (op ⦋2⦌) σ = PrOp.homotopy
      ((V.val X Y).map (X := ⟨e⟩) (Y := ⟨h⟩) (Path.Homotopic.Quotient.mk γ)) := by
  refine (V.toMap_app_triangle j hj σ h (𝟙 Y.1) (γ.cast rfl (Category.comp_id h)) hσ).trans
    ((triangle_congr_right _ (V.val_id Y) _).trans ?_)
  refine congrArg (fun a => PrOp.triangle ((V.val X Y).obj ⟨h⟩) (𝟙 (V.obj Y))
    (h := (V.val X Y).obj ⟨e⟩) a) ?_
  rw [triangleCell, V.comp_id_right]
  change ((V.val X Y).map (X := ⟨e⟩) (Y := ⟨h ≫ 𝟙 Y.1⟩)
    ((Path.Homotopic.Quotient.mk γ).cast rfl (Category.comp_id h)) ≫ _) ≫ _ = _
  rw [V.val_map_cast]
  simp only [eqToHom_refl, Category.id_comp, Category.assoc, eqToHom_trans]
  exact Category.comp_id _

/-- The map at the edge of a morphism of families. -/
theorem toMap_app_edge (e : K _⦋1⦌) {X Y : FamIn U hC P} (f : X.1 ⟶ Y.1)
    (he : j.app _ e = OperadicNerve.edge f) :
    (V.toMap j hj).app (op ⦋1⦌) e = PrOp.edge ((V.val X Y).obj ⟨f⟩) := by
  have h : j.app (op ⦋2⦌) (K.σ 1 e) =
      OperadicNerve.triangle f (𝟙 Y.1) ((Path.refl f).cast rfl (Category.comp_id f)) :=
    (SSet.σ_naturality_apply j 1 e).trans ((congrArg _ he).trans
      (triangle_id_right f rfl ((Path.refl f).cast rfl (Category.comp_id f))
        fun _ => (Category.comp_id f).symm).symm)
  have he₂ : K.δ 2 (K.σ (1 : Fin 2) e) = e :=
    ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_succ K (i := (1 : Fin 2))) e
  refine (congrArg _ he₂.symm).trans ((SSet.δ_naturality_apply (V.toMap j hj) 2 _).trans ?_)
  rw [V.toMap_app_triangle j hj _ f (𝟙 Y.1) _ h]
  exact PrOp.δ_two_triangle _ _ _

end FamPseudo

end FactorizationHomology.Bridge

end
