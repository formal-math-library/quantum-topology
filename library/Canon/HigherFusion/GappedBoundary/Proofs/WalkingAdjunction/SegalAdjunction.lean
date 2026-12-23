import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.SegalCylinder

/-!
# Adjunctions between Segal spaces

An adjunction between simplicial spaces: two maps, homotopies for the unit and the counit, and
triangles composing them whose long sides are invertible at every point. It gives natural
transformations of the functors of homotopy categories with invertible triangle composites, and
adjunctions of the cotensors by any simplicial set.

## Main definitions

* `HigherFusion.SegalAdjunction`
* `HigherFusion.SegalAdjunction.cotensor`

## Main results

* `HigherFusion.SegalAdjunction.bijective_comp_of_isIso`: composition with an arrow whose
  transpose is invertible is bijective.
-/

open Canon Canon.SimplicialSpace
open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (lift)

universe u

namespace HigherFusion

open HomotopyCategory

/-- An adjunction between simplicial spaces, with invertible triangle composites. -/
structure SegalAdjunction (C₀ C₁ : SimplicialSpace.{u}) where
  /-- The left adjoint. -/
  left : C₀ ⟶ C₁
  /-- The right adjoint. -/
  right : C₁ ⟶ C₀
  /-- The unit. -/
  unit : C₀ ⊗ discreteSpace Δ[1] ⟶ C₀
  unit_src : pointSection C₀ (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ unit = 𝟙 C₀
  unit_tgt : pointSection C₀ (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ unit = left ≫ right
  /-- The counit. -/
  counit : C₁ ⊗ discreteSpace Δ[1] ⟶ C₁
  counit_src :
    pointSection C₁ (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ counit = right ≫ left
  counit_tgt : pointSection C₁ (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ counit = 𝟙 C₁
  /-- The triangles composing the image of the unit with the counit at the image. -/
  triangle₁ : C₀ ⊗ discreteSpace Δ[2] ⟶ C₁
  triangle₁_first :
    C₀ ◁ discreteSpaceMap (SSet.stdSimplex.δ (2 : Fin 3)) ≫ triangle₁ = unit ≫ left
  triangle₁_second :
    C₀ ◁ discreteSpaceMap (SSet.stdSimplex.δ (0 : Fin 3)) ≫ triangle₁ =
      left ▷ discreteSpace Δ[1] ≫ counit
  triangle₁_isInvertible : ∀ x, C₁.IsInvertibleEdge ((cylinderSimplex
    (C₀ ◁ discreteSpaceMap (SSet.stdSimplex.δ (1 : Fin 3)) ≫ triangle₁)).app (op ⦋0⦌) x)
  /-- The triangles composing the unit at the image with the image of the counit. -/
  triangle₂ : C₁ ⊗ discreteSpace Δ[2] ⟶ C₀
  triangle₂_first :
    C₁ ◁ discreteSpaceMap (SSet.stdSimplex.δ (2 : Fin 3)) ≫ triangle₂ =
      right ▷ discreteSpace Δ[1] ≫ unit
  triangle₂_second :
    C₁ ◁ discreteSpaceMap (SSet.stdSimplex.δ (0 : Fin 3)) ≫ triangle₂ = counit ≫ right
  triangle₂_isInvertible : ∀ x, C₀.IsInvertibleEdge ((cylinderSimplex
    (C₁ ◁ discreteSpaceMap (SSet.stdSimplex.δ (1 : Fin 3)) ≫ triangle₂)).app (op ⦋0⦌) x)

section Hom

variable {X Y : SimplicialSpace.{0}} {hX : X.IsSegalSpace} (hY : Y.IsSegalSpace)
  {φ ψ : X ⟶ Y} {v : X ⊗ discreteSpace Δ[1] ⟶ Y}
  (h₀ : pointSection X (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ v = φ)
  (h₁ : pointSection X (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ v = ψ)

/-- The morphism of a homotopy at an object. -/
noncomputable def cylinderHom (x : HomotopyCategory X hX) :
    (HomotopyCategory.map (hY := hY) φ).obj x ⟶ (HomotopyCategory.map ψ).obj x :=
  homOf hY ((cylinderSimplex v).app _ x.pt)
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (cylinderSimplex_vertex v 0) _) x.pt).trans
      (congrArg (fun f : X ⟶ Y ↦ (f.app _).app _ x.pt) h₀))
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (cylinderSimplex_vertex v 1) _) x.pt).trans
      (congrArg (fun f : X ⟶ Y ↦ (f.app _).app _ x.pt) h₁))

/-- The morphisms of a homotopy are natural. -/
theorem cylinderHom_naturality (hF : X.IsDiscretelyFibrant) {x y : HomotopyCategory X hX}
    (f : x ⟶ y) :
    (HomotopyCategory.map φ).map f ≫ cylinderHom hY h₀ h₁ y =
      cylinderHom hY h₀ h₁ x ≫ (HomotopyCategory.map ψ).map f := by
  obtain ⟨x⟩ := x
  obtain ⟨y⟩ := y
  obtain ⟨e, he₀, he₁, rfl⟩ := exists_homOf hX hF f
  subst he₀ he₁ h₀ h₁
  rw [map_map_homOf, map_map_homOf]
  let U : ∀ {a : ℕ}, (X _⦋a⦌) _⦋0⦌ → ((⦋a⦌ : SimplexCategory) ⟶ ⦋1⦌) → (Y _⦋a⦌) _⦋0⦌ :=
    fun {a} σ θ ↦ (v.app (op ⦋a⦌)).app (op ⦋0⦌)
      ((σ, SSet.stdSimplex.objEquiv.symm θ) : (X _⦋a⦌) _⦋0⦌ × (Δ[1] : SSet.{0}) _⦋a⦌)
  have hU : ∀ {a b : ℕ} (σ : (X _⦋b⦌) _⦋0⦌) (θ : (⦋b⦌ : SimplexCategory) ⟶ ⦋1⦌)
      (η : (⦋a⦌ : SimplexCategory) ⟶ ⦋b⦌),
      (Y.map η.op).app _ (U σ θ) = U ((X.map η.op).app _ σ) (η ≫ θ) := fun σ θ η ↦
    (ConcreteCategory.congr_hom (NatTrans.congr_app (v.naturality η.op) (op ⦋0⦌))
      ((σ, SSet.stdSimplex.objEquiv.symm θ) : _ × _)).symm
  have hσ : ∀ {η : (⦋1⦌ : SimplexCategory) ⟶ ⦋2⦌} {j : Fin 2}
      {θ : (⦋2⦌ : SimplexCategory) ⟶ ⦋1⦌} {η' : (⦋1⦌ : SimplexCategory) ⟶ ⦋1⦌}
      {θ' : (⦋1⦌ : SimplexCategory) ⟶ ⦋1⦌}, η ≫ SimplexCategory.σ j = η' → η ≫ θ = θ' →
      (Y.map η.op).app _ (U ((X.σ j).app _ e) θ) = U ((X.map η'.op).app _ e) θ' := by
    rintro η j θ _ _ rfl rfl
    rw [hU, op_comp, Functor.map_comp, NatTrans.comp_app_apply]
    rfl
  have hend : ∀ i : Fin 2, (Y.vertexMap ⦋1⦌ i).app _ (U ((X.map (𝟙 ⦋1⦌ : _).op).app _ e) (𝟙 _)) =
      ((pointSection X (SSet.stdSimplex.obj₀Equiv.symm i) ≫ v).app _).app _
        ((X.vertexMap ⦋1⦌ i).app _ e) := fun i ↦ by
    rw [op_id, X.map_id]
    refine (hU _ _ _).trans ?_
    refine congrArg (fun s ↦ (v.app (op ⦋0⦌)).app (op ⦋0⦌) s) (Prod.ext rfl ?_)
    exact SSet.stdSimplex.ext _ _ fun j ↦ by
      obtain rfl : j = (0 : Fin 1) := Fin.ext (Nat.lt_one_iff.1 j.isLt)
      rfl
  refine (homOf_triangle hY (U ((X.σ 1).app _ e) (SimplexCategory.σ (0 : Fin 2))) ?_ ?_
    (hσ (η := SimplexCategory.δ 1) (η' := 𝟙 _) (θ' := 𝟙 _) (by decide) (by decide)) _ _ _ _ ?_ ?_
      ).trans (homOf_triangle hY (U ((X.σ 0).app _ e) (SimplexCategory.σ (1 : Fin 2))) ?_ ?_
    (hσ (η := SimplexCategory.δ 1) (η' := 𝟙 _) (θ' := 𝟙 _) (by decide) (by decide)) _ _ _ _ ?_ ?_
      ).symm
  · refine (hσ (η := SimplexCategory.δ 2) (η' := 𝟙 _)
      (θ' := SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) (by decide) (by decide)).trans ?_
    rw [op_id, X.map_id]
    exact congrArg (fun s ↦ (v.app (op ⦋1⦌)).app (op ⦋0⦌) s) (Prod.ext rfl
      (SSet.stdSimplex.ext _ _ fun _ ↦ rfl))
  · refine (hσ (η := SimplexCategory.δ 0)
      (η' := SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (θ' := 𝟙 _) (by
          decide)
      (by decide)).trans ?_
    rw [op_comp, Functor.map_comp]
    rfl
  · exact hend 0
  · exact hend 1
  · refine (hσ (η := SimplexCategory.δ 2)
      (η' := SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (θ' := 𝟙 _) (by
          decide)
      (by decide)).trans ?_
    rw [op_comp, Functor.map_comp]
    rfl
  · refine (hσ (η := SimplexCategory.δ 0) (η' := 𝟙 _)
      (θ' := SimplexCategory.const ⦋1⦌ ⦋1⦌ 1) (by decide) (by decide)).trans ?_
    rw [op_id, X.map_id]
    exact congrArg (fun s ↦ (v.app (op ⦋1⦌)).app (op ⦋0⦌) s) (Prod.ext rfl
      (SSet.stdSimplex.ext _ _ fun _ ↦ rfl))
  · exact hend 0
  · exact hend 1

/-- A map of Segal spaces which is the identity acts as the identity. -/
theorem map_id_map (hF : X.IsDiscretelyFibrant) {x y : HomotopyCategory X hX} (f : x ⟶ y) :
    (HomotopyCategory.map (hY := hX) (𝟙 X)).map f = f := by
  obtain ⟨x⟩ := x
  obtain ⟨y⟩ := y
  obtain ⟨e, he₀, he₁, rfl⟩ := exists_homOf hX hF f
  exact map_map_homOf hX hX (𝟙 X) e he₀ he₁

/-- Composite maps of Segal spaces act as composites. -/
theorem map_comp_map {Z : SimplicialSpace.{0}} (hZ : Z.IsSegalSpace) (F : X ⟶ Y) (G : Y ⟶ Z)
    (hF : X.IsDiscretelyFibrant) {x y : HomotopyCategory X hX} (f : x ⟶ y) :
    (HomotopyCategory.map (hY := hZ) (F ≫ G)).map f =
      (HomotopyCategory.map (hY := hZ) G).map ((HomotopyCategory.map (hY := hY) F).map f) := by
  obtain ⟨x⟩ := x
  obtain ⟨y⟩ := y
  obtain ⟨e, he₀, he₁, rfl⟩ := exists_homOf hX hF f
  rw [map_map_homOf, map_map_homOf]
  exact (map_map_homOf hY hZ G _ _ _).symm

end Hom

namespace SegalAdjunction

section Hom

variable {C₀ C₁ : SimplicialSpace.{0}} (A : SegalAdjunction C₀ C₁) (h₀ : C₀.IsSegalSpace)
  (h₁ : C₁.IsSegalSpace)

/-- The functor of the left adjoint. -/
noncomputable abbrev leftFunctor : HomotopyCategory C₀ h₀ ⥤ HomotopyCategory C₁ h₁ :=
  HomotopyCategory.map A.left

/-- The functor of the right adjoint. -/
noncomputable abbrev rightFunctor : HomotopyCategory C₁ h₁ ⥤ HomotopyCategory C₀ h₀ :=
  HomotopyCategory.map A.right

/-- The morphisms of the unit. -/
noncomputable def unitHom (x : HomotopyCategory C₀ h₀) :
    x ⟶ (A.rightFunctor h₀ h₁).obj ((A.leftFunctor h₀ h₁).obj x) :=
  cylinderHom h₀ A.unit_src A.unit_tgt x

/-- The morphisms of the counit. -/
noncomputable def counitHom (z : HomotopyCategory C₁ h₁) :
    (A.leftFunctor h₀ h₁).obj ((A.rightFunctor h₀ h₁).obj z) ⟶ z :=
  cylinderHom h₁ A.counit_src A.counit_tgt z

theorem unitHom_naturality (hF : C₀.IsDiscretelyFibrant) {x y : HomotopyCategory C₀ h₀}
    (f : x ⟶ y) :
    f ≫ A.unitHom h₀ h₁ y =
      A.unitHom h₀ h₁ x ≫ (A.rightFunctor h₀ h₁).map ((A.leftFunctor h₀ h₁).map f) := by
  have h := cylinderHom_naturality h₀ A.unit_src A.unit_tgt hF f
  rw [map_id_map hF, map_comp_map h₁ h₀ A.left A.right hF] at h
  exact h

theorem counitHom_naturality (hF : C₁.IsDiscretelyFibrant) {z w : HomotopyCategory C₁ h₁}
    (g : z ⟶ w) :
    (A.leftFunctor h₀ h₁).map ((A.rightFunctor h₀ h₁).map g) ≫ A.counitHom h₀ h₁ w =
      A.counitHom h₀ h₁ z ≫ g := by
  have h := cylinderHom_naturality h₁ A.counit_src A.counit_tgt hF g
  rw [map_id_map hF, map_comp_map h₀ h₁ A.right A.left hF] at h
  exact h

/-- The outer vertices of the long side of a triangle are those of the short ones. -/
theorem vertexMap_δ_one {X : SimplicialSpace.{0}} (T : (X _⦋2⦌) _⦋0⦌) :
    (X.vertexMap ⦋1⦌ 0).app _ ((X.δ 1).app _ T) = (X.vertexMap ⦋1⦌ 0).app _ ((X.δ 2).app _ T) ∧
      (X.vertexMap ⦋1⦌ 1).app _ ((X.δ 1).app _ T) =
        (X.vertexMap ⦋1⦌ 1).app _ ((X.δ 0).app _ T) :=
  ⟨(vertexFibre.const_map_apply (SimplexCategory.δ (1 : Fin 3)) 0 _ T).trans
      (vertexFibre.const_map_apply (SimplexCategory.δ (2 : Fin 3)) 0 _ T).symm,
    (vertexFibre.const_map_apply (SimplexCategory.δ (1 : Fin 3)) 1 _ T).trans
      (vertexFibre.const_map_apply (SimplexCategory.δ (0 : Fin 3)) 1 _ T).symm⟩

/-- The ends of the edge of a homotopy at a point. -/
theorem cylinderSimplex_end {X Y : SimplicialSpace.{0}} {v : X ⊗ discreteSpace Δ[1] ⟶ Y}
    {φ : X ⟶ Y} {i : Fin 2} (h : pointSection X (SSet.stdSimplex.obj₀Equiv.symm i) ≫ v = φ)
    (x : (X _⦋0⦌) _⦋0⦌) :
    (Y.vertexMap ⦋1⦌ i).app _ ((cylinderSimplex v).app _ x) = (φ.app _).app _ x :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (cylinderSimplex_vertex v i) _) x).trans
    (congrArg (fun f : X ⟶ Y ↦ (f.app _).app _ x) h)

theorem isIso_triangle₁ (x : HomotopyCategory C₀ h₀) :
    IsIso ((A.leftFunctor h₀ h₁).map (A.unitHom h₀ h₁ x) ≫
      A.counitHom h₀ h₁ ((A.leftFunctor h₀ h₁).obj x)) := by
  let T := (cylinderSimplex A.triangle₁).app (op ⦋0⦌) x.pt
  have face : ∀ (i : Fin 3) (w : C₀ ⊗ discreteSpace Δ[1] ⟶ C₁),
      C₀ ◁ discreteSpaceMap (SSet.stdSimplex.δ i) ≫ A.triangle₁ = w →
      (C₁.δ i).app _ T = (cylinderSimplex w).app _ x.pt := fun i w hw ↦ hw ▸
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (cylinderSimplex_map A.triangle₁ (SimplexCategory.δ i)) _) x.pt
  have second : (C₁.δ 0).app _ T =
      (cylinderSimplex A.counit).app _ ((A.left.app _).app _ x.pt) :=
    (face 0 _ A.triangle₁_second).trans (ConcreteCategory.congr_hom (NatTrans.congr_app
      (cylinderSimplex_whiskerRight A.left A.counit) _) x.pt)
  unfold unitHom counitHom cylinderHom
  erw [map_map_homOf, homOf_triangle h₁ T (face 2 _ A.triangle₁_first) second rfl]
  · exact (isInvertibleEdge_iff_isIso_homOf h₁ _ _ _).1
      ((face 1 _ rfl).symm ▸ A.triangle₁_isInvertible x.pt)
  · rw [(vertexMap_δ_one T).1, face 2 _ A.triangle₁_first]
    exact cylinderSimplex_end (by rw [← Category.assoc, A.unit_src, Category.id_comp]) x.pt
  · rw [(vertexMap_δ_one T).2, second]
    exact cylinderSimplex_end A.counit_tgt _

/-- Composition with an arrow whose transpose is invertible is bijective. -/
theorem bijective_comp_of_isIso (hF : C₀.IsDiscretelyFibrant) (hF' : C₁.IsDiscretelyFibrant)
    {x y : HomotopyCategory C₀ h₀} {z : HomotopyCategory C₁ h₁}
    (α : (A.leftFunctor h₀ h₁).obj y ⟶ z)
    [IsIso (A.unitHom h₀ h₁ y ≫ (A.rightFunctor h₀ h₁).map α)] :
    Function.Bijective (fun f : x ⟶ y ↦ (A.leftFunctor h₀ h₁).map f ≫ α) := by
  let t : ((A.leftFunctor h₀ h₁).obj x ⟶ z) → (x ⟶ (A.rightFunctor h₀ h₁).obj z) :=
    fun g ↦ A.unitHom h₀ h₁ x ≫ (A.rightFunctor h₀ h₁).map g
  have ht : Function.Injective t := fun g g' h ↦ by
    have := A.isIso_triangle₁ h₀ h₁ x
    rw [← cancel_epi ((A.leftFunctor h₀ h₁).map (A.unitHom h₀ h₁ x) ≫
      A.counitHom h₀ h₁ ((A.leftFunctor h₀ h₁).obj x)), Category.assoc, Category.assoc,
      ← A.counitHom_naturality h₀ h₁ hF', ← A.counitHom_naturality h₀ h₁ hF',
      ← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (fun w ↦ (A.leftFunctor h₀ h₁).map w ≫ _) h
  have key : ∀ f : x ⟶ y, t ((A.leftFunctor h₀ h₁).map f ≫ α) =
      f ≫ A.unitHom h₀ h₁ y ≫ (A.rightFunctor h₀ h₁).map α := fun f ↦ by
    rw [← Category.assoc f, A.unitHom_naturality h₀ h₁ hF, Category.assoc]
    exact congrArg (_ ≫ ·) ((A.rightFunctor h₀ h₁).map_comp _ _)
  refine ⟨fun f f' h ↦ ?_, fun g ↦ ?_⟩
  · have := congrArg t h
    rwa [key, key, cancel_mono] at this
  · refine ⟨t g ≫ inv (A.unitHom h₀ h₁ y ≫ (A.rightFunctor h₀ h₁).map α), ht ?_⟩
    rw [key, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

end Hom

/-- The adjunction of the cotensors by a simplicial set. -/
noncomputable def cotensor {C₀ C₁ : SimplicialSpace.{u}} (A : SegalAdjunction C₀ C₁)
    (h₀ : C₀.IsCompleteSegalSpace) (h₁ : C₁.IsCompleteSegalSpace) (K : SSet.{u}) :
    SegalAdjunction (C₀ ⋙ ihom K) (C₁ ⋙ ihom K) where
  left := Functor.whiskerRight A.left (ihom K)
  right := Functor.whiskerRight A.right (ihom K)
  unit := cotensorCylinder K A.unit
  unit_src := by rw [pointSection_cotensorCylinder, A.unit_src, Functor.whiskerRight_id']
  unit_tgt := by rw [pointSection_cotensorCylinder, A.unit_tgt, Functor.whiskerRight_comp]
  counit := cotensorCylinder K A.counit
  counit_src := by rw [pointSection_cotensorCylinder, A.counit_src, Functor.whiskerRight_comp]
  counit_tgt := by rw [pointSection_cotensorCylinder, A.counit_tgt, Functor.whiskerRight_id']
  triangle₁ := cotensorCylinder K A.triangle₁
  triangle₁_first := by
    rw [← cotensorCylinder_whiskerLeft, A.triangle₁_first, cotensorCylinder_comp]
  triangle₁_second := by
    rw [← cotensorCylinder_whiskerLeft, A.triangle₁_second, cotensorCylinder_whiskerRight]
  triangle₁_isInvertible x := by
    obtain ⟨φ, rfl⟩ := ihomVertex_surjective x
    rw [← cotensorCylinder_whiskerLeft, cylinderSimplex_cotensorCylinder, ihom_map_ihomVertex]
    exact isInvertibleEdge_ihomVertex h₁ _ fun k ↦ A.triangle₁_isInvertible _
  triangle₂ := cotensorCylinder K A.triangle₂
  triangle₂_first := by
    rw [← cotensorCylinder_whiskerLeft, A.triangle₂_first, cotensorCylinder_whiskerRight]
  triangle₂_second := by
    rw [← cotensorCylinder_whiskerLeft, A.triangle₂_second, cotensorCylinder_comp]
  triangle₂_isInvertible x := by
    obtain ⟨φ, rfl⟩ := ihomVertex_surjective x
    rw [← cotensorCylinder_whiskerLeft, cylinderSimplex_cotensorCylinder, ihom_map_ihomVertex]
    exact isInvertibleEdge_ihomVertex h₀ _ fun k ↦ A.triangle₂_isInvertible _

end SegalAdjunction

end HigherFusion
