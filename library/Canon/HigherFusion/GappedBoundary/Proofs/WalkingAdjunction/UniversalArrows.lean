import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.MapHomotopy
import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.SegalAdjunction
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Power

/-!
# Universal arrows of an adjunction between Segal spaces

An arrow out of the image of a left adjoint is universal when its transpose is invertible. The
universal arrows form a union of components of the space of all such arrows.

## Main definitions

* `HigherFusion.SegalAdjunction.universalArrows`

## Main results

* `HigherFusion.SegalAdjunction.exists_universalArrows_over`: every family of objects is
  the family of targets of universal arrows.
* `HigherFusion.SegalAdjunction.isIso_transpose_of_universalArrows`: a family of
  universal arrows has an invertible transpose.
-/

open Canon Canon.SimplicialSpace
open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open CartesianMonoidalCategory (lift)
open SSet.modelCategoryQuillen

namespace HigherFusion

/-- The faces of an edge are its two vertices. -/
theorem face₁_eq_vertex (X : SimplicialSpace.{0}) :
    X.face₁ 0 = X.vertex ⦋1⦌ 1 ∧ X.face₁ 1 = X.vertex ⦋1⦌ 0 :=
  have h : SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 ∧
      SimplexCategory.δ (1 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 := by decide
  ⟨congrArg (fun θ ↦ X.map (Quiver.Hom.op θ)) h.1, congrArg (fun θ ↦ X.map (Quiver.Hom.op θ)) h.2⟩

/-- The first end of the edges of a homotopy. -/
theorem cylinderSimplex_face₁_one {X Y : SimplicialSpace.{0}}
    {v : X ⊗ discreteSpace Δ[1] ⟶ Y} {φ : X ⟶ Y}
    (h : pointSection X (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ v = φ) :
    cylinderSimplex v ≫ Y.face₁ 1 = φ.app (op ⦋0⦌) := by
  rw [(face₁_eq_vertex Y).2, cylinderSimplex_vertex, h]

/-- The second end of the edges of a homotopy. -/
theorem cylinderSimplex_face₁_zero {X Y : SimplicialSpace.{0}}
    {v : X ⊗ discreteSpace Δ[1] ⟶ Y} {φ : X ⟶ Y}
    (h : pointSection X (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ v = φ) :
    cylinderSimplex v ≫ Y.face₁ 0 = φ.app (op ⦋0⦌) := by
  rw [(face₁_eq_vertex Y).1, cylinderSimplex_vertex, h]

/-- Maps of simplicial spaces commute with the faces of edges. -/
@[reassoc]
theorem face₁_naturality {X Y : SimplicialSpace.{0}} (F : X ⟶ Y) (i : Fin 2) :
    X.face₁ i ≫ F.app (op ⦋0⦌) = F.app (op ⦋1⦌) ≫ Y.face₁ i :=
  F.naturality _

namespace SegalAdjunction

variable {C₀ C₁ : SimplicialSpace.{0}} (A : SegalAdjunction C₀ C₁)

/-- The arrows out of the image of the left adjoint. -/
noncomputable abbrev arrows : SSet.{0} :=
  pullback (A.left.app (op ⦋0⦌)) (C₁.face₁ 1)

/-- The target of an arrow out of the image. -/
noncomputable abbrev arrowTarget : A.arrows ⟶ C₁ _⦋0⦌ :=
  pullback.snd _ _ ≫ C₁.face₁ 0

/-- The unit at the source of an arrow, followed by the image of the arrow. -/
noncomputable def transposePair : A.arrows ⟶ pullback (C₀.face₁ 0) (C₀.face₁ 1) :=
  pullback.lift (pullback.fst _ _ ≫ cylinderSimplex A.unit)
    (pullback.snd _ _ ≫ A.right.app (op ⦋1⦌)) (by
      rw [Category.assoc, cylinderSimplex_face₁_zero A.unit_tgt, NatTrans.comp_app,
        pullback.condition_assoc, Category.assoc]
      exact congrArg (_ ≫ ·) (face₁_naturality A.right 1))

@[reassoc]
theorem transposePair_fst :
    A.transposePair ≫ pullback.fst _ _ = pullback.fst _ _ ≫ cylinderSimplex A.unit :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem transposePair_snd :
    A.transposePair ≫ pullback.snd _ _ = pullback.snd _ _ ≫ A.right.app (op ⦋1⦌) :=
  pullback.lift_snd _ _ _

/-- The triangles composing the unit with the image of an arrow. -/
noncomputable abbrev transposes : SSet.{0} :=
  pullback A.transposePair (pullback.lift (C₀.face₂ 2) (C₀.face₂ 0) δ_two_δ_zero)

/-- The transpose of an arrow, on the long side of such a triangle. -/
noncomputable abbrev transposeLong : A.transposes ⟶ C₀ _⦋1⦌ :=
  pullback.snd _ _ ≫ C₀.face₂ 1

/-- The components of the arrows with invertible transpose. -/
noncomputable def universalClasses : Set (SSet.π₀ A.arrows) :=
  SSet.mapπ₀ (pullback.fst _ _) '' (SSet.mapπ₀ A.transposeLong ⁻¹' C₀.invertibleClasses)

/-- The universal arrows. -/
noncomputable abbrev universalArrows : A.arrows.Subcomplex :=
  componentsSubcomplex A.arrows A.universalClasses

/-- The target of a universal arrow. -/
noncomputable abbrev universalTarget : (A.universalArrows : SSet.{0}) ⟶ C₁ _⦋0⦌ :=
  A.universalArrows.ι ≫ A.arrowTarget

variable (h₀ : C₀.IsCompleteSegalSpace) (h₁ : C₁.IsCompleteSegalSpace)
  (hF₀ : C₀.IsDiscretelyFibrant) (hF₁ : C₁.IsDiscretelyFibrant)

include h₀ hF₀

/-- The triangles over the arrows form a trivial fibration. -/
theorem rlp_transposes :
    (MorphismProperty.monomorphisms SSet.{0}).rlp
      (pullback.fst A.transposePair (pullback.lift (C₀.face₂ 2) (C₀.face₂ 0) δ_two_δ_zero)) :=
  MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{0}).rlp)
    (IsPullback.of_hasPullback _ _).flip (hF₀.isStrictSegal h₀.toIsSegalSpace).triangle

/-- An arrow is universal when the long side of any triangle over it is invertible. -/
theorem π₀_mk_mem_universalClasses_iff (q : A.transposes _⦋0⦌) :
    SSet.π₀.mk ((pullback.fst A.transposePair _ : A.transposes ⟶ _).app _ q) ∈
        A.universalClasses ↔
      C₀.IsInvertibleEdge (A.transposeLong.app _ q) := by
  constructor
  · rintro ⟨c, hc, e⟩
    obtain rfl : c = SSet.π₀.mk q := (mapπ₀_bijective_of_rlp _ (A.rlp_transposes h₀ hF₀)).1 e
    obtain ⟨f, hf, hinv⟩ := hc
    exact hinv.of_π₀_eq hf
  · exact fun h ↦ ⟨SSet.π₀.mk q, ⟨_, rfl, h⟩, rfl⟩

include h₁

omit h₁ in
/-- Every family of objects is the family of targets of universal arrows, the counit. -/
theorem exists_universalArrows_over {K : SSet.{0}} (w : K ⟶ C₁ _⦋0⦌) :
    ∃ v : K ⟶ (A.universalArrows : SSet.{0}), v ≫ A.universalTarget = w := by
  let u : K ⟶ C₀ _⦋0⦌ := w ≫ A.right.app (op ⦋0⦌)
  let e : K ⟶ C₁ _⦋1⦌ := w ≫ cylinderSimplex A.counit
  have hue : u ≫ A.left.app (op ⦋0⦌) = e ≫ C₁.face₁ 1 := by
    simp only [u, e, Category.assoc, cylinderSimplex_face₁_one A.counit_src, NatTrans.comp_app]
  let v : K ⟶ A.arrows := pullback.lift u e hue
  have hT : v ≫ A.transposePair =
      (w ≫ cylinderSimplex A.triangle₂) ≫
        pullback.lift (C₀.face₂ 2) (C₀.face₂ 0) δ_two_δ_zero := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, transposePair_fst, pullback.lift_fst,
        pullback.lift_fst_assoc]
      simp only [u, Category.assoc]
      exact congrArg (w ≫ ·) (((cylinderSimplex_whiskerRight A.right A.unit).symm.trans
        (congrArg cylinderSimplex A.triangle₂_first.symm)).trans
          (cylinderSimplex_map A.triangle₂ (SimplexCategory.δ (2 : Fin 3))).symm)
    · rw [Category.assoc, Category.assoc, transposePair_snd, pullback.lift_snd,
        pullback.lift_snd_assoc]
      simp only [e, Category.assoc]
      exact congrArg (w ≫ ·) (((cylinderSimplex_comp A.counit A.right).symm.trans
        (congrArg cylinderSimplex A.triangle₂_second.symm)).trans
          (cylinderSimplex_map A.triangle₂ (SimplexCategory.δ (0 : Fin 3))).symm)
  let q : K ⟶ A.transposes := pullback.lift v (w ≫ cylinderSimplex A.triangle₂) hT
  have hq : q ≫ A.transposeLong = w ≫ cylinderSimplex
      (C₁ ◁ discreteSpaceMap (SSet.stdSimplex.δ (1 : Fin 3)) ≫ A.triangle₂) := by
    rw [pullback.lift_snd_assoc, Category.assoc]
    exact congrArg (w ≫ ·) (cylinderSimplex_map A.triangle₂ (SimplexCategory.δ (1 : Fin 3)))
  refine ⟨componentsLift A.universalClasses v fun k ↦ ?_, ?_⟩
  · have hk : v.app (op ⦋0⦌) k =
        (pullback.fst A.transposePair _ : A.transposes ⟶ _).app _ (q.app _ k) :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst v _ hT) (op ⦋0⦌)) k).symm
    rw [hk, A.π₀_mk_mem_universalClasses_iff h₀ hF₀]
    have := ConcreteCategory.congr_hom (NatTrans.congr_app hq (op ⦋0⦌)) k
    exact this.symm ▸ A.triangle₂_isInvertible _
  · rw [componentsLift_ι_assoc, pullback.lift_snd_assoc, Category.assoc,
      cylinderSimplex_face₁_zero A.counit_tgt, NatTrans.id_app, Category.comp_id]

/-- The transpose of a family of universal arrows is invertible. -/
theorem isIso_transpose_of_universalArrows {K : SSet.{0}}
    (v : K ⟶ (A.universalArrows : SSet.{0})) (y : K ⟶ C₀ _⦋0⦌) (z : K ⟶ C₁ _⦋0⦌)
    (e : K ⟶ C₁ _⦋1⦌) (hy : v ≫ A.universalArrows.ι ≫ pullback.fst _ _ = y)
    (he : v ≫ A.universalArrows.ι ≫ pullback.snd _ _ = e)
    (he₀ : (vertexMap (C₁ ⋙ ihom K) ⦋1⦌ 0).app _ (ihomVertex e) =
      ihomVertex (y ≫ A.left.app (op ⦋0⦌)))
    (he₁ : (vertexMap (C₁ ⋙ ihom K) ⦋1⦌ 1).app _ (ihomVertex e) = ihomVertex z) :
    IsIso ((A.cotensor h₀ h₁ K).unitHom (IsSegalSpace.cotensor h₀.toIsSegalSpace hF₀ K)
        (IsSegalSpace.cotensor h₁.toIsSegalSpace hF₁ K) ⟨ihomVertex y⟩ ≫
      ((A.cotensor h₀ h₁ K).rightFunctor (IsSegalSpace.cotensor h₀.toIsSegalSpace hF₀ K)
        (IsSegalSpace.cotensor h₁.toIsSegalSpace hF₁ K)).map (HomotopyCategory.homOf _ (ihomVertex
            e)
          (x := ((Functor.whiskerRight A.left (ihom K)).app (op ⦋0⦌)).app _ (ihomVertex y))
          (y := ihomVertex z) (he₀.trans (ihom_map_ihomVertex _ _).symm) he₁)) := by
  obtain ⟨q, hq⟩ := exists_comp_eq_of_rlp (A.rlp_transposes h₀ hF₀) (v ≫ A.universalArrows.ι)
  let τ : K ⟶ C₀ _⦋2⦌ := q ≫ pullback.snd _ _
  have hτ : q ≫ A.transposeLong = τ ≫ C₀.face₂ 1 := (Category.assoc _ _ _).symm
  have h2 : τ ≫ C₀.δ 2 = y ≫ cylinderSimplex A.unit := by
    have := congrArg (fun f ↦ q ≫ f ≫ pullback.fst _ _) (pullback.condition
      (f := A.transposePair) (g := pullback.lift (C₀.face₂ 2) (C₀.face₂ 0) δ_two_δ_zero))
    simp only [Category.assoc, transposePair_fst, pullback.lift_fst] at this
    rw [reassoc_of% hq] at this
    rw [← hy]
    simp only [τ, Category.assoc]
    exact this.symm
  have h0 : τ ≫ C₀.δ 0 = e ≫ A.right.app (op ⦋1⦌) := by
    have := congrArg (fun f ↦ q ≫ f ≫ pullback.snd _ _) (pullback.condition
      (f := A.transposePair) (g := pullback.lift (C₀.face₂ 2) (C₀.face₂ 0) δ_two_δ_zero))
    simp only [Category.assoc, transposePair_snd, pullback.lift_snd] at this
    rw [reassoc_of% hq] at this
    rw [← he]
    simp only [τ, Category.assoc]
    exact this.symm
  have hinv : ∀ k, C₀.IsInvertibleEdge ((τ ≫ C₀.face₂ 1).app (op ⦋0⦌) k) := fun k ↦ by
    have hk := (A.π₀_mk_mem_universalClasses_iff h₀ hF₀ (q.app _ k)).1 (by
      have := π₀_mk_mem_of_componentsSubcomplex A.universalClasses (v.app _ k)
      exact (congrArg (fun a ↦ SSet.π₀.mk a ∈ A.universalClasses)
        (ConcreteCategory.congr_hom (NatTrans.congr_app hq (op ⦋0⦌)) k)).mpr this)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hτ (op ⦋0⦌)) k) ▸ hk
  have first : (SimplicialObject.δ (C₀ ⋙ ihom K) 2).app _ (ihomVertex τ) =
      (cylinderSimplex (A.cotensor h₀ h₁ K).unit).app (op ⦋0⦌) (ihomVertex y) := by
    change ((ihom K).map (C₀.δ 2)).app _ (ihomVertex τ) = _
    rw [ihom_map_ihomVertex, h2, ← ihom_map_ihomVertex, ← cylinderSimplex_cotensorCylinder]
    rfl
  have second : (SimplicialObject.δ (C₀ ⋙ ihom K) 0).app _ (ihomVertex τ) =
      ((A.cotensor h₀ h₁ K).right.app (op ⦋1⦌)).app (op ⦋0⦌) (ihomVertex e) := by
    change ((ihom K).map (C₀.δ 0)).app _ (ihomVertex τ) =
      ((ihom K).map (A.right.app (op ⦋1⦌))).app _ (ihomVertex e)
    rw [ihom_map_ihomVertex, h0, ihom_map_ihomVertex]
  unfold unitHom cylinderHom
  erw [HomotopyCategory.map_map_homOf, HomotopyCategory.homOf_triangle
    (IsSegalSpace.cotensor h₀.toIsSegalSpace hF₀ K) (ihomVertex τ) first second rfl]
  · refine (HomotopyCategory.isInvertibleEdge_iff_isIso_homOf _ _ _ _).1 ?_
    change IsInvertibleEdge (C₀ ⋙ ihom K)
      (((ihom K).map (C₀.face₂ 1)).app _ (ihomVertex τ))
    rw [ihom_map_ihomVertex]
    exact isInvertibleEdge_ihomVertex h₀ _ hinv
  · rw [(vertexMap_δ_one _).1, first]
    exact cylinderSimplex_end (A.cotensor h₀ h₁ K).unit_src _
  · rw [(vertexMap_δ_one _).2, second]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      ((A.cotensor h₀ h₁ K).right.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) _)
        (ihomVertex e)).symm.trans
        (congrArg (((A.cotensor h₀ h₁ K).right.app (op ⦋0⦌)).app (op ⦋0⦌)) he₁)

end SegalAdjunction

end HigherFusion
