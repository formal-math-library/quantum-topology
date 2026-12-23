import Canon.CobordismLurie.LiftedTopologicalEquivariant.Proofs.SpaceModel.Zigzag
import Canon.CobordismLurie.Tangential.Proofs.ObjectModels
import Canon.CobordismLurie.TopologicalEquivariant.Proofs.HomotopyInverse
import Canon.Lemmas.HigherCat.Cylinder

/-!
# Field theories on `(X, E)`-manifolds as continuous equivariant maps

The action of `O(n)` on the objects of a target `C` is one on a space that is equivalent to the
objects.  This space may be taken to be a topological space `Y` with a continuous action.  For `C`
with duals, the field theories on manifolds over a space `X` with a vector bundle `E` are then the
continuous equivariant maps from the bundle of frames of `E` to `Y`.

## Main results

* `CobordismLurie.exists_space_areEquivalentOver`: there is such a space `Y`.
* `CobordismLurie.areWeaklyEquivalentOver_frameValues_of_continuous`: field theories are continuous
  equivariant maps to `Y`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial
open HigherCat HigherBord

noncomputable section

namespace CobordismLurie

section Over

variable {G Y : SSet.{u}}

/-- Homotopic maps to `Y` make a space with an action equivalent to itself over `Y`; the homotopy
need not respect the action. -/
theorem areEquivalentOver_of_mk_eq [MonObj G] (A : Mod SSet.{u} G) {f g : A.X ⟶ Y}
    (h : HomotopyClass.mk f = HomotopyClass.mk g) :
    AreEquivalentOver (⟨A, f⟩ : Σ A : Mod SSet.{u} G, A.X ⟶ Y) ⟨A, g⟩ := by
  let := tensorLeftModObj G A.X Δ[1]
  let Z : Mod SSet.{u} G := ⟨A.X ⊗ Δ[1]⟩
  have h₁ : IsWeakEquivalence (SSet.ι₁ : A.X ⟶ A.X ⊗ Δ[1]) := isWeakEquivalence_ι₁ _
  have h₀ : IsWeakEquivalence (SSet.ι₀ : A.X ⟶ A.X ⊗ Δ[1]) :=
    (h₁.of_comp_left (g := fst A.X Δ[1]) (by rw [SSet.ι₁_fst]; exact isWeakEquivalence_of_isIso _)
      ).of_comp_right (by rw [SSet.ι₀_fst]; exact isWeakEquivalence_of_isIso _)
  let i₀ : A ⟶ Z :=
    { hom := SSet.ι₀, isModHom := (isModHom_iff_smulApp G A.X Z.X _).2 fun _ _ _ => rfl }
  let i₁ : A ⟶ Z :=
    { hom := SSet.ι₁, isModHom := (isModHom_iff_smulApp G A.X Z.X _).2 fun _ _ _ => rfl }
  rw [HomotopyClass.mk_eq_mk_iff] at h
  induction h with
  | rel f g h =>
    obtain ⟨H⟩ := h
    refine .trans _ ⟨Z, H.h⟩ _ (.rel _ _ ⟨i₀, ?_, H.h₀⟩) (.symm _ _ (.rel _ _ ⟨i₁, ?_, H.h₁⟩))
    exacts [h₀, h₁]
  | refl f => exact .refl _
  | symm f g _ ih => exact .symm _ _ ih
  | trans f g k _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

variable [GrpObj G] {A B : Mod SSet.{u} G}

/-- A zigzag starts at a Kan complex. -/
theorem EquivariantZigzag.kanComplex_left (z : EquivariantZigzag G A B) : SSet.KanComplex A.X := by
  cases z <;> assumption

/-- A zigzag of equivariant weak equivalences of Kan complexes carries a map to `Y` along. -/
theorem EquivariantZigzag.exists_areEquivalentOver (z : EquivariantZigzag G A B) (e : B.X ⟶ Y) :
    ∃ e' : A.X ⟶ Y, AreEquivalentOver (⟨B, e⟩ : Σ A : Mod SSet.{u} G, A.X ⟶ Y) ⟨A, e'⟩ := by
  induction z with
  | refl A _ => exact ⟨e, .refl _⟩
  | forward _ f hf z ih =>
    obtain ⟨e', h⟩ := ih e
    exact ⟨f.hom ≫ e', .trans _ _ _ h (.symm _ _ (.rel _ _ ⟨f, hf, rfl⟩))⟩
  | backward hA f hf z ih =>
    obtain ⟨e', h⟩ := ih e
    have := z.kanComplex_left
    obtain ⟨g, hg, -⟩ := IsWeakEquivalence.exists_homotopyInverse hf
    have hm : HomotopyClass.mk e' = HomotopyClass.mk (f.hom ≫ g ≫ e') := by
      have := HomotopyClass.mk_comp_congr_left hg e'
      rw [Category.id_comp, Category.assoc] at this
      exact this.symm
    exact ⟨g ≫ e', .trans _ _ _ h (.trans _ _ _ (areEquivalentOver_of_mk_eq _ hm)
      (.rel _ _ ⟨f, hf, rfl⟩))⟩

end Over

variable {n : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- **A topological space with the action of `O(n)`.**  The framed field theories with their values
at the framed point are equivalent, over the objects of `C` and with the action of `O(n)`, to the
singular complex of a topological space on which `O(n)` acts continuously. -/
theorem exists_space_areEquivalentOver (hC : IsSymmetricMonoidalComplete C) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : MulAction (Matrix.orthogonalGroup (Fin n) ℝ) Y)
      (_ : ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) Y)
      (e : ContinuousMap.yonedaPresheaf extSimplexTop Y ⟶ (C.obj (1 : ℕ)).core),
      AreEquivalentOver (framedTheoriesOver n C)
        ⟨⟨ContinuousMap.yonedaPresheaf extSimplexTop Y⟩, e⟩ := by
  have : SSet.KanComplex (symmMonoidalFun (liftGamma.{0} (PBordFrGamma n n)) C).core :=
    LiftedTangential.kanComplex_core_symmMonoidalFun _ hC
  obtain ⟨Y, _, _, _, ⟨z⟩⟩ := SpaceModel.exists_equivariantZigzag
    (Matrix.orthogonalGroup (Fin n) ℝ) (symmMonoidalFun (liftGamma.{0} (PBordFrGamma n n)) C).core
  obtain ⟨e, he⟩ := z.exists_areEquivalentOver (liftedEvalPoint n C)
  exact ⟨Y, inferInstance, inferInstance, inferInstance, e,
    .trans _ _ _ (areEquivalentOver_framedTheoriesMod hC) (he.comap (liftSSetIso _).hom)⟩

variable {X : Type} [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
  (E : X → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

/-- **Field theories as continuous equivariant maps.**  Let `C` have duals, and let `Y` be a
topological space with a continuous action of `O(n)` whose singular complex is equivalent, over the
objects of `C`, to the framed field theories.  The field theories on bordisms with an
`(X, E)`-structure, sent to their values at the points with the structures of the frames of `E`, are
equivalent to the continuous equivariant maps from the bundle of frames to `Y`. -/
theorem areWeaklyEquivalentOver_frameValues_of_continuous (hn : 1 ≤ n)
    (hC : IsSymmetricMonoidalComplete C) (hd : HasDuals C) (Y : Type) [TopologicalSpace Y]
    [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) Y]
    [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) Y]
    {e : ContinuousMap.yonedaPresheaf extSimplexTop Y ⟶ (C.obj (1 : ℕ)).core}
    (hY : AreEquivalentOver (framedTheoriesOver n C)
      ⟨⟨ContinuousMap.yonedaPresheaf extSimplexTop Y⟩, e⟩) :
    AreWeaklyEquivalentOver (Over.mk (PBordStrGamma.frameValues n E C))
      (Over.mk (singularEquivariantMap (Matrix.orthogonalGroup (Fin n) ℝ)
        (Bundle.orthonormalFrameBundle n E).TotalSpace Y ≫ (equivariantHom _ _ _).ι ≫
          (ihom (ContinuousMap.yonedaPresheaf extSimplexTop
            (Bundle.orthonormalFrameBundle n E).TotalSpace)).map e)) := by
  have : SSet.KanComplex (ContinuousMap.yonedaPresheaf extSimplexTop Y) := extSing.kanComplex _
  refine .trans _ _ _ (areWeaklyEquivalentOver_frameValues_of_areEquivalentOver E hn hC hd hY)
    (.symm _ _ (.rel _ _ ⟨Over.homMk (singularEquivariantMap _ _ Y) ?_,
      TopEq.isWeakEquivalence_singularEquivariantMap_of_isPrincipalBundle
        (Bundle.orthonormalFrameBundle n E).isPrincipalBundle⟩))
  rfl

end CobordismLurie
