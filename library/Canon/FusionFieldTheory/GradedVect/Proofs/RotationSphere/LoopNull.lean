/-
The loop of one full turn in a space of objects.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Scalar.LoopClass
import Canon.Lemmas.FusionFieldTheory.FixedPoints.Circle
import Canon.FusionFieldTheory.Framed.Proofs.LabelsComposition
import Canon.FusionFieldTheory.Proofs.RotationSphere.Composition

/-!
# The loop of one turn among the objects of a fold Segal space

A map `f` from the rotations of the plane to the objects of a complete fold Segal space carries
the loop of one turn to an automorphism in the homotopy category. If this is the identity, the
loop bounds a triangle in the form that the criterion
`FusionFieldTheory.exists_fixedPoint_fixedVertexFibre_of_rotationLoop` asks for.

## Main results

* `FusionFieldTheory.RotationSphere.exists_triangle_rotationLoop_of_homOfPath_eq_id`
* `FusionFieldTheory.RotationSphere.exists_triangle_rotationLoop_of_composition`: the triangle
  from null composites with a second side whose composition functor detects automorphisms.
* `FusionFieldTheory.RotationSphere.eq_id_of_compositionFunctor_map_eq_id_of_iso`: labels detect
  automorphisms of the objects isomorphic to them.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherBord Matrix

noncomputable section

namespace FusionFieldTheory.RotationSphere

/-- The loop of one turn, as a map from the interval. -/
def turnPath : Δ[1] ⟶ (ContinuousMap.yonedaPresheaf extSimplexTop (rotationGroup 2)) :=
    SSet.yonedaEquiv.symm rotationLoop

/-- The ends of the loop of one turn are the unit. -/
theorem intervalVertex_turnPath (i : Fin 2) :
    intervalVertex i ≫ turnPath = SSet.const (oneApp ((ContinuousMap.yonedaPresheaf extSimplexTop
        (rotationGroup 2))) (op ⦋0⦌)) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  refine ContinuousMap.ext fun s : ExtSimplex 0 => ?_
  change turn ((ExtSimplex.map (fun _ : Fin 1 => i) s).1 1) = 1
  rw [ExtSimplex.eq_vertex_zero s, ExtSimplex.map_vertex]
  fin_cases i
  · simp [ExtSimplex.vertex, turn_zero]
  · simpa [ExtSimplex.vertex] using turn_intCast 1

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 1)} {x : X.Obj}
  {f : (ContinuousMap.yonedaPresheaf extSimplexTop (rotationGroup 2)) ⟶ X.zeroSlice _⦋0⦌}

/-- The ends of the image of the loop of one turn. -/
theorem intervalVertex_turnPath_comp (hf : f.app _ (oneApp ((ContinuousMap.yonedaPresheaf
    extSimplexTop (rotationGroup 2))) _) = X.objZero x) (i : Fin 2) :
    intervalVertex i ≫ turnPath ≫ f = SSet.const (X.objZero x) := by
  rw [← Category.assoc, intervalVertex_turnPath, SSet.const_comp, hf]

/-- **A trivial automorphism bounds a triangle**: if the image of the loop of one turn has the
identity as its morphism, it bounds a triangle with the other two sides constant. -/
theorem exists_triangle_rotationLoop_of_homOfPath_eq_id (hX : IsCompleteNFoldSegal X)
    (hf : f.app _ (oneApp ((ContinuousMap.yonedaPresheaf extSimplexTop (rotationGroup 2))) _) =
        X.objZero x)
    (h : hoCat.homOfPath (turnPath ≫ f) (intervalVertex_turnPath_comp hf 0)
      (intervalVertex_turnPath_comp hf 1) = 𝟙 (hoCat.mk x)) :
    ∃ s : (X.zeroSlice _⦋0⦌) _⦋2⦌,
      (X.zeroSlice _⦋0⦌).δ 0 s = (X.zeroSlice _⦋0⦌).σ 0 (f.app _ (oneApp
          ((ContinuousMap.yonedaPresheaf extSimplexTop (rotationGroup 2))) _)) ∧
        (X.zeroSlice _⦋0⦌).δ 1 s = f.app _ rotationLoop ∧
        (X.zeroSlice _⦋0⦌).δ 2 s = (X.zeroSlice _⦋0⦌).σ 0 (f.app _ (oneApp
            ((ContinuousMap.yonedaPresheaf extSimplexTop (rotationGroup 2))) _)) := by
  have := (isCompleteSegalSpace_zeroSlice hX).1.1 0
  obtain ⟨t, h₁, h₀, h₂⟩ := exists_triangle_diagonal_of_side
    (exists_triangle_of_homOfPath_eq_id hX _ _ _ h)
  have hc : SSet.yonedaEquiv (SSet.const (X.objZero x) : Δ[1] ⟶ X.zeroSlice _⦋0⦌) =
      (X.zeroSlice _⦋0⦌).σ 0 (f.app _ (oneApp ((ContinuousMap.yonedaPresheaf extSimplexTop
          (rotationGroup 2))) _)) := by
    rw [hf]
    exact congrArg (fun b => (X.zeroSlice _⦋0⦌).map b (X.objZero x))
      (congrArg Quiver.Hom.op (Subsingleton.elim _ _))
  have hd : ∀ k, (X.zeroSlice _⦋0⦌).δ k (SSet.yonedaEquiv t) =
      SSet.yonedaEquiv (SSet.stdSimplex.δ k ≫ t) := fun k =>
    (SSet.stdSimplex.yonedaEquiv_δ_comp _ _).symm
  refine ⟨SSet.yonedaEquiv t, ?_, ?_, ?_⟩
  · rw [hd, h₀, hc]
  · rw [hd, h₁, turnPath, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  · rw [hd, h₂, hc]

section Composition

/-- **The triangle from null composites**: witnesses of composition over the rotations, with
first sides `φ` and with second sides and composites constant up to homotopy, make the image of
the loop of one turn bound a triangle, when composition with the second side detects the trivial
automorphism. -/
theorem exists_triangle_rotationLoop_of_composition {Y : NUpleSimplicialSpace.{0} 2}
    (hY : IsCompleteNFoldSegal Y) {p q r : Y.Obj} {a : (Y.homSpace p q).Obj}
    {b : (Y.homSpace q r).Obj} {c : (Y.homSpace p r).Obj}
    {φ : (ContinuousMap.yonedaPresheaf extSimplexTop (rotationGroup 2)) ⟶ (Y.homSpace p
        q).zeroSlice _⦋0⦌}
    (w : (ContinuousMap.yonedaPresheaf extSimplexTop (rotationGroup 2)) ⟶ (Y.compSpace p q
        r).zeroSlice _⦋0⦌)
    (hfirst : HomotopyClass.mk (w ≫ objectsMap (Y.compFirst p q r)) = HomotopyClass.mk φ)
    (hsecond : HomotopyClass.mk (w ≫ objectsMap (Y.compSecond p q r)) =
      HomotopyClass.mk (SSet.const ((Y.homSpace q r).objZero b)))
    (hcomposite : HomotopyClass.mk (w ≫ objectsMap (Y.compComposite p q r)) =
      HomotopyClass.mk (SSet.const ((Y.homSpace p r).objZero c)))
    (hφ : φ.app _ (oneApp ((ContinuousMap.yonedaPresheaf extSimplexTop (rotationGroup 2))) _) =
        (Y.homSpace p q).objZero a)
    (hdet : ∀ θ : hoCat.mk a ⟶ hoCat.mk a,
      (Core.compositionFunctor p q r hY).map (Prod.mkHom θ (𝟙 (hoCat.mk b))) = 𝟙 _ → θ = 𝟙 _) :
    ∃ s : ((Y.homSpace p q).zeroSlice _⦋0⦌) _⦋2⦌,
      ((Y.homSpace p q).zeroSlice _⦋0⦌).δ 0 s =
          ((Y.homSpace p q).zeroSlice _⦋0⦌).σ 0 (φ.app _ (oneApp ((ContinuousMap.yonedaPresheaf
              extSimplexTop (rotationGroup 2))) _)) ∧
        ((Y.homSpace p q).zeroSlice _⦋0⦌).δ 1 s = φ.app _ rotationLoop ∧
        ((Y.homSpace p q).zeroSlice _⦋0⦌).δ 2 s =
          ((Y.homSpace p q).zeroSlice _⦋0⦌).σ 0 (φ.app _ (oneApp ((ContinuousMap.yonedaPresheaf
              extSimplexTop (rotationGroup 2))) _)) :=
  exists_triangle_rotationLoop_of_homOfPath_eq_id (isCompleteNFoldSegal_homSpace hY p q) hφ
    (hdet _ (compositionFunctor_map_homOfPath_eq_id hY w hfirst hsecond hcomposite hφ turnPath
      (intervalVertex_turnPath 0) (intervalVertex_turnPath 1)
      (intervalVertex_turnPath_comp hφ 0) (intervalVertex_turnPath_comp hφ 1)))

universe v₁ v₂ v₃ u₁ u₂ u₃

/-- A functor of two variables that detects trivial automorphisms in the first variable at one
pair of objects detects them at every isomorphic pair. -/
theorem eq_id_of_map_mkHom_of_iso {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {E : Type u₃} [Category.{v₃} E] (F : C × D ⥤ E) {c c' : C} {d d' : D} (α : c ≅ c')
    (β : d ≅ d') (hdet : ∀ θ : c' ⟶ c', F.map (Prod.mkHom θ (𝟙 d')) = 𝟙 _ → θ = 𝟙 _)
    (θ : c ⟶ c) (h : F.map (Prod.mkHom θ (𝟙 d)) = 𝟙 _) : θ = 𝟙 _ := by
  have e : Prod.mkHom (α.inv ≫ θ ≫ α.hom) (𝟙 d') =
      (Iso.prod α β).inv ≫ Prod.mkHom θ (𝟙 d) ≫ (Iso.prod α β).hom := by
    ext <;> simp
  have := hdet (α.inv ≫ θ ≫ α.hom) (by
    rw [e, F.map_comp, F.map_comp, h, Category.id_comp, ← F.map_comp, Iso.inv_hom_id, F.map_id])
  rw [← cancel_epi α.inv, ← cancel_mono α.hom]
  simpa using this

open TensorCat in
/-- **Labels detect automorphisms of what they label**: an automorphism of an arrow isomorphic to
a labelled one whose endomorphisms are zero or invertible is the identity as soon as its composite
with an arrow isomorphic to a labelled one, with non-zero composite, is the identity. -/
theorem eq_id_of_compositionFunctor_map_eq_id_of_iso {k : Type} [Field k] [PerfectField k]
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation k A)
    {C D : FinTensorCat.{0, 0, 1} k} {M N Q : FinBimodCat k C D} {s : M ⟶ N} {t : N ⟶ Q}
    (hs : ∀ a : s ⟶ s, a = 0 ∨ IsIso a) (hst : 𝟙 (s ≫ t) ≠ 0)
    {a : ((oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)).homSpace (P.one M) (P.one N)).Obj}
    {b : ((oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)).homSpace (P.one N) (P.one Q)).Obj}
    (α : hoCat.mk a ≅ (threeFunctor P M N).obj s) (β : hoCat.mk b ≅ (threeFunctor P N Q).obj t)
    (θ : hoCat.mk a ⟶ hoCat.mk a)
    (h : (Core.compositionFunctor (P.one M) (P.one N) (P.one Q)
      (isCompleteNFoldSegal_oneHom P C D)).map (Prod.mkHom θ (𝟙 (hoCat.mk b))) = 𝟙 _) :
    θ = 𝟙 _ :=
  eq_id_of_map_mkHom_of_iso _ α β
    (fun _ h' => eq_id_of_compositionFunctor_map_eq_id P hs hst h') θ h

end Composition

end FusionFieldTheory.RotationSphere
