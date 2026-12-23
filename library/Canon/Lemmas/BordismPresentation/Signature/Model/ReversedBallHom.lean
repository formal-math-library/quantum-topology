/-
One-morphisms over surfaces of genus zero, with balls.
-/
import Canon.Lemmas.Bordism.ConnectedClassification
import Canon.Lemmas.Bordism.SignatureBallHom
import Canon.Lemmas.Bordism.TwoDim
import Canon.Lemmas.BordismPresentation.Signature.Model.ContractibleParts

/-!
# Ball bounded 1-morphisms over surfaces of genus zero

Where the bounding surfaces of the objects are made of discs, every connected surface of genus
zero, such as a pair of pants or a disc read backwards, is the surface of a 1-morphism with a
ball as its bounding 3-manifold.

## Main results

* `BordismPresentation.Signature.exists_ballHom_of_genus_eq_zero`: a connected surface of genus
  zero between unions of discs, closed up, with a ball.
* `BordismPresentation.Signature.connectedSpace_and_genus_eq_zero_of_isPantsModel`,
  `BordismPresentation.Signature.connectedSpace_and_genus_eq_zero_of_isDiscModel`: the surfaces
  it is used for.
-/

open CategoryTheory Bicategory Set Function Bordism BordismB
open scoped Manifold ContDiff

noncomputable section

namespace BordismPresentation.Signature

/-- **A surface of genus zero with a ball.**  Let the objects `D` and `A` be bounded by surfaces
on which all maps to the circle have logarithms, as unions of discs are.  A connected surface `W`
of genus zero between their 1-manifolds is the surface of a 1-morphism from `D` to `A` whose
bounding 3-manifold is homeomorphic to the closed unit ball: the closed-up surface is a
sphere. -/
theorem exists_ballHom_of_genus_eq_zero (D A : CSig.Obj)
    [Subsingleton (Bruschlinsky.H1 D.bounding.carrier)]
    [Subsingleton (Bruschlinsky.H1 A.bounding.carrier)] {M N : ClosedOrientedManifold 1}
    (hD : D.manifold = M) (hA : A.manifold = N) {W : BordismB M N} [ConnectedSpace W.carrier]
    (hW : ∀ c, genus W c = 0) :
    ∃ f : CSig.Hom D A, HEq f.bordism W ∧
      Nonempty (f.bounding.carrier ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨M', F₀, hF₀⟩ := D
  obtain ⟨N', F, hF⟩ := A
  obtain rfl : M' = M := hD
  obtain rfl : N' = N := hA
  have hbij : Bijective F₀.compOut :=
    bijective_compOut_bounding (⟨M', F₀, hF₀⟩ : CSig.Obj)
  have hbij' : Bijective F.reverse.compIn := by
    rw [compIn_reverse]
    exact bijective_compOut_bounding (⟨N', F, hF⟩ : CSig.Obj)
  -- the surfaces bounding the incoming end and `W` make a connected surface of genus zero
  have hG := isGluing_glue F₀ W
  have hsurj : ∀ c, ∃ w, hG.compMap (Sum.inr w) = c := fun c => by
    obtain ⟨v | w, rfl⟩ := hG.compMap_surjective c
    · obtain ⟨e, rfl⟩ := hbij.2 v
      exact ⟨W.compIn e, (hG.compMap_edge e).symm⟩
    · exact ⟨w, rfl⟩
  have hsub : Subsingleton (ConnectedComponents (glue F₀ W).carrier) := ⟨fun c c' => by
    obtain ⟨w, rfl⟩ := hsurj c
    obtain ⟨w', rfl⟩ := hsurj c'
    rw [Subsingleton.elim w w']⟩
  have hg : ∀ c, genus (glue F₀ W) c = 0 := fun c => by
    obtain ⟨w, rfl⟩ := hsurj c
    rw [genus_eq_of_bijective_left F₀.compOut hG.compMap (genus F₀) (genus W)
      (genus (glue F₀ W)) hbij (hG.compMap_inr_injective hbij)
      (genus_eq_zero_of_subsingleton F₀) (genus_glue hG (hasGenus _) (hasGenus _)) w]
    exact hW w
  -- with the surface bounding the outgoing end they make a sphere, which bounds a ball
  have hC := isGluing_glue (glue F₀ W) F.reverse
  have hsurj' : ∀ c, ∃ v, hC.compMap (Sum.inl v) = c := fun c => by
    obtain ⟨v | w, rfl⟩ := hC.compMap_surjective c
    · exact ⟨v, rfl⟩
    · obtain ⟨e, rfl⟩ := hbij'.2 w
      exact ⟨(glue F₀ W).compOut e, hC.compMap_edge e⟩
  have hconn : ConnectedSpace (glue (glue F₀ W) F.reverse).carrier :=
    { toPreconnectedSpace := ⟨isPreconnected_of_forall_pair fun x _ y _ =>
        ⟨connectedComponent x, subset_univ _, mem_connectedComponent,
          ConnectedComponents.coe_eq_coe'.1 (by
            obtain ⟨v, hv⟩ := hsurj' (ConnectedComponents.mk x)
            obtain ⟨v', hv'⟩ := hsurj' (ConnectedComponents.mk y)
            rw [← hv, ← hv', Subsingleton.elim v v']),
          isPreconnected_connectedComponent⟩⟩
      toNonempty := ⟨glueInl (glue F₀ W) F.reverse
        (glueInr F₀ W (Classical.arbitrary W.carrier))⟩ }
  have := connectedSpace_roundSphere
  have hs : (glue (glue F₀ W) F.reverse).Equiv (sphere 1) :=
    equiv_of_genus_eq _ _ fun c c' => by
      obtain ⟨v, rfl⟩ := hsurj' c
      rw [genus_sphere_one, genus_eq_of_bijective_right (glue F₀ W).compOut F.reverse.compIn
        hC.compMap (genus (glue F₀ W)) (genus F.reverse) (genus (glue (glue F₀ W) F.reverse))
        hbij' hC.compMap_edge (fun v v' _ => Subsingleton.elim v v')
        (fun w => (genus_reverse F w).trans (genus_eq_zero_of_subsingleton F w))
        (genus_glue hC (hasGenus _) (hasGenus _)) v]
      exact hg v
  obtain ⟨c, iOut, h⟩ := hC.congr (W₁' := glue F₀ W) (W₂' := F.reverse) (BordismB.Equiv.refl _)
    (BordismB.Equiv.refl _) hs
  obtain ⟨V, hV⟩ := SignatureBall.exists_twoBordism_sphere
  have : ConnectedSpace V.carrier := by
    obtain ⟨e⟩ := hV
    have := (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).contractibleSpace ⟨0, by simp⟩
    have : ContractibleSpace V.carrier := e.contractibleSpace
    infer_instance
  exact ⟨{ bordism := W
           closed := sphere 1
           inclIn := c ∘ glueInl F₀ W
           inclBordism := c ∘ glueInr F₀ W
           inclOut := iOut
           isClosedUp := ⟨glue F₀ W, _, _, c, hG, h, rfl, rfl⟩
           bounding := V
           componentwise := ⟨fun w => ⟨Classical.arbitrary _, by
               rw [PreconnectedSpace.connectedComponent_eq_univ]
               exact mem_univ _⟩, fun x y _ => by
               rw [PreconnectedSpace.connectedComponent_eq_univ]
               exact mem_univ _⟩ }, HEq.rfl, hV⟩

section Surfaces

variable {M N : ClosedOrientedManifold 1} {W : BordismB M N}

/-- A bordism with a standard planar model of the pair of pants is connected of genus zero. -/
theorem connectedSpace_and_genus_eq_zero_of_isPantsModel {ι : W.carrier → ℂ}
    (h : IsPantsModel W ι) : ConnectedSpace W.carrier ∧ ∀ c, genus W c = 0 := by
  obtain ⟨rfl, rfl, W₀, ι₀, hW₀, hW, -⟩ := h
  obtain rfl := eq_of_heq hW
  obtain ⟨e, -, -, hg⟩ := hW₀.equiv_pants.symm.exists_connectedComponentsEquiv
  refine ⟨hW₀.connectedSpace, fun c => ?_⟩
  obtain ⟨c, rfl⟩ := e.surjective c
  exact (hg genusData c).trans (genus_pants c)

/-- A bordism with a standard planar model of the disc is connected of genus zero. -/
theorem connectedSpace_and_genus_eq_zero_of_isDiscModel {κ : W.carrier → ℂ}
    (h : IsDiscModel W κ) : ConnectedSpace W.carrier ∧ ∀ c, genus W c = 0 := by
  obtain ⟨rfl, rfl, W₀, κ₀, hW₀, hW, -⟩ := h
  obtain rfl := eq_of_heq hW
  have := Metric.contractibleSpace_closedBall (x := (0 : ℂ)) zero_le_one
  have : ContractibleSpace W.carrier :=
    (hW₀.1.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hW₀.2.1)).contractibleSpace
  have : Subsingleton (Bruschlinsky.H1 W.carrier) := ⟨fun a b => by
    obtain ⟨u, rfl⟩ := Bruschlinsky.cls_surjective a
    obtain ⟨v, rfl⟩ := Bruschlinsky.cls_surjective b
    exact Bruschlinsky.cls_eq_cls_iff.2 (Bruschlinsky.isNull_of_contractibleSpace _)⟩
  exact ⟨inferInstance, fun c => genus_eq_zero_of_subsingleton W c⟩

end Surfaces

/-- On a space with contractible parts every map to the circle has a logarithm. -/
theorem HasContractibleParts.subsingleton_H1 {S : Type} [TopologicalSpace S]
    (h : HasContractibleParts S) : Subsingleton (Bruschlinsky.H1 S) := by
  obtain ⟨J, _, _, ℓ, hℓ, hfib⟩ := h
  have hnull : ∀ u : C(S, Circle), Bruschlinsky.IsNull u := fun u => by
    choose F hF using fun j => by
      have := hfib j
      exact Bruschlinsky.isNull_of_contractibleSpace
        (u.comp ⟨(Subtype.val : ℓ ⁻¹' {j} → S), continuous_subtype_val⟩)
    exact ⟨ContinuousMap.liftCover (fun j => ℓ ⁻¹' {j}) F
      (by
        rintro i j x (hi : ℓ x = i) (hj : ℓ x = j)
        subst hi hj
        rfl)
      fun x => ⟨ℓ x, ((isOpen_discrete _).preimage hℓ).mem_nhds rfl⟩,
      fun x => (hF (ℓ x) ⟨x, rfl⟩).trans (by rw [← ContinuousMap.liftCover_coe])⟩
  refine ⟨fun a b => ?_⟩
  obtain ⟨u, rfl⟩ := Bruschlinsky.cls_surjective a
  obtain ⟨v, rfl⟩ := Bruschlinsky.cls_surjective b
  exact Bruschlinsky.cls_eq_cls_iff.2 (hnull _)

end BordismPresentation.Signature
