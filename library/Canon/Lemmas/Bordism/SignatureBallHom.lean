/-
Surfaces with a ball as their bounding 3-manifold: discs closed up to spheres.
-/
import Canon.Bordism.Signature
import Canon.Lemmas.Bordism.CapDecomposition
import Canon.Lemmas.Bordism.GenusZero
import Canon.Lemmas.Bordism.GluingCongr
import Canon.Lemmas.Bordism.PlanarDisc
import Canon.Lemmas.Bordism.SignatureBall
import Canon.Lemmas.Bordism.SignatureClosed
import Canon.Lemmas.Knot.SumPrinciple.HalfSphere

/-!
# Discs closed up to spheres which bound balls

A surface whose boundary is one circle and which is homeomorphic to the closed disc is
equivalent to the disc, and the disc closed up by a disc is a sphere, which bounds a ball.  So
the disc, seen from the empty 1-manifold to the circle bounded by any disc, is a 1-morphism of
the componentwise-signature bordism bicategory with a ball as its bounding 3-manifold.

## Main results

* `BordismB.genus_eq_zero_of_subsingleton`: a surface on which all maps to the circle have
  logarithms has genus zero.
* `BordismB.equiv_disc_of_homeomorph_closedBall`: a bordism from the empty manifold to the
  circle which is homeomorphic to the closed disc is equivalent to the disc.
* `BordismB.exists_ballHom`: a disc and a disc closed up, with a ball.
* `BordismB.exists_pantsBallHom`: a pair of pants closed up by three discs, with a ball.
* `BordismB.exists_cylinderBallHom`: a cylinder closed up by two discs, with a ball.
* `BordismB.equiv_sphere_of_disc`: a disc is closed up to a sphere, whatever it bounds.
-/

open scoped Manifold ContDiff
open Set Function Module

noncomputable section

namespace BordismB

open ClosedOrientedManifold (empty)

/-- A surface on which every map to the circle has a logarithm has genus zero. -/
theorem genus_eq_zero_of_subsingleton {M N : ClosedOrientedManifold 1} (W : BordismB M N)
    [Subsingleton (Bruschlinsky.H1 W.carrier)] (c : ConnectedComponents W.carrier) :
    genus W c = 0 := by
  rw [genus, finrank_zero_of_subsingleton]

/-- A bordism from the empty manifold to the circle whose manifold is homeomorphic to the closed
disc is equivalent to the disc. -/
theorem equiv_disc_of_homeomorph_closedBall (W : BordismB (empty 1) circle)
    (e : W.carrier ≃ₜ Metric.closedBall (0 : ℂ) 1) : W.Equiv disc := by
  have := Metric.contractibleSpace_closedBall (x := (0 : ℂ)) zero_le_one
  have : ContractibleSpace W.carrier := e.contractibleSpace
  have : Subsingleton (Bruschlinsky.H1 W.carrier) := ⟨fun a b => by
    obtain ⟨u, rfl⟩ := Bruschlinsky.cls_surjective a
    obtain ⟨v, rfl⟩ := Bruschlinsky.cls_surjective b
    rw [Bruschlinsky.cls_eq_cls_iff]
    exact Bruschlinsky.isNull_of_contractibleSpace _⟩
  exact equiv_disc_of_genus_eq_zero W fun c => genus_eq_zero_of_subsingleton W c

/-- The sphere is connected. -/
theorem connectedSpace_roundSphere : ConnectedSpace (sphere 1).carrier := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    have h1 : (1 : ℕ) < Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
      rw [finrank_euclideanSpace_fin]
      norm_num
    exact_mod_cast Module.lt_rank_of_lt_finrank h1
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere hrank 0 zero_le_one)
  exact inferInstanceAs (ConnectedSpace
    (Manifold.OverHalfSpace 2 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)))

/-- The genus of the sphere is zero. -/
theorem genus_sphere_one (c : ConnectedComponents (sphere 1).carrier) : genus (sphere 1) c = 0 := by
  have := Knot.subsingleton_H1_unitSphere
  have : Subsingleton (Bruschlinsky.H1 (sphere 1).carrier) :=
    (Bruschlinsky.pullbackEquiv ((Manifold.OverHalfSpace.diffeomorph 2
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
          ∞).toHomeomorph.symm)).symm.injective.subsingleton
  exact genus_eq_zero_of_subsingleton _ c

/-- The sphere is a gluing of any two discs, the second one reversed. -/
theorem exists_isGluing_sphere {W F : BordismB (empty 1) circle} (hW : W.Equiv disc)
    (hF : F.Equiv disc) :
    ∃ (j₁ : W.carrier → (sphere 1).carrier) (j₂ : F.reverse.carrier → (sphere 1).carrier),
      IsGluing W F.reverse (sphere 1) j₁ j₂ := by
  have := connectedSpace_roundSphere
  obtain ⟨W₀, j₁, j₂, hc, hg, h⟩ := exists_isGluing_cap (sphere 1)
  have hW₀ : W₀.Equiv disc := equiv_disc_of_genus_eq_zero W₀ fun c => by
    rw [hg c (ConnectedComponents.mk (Classical.arbitrary _)), genus_sphere_one]
  exact h.congr (hW₀.trans hW.symm) (W₂' := F.reverse) hF.symm.reverse (Equiv.refl _)

/-- **A disc with a ball.**  For a disc `W` and a circle `A` bounded by a disc, there is a
1-morphism from any object without points to `A` whose surface is `W` and whose bounding
3-manifold is homeomorphic to the closed unit ball: the closed-up surface is a sphere. -/
theorem exists_ballHom (U A : CSig.Obj) (hU : U.manifold = empty 1) (hA : A.manifold = circle)
    (eA : A.bounding.carrier ≃ₜ Metric.closedBall (0 : ℂ) 1) {W : BordismB (empty 1) circle}
    (hW : W.Equiv disc) :
    ∃ f : CSig.Hom U A, HEq f.bordism W ∧
      Nonempty (f.bounding.carrier ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨M, F₀, hF₀⟩ := U
  obtain ⟨N, F, hF⟩ := A
  obtain rfl : M = empty 1 := hU
  obtain rfl : N = circle := hA
  have hcirc : IsEmpty F₀.carrier :=
    CSig.Obj.isEmpty_bounding (⟨empty 1, F₀, hF₀⟩ : CSig.Obj)
  obtain ⟨j₁, j₂, h⟩ := exists_isGluing_sphere hW (equiv_disc_of_homeomorph_closedBall F eA)
  obtain ⟨V, hV⟩ := SignatureBall.exists_twoBordism_sphere
  have h₀ : IsGluing F₀ W W (fun w => isEmptyElim w) id :=
    IsGluing.mk (continuous_of_const fun w => isEmptyElim w) continuous_id
      (fun w => isEmptyElim w) injective_id (by simp)
      (fun w => isEmptyElim w) (fun w => isEmptyElim w) (fun w => isEmptyElim w)
      (fun w _ => (Diffeomorph.refl _ _ _).isLocalDiffeomorph w)
      (fun w _ => W.orientation.preservesAt_id w) (fun y => isEmptyElim y)
      ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩ ⟨1, one_pos, fun _ _ => rfl⟩
  have := connectedSpace_roundSphere
  have : ConnectedSpace V.carrier := by
    obtain ⟨e⟩ := hV
    have := (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).contractibleSpace ⟨0, by simp⟩
    have : ContractibleSpace V.carrier := e.contractibleSpace
    infer_instance
  exact ⟨{ bordism := W
           closed := sphere 1
           inclIn := j₁ ∘ fun w => isEmptyElim w
           inclBordism := j₁
           inclOut := j₂
           isClosedUp := ⟨W, fun w => isEmptyElim w, id, j₁, h₀, h, rfl, rfl⟩
           bounding := V
           componentwise := ⟨fun w => ⟨Classical.arbitrary _, by
               rw [PreconnectedSpace.connectedComponent_eq_univ]
               exact mem_univ _⟩, fun x y _ => by
               rw [PreconnectedSpace.connectedComponent_eq_univ]
               exact mem_univ _⟩ }, HEq.rfl, hV⟩

/-- A space which is made of two disjoint contractible pieces has only maps to the circle with
logarithms. -/
theorem subsingleton_H1_of_isCompl {X A B : Type} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace A] [CompactSpace A] [ContractibleSpace A]
    [TopologicalSpace B] [CompactSpace B] [ContractibleSpace B] {i : A → X} {j : B → X}
    (hi : Continuous i) (hj : Continuous j) (hi' : Injective i) (hj' : Injective j)
    (hc : IsCompl (range i) (range j)) : Subsingleton (Bruschlinsky.H1 X) := by
  have hbij : Bijective (Sum.elim i j) := by
    refine ⟨hi'.sumElim hj' fun a b h => ?_, fun x => ?_⟩
    · exact hc.disjoint.le_bot ⟨mem_range_self a, h ▸ mem_range_self b⟩
    · have hx : x ∈ range i ∪ range j := by
        have h : range i ∪ range j = univ := hc.codisjoint.eq_top
        rw [h]
        exact mem_univ x
      rcases hx with ⟨a, rfl⟩ | ⟨b, rfl⟩
      exacts [⟨Sum.inl a, rfl⟩, ⟨Sum.inr b, rfl⟩]
  let e : A ⊕ B ≃ₜ X := (hi.sumElim hj).homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij)
  have hnull : ∀ u : C(A ⊕ B, Circle), Bruschlinsky.IsNull u := fun u => by
    obtain ⟨F, hF⟩ :=
      Bruschlinsky.isNull_of_contractibleSpace (u.comp ⟨Sum.inl, continuous_inl⟩)
    obtain ⟨G, hG⟩ :=
      Bruschlinsky.isNull_of_contractibleSpace (u.comp ⟨Sum.inr, continuous_inr⟩)
    exact ⟨⟨Sum.elim F G, F.continuous.sumElim G.continuous⟩, fun x => by
      rcases x with a | b
      exacts [hF a, hG b]⟩
  have : Subsingleton (Bruschlinsky.H1 (A ⊕ B)) := ⟨fun a b => by
    obtain ⟨u, rfl⟩ := Bruschlinsky.cls_surjective a
    obtain ⟨v, rfl⟩ := Bruschlinsky.cls_surjective b
    exact Bruschlinsky.cls_eq_cls_iff.2 (hnull _)⟩
  exact (Bruschlinsky.pullbackEquiv e).injective.subsingleton

/-- Every component of the bounding surface of an object contains exactly one component of its
1-manifold. -/
theorem bijective_compOut_bounding (A : CSig.Obj) : Bijective A.bounding.compOut := by
  refine ⟨fun c c' h => ?_, fun w => ?_⟩
  · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c'
    simp only [compOut_mk, ConnectedComponents.coe_eq_coe] at h
    exact (ConnectedComponents.coe_eq_coe'.2 (A.componentwise.2 x y
        (h ▸ mem_connectedComponent))).symm
  · obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe w
    obtain ⟨x, hx⟩ := A.componentwise.1 z
    exact ⟨ConnectedComponents.mk x, ConnectedComponents.coe_eq_coe'.2 hx⟩

/-- **A pair of pants with a ball.**  Let the object `D` be two circles bounded by a surface
made of two disjoint discs and `A` a circle bounded by a disc.  A connected surface `W` of genus
zero from the two circles to the circle is the surface of a 1-morphism from `D` to `A` whose
bounding 3-manifold is homeomorphic to the closed unit ball: the closed-up surface is a sphere. -/
theorem exists_pantsBallHom (D A : CSig.Obj) (hD : D.manifold = circle.sum circle)
    (hA : A.manifold = circle) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (eX : X ≃ₜ Metric.closedBall (0 : ℂ) 1) (eY : Y ≃ₜ Metric.closedBall (0 : ℂ) 1)
    {s₁ : X → D.bounding.carrier} {s₂ : Y → D.bounding.carrier}
    (h₁ : Continuous s₁) (h₂ : Continuous s₂) (h₁' : Injective s₁) (h₂' : Injective s₂)
    (hc : IsCompl (range s₁) (range s₂))
    (eA : A.bounding.carrier ≃ₜ Metric.closedBall (0 : ℂ) 1)
    {W : BordismB (circle.sum circle) circle} [ConnectedSpace W.carrier]
    (hW : ∀ c, genus W c = 0) :
    ∃ f : CSig.Hom D A, HEq f.bordism W ∧
      Nonempty (f.bounding.carrier ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨M, F₀, hF₀⟩ := D
  obtain ⟨N, F, hF⟩ := A
  obtain rfl : M = circle.sum circle := hD
  obtain rfl : N = circle := hA
  have := Metric.contractibleSpace_closedBall (x := (0 : ℂ)) zero_le_one
  have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have : ContractibleSpace X := eX.contractibleSpace
  have : ContractibleSpace Y := eY.contractibleSpace
  have : CompactSpace X := eX.symm.compactSpace
  have : CompactSpace Y := eY.symm.compactSpace
  have := subsingleton_H1_of_isCompl h₁ h₂ h₁' h₂' hc
  have hbij : Bijective F₀.compOut :=
    bijective_compOut_bounding (⟨circle.sum circle, F₀, hF₀⟩ : CSig.Obj)
  -- the discs and the pair of pants make a disc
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
  have hne : Nonempty (glue F₀ W).carrier := ⟨glueInr F₀ W (Classical.arbitrary W.carrier)⟩
  have hconn : ConnectedSpace (glue F₀ W).carrier :=
    { toPreconnectedSpace := ⟨isPreconnected_of_forall_pair fun x _ y _ =>
        ⟨connectedComponent x, subset_univ _, mem_connectedComponent,
          ConnectedComponents.coe_eq_coe'.1 (Subsingleton.elim _ _),
          isPreconnected_connectedComponent⟩⟩
      toNonempty := hne }
  have hg : ∀ c, genus (glue F₀ W) c = 0 := fun c => by
    obtain ⟨w, rfl⟩ := hsurj c
    rw [genus_eq_of_bijective_left F₀.compOut hG.compMap (genus F₀) (genus W)
      (genus (glue F₀ W)) hbij (hG.compMap_inr_injective hbij)
      (genus_eq_zero_of_subsingleton F₀) (genus_glue hG (hasGenus _) (hasGenus _)) w]
    exact hW w
  -- closed by the third disc they make a sphere, which bounds a ball
  obtain ⟨c, iOut, h⟩ := exists_isGluing_sphere (equiv_disc_of_genus_eq_zero (glue F₀ W) hg)
    (equiv_disc_of_homeomorph_closedBall F eA)
  obtain ⟨V, hV⟩ := SignatureBall.exists_twoBordism_sphere
  have := connectedSpace_roundSphere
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

/-- **A cylinder with a ball.**  Between any two circles bounded by discs there is a 1-morphism
whose surface is the cylinder and whose bounding 3-manifold is homeomorphic to the closed unit
ball: the closed-up surface is a sphere. -/
theorem exists_cylinderBallHom (A A' : CSig.Obj) (hA : A.manifold = circle)
    (hA' : A'.manifold = circle) (eA : A.bounding.carrier ≃ₜ Metric.closedBall (0 : ℂ) 1)
    (eA' : A'.bounding.carrier ≃ₜ Metric.closedBall (0 : ℂ) 1) :
    ∃ f : CSig.Hom A A', HEq f.bordism (cylinder circle) ∧
      Nonempty (f.bounding.carrier ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨M, F₀, hF₀⟩ := A
  obtain ⟨N, F, hF⟩ := A'
  obtain rfl : M = circle := hA
  obtain rfl : N = circle := hA'
  have hG := isGluing_glue F₀ (cylinder circle)
  obtain ⟨c, iOut, h⟩ := exists_isGluing_sphere
    (hG.equiv_of_cylinder_right.trans (equiv_disc_of_homeomorph_closedBall F₀ eA))
    (equiv_disc_of_homeomorph_closedBall F eA')
  obtain ⟨V, hV⟩ := SignatureBall.exists_twoBordism_sphere
  have := connectedSpace_roundSphere
  have : ConnectedSpace V.carrier := by
    obtain ⟨e⟩ := hV
    have := (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).contractibleSpace ⟨0, by simp⟩
    have : ContractibleSpace V.carrier := e.contractibleSpace
    infer_instance
  exact ⟨{ bordism := cylinder circle
           closed := sphere 1
           inclIn := c ∘ glueInl F₀ (cylinder circle)
           inclBordism := c ∘ glueInr F₀ (cylinder circle)
           inclOut := iOut
           isClosedUp := ⟨glue F₀ (cylinder circle), _, _, c, hG, h, rfl, rfl⟩
           bounding := V
           componentwise := ⟨fun w => ⟨Classical.arbitrary _, by
               rw [PreconnectedSpace.connectedComponent_eq_univ]
               exact mem_univ _⟩, fun x y _ => by
               rw [PreconnectedSpace.connectedComponent_eq_univ]
               exact mem_univ _⟩ }, HEq.rfl, hV⟩

/-- **A disc is closed up to a sphere.**  If the surface of a 1-morphism from an object without
points to a circle bounded by a disc is a disc, its closed-up surface is equivalent to the
sphere, whatever bounding 3-manifold is chosen. -/
theorem equiv_sphere_of_disc {U A : CSig.Obj} (f : CSig.Hom U A) (hU : U.manifold = empty 1)
    (hA : A.manifold = circle) (eA : A.bounding.carrier ≃ₜ Metric.closedBall (0 : ℂ) 1)
    {W : BordismB (empty 1) circle} (hf : HEq f.bordism W) (hW : W.Equiv disc) :
    f.closed.Equiv (sphere 1) := by
  obtain ⟨M, F₀, hF₀⟩ := U
  obtain ⟨N, F, hF⟩ := A
  obtain rfl : M = empty 1 := hU
  obtain rfl : N = circle := hA
  cases eq_of_heq hf
  obtain ⟨G, a₁, a₂, c, h₁, h₂, -, -⟩ := f.isClosedUp
  have : IsEmpty F₀.carrier := CSig.Obj.isEmpty_bounding (⟨empty 1, F₀, hF₀⟩ : CSig.Obj)
  have hG : G.Equiv f.bordism := h₁.equiv
    (IsGluing.mk (continuous_of_const fun w => isEmptyElim w) continuous_id
      (fun w => isEmptyElim w) injective_id (by simp)
      (fun w => isEmptyElim w) (fun w => isEmptyElim w) (fun w => isEmptyElim w)
      (fun w _ => (Diffeomorph.refl _ _ _).isLocalDiffeomorph w)
      (fun w _ => f.bordism.orientation.preservesAt_id w) (fun y => isEmptyElim y)
      ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩ ⟨1, one_pos, fun _ _ => rfl⟩ :
      IsGluing F₀ f.bordism f.bordism (fun w => isEmptyElim w) id)
  obtain ⟨j₁, j₂, hs⟩ := exists_isGluing_sphere (hG.trans hW)
    (equiv_disc_of_homeomorph_closedBall F eA)
  exact h₂.equiv hs

end BordismB
