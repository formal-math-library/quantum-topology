/-
Tests for cabled link homology.
-/
import Canon.AlgebraicTopology.EulerCharacteristic.Sanity
import Canon.Lasagna.CabledHomology
import Canon.Lasagna.KhovanovTheory.Sanity
import Canon.Lemmas.FloerLinks.CabledHomology.ColouringBraids
import Canon.Lemmas.KhovanovStudies.EvenTheory.Cabled
import Canon.Lemmas.KhovanovStudies.SurvivingClass.Parallels
import Canon.Lemmas.Lasagna.CabledHomology.Homogeneous
import Canon.Lemmas.Lasagna.CapDiagram
import Canon.Lemmas.Lasagna.ConstantTheory
import Canon.Lemmas.Lasagna.DottedAnnulus
import Canon.Lemmas.Lasagna.CableBraid.Reduction.SymmetricAction
import Canon.Lemmas.Lasagna.EmptyBraid
import Canon.Lemmas.Lasagna.NonposTheory
import Canon.Lemmas.Lasagna.EmptyFilling
import Canon.Lemmas.Lasagna.ShiftedTheory
import Canon.Lemmas.Lasagna.TwoHandle.KhR.CapValue
import Canon.Lemmas.Lasagna.TwoHandle.Neck.CapDegree
import Canon.Lemmas.FurtherNotions.Lasagna.PhaseBraid
import Canon.Models.FurtherNotions.Lasagna.CabledColourings
import Canon.Models.StraightBraid

/-!
# Tests for cabled link homology

* A dotted cap has the bidegree of the empty surface just for a label of bidegree `(0, N - 1)`.
* In the rank-one theory the dots are exactly the classes with coefficient `1`, since caps exist.
  So they are in the theory with rank one in every bidegree, for every `N`: for `N = 2` the dot
  has bidegree `(0, 1)`, and a sphere with it has the value of the empty surface.
* Where the unit spans the homology of the empty link, as it does in the rank-one theory, to be
  a dot is the same for the caps on any sphere isotopic to the round one: the choice is harmless.
* In the rank-one theory the braids of every cable act through the symmetric groups, each
  permutation necessarily as the identity; braid cobordisms with the same permutations always act
  in the same way.  The action is unique, and it exists if and only if the pure braids act
  trivially.  In the theory of colourings of components the braids move classes as their
  permutations move colours: the exchange of two parallels moves a class.
* In the theory of phases a pure braid moves a class, so there is no such action.
* In the cabled homology a class equals its image under braids and dotted annuli, and annuli with
  fewer dots give zero; the classes of the cables span, and a map is determined by its values on
  them.  In a theory with classes of negative degree the undotted annulus along the great circle
  is zero, though it is not in the span of the relators of braids and of annuli with all dots.
* For the rank-one theory the coefficient descends, so the cabled homology of every class is not
  zero, and it lies in bidegree `0`.
* For a link without components it is the homology of the empty link in the same bidegrees, for
  `gl₂` Khovanov–Rozansky homology one line in bidegree `(0, 0)`.
* A class of bidegree `d` has the bidegree `d + (0, (1 - N)(|k⁺| + |k⁻|))`; with this shift the
  braids and annuli keep the bidegree, so every class is uniquely a sum of homogeneous ones and
  one that is not zero has no other bidegree.
* In the product theory the classes of negative quantum degree of the cable without copies along
  the great circle die in the cabled homology.
* At `N = 2` maps that negate the undotted annuli and move classes by these alone give the same
  quotient as the relators of fewer dots: linear algebra, whatever the maps are.
* For `N = 3` the annuli without dots, two below `N - 1`, kill the great circle with one pair.
* In the theory of colourings the cabled homology is computed for every link and class: it consists
  of Laurent polynomials.
-/

noncomputable section

namespace Lasagna

attribute [local instance] optionOrder

open scoped Manifold ContDiff DirectSum Finset
open Metric

universe v w

variable {R : Type w} [CommRing R] {N : ℕ} {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {A : Theory.{v} R N} {T : Knot.Tube L} {α : Fin m → ℤ}

/-- The diagram without balls and without surface, its balls indexed by `Empty`. -/
theorem exists_emptyDiagram :
    ∃ Z : Diagram (fun e : Empty => (e.elim : SphereLink)) emptySphereLink,
      Z.surface.carrier = ∅ :=
  ⟨{  ball := fun e => e.elim
      surface := Surface.empty
      disjoint' := fun e => e.elim
      inter_image' := fun e => e.elim
      crosses' := fun e => e.elim
      image_subset' := fun e => e.elim
      carrier_subset' := Set.empty_subset _
      crosses_standard' := ⟨by simp [Surface.empty], fun v hv => hv.elim,
        by simp [OrientedFramedLink.empty]⟩
      boundary_eq' := by simp [Surface.empty] }, rfl⟩

/-- A cap has a ball whose centre is off the surface, and its surface has points. -/
theorem isCap_values : ∀ E : Diagram (fun _ : Unit => roundUnknot) emptySphereLink, E.IsCap →
    (E.ball ()).toFun 0 ∉ E.surface.carrier ∧ ∀ x ∈ E.surface.carrier, ‖x‖ = 1 / 2 ∧ x 3 = 0 := by
  intro E hE
  refine ⟨fun h => (hE.2.subset h).2 ⟨0, mem_ball_self one_pos, rfl⟩, fun x hx => (hE.2.subset hx).1⟩

/-- **Example.**  A cap through the pole `(0, 0, 1/2, 0)` exists. -/
theorem exists_isCap_pole :
    ∃ E : Diagram (fun _ : Unit => roundUnknot) emptySphereLink,
      E.IsCap ∧ EuclideanSpace.single 2 (1 / 2) ∈ E.surface.carrier :=
  CapDiagram.exists_cap

/-- **Example.**  For every `N` there is a cap, a disc, whose value has the bidegree `0` of the
empty surface exactly when its label has bidegree `(0, N - 1)`: `(0, 1)` for `N = 2`. -/
theorem exists_isCap_degree : ∀ N : ℕ,
    ∃ E : Diagram (fun _ : Unit => roundUnknot) emptySphereLink, E.IsCap ∧
      ∀ q : ℤ × ℤ, (E.surface.degree N fun _ : Unit => q) = 0 ↔ q = (0, (N : ℤ) - 1) := by
  intro N
  obtain ⟨E, hball, hsurf⟩ :=
    CapDiagram.exists_diagram CapDiagram.capSurface rfl rfl CapDiagram.crosses
  have hr : E.surface.carrier = Set.range CapDiagram.capDisc := by rw [hsurf]; rfl
  refine ⟨E, ⟨?_, ?_⟩, fun q => ?_⟩
  · rw [hball]
    exact CapDiagram.ballMap_image_inter
  · rw [hball, hr]
    exact CapDiagram.range_capDisc
  have := CapDiagram.contractibleSpace_range_capDisc
  have h : AlgebraicTopology.eulerCharacteristic E.surface.carrier = 1 := by
    rw [hr]
    exact AlgebraicTopology.EulerCharacteristicSanity.eulerCharacteristic_contractible _
  simp [Surface.degree, h, Prod.ext_iff]
  omega

/-- **Example.**  In the rank-one theory the dots are the classes with coefficient `1`. -/
theorem isDot_constantTheory_iff :
    ∀ x : (ConstantTheory.constantTheory ℚ).space roundUnknot (0, ((1 : ℕ) : ℤ) - 1),
      (ConstantTheory.constantTheory ℚ).IsDot x ↔ ConstantTheory.coefficient ℚ _ x = 1 := by
  intro x
  constructor
  · intro h
    obtain ⟨E, hE, -⟩ := CapDiagram.exists_cap
    obtain ⟨Z, hZ⟩ := exists_emptyDiagram
    have h' := congrArg (ConstantTheory.totalCoefficient ℚ) (h E hE Z hZ)
    erw [ConstantTheory.totalCoefficient_of, ConstantTheory.totalCoefficient_of] at h'
    refine ((ConstantTheory.coefficient_scalar_prod (ConstantTheory.degree_one E.surface
      fun _ => ((0 : ℤ), ((1 : ℕ) : ℤ) - 1)) fun _ : Unit => x).trans ?_).symm.trans (h'.trans ?_)
    · simp
    · exact (ConstantTheory.coefficient_scalar_prod (ConstantTheory.degree_one Z.surface
        fun e : Empty => e.elim) fun e : Empty => e.elim).trans (by simp)
  · intro hx E _ Z _
    refine (ConstantTheory.of_scalar_prod (ConstantTheory.degree_one E.surface _)
      fun _ : Unit => x).trans (Eq.trans ?_
        (ConstantTheory.of_scalar_prod (ConstantTheory.degree_one Z.surface _)
          fun e : Empty => e.elim).symm)
    simp only [Fintype.univ_ofSubsingleton, Finset.prod_singleton, Finset.univ_eq_empty, Finset.prod_empty]
    exact congrArg _ (congrArg _ hx)

/-- The unit is a dot. -/
theorem exists_isDot :
    ∃ x : (ConstantTheory.constantTheory ℚ).space roundUnknot (0, ((1 : ℕ) : ℤ) - 1),
      (ConstantTheory.constantTheory ℚ).IsDot x :=
  ⟨ConstantTheory.scalar ℚ _ 1,
    (isDot_constantTheory_iff _).2 (ConstantTheory.coefficient_scalar ℚ 1)⟩

/-- **Non-example.**  The zero class is not a dot. -/
theorem not_isDot_zero :
    ¬ (ConstantTheory.constantTheory ℚ).IsDot
      (0 : (ConstantTheory.constantTheory ℚ).space roundUnknot (0, ((1 : ℕ) : ℤ) - 1)) := fun h =>
  zero_ne_one ((map_zero (ConstantTheory.coefficient ℚ _)).symm.trans
    ((isDot_constantTheory_iff _).1 h))

/-- **Example.**  For every `N`, in the theory with rank one in every bidegree the dot is the
unit in bidegree `(0, N - 1)`: every cap lowers the quantum degree by `N - 1`. -/
theorem isDot_shiftedTheory_iff : ∀ (N : ℕ)
    (x : (ShiftedTheory.shiftedTheory ℚ N).space roundUnknot (0, (N : ℤ) - 1)),
    (ShiftedTheory.shiftedTheory ℚ N).IsDot x ↔ (show ℚ from x) = 1 := by
  intro N x
  obtain ⟨Z, hZ⟩ := exists_emptyDiagram
  have hone : ShiftedTheory.AtMostOneOdd (fun _ : Unit => ((0 : ℤ), (N : ℤ) - 1)) :=
    fun _ _ _ _ => Subsingleton.elim _ _
  have hnone : ShiftedTheory.AtMostOneOdd (fun e : Empty => (e.elim : ℤ × ℤ)) :=
    fun e => e.elim
  have hval : ∀ E : Diagram (fun _ : Unit => roundUnknot) emptySphereLink,
      (show ℚ from (ShiftedTheory.shiftedTheory ℚ N).evaluate E
        (fun _ => (0, (N : ℤ) - 1)) fun _ => x) = (show ℚ from x) := fun E =>
    (ShiftedTheory.oddFreeProduct_apply _ _ _).trans ((if_pos hone).trans (Fintype.prod_unique _))
  have hempty : ∀ Z : Diagram (fun e : Empty => (e.elim : SphereLink)) emptySphereLink,
      (show ℚ from (ShiftedTheory.shiftedTheory ℚ N).evaluate Z (fun e => e.elim)
        fun e => e.elim) = 1 := fun Z =>
    (ShiftedTheory.oddFreeProduct_apply _ _ _).trans ((if_pos hnone).trans Finset.prod_empty)
  constructor
  · intro h
    obtain ⟨E, hE, -⟩ := CapDiagram.exists_cap
    exact (hval E).symm.trans (((ShiftedTheory.eq_of_of_eq ℚ (h E hE Z hZ)).1).trans (hempty Z))
  · intro hx E hE Z' hZ'
    have := Set.isEmpty_coe_sort.2 hZ'
    have he : AlgebraicTopology.eulerCharacteristic Z'.surface.carrier = 0 :=
      (AlgebraicTopology.EulerCharacteristicSanity.eulerCharacteristic_homeomorph_invariant
        (Homeomorph.empty : Z'.surface.carrier ≃ₜ Empty)).trans
        AlgebraicTopology.EulerCharacteristicSanity.eulerCharacteristic_empty
    have hd : (E.surface.degree N fun _ : Unit => ((0 : ℤ), (N : ℤ) - 1)) =
        Z'.surface.degree N fun e : Empty => (e.elim : ℤ × ℤ) := by
      simp [Surface.degree, hE.eulerCharacteristic_eq_one, he]
    refine Eq.trans (congrArg (DirectSum.of (fun _ : ℤ × ℤ => ℚ) _) ((hval E).trans (hx.trans
      (hempty Z').symm))) ?_
    rw [hd]
    rfl

/-- **The choice of the cap is harmless.**  Where the unit spans the homology of the empty link,
let `F` be an orientation preserving diffeomorphism of the closed ball, linear on its boundary.
Then `x` is a dot if and only if every cap on the image of the round 2-sphere under `F`, for
instance on the equator of any hyperplane, evaluates `x` like the empty surface. -/
theorem isDot_iff_image_cap (hA : A.UnitSpans)
    (F : EuclideanSpace ℝ (Fin 4) ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ EuclideanSpace ℝ (Fin 4))
    (hF : F '' closedBall 0 1 = closedBall 0 1)
    (ho : (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) F)
    (U : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (hU : 0 < LinearMap.det (U.toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)))
    (hFU : ∀ p ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, F p = U p)
    (x : A.space roundUnknot (0, (N : ℤ) - 1)) :
    A.IsDot x ↔ ∀ D : Diagram (fun _ : Unit => roundUnknot) emptySphereLink,
      (D.ball ()).toFun '' closedBall 0 1 ∩ F '' {y | ‖y‖ = 1 / 2 ∧ y 3 = 0} =
        (D.ball ()).toFun '' flatDisc →
      D.surface.carrier =
        F '' {y | ‖y‖ = 1 / 2 ∧ y 3 = 0} \ (D.ball ()).toFun '' ball 0 1 →
      DirectSum.of (fun p => A.space emptySphereLink p)
          (D.surface.degree N fun _ => (0, (N : ℤ) - 1))
          (A.evaluate D (fun _ => (0, (N : ℤ) - 1)) fun _ => x) = A.unitClass := by
  let G := F.symm
  have hGF : ∀ S : Set (EuclideanSpace ℝ (Fin 4)), G '' (F '' S) = S := fun S => by
    rw [← Set.image_comp]; simp [G]
  have hG : G '' closedBall 0 1 = closedBall 0 1 := by
    conv_lhs => rw [← hF]
    exact hGF _
  have hGo : (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) G :=
    ho.diffeomorph_symm
  constructor
  · intro hx D hi hc
    obtain ⟨E, hEb, hEc, hEf, hEn⟩ := D.exists_image_emptyOutput G hG hGo
    have hGU : ∀ p ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, G p = U.symm p := fun p hp => by
      refine F.injective ((F.apply_symm_apply p).trans ?_)
      show p = F (U.symm p)
      rw [hFU _ (by rwa [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map,
        ← mem_sphere_zero_iff_norm])]
      exact (U.apply_symm_apply p).symm
    have hU' : 0 < LinearMap.det (U.symm.toLinearEquiv :
        EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) := by
      rw [show (U.symm.toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) =
        (U.toLinearEquiv.symm : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) from rfl,
        LinearEquiv.det_coe_symm, inv_pos]
      exact hU
    have hE : E.IsCap := by
      refine ⟨?_, ?_⟩
      · rw [hEb, Set.image_comp, Set.image_comp, ← hi, Set.image_inter (f := ⇑G) G.injective, hGF]
      · rw [hEb, Set.image_comp, hEc, hc, Set.image_sdiff (f := ⇑G) G.injective, hGF]
    rw [← A.of_evaluate_image hA.span Diagram.noBalls Diagram.noBalls_carrier D E hG hGo U.symm
      hU' hGU (fun i p _ => congrFun (hEb i) p) hEc.symm hEf hEn _ _]
    exact hx E hE Diagram.noBalls Diagram.noBalls_carrier
  · intro h
    obtain ⟨E, hE, -⟩ := CapDiagram.exists_cap
    obtain ⟨D, hDb, hDc, hDf, hDn⟩ := E.exists_image_emptyOutput F hF ho
    refine Theory.isDot_of_evaluate hA hE ?_
    rw [← A.of_evaluate_image hA.span Diagram.noBalls Diagram.noBalls_carrier E D hF ho U hU hFU
      (fun i p _ => congrFun (hDb i) p) hDc.symm hDf hDn _ _]
    refine h D ?_ ?_
    · rw [hDb, Set.image_comp, Set.image_comp, ← hE.1, Set.image_inter (f := ⇑F) F.injective]
      rfl
    · rw [hDb, Set.image_comp, hDc, hE.2, Set.image_sdiff (f := ⇑F) F.injective]
      rfl

/-- **The equator of any hyperplane.**  A rotation may take the place of `F`: to be a dot is the
same for the caps on the sphere `U {‖y‖ = 1 / 2, y 3 = 0}`. -/
theorem isDot_iff_rotated_cap (hA : A.UnitSpans)
    (U : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (hU : 0 < LinearMap.det (U.toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)))
    (x : A.space roundUnknot (0, (N : ℤ) - 1)) :
    A.IsDot x ↔ ∀ D : Diagram (fun _ : Unit => roundUnknot) emptySphereLink,
      (D.ball ()).toFun '' closedBall 0 1 ∩ U '' {y | ‖y‖ = 1 / 2 ∧ y 3 = 0} =
        (D.ball ()).toFun '' flatDisc →
      D.surface.carrier =
        U '' {y | ‖y‖ = 1 / 2 ∧ y 3 = 0} \ (D.ball ()).toFun '' ball 0 1 →
      DirectSum.of (fun p => A.space emptySphereLink p)
          (D.surface.degree N fun _ => (0, (N : ℤ) - 1))
          (A.evaluate D (fun _ => (0, (N : ℤ) - 1)) fun _ => x) = A.unitClass :=
  isDot_iff_image_cap hA U.toContinuousLinearEquiv.toDiffeomorph
    (by show U '' _ = _; rw [U.image_closedBall, map_zero])
    ((Manifold.Orientation.euclidean_preserves_continuousLinearEquiv_iff _).2 hU) U hU
    (fun _ _ => rfl) x

/-- In the rank-one theory the unit spans, so the dots do not depend on the cap. -/
theorem unitSpans_constantTheory : (ConstantTheory.constantTheory ℚ).UnitSpans := by
  intro p y
  have hu : (ConstantTheory.constantTheory ℚ).unitClass =
      DirectSum.of (ConstantTheory.Line ℚ) 0 (ConstantTheory.scalar ℚ 0 1) :=
    (ConstantTheory.of_scalar_prod (ConstantTheory.degree_one Diagram.noBalls.surface _)
      fun e : Empty => e.elim).trans (by simp)
  have key : ∀ z : ConstantTheory.Line ℚ p, DirectSum.of (ConstantTheory.Line ℚ) p z =
      ConstantTheory.coefficient ℚ p z •
        DirectSum.of (ConstantTheory.Line ℚ) 0 (ConstantTheory.scalar ℚ 0 1) := fun z => by
    rcases eq_or_ne p 0 with rfl | hp
    · rw [← DirectSum.of_smul, ← map_smul, smul_eq_mul, mul_one,
        ConstantTheory.scalar_coefficient]
    · have hz : z = 0 := (ConstantTheory.scalar_coefficient ℚ p z).symm.trans
        ((congrArg _ (ConstantTheory.coefficient_of_ne ℚ hp z)).trans (map_zero _))
      subst hz
      simp
  exact ⟨_, (key y).trans (congrArg (_ • ·) hu.symm)⟩

/-- Braid cobordisms with the same permutations act in the same way. -/
theorem factorsThroughSymmetricGroups_same :
    ∀ {n : ℕ} {M : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
      (B : Theory.{0} ℚ 1) (S : Knot.Tube M) (k : (Fin n → ℕ) × (Fin n → ℕ)),
      B.FactorsThroughSymmetricGroups S k → ∀ (b b' : CableBraid k), b.perm = b'.perm → ∀
        (E E' : Diagram (fun _ : Unit => cable S k) (cable S k)),
        E.IsBraid S b → E'.IsBraid S b' → ∀ d (v : B.space (cable S k) d),
          DirectSum.of (fun p => B.space (cable S k) p) (E.surface.degree 1 fun _ => d)
              (B.evaluate E (fun _ => d) fun _ => v) =
            DirectSum.of (fun p => B.space (cable S k) p) (E'.surface.degree 1 fun _ => d)
              (B.evaluate E' (fun _ => d) fun _ => v) := by
  intro n M B S k h b b' hbb E E' hE hE' d v
  obtain ⟨act, hact⟩ := h
  exact (hact b E hE d v).trans ((hact b' E' hE' d v).trans (by rw [hbb])).symm

/-- **Example.**  In the rank-one theory the braids of every cable, with any numbers of copies,
act through the trivial action of the symmetric groups. -/
theorem factorsThroughSymmetricGroups_constantTheory :
    ∀ {n : ℕ} {M : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
      (S : Knot.Tube M) (k : (Fin n → ℕ) × (Fin n → ℕ)),
      (ConstantTheory.constantTheory ℚ).FactorsThroughSymmetricGroups S k := by
  intro n M S k
  refine ⟨1, fun b E _ d v => ?_⟩
  refine (ConstantTheory.of_scalar_prod (ConstantTheory.degree_one E.surface fun _ => d)
    fun _ : Unit => v).trans ?_
  rw [Fintype.prod_unique]
  rcases eq_or_ne d 0 with rfl | hd
  · exact congrArg (DirectSum.of (ConstantTheory.Line ℚ) 0)
      (ConstantTheory.scalar_coefficient ℚ 0 v)
  · have hv : v = 0 := (ConstantTheory.scalar_coefficient ℚ d v).symm.trans
      ((congrArg _ (ConstantTheory.coefficient_of_ne ℚ hd v)).trans (map_zero _))
    subst hv
    erw [map_zero, map_zero, map_zero]
    rfl

/-- There, whatever the braid, its cobordism acts as the identity; as every permutation is that
of a braid with a cobordism, an action of the symmetric groups by which the cobordisms act
fixes every class. -/
theorem factorsThroughSymmetricGroups_constantTheory_act :
    ∀ {n : ℕ} {M : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
      (S : Knot.Tube M) (k : (Fin n → ℕ) × (Fin n → ℕ))
      (act : CablePerm k →* ∀ d : ℤ × ℤ,
        (ConstantTheory.constantTheory ℚ).space (cable S k) d ≃ₗ[ℚ]
          (ConstantTheory.constantTheory ℚ).space (cable S k) d),
      (∀ (b : CableBraid k) (E : Diagram (fun _ : Unit => cable S k) (cable S k)), E.IsBraid S b →
        ∀ d (v : (ConstantTheory.constantTheory ℚ).space (cable S k) d),
          DirectSum.of (fun p => (ConstantTheory.constantTheory ℚ).space (cable S k) p)
              (E.surface.degree 1 fun _ => d)
              ((ConstantTheory.constantTheory ℚ).evaluate E (fun _ => d) fun _ => v) =
            DirectSum.of (fun p => (ConstantTheory.constantTheory ℚ).space (cable S k) p) d
              (act b.perm d v)) →
      ∀ (σ : CablePerm k) (v : (ConstantTheory.constantTheory ℚ).space (cable S k) 0),
        ConstantTheory.coefficient ℚ 0 (act σ 0 v) = ConstantTheory.coefficient ℚ 0 v := by
  intro n M S k act hact σ v
  obtain ⟨b, rfl⟩ := exists_cableBraid_perm σ
  obtain ⟨E, hE⟩ := exists_diagram_isBraid S b
  have h := congrArg (ConstantTheory.totalCoefficient ℚ) (hact b E hE 0 v)
  erw [ConstantTheory.totalCoefficient_of, ConstantTheory.totalCoefficient_of] at h
  refine h.symm.trans ((ConstantTheory.coefficient_scalar_prod
    (ConstantTheory.degree_one E.surface fun _ : Unit => (0 : ℤ × ℤ)) fun _ : Unit => v).trans ?_)
  simp

/-- **Example.**  In the rank-one theory the braids of a cable without copies act through the
trivial group. -/
theorem factorsThroughSymmetricGroups_zero :
    ∀ {n : ℕ} {M : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
      (S : Knot.Tube M),
      (ConstantTheory.constantTheory ℚ).FactorsThroughSymmetricGroups S (0, 0) := fun S =>
  factorsThroughSymmetricGroups_constantTheory S (0, 0)

/-- **The choice of the action is harmless**: there is at most one, as every permutation of the
copies is that of a braid with a cobordism. -/
theorem factorsThroughSymmetricGroups_action_unique (B : Theory.{v} R N)
    {k : (Fin m → ℕ) × (Fin m → ℕ)}
    (act act' : CablePerm k →* ∀ d : ℤ × ℤ, B.space (cable T k) d ≃ₗ[R] B.space (cable T k) d)
    (h : ∀ (b : CableBraid k) (E : Diagram (fun _ : Unit => cable T k) (cable T k)),
      E.IsBraid T b → ∀ d (v : B.space (cable T k) d),
        DirectSum.of (fun p => B.space (cable T k) p) (E.surface.degree N fun _ => d)
            (B.evaluate E (fun _ => d) fun _ => v) =
          DirectSum.of (fun p => B.space (cable T k) p) d (act b.perm d v))
    (h' : ∀ (b : CableBraid k) (E : Diagram (fun _ : Unit => cable T k) (cable T k)),
      E.IsBraid T b → ∀ d (v : B.space (cable T k) d),
        DirectSum.of (fun p => B.space (cable T k) p) (E.surface.degree N fun _ => d)
            (B.evaluate E (fun _ => d) fun _ => v) =
          DirectSum.of (fun p => B.space (cable T k) p) d (act' b.perm d v)) :
    act = act' := by
  refine MonoidHom.ext fun σ => funext fun d => LinearEquiv.ext fun v => ?_
  obtain ⟨b, rfl⟩ := exists_cableBraid_perm σ
  obtain ⟨E, hE⟩ := exists_diagram_isBraid T b
  exact DirectSum.of_injective (β := fun p => B.space (cable T k) p) d
    ((h b E hE d v).symm.trans (h' b E hE d v))

/-- **What factoring through the symmetric groups means**: the braids with the trivial permutation,
the pure braids, act as the identity.  So it fails as soon as one pure braid moves one class. -/
theorem factorsThroughSymmetricGroups_iff_pureBraids (B : Theory.{v} R N)
    (k : (Fin m → ℕ) × (Fin m → ℕ)) :
    B.FactorsThroughSymmetricGroups T k ↔
      ∀ (b : CableBraid k) (E : Diagram (fun _ : Unit => cable T k) (cable T k)),
        E.IsBraid T b → b.perm = 1 → ∀ d (v : B.space (cable T k) d),
          DirectSum.of (fun p => B.space (cable T k) p) (E.surface.degree N fun _ => d)
              (B.evaluate E (fun _ => d) fun _ => v) =
            DirectSum.of (fun p => B.space (cable T k) p) d v := by
  constructor
  · rintro ⟨act, hact⟩ b E hE hb d v
    rw [hact b E hE d v, hb, map_one]
    rfl
  · refine fun h => Theory.factorsThroughSymmetricGroups_of_neighbourTwist fun l i d => ?_
    obtain ⟨γ, hγ, hq⟩ :=
      exists_isBraidPath_mk_eq (Path.Homotopic.Quotient.mk (neighbourTwist (k := k) l i))
    obtain ⟨E, hE⟩ := hγ.exists_isBraidDiagram T
    refine LinearMap.ext fun v => DirectSum.of_injective (β := fun p => B.space (cable T k) p) d ?_
    exact (Theory.diagramValue_eq_classMap hγ hq hE d v).symm.trans
      (h ⟨1, γ, hγ⟩ E hE.isBraid rfl d v)

/-- **Non-example.**  In the lasagna algebra of phases a pure braid moves a class of three parallels
of the great circle, so the braids do not act through permutations. -/
theorem exists_not_factorsThroughSymmetricGroups : ∃ B : Theory.{0} ℚ 1,
    ¬ B.FactorsThroughSymmetricGroups (Knot.SphereTube.tube 0) (fun _ => 3, fun _ => 0) :=
  ⟨_, FurtherNotions.PhaseTheory.not_factorsThroughSymmetricGroups ℚ⟩

/-- **Example with an action that is not trivial.**  In the theory of colourings of components,
the two-dimensional field theory of a product of copies of `ℚ`, the braids of every cable act
through the symmetric groups, by moving colours. -/
theorem factorsThroughSymmetricGroups_colouringTheory :
    ∀ {C : Type} [Finite C] {n : ℕ} {M : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
      (S : Knot.Tube M) (k : (Fin n → ℕ) × (Fin n → ℕ)),
      (FloerLinks.ColouringTheory.colouringTheory C ℚ).FactorsThroughSymmetricGroups S k := by
  intro C _ n M S k
  exact ⟨FloerLinks.ColouringTheory.permute C ℚ S k,
    fun b E hE d v => FloerLinks.ColouringTheory.of_evaluate_braid hE d v⟩

/-- There the braid that exchanges two parallels of one direction moves a class, so the action
of the symmetric groups is in general not trivial. -/
theorem exists_braid_moves_colouringTheory :
    ∀ {M : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (S : Knot.Tube M),
      ∃ (b : CableBraid ((fun _ => 2, 0) : (Fin 1 → ℕ) × (Fin 1 → ℕ)))
        (E : Diagram (fun _ : Unit => cable S (fun _ => 2, 0)) (cable S (fun _ => 2, 0)))
        (v : (FloerLinks.ColouringTheory.colouringTheory (Fin 2) ℚ).space
          (cable S (fun _ => 2, 0)) 0),
        E.IsBraid S b ∧
          DirectSum.of (fun p => (FloerLinks.ColouringTheory.colouringTheory (Fin 2) ℚ).space
              (cable S (fun _ => 2, 0)) p) (E.surface.degree 1 fun _ => 0)
            ((FloerLinks.ColouringTheory.colouringTheory (Fin 2) ℚ).evaluate E (fun _ => 0)
              fun _ => v) ≠
          DirectSum.of (fun p => (FloerLinks.ColouringTheory.colouringTheory (Fin 2) ℚ).space
              (cable S (fun _ => 2, 0)) p) 0 v := by
  intro M S
  let k : (Fin 1 → ℕ) × (Fin 1 → ℕ) := (fun _ => 2, 0)
  let σ : CablePerm k := fun _ => (Equiv.swap 0 1, 1)
  let χ : Strand k → Fin 2 := fun a => a.2.elim id (fun j : Fin 0 => j.elim0)
  have hχ : Function.Injective χ := by
    rintro ⟨i, x | x⟩ ⟨j, y | y⟩ h
    · obtain rfl := Subsingleton.elim i j
      exact congrArg (fun z => (⟨i, Sum.inl z⟩ : Strand k)) h
    all_goals exact Fin.elim0 (by assumption)
  obtain ⟨x, c, hne⟩ := FloerLinks.ColouringTheory.exists_values_ne (R := ℚ) S χ hχ
    (σ := σ) (τ := 1) (a := ⟨0, Sum.inl 0⟩)
    (fun e => by
      have e' := congrArg χ e
      revert e'
      simp [σ, χ, CablePerm.onStrands])
  obtain ⟨b, hb⟩ := exists_cableBraid_perm σ
  obtain ⟨E, hE⟩ := exists_diagram_isBraid S b
  refine ⟨b, E, x, hE, fun e => hne ?_⟩
  rw [← hb]
  refine (FloerLinks.ColouringTheory.values_evaluate_braid hE 0 x c).symm.trans
    ((congrFun (FloerLinks.ColouringTheory.values_eq_of_of_eq e) c).trans (congrArg _ ?_))
  exact (FloerLinks.ColouringTheory.colours S).injective (funext fun a => by
    rw [FloerLinks.ColouringTheory.colours_relabel]
    obtain ⟨i, j | j⟩ := a <;> rfl)

/-- **A computed value.**  The braid that exchanges two parallels of one direction takes a
function on colourings to its composite with the exchange: a function that is `0` at a colouring
`c` and `1` at `c ∘ σ` becomes `1` at `c`. -/
theorem exists_swap_value_colouringTheory :
    ∀ {M : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (S : Knot.Tube M),
      ∃ (b : CableBraid ((fun _ => 2, 0) : (Fin 1 → ℕ) × (Fin 1 → ℕ)))
        (E : Diagram (fun _ : Unit => cable S (fun _ => 2, 0)) (cable S (fun _ => 2, 0)))
        (v : (FloerLinks.ColouringTheory.colouringTheory (Fin 2) ℚ).space
          (cable S (fun _ => 2, 0)) 0)
        (c c' : LocallyConstant (cable S (fun _ => 2, 0)).carrier (Fin 2)),
        E.IsBraid S b ∧ b.perm = (fun _ => (Equiv.swap 0 1, 1)) ∧
          (∀ a, FloerLinks.ColouringTheory.colours S c' a =
            FloerLinks.ColouringTheory.colours S c (b.perm.onStrands a)) ∧
          FloerLinks.ColouringTheory.values (Fin 2) ℚ _ 0 v c = 0 ∧
          FloerLinks.ColouringTheory.values (Fin 2) ℚ _ 0 v c' = 1 ∧
          FloerLinks.ColouringTheory.values (Fin 2) ℚ _ (E.surface.degree 1 fun _ => 0)
            ((FloerLinks.ColouringTheory.colouringTheory (Fin 2) ℚ).evaluate E (fun _ => 0)
              fun _ => v) c = 1 := by
  intro M S
  classical
  let k : (Fin 1 → ℕ) × (Fin 1 → ℕ) := (fun _ => 2, 0)
  let σ : CablePerm k := fun _ => (Equiv.swap 0 1, 1)
  let χ : Strand k → Fin 2 := fun a => a.2.elim id (fun j : Fin 0 => j.elim0)
  obtain ⟨b, hb⟩ := exists_cableBraid_perm σ
  obtain ⟨E, hE⟩ := exists_diagram_isBraid S b
  let c := (FloerLinks.ColouringTheory.colours S (k := k)).symm χ
  let c' := FloerLinks.ColouringTheory.relabel S b.perm c
  have hne : c ≠ c' := fun e => by
    have h := congrFun (congrArg (FloerLinks.ColouringTheory.colours S) e) ⟨0, Sum.inl 0⟩
    rw [FloerLinks.ColouringTheory.colours_relabel, Equiv.apply_symm_apply, hb] at h
    simp [χ, σ, CablePerm.onStrands] at h
  let v : FloerLinks.ColouringTheory.Part (Fin 2) ℚ (cable S k) 0 :=
    fun e => ConstantTheory.scalar ℚ 0 (if e = c' then 1 else 0)
  have hv : ∀ e, FloerLinks.ColouringTheory.values (Fin 2) ℚ (cable S k) 0 v e =
      if e = c' then 1 else 0 := fun e => by
    rw [FloerLinks.ColouringTheory.values_apply, ConstantTheory.coefficient_scalar]
  refine ⟨b, E, v, c, c', hE, hb, FloerLinks.ColouringTheory.colours_relabel S b.perm c,
    (hv c).trans (if_neg hne), (hv c').trans (if_pos rfl),
    (FloerLinks.ColouringTheory.values_evaluate_braid hE 0 v c).trans ((hv c').trans
      (if_pos rfl))⟩

namespace CabledHomology

/-- A class and its image under a braid cobordism agree. -/
theorem mk_braid (k : Multiplicity α) (b : CableBraid k.1)
    (E : Diagram (fun _ : Unit => cable T k.1) (cable T k.1)) (hE : E.IsBraid T b) (d : ℤ × ℤ)
    (v : A.space (cable T k.1) d) :
    mk k.1 k.2 (E.surface.degree N fun _ => d) (A.evaluate E (fun _ => d) fun _ => v) =
      (mk k.1 k.2 d v : CabledHomology A T α) :=
  ((Submodule.Quotient.eq (Submodule.span R (cabledRelators A T α))).2
    (Submodule.subset_span (Or.inl ⟨k, b, E, d, v, hE, rfl⟩))).symm

/-- A class and its image under a dotted annulus, in the cable with one more pair, agree. -/
theorem mk_annulus (k : Multiplicity α) (i : Fin m)
    (E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k.1)
      (cable T (Lasagna.addPair k.1 i)))
    (x : A.space roundUnknot (0, (N : ℤ) - 1)) (hx : A.IsDot x) (hE : E.IsDottedAnnulus T i)
    (d : ℤ × ℤ) (v : A.space (cable T k.1) d) :
    mk (Lasagna.addPair k.1 i) (k.addPair i).2
        (E.surface.degree N fun b : Option Unit => b.elim (0, (N : ℤ) - 1) fun _ => d)
        (A.evaluate E (fun b : Option Unit => b.elim (0, (N : ℤ) - 1) fun _ => d)
          fun b => match b with
          | none => x
          | some () => v) =
      (mk k.1 k.2 d v : CabledHomology A T α) :=
  ((Submodule.Quotient.eq (Submodule.span R (cabledRelators A T α))).2
    (Submodule.subset_span (Or.inr (Or.inl ⟨k, i, E, x, d, v, hx, hE, rfl⟩)))).symm

/-- The image of a class under an annulus with fewer than `N - 1` dots is zero. -/
theorem mk_lowDot (k : Multiplicity α) (i : Fin m)
    (E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k.1)
      (cable T (Lasagna.addPair k.1 i)))
    (j : ℤ) (x : A.space roundUnknot (0, j)) (hj : j < (N : ℤ) - 1) (hE : E.IsDottedAnnulus T i)
    (d : ℤ × ℤ) (v : A.space (cable T k.1) d) :
    (mk (Lasagna.addPair k.1 i) (k.addPair i).2
        (E.surface.degree N fun b : Option Unit => b.elim (0, j) fun _ => d)
        (A.evaluate E (fun b : Option Unit => b.elim (0, j) fun _ => d)
          fun b => match b with
          | none => x
          | some () => v) : CabledHomology A T α) = 0 :=
  (Submodule.Quotient.mk_eq_zero (Submodule.span R (cabledRelators A T α))).2
    (Submodule.subset_span (Or.inr (Or.inr ⟨k, i, E, j, x, d, v, hj, hE, rfl⟩)))

/-- **Example.**  In the product theory with classes in every nonpositive quantum degree, at
`N = 1`, the annulus born along the great circle with the class of degree `-1` gives zero. -/
theorem nonposTheory_lowDot_greatCircle :
    ∀ E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ =>
        cable DottedAnnulus.T DottedAnnulus.noCopy)
      (cable DottedAnnulus.T (Lasagna.addPair DottedAnnulus.noCopy 0)),
      E.IsDottedAnnulus DottedAnnulus.T 0 →
      (mk (Lasagna.addPair DottedAnnulus.noCopy 0) (fun i => by simp [Lasagna.addPair])
          (E.surface.degree 1 fun b : Option Unit => b.elim (0, -1) fun _ => 0)
          ((NonposTheory.nonposTheory ℚ).evaluate E
            (fun b : Option Unit => b.elim (0, -1) fun _ => 0) fun b => match b with
            | none => ⟨1, NonposTheory.mem_part_of_nonpos Even.zero (by norm_num) 1⟩
            | some () => ⟨1, NonposTheory.mem_part_of_nonpos Even.zero (le_refl _) 1⟩) :
        CabledHomology (NonposTheory.nonposTheory ℚ) DottedAnnulus.T 0) = 0 := fun E hE =>
  mk_lowDot (A := NonposTheory.nonposTheory ℚ) (α := 0)
    ⟨DottedAnnulus.noCopy, fun _ => by simp⟩ 0 E (-1) _ (by norm_num) hE 0 _

/-- **The third relation is no consequence of the other two.**  In the product theory the annulus
born along the great circle with the class of degree `-1` is not in the span of the braid relators
and the relators of the annuli with all dots: so those two alone give a larger quotient than
`CabledHomology`, in which it is zero (`nonposTheory_lowDot_greatCircle`). -/
theorem nonposTheory_lowDot_not_mem_span :
    ∀ E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ =>
        cable DottedAnnulus.T DottedAnnulus.noCopy)
      (cable DottedAnnulus.T (Lasagna.addPair DottedAnnulus.noCopy 0)),
      E.IsDottedAnnulus DottedAnnulus.T 0 →
      DirectSum.of (fun q : Multiplicity (0 : Fin 1 → ℤ) × (ℤ × ℤ) =>
          (NonposTheory.nonposTheory ℚ).space (cable DottedAnnulus.T q.1.1) q.2)
        (⟨Lasagna.addPair DottedAnnulus.noCopy 0, fun i => by simp [Lasagna.addPair]⟩,
          E.surface.degree 1 fun b : Option Unit => b.elim (0, -1) fun _ => 0)
        ((NonposTheory.nonposTheory ℚ).evaluate E
          (fun b : Option Unit => b.elim (0, -1) fun _ => 0) fun b => match b with
          | none => ⟨1, NonposTheory.mem_part_of_nonpos Even.zero (by norm_num) 1⟩
          | some () => ⟨1, NonposTheory.mem_part_of_nonpos Even.zero (le_refl _) 1⟩) ∉
        Submodule.span ℚ (braidRelators (NonposTheory.nonposTheory ℚ) DottedAnnulus.T 0 ∪
          annulusRelators (NonposTheory.nonposTheory ℚ) DottedAnnulus.T 0) := by
  intro E _
  let A₁ : Theory.{0} ℚ 1 := NonposTheory.nonposTheory ℚ
  let S := DottedAnnulus.T
  obtain ⟨C, hC, -⟩ := CapDiagram.exists_cap
  obtain ⟨Z, hZ⟩ := exists_emptyDiagram
  let φ : CableSum A₁ S 0 →ₗ[ℚ] ℚ :=
    DirectSum.toModule ℚ _ ℚ fun q => (NonposTheory.part ℚ q.2).subtype
  have hφ : ∀ (q : Multiplicity (0 : Fin 1 → ℤ) × (ℤ × ℤ)) (u : NonposTheory.part ℚ q.2),
      φ (DirectSum.of (fun q : Multiplicity (0 : Fin 1 → ℤ) × (ℤ × ℤ) =>
        A₁.space (cable S q.1.1) q.2) q u) = u := fun q u =>
    (congrArg φ (DirectSum.lof_eq_of ℚ _ _ _ _).symm).trans (DirectSum.toModule_lof ℚ _ _)
  have hker : Submodule.span ℚ (braidRelators A₁ S 0 ∪ annulusRelators A₁ S 0) ≤
      LinearMap.ker φ := by
    refine Submodule.span_le.2 ?_
    rintro r (⟨l, σ, D, d, u, -, rfl⟩ | ⟨l, i, D, x, d, u, hx, -, rfl⟩)
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero]
      refine ((hφ (l, d) u).trans ?_).trans (hφ (l, D.surface.degree 1 fun _ => d) _).symm
      exact ((NonposTheory.coe_product ℚ (NonposTheory.degree_one D.surface fun _ : Unit => d)
        fun _ : Unit => u).trans (Fintype.prod_unique _)).symm
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero]
      let x' : NonposTheory.part ℚ (0, ((1 : ℕ) : ℤ) - 1) := x
      have h' := (NonposTheory.coe_eq_of_of_eq (hx C hC Z hZ)).1
      have hx1 : (x' : ℚ) = 1 :=
        ((NonposTheory.coe_product ℚ (NonposTheory.degree_one C.surface _)
          fun _ : Unit => x').trans (Fintype.prod_unique _)).symm.trans (h'.trans
            ((NonposTheory.coe_product ℚ (NonposTheory.degree_one Z.surface _)
              fun e : Empty => e.elim).trans (Fintype.prod_empty _)))
      refine (hφ (l, d) u).trans (Eq.trans ?_ (hφ (l.addPair i,
        D.surface.degree 1 fun b : Option Unit => b.elim (0, ((1 : ℕ) : ℤ) - 1) fun _ => d) _).symm)
      refine Eq.trans ?_ (NonposTheory.coe_product ℚ (NonposTheory.degree_one D.surface
        fun b : Option Unit => b.elim (0, ((1 : ℕ) : ℤ) - 1) fun _ => d)
        fun b : Option Unit => match b with
          | none => x'
          | some () => u).symm
      rw [Fintype.prod_option, Fintype.prod_unique]
      exact ((congrArg (fun z : ℚ => z * (u : NonposTheory.part ℚ d).1) hx1).trans
        (one_mul _)).symm
  intro hmem
  refine one_ne_zero (α := ℚ) (Eq.trans ?_ ((hφ (⟨addPair DottedAnnulus.noCopy 0,
    fun i => by simp [Lasagna.addPair]⟩, _) _).symm.trans (hker hmem)))
  refine Eq.trans ?_ (NonposTheory.coe_product ℚ (NonposTheory.degree_one E.surface _) _).symm
  exact (Finset.prod_eq_one fun b _ => by rcases b with _ | ⟨⟩ <;> rfl).symm

/-- Two maps that agree on the classes of all cables are equal. -/
theorem hom_ext {M : Type*} [AddCommGroup M] [Module R M]
    {f g : CabledHomology A T α →ₗ[R] M}
    (h : ∀ k hk d v, f (mk k hk d v) = g (mk k hk d v)) : f = g :=
  Submodule.linearMap_qext _ (DirectSum.linearMap_ext R fun q => LinearMap.ext fun v => by
    obtain ⟨⟨k, hk⟩, d⟩ := q
    exact h k hk d v)

/-- A map of the classes of all cables that respects braids and dotted annuli and kills the annuli
with fewer dots descends: the universal property of the colimit. -/
theorem exists_lift {M : Type*} [AddCommGroup M] [Module R M]
    (f : ∀ k : Multiplicity α, ∀ d, A.space (cable T k.1) d →ₗ[R] M)
    (hb : ∀ (k : Multiplicity α) (b : CableBraid k.1)
      (E : Diagram (fun _ : Unit => cable T k.1) (cable T k.1)) (d : ℤ × ℤ)
      (v : A.space (cable T k.1) d), E.IsBraid T b →
      f k (E.surface.degree N fun _ => d) (A.evaluate E (fun _ => d) fun _ => v) = f k d v)
    (ha : ∀ (k : Multiplicity α) (i : Fin m)
      (E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k.1)
        (cable T (Lasagna.addPair k.1 i)))
      (x : A.space roundUnknot (0, (N : ℤ) - 1)) (d : ℤ × ℤ) (v : A.space (cable T k.1) d),
      A.IsDot x → E.IsDottedAnnulus T i →
      f (k.addPair i) (E.surface.degree N fun b : Option Unit => b.elim (0, (N : ℤ) - 1) fun _ => d)
        (A.evaluate E (fun b : Option Unit => b.elim (0, (N : ℤ) - 1) fun _ => d)
          fun b => match b with
          | none => x
          | some () => v) = f k d v)
    (hl : ∀ (k : Multiplicity α) (i : Fin m)
      (E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k.1)
        (cable T (Lasagna.addPair k.1 i)))
      (j : ℤ) (x : A.space roundUnknot (0, j)) (d : ℤ × ℤ) (v : A.space (cable T k.1) d),
      j < (N : ℤ) - 1 → E.IsDottedAnnulus T i →
      f (k.addPair i) (E.surface.degree N fun b : Option Unit => b.elim (0, j) fun _ => d)
        (A.evaluate E (fun b : Option Unit => b.elim (0, j) fun _ => d)
          fun b => match b with
          | none => x
          | some () => v) = 0) :
    ∃ φ : CabledHomology A T α →ₗ[R] M, ∀ k hk d v, φ (mk k hk d v) = f ⟨k, hk⟩ d v := by
  let g : CableSum A T α →ₗ[R] M := DirectSum.toModule R _ M fun q => f q.1 q.2
  have hg : ∀ (q : Multiplicity α × (ℤ × ℤ)) (v : A.space (cable T q.1.1) q.2),
      g (DirectSum.of (fun q : Multiplicity α × (ℤ × ℤ) => A.space (cable T q.1.1) q.2) q v) =
        f q.1 q.2 v := fun q v =>
    (congrArg g (DirectSum.lof_eq_of R _ _ _ _).symm).trans (DirectSum.toModule_lof R _ _)
  refine ⟨Submodule.liftQ _ g (Submodule.span_le.2 ?_), fun k hk d v => hg (⟨k, hk⟩, d) v⟩
  rintro r (⟨k, b, E, d, v, hE, rfl⟩ | ⟨k, i, E, x, d, v, hx, hE, rfl⟩ |
    ⟨k, i, E, j, x, d, v, hj, hE, rfl⟩)
  · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact ((hg (k, d) v).trans (hb k b E d v hE).symm).trans
      (hg (k, E.surface.degree N fun _ => d) (A.evaluate E (fun _ => d) fun _ => v)).symm
  · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero]
    refine (hg (k, d) v).trans ?_
    rw [← ha k i E x d v hx hE]
    exact (hg (k.addPair i,
      E.surface.degree N fun b : Option Unit => b.elim (0, (N : ℤ) - 1) fun _ => d) _).symm
  · rw [SetLike.mem_coe, LinearMap.mem_ker]
    exact (hg (k.addPair i,
      E.surface.degree N fun b : Option Unit => b.elim (0, j) fun _ => d) _).trans
      (hl k i E j x d v hj hE)

/-- The classes of all cables span. -/
theorem span_mk_eq_top :
    Submodule.span R {y : CabledHomology A T α | ∃ k hk d v, y = mk k hk d v} = ⊤ := by
  refine eq_top_iff.2 fun y _ => ?_
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  induction z using DirectSum.induction_on with
  | zero => exact Submodule.zero_mem _
  | of q v =>
    obtain ⟨⟨k, hk⟩, d⟩ := q
    exact Submodule.subset_span ⟨k, hk, d, v, rfl⟩
  | add a b ha hb => exact Submodule.add_mem _ (ha trivial) (hb trivial)

/-- A class of bidegree `d` of `L(k⁺, k⁻)` has the bidegree
`d + (0, (1 - N)(|k⁺| + |k⁻|))`. -/
theorem mk_mem_gradedPiece (k : (Fin m → ℕ) × (Fin m → ℕ))
    (hk : ∀ i, (k.1 i : ℤ) - k.2 i = α i) (d : ℤ × ℤ) (v : A.space (cable T k) d) :
    mk k hk d v ∈ gradedPiece A T α
      (d.1, d.2 + (1 - (N : ℤ)) * ∑ i, ((k.1 i : ℤ) + k.2 i)) :=
  Submodule.subset_span ⟨k, hk, d, v, by simp [Prod.ext_iff], rfl⟩

/-- For `N = 2` the shift at the cable `L(r + α⁺, r + α⁻)` is `-2|r| - |α|`. -/
theorem mk_mem_gradedPiece_two :
    ∀ {n : ℕ} {M : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
      (B : Theory.{0} ℚ 2) (S : Knot.Tube M) (β : Fin n → ℤ) (r : Fin n → ℕ)
      (hk : ∀ i, ((r i + (β i).toNat : ℕ) : ℤ) - (r i + (-β i).toNat : ℕ) = β i) (d : ℤ × ℤ)
      (v : B.space (cable S (fun i => r i + (β i).toNat, fun i => r i + (-β i).toNat)) d),
      mk (fun i => r i + (β i).toNat, fun i => r i + (-β i).toNat) hk d v ∈
        gradedPiece B S β (d.1, d.2 - 2 * ∑ i, (r i : ℤ) - ∑ i, |β i|) := by
  intro n M B S β r hk d v
  refine (congrArg (fun p => gradedPiece B S β p) ?_) ▸ mk_mem_gradedPiece _ hk d v
  refine Prod.ext rfl ?_
  have h : ∀ i, ((r i + (β i).toNat : ℕ) : ℤ) + (r i + (-β i).toNat : ℕ) = 2 * r i + |β i| := by
    intro i; rcases abs_cases (β i) with h | h <;> push_cast <;> omega
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  push_cast
  ring

/-- Every class is a sum of homogeneous ones. -/
theorem iSup_gradedPiece : ⨆ p, gradedPiece A T α p = ⊤ := by
  rw [eq_top_iff, ← span_mk_eq_top, Submodule.span_le]
  rintro y ⟨k, hk, d, v, rfl⟩
  exact Submodule.mem_iSup_of_mem _ (mk_mem_gradedPiece k hk d v)

/-- Nonzero classes of different bidegrees are independent: with this shift all relations are
homogeneous, braids keeping the bidegree and dotted annuli too. -/
theorem iSupIndep_gradedPiece : iSupIndep fun p => gradedPiece A T α p :=
  iSupIndep_gradedPiece_of_homogeneous A T α

/-- For the rank-one theory the coefficient is a map on the cabled homology. -/
theorem exists_coefficient :
    ∀ {n : ℕ} {M : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
      (S : Knot.Tube M) (β : Fin n → ℤ),
      ∃ φ : CabledHomology (ConstantTheory.constantTheory ℚ) S β →ₗ[ℚ] ℚ,
        ∀ k hk d v, φ (mk k hk d v) = ConstantTheory.coefficient ℚ d v := by
  intro n M S β
  refine exists_lift (A := ConstantTheory.constantTheory ℚ) (T := S) (α := β)
    (fun k d => ConstantTheory.coefficient ℚ d) (fun k b E d v _ => ?_)
    (fun k i E x d v hx _ => ?_) (fun k i E j x d v hj _ => ?_)
  · refine (ConstantTheory.coefficient_scalar_prod (ConstantTheory.degree_one E.surface
      fun _ => d) fun _ : Unit => v).trans ?_
    simp
    rfl
  · refine (ConstantTheory.coefficient_scalar_prod (ConstantTheory.degree_one E.surface
      fun b : Option Unit => b.elim (0, ((1 : ℕ) : ℤ) - 1) fun _ => d)
      (fun b : Option Unit => match b with
        | none => x
        | some () => v)).trans ?_
    rw [Fintype.prod_option, Finset.univ_unique, Finset.prod_singleton]
    refine Eq.trans ?_ (one_mul _)
    exact congrArg (· * _) ((isDot_constantTheory_iff x).1 hx)
  · refine (ConstantTheory.coefficient_scalar_prod (ConstantTheory.degree_one E.surface
      fun b : Option Unit => b.elim (0, j) fun _ => d)
      (fun b : Option Unit => match b with
        | none => x
        | some () => v)).trans ?_
    refine Finset.prod_eq_zero (Finset.mem_univ none) ?_
    exact ConstantTheory.coefficient_of_ne ℚ (fun h => by simp [Prod.ext_iff] at h; omega) x

/-- **Example.**  For the rank-one theory the cabled homology of every class is not zero. -/
theorem constantTheory_nontrivial :
    ∀ {n : ℕ} {M : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
      (S : Knot.Tube M) (β : Fin n → ℤ),
      Nontrivial (CabledHomology (ConstantTheory.constantTheory ℚ) S β) := by
  intro n M S β
  obtain ⟨φ, hφ⟩ := exists_coefficient S β
  refine ⟨mk (fun i => (β i).toNat, fun i => (-β i).toNat) (fun i => Int.toNat_sub_toNat_neg _) 0
    (ConstantTheory.scalar ℚ 0 1), 0, fun h => one_ne_zero (α := ℚ) ?_⟩
  rw [← ConstantTheory.coefficient_scalar ℚ (1 : ℚ)]
  exact (hφ _ _ _ _).symm.trans ((congrArg φ h).trans (map_zero φ))

/-- The class of the unit of the cable without copies is not zero. -/
theorem mk_zero_ne_zero :
    ∀ {n : ℕ} {M : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
      (S : Knot.Tube M),
      (mk (0, 0) (fun _ => by simp) 0 (ConstantTheory.scalar ℚ 0 1) :
        CabledHomology (ConstantTheory.constantTheory ℚ) S 0) ≠ 0 := by
  intro n M S h
  obtain ⟨φ, hφ⟩ := exists_coefficient S 0
  refine one_ne_zero (α := ℚ) ?_
  rw [← ConstantTheory.coefficient_scalar ℚ (1 : ℚ)]
  exact (hφ _ _ _ _).symm.trans ((congrArg φ h).trans (map_zero φ))

/-- For `N = 1` nothing is shifted: the rank-one theory lives in bidegree `0`. -/
theorem constantTheory_gradedPiece :
    ∀ {n : ℕ} {M : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
      (S : Knot.Tube M) (β : Fin n → ℤ) (p : ℤ × ℤ), p ≠ 0 →
      gradedPiece (ConstantTheory.constantTheory ℚ) S β p = ⊥ := by
  intro n M S β p hp
  refine le_bot_iff.1 (Submodule.span_le.2 ?_)
  rintro y ⟨k, hk, d, v, hd, rfl⟩
  have hd' : d ≠ 0 := fun h => hp (by rw [← hd, h]; simp [Prod.ext_iff])
  have hv : v = 0 := (ConstantTheory.scalar_coefficient ℚ d v).symm.trans
    ((congrArg _ (ConstantTheory.coefficient_of_ne ℚ hd' v)).trans (map_zero _))
  rw [hv]
  simp only [mk, map_zero, Submodule.Quotient.mk_zero]
  exact Submodule.zero_mem _

/-- For a link without components the cabled homology is the homology of the empty link, in the
same bidegrees: the two-handle formula for the 4-ball. -/
theorem nonempty_gradedPiece_noComponent_equiv (B : Theory.{v} R N)
    {M : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0} (S : Knot.Tube M)
    (β : Fin 0 → ℤ) (p : ℤ × ℤ) :
    Nonempty (B.space emptySphereLink p ≃ₗ[R] gradedPiece B S β p) := by
  have : IsEmpty (Strand ((0, 0) : (Fin 0 → ℕ) × (Fin 0 → ℕ))) := ⟨fun a => a.1.elim0⟩
  have hc : cable S (0, 0) = emptySphereLink := OrientedFramedLink.ext
    (Set.eq_empty_iff_forall_notMem.2 fun _ h => isEmptyElim h.choose)
    (Set.eq_empty_iff_forall_notMem.2 fun _ h => isEmptyElim h.choose)
  rw [← hc]
  let k₀ : Multiplicity β := ⟨(0, 0), fun i => i.elim0⟩
  have hu : ∀ k : Multiplicity β, k = k₀ := fun k => Subsingleton.elim k k₀
  let f : ∀ k : Multiplicity β, ∀ d, B.space (cable S k.1) d →ₗ[R]
      ⨁ d, B.space (cable S k₀.1) d := fun k d =>
    (hu k).symm ▸ DirectSum.lof R (ℤ × ℤ) (fun d => B.space (cable S k₀.1) d) d
  obtain ⟨φ, hφ⟩ := exists_lift (A := B) (T := S) (α := β) f
    (fun k b E d v hE => by
      obtain rfl := hu k
      have hc' : (cable S k₀.1).carrier = ∅ :=
        Set.eq_empty_iff_forall_notMem.2 fun _ ⟨_, h, _⟩ => isEmptyElim h.choose
      refine B.evaluate_radial' E ⟨1 / 2, by norm_num, by norm_num, hE.1, ?_, ?_⟩ d v
      · rw [hE.2.1]
        refine Eq.trans (Set.eq_empty_iff_forall_notMem.2 fun _ h => isEmptyElim h.choose) ?_
        simp [hc']
      · rw [hE.2.2]
        refine Eq.trans (Set.eq_empty_iff_forall_notMem.2 fun _ h => isEmptyElim h.choose) ?_
        refine (Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_).symm
        obtain ⟨_, h, -⟩ := hx
        exact isEmptyElim h.choose)
    (fun k i => i.elim0) (fun k i => i.elim0)
  let l : B.space (cable S (0, 0)) p →ₗ[R] CabledHomology B S β :=
    (Submodule.mkQ _).comp (DirectSum.lof R (Multiplicity β × (ℤ × ℤ))
      (fun q => B.space (cable S q.1.1) q.2) (k₀, p))
  have hl : ∀ v, l v = mk k₀.1 k₀.2 p v := fun v => rfl
  have hinj : Function.Injective l := fun v v' h => by
    have h' := congrArg φ h
    rw [hl, hl, hφ, hφ] at h'
    exact DirectSum.of_injective p h'
  have hr : LinearMap.range l = gradedPiece B S β p := by
    refine le_antisymm ?_ (Submodule.span_le.2 ?_)
    · rintro _ ⟨v, rfl⟩
      exact Submodule.subset_span ⟨(0, 0), k₀.2, p, v, by simp, hl v⟩
    · rintro _ ⟨k, hk, d, v, hd, rfl⟩
      obtain rfl : k = (0, 0) := Subsingleton.elim _ _
      obtain rfl : d = p := by simpa [← Prod.zero_eq_mk] using hd
      exact ⟨v, hl v⟩
  exact ⟨(LinearEquiv.ofInjective l hinj).trans (LinearEquiv.ofEq _ _ hr)⟩

/-- **The case of the source.**  For `gl₂` Khovanov–Rozansky homology the cabled homology of the
link without components is `k` in bidegree `(0, 0)`, as is `S₀` of the 4-ball. -/
theorem nonempty_gradedPiece_khRTwo {F : Type} [Field F] [CharZero F] {B : Theory.{0} F 2}
    (hB : B.IsKhRTwo) {M : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0}
    (S : Knot.Tube M) (β : Fin 0 → ℤ) :
    Nonempty (gradedPiece B S β (0, 0) ≃ₗ[F] F) := by
  obtain ⟨e⟩ := nonempty_gradedPiece_noComponent_equiv B S β (0, 0)
  obtain ⟨g⟩ := KhovanovTheorySanity.space_empty hB
  exact ⟨e.symm.trans g⟩

/-- **A computed value.**  In the product theory every class of negative quantum degree of the
cable without copies along the great circle dies in the cabled homology: the dotted annulus takes
it where the annulus with too few dots takes a class one degree higher. -/
theorem nonposTheory_mk_negative :
    ∀ (d : ℤ × ℤ), d.2 < 0 →
      ∀ v : (NonposTheory.nonposTheory ℚ).space (cable DottedAnnulus.T DottedAnnulus.noCopy) d,
        (mk DottedAnnulus.noCopy (fun i => by simp) d v :
          CabledHomology (NonposTheory.nonposTheory ℚ) DottedAnnulus.T 0) = 0 := by
  intro d hp v
  let A₁ : Theory.{0} ℚ 1 := NonposTheory.nonposTheory ℚ
  let S := DottedAnnulus.T
  let k := DottedAnnulus.noCopy
  let l : Multiplicity (0 : Fin 1 → ℤ) := ⟨k, fun i => by simp [k]⟩
  obtain ⟨E, hE, -⟩ := DottedAnnulus.exists_isDottedAnnulus
  let x : A₁.space roundUnknot (0, ((1 : ℕ) : ℤ) - 1) :=
    ⟨1, NonposTheory.mem_part_of_nonpos Even.zero (by norm_num) 1⟩
  have hx : A₁.IsDot x := fun C _ Z _ => by
    refine NonposTheory.of_eq_of_coe_eq ?_ fun _ => ?_
    · refine ((NonposTheory.coe_product ℚ (NonposTheory.degree_one C.surface _) _).trans
        (Fintype.prod_unique _)).trans ?_
      exact ((NonposTheory.coe_product ℚ (NonposTheory.degree_one Z.surface _) _).trans
        (Fintype.prod_empty _)).symm
    · rw [NonposTheory.degree_one, NonposTheory.degree_one]
      simp
  by_cases h2 : Even d.1
  swap
  · rw [show v = 0 from Subtype.ext (NonposTheory.eq_zero_of_not (fun h => h2 h.1) v)]
    simp only [mk, map_zero, Submodule.Quotient.mk_zero]
    rfl
  let v₀ : ℚ := (v : NonposTheory.part ℚ d).1
  let w : A₁.space (cable S k) (d.1, d.2 + 1) :=
    ⟨v₀, NonposTheory.mem_part_of_nonpos (p := (d.1, d.2 + 1)) h2
      (show d.2 + 1 ≤ 0 by omega) v₀⟩
  let y : A₁.space roundUnknot (0, -1) :=
    ⟨1, NonposTheory.mem_part_of_nonpos Even.zero (by norm_num) 1⟩
  refine ((mk_annulus (A := A₁) l 0 E x hx hE d v).symm.trans ?_).trans
    (mk_lowDot (A := A₁) l 0 E (-1) y (by norm_num) hE (d.1, d.2 + 1) w)
  refine congrArg (Submodule.Quotient.mk (p := Submodule.span ℚ (cabledRelators A₁ S 0))) ?_
  have he : (E.surface.degree 1 fun b : Option Unit => b.elim (0, ((1 : ℕ) : ℤ) - 1) fun _ => d) =
      E.surface.degree 1 fun b : Option Unit => b.elim (0, -1) fun _ => (d.1, d.2 + 1) := by
    rw [NonposTheory.degree_one, NonposTheory.degree_one, Fintype.sum_option, Fintype.sum_option]
    simp [Prod.ext_iff]
  have key : ∀ (q₁ q₂ : ℤ × ℤ) (a : A₁.space (cable S (Lasagna.addPair k 0)) q₁)
      (b : A₁.space (cable S (Lasagna.addPair k 0)) q₂), q₁ = q₂ →
      (a : NonposTheory.part ℚ q₁).1 = (b : NonposTheory.part ℚ q₂).1 →
      DirectSum.of (fun q : Multiplicity (0 : Fin 1 → ℤ) × (ℤ × ℤ) => A₁.space (cable S q.1.1) q.2)
          (l.addPair 0, q₁) a =
        DirectSum.of (fun q : Multiplicity (0 : Fin 1 → ℤ) × (ℤ × ℤ) => A₁.space (cable S q.1.1) q.2)
          (l.addPair 0, q₂) b := by
    rintro q₁ q₂ a b rfl hab
    exact congrArg _ (Subtype.ext hab)
  refine key _ _ _ _ he ?_
  refine ((NonposTheory.coe_product ℚ (NonposTheory.degree_one E.surface _) _).trans ?_).trans
    (NonposTheory.coe_product ℚ (NonposTheory.degree_one E.surface _) _).symm
  rw [Fintype.prod_option, Fintype.prod_option]

/-- **One bidegree.**  A class of a cable that is not zero in the cabled homology has no bidegree
but the shifted one; with `mk_mem_gradedPiece_two` this is the shift `-2|r| - |α|` for `N = 2`. -/
theorem eq_of_mk_mem_gradedPiece : ∀ {R : Type} [CommRing R] {N : ℕ} (B : Theory.{0} R N)
    {n : ℕ} {M : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (S : Knot.Tube M) (β : Fin n → ℤ) (k : (Fin n → ℕ) × (Fin n → ℕ))
    (hk : ∀ i, (k.1 i : ℤ) - k.2 i = β i) (d p : ℤ × ℤ) (v : B.space (cable S k) d),
    (mk k hk d v : CabledHomology B S β) ≠ 0 → mk k hk d v ∈ gradedPiece B S β p →
      p = (d.1, d.2 + (1 - (N : ℤ)) * ∑ i, ((k.1 i : ℤ) + k.2 i)) := by
  intro R _ N B n M S β k hk d p v hv hp
  by_contra hne
  exact hv (Submodule.disjoint_def.1 ((iSupIndep_gradedPiece (A := B) (T := S) (α := β)).pairwiseDisjoint hne)
    _ hp (mk_mem_gradedPiece k hk d v))

/-- **The shift lowers.**  For `N = 2` two parallels of the great circle, directed alike, have in
a theory without dots a class in every bidegree `d` that is not zero in the cabled homology, and
the one bidegree of that class is `(d.1, d.2 - 2)`. -/
theorem exists_parallels_gradedPiece :
    ∀ d : ℤ × ℤ, ∃ v : (KhovanovStudies.SurvivingClass.theory ℚ 2).space
        (cable DottedAnnulus.T (fun _ => 2, fun _ => 0)) d,
      (mk (fun _ => 2, fun _ => 0) (fun _ => rfl) d v :
          CabledHomology (KhovanovStudies.SurvivingClass.theory ℚ 2) DottedAnnulus.T
            (fun _ => 2)) ≠ 0 ∧
        ∀ p : ℤ × ℤ, (mk (fun _ => 2, fun _ => 0) (fun _ => rfl) d v :
          CabledHomology (KhovanovStudies.SurvivingClass.theory ℚ 2) DottedAnnulus.T (fun _ => 2)) ∈
            gradedPiece (KhovanovStudies.SurvivingClass.theory ℚ 2) DottedAnnulus.T (fun _ => 2) p ↔
              p = (d.1, d.2 - 2) := by
  intro d
  let v : (KhovanovStudies.SurvivingClass.theory ℚ 2).space
      (cable DottedAnnulus.T (fun _ => 2, fun _ => 0)) d := (0, (1 : ℚ))
  have h0 := KhovanovStudies.SurvivingClass.mk_ne_zero (R := ℚ) (N := 2) DottedAnnulus.T
    (α := fun _ => 2) (fun _ => 2, fun _ => 0) (fun _ => rfl) (fun _ => Or.inr rfl) d v
    (one_ne_zero (α := ℚ))
  have e : (d.1, d.2 + (1 - ((2 : ℕ) : ℤ)) *
      ∑ _i : Fin 1, (((2 : ℕ) : ℤ) + ((0 : ℕ) : ℤ))) = (d.1, d.2 - 2) := by
    simp; ring
  refine ⟨v, h0, fun p => ⟨fun hp => (eq_of_mk_mem_gradedPiece _ _ _ _ _ d p v h0 hp).trans e,
    fun hp => ?_⟩⟩
  rw [hp, ← e]
  exact mk_mem_gradedPiece _ _ d v

/-- **Two dots fewer.**  In the product algebra in even bidegrees for `N = 3`, where the unknot
has no class of degree `N - 2`, every class of the great circle with one pair of parallels is
zero: it comes from an annulus of degree `0`, two below `N - 1`. -/
theorem evenTheory_mk_pair_eq_zero :
    ∀ (d : ℤ × ℤ) (v : (KhovanovStudies.EvenTheory.evenTheory ℚ).space
        (cable DottedAnnulus.T DottedAnnulus.onePair) d),
      (CabledHomology.mk DottedAnnulus.onePair
          (fun i => by simp [DottedAnnulus.onePair, Lasagna.addPair]) d v :
        CabledHomology (KhovanovStudies.EvenTheory.evenTheory ℚ) DottedAnnulus.T 0) = 0 :=
  KhovanovStudies.EvenTheory.mk_pair_eq_zero ℚ

/-- **The cabled homology in the theory of colourings**, for every link and class, is the space of
the Laurent polynomials in one variable for each component `i` and colour that are homogeneous of
degree `βᵢ` in those of `i`.  A colouring of the parallels is a monomial: the exponent of a colour
is the number of parallels directed like `i` that have it, less that of those against `i`. -/
theorem exists_equiv_laurent_colouringTheory :
    ∀ {C : Type} [Fintype C] [DecidableEq C] {n : ℕ}
      {M : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (S : Knot.Tube M)
      (β : Fin n → ℤ),
      ∃ e : CabledHomology (FloerLinks.ColouringTheory.colouringTheory C ℚ) S β →ₗ[ℚ]
          ((Fin n → C → ℤ) →₀ ℚ),
        Function.Injective e ∧
          LinearMap.range e = Finsupp.supported ℚ ℚ {x | ∀ i, ∑ c, x i c = β i} ∧
          ∀ (k : Multiplicity β) (d : ℤ × ℤ)
            (v : (FloerLinks.ColouringTheory.colouringTheory C ℚ).space (cable S k.1) d),
            e (mk k.1 k.2 d v) = ∑ χ : Strand k.1 → C, Finsupp.single
              (fun i c => (#{j | χ ⟨i, .inl j⟩ = c} : ℤ) - #{j | χ ⟨i, .inr j⟩ = c})
              (FloerLinks.ColouringTheory.values C ℚ (cable S k.1) d v
                ((FloerLinks.ColouringTheory.colours S).symm χ)) :=
  fun S => ColouringMonomials.exists_monomials S

/-- **Exchanges as relations.**  Linear algebra only: for any maps that negate the undotted annuli
and differ from the identity by classes of such annuli, as Grigsby–Licata–Wehrli prove of the
exchanges of two copies of opposite directions for `KhR_2`, and where `2` is invertible, the
quotient by braids, dotted annuli and these maps is the quotient by `cabledRelators`.  That
exchange cobordisms give such maps is not shown here. -/
theorem span_cabledRelators_eq_exchanges : ∀ {F : Type} [Field F] [NeZero (2 : F)]
    (B : Theory.{0} F 2) {n : ℕ} {M : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (S : Knot.Tube M) (β : Fin n → ℤ) {ι : Type} (τ : ι → Module.End F (CableSum B S β)),
    (∀ r ∈ lowDotRelators B S β, ∃ t, τ t r = -r) →
    (∀ t v, v - τ t v ∈ Submodule.span F (lowDotRelators B S β)) →
      Submodule.span F (cabledRelators B S β) =
        Submodule.span F (braidRelators B S β ∪ (annulusRelators B S β ∪
          {r | ∃ t v, r = v - τ t v})) := by
  intro F _ _ B n M S β ι τ hneg hsub
  rw [cabledRelators]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro r (hr | hr | hr)
    · exact Submodule.subset_span (Or.inl hr)
    · exact Submodule.subset_span (Or.inr (Or.inl hr))
    · obtain ⟨t, ht⟩ := hneg r hr
      have h : r = (2 : F)⁻¹ • (r - τ t r) := by
        rw [ht, sub_neg_eq_add, ← two_smul F, inv_smul_smul₀ two_ne_zero]
      rw [h]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr (Or.inr ⟨t, r, rfl⟩)))
  · rintro r (hr | hr | ⟨t, v, rfl⟩)
    · exact Submodule.subset_span (Or.inl hr)
    · exact Submodule.subset_span (Or.inr (Or.inl hr))
    · exact Submodule.span_mono (Set.subset_union_right.trans Set.subset_union_right) (hsub t v)

end CabledHomology

end Lasagna

end
