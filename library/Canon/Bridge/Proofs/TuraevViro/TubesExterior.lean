/-
The exterior of tubes about a link of the 3-sphere as an oriented manifold.
-/
import Canon.Bridge.Proofs.Knot.LinkExteriorAtlas
import Canon.Bridge.Proofs.TuraevViro.CircleTubeExterior
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Alexander.LinkAbelianization
import Canon.Other.Proofs.FiniteType.HomologySphere.FramedSurgery
import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.ComplementEuler
import Canon.Other.Proofs.Lemmas.Manifold.FibredClass.CappedEuler
import Canon.Other.Proofs.Lemmas.Manifold.OrientedSphereThree
import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.Existence

/-!
# The exterior of tubes about a link of the 3-sphere

The exterior of a tube of a link with any number of components is an oriented smooth manifold with
the boundary tori as boundary, of Euler characteristic zero.  So is what lies outside the open unit
discs of framed tubes `Circle × ℂ → S³`, and it is path connected.

## Main results

* `Knot.Tube.exists_orientedLinkAtlas`
* `Knot.Tube.eulerCharacteristic_linkExterior`
* `Canon.IsFramedLinkTubes.exists_orientedAtlas_exterior`
-/

noncomputable section

open Set Topology Metric Function
open scoped Manifold ContDiff

namespace Knot

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- The exterior of a tube of a link of the 3-sphere is an oriented smooth manifold whose boundary
consists of the boundary tori. -/
theorem Tube.exists_orientedLinkAtlas (T : Tube L) :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 3) T.exterior)
      (_ : IsManifold (𝓡∂ 3) ∞ T.exterior)
      (_ : Canon.ManifoldOrientation (𝓡∂ 3) T.exterior),
      ∀ x : T.exterior, x ∈ (𝓡∂ 3).boundary T.exterior ↔
        ∃ i, ∃ p : Circle × ℂ, ‖p.2‖ = 1 ∧ T.circleTube i p = x.1 := by
  obtain ⟨G, hside, hset, hzero⟩ := T.exists_exteriorLevel
  have key : ∀ X : Set Canon.SphereThree, X = {x | 0 ≤ G x} →
      ∃ (_ : ChartedSpace (EuclideanHalfSpace 3) X) (_ : IsManifold (𝓡∂ 3) ∞ X)
        (_ : Canon.ManifoldOrientation (𝓡∂ 3) X),
        (𝓡∂ 3).boundary X = {x : X | G x = 0} := by
    rintro X rfl
    obtain ⟨cs, hM, hval, hbd, hinv⟩ := hside.exists_sideManifold
    obtain ⟨o⟩ := Canon.Chartwise.nonempty_orientation_side
      (Canon.ManifoldOrientation.sphere 3) hval hinv
    exact ⟨cs, hM, o,
      (Canon.manifoldBoundary_eq_boundary (M := {x // 0 ≤ G x})).symm.trans hbd⟩
  obtain ⟨cs, hM, o, hbd⟩ := key T.exterior hset.symm
  exact ⟨cs, hM, o, fun x => by rw [hbd]; exact hzero x⟩

open Canon (HasEulerChar) in
/-- The exterior of a tube of a link of the 3-sphere has Euler characteristic zero. -/
theorem Tube.eulerCharacteristic_linkExterior (T : Tube L) :
    Canon.eulerCharacteristic T.exterior = 0 := by
  have hf := fun i => T.isOpenEmbedding_circleTube i
  have hcore : ∀ i p, T.circleTube i p ∈ L.complement ↔ p.2 ≠ 0 := fun i ⟨z, w⟩ => by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    simp only [T.circleTube_exp]
    refine ⟨fun h h0 => (L.mem_complement _).1 h i t ?_, fun h => T.mem_complement i t h⟩
    rw [h0, T.core]
  have hcover : (L.complement : Set Canon.SphereThree) ∪ (⋃ i, range (T.circleTube i)) = univ :=
    eq_univ_of_forall fun x => by
      by_cases hx : x ∈ L.complement
      · exact Or.inl hx
      · simp only [L.mem_complement, not_forall, not_not] at hx
        obtain ⟨i, t, rfl⟩ := hx
        exact Or.inr (mem_iUnion.2 ⟨i, (Circle.exp t, 0), by simp [T.core]⟩)
  have hV : HasEulerChar ↥(⋃ i, range (T.circleTube i)) 0 := by
    have h := HasEulerChar.iUnion_finset (fun i => range (T.circleTube i))
      (fun i => (hf i).isOpen_range) (fun _ _ hij => T.disjoint_range_circleTube hij) (a := 0)
      (fun i => (Canon.hasEulerChar_circle.prod_contractible (Y := ℂ)).of_homeomorph
        (hf i).isEmbedding.toHomeomorph) Finset.univ
    simp only [mul_zero] at h
    exact h.of_homeomorph (Homeomorph.setCongr (by simp))
  have hI : HasEulerChar
      ↥((L.complement : Set Canon.SphereThree) ∩ ⋃ i, range (T.circleTube i)) 0 := by
    have hset : ∀ i, T.circleTube i '' {p | p.2 ≠ 0} =
        (L.complement : Set Canon.SphereThree) ∩ range (T.circleTube i) := fun i => by
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨(hcore i p).2 hp, mem_range_self _⟩
      · rintro ⟨hx, p, rfl⟩
        exact ⟨p, (hcore i p).1 hx, rfl⟩
    have h := HasEulerChar.iUnion_finset
      (fun i => (L.complement : Set Canon.SphereThree) ∩ range (T.circleTube i))
      (fun i => L.complement.isOpen.inter (hf i).isOpen_range)
      (fun _ _ hij => (T.disjoint_range_circleTube hij).mono inter_subset_right inter_subset_right)
      (a := 0) (fun i => ((Canon.hasEulerChar_circle_prod_punctured.of_homeomorph
        ((hf i).isEmbedding.comp IsEmbedding.subtypeVal).toHomeomorph).of_homeomorph
          (Homeomorph.setCongr (by
            rw [range_comp, Subtype.range_coe_subtype, ← hset]
            exact congrArg _ (by ext p; simp)))))
      Finset.univ
    simp only [mul_zero] at h
    exact h.of_homeomorph (Homeomorph.setCongr (by simp [inter_iUnion]))
  have hVo : IsOpen (⋃ i, range (T.circleTube i)) := isOpen_iUnion fun i => (hf i).isOpen_range
  obtain ⟨b, hb⟩ := HasEulerChar.exists_of_cover L.complement.isOpen hVo hcover
    Canon.hasEulerChar_sphereThree hI
  obtain rfl : b = 0 := by
    simpa using (hb.of_cover L.complement.isOpen hVo hcover hV hI).unique
      Canon.hasEulerChar_sphereThree
  exact (hb.of_homotopyEquiv T.exteriorHomotopyEquiv.symm).eulerCharacteristic_eq

/-- The exterior of a tube of a link of the 3-sphere is path connected. -/
theorem Tube.pathConnectedSpace_linkExterior (T : Tube L) : PathConnectedSpace T.exterior :=
  have := L.pathConnectedSpace_complement_sphere
  Function.Surjective.pathConnectedSpace
    (fun y => ⟨T.exteriorInclusion y, T.exteriorRetraction_exteriorInclusion y⟩)
    T.exteriorRetraction.continuous

end Knot

namespace Canon.IsFramedLinkTubes

variable {k : ℕ} {t : Fin k → Circle × ℂ → orientedSphereThree.carrier}

/-- The cores of framed tubes in the 3-sphere are the components of a link. -/
theorem exists_coreLink (h : IsFramedLinkTubes orientedSphereThree.orientation t) :
    ∃ L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k,
      ∀ i s, L i s = t i (Circle.exp s, 0) := by
  have hinj : ∀ i, Injective (t i) := fun i => (h.tube i).isOpenEmbedding.injective
  have hc : ∀ s, HasMFDerivAt 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (fun s => (Circle.exp s, (0 : ℂ))) s
      ((mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp s).prod 0) := fun s =>
    ((contMDiff_circleExp (m := ∞)).mdifferentiable (by simp) s).hasMFDerivAt.prodMk
      (hasMFDerivAt_const (0 : ℂ) s)
  refine ⟨{
    toFun := fun i s => t i (Circle.exp s, 0)
    contMDiff' := fun i => (h.tube i).isLocalDiffeomorph.contMDiff.comp
      (contMDiff_circleExp.prodMk contMDiff_const)
    periodic' := fun i s => congrArg (fun z => t i (z, (0 : ℂ))) (Circle.periodic_exp s)
    mfderiv_ne_zero' := fun i s h0 => ?_
    injective' := fun i j a b e => ?_ }, fun i s => rfl⟩
  · have hd : IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞
        (t i : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Circle.exp s, (0 : ℂ)) :=
      (h.tube i).isLocalDiffeomorph _
    have he := (hd.mdifferentiableAt (by simp)).hasMFDerivAt.comp s (hc s)
    let A : EuclideanSpace ℝ (Fin 1) × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (t i) (Circle.exp s, (0 : ℂ))
    let B : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp s
    have hA : Injective A :=
      (hd.mfderivToContinuousLinearEquiv (by simp)).injective
    have hB : Injective B :=
      ((Knot.isLocalDiffeomorphAt_circleExp s).mfderivToContinuousLinearEquiv (by simp)).injective
    have h1 : A (B 1, 0) = 0 := DFunLike.congr_fun (he.mfderiv.symm.trans h0) (1 : ℝ)
    exact one_ne_zero
      (hB ((congrArg Prod.fst (hA (h1.trans A.map_zero.symm))).trans B.map_zero.symm))
  · obtain rfl : i = j := by
      by_contra hij
      exact Set.disjoint_left.1 (h.disjoint hij) ⟨_, rfl⟩ ⟨_, e.symm⟩
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst (hinj i e))
    exact ⟨rfl, m, by linarith⟩

/-- What lies outside the open unit discs of framed tubes in the 3-sphere is a compact, path
connected, oriented smooth manifold of Euler characteristic zero, with a triangulation, whose
boundary consists of the boundary tori of the tubes. -/
theorem exists_orientedAtlas_exterior
    (h : IsFramedLinkTubes orientedSphereThree.orientation t) :
    CompactSpace ↥(⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ ∧
    PathConnectedSpace ↥(⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ ∧
    eulerCharacteristic ↥(⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ = 0 ∧
    Nonempty (GluedTriangulation ↥(⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ) ∧
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 3) ↥(⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ)
      (_ : IsManifold (𝓡∂ 3) ∞ ↥(⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ)
      (_ : ManifoldOrientation (𝓡∂ 3) ↥(⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ),
      ∀ x : ↥(⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ,
        x ∈ (𝓡∂ 3).boundary ↥(⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ ↔
          ∃ i, ∃ p, ‖p.2‖ = 1 ∧ t i p = x.1 := by
  obtain ⟨L, hL⟩ := h.exists_coreLink
  obtain ⟨T, hform, hT⟩ := L.exists_tube_exterior_eq_circleTubes t (Equiv.refl _)
    (fun i => (h.tube i).isLocalDiffeomorph) (fun i => (h.tube i).isOpenEmbedding.injective)
    h.disjoint fun i s => (hL i s).symm
  have hE : T.exterior = (⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ := by
    rw [hT]
    exact congrArg compl (iUnion_congr fun i => congrArg _ (by ext p; simp))
  have htube : ∀ i p, T.circleTube i p = t i p := fun i ⟨z, w⟩ => by
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    rw [T.circleTube_exp, hform]
    rfl
  obtain ⟨cs, hM, o, hbd⟩ := T.exists_orientedLinkAtlas
  have hc := isCompact_iff_compactSpace.1 T.isCompact_exterior
  simp only [htube] at hbd
  generalize (⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ = X at hE ⊢
  subst hE
  exact ⟨hc, T.pathConnectedSpace_linkExterior, T.eulerCharacteristic_linkExterior,
    @nonempty_gluedTriangulation _ _ _ hc cs hM, cs, hM, o, hbd⟩

end Canon.IsFramedLinkTubes

end
