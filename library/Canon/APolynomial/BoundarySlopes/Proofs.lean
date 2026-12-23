/-
Proof of the boundary slope theorem for the Newton polygon of the A-polynomial.
-/
import Canon.APolynomial.BoundarySlopes.Statements
import Canon.Bridge.Proofs.CharacterVariety.BoundaryCurves
import Canon.Bridge.Proofs.CharacterVariety.BoundarySlope
import Canon.Bridge.Proofs.CharacterVariety.NewtonSideLift
import Canon.Bridge.Proofs.CharacterVariety.Tree
import Canon.Bridge.Proofs.Knot.ExteriorAtlas
import Canon.Bridge.Proofs.Knot.ExteriorMarking
import Canon.Bridge.Proofs.Knot.TorusSlopeCurve
import Canon.Bridge.Proofs.Manifold3.EssentialSystem
import Canon.Lemmas.APolynomial.Knot
import Canon.Lemmas.Knot.ExteriorGroup
import Canon.Lemmas.Knot.TubeExteriorManifold
import Canon.Lemmas.Manifold.PuncturedTangentProduct
import Canon.Lemmas.Topology.SuperlevelComponent
import Canon.Other.Proofs.Lemmas.CharacterVariety.AssociatedSurface.OfAction
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.TorusBoundaryCircle
import Canon.Other.Proofs.Lemmas.Topology.FundamentalGroupFG

/-!
# The Newton polygon of the A-polynomial detects boundary slopes: proof
-/

noncomputable section

open Set Topology Metric
open scoped Manifold ContDiff
open Canon (Torus torusBaseClass)
open CharacterVariety (curveTrace liftIdeal liftPlace toFunctionField)

namespace APolynomial

/-- A surface of an action at a lift of an ideal point meets the boundary torus of the exterior of
a tube in slope curves `p / q`, when the peripheral classes of regular trace are the powers of the
class of the straight loop `(p, q)` and some class is not one of them. -/
theorem hasSlopeCurves_of_piecesFixVerticesAndEdges
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Knot.Tube K)
    [ChartedSpace (EuclideanHalfSpace 3) ↥T.exterior] [IsManifold (𝓡∂ 3) ∞ ↥T.exterior]
    [CompactSpace ↥T.exterior] {b : ↥T.exterior}
    (φ : Torus ≃ₜ Canon.manifoldBoundary 3 ↥T.exterior)
    (hφ : ∀ x : Torus, ((φ x : ↥T.exterior) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T 0 (Complex.arg (x.1 : ℂ), (x.2 : ℂ)))
    (F : C(Torus, ↥T.exterior)) (hF : ∀ x, F x = φ x) (η : Path (F 1) b)
    {P : Ideal (Canon.CharacterVariety.coordinateRing (FundamentalGroup ↥T.exterior b))}
    [P.IsPrime] {x : ValuationSubring P.ResidueField}
    {Q : Ideal (Canon.CharacterVariety.representationRing (FundamentalGroup ↥T.exterior b))}
    [Q.IsPrime] {y : ValuationSubring Q.ResidueField}
    (h : Canon.CharacterVariety.IsLift P x Q y) {S : Set ↥T.exterior}
    (hfix : Canon.CharacterVariety.PiecesFixVerticesAndEdges y
      (Canon.CharacterVariety.tautologicalRepresentation Q) S)
    (hS : Canon.IsSmoothTwoSidedSurface S) (hcomp : ¬ Canon.IsCompressibleSurface S)
    (hpar : ∀ z ∈ S, ¬ Canon.IsBoundaryParallel (connectedComponentIn S z))
    {p q : ℤ} (hpq : IsCoprime p q)
    (hgen : ∀ g, Canon.CharacterVariety.IsRegularAt P x
      (Canon.CharacterVariety.regularTraceFunction _
        (FundamentalGroup.fundamentalGroupMulEquivOfPath η (FundamentalGroup.map F 1 g))) →
      ∃ n : ℤ, torusBaseClass p q ^ n = g) :
    T.HasSlopeCurves (Subtype.val '' S) p q := by
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  have hirr := T.isIrreducible_exterior_other
  have hbd : Canon.manifoldBoundary 3 ↥T.exterior = Subtype.val ⁻¹' T.boundaryTorus 0 :=
    TopManifold.boundary_eq_other_of_chartedSpace.symm.trans T.boundary_exterior_knot
  refine ⟨?_, ?_⟩
  · rw [nonempty_iff_ne_empty]
    intro h0
    obtain ⟨g, hg⟩ : ∃ g, ¬ ∃ n : ℤ, torusBaseClass p q ^ n = g := by
      by_contra! hall
      obtain ⟨m, hm⟩ := hall (torusBaseClass 1 0)
      obtain ⟨n, hn⟩ := hall (torusBaseClass 0 1)
      rw [Canon.torusBaseClass_zpow] at hm hn
      obtain ⟨h1, h2⟩ := CharacterVariety.torusBaseClass_inj hm
      obtain ⟨h3, h4⟩ := CharacterVariety.torusBaseClass_inj hn
      have hmn : (m * p) * (n * q) = (m * q) * (n * p) := by ring
      rw [h1, h2, h3, h4] at hmn
      norm_num at hmn
    refine hg (hgen g (h.isRegularAt_map_of_forall_notMem hfix F η (fun t ht => ?_) g))
    refine eq_empty_iff_forall_notMem.1 h0 _ ⟨⟨F t, ht, rfl⟩, ?_⟩
    have := (φ t).2
    rw [← hF t, hbd] at this
    exact this
  · rintro _ ⟨⟨z, hzS, rfl⟩, hzT⟩
    have hzB : z ∈ Canon.manifoldBoundary 3 ↥T.exterior := by rw [hbd]; exact hzT
    obtain ⟨c, hc, hrange⟩ :=
      hS.isProperlyEmbeddedSurface.exists_boundary_circle (z := ⟨z, hzB⟩) hzS
    have hcS : ∀ u, (c u : ↥T.exterior) ∈ S := fun u =>
      connectedComponentIn_subset (Subtype.val ⁻¹' S) _ (hrange.subset ⟨u, rfl⟩)
    have h1 := hS.curveClass_ne_one hcomp hpar hirr ⟨φ.symm⟩ c hc.injective hcS
    -- the circle on the torus
    let c₀ : C(Circle, Torus) := (φ.symm : C(_, _)).comp c
    have hc₀ : ∀ u, φ (c₀ u) = c u := fun u => φ.apply_symm_apply _
    have hne : Canon.curveClass c₀ ≠ 1 := by
      intro h
      have key : ∀ G : C(Torus, Canon.manifoldBoundary 3 ↥T.exterior),
          G.comp c₀ = c → Canon.curveClass c = 1 := by
        intro G hG
        rw [← hG, Canon.curveClass, Canon.fundamentalGroup_map_comp]
        exact (congrArg (FundamentalGroup.map G (c₀ 1)) h).trans (map_one _)
      exact h1 (key φ (ContinuousMap.ext hc₀))
    let γ : Path (1 : Torus) (c₀ 1) := PathConnectedSpace.somePath _ _
    obtain ⟨n, hn⟩ := hgen _ (h.isRegularAt_map_curveClass hfix F η c₀
      (fun u => by rw [hF, hc₀]; exact hcS u) γ)
    have hprim := Canon.CharacterVariety.isPrimitiveClass_curveClass (Homeomorph.refl Torus) c₀
      (φ.symm.injective.comp hc.injective) γ hne
    have hcurve := T.isSlopeCurve_of_curveClass 0 hpq c₀ (φ.symm.injective.comp hc.injective) γ (by
      rcases hprim.2 _ n hn with rfl | rfl
      · exact Or.inl ((MulEquiv.symm_apply_eq _).1 (by rw [← hn, zpow_one]))
      · exact Or.inr ((MulEquiv.symm_apply_eq _).1 (by rw [← hn, zpow_neg_one])))
    convert hcurve using 1
    -- the component of the trace of the surface is the circle
    have hcc := Canon.CharacterVariety.preimage_connectedComponentIn_inter
      (B := Canon.manifoldBoundary 3 ↥T.exterior) (S := S) ⟨z, hzB⟩ hzS
    rw [← hrange] at hcc
    have himage : (Subtype.val '' S ∩ T.boundaryTorus 0 : Set _) =
        Subtype.val '' (S ∩ Canon.manifoldBoundary 3 ↥T.exterior) := by
      rw [hbd, image_inter_preimage]
    have hrg : (range fun u : Circle => T 0 (Complex.arg ((c₀ u).1 : ℂ), ((c₀ u).2 : ℂ))) =
        Subtype.val '' connectedComponentIn (S ∩ Canon.manifoldBoundary 3 ↥T.exterior) z := by
      have hsub : connectedComponentIn (S ∩ Canon.manifoldBoundary 3 ↥T.exterior) z ⊆
          range (Subtype.val : Canon.manifoldBoundary 3 ↥T.exterior → ↥T.exterior) := by
        rw [Subtype.range_coe]
        exact (connectedComponentIn_subset _ _).trans inter_subset_right
      rw [← image_preimage_eq_of_subset hsub, hcc, ← range_comp, ← range_comp]
      exact congrArg range (funext fun u => (hφ _).symm.trans (by rw [hc₀]; rfl))
    rw [hrg, himage]
    exact (IsEmbedding.subtypeVal.image_connectedComponentIn_eq _ _).symm

/-- **Boundary slopes from the Newton polygon of the A-polynomial.**

Route: as in Culler and Shalen (1983), §2, and Cooper, Culler, Gillet, Long and Shalen (1994),
Theorem 3.4.  A polynomial exists by `Knot.exists_isAPolynomial`.  The peripheral pair is the pair
of coordinate classes of the boundary torus by `Knot.Tube.exists_path_marking`.  A side gives an
ideal point of a curve of characters with a lift, at which the peripheral classes of regular trace
are the powers of the class of the slope, by
`CharacterVariety.exists_isLift_of_marked_isNewtonSide`.  A common eigenvector of the lifted
representation on the peripheral pair, over an algebraic closure, has eigenvalues that are a zero
of the polynomial, on the side after passing to the other eigenvector where needed, by
`CharacterVariety.exists_zero_mem_of_isNewtonSide`.  The exterior is irreducible by
`Knot.Tube.isIrreducible_exterior_other`, so the action on the tree gives a reduced surface by
`Canon.BassSerreTree.exists_reduced_surface`, an essential system by
`Canon.IsSmoothTwoSidedSurface.isEssentialSystem`.  It meets the torus by
`Canon.CharacterVariety.IsLift.isRegularAt_map_of_forall_notMem`, in circles of the slope by
`Knot.Tube.isSlopeCurve_of_curveClass`.  Departure: the ideal point is found on an ideal of the
universal algebras and then moved to the curves of characters and of representations. -/
theorem exists_isIdealPoint_hasBoundarySlope_of_isNewtonSide_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (T : Knot.Tube K) (hT : T.IsZeroFramed)
    (hT' : T.PreservesOrientation (Manifold.sphereOrientation 3)) (b : ↥T.exterior)
    (μ ℓ : FundamentalGroup ↥T.exterior b)
    (hμℓ : ∃ f : C(↥T.exterior, ↥K.complement),
      (∀ y : ↥T.exterior,
        ((f y : ↥K.complement) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = y) ∧
      Knot.IsPeripheralPair K (FundamentalGroup.map f b μ) (FundamentalGroup.map f b ℓ)) :
    (∃ A : MvPolynomial (Fin 2) ℤ, Knot.IsAPolynomial K A) ∧
      ∀ A : MvPolynomial (Fin 2) ℤ, Knot.IsAPolynomial K A →
        ∀ u v : ℤ × ℤ, A.IsNewtonSide u v →
          ∃ (C : AlgebraicSet.Curve
              (CharacterVariety.characterCoordinateRing (FundamentalGroup ↥T.exterior b)))
            (x' : AlgebraicSet.Place ℂ C.functionField)
            (D : AlgebraicSet.Curve
              (CharacterVariety.coordinateRing (FundamentalGroup ↥T.exterior b)))
            (y : AlgebraicSet.Place ℂ D.functionField) (F : Set ↥T.exterior),
            C.IsIdealPoint x' ∧
            (∀ i j : ℤ, CharacterVariety.curveTrace C (ℓ ^ i * μ ^ j) ∈ x'.ring ↔
              i * (v.2 - u.2) = j * (v.1 - u.1)) ∧
            (∃ (L : Type) (_ : Field L) (φ : C.functionField →+* L) (O : ValuationSubring L)
              (l m : L),
              O.comap φ = x'.ring ∧ l ≠ 0 ∧ m ≠ 0 ∧ MvPolynomial.aeval ![l, m] A = 0 ∧
              (∀ i j : ℤ, φ (CharacterVariety.curveTrace C (ℓ ^ i * μ ^ j)) =
                l ^ i * m ^ j + (l ^ i * m ^ j)⁻¹) ∧
              ∀ e ∈ A.support, l ^ ((e 0 : ℤ) - u.1) * m ^ ((e 1 : ℤ) - u.2) ∈ O ∧
                l ^ ((e 0 : ℤ) - v.1) * m ^ ((e 1 : ℤ) - v.2) ∈ O) ∧
            CharacterVariety.IsLift D y C x' ∧ D.IsIdealPoint y ∧
            Manifold3.IsEssentialSystem F ∧
            Manifold3.HasFixedVerticesAndEdges (BruhatTitsB.tree y.ring D.functionField) b
              (CharacterVariety.curveTautologicalRep D) F ∧
            Manifold3.IsPi1Injective F ∧
            ∃ p q : ℤ, T.HasBoundarySlope (Manifold.sphereOrientation 3) F p q ∧
              Slope.ofSegment (0, 0) (q, p) = Slope.ofSegment u v := by
  obtain ⟨f, hf, hp⟩ := hμℓ
  refine ⟨Knot.exists_isAPolynomial K, fun A hA u v hside => ?_⟩
  refine T.exists_exteriorAtlas.elim fun cs hM => ?_
  have : CompactSpace ↥T.exterior := isCompact_iff_compactSpace.1 T.isCompact_exterior
  have : Group.FG (FundamentalGroup ↥T.exterior b) :=
    Canon.fundamentalGroup_fg_of_isCompact (𝓡∂ 3) b
  have hA' : IsAPolynomial (FundamentalGroup ↥T.exterior b) ℓ μ A := by
    have h := (Knot.isAPolynomial_iff hp).1 hA
    obtain rfl : f = T.exteriorHomotopyEquiv.toFun := ContinuousMap.ext fun y => Subtype.ext (hf y)
    rw [← FundamentalGroup.mulEquivOfHomotopyEquiv_apply,
      ← FundamentalGroup.mulEquivOfHomotopyEquiv_apply] at h
    exact (IsAPolynomial.mulEquiv_iff _).1 h
  let φ : Torus ≃ₜ Canon.manifoldBoundary 3 ↥T.exterior :=
    T.boundaryTorusHomeomorph.trans
      (Homeomorph.setCongr TopManifold.boundary_eq_other_of_chartedSpace)
  let F : C(Torus, ↥T.exterior) :=
    ⟨fun x => (φ x : ↥T.exterior), continuous_subtype_val.comp φ.continuous⟩
  refine (T.exists_path_marking hT hT' f hf hp F fun x => rfl).elim fun η hη => ?_
  rw [← hη.1, ← hη.2] at hA'
  let ι : FundamentalGroup Torus 1 →* FundamentalGroup ↥T.exterior b :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPath η).toMonoidHom.comp
      (FundamentalGroup.map F 1)
  refine (CharacterVariety.exists_isLift_of_marked_isNewtonSide ι hA' hside).elim
    fun p h => h.elim fun q h => h.elim fun C h => h.elim fun x' h => h.elim fun D h => h.elim
      fun y h => ?_
  have hpq := h.1
  have hsl := h.2.1
  have hx' := h.2.2.1
  have hy := h.2.2.2.1
  have hiff := h.2.2.2.2.1
  have hij := h.2.2.2.2.2.1
  have hplace := h.2.2.2.2.2.2
  have hlift := hy.isLift_liftPlace
  have := hlift.isIdealPoint_lift.toIsSmoothModelPoint.isDiscreteValuationRing
  refine (Canon.BassSerreTree.exists_reduced_surface
    (Canon.CharacterVariety.tautologicalRepresentation (liftIdeal D)) hlift.isNontrivialAction
    (W₀ := ∅) { toFun := fun z hz => hz.elim, map_loop := fun z hz => hz.elim,
                map_path := fun z _ hz => hz.elim }
    (Or.inl rfl)).elim fun S hSS => ?_
  have hfix := hSS.1
  have hS := hSS.2.1
  have hne := hSS.2.2.1
  have hcomp := hSS.2.2.2.2.1
  have hinj := hSS.2.2.2.2.2.1
  have hred := hSS.2.2.2.2.2.2
  have hirr := T.isIrreducible_exterior_other
  have hpar := fun z hz => (hred z hz).2
  have hsph : ∀ z ∈ S,
      IsEmpty (connectedComponentIn S z ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    fun z hz => ⟨fun e => (hred z hz).1 ⟨e⟩ (hirr.2 _ ⟨e⟩ (hS.component z).isTwoSided)⟩
  have hprop : TopManifold.IsProperSubmanifold 3 2 S :=
    hS.isProperlyEmbeddedSurface.isProperSubmanifold
  let e : (liftIdeal D).ResidueField ≃+* D.functionField :=
    RingEquiv.ofBijective (toFunctionField D)
      ⟨(toFunctionField D).injective, CharacterVariety.toFunctionField_surjective D⟩
  refine ⟨C, x', D, y, S, hx', fun i j => by rw [← hη.1, ← hη.2]; exact hij i j,
    by rw [← hη.1, ← hη.2]; exact hplace, hy, hy.2.1,
    hS.isEssentialSystem hne hcomp hinj hsph hpar hirr T.isOrientableManifold_exterior,
    (Manifold3.hasFixedVerticesAndEdges_iff_piecesFixVerticesAndEdges (e := e)
      (fun _ => CharacterVariety.mem_liftPlace)
      (fun γ => CharacterVariety.map_tautologicalRepresentation D γ)
      T.isTopologicalManifold_exterior hprop).2 hfix,
    hinj, p, q, ⟨hT, hT', hprop,
      hasSlopeCurves_of_piecesFixVerticesAndEdges T φ (fun _ => rfl) F (fun _ => rfl) η hlift hfix
        hS hcomp hpar hpq fun g hg => (hiff g).1
          ((CharacterVariety.isRegularAt_regularTraceFunction_iff C x' _).1 hg)⟩, ?_⟩
  simp only [Slope.ofSegment, Slope.ofPair, sub_zero]
  by_cases h1 : v.1 - u.1 = 0
  · have h2 : v.2 - u.2 ≠ 0 := fun h2 => hside.1 (Prod.ext (by omega) (by omega))
    rw [h1, mul_zero] at hsl
    rw [if_pos ((mul_eq_zero.1 hsl).resolve_right h2), if_pos h1]
  · have hq : q ≠ 0 := by
      rintro rfl
      rw [zero_mul, eq_comm, mul_eq_zero, or_iff_left h1] at hsl
      subst hsl
      obtain ⟨a, c, hac⟩ := hpq
      simp at hac
    rw [if_neg hq, if_neg h1]
    refine congrArg _ ((div_eq_div_iff (Int.cast_ne_zero.2 hq) (Int.cast_ne_zero.2 h1)).2 ?_)
    exact_mod_cast hsl.symm.trans (mul_comm _ _)

end APolynomial
