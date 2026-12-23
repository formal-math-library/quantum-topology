/-
The surgery on the unknot with framing `0` as a closed decorated cobordism.
-/
import Canon.CGP.ZInvariant
import Canon.Lemmas.AlgebraicTopology.RelativeForget
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.CGP.DiffeomorphicEquivalence
import Canon.Lemmas.CGP.EmptyCobordism
import Canon.Lemmas.CGP.RoundAnnulusValue
import Canon.Lemmas.CGP.RoundLinkClass
import Canon.Lemmas.CGP.SphereGraphMap
import Canon.Lemmas.CGP.SphereUnknot
import Canon.Lemmas.Inertia.Basic
import Canon.Lemmas.Manifold.Orientation.OpensTop
import Canon.Lemmas.Manifold3.SurgeryMapClosed
import Canon.Lemmas.RibbonGraph.InManifoldFigure
import Canon.Lemmas.RibbonGraph.VoidComplement
import Canon.Lemmas.SingularHomology.Betti
import Canon.Lemmas.SingularHomology.HurewiczCovering

/-!
# The surgery on the unknot with framing `0` as a closed decorated cobordism

The result of the surgery on the round circle of the 3-sphere framed by its vertical push-offs is
a closed connected oriented 3-manifold with first Betti number `1`, the product `S² × S¹` of the
literature.  With the graph without ribbons and a class which is the class of `α`, `α` not an
integer, on the meridians of the circle, it is a closed decorated cobordism.

## Main results

* `AlgebraicTopology.bettiNumber_one_of_abelianization_mulEquiv_int`: a path-connected space
  with infinite cyclic abelianised fundamental group has first Betti number `1`.
* `CGP.DecoratedCobordism.exists_ofVoidClosed`: a closed connected bordism with the graph without
  ribbons and a class which is not integral, as a decorated cobordism.
* `CGP.exists_isSurgeryValue_roundSurgery`: the manifold, with its value of `N`.
* `CGP.DecoratedCobordism.exists_isValue_roundSurgery`: the decorated cobordism, with its value
  of `Z`.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 RibbonGraphB CategoryTheory Metric Set

noncomputable section

universe u

/-- A path-connected space whose abelianised fundamental group is infinite cyclic has first
Betti number `1`. -/
theorem AlgebraicTopology.bettiNumber_one_of_abelianization_mulEquiv_int (X : Type u)
    [TopologicalSpace X] [PathConnectedSpace X] (x : X)
    (e : Abelianization (FundamentalGroup X x) ≃* Multiplicative ℤ) : bettiNumber 1 X = 1 := by
  let h := (Hurewicz.hurewiczAddEquiv (B₀ := ModuleCat.of ℤ (ULift.{u} ℤ)) ULift.moduleEquiv
    x).symm.trans (MulEquiv.toAdditive e)
  have h' := bettiNumber_eq_finrank_of_linearEquiv (X := X) (n := 1)
    (h.trans (AddEquiv.additiveMultiplicative ℤ)).toIntLinearEquiv
  rw [h', Module.finrank_self, Nat.cast_one]

namespace CGP

/-- An oriented 3-manifold charted over the half-space, closed, connected, with first Betti
number `1`, with a surgery presentation of its graph without ribbons by the round annulus, and
with a class that is `a` on a closed curve and on the meridians of the annulus. -/
theorem exists_isSurgeryValue_roundSurgery {r : ℕ} [NeZero r] (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r)
    {α : ℂ} (hα : ∀ n : ℤ, α ≠ n) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : CompactSpace M)
      (_ : ConnectedSpace M) (_ : ChartedSpace (EuclideanHalfSpace (2 + 1)) M)
      (_ : IsManifold (𝓡∂ (2 + 1)) ∞ M) (_ : BoundarylessManifold (𝓡∂ (2 + 1)) M)
      (o : Manifold.Orientation (𝓡∂ (2 + 1)) M)
      (w : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1),
      bettiNumber 1 M = 1 ∧
        (∃ (y : M) (γ : Path y y), singularCohomologyB.evalLoop ℤ
          (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) γ w = ((α : ℂ) : ℂ ⧸ _)) ∧
        ∃ ι : C(↥((InManifold.void (o.restrictOpens ⊤) :
            InManifold (WeightModuleB r) _).support)ᶜ, M),
          (∀ y, ι y = y.1.1) ∧
          IsSurgeryValue r (InManifold.void (o.restrictOpens ⊤) : InManifold (WeightModuleB r) _)
            (singularCohomologyB.map ℤ _ 1 ι w)
            (∑ k ∈ weightSet r, modifiedDim r (α + k) ^ 2) := by
  have hint : ∀ k : ℤ, ((α : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ≠ ((k : ℂ) : ℂ ⧸ _) := by
    intro k hk
    rw [QuotientAddGroup.eq] at hk
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 hk
    rw [zsmul_eq_mul] at hm
    exact hα (k - 2 * m) (by push_cast; linear_combination hm)
  obtain ⟨M₀, _, _, _, o₀, φ, T₀, hT₀, hP₀⟩ :=
    exists_isSurgeryPresentation_roundLinkTube (typicalModule r α)
  obtain ⟨w₀, hw₀⟩ := exists_class_of_isSurgeryMap_roundLinkTube hP₀.1 (typicalModule r α)
    ((α : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
  have hpc : PathConnectedSpace M₀ :=
    ((Manifold3.isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ _ _ _).2
      ⟨φ, hP₀.1⟩).pathConnectedSpace_of_sphere
  set M := Manifold.OverHalfSpace (2 + 1) M₀
  let ψ : M₀ ≃ₘ^∞⟮𝓡 (2 + 1), 𝓡∂ (2 + 1)⟯ M := Manifold.OverHalfSpace.diffeomorph (2 + 1) M₀ ∞
  let o := Manifold.OverHalfSpace.orientation (2 + 1) o₀
  have hψ : o₀.Preserves o ψ := Manifold.ModelChange.preserves_equiv _ _ o₀
  have hmap : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) roundLinkTube 0 1 o
      (fun y => ψ (φ y)) := hP₀.1.comp_diffeomorph ψ hψ
  have hT2 : T2Space M := hmap.1
  have hcpt : CompactSpace M := hmap.compactSpace_of_halfSpace
  have hpcM : PathConnectedSpace M := ψ.surjective.pathConnectedSpace ψ.continuous
  -- the class and the presentation
  let f : C(M, M₀) := ⟨ψ.symm, ψ.symm.continuous⟩
  let w := singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f w₀
  let Φ := Manifold.diffeomorphOpensTop (𝓡∂ (2 + 1)) M ∞
  have hTe : (T₀.mapDiffeomorph ψ hψ).mapDiffeomorph Φ o.preserves_diffeomorphOpensTop =
      InManifold.void (o.restrictOpens ⊤) := by
    refine InManifold.eq_of_support_eq_empty ?_ (InManifold.void_support _)
    rw [InManifold.mapDiffeomorph_support, InManifold.mapDiffeomorph_support, hT₀]
    simp
  have hP : IsSurgeryPresentation roundLinkTube (fun y => Φ (ψ (φ y)))
      (Diagram.roundAnnulus (typicalModule r α) true) (fun _ => (0 : Fin 1))
      (InManifold.void (o.restrictOpens ⊤)) :=
    hTe ▸ (hP₀.comp_diffeomorph ψ hψ).comp_diffeomorph Φ o.preserves_diffeomorphOpensTop
  let T : InManifold (WeightModuleB r) (o.restrictOpens ⊤) := InManifold.void _
  let ι : C(↥(T.support)ᶜ, M) := ⟨fun y => y.1.1, by fun_prop⟩
  have hval : ∀ (ρ : Fin 1) (p u v : ℝ × ℝ × ℝ),
      (Diagram.roundAnnulus (typicalModule r α) true).IsMeridianDisc ρ p u v →
      ∀ μ : C(Circle, ↥(T.support)ᶜ),
        (∀ z : Circle, ((μ z : ↥(⊤ : TopologicalSpace.Opens M)) : ↥(⊤ : TopologicalSpace.Opens M)) =
          Φ (ψ (φ (sphereChart (p + (z : ℂ).re • u + (z : ℂ).im • v))))) →
        singularCohomologyB.evalLoop ℤ _ (FundamentalGroup.circleLoop μ)
          (singularCohomologyB.map ℤ _ 1 ι w) = ((α : ℂ) : ℂ ⧸ _) := by
    intro ρ p u v hd μ hμ
    rw [singularCohomologyB.evalLoop_map, singularCohomologyB.evalLoop_map]
    refine hw₀ ρ p u v hd ((f.comp ι).comp μ) fun z => ?_
    show ψ.symm ((μ z).1.1) = _
    rw [hμ z]
    exact ψ.symm_apply_apply _
  refine ⟨M, inferInstance, hT2, hcpt, inferInstance, inferInstance, inferInstance,
    inferInstance, o, w, ?_, ?_, ι, fun _ => rfl, ?_⟩
  · obtain ⟨x⟩ := (inferInstance : Nonempty M₀)
    obtain ⟨e⟩ := nonempty_abelianization_mulEquiv_int_of_isSurgeryMap_roundLinkTube hP₀.1 x
    rw [bettiNumber_eq_of_homotopyEquiv 1 ψ.toHomeomorph.symm.toHomotopyEquiv]
    exact bettiNumber_one_of_abelianization_mulEquiv_int M₀ x e
  · -- the boundary of one meridian disc
    have hd := Diagram.isMeridianDisc_roundAnnulus (typicalModule r α) true (0 : Fin 1)
    have hmem : ∀ z : Circle, sphereChart ((1 / 4, 1 / 2, 1 / 2) +
        (z : ℂ).re • ((1 / 8, 0, 0) : ℝ × ℝ × ℝ) +
        (z : ℂ).im • ((0, 0, outward true * (1 / 8)) : ℝ × ℝ × ℝ)) ∈ roundLink.complement := by
      intro z
      refine sphereChart_mem_complement_roundLink fun hq => ?_
      have hz : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
        have h1 := Circle.normSq_coe z
        rw [Complex.normSq_apply] at h1
        rw [sq, sq]
        exact h1
      obtain ⟨s, -, -, hd', -⟩ := hd
      have h0 := hd' _ _ hz.le (by rw [Diagram.roundAnnulus_support]; exact hq)
      rw [h0.1, h0.2] at hz
      norm_num at hz
    obtain ⟨-, -, h, r', s', he, -⟩ := hP₀.1
    let μ₀ : C(Circle, M₀) := ⟨fun z => φ (sphereChart ((1 / 4, 1 / 2, 1 / 2) +
        (z : ℂ).re • ((1 / 8, 0, 0) : ℝ × ℝ × ℝ) +
        (z : ℂ).im • ((0, 0, outward true * (1 / 8)) : ℝ × ℝ × ℝ))),
      he.continuous.comp ((continuous_sphereChart.comp (by fun_prop)).subtype_mk hmem)⟩
    refine ⟨_, (FundamentalGroup.circleLoop μ₀).map ψ.continuous, ?_⟩
    rw [show singularCohomologyB.evalLoop ℤ _ ((FundamentalGroup.circleLoop μ₀).map ψ.continuous) w =
      singularCohomologyB.evalLoop ℤ _ (FundamentalGroup.circleLoop μ₀) w₀ by
        rw [singularCohomologyB.evalLoop_map]
        exact singularCohomologyB.evalLoop_congr _ _ (fun t => ψ.symm_apply_apply _) _]
    exact hw₀ _ _ _ _ hd μ₀ fun _ => rfl
  · refine ⟨h4, fun e _ _ μ hμ =>
      absurd hμ (InManifold.not_isMeridian_of_strands_eq_empty rfl e μ),
      1, roundLink, roundLinkTube, _, _, fun _ => (0 : Fin 1), fun _ => ((α : ℂ) : ℂ ⧸ _),
      fun _ => α, _, ⟨⟨hP, hval⟩, Or.inl ⟨one_ne_zero, fun _ => hint⟩⟩, fun _ => rfl,
      isKirbyColouredValue_roundAnnulus hr hα _ (0 : Fin 1), ?_⟩
    have hB : roundLink.linkingMatrix (fun i => (roundLinkTube.corePair i).sphereLinkingNumber 0 1)
        = 0 := by
      ext i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp [Knot.Link.linkingMatrix, sphereLinkingNumber_corePair_roundLinkTube]
    have e : (0 : Matrix (Fin 1) (Fin 1) ℤ).map (Int.cast : ℤ → ℝ) =
        Matrix.diagonal fun _ => (0 : ℝ) := by
      ext i j
      fin_cases i; fin_cases j
      simp
    rw [hB, surgeryNormalization, e, Matrix.posInertia_diagonal, Matrix.negInertia_diagonal]
    simp

namespace DecoratedCobordism

variable {r : ℕ} [NeZero r]

/-- A closed connected oriented 3-manifold with the graph without ribbons, minus a class `w`
which is not integral on some closed curve and a weight, is a decorated cobordism, and each
value `v` of `N` on the manifold with the class `w` gives the value `δ ^ n η λ ^ b₁ v`. -/
theorem exists_ofVoidClosed (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace (2 + 1)) M]
    [IsManifold (𝓡∂ (2 + 1)) ∞ M] [BoundarylessManifold (𝓡∂ (2 + 1)) M]
    (o : Manifold.Orientation (𝓡∂ (2 + 1)) M)
    (w : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
    {y : M} (γ : Path y y) (hγ : ∀ k : ℤ,
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) γ w ≠
        ((k : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
    (ι : C(↥((InManifold.void (o.restrictOpens ⊤) :
        InManifold (WeightModuleB r) _).support)ᶜ, M)) (hι : ∀ z, ι z = z.1.1) (n : ℤ) :
    ∃ X : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r),
      X.graph.support = ∅ ∧ X.weight = n ∧
      bettiNumber 1 X.toBordismB.carrier = bettiNumber 1 M ∧
      ∀ v, 2 ≤ r → ¬ 4 ∣ r →
        IsTripleValue (InManifold.void (o.restrictOpens ⊤) : InManifold (WeightModuleB r) _)
          (singularCohomologyB.map ℤ _ 1 ι w) v →
        X.IsValue ((lambda r * deltaPlus r) ^ n *
          (eta r * lambda r ^ (bettiNumber 1 M).toNat * v)) := by
  let W : BordismB (DecoratedSurface.empty r).surface (DecoratedSurface.empty r).surface :=
    BordismB.ofClosed M o
  have : ConnectedSpace W.carrier := inferInstanceAs (ConnectedSpace M)
  let E := DecoratedSurface.empty r
  let G : CobordismGraph (S := E) (S' := E) W :=
    CobordismGraph.void E.marks_eq_empty_of_isEmpty E.marks_eq_empty_of_isEmpty W
  have hsupp : G.support = ∅ := CobordismGraph.support_void _ _ W
  let j : C(↥(G.support)ᶜ, M) := ⟨Subtype.val, continuous_subtype_val⟩
  have hbase : G.basePoints = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    rcases hx with ⟨p, -, -⟩ | ⟨p, -, -⟩ <;> exact isEmptyElim p
  obtain ⟨c, hc⟩ := relativeCohomology.exists_forget_eq hbase 1
    (-singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 j w)
  let γ' : Path (⟨y, by rw [hsupp]; exact notMem_empty _⟩ : ↥(G.support)ᶜ)
      ⟨y, by rw [hsupp]; exact notMem_empty _⟩ :=
    { toFun := fun t => ⟨γ t, by rw [hsupp]; exact notMem_empty _⟩
      continuous_toFun := γ.continuous.subtype_mk fun t => by rw [hsupp]; exact notMem_empty _
      source' := Subtype.ext γ.source
      target' := Subtype.ext γ.target }
  let X : DecoratedCobordism E E :=
    { toBordismB := W
      graph := G
      cohomologyClass := c
      restrict_in := ⟨⟨fun x => isEmptyElim x.1, continuous_of_discreteTopology⟩,
        fun x _ => isEmptyElim x.1, fun x => isEmptyElim x.1,
        (subsingleton_relativeCohomology_of_isEmpty ℤ _ _ _ 1).elim _ _⟩
      restrict_out := ⟨⟨fun x => isEmptyElim x.1, continuous_of_discreteTopology⟩,
        fun x _ => isEmptyElim x.1, fun x => isEmptyElim x.1,
        (subsingleton_relativeCohomology_of_isEmpty ℤ _ _ _ 1).elim _ _⟩
      compatible := fun ρ => ρ.elim0
      weight := n
      admissible := fun x _ => Or.inl ⟨_, γ',
        by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ _, fun k hk => by
          rw [← singularCohomologyB.evalLoop_forget, hc, map_neg, singularCohomologyB.evalLoop_map,
            neg_eq_iff_eq_neg] at hk
          refine hγ (-k) ?_
          rw [Int.cast_neg, QuotientAddGroup.mk_neg, ← hk]
          exact singularCohomologyB.evalLoop_congr γ (γ'.map j.continuous) (fun t => rfl) w⟩ }
  refine ⟨X, hsupp, rfl, rfl, fun v hr h4 hv => ⟨hr, h4, 1, fun _ => ⊤, fun _ => v,
    fun _ => isConnected_univ (α := W.carrier),
    fun i i' hii' => absurd (Subsingleton.elim i i') hii', iUnion_const _, fun _ => ?_, ?_⟩⟩
  · refine ⟨o.restrictOpens ⊤, InManifold.void _, singularCohomologyB.map ℤ _ 1 ι w,
      o.restrictOpens_preserves ⊤, ?_, ⟨⟨fun z => ⟨z.1.1, fun h => by rw [hsupp] at h; exact h⟩,
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩, fun _ => rfl, ?_⟩, hv⟩
    · refine ManifoldFigure.IsSame.of_eq ?_
      show ManifoldFigure.map Subtype.val
        (InManifold.void (o.restrictOpens ⊤) : InManifold (WeightModuleB r) _).figure =
        G.figure.part _
      rw [InManifold.figure_eq_empty_of_support_eq_empty _ (InManifold.void_support _),
        CobordismGraph.figure_void]
      simp [ManifoldFigure.map, ManifoldFigure.part]
      rfl
    · rw [hc, map_neg]
      congr 1
      rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
      congr 2
      ext z
      exact (hι z).symm
  · rw [pow_one, Fin.prod_univ_one]
    rfl

/-- **A closed decorated cobordism with first Betti number `1`.**  For `r ≥ 2` not divisible by
`4` and `α` not an integer, the surgery on the unknot with framing `0`, without graph, with a
class that is minus the class of `α` on a meridian of the unknot and with the weight `n`, has
the value `δ ^ n η λ ∑_{k ∈ H_r} d(α + k)²` of `Z`. -/
theorem exists_isValue_roundSurgery (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r) {α : ℂ}
    (hα : ∀ n : ℤ, α ≠ n) (n : ℤ) :
    ∃ X : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r),
      X.graph.support = ∅ ∧ X.weight = n ∧ bettiNumber 1 X.toBordismB.carrier = 1 ∧
      X.IsValue ((lambda r * deltaPlus r) ^ n *
        (eta r * lambda r * ∑ k ∈ weightSet r, modifiedDim r (α + k) ^ 2)) := by
  obtain ⟨M, _, _, _, _, _, _, _, o, w, hb, ⟨y, γ, hγ⟩, ι, hι, hv⟩ :=
    exists_isSurgeryValue_roundSurgery hr h4 hα
  obtain ⟨X, hX, hn, hbX, hval⟩ := exists_ofVoidClosed M o w γ (fun k hk => by
    rw [hγ, QuotientAddGroup.eq] at hk
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 hk
    rw [zsmul_eq_mul] at hm
    exact hα (k - 2 * m) (by push_cast; linear_combination hm)) ι hι n
  refine ⟨X, hX, hn, hbX.trans hb, ?_⟩
  have h := hval _ hr h4 (Or.inl hv)
  rwa [hb, map_one, pow_one] at h

end DecoratedCobordism

end CGP

end
