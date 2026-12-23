/-
Every class of the first homology of a surface with boundary, with coefficients modulo two, is
carried by a smooth simple closed curve.
-/
import Canon.Lemmas.Checks.ArfLink.BandRoutes
import Canon.Lemmas.Checks.SurfaceCurves.EmbeddedCircle
import Canon.Lemmas.Checks.SurfaceCurves.Smoothing
import Canon.Lemmas.FloerApplications.Contact.BandedDisc.Type
import Canon.Lemmas.FundamentalGroup.DiscBands
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Canon.Lemmas.Manifold3.SolidTorusChart
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Lemmas.StatementNotions.OpenModuli.BoundaryCollars
import Canon.Lemmas.Surface.DiscClassification
import Canon.Topology.Knot.Seifert.ArfOfLink

/-!
# Simple closed curves and homology modulo two

On a compact connected oriented surface with boundary, every class of the first homology with
coefficients modulo two is carried by a smooth simple closed curve in the interior.  The surface is
a disc with bands, and the curve runs once through each band of the class.

## Main results

* `Checks.ArfLink.range_homologyMap_eq_of_range_eq`: simple closed curves with the same points have
  the same homology.
* `Checks.ArfLink.exists_simpleCurve_span`: the simple closed curve of a class.
-/

open Set Function FundamentalGroup SeifertArf Surface Surface.BandModel
open scoped Manifold ContDiff

noncomputable section

namespace Checks.ArfLink

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The homology class modulo two of an element of the fundamental group. -/
private abbrev loopClass (x : X) :
    Additive (FundamentalGroup X x) →+ AlgebraicTopology.singularHomology (ZMod 2) 1 X :=
  Hurewicz.loopClass (A₀ := ModuleCat.of (ZMod 2) (ULift.{0} (ZMod 2))) ULift.moduleEquiv x

/-- The map of the first homology of a composite. -/
theorem homologyMap_comp (g : C(Y, Z)) (f : C(X, Y)) :
    homologyMap (g.comp f) = homologyMap g ∘ₗ homologyMap f :=
  congrArg ModuleCat.Hom.hom (CategoryTheory.Functor.map_comp
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 1).obj
      (ModuleCat.of (ZMod 2) (ULift.{0} (ZMod 2)))) (TopCat.ofHom f) (TopCat.ofHom g))

/-- The map of the first homology of the identity. -/
theorem homologyMap_id : homologyMap (.id X) = LinearMap.id :=
  congrArg ModuleCat.Hom.hom (CategoryTheory.Functor.map_id
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 1).obj
      (ModuleCat.of (ZMod 2) (ULift.{0} (ZMod 2)))) (TopCat.of X))

/-- The first homology of a closed curve is spanned by the class of each loop that represents it. -/
theorem range_homologyMap_eq_span {x : X} {p : FundamentalGroup X x} {γ : C(Circle, X)}
    (h : RepresentsLoop p γ) :
    LinearMap.range (homologyMap γ) = Submodule.span (ZMod 2) {loopClass x (.ofMul p)} := by
  obtain ⟨q, hq⟩ := h
  let φ : ModuleCat.of (ZMod 2) (ULift.{0} (ZMod 2)) ≃ₗ[ZMod 2] ZMod 2 := ULift.moduleEquiv
  have h1 := Hurewicz.circleHomologyOneEquiv_loopClass φ 1 (circleClass (.id Circle))
  rw [Circle.fundamentalGroupEquiv_circleClass_id] at h1
  have h2 := (Hurewicz.loopClass_fundamentalGroupMulEquivOfPath φ q (.ofMul p)).symm
  have h3 := Hurewicz.loopClass_map φ γ 1 (.ofMul (circleClass (.id Circle)))
  set c := Hurewicz.loopClass φ 1 (.ofMul (circleClass (.id Circle))) with hc
  have h4 : (⊤ : Submodule (ZMod 2) _) = Submodule.span (ZMod 2) {c} := by
    refine (eq_top_iff.2 fun y _ => Submodule.mem_span_singleton.2
      ⟨Hurewicz.circleHomologyOneEquiv φ y, ?_⟩).symm
    refine (Hurewicz.circleHomologyOneEquiv φ).injective ?_
    rw [map_smul, h1]
    simp
  refine (LinearMap.range_eq_map _).trans
    ((congrArg (Submodule.map (homologyMap γ)) h4).trans ((Submodule.map_span _ _).trans ?_))
  refine (congrArg (Submodule.span (ZMod 2)) (image_singleton (f := homologyMap γ))).trans
    (congrArg (fun y => Submodule.span (ZMod 2) {y}) (h3.trans (Eq.trans ?_ h2.symm)))
  exact congrArg (fun y => Hurewicz.loopClass φ (γ 1) (.ofMul y)) hq.symm

/-- Homotopic curves have the same homology, and so have a curve and its inverse. -/
theorem range_homologyMap_eq {c c' : C(Circle, X)}
    (h : c.Homotopic c' ∨ c.Homotopic (c'.comp Circle.invMap)) :
    LinearMap.range (homologyMap c) = LinearMap.range (homologyMap c') := by
  have hc := representsLoop_circleClass c
  rw [range_homologyMap_eq_span hc]
  rcases h with h | h
  · rw [range_homologyMap_eq_span (hc.of_homotopic h)]
  · rw [range_homologyMap_eq_span ((hc.of_homotopic h).inv (γ' := c') fun z => by simp),
      ofMul_inv, map_neg, ← Set.neg_singleton, Submodule.span_neg]

/-- Simple closed curves with the same points have the same homology. -/
theorem range_homologyMap_eq_of_range_eq [T2Space X] {c c' : C(Circle, X)} (hc : Injective c)
    (hc' : Injective c') (h : range c = range c') :
    LinearMap.range (homologyMap c) = LinearMap.range (homologyMap c') :=
  range_homologyMap_eq (Circle.homotopic_or_homotopic_inv_of_range_eq hc hc' h)

/-- The curve of the disc with bands for a class of its first homology. -/
theorem exists_injective_loneCarrier {g n : ℕ} (hG : 0 < g + n)
    (y : AlgebraicTopology.singularHomology (ZMod 2) 1 ↥(loneCarrier g n)) :
    ∃ γ : C(Circle, ↥(loneCarrier g n)), Injective γ ∧
      LinearMap.range (homologyMap γ) = Submodule.span (ZMod 2) {y} := by
  have : PathConnectedSpace ↥(loneCarrier g n) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_loneCarrier g n)
  have ha : ((1, 0) : ℂ × ℝ) ∈ range disc := ⟨⟨1, by simp⟩, rfl⟩
  obtain ⟨ψ, Ψ, hmul, -, hC, hq, hψ⟩ :
      ∃ (ψ : FundamentalGroup ↥(loneCarrier g n) ⟨(1, 0), mem_union_left _ ha⟩ ≃*
          FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin n))
        (Ψ : ∀ a b : ↥(loneCarrier g n), Path a b →
          (FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin n))ᵐᵒᵖ),
        (∀ {a b c : ↥(loneCarrier g n)} (p : Path a b) (r : Path b c),
          Ψ _ _ (p.trans r) = Ψ _ _ p * Ψ _ _ r) ∧
        (∀ {a b : ↥(loneCarrier g n)} (p r : Path a b), p.Homotopic r → Ψ _ _ p = Ψ _ _ r) ∧
        (∀ {a b : ↥(loneCarrier g n)} (p : Path a b), (∀ t, (p t : ℂ × ℝ) ∈ range disc) →
          Ψ _ _ p = 1) ∧
        (∀ x (s : unitInterval) {a b : ↥(loneCarrier g n)} (p : Path a b),
          (∀ t, (p t : ℂ × ℝ) = loneBand g n x (s, t)) →
            Ψ _ _ p = MulOpposite.op (FreeGroup.of x)) ∧
        ∀ l, ψ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) = (Ψ _ _ l).unop :=
    FundamentalGroup.exists_mulEquiv_freeGroup_of_disc_bands (isCompact_range disc.continuous)
      isSimplyConnected_range_disc (loneBand g n) (injective_loneBand g n)
      (fun _ _ h => disjoint_range_loneBand g n h) (range_loneBand_inter_range_disc g n) ha
  let a : ↥(loneCarrier g n) := ⟨(1, 0), mem_union_left _ ha⟩
  -- the class of a word in the bands
  let f : Additive (FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin n)) →+
      AlgebraicTopology.singularHomology (ZMod 2) 1 ↥(loneCarrier g n) :=
    (loopClass a).comp ψ.symm.toMonoidHom.toAdditive
  let v : (Fin g ⊕ Fin g) ⊕ Fin n →
      AlgebraicTopology.singularHomology (ZMod 2) 1 ↥(loneCarrier g n) := fun x =>
    f (.ofMul (.of x))
  have hf : ∀ w, f (.ofMul w) ∈ Submodule.span (ZMod 2) (range v) := fun w => by
    induction w using FreeGroup.induction_on with
    | C1 => exact (map_zero f).symm ▸ zero_mem _
    | of x => exact Submodule.subset_span ⟨x, rfl⟩
    | inv_of x h => exact ofMul_inv (FreeGroup.of x) ▸ (map_neg f _).symm ▸ neg_mem h
    | mul x y hx hy => exact ofMul_mul x y ▸ (map_add f _ _).symm ▸ add_mem hx hy
  have hy : y ∈ Submodule.span (ZMod 2) (range v) := by
    let L := Hurewicz.hurewiczLinearEquiv (A₀ := ModuleCat.of (ZMod 2) (ULift.{0} (ZMod 2)))
      ULift.moduleEquiv a
    obtain ⟨t, rfl⟩ := L.surjective y
    induction t using TensorProduct.induction_on with
    | zero => exact (map_zero L).symm ▸ zero_mem _
    | tmul r b =>
      obtain ⟨p, rfl⟩ : ∃ p, b = Additive.ofMul (Abelianization.of p) :=
        (QuotientGroup.mk_surjective (Additive.toMul b)).imp fun p hp =>
          congrArg Additive.ofMul hp.symm
      have h := hf (ψ p)
      have h' : f (.ofMul (ψ p)) = loopClass a (.ofMul p) :=
        congrArg (fun q => loopClass a (.ofMul q)) (ψ.symm_apply_apply p)
      exact (Hurewicz.hurewiczLinearEquiv_tmul _ a r p).symm ▸ Submodule.smul_mem _ r (h' ▸ h)
    | add s t hs ht => exact (map_add L s t).symm ▸ add_mem hs ht
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).1 hy
  obtain ⟨p, hp, hpv⟩ := exists_isSimpleClosed_loneCarrier hG
    (fun a b p => f (.ofMul (Ψ a b p).unop)) (fun p r => by
      rw [hmul, MulOpposite.unop_mul, ofMul_mul, map_add, add_comm])
    (fun p hp => by rw [hC p hp, MulOpposite.unop_one, ofMul_one, map_zero]) v
    (fun x _ _ p hp => by rw [hq x 1 p hp]; rfl) {x | c x = 1} (o := a) rfl
  obtain ⟨γ, hγ⟩ := exists_circleMap p
  refine ⟨γ, hp.injective hγ, (range_homologyMap_eq_span (representsLoop_fromPath p γ hγ)).trans
    (congrArg (fun y => Submodule.span (ZMod 2) {y}) ?_)⟩
  have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rw [← hc]
  refine Eq.trans ?_
    (hpv.trans ((Finset.sum_filter _ _).trans (Finset.sum_congr rfl fun x _ => ?_)))
  · rw [← hψ p]
    exact congrArg (fun q => loopClass a (.ofMul q)) (ψ.symm_apply_apply _).symm
  · rcases h01 (c x) with h | h <;> simp [h]

variable {S : Type} [TopologicalSpace S] [T2Space S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]

/-- A simple closed curve of an oriented surface has the homology of a smooth one that runs in the
interior. -/
theorem exists_smooth_range_homologyMap_eq (o : Manifold.Orientation (𝓡∂ 2) S) {γ : C(Circle, S)}
    (hγ : Injective γ) :
    ∃ C : C(Circle, S), (ContMDiff (𝓡 1) (𝓡∂ 2) ∞ C ∧ Injective C ∧
        ∀ z, Injective (mfderiv (𝓡 1) (𝓡∂ 2) C z)) ∧ (∀ z, (𝓡∂ 2).IsInteriorPoint (C z)) ∧
      LinearMap.range (homologyMap C) = LinearMap.range (homologyMap γ) := by
  -- push the curve into the interior
  obtain ⟨φ, hφ, hφ0, hφi, hφK⟩ := Manifold.exists_inward_push (I := 𝓡∂ 2)
    (isCompact_range γ.continuous)
  have hφc : Continuous fun p : ℝ × S => φ p.1 p.2 := hφ.continuous
  let F : C(unitInterval × Circle, S) := ⟨fun p => φ p.1 (γ p.2), hφc.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk (γ.continuous.comp continuous_snd))⟩
  let γ₁ : C(Circle, S) := F.comp (.prodMk (.const _ 1) (.id _))
  have h₁ : γ.Homotopic γ₁ := ⟨⟨F, fun z => hφ0 _, fun z => rfl⟩⟩
  have hi₁ : Injective γ₁ := (hφi 1).1.comp hγ
  -- make it smooth
  obtain ⟨D, hD, -, hDi, -⟩ := Checks.exists_isSmoothSimpleClosedCurve_isotopic o (n := 1)
    (c := fun _ => range γ₁)
    (fun _ => ⟨γ₁, (γ₁.continuous.isClosedEmbedding hi₁).isEmbedding, rfl⟩)
    (fun _ => by
      rintro _ ⟨z, rfl⟩
      exact hφK 1 one_pos _ ⟨z, rfl⟩) fun i j hij => (hij (Subsingleton.elim i j)).elim
  obtain ⟨h, hh, h0, -, h1⟩ := hDi 0
  obtain ⟨f, hf, hfi, hfD⟩ := Checks.isSmoothSimpleClosedCurve_iff_isSmoothEmbedding.1 (hD 0)
  let G : C(unitInterval × Circle, S) := ⟨fun p => h p.1 (γ₁ p.2),
    hh.comp (continuous_fst.prodMk (γ₁.continuous.comp continuous_snd))⟩
  let γ₂ : C(Circle, S) := G.comp (.prodMk (.const _ 1) (.id _))
  have h₂ : γ₁.Homotopic γ₂ := ⟨⟨G, fun z => by simp [G, h0], fun z => rfl⟩⟩
  have hr : range f = range γ₂ := by
    rw [hfD, ← h1, ← range_comp]
    rfl
  refine ⟨⟨f, hf.isEmbedding.continuous⟩, ⟨hf.isImmersion.contMDiff, hf.isEmbedding.injective,
    fun z => (hf.isImmersion.isImmersionAt z).mfderiv_injective (by simp)⟩, hfi, ?_⟩
  rw [range_homologyMap_eq (.inl h₁), range_homologyMap_eq (.inl h₂)]
  exact range_homologyMap_eq_of_range_eq hf.isEmbedding.injective ((h 1).injective.comp hi₁) hr

/-- **Every class modulo two is carried by a simple closed curve.**  On a compact connected oriented
surface with boundary, some smooth simple closed curve in the interior represents a given class of
the first homology with coefficients modulo two. -/
theorem exists_simpleCurve_span [CompactSpace S] [ConnectedSpace S]
    (o : Manifold.Orientation (𝓡∂ 2) S) (hb : ((𝓡∂ 2).boundary S).Nonempty)
    (x : AlgebraicTopology.singularHomology (ZMod 2) 1 S) :
    ∃ C : C(Circle, S), (ContMDiff (𝓡 1) (𝓡∂ 2) ∞ C ∧ Injective C ∧
        ∀ z, Injective (mfderiv (𝓡 1) (𝓡∂ 2) C z)) ∧ (∀ z, (𝓡∂ 2).IsInteriorPoint (C z)) ∧
      LinearMap.range (homologyMap C) = Submodule.span (ZMod 2) {x} := by
  obtain ⟨g, hg⟩ := FarFloer.Contact.exists_isOfType_of_orientation o
  have := StatementNotions.OpenModuli.finite_connectedComponents_boundary (S := S)
  have : Nonempty (ConnectedComponents ((𝓡∂ 2).boundary S)) := hb.to_subtype.map (↑)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.card_pos (α := ConnectedComponents ((𝓡∂ 2).boundary S))).ne'
  rw [hn] at hg
  obtain ⟨γ, hγ, hγx⟩ : ∃ γ : C(Circle, S), Injective γ ∧
      LinearMap.range (homologyMap γ) = Submodule.span (ZMod 2) {x} := by
    rcases Nat.eq_zero_or_pos (g + n) with h | h
    · obtain ⟨rfl, rfl⟩ : g = 0 ∧ n = 0 := by omega
      obtain ⟨e₀⟩ := hg.nonempty_homeomorph_closedBall
      let e := e₀.trans Manifold3.complexClosedBallHomeomorph.symm
      have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
        (convex_closedBall 0 1).contractibleSpace ⟨0, by simp⟩
      have : SimplyConnectedSpace S := e.toHomotopyEquiv.simplyConnectedSpace_iff.2 inferInstance
      have : Subsingleton (AlgebraicTopology.singularHomology (ZMod 2) 1 S) :=
        Hurewicz.subsingleton_homology_one_of_simplyConnectedSpace
          (A₀ := ModuleCat.of (ZMod 2) (ULift.{0} (ZMod 2))) ULift.moduleEquiv
      refine ⟨⟨fun z => e.symm ⟨z, mem_closedBall_zero_iff.2 (Circle.norm_coe z).le⟩, by fun_prop⟩,
        fun z w h => ?_, Subsingleton.elim _ _⟩
      exact Circle.ext (congrArg Subtype.val (e.symm.injective h) :)
    · obtain ⟨e⟩ := Surface.nonempty_homeomorph_of_isOfType hg
        (isMarked_loneCarrier_outerChain h).isOfType
      obtain ⟨γ, hγ, hγy⟩ := exists_injective_loneCarrier h (homologyMap ⟨e, e.continuous⟩ x)
      refine ⟨.comp ⟨e.symm, e.symm.continuous⟩ γ, e.symm.injective.comp hγ, ?_⟩
      rw [homologyMap_comp, LinearMap.range_comp, hγy, Submodule.map_span, image_singleton,
        ← LinearMap.comp_apply, ← homologyMap_comp]
      have h1 : ContinuousMap.comp ⟨e.symm, e.symm.continuous⟩ ⟨e, e.continuous⟩ = .id S :=
        ContinuousMap.ext e.symm_apply_apply
      rw [h1, homologyMap_id, LinearMap.id_apply]
  obtain ⟨C, hC, hCi, hCγ⟩ := exists_smooth_range_homologyMap_eq o hγ
  exact ⟨C, hC, hCi, hCγ.trans hγx⟩

end Checks.ArfLink
