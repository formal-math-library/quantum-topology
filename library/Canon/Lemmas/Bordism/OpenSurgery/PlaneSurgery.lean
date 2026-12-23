/-
Surgery along circles by punctured planes.
-/
import Canon.Lemmas.Bordism.OpenSurgery.PuncturedPlane
import Canon.Lemmas.Bordism.OpenSurgery.Tube
import Canon.Lemmas.Manifold.DiscreteProd
import Canon.Lemmas.Manifold.Orientation.Inversion

/-!
# Surgery along circles by punctured planes

For every `i` of a finite family let `d i + 1` tubes of circles in a closed oriented 3-manifold
be given, and let a map restrict to them as one map of the solid torus composed with the power
`-d i` of the angle on the first and with the identity on the others.  Surgery with the product
of the plane and the plane punctured at the `d i`-th roots of unity gives a bordant map with
values off the cores: it replaces a circle covering a circle by copies of the covered one.

## Main results

* `BordismB.exists_isBordantMap_planeSurgery`: the surgery.
-/

open scoped Manifold ContDiff Topology
open Set Function Module Complex

noncomputable section

attribute [local instance] ChartedSpace.ofDiscreteTopology finrank_real_complex_fact'

namespace BordismB

/-- The points of the product of the plane with finitely many planes punctured at roots of
unity. -/
def puncturedPlanes {n : ℕ} (d : Fin n → ℕ) :
    TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2) × (Fin n × ℂ)) :=
  ⟨{x | x.2.2 ^ d x.2.1 ≠ 1},
    isOpen_ne.preimage ((continuous_prod_of_discrete_left (f := fun x : Fin n × ℂ => x.2 ^ d x.1)).2
      (fun i => continuous_pow (d i)) |>.comp continuous_snd)⟩

variable {n : ℕ} (d : Fin n → ℕ)

/-- The orientation of the product of the planes under which the ends preserve orientation, the
time first. -/
theorem exists_orientation_planes (oV : Manifold.Orientation (𝓡 2) (EuclideanSpace ℝ (Fin 2)))
    [IsManifold (𝓡 0) 1 (Fin n)] [IsManifold (𝓡 1) 1 Circle]
    (oN₀ : Manifold.Orientation (𝓡 0) (Fin n))
    (hon : ∀ i, oN₀.toFun i = (finBasis ℝ (EuclideanSpace ℝ (Fin 0))).orientation)
    (oC : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ) (R : Manifold.Orientation (𝓡 1) Circle)
    {e : (i : Fin n) → Fin (d i + 1) → ℝ × Circle → ℂ}
    (hed : ∀ i j p, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ (e i j) p ∧
      (Manifold.lineOrientation.prod R).PreservesAt oC (e i j) p) :
    ∃ oX : Manifold.Orientation ((𝓡 2).prod ((𝓡 0).prod 𝓘(ℝ, ℂ)))
      (EuclideanSpace ℝ (Fin 2) × (Fin n × ℂ)), ∀ i j (r : ℝ × (EuclideanSpace ℝ (Fin 2) × Circle)),
        IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod ((𝓡 2).prod (𝓡 1)))
          ((𝓡 2).prod ((𝓡 0).prod 𝓘(ℝ, ℂ))) ∞ (fun r => (r.2.1, (i, e i j (r.1, r.2.2)))) r ∧
        (Manifold.lineOrientation.prod (oV.prod R)).PreservesAt oX
          (fun r => (r.2.1, (i, e i j (r.1, r.2.2)))) r := by
  let V := EuclideanSpace ℝ (Fin 2)
  -- the sign of the exchange of the time with the tube
  let swap : (ℝ × (V × Circle)) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod ((𝓡 2).prod (𝓡 1)),
      (𝓡 2).prod (𝓘(ℝ, ℝ).prod (𝓡 1))⟯ (V × (ℝ × Circle)) :=
    Diffeomorph.mk ⟨fun r => (r.2.1, (r.1, r.2.2)), fun r => (r.2.1, (r.1, r.2.2)),
      fun _ => rfl, fun _ => rfl⟩
      ((contMDiff_fst.comp contMDiff_snd).prodMk (contMDiff_fst.prodMk
        (contMDiff_snd.comp contMDiff_snd)))
      ((contMDiff_fst.comp contMDiff_snd).prodMk (contMDiff_fst.prodMk
        (contMDiff_snd.comp contMDiff_snd)))
  have hloc : ∀ i j (r : ℝ × (V × Circle)), IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod ((𝓡 2).prod (𝓡 1)))
      ((𝓡 2).prod ((𝓡 0).prod 𝓘(ℝ, ℂ))) ∞ (fun r => (r.2.1, (i, e i j (r.1, r.2.2)))) r :=
    fun i j r => IsLocalDiffeomorphAt.comp ((𝓡 2).prod ((𝓡 0).prod 𝓘(ℝ, ℂ))) (V × (Fin n × ℂ))
      (swap.isLocalDiffeomorph r)
      (((Diffeomorph.refl (𝓡 2) V ∞).isLocalDiffeomorph _).prodMap
        (IsLocalDiffeomorphAt.comp ((𝓡 0).prod 𝓘(ℝ, ℂ)) (Fin n × ℂ) (hed i j _).1
          (Manifold.isLocalDiffeomorphAt_mk_discrete i _)))
  have hin : ∀ i j (z : V × (ℝ × Circle)),
      (oV.prod (Manifold.lineOrientation.prod R)).PreservesAt (oV.prod (oN₀.prod oC))
        (fun z => (z.1, (i, e i j z.2))) z := fun i j z =>
    (Manifold.Orientation.preservesAt_id oV z.1).prodMap
      (g := fun p => (i, e i j p))
      ((Manifold.Orientation.preservesAt_mk_discrete hon i _).comp (hed i j z.2).2
        (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
        ((hed i j z.2).1.mdifferentiableAt (by simp)))
      mdifferentiableAt_id
      (mdifferentiableAt_const.prodMk ((hed i j z.2).1.mdifferentiableAt (by simp)))
  have hind : ∀ i j (z : V × (ℝ × Circle)), MDifferentiableAt
      ((𝓡 2).prod (𝓘(ℝ, ℝ).prod (𝓡 1))) ((𝓡 2).prod ((𝓡 0).prod 𝓘(ℝ, ℂ)))
      (fun z => (z.1, (i, e i j z.2))) z := fun i j z =>
    mdifferentiableAt_fst.prodMk (mdifferentiableAt_const.prodMk
      (((hed i j z.2).1.mdifferentiableAt (by simp)).comp z mdifferentiableAt_snd))
  rcases Manifold.Orientation.forall_preservesAt_or_forall_neg
    (Manifold.lineOrientation.prod (oV.prod R))
    (oV.prod (Manifold.lineOrientation.prod R)) (n := ∞) (by simp) isPreconnected_univ
    (fun r _ => swap.isLocalDiffeomorph r) with h | h
  · exact ⟨oV.prod (oN₀.prod oC), fun i j r => ⟨hloc i j r, Manifold.Orientation.PreservesAt.comp
      (g := fun z : V × (ℝ × Circle) => (z.1, (i, e i j z.2))) (f := swap) (hin i j _)
      (h r (mem_univ _)) (hind i j _) (swap.mdifferentiable (by simp) r)⟩⟩
  · exact ⟨-(oV.prod (oN₀.prod oC)), fun i j r => ⟨hloc i j r, Manifold.Orientation.PreservesAt.comp
      (g := fun z : V × (ℝ × Circle) => (z.1, (i, e i j z.2))) (f := swap)
      (Manifold.Orientation.preservesAt_neg_neg_iff.2 (hin i j _))
      (h r (mem_univ _)) (hind i j _) (swap.mdifferentiable (by simp) r)⟩⟩

/-- The change from the model of the product of the planes to the half space. -/
def planesChart : OpenPartialHomeomorph
    (ModelProd (EuclideanSpace ℝ (Fin 2)) (ModelProd (EuclideanSpace ℝ (Fin 0)) ℂ))
    (EuclideanHalfSpace 4) :=
  (show ModelProd (EuclideanSpace ℝ (Fin 2)) (ModelProd (EuclideanSpace ℝ (Fin 0)) ℂ) ≃ₜ
      ModelProd ℝ (EuclideanSpace ℝ (Fin 3)) from
    (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ)
      (E := EuclideanSpace ℝ (Fin 2) × (EuclideanSpace ℝ (Fin 0) × ℂ))
      (F := ℝ × EuclideanSpace ℝ (Fin 3))
      (by simp [Complex.finrank_real_complex])).toHomeomorph).toOpenPartialHomeomorph.trans
    (Manifold.realProdHalfSpace 3)

/-- The change of model is defined everywhere. -/
theorem planesChart_source : planesChart.source = univ :=
  eq_univ_of_forall fun _ => ⟨mem_univ _, mem_univ _⟩

/-- The change of model is smooth in both directions. -/
theorem contMDiffOn_planesChart (k : WithTop ℕ∞) :
    ContMDiffOn ((𝓡 2).prod ((𝓡 0).prod 𝓘(ℝ, ℂ))) (𝓡∂ 4) k planesChart planesChart.source ∧
      ContMDiffOn (𝓡∂ 4) ((𝓡 2).prod ((𝓡 0).prod 𝓘(ℝ, ℂ))) k planesChart.symm
        planesChart.target := by
  let lin : (EuclideanSpace ℝ (Fin 2) × (EuclideanSpace ℝ (Fin 0) × ℂ)) ≃L[ℝ]
      (ℝ × EuclideanSpace ℝ (Fin 3)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Complex.finrank_real_complex])
  constructor
  · refine Manifold.contMDiffOn_of_model_eq (U := univ) (Φ := fun z =>
      WithLp.toLp 2 (Fin.cons (Real.exp (lin z).1) (lin z).2.ofLp : Fin 4 → ℝ))
      planesChart.continuousOn ?_ (subset_univ _) fun _ _ => rfl
    refine ContDiff.contDiffOn (contDiff_piLp' 2 fun i => ?_)
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]
      exact Real.contDiff_exp.comp (contDiff_fst.comp lin.contDiff)
    · simp only [Fin.cons_succ]
      exact (contDiff_piLp_apply 2 (i := j)).comp (contDiff_snd.comp lin.contDiff)
  · refine Manifold.contMDiffOn_of_model_eq (U := {y : EuclideanSpace ℝ (Fin 4) | 0 < y 0})
      (Φ := fun y => lin.symm (Real.log (y.ofLp 0), WithLp.toLp 2 (Fin.tail y.ofLp)))
      planesChart.symm.continuousOn ?_ ?_ fun _ _ => rfl
    · refine lin.symm.contDiff.comp_contDiffOn (ContDiffOn.prodMk
        ((contDiff_piLp_apply 2 (i := (0 : Fin 4))).contDiffOn.log fun y hy => ne_of_gt hy)
        (ContDiff.contDiffOn (contDiff_piLp' 2 fun _ => contDiff_piLp_apply 2)))
    · rintro _ ⟨x, hx, rfl⟩
      exact hx.1

/-- **The open piece of the surgery.** -/
theorem exists_puncturedPlanesPiece (hd : ∀ i, 0 < d i)
    (oV : Manifold.Orientation (𝓡 2) (EuclideanSpace ℝ (Fin 2)))
    (o : _root_.Orientation ℝ ℂ (Fin (finrank ℝ ℂ))) (R : Manifold.Orientation (𝓡 1) Circle)
    (hR : ∀ q, (Manifold.lineOrientation.prod R).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) o) polarMap q)
    [IsManifold (𝓡 0) 1 (Σ i : Fin n, Fin (d i + 1))] [IsManifold (𝓡 1) 1 Circle]
    (oι : Manifold.Orientation (𝓡 0) (Σ i : Fin n, Fin (d i + 1)))
    (hoι : ∀ k, oι.toFun k = (finBasis ℝ (EuclideanSpace ℝ (Fin 0))).orientation) :
    ∃ (P : Type) (_ : TopologicalSpace P) (_ : T2Space P) (_ : SigmaCompactSpace P)
      (_ : ChartedSpace (EuclideanHalfSpace 4) P) (_ : IsManifold (𝓡∂ 4) ∞ P)
      (_ : BoundarylessManifold (𝓡∂ 4) P) (oP : Manifold.Orientation (𝓡∂ 4) P)
      (π : P → EuclideanSpace ℝ (Fin 2))
      (b : ℝ × (EuclideanSpace ℝ (Fin 2) × ((Σ i : Fin n, Fin (d i + 1)) × Circle)) → P)
      (G : C(P, Fin n × (EuclideanSpace ℝ (Fin 2) × Circle))),
      ContMDiff (𝓡∂ 4) (𝓡 2) ∞ π ∧ (∀ y, Surjective (mfderiv (𝓡∂ 4) (𝓡 2) π y)) ∧ Injective b ∧
      (∀ r, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod ((𝓡 2).prod ((𝓡 0).prod (𝓡 1)))) (𝓡∂ 4) ∞ b r) ∧
      (∀ r, (Manifold.lineOrientation.prod (oV.prod (oι.prod R))).PreservesAt oP b r) ∧
      (∀ r, π (b r) = r.2.1) ∧ (∀ s₀, IsClosed (b '' {r | r.1 ≤ s₀})) ∧
      (∀ s₀ r₀, IsCompact ({y | ‖π y‖ ≤ r₀} \ b '' {r | r.1 < s₀})) ∧
      (∀ r, G (b r) = (r.2.2.1.1, (r.2.1, r.2.2.2 ^ punctureExponent (d r.2.2.1.1) r.2.2.1.2))) ∧
      ∀ y, (G y).2.1 = π y := by
  let V := EuclideanSpace ℝ (Fin 2)
  let ι := Σ i : Fin n, Fin (d i + 1)
  have : IsManifold (𝓡 0) ∞ (Fin n) := IsManifold.of_discreteTopology ∞
  have : IsManifold (𝓡 0) 1 (Fin n) := IsManifold.of_discreteTopology 1
  obtain ⟨oN₀, hon⟩ := Manifold.exists_orientation_discrete (D := Fin n)
  choose e hei hed hev hec hek using fun i => exists_puncturedPlaneEnds (hd i) o hR
  obtain ⟨oX, hoX⟩ := exists_orientation_planes d oV oN₀ hon _ R hed
  let ψ := planesChart
  have hψs : ψ.source = univ := planesChart_source
  have hψ := fun k => (contMDiffOn_planesChart k).1
  have hψ' := fun k => (contMDiffOn_planesChart k).2
  let U := puncturedPlanes d
  let P := Manifold.ModelChange ψ U (fun x => hψs ▸ mem_univ _)
  have : IsManifold (𝓡∂ 4) ∞ P := Manifold.ModelChange.isManifold _ _ (hψ ∞) (hψ' ∞) U _
  have : IsManifold (𝓡∂ 4) 1 P := IsManifold.of_le (n := ∞) (by simp)
  have : BoundarylessManifold (𝓡∂ 4) P := ⟨fun x => by
    change extChartAt (𝓡∂ 4) x x ∈ interior (range (𝓡∂ 4))
    rw [interior_range_modelWithCornersEuclideanHalfSpace]
    exact (Manifold.realProdHalfSpace 3).map_source (mem_univ _)⟩
  let toP := Manifold.ModelChange.diffeomorph _ _ (hψ ∞) (hψ' ∞) U fun x => hψs ▸ mem_univ _
  let oP : Manifold.Orientation (𝓡∂ 4) P :=
    Manifold.ModelChange.orientation (hψ 1) (hψ' 1) (oX.restrictOpens U)
  have : LocallyCompactSpace (V × (Fin n × ℂ)) := inferInstance
  have : LocallyCompactSpace U := U.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  have : SigmaCompactSpace U := sigmaCompactSpace_of_locallyCompact_secondCountable
  have : SigmaCompactSpace P := inferInstanceAs (SigmaCompactSpace U)
  let b₀ : ℝ × (V × (ι × Circle)) → U := fun r =>
    ⟨(r.2.1, (r.2.2.1.1, e r.2.2.1.1 r.2.2.1.2 (r.1, r.2.2.2))), (hev _ _ _).1⟩
  let π₀ : U → V := fun x => x.1.1
  have hπ₀ : ContMDiff ((𝓡 2).prod ((𝓡 0).prod 𝓘(ℝ, ℂ))) (𝓡 2) ∞ π₀ :=
    contMDiff_fst.comp contMDiff_subtype_val
  have hslice : ∀ (r : ℝ × (V × (ι × Circle))),
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod ((𝓡 2).prod ((𝓡 0).prod (𝓡 1))))
        ((𝓡 2).prod ((𝓡 0).prod 𝓘(ℝ, ℂ))) ∞ (fun r => (b₀ r).1) r ∧
      (Manifold.lineOrientation.prod (oV.prod (oι.prod R))).PreservesAt oX
        (fun r => (b₀ r).1) r := by
    intro r
    set k := r.2.2.1 with hk
    have hev' : (fun r : ℝ × (V × (ι × Circle)) => (b₀ r).1) =ᶠ[𝓝 r]
        (fun r : ℝ × (V × Circle) => (r.2.1, (k.1, e k.1 k.2 (r.1, r.2.2)))) ∘
          Prod.map id (Prod.map id Prod.snd) := by
      filter_upwards [((isOpen_discrete {k}).preimage (continuous_fst.comp
        (continuous_snd.comp continuous_snd))).mem_nhds (show r.2.2.1 ∈ ({k} : Set ι) from rfl)]
        with r' hr'
      obtain ⟨s', v', k', θ'⟩ := r'
      obtain rfl : k' = k := hr'
      rfl
    have hsl : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod ((𝓡 2).prod ((𝓡 0).prod (𝓡 1))))
        (𝓘(ℝ, ℝ).prod ((𝓡 2).prod (𝓡 1))) ∞ (Prod.map id (Prod.map id Prod.snd)) r :=
      ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph r.1).prodMap
        (((Diffeomorph.refl (𝓡 2) V ∞).isLocalDiffeomorph r.2.1).prodMap
          (Manifold.isLocalDiffeomorphAt_snd_discrete r.2.2))
    have hF := (hoX k.1 k.2 (r.1, (r.2.1, r.2.2.2))).1
    refine ⟨Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (IsLocalDiffeomorphAt.comp _ _ hsl hF) hev'.symm,
      (Manifold.Orientation.PreservesAt.comp (hoX k.1 k.2 _).2
        ((Manifold.Orientation.preservesAt_id _ r.1).prodMap
          ((Manifold.Orientation.preservesAt_id oV r.2.1).prodMap
            (Manifold.Orientation.preservesAt_snd_of_unique oι R r.2.2 (hoι _))
            mdifferentiableAt_id mdifferentiableAt_snd)
          mdifferentiableAt_id (mdifferentiableAt_id.prodMap mdifferentiableAt_snd))
        (hF.mdifferentiableAt (by simp)) (hsl.mdifferentiableAt (by simp))).congr_of_eventuallyEq
          hev'.symm⟩
  have hbd₀ : ∀ r, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod ((𝓡 2).prod ((𝓡 0).prod (𝓡 1))))
      ((𝓡 2).prod ((𝓡 0).prod 𝓘(ℝ, ℂ))) ∞ b₀ r := fun r =>
    Manifold.isLocalDiffeomorphAt_of_comp_left Subtype.val_injective
      (Manifold.isLocalDiffeomorph_subtype_val U _) (hslice r).1
  have hbo₀ : ∀ r, (Manifold.lineOrientation.prod (oV.prod (oι.prod R))).PreservesAt
      (oX.restrictOpens U) b₀ r := fun r =>
    Manifold.Orientation.PreservesAt.of_comp_left
      (Manifold.Orientation.preserves_iff_forall_preservesAt.1
        (oX.restrictOpens_preserves U) _) (hslice r).2
      ((Manifold.isLocalDiffeomorph_subtype_val (n := ∞) U _).mdifferentiableAt (by simp))
      ((hbd₀ r).mdifferentiableAt (by simp))
  let b : ℝ × (V × (ι × Circle)) → P := fun r => toP (b₀ r)
  have hbi : Injective b := fun r r' h => by
    have h1 := congrArg Subtype.val (toP.injective h)
    simp only [b₀, Prod.mk.injEq] at h1
    obtain ⟨hv, hik, he⟩ := h1
    obtain ⟨s, v, ⟨i, j⟩, θ⟩ := r
    obtain ⟨s', v', ⟨i', j'⟩, θ'⟩ := r'
    simp only at hv hik he
    subst hik
    obtain ⟨hjj, hp⟩ := hei i _ _ _ _ he
    simp only [Prod.mk.injEq] at hp
    simp [hv, hjj, hp.1, hp.2]
  have hbl : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod ((𝓡 2).prod ((𝓡 0).prod (𝓡 1)))) (𝓡∂ 4) ∞ b :=
    fun r => IsLocalDiffeomorphAt.comp (𝓡∂ 4) P (hbd₀ r) (toP.isLocalDiffeomorph _)
  -- the sets of the times up to a bound
  have hclosed : ∀ s₀, IsClosed (b '' {r | r.1 ≤ s₀}) := fun s₀ => by
    choose C hC hCiff using fun i => hec i s₀
    have hset : b '' {r | r.1 ≤ s₀} =
        toP '' {x : U | x.1.2.2 ∈ C x.1.2.1} := by
      ext y
      constructor
      · rintro ⟨r, hr, rfl⟩
        exact ⟨b₀ r, (hCiff _ _ (hev _ _ _).1).2 ⟨r.2.2.1.2, (r.1, r.2.2.2), hr, rfl⟩, rfl⟩
      · rintro ⟨⟨⟨v, i, q⟩, hq⟩, hx, rfl⟩
        obtain ⟨j, p, hp, hjp⟩ := (hCiff i q hq).1 hx
        exact ⟨(p.1, (v, (⟨i, j⟩, p.2))), hp, congrArg toP (Subtype.ext (by simp [b₀, hjp]))⟩
    rw [hset]
    refine toP.toHomeomorph.isClosedMap _ ?_
    have hcl : IsClosed {x : Fin n × ℂ | x.2 ∈ C x.1} := by
      rw [show {x : Fin n × ℂ | x.2 ∈ C x.1} = ⋃ i, ({i} : Set (Fin n)) ×ˢ C i from by ext; simp]
      exact isClosed_iUnion_of_finite fun i => (isClosed_discrete _).prod (hC i)
    exact hcl.preimage (continuous_snd.comp continuous_subtype_val)
  have hcompact : ∀ s₀ r₀, IsCompact ({y : P | ‖π₀ (toP.symm y)‖ ≤ r₀} \ b '' {r | r.1 < s₀}) :=
    fun s₀ r₀ => by
    choose K hK hKne hKsub using fun i => hek i s₀
    let KK : Set (V × (Fin n × ℂ)) :=
      Metric.closedBall 0 r₀ ×ˢ ⋃ i, ({i} : Set (Fin n)) ×ˢ K i
    have hKK : IsCompact KK := (isCompact_closedBall 0 r₀).prod
      (isCompact_iUnion fun i => isCompact_singleton.prod (hK i))
    have hsub : KK ⊆ U := fun x hx => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx.2
      show x.2.2 ^ d x.2.1 ≠ 1
      rw [show x.2.1 = i from hi.1]
      exact hKne i _ hi.2
    have hc : IsCompact ((Subtype.val : U → _) ⁻¹' KK) :=
      Topology.IsInducing.subtypeVal.isCompact_preimage' hKK (by rw [Subtype.range_coe]; exact hsub)
    refine (hc.image toP.continuous).of_isClosed_subset
      ((isClosed_le (hπ₀.continuous.comp toP.symm.continuous).norm continuous_const).sdiff
        (hbl.isLocalHomeomorph.isOpenMap _ (isOpen_lt continuous_fst continuous_const))) ?_
    rintro y ⟨hy, hyb⟩
    obtain ⟨⟨⟨v, i, q⟩, hq⟩, rfl⟩ := toP.surjective y
    refine ⟨⟨(v, i, q), hq⟩, ⟨?_, mem_iUnion.2 ⟨i, rfl, hKsub i q hq fun j p hp hjp =>
      hyb ⟨(p.1, (v, (⟨i, j⟩, p.2))), hp, congrArg toP (Subtype.ext (by simp [b₀, hjp]))⟩⟩⟩, rfl⟩
    simpa [π₀, mem_closedBall_zero_iff] using hy
  -- the map on the piece
  let G : C(P, Fin n × (V × Circle)) :=
    ⟨(fun x : U => (x.1.2.1, (x.1.1, circleArg (x.1.2.2 ^ d x.1.2.1 - 1)))) ∘ toP.symm, by
      refine Continuous.comp ?_ toP.symm.continuous
      have h2 : Continuous fun x : U => x.1.2.2 ^ d x.1.2.1 - 1 :=
        (((continuous_prod_of_discrete_left (f := fun x : Fin n × ℂ => x.2 ^ d x.1)).2
          fun i => continuous_pow (d i)).comp (continuous_snd.comp continuous_subtype_val)).sub
          continuous_const
      refine (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).prodMk
        ((continuous_fst.comp continuous_subtype_val).prodMk
          (continuous_iff_continuousAt.2 fun x => ?_))
      exact ContinuousAt.comp (g := circleArg) (continuousAt_circleArg (sub_ne_zero.2 x.2))
        h2.continuousAt⟩
  refine ⟨P, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, oP, fun y => π₀ (toP.symm y), b, G, hπ₀.comp toP.symm.contMDiff, fun y u => ?_,
    hbi, hbl, fun r => (Manifold.ModelChange.preservesAt_equiv_comp_iff (hψ 1) (hψ' 1)
      ((hbd₀ r).mdifferentiableAt (by simp))).2 (hbo₀ r), fun r => ?_, hclosed, hcompact,
    fun r => ?_, fun y => rfl⟩
  rotate_left
  · show π₀ (toP.symm (toP (b₀ r))) = r.2.1
    rw [toP.symm_apply_apply]
  · show (fun x : U => (x.1.2.1, (x.1.1, circleArg (x.1.2.2 ^ d x.1.2.1 - 1))))
      (toP.symm (toP (b₀ r))) = _
    rw [toP.symm_apply_apply]
    simp only [b₀, (hev _ _ _).2]
  · have hm : MDifferentiableAt ((𝓡 2).prod ((𝓡 0).prod 𝓘(ℝ, ℂ))) (𝓡 2) π₀ (toP.symm y) :=
      hπ₀.mdifferentiableAt (by simp)
    have h1 := mfderiv_comp (I := (𝓡 2).prod ((𝓡 0).prod 𝓘(ℝ, ℂ))) (toP.symm y)
      (mdifferentiableAt_fst (I := 𝓡 2) (I' := (𝓡 0).prod 𝓘(ℝ, ℂ)))
      ((Manifold.isLocalDiffeomorph_subtype_val (n := ∞) U (toP.symm y)).mdifferentiableAt (by simp))
    obtain ⟨w₁, hw₁⟩ : ∃ w₁, mfderiv ((𝓡 2).prod ((𝓡 0).prod 𝓘(ℝ, ℂ))) (𝓡 2) Prod.fst
        (toP.symm y).1 w₁ = u := by
      rw [mfderiv_fst]
      exact ⟨(u, 0), rfl⟩
    obtain ⟨w₂, hw₂⟩ := ((Manifold.isLocalDiffeomorph_subtype_val (n := ∞) U
      (toP.symm y)).bijective_mfderiv (by simp)).2 w₁
    obtain ⟨w, hw⟩ := ((toP.symm.isLocalDiffeomorph y).bijective_mfderiv (by simp)).2 w₂
    refine ⟨w, ?_⟩
    rw [show (fun y => π₀ (toP.symm y)) = π₀ ∘ toP.symm from rfl,
      mfderiv_comp y hm (toP.symm.mdifferentiable (by simp) y)]
    refine (congrArg _ hw).trans ?_
    rw [show π₀ = Prod.fst ∘ Subtype.val from rfl, h1]
    exact (congrArg _ hw₂).trans hw₁

/-- **Surgery along circles by punctured planes.** -/
theorem exists_isBordantMap_planeSurgery (N : ClosedOrientedManifold 3)
    (hd : ∀ i, 0 < d i)
    (oV : Manifold.Orientation (𝓡 2) (EuclideanSpace ℝ (Fin 2)))
    (o : _root_.Orientation ℝ ℂ (Fin (finrank ℝ ℂ))) (R : Manifold.Orientation (𝓡 1) Circle)
    (hR : ∀ q, (Manifold.lineOrientation.prod R).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) o) polarMap q)
    (τ : (Σ i : Fin n, Fin (d i + 1)) → EuclideanSpace ℝ (Fin 2) × Circle → N.carrier)
    (hτi : ∀ k k' q q', τ k q = τ k' q' → k = k' ∧ q = q')
    (hτd : ∀ k q, IsLocalDiffeomorphAt ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ (τ k) q)
    (hτo : ∀ k q, (oV.prod R).PreservesAt N.orientation (τ k) q)
    {Y : Type} [TopologicalSpace Y] (f : C(N.carrier, Y))
    (φ : Fin n → C(EuclideanSpace ℝ (Fin 2) × Circle, Y))
    (hf : ∀ i j q, f (τ ⟨i, j⟩ q) = φ i (q.1, q.2 ^ punctureExponent (d i) j)) :
    ∃ (L : ClosedOrientedManifold 3) (f₁ : C(L.carrier, Y)), IsBordantMap f f₁ ∧
      range f₁ ⊆ f '' (⋃ k, τ k '' {q | ‖q.1‖ < 1 / 4})ᶜ ∪
        ⋃ i, φ i '' {q | 1 / 4 ≤ ‖q.1‖} := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨N, f, IsBordantMap.refl f, by
      rw [iUnion_of_empty, compl_empty, image_univ]
      exact subset_union_left⟩
  let V := EuclideanSpace ℝ (Fin 2)
  let ι := Σ i : Fin n, Fin (d i + 1)
  have : Nonempty ι := ⟨⟨⟨0, hn⟩, 0⟩⟩
  have : IsManifold (𝓡 0) ∞ ι := IsManifold.of_discreteTopology ∞
  have : IsManifold (𝓡 0) 1 ι := IsManifold.of_discreteTopology 1
  have : IsManifold (𝓡 1) 1 Circle := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨oι, hoι⟩ := Manifold.exists_orientation_discrete (D := ι)
  obtain ⟨P, _, _, _, _, _, _, oP, π, b, G, hπ, hπd, hbi, hbl, hbo, hπb, hclosed, hcompact, hGb,
    hGπ⟩ := exists_puncturedPlanesPiece d hd oV o R hR oι hoι
  let τ' : V × (ι × Circle) → N.carrier := fun q => τ q.2.1 (q.1, q.2.2)
  have hτd' : ∀ q, IsLocalDiffeomorphAt ((𝓡 2).prod ((𝓡 0).prod (𝓡 1))) (𝓡 3) ∞ τ' q ∧
      (oV.prod (oι.prod R)).PreservesAt N.orientation τ' q := fun q => by
    have hev' : τ' =ᶠ[𝓝 q] τ q.2.1 ∘ Prod.map id Prod.snd := by
      filter_upwards [((isOpen_discrete {q.2.1}).preimage (continuous_fst.comp
        continuous_snd)).mem_nhds (show q.2.1 ∈ ({q.2.1} : Set ι) from rfl)] with q' hq'
      obtain ⟨v', k', θ'⟩ := q'
      obtain rfl : k' = q.2.1 := hq'
      rfl
    have hsl : IsLocalDiffeomorphAt ((𝓡 2).prod ((𝓡 0).prod (𝓡 1))) ((𝓡 2).prod (𝓡 1)) ∞
        (Prod.map id Prod.snd) q :=
      ((Diffeomorph.refl (𝓡 2) V ∞).isLocalDiffeomorph q.1).prodMap
        (Manifold.isLocalDiffeomorphAt_snd_discrete q.2)
    exact ⟨Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (IsLocalDiffeomorphAt.comp _ _ hsl (hτd _ _)) hev'.symm,
      (Manifold.Orientation.PreservesAt.comp (hτo q.2.1 _)
        ((Manifold.Orientation.preservesAt_id oV q.1).prodMap
          (Manifold.Orientation.preservesAt_snd_of_unique oι R q.2 (hoι _))
          mdifferentiableAt_id mdifferentiableAt_snd)
        ((hτd _ _).mdifferentiableAt (by simp))
        (hsl.mdifferentiableAt (by simp))).congr_of_eventuallyEq hev'.symm⟩
  let g : C(P, Y) := ⟨(fun x : Fin n × (V × Circle) => φ x.1 x.2) ∘ G,
    (continuous_prod_of_discrete_left.2 fun i => (φ i).continuous).comp G.continuous⟩
  obtain ⟨L, f₁, hf₁, hr⟩ := exists_isBordantMap_tubeSurgery (j := 2) N oV (oι.prod R) τ'
    (fun q q' h => by
      obtain ⟨h1, h2⟩ := hτi _ _ _ _ h
      exact Prod.ext (Prod.mk.inj h2).1 (Prod.ext h1 (Prod.mk.inj h2).2))
    (fun q => (hτd' q).1) (fun q => (hτd' q).2) oP π hπ hπd b hbi hbl hbo hπb hclosed hcompact f g
    (fun r => by
      show f (τ r.2.2.1 (r.2.1, r.2.2.2)) = φ (G (b r)).1 (G (b r)).2
      rw [hGb]
      exact hf r.2.2.1.1 r.2.2.1.2 _)
  refine ⟨L, f₁, hf₁, hr.trans (union_subset_union (image_mono (compl_subset_compl.2 ?_)) ?_)⟩
  · refine iUnion_subset fun k => ?_
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨(q.1, (k, q.2)), hq, rfl⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact mem_iUnion.2 ⟨(G y).1, (G y).2, by rw [mem_ofPred_eq, hGπ]; exact hy, rfl⟩

end BordismB
