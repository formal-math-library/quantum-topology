/-
The bundle of the finite group over the two-torus.
-/
import Canon.Lemmas.ChernSimons.FiniteLevel.Torus
import Canon.Lemmas.Gauge.ClassifyingCylinder
import Canon.Lemmas.Geometry.Manifold.ChainHomotopy
import Canon.Lemmas.Manifold.FlatTorusDiffeo

/-!
# The bundle over the two-torus

The part of the bundle `x ↦ 4 x` over `{0} × T²` consists of four tori. A classifying map of the
bundle over the three-torus, restricted to them and moved by a quarter turn in the first circle,
gives a path of classifying maps, and the cochain has the value one quarter on its cylinder.

## Main definitions

* `ChernSimons.FiniteLevel.slab`: the bundle.
* `ChernSimons.FiniteLevel.deck`: the step to the next torus.
* `ChernSimons.FiniteLevel.moved`: the moving inclusion into the bundle over the three-torus.

## Main results

* `ChernSimons.FiniteLevel.exists_sweep_cochain`: such a path with the value one quarter.
-/

open Bundle MulOpposite Manifold
open scoped Manifold ContDiff
open ChernSimons.CircleTorus (squareChain)

noncomputable section

namespace ChernSimons.FiniteLevel

attribute [local instance] charts lieGroup

/-- The charts of the cyclic group of order four. -/
@[instance_reducible]
def cyclicCharts : ChartedSpace (EuclideanSpace ℝ (Fin 0)) (ZMod 4) :=
  ChartedSpace.ofDiscreteTopology

attribute [local instance] cyclicCharts

theorem isManifold_cyclic : IsManifold (𝓡 0) ∞ (ZMod 4) :=
  IsManifold.of_discreteTopology (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 0)) ∞

attribute [local instance] isManifold_cyclic

/-- The total space of the bundle over the two-torus: four tori. -/
def SlabTotal : Type := ZMod 4 × FlatTorus 2

/-- A pair as a point of the total space. -/
def SlabTotal.of : ZMod 4 × FlatTorus 2 → SlabTotal := id

/-- A point of the total space as a pair. -/
def SlabTotal.pair : SlabTotal → ZMod 4 × FlatTorus 2 := id

instance : TopologicalSpace SlabTotal := inferInstanceAs (TopologicalSpace (ZMod 4 × FlatTorus 2))

instance : T2Space SlabTotal := inferInstanceAs (T2Space (ZMod 4 × FlatTorus 2))

instance : CompactSpace SlabTotal := inferInstanceAs (CompactSpace (ZMod 4 × FlatTorus 2))

instance : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 0)) (EuclideanSpace ℝ (Fin 2)))
    SlabTotal :=
  inferInstanceAs (ChartedSpace _ (ZMod 4 × FlatTorus 2))

instance : IsManifold ((𝓡 0).prod (𝓡 2)) ∞ SlabTotal :=
  inferInstanceAs (IsManifold ((𝓡 0).prod (𝓡 2)) ∞ (ZMod 4 × FlatTorus 2))

/-- The last two coordinates of the translation by an element of the group. -/
def tailShift (g : Gauge) : FlatTorus 2 := fun i => shift g i.succ

theorem tailShift_mul (g h : Gauge) : tailShift (g * h) = tailShift g + tailShift h := by
  funext i
  show shift (g * h) i.succ = _
  rw [shift_mul]
  rfl

theorem tailShift_one : tailShift 1 = 0 := by
  funext i
  show shift 1 i.succ = _
  rw [shift_one]
  rfl

instance : MulAction Gaugeᵐᵒᵖ SlabTotal where
  smul g p := .of (Multiplicative.toAdd g.unop 0 + p.pair.1, tailShift g.unop + p.pair.2)
  one_smul p := by
    show SlabTotal.of (Multiplicative.toAdd (1 : Gauge) 0 + p.pair.1, tailShift 1 + p.pair.2) = p
    rw [tailShift_one, zero_add, toAdd_one, Pi.zero_apply, zero_add]
    rfl
  mul_smul g h p := by
    show SlabTotal.of (Multiplicative.toAdd (h.unop * g.unop) 0 + p.pair.1,
        tailShift (h.unop * g.unop) + p.pair.2) =
      SlabTotal.of (Multiplicative.toAdd g.unop 0 + (Multiplicative.toAdd h.unop 0 + p.pair.1),
        tailShift g.unop + (tailShift h.unop + p.pair.2))
    rw [tailShift_mul, toAdd_mul, Pi.add_apply, add_assoc, add_assoc,
      add_left_comm (Multiplicative.toAdd h.unop 0), add_left_comm (tailShift h.unop)]

theorem contMDiff_slabShift (g : Gaugeᵐᵒᵖ) :
    ContMDiff ((𝓡 0).prod (𝓡 2)) ((𝓡 0).prod (𝓡 2)) ∞ fun p : SlabTotal => g • p :=
  (contMDiff_of_discreteTopology (f := fun n : ZMod 4 => Multiplicative.toAdd g.unop 0 + n)).prodMap
    (FlatTorus.addDiffeo (tailShift g.unop)).contMDiff

instance : ContinuousConstSMul Gaugeᵐᵒᵖ SlabTotal :=
  ⟨fun g => (contMDiff_slabShift g).continuous⟩

/-- The inclusion in the bundle over the three-torus, moved by `t / 4` in the first circle. -/
def moved (t : ℝ) (p : SlabTotal) : TorusTotal :=
  .of (Fin.cons (((t / 4 : ℝ) : AddCircle (1 : ℝ)) + ZMod.toAddCircle p.pair.1) p.pair.2)

theorem moved_smul (t : ℝ) (g : Gaugeᵐᵒᵖ) (p : SlabTotal) : moved t (g • p) = g • moved t p := by
  refine congrArg TorusTotal.of (funext fun i => ?_)
  refine Fin.cases ?_ (fun j => ?_) i
  · show ((t / 4 : ℝ) : AddCircle (1 : ℝ)) +
        ZMod.toAddCircle (Multiplicative.toAdd g.unop 0 + p.pair.1) =
      ZMod.toAddCircle (Multiplicative.toAdd g.unop 0) +
        (((t / 4 : ℝ) : AddCircle (1 : ℝ)) + ZMod.toAddCircle p.pair.1)
    rw [map_add, add_left_comm]
  · rfl

/-- The step to the next torus. -/
def deck (p : SlabTotal) : SlabTotal := .of (p.pair.1 + 1, p.pair.2)

theorem deck_smul (g : Gaugeᵐᵒᵖ) (p : SlabTotal) : deck (g • p) = g • deck p :=
  congrArg SlabTotal.of (Prod.ext (add_assoc _ _ _) rfl)

theorem contMDiff_deck : ContMDiff ((𝓡 0).prod (𝓡 2)) ((𝓡 0).prod (𝓡 2)) ∞ deck :=
  (contMDiff_of_discreteTopology (f := fun n : ZMod 4 => n + 1)).prodMap
    (contMDiff_id : ContMDiff (𝓡 2) (𝓡 2) ∞ (id : FlatTorus 2 → FlatTorus 2))

theorem moved_zero_deck (p : SlabTotal) : moved 0 (deck p) = moved 1 p := by
  refine congrArg TorusTotal.of
    (congrArg (fun a : AddCircle (1 : ℝ) => (Fin.cons a p.pair.2 : FlatTorus 3)) ?_)
  show ((0 / 4 : ℝ) : AddCircle (1 : ℝ)) + ZMod.toAddCircle (p.pair.1 + 1) = _
  rw [map_add, show (1 : ZMod 4) = ((1 : ℤ) : ZMod 4) by simp, ZMod.toAddCircle_intCast,
    zero_div, AddCircle.coe_zero, zero_add, add_comm]
  simp

/-- The projection to the two-torus. -/
def slabQuad (p : SlabTotal) : FlatTorus 2 := (4 : ℕ) • p.pair.2

theorem quad_moved (t : ℝ) (p : SlabTotal) :
    quad (moved t p) = ThreeLattice.sweep (t, slabQuad p) := by
  refine funext fun i => ?_
  refine Fin.cases ?_ (fun j => rfl) i
  show (4 : ℕ) • (((t / 4 : ℝ) : AddCircle (1 : ℝ)) + ZMod.toAddCircle p.pair.1) =
    (t : AddCircle (1 : ℝ))
  rw [smul_add, ← map_nsmul, show (4 : ℕ) • p.pair.1 = 0 from by
    rw [nsmul_eq_mul]; exact mul_eq_zero_of_left (by decide) _, map_zero, add_zero,
    ← AddCircle.coe_nsmul]
  congr 1
  rw [nsmul_eq_mul]
  ring

theorem moved_injective (t : ℝ) : Function.Injective (moved t) := fun p q h => by
  have h' : (Fin.cons (((t / 4 : ℝ) : AddCircle (1 : ℝ)) + ZMod.toAddCircle p.pair.1) p.pair.2 :
      FlatTorus 3) =
      Fin.cons (((t / 4 : ℝ) : AddCircle (1 : ℝ)) + ZMod.toAddCircle q.pair.1) q.pair.2 := h
  obtain ⟨h0, h1⟩ := Fin.cons_injective2 h'
  exact Prod.ext (ZMod.toAddCircle_injective 4 (add_left_cancel h0)) h1

theorem slabQuad_surjective : Function.Surjective slabQuad := fun x => by
  obtain ⟨v, rfl⟩ := FlatTorus.proj_surjective x
  refine ⟨.of (0, FlatTorus.proj ((1 / 4 : ℝ) • v)), ?_⟩
  show (4 : ℕ) • FlatTorus.proj ((1 / 4 : ℝ) • v) = _
  rw [← proj_four_smul, smul_smul, show (4 : ℝ) * (1 / 4) = 1 by norm_num, one_smul]

theorem continuous_slabQuad : Continuous slabQuad :=
  (continuous_nsmul 4 : Continuous fun x : FlatTorus 2 => (4 : ℕ) • x).comp continuous_snd

theorem slabQuad_eq_iff {p q : SlabTotal} :
    slabQuad p = slabQuad q ↔ p ∈ MulAction.orbit Gaugeᵐᵒᵖ q := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := quad_eq_quad_iff.1
      (show quad (moved 0 p) = quad (moved 0 q) by rw [quad_moved, quad_moved, h])
    exact ⟨g, moved_injective 0 ((moved_smul 0 g q).trans hg)⟩
  · rintro ⟨g, rfl⟩
    have h := quad_shift g (moved 0 q)
    rw [← moved_smul, quad_moved, quad_moved] at h
    exact funext fun i => congrFun h i.succ

theorem isQuotientCoveringMap_slabQuad : IsQuotientCoveringMap slabQuad Gaugeᵐᵒᵖ :=
  .of_free_finite
    (continuous_slabQuad.isClosedMap.isQuotientMap continuous_slabQuad slabQuad_surjective)
    slabQuad_eq_iff fun g p h => unop_injective (shift_injective (by
      have h' : shift g.unop + (moved 0 p).point = (moved 0 p).point :=
        (moved_smul 0 g p).symm.trans (congrArg (moved 0) h)
      show shift g.unop = shift 1
      rw [shift_one]
      exact add_eq_right.1 h'))

/-- The bundle over the two-torus. -/
abbrev slab : PrincipalBundle.{0} Gauge (FlatTorus 2) :=
  PrincipalBundle.ofCovering
    { TotalSpace := SlabTotal
      proj := slabQuad
      isQuotientCoveringMap := isQuotientCoveringMap_slabQuad }

instance : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 0)) (EuclideanSpace ℝ (Fin 2))) slab.E :=
  inferInstanceAs (ChartedSpace _ SlabTotal)

instance : IsManifold ((𝓡 0).prod (𝓡 2)) ∞ slab.E :=
  inferInstanceAs (IsManifold ((𝓡 0).prod (𝓡 2)) ∞ SlabTotal)

theorem isLocalDiffeomorph_slabQuad :
    IsLocalDiffeomorph ((𝓡 0).prod (𝓡 2)) (𝓡 2) ∞ slabQuad := fun p => by
  obtain ⟨Φ, hΦ, heq⟩ := isLocalDiffeomorph_fourfold 2 p.pair.2
  refine ⟨{ toFun := fun q => Φ q.pair.2
            invFun := fun x => .of (p.pair.1, Φ.symm x)
            source := {q | q.pair.1 = p.pair.1 ∧ q.pair.2 ∈ Φ.source}
            target := Φ.target
            map_source' := fun q hq => Φ.map_source hq.2
            map_target' := fun x hx => ⟨rfl, Φ.symm.map_source hx⟩
            left_inv' := fun q hq => Prod.ext hq.1.symm (Φ.left_inv hq.2)
            right_inv' := fun x hx => Φ.right_inv hx
            open_source := ((isOpen_discrete {p.pair.1}).preimage continuous_fst).inter
              (Φ.open_source.preimage continuous_snd)
            open_target := Φ.open_target
            contMDiffOn_toFun := Φ.contMDiffOn_toFun.comp contMDiff_snd.contMDiffOn fun q hq => hq.2
            contMDiffOn_invFun := contMDiff_const.contMDiffOn.prodMk Φ.contMDiffOn_invFun },
    ⟨rfl, hΦ⟩, fun q hq => heq hq.2⟩

theorem isSmooth_slab : slab.IsSmooth (𝓡 2) (𝓡 0) ((𝓡 0).prod (𝓡 2)) :=
  PrincipalBundle.isSmooth_of_isLocalDiffeomorph isLocalDiffeomorph_slabQuad
    fun g => contMDiff_slabShift (op g)

theorem isConnection_slab :
    slab.IsConnection (𝓡 0) ((𝓡 0).prod (𝓡 2)) isSmooth_slab 0 where
  contMDiff := contMDiff_of_subsingleton
  equivariant _ _ _ := Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _
  vertical _ _ := Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _

theorem contMDiff_moved :
    ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 0).prod (𝓡 2))) (𝓡 3) ∞
      fun z : ℝ × SlabTotal => moved z.1 z.2 := by
  have h : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 0).prod (𝓡 2))) (𝓡 3) ∞
      fun z : ℝ × (ZMod 4 × FlatTorus 2) =>
        ThreeLattice.sweep (z.1 / 4 + (z.2.1.val : ℝ) / 4, z.2.2) :=
    ThreeLattice.contMDiff_sweep.comp
      (((contMDiff_fst.div_const 4).add
        ((contMDiff_of_discreteTopology (f := fun n : ZMod 4 => (n.val : ℝ) / 4)).comp
          (contMDiff_fst.comp contMDiff_snd))).prodMk (contMDiff_snd.comp contMDiff_snd))
  refine h.congr fun z =>
    congrArg (fun a : AddCircle (1 : ℝ) => (Fin.cons a z.2.2 : FlatTorus 3)) ?_
  show ((z.1 / 4 : ℝ) : AddCircle (1 : ℝ)) + ZMod.toAddCircle z.2.1 =
    ((z.1 / 4 + (z.2.1.val : ℝ) / 4 : ℝ) : AddCircle (1 : ℝ))
  rw [ZMod.toAddCircle_apply]
  simp

theorem contMDiff_moved_at (t : ℝ) : ContMDiff ((𝓡 0).prod (𝓡 2)) (𝓡 3) ∞ (moved t) :=
  contMDiff_moved.comp (f := fun p : SlabTotal => (t, p))
    ((contMDiff_const (c := t)).prodMk contMDiff_id)

section Value

variable {F : torus.E → bundle.E} (hF : F ∈ PrincipalBundle.connectionMaps (I := 𝓡 0)
    (IP := 𝓘(ℝ, Slots)) (IQ := 𝓡 3) (P := bundle) (Q := torus) 0 0)

include hF in
theorem isConnectionFamily_moved :
    PrincipalBundle.IsConnectionFamily 𝓘(ℝ, ℝ) data.connection
      (0 : ∀ q : slab.E, TangentSpace ((𝓡 0).prod (𝓡 2)) q →L[ℝ] GroupLieAlgebra (𝓡 0) Gauge)
      fun z : ℝ × slab.E => F (moved z.1 z.2) :=
  ⟨hF.1.comp contMDiff_moved, fun g t q => (congrArg F (moved_smul t (op g) q)).trans (hF.2.1 g _),
    fun _ => ContinuousLinearMap.ext fun _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _⟩

include hF in
/-- On the cylinder of the moving map over the square the cochain has the value one quarter. -/
theorem cochain_sweep {f : FlatTorus 3 → Base} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, Slots) ∞ f)
    (hfF : ∀ q : torus.E, f (quad q) = proj (F q)) :
    data.cochain (pushChain (hf.comp ThreeLattice.contMDiff_sweep) 3
      (crossOne 2 (Finsupp.single SmoothSimplex.unitPath 1) squareChain)) = 1 / 4 := by
  rw [← pushChain_pushChain ThreeLattice.contMDiff_sweep hf]
  exact cochain_sweepCycle hF hf hfF

end Value

/-- A path of classifying maps of the slab, from some map to the same map after the step, has a
map of bases on whose cylinder over the square the cochain has the value one quarter. -/
theorem exists_sweep_cochain :
    ∃ (F₀ F₁ : PrincipalBundle.connectionMaps data.connection
        (0 : ∀ q : slab.E, TangentSpace ((𝓡 0).prod (𝓡 2)) q →L[ℝ] GroupLieAlgebra (𝓡 0) Gauge))
      (K : ℝ × slab.E → bundle.E),
      F₁.1 = F₀.1 ∘ deck ∧
      PrincipalBundle.IsConnectionFamily 𝓘(ℝ, ℝ) data.connection
        (0 : ∀ q : slab.E, TangentSpace ((𝓡 0).prod (𝓡 2)) q →L[ℝ] GroupLieAlgebra (𝓡 0) Gauge) K ∧
      (∀ q, K (0, q) = F₀.1 q) ∧ (∀ q, K (1, q) = F₁.1 q) ∧
      ∃ (k : ℝ × FlatTorus 2 → Base)
        (hk : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, Slots) ∞ k),
        (∀ t q, k (t, slab.proj q) = proj (K (t, q))) ∧
          data.cochain (pushChain hk 3
            (crossOne 2 (Finsupp.single SmoothSimplex.unitPath 1) squareChain)) = 1 / 4 := by
  obtain ⟨F, hF⟩ := data.exists_connectionMap (𝓡 3)
    (show Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) ≤ 4 by simp) (𝓡 3) torus isSmooth_torus 0
    isConnection_torus
  obtain ⟨f, hf, hfF⟩ := isSmooth_torus.exists_baseMap data.isSmooth hF.1 hF.2.1
  have hK := isConnectionFamily_moved hF
  have hmem : ∀ t : ℝ, (fun q : slab.E => F (moved t q)) ∈
      PrincipalBundle.connectionMaps data.connection
        (0 : ∀ q : slab.E, TangentSpace ((𝓡 0).prod (𝓡 2)) q →L[ℝ] GroupLieAlgebra (𝓡 0) Gauge) :=
    fun t => ⟨hF.1.comp (contMDiff_moved_at t),
      fun g q => hK.2.1 g t q,
      fun _ => ContinuousLinearMap.ext fun _ =>
        Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _⟩
  refine ⟨⟨_, hmem 0⟩, ⟨_, hmem 1⟩, fun z => F (moved z.1 z.2),
    funext fun q => congrArg F (moved_zero_deck q).symm, hK, fun _ => rfl, fun _ => rfl,
    fun z => f (ThreeLattice.sweep z), hf.comp ThreeLattice.contMDiff_sweep, fun t q => ?_,
    cochain_sweep hF hf hfF⟩
  exact (congrArg f (quad_moved t q).symm).trans (hfF (moved t q))

end ChernSimons.FiniteLevel

end
