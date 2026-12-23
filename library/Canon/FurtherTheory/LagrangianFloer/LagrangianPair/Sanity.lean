import Canon.FurtherTheory.LagrangianFloer.SpinLagrangian.Sanity
import Canon.Lemmas.FurtherTheory.SkeinFloer.EmbeddedPair

/-!
# Tests for pairs of complex Lagrangians

In the cotangent bundle of a vector space the zero section and the graph of the differential of a
function meet in the critical points; for a sum of squares these are a coordinate subspace.  Over the
line two graphs meet in any given number of points, and a Lagrangian forms a pair with itself.
A punctured line in the symplectic manifold is filled in at most one way.

Where the two Lagrangians of a pair meet, the intersection of their tangent spaces is the orthogonal
complement of the sum.  Every pair of Lagrangians with volume forms inside a complex vector space
comes from a pair in a symplectic manifold.
-/

namespace FurtherTheory.LagrangianFloer.LagrangianPairTests

open Set Function TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

variable {n : ℕ}

attribute [local instance] Cotangent.graphChartedSpace Cotangent.graph_isManifold

/-- The zero section and the graph of the differential of a function meet in the critical points. -/
theorem mem_inter_iff {U : Opens (Coord n)} [Nonempty U] (f : Cotangent.HolomorphicOn U)
    (S₀ : CanonicalRoot n (Cotangent.graph (Cotangent.zeroOn U)))
    (S₁ : CanonicalRoot n (Cotangent.graph f)) (x : Coord n × Coord n) :
    x ∈ (Cotangent.pair f S₀ S₁).fst.carrier ∩ (Cotangent.pair f S₀ S₁).snd.carrier ↔
      x.1 ∈ U ∧ fderiv ℂ f.1 x.1 = 0 ∧ x.2 = 0 := by
  have h : x.1 ∈ U ∧ x.2 = 0 ↔ x ∈ Cotangent.graph (Cotangent.zeroOn U) :=
    Cotangent.mem_graph_zeroOn.symm
  have hd : differential f.1 x.1 = 0 ↔ fderiv ℂ f.1 x.1 = 0 := by
    refine ⟨fun h => ContinuousLinearMap.coe_injective ((Pi.basisFun ℂ (Fin n)).ext fun i => ?_),
      fun h => funext fun i => by rw [differential, h]; rfl⟩
    simpa [differential] using congrFun h i
  refine (and_congr_left' h.symm).trans ?_
  rw [← hd]
  constructor
  · rintro ⟨⟨hU, h0⟩, -, h1⟩
    exact ⟨hU, h1.symm.trans h0, h0⟩
  · rintro ⟨hU, h1, h0⟩
    exact ⟨⟨hU, h0⟩, hU, h0.trans h1.symm⟩

/-- The sum of the squares of some coordinates. -/
def sumSq (U : Opens (Coord n)) (s : Finset (Fin n)) : Cotangent.HolomorphicOn U :=
  ⟨fun x => ∑ i ∈ s, x i ^ 2, fun x _ => Finset.analyticAt_fun_sum s fun i _ =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt x).pow 2⟩

/-- For the sum of the squares of some coordinates the intersection is a coordinate subspace. -/
theorem mem_inter_sumSq_iff {U : Opens (Coord n)} [Nonempty U] (s : Finset (Fin n))
    (S₀ : CanonicalRoot n (Cotangent.graph (Cotangent.zeroOn U)))
    (S₁ : CanonicalRoot n (Cotangent.graph (sumSq U s))) (x : Coord n × Coord n) :
    x ∈ (Cotangent.pair (sumSq U s) S₀ S₁).fst.carrier ∩
        (Cotangent.pair (sumSq U s) S₀ S₁).snd.carrier ↔
      x.1 ∈ U ∧ (∀ i ∈ s, x.1 i = 0) ∧ x.2 = 0 := by
  have hd : HasFDerivAt (sumSq U s).1
      (∑ i ∈ s, (2 * x.1 i) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i) x.1 :=
    HasFDerivAt.fun_sum fun i _ => by
      simpa using (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).hasFDerivAt.pow 2
        (x := x.1)
  rw [mem_inter_iff, hd.fderiv]
  refine and_congr_right fun _ => and_congr_left' ⟨fun h i hi => ?_, fun h =>
    Finset.sum_eq_zero fun i hi => by
      ext
      simp [h i hi]⟩
  have h1 := congrArg (fun f : Coord n →L[ℂ] ℂ => f (Pi.single i 1)) h
  simpa [Pi.single_apply, hi] using h1

/-- Over the line the zero section and the graph of a function meet in the zeros of the function. -/
theorem exists_inter_eq {α : ℂ → ℂ} (hα : ∀ z, AnalyticAt ℂ α z) : ∃ L : LagrangianPair 1,
    (L.fst.carrier ∩ L.snd.carrier).encard = {z | α z = 0}.encard := by
  have hc : ∀ (α : Coord 1 → Coord 1) (q) (i j : Fin 1),
      fderiv ℂ α q (Pi.single i 1) j = fderiv ℂ α q (Pi.single j 1) i := fun α q i j => by
    rw [Subsingleton.elim i j]
  obtain ⟨L₀, h₀⟩ := exists_graphLagrangian (U := univ) (α := fun _ : Coord 1 => 0) isOpen_univ
    (fun _ _ => analyticAt_const) fun _ _ => hc _ _
  obtain ⟨L₁, h₁⟩ := exists_graphLagrangian (U := univ) (α := fun z _ => α (z 0)) isOpen_univ
    (fun z _ => analyticAt_pi_iff.2 fun _ => AnalyticAt.comp (f := fun z : Coord 1 => z 0) (hα _)
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).analyticAt z))
    fun _ _ => hc _ _
  have h : L₀.carrier ∩ L₁.carrier = (fun z : ℂ => ((fun _ => z, 0) : Coord 1 × Coord 1)) ''
      {z | α z = 0} := by
    rw [h₀, h₁]
    ext x
    constructor
    · rintro ⟨⟨-, hx⟩, -, hx'⟩
      refine ⟨x.1 0, congrFun (hx'.symm.trans hx) 0, Prod.ext (funext fun j => ?_) hx.symm⟩
      rw [Subsingleton.elim j 0]
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨trivial, rfl⟩, trivial, funext fun _ => hz.symm⟩
  refine ⟨⟨L₀, L₁⟩, ?_⟩
  show (L₀.carrier ∩ L₁.carrier).encard = _
  rw [h, Injective.encard_image fun z w hzw => congrFun (congrArg Prod.fst hzw) 0]

/-- Two Lagrangians meet in any number of points, finite or infinite. -/
theorem exists_encard_inter (k : ℕ∞) :
    ∃ L : LagrangianPair 1, (L.fst.carrier ∩ L.snd.carrier).encard = k := by
  induction k using ENat.recTopCoe with
  | top =>
    obtain ⟨L, hL⟩ := exists_inter_eq (α := fun _ => 0) fun _ => analyticAt_const
    exact ⟨L, by simpa using hL⟩
  | coe k =>
    obtain ⟨L, hL⟩ := exists_inter_eq (α := fun z => ∏ i ∈ Finset.range k, (z - i)) fun z =>
      Finset.analyticAt_fun_prod _ fun _ _ => by fun_prop
    have h : {z : ℂ | ∏ i ∈ Finset.range k, (z - i) = 0} = Nat.cast '' (Finset.range k : Set ℕ) := by
      ext z
      simp [Finset.prod_eq_zero_iff, sub_eq_zero, eq_comm (a := z)]
    exact ⟨L, by rw [hL, h, Nat.cast_injective.encard_image, encard_coe_eq_coe_finsetCard,
      Finset.card_range]⟩

/-- A Lagrangian forms a pair with itself. -/
theorem exists_fst_eq_snd : ∃ L : LagrangianPair 1, L.fst = L.snd ∧ L.fst.carrier.Nonempty := by
  obtain ⟨L, hL⟩ := exists_graphLagrangian (U := univ) (α := fun _ : Coord 1 => 0) isOpen_univ
    (fun _ _ => analyticAt_const) fun _ _ i j => by rw [Subsingleton.elim i j]
  exact ⟨⟨L, L⟩, rfl, 0, hL ▸ ⟨trivial, rfl⟩⟩

/-- Continuous maps from the complex line to the symplectic manifold that agree away from zero agree
at zero. -/
theorem eq_of_eqOn_compl (L : LagrangianPair n) {f g : ℂ → L.ambient} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ z ≠ 0, f z = g z) : f 0 = g 0 :=
  congrFun (hf.ext_on (dense_compl_singleton 0) hg h) 0

/-- Where the Lagrangians of a pair meet, the orthogonal complement of the sum of their tangent
spaces is the intersection. -/
theorem orthogonal_iff (L : LagrangianPair n) {x : L.ambient} (h₀ : x ∈ L.fst.carrier)
    (h₁ : x ∈ L.snd.carrier) (w : TangentSpace 𝓘(ℂ, Coord n × Coord n) x) :
    (∀ u v, L.form x ![mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n × Coord n) Subtype.val
        (⟨x, h₀⟩ : L.fst.carrier) u + mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n × Coord n) Subtype.val
        (⟨x, h₁⟩ : L.snd.carrier) v, w] = 0) ↔
      (∃ u, mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n × Coord n) Subtype.val
        (⟨x, h₀⟩ : L.fst.carrier) u = w) ∧
      ∃ v, mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n × Coord n) Subtype.val
        (⟨x, h₁⟩ : L.snd.carrier) v = w := by
  constructor
  · intro h
    refine ⟨SpinLagrangianTests.exists_mfderiv_eq_of_orthogonal L.fst ⟨x, h₀⟩ w fun u => ?_,
      SpinLagrangianTests.exists_mfderiv_eq_of_orthogonal L.snd ⟨x, h₁⟩ w fun v => ?_⟩
    · simpa using h u 0
    · simpa using h 0 v
  · rintro ⟨⟨u, hu⟩, v, hv⟩ u' v'
    have h := L.snd.isotropic ⟨x, h₁⟩ v' v
    rw [hv] at h
    rw [ContinuousAlternatingMap.vecCons_add, h, add_zero, ← hu]
    exact L.fst.isotropic ⟨x, h₀⟩ u' u

/-- Pairs of Lagrangians with volume forms inside a complex vector space come from pairs in complex
symplectic manifolds. -/
theorem exists_isEmbeddedPair {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (L : FarTopology.SkeinFloer.PairData V) :
    ∃ (A : LagrangianPair L.halfDim) (ι : A.ambient → V) (s₀ : ∀ x, A.fst.spin.fibre x)
      (s₁ : ∀ x, A.snd.spin.fibre x), IsEmbeddedPair (L := L) ι s₀ s₁ :=
  SkeinFloer.exists_isEmbeddedPair L

end

end FurtherTheory.LagrangianFloer.LagrangianPairTests
