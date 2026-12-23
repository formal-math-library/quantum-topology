import Canon.Lemmas.CubeComplex.Cubulation.Separation
import Canon.Lemmas.CubeComplex.Cubulation.System
import Canon.Lemmas.SurfaceSubgroups.Pocset.Quotient

/-!
# The cubulation criterion for hyperbolic groups

Let a group act by automorphisms, coboundedly and with a finite vertex stabiliser, on a
hyperbolic graph with finite balls, and let a family of walls be invariant, locally finite, with
uniformly quasiconvex frontiers and separating deeply. Then the group acts properly and
cocompactly on the dual halfspace system, and when it is torsion-free it acts freely and
cocompactly on the dual CAT(0) cube complex (Sageev, Bergeron–Wise).

## Main results

* `CubeComplex.WallFamily.exists_halfspaceSystem`: the proper cocompact action.
* `CubeComplex.WallFamily.exists_cubulation`: the free cocompact cubulation.
-/

open MulAction SurfaceSubgroups.Pocset SimpleGraph
open scoped Pointwise

namespace CubeComplex.WallFamily

universe u v

variable {G : Type u} {V : Type v} [Group G] [MulAction G V] {W : WallFamily G V}
  {Γ : SimpleGraph V} {k : ℝ} {κ D L : ℕ} {o : V}

/-- A group with a family of walls that grow linearly with the distance acts properly and
cocompactly on the dual halfspace system. -/
theorem exists_halfspaceSystem_of_count (h : Γ.IsCentredHyperbolic k)
    (hadj : ∀ (g : G) (v w : V), Γ.Adj v w → Γ.Adj (g • v) (g • w))
    (hball : ∀ v n, {w | Γ.dist v w ≤ n}.Finite)
    (hqc : W.HasQuasiconvexFrontiers Γ κ) (hloc : W.IsLocallyFinite Γ)
    (hcob : ∀ v, ∃ g : G, Γ.dist (g • o) v ≤ D) (hL : 0 < L)
    (hcount : ∀ u v, Γ.dist u v / L ≤ {A : W.Half | u ∈ A.1 ∧ v ∉ A.1}.ncard)
    (hstab : {g : G | g • o = o}.Finite) :
    ∃ (V' P' : Type v) (_ : MulAction G V') (_ : MulAction G P')
      (X : CubeComplex.HalfspaceSystem V' P'), Nonempty V' ∧
      (∀ (g : G) {a p b}, X.Step a p b → X.Step (g • a) (g • p) (g • b)) ∧
      Finite (orbitRel.Quotient G V') ∧ (∀ a, {p | ∃ b, X.Step a p b}.Finite) ∧
      ∀ a : V', (stabilizer G a : Set G).Finite := by
  have hb : Bounded (base h.1 hloc o) := bounded_base h hadj hball hqc hloc hcob
  have hfin := finite_isMaxCrossing_orbits h hadj hball hqc hloc hcob
  have hst : ∀ a : Vertex (base h.1 hloc o), {g : G | g • a = a}.Finite := fun a =>
    (finite_setOf_smul_eq_of_count h.1 hball hloc hL hcount hstab a.2.1 a.2.2).subset fun g hg =>
      (Vertex.smul_val g a).symm.trans (congrArg Subtype.val hg)
  exact ⟨Vertex (base h.1 hloc o), Wall (base h.1 hloc o), inferInstance, inferInstance,
    halfspaceSystem _, inferInstance, fun g _ _ _ hs => step_smul g hs,
    finite_orbits_vertices hb hfin, fun a => finite_next hb hfin a (hst a),
    fun a => (hst a).subset fun g hg => mem_stabilizer_iff.1 hg⟩

/-- A group with a deeply separating family of walls acts properly and cocompactly on the dual
halfspace system. -/
theorem exists_halfspaceSystem (h : Γ.IsCentredHyperbolic k)
    (hadj : ∀ (g : G) (v w : V), Γ.Adj v w → Γ.Adj (g • v) (g • w))
    (hball : ∀ v n, {w | Γ.dist v w ≤ n}.Finite)
    (hqc : W.HasQuasiconvexFrontiers Γ κ) (hloc : W.IsLocallyFinite Γ)
    (hcob : ∀ v, ∃ g : G, Γ.dist (g • o) v ≤ D) (hsep : W.SeparatesDeeply Γ κ L)
    (hstab : {g : G | g • o = o}.Finite) :
    ∃ (V' P' : Type v) (_ : MulAction G V') (_ : MulAction G P')
      (X : CubeComplex.HalfspaceSystem V' P'), Nonempty V' ∧
      (∀ (g : G) {a p b}, X.Step a p b → X.Step (g • a) (g • p) (g • b)) ∧
      Finite (orbitRel.Quotient G V') ∧ (∀ a, {p | ∃ b, X.Step a p b}.Finite) ∧
      ∀ a : V', (stabilizer G a : Set G).Finite :=
  exists_halfspaceSystem_of_count h hadj hball hqc hloc hcob (hsep.pos o)
    (div_le_ncard_separating h.1 hqc hloc hsep) hstab

/-- A torsion-free group with a deeply separating family of walls acts freely and cocompactly by
cubical automorphisms on a CAT(0) cube complex. -/
theorem exists_cubulation (h : Γ.IsCentredHyperbolic k)
    (hadj : ∀ (g : G) (v w : V), Γ.Adj v w → Γ.Adj (g • v) (g • w))
    (hball : ∀ v n, {w | Γ.dist v w ≤ n}.Finite)
    (hqc : W.HasQuasiconvexFrontiers Γ κ) (hloc : W.IsLocallyFinite Γ)
    (hcob : ∀ v, ∃ g : G, Γ.dist (g • o) v ≤ D) (hsep : W.SeparatesDeeply Γ κ L)
    (hstab : {g : G | g • o = o}.Finite) (htf : ∀ g : G, IsOfFinOrder g → g = 1) :
    ∃ (X : Type v) (_ : TopologicalSpace X) (K : CubeComplex X) (_ : MulAction G X),
      K.IsCATZero ∧ K.IsCubicalAction G ∧ IsCancelSMul G X ∧
        CompactSpace (orbitRel.Quotient G X) := by
  have hb : Bounded (base h.1 hloc o) := bounded_base h hadj hball hqc hloc hcob
  have hfree : ∀ g : G, g ≠ 1 → ∀ p : Point (base h.1 hloc o), g • p ≠ p := by
    refine fun g hg p => smul_ne_self (fun g hg n hn ω hω hω' he => hg (htf g ?_)) hg p
    have hfin : (stabilizer G ω : Set G).Finite :=
      (finite_setOf_smul_eq h.1 hball hqc hloc hsep hstab hω hω').subset fun x hx =>
        mem_stabilizer_iff.1 hx
    have := hfin.to_subtype
    have hord : IsOfFinOrder (g ^ n) := (stabilizer G ω).subtype.isOfFinOrder
      (isOfFinOrder_of_finite ⟨g ^ n, mem_stabilizer_iff.2 he⟩)
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, htf _ hord⟩
  exact ⟨Point (base h.1 hloc o), inferInstance, complex _ hb, inferInstance, isCATZero hb,
    isCubicalAction hb, isCancelSMul hfree,
    compactSpace_quotient hb (finite_isMaxCrossing_orbits h hadj hball hqc hloc hcob)⟩

end CubeComplex.WallFamily
