/-
Adjacency maps with which given labels are compatible.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.Compatibility

/-!
# Adjacency maps for given labels

In every dimension all labels `A` are compatible with some adjacency maps of the source: those that
put the dual of the boundary of a simplex around each of them. The corresponding result for defect
data whose spheres are complexes is `DefectTQFT.exists_defectData_hasLowerSpheres`.

## Main results

* `DefectTQFT.HasDualSpheres.dualSphere_mem`: the duals of boundaries of simplices are spheres of
  the adjacency maps.
* `DefectTQFT.DualLabels.exists_isCompatible`: the adjacency maps.
-/

open OrientedStratified Module Manifold

universe u

namespace DefectTQFT

section

variable {n : ℕ} {s : ℤˣ} {L : Fin (n + 1) → Type u} {F : (adjacencyLevel.{u} n).Maps L}
  {a : ∀ i, L i}

/-- If the adjacency maps `F` put the duals of boundaries of simplices around the labels `a`, then
the dual of the boundary of each simplex of one dimension more, decorated with `a`, is a sphere
of `F`. -/
theorem HasDualSpheres.dualSphere_mem (h : HasDualSpheres s n F a)
    {p : Fin (n + 2) → Euc (n + 1)} (hp : AffineIndependent ℝ p) :
    dualSphere s a hp ∈ modelledSpheres ((adjacencyLevel n).models F) := by
  have ht := isTransverseAt_inner_sphere hp
  refine ⟨isFrontierFinite_ofLargest ht, isSphereOriented_ofLargest ht, isTopOriented_ofLargest ht,
    fun x => ?_⟩
  obtain ⟨k, hk, σ, g, hg, rfl, hgi⟩ := exists_isOrientedIsoAt_fan ht x
  obtain ⟨T, hT, ha, f, hf, ⟨z, hz⟩, hi⟩ := h.isModelledWith hk σ
  refine ⟨T, hT, g ∘ f, hg.comp hf, ⟨z, congrArg g hz⟩, fun y => ?_⟩
  have h1 := (hi y).comp (hgi (f y))
  obtain ⟨i, hy⟩ := ha y
  have h2 : T.dimAt y = i := T.stratum_unique (T.mem_stratum_dimAt y) (by
    have := T.mem_stratum y
    rwa [← hy] at this)
  have h3 : ⟨(dualSphere s a hp).dimAt (g (f y)), Stratification.dimAt_lt _ _⟩ = i :=
    Fin.ext (h1.2.dimAt_eq.trans h2)
  exact ⟨h1, (congrArg (fun i => (⟨i, a i⟩ : Σ i, L i)) h3).trans hy⟩

/-- If the adjacency maps `F` put the duals of boundaries of simplices around the labels `a`, then
the duals of the boundaries of simplices of one dimension more form two classes of spheres of `F`,
one for each orientation of the simplex, and these are the reverse of each other. -/
theorem HasDualSpheres.exists_isDual (h : HasDualSpheres s n F a) :
    ∃ f : ℤˣ → SphereClass ((adjacencyLevel n).models F),
      (f 1).IsReverse (f (-1)) ∧ ∀ ε, (f ε).IsDual s a ε := by
  let b := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
  let b' := b.unitsSMul fun _ => Units.map (Int.castRingHom ℝ) s
  let p : Fin (n + 2) → Euc (n + 1) := Fin.cons 0 b'
  have hpb : PL.simplexFrame p = b' := funext fun i => sub_zero (b' i)
  have hp : AffineIndependent ℝ p := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ p 0,
      ← linearIndependent_equiv (finSuccAboveEquiv 0)]
    exact (hpb ▸ b'.linearIndependent : LinearIndependent ℝ (PL.simplexFrame p))
  obtain ⟨R, hR⟩ : ∃ R : Euc (n + 1) ≃ₗᵢ[ℝ] Euc (n + 1),
      LinearMap.det (R.toLinearEquiv : Euc (n + 1) →ₗ[ℝ] Euc (n + 1)) = -1 :=
    ⟨_, det_reflection_orthogonal_span_singleton (EuclideanSpace.single 0 1) (by simp)⟩
  have hRp : AffineIndependent ℝ (R ∘ p) :=
    hp.map' R.toLinearEquiv.toLinearMap.toAffineMap R.injective
  have hc : SphereClass.IsReverse (N := (adjacencyLevel n).models F)
      (Quot.mk _ ⟨_, h.dualSphere_mem hp⟩) (Quot.mk _ ⟨_, h.dualSphere_mem hRp⟩) :=
    ⟨_, _, rfl, rfl, rev_dualSphere_equivalent a hp (hR ▸ by norm_num) hRp⟩
  have hd : SphereClass.IsDual (N := (adjacencyLevel n).models F)
      (Quot.mk _ ⟨_, h.dualSphere_mem hp⟩) s a 1 :=
    ⟨p, hp, h.dualSphere_mem hp, rfl, by
      rw [hpb, b.det_unitsSMul_self]
      simp [SignedModel.sign, ← mul_pow]⟩
  refine ⟨fun ε => if ε = 1 then Quot.mk _ ⟨_, h.dualSphere_mem hp⟩ else
    Quot.mk _ ⟨_, h.dualSphere_mem hRp⟩, by simpa using hc, fun ε => ?_⟩
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simpa using hd
  · simpa using hd.of_isReverse hc

/-- Some adjacency maps put the dual of the boundary of a simplex around each of the labels `a`. -/
theorem exists_hasDualSpheres (a : ∀ i, L i) :
    ∃ F : (adjacencyLevel.{u} n).Maps L, HasDualSpheres s n F a := by
  induction n with
  | zero => exact ⟨⟨⟩, trivial⟩
  | succ n ih =>
    obtain ⟨F, hF⟩ := ih fun i => a i.succ
    obtain ⟨f, hf, hd⟩ := hF.exists_isDual
    exact ⟨⟨F, fun _ => f, fun _ => hf⟩, hF, hd 1⟩

end

/-- **All labels are compatible with some adjacency maps**, in every dimension: there are some that
put around each of the labels `A` the dual of the boundary of a simplex. -/
theorem DualLabels.exists_isCompatible {m : ℕ} {L : Fin (m + 2) → Type u} (A : DualLabels L) :
    ∃ F : (adjacencyLevel.{u} (m + 1)).Maps L, A.IsCompatible F := by
  obtain ⟨F, hF⟩ := exists_hasDualSpheres A.label
  obtain ⟨f, hf, hd⟩ := hF.exists_isDual
  exact ⟨⟨F, fun _ => f, fun _ => hf⟩, hF, hd 1, hd (-1)⟩

end DefectTQFT
