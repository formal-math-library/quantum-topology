import Canon.Bridge.Proofs.MullerSkein.EdgeSeparation
import Canon.Bridge.Proofs.MullerSkein.SeedBounds.BalancedTrace
import Canon.Bridge.Proofs.MullerSkein.Value
import Canon.Lemmas.Skein.IntervalCollapse.Tangle
import Canon.Lemmas.Skein.MullerMonomials.Independent
import Canon.Other.Proofs.Lemmas.Skein.BasedQuantumTorus.Embedding
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.Transport
import Canon.Other.Proofs.QuantumGroup.Cluster.MarkedSurface

/-!
# The comparison map is injective

A homomorphism from the Muller algebra of a triangulated surface to the skein algebra that sends
links to the classes of their lifts is injective, when the parameter is not a root of unity and
some homomorphism of the skein algebra to a ring without zero divisors does not kill the edges.
Every element times a monomial in the edges is a polynomial in them, and the ordered monomials in
the edges stay independent in the skein algebra: they differ in their commutation with the edges
or in their numbers of ends.

## Main results

* `Canon.BasedQuantumTorus.injective_of_linearIndependent_prod_pow`;
* `Canon.IdealTriangulation.IsEdgeLink.isHomogeneous_liftValue`;
* `Canon.IdealTriangulation.injective_of_apply_isEdgeLink_ne_zero`.
-/

noncomputable section

open Set Matrix
open scoped Manifold ContDiff

namespace Canon.BasedQuantumTorus

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R] {u : Rˣ}
  {Λ : Matrix ι ι ℤ} {A : Type*} [Ring A] [Algebra R A] {φ : A →ₐ[R] BasedQuantumTorus u Λ}
  {x : ι → A}

/-- A product of powers of preimages of the generators goes to a multiple of a monomial. -/
theorem exists_apply_prod_pow (hx : ∀ i, φ (x i) = gen u Λ i) (α : ι → ℕ) :
    ∀ l : List ι, ∃ c : Rˣ, φ (l.map fun e => x e ^ α e).prod =
      (c : R) • monomial u Λ (l.map fun e => (α e : ℤ) • (Pi.single e 1 : ι → ℤ)).sum
  | [] => ⟨1, by simp⟩
  | e :: l => by
    obtain ⟨c, hc⟩ := exists_apply_prod_pow hx α l
    have hpow : ∀ n : ℕ, ∃ c : Rˣ,
        φ (x e ^ n) = (c : R) • monomial u Λ ((n : ℤ) • (Pi.single e 1 : ι → ℤ)) := fun n => by
      induction n with
      | zero => exact ⟨1, by simp⟩
      | succ n ih =>
        obtain ⟨c, hc⟩ := ih
        refine ⟨c * u ^ (((n : ℤ) • (Pi.single e 1 : ι → ℤ)) ⬝ᵥ Λ.mulVec (Pi.single e 1)), ?_⟩
        rw [pow_succ, map_mul, hc, hx, gen, smul_mul_assoc, monomial_mul_monomial, smul_smul,
          Nat.cast_succ, add_smul, one_smul, Units.val_mul]
    obtain ⟨c', hc'⟩ := hpow (α e)
    refine ⟨c' * c * u ^ (((α e : ℤ) • (Pi.single e 1 : ι → ℤ)) ⬝ᵥ
      Λ.mulVec (l.map fun e => (α e : ℤ) • (Pi.single e 1 : ι → ℤ)).sum), ?_⟩
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [map_mul, hc, hc', smul_mul_smul_comm, monomial_mul_monomial, smul_smul, Units.val_mul,
      Units.val_mul]

/-- An algebra map on an algebra inside a quantum torus is injective when it keeps the ordered
monomials in the preimages of the generators linearly independent. -/
theorem injective_of_linearIndependent_prod_pow (hφ : Function.Injective φ)
    (hx : ∀ i, φ (x i) = gen u Λ i) {l : List ι} (hl : l.Nodup) (hl' : ∀ i, i ∈ l) {B : Type*}
    [Ring B] [Algebra R B] (ψ : A →ₐ[R] B)
    (hind : LinearIndependent R fun α : ι → ℕ => ψ (l.map fun e => x e ^ α e).prod) :
    Function.Injective ψ := by
  set mon : (ι → ℕ) → A := fun α => (l.map fun e => x e ^ α e).prod with hmon
  let M : Submodule R (BasedQuantumTorus u Λ) :=
    Submodule.span R (range fun α : ι → ℕ => monomial u Λ fun e => (α e : ℤ))
  have hmul : ∀ a ∈ M, ∀ b ∈ M, a * b ∈ M := fun a ha b hb => by
    induction ha using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨α, rfl⟩ := h
      induction hb using Submodule.span_induction with
      | mem _ h =>
        obtain ⟨β, rfl⟩ := h
        rw [monomial_mul_monomial]
        refine M.smul_mem _ (Submodule.subset_span ⟨α + β, congrArg _ ?_⟩)
        funext e
        simp
      | zero => simp
      | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
      | smul c x _ hx => rw [mul_smul_comm]; exact M.smul_mem c hx
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
    | smul c x _ hx => rw [smul_mul_assoc]; exact M.smul_mem c hx
  have h1 : (1 : BasedQuantumTorus u Λ) ∈ M :=
    Submodule.subset_span ⟨0, (congrArg (monomial u Λ) (funext fun _ => Nat.cast_zero)).trans
      (monomial_zero u Λ)⟩
  have hM : M ≤ (Submodule.span R (range mon)).map φ.toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨α, rfl⟩
    obtain ⟨c, hc⟩ := exists_apply_prod_pow hx α l
    have hsum : (l.map fun e => (α e : ℤ) • (Pi.single e 1 : ι → ℤ)).sum =
        fun e => (α e : ℤ) := by
      rw [← List.sum_toFinset _ hl]
      funext e
      simp [Finset.sum_apply, Pi.single_apply, hl']
    rw [hsum] at hc
    refine ⟨((c⁻¹ : Rˣ) : R) • mon α,
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩), ?_⟩
    simp [hmon, hc, smul_smul]
  -- so polynomials in the generators are combinations of the ordered monomials
  have hspan : ∀ z ∈ Algebra.adjoin R (range x), z ∈ Submodule.span R (range mon) := fun z hz => by
    have hzM : φ z ∈ M := by
      induction hz using Algebra.adjoin_induction with
      | mem _ h =>
        obtain ⟨i, rfl⟩ := h
        refine Submodule.subset_span ⟨Pi.single i 1, ?_⟩
        rw [hx, gen]
        refine congrArg _ (funext fun e => ?_)
        simp [Pi.single_apply]
      | algebraMap r =>
        rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
        exact M.smul_mem r h1
      | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
      | mul a b _ _ ha hb => rw [map_mul]; exact hmul _ ha _ hb
    obtain ⟨y, hy, hy'⟩ := hM hzM
    exact hφ hy' ▸ hy
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨a, m, z, -, hz, hm, hz'⟩ := exists_apply_eq_monomial_mul hx (φ y)
  obtain rfl : z = m * y := hφ (by rw [map_mul, hm, hz'])
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (hspan _ hz)
  rw [← Finsupp.linearCombination_apply R] at hc
  have hzero : c = 0 := linearIndependent_iff.1 hind c <| by
    rw [show (fun α : ι → ℕ => ψ (l.map fun e => x e ^ α e).prod) = ⇑ψ.toLinearMap ∘ mon from rfl,
      ← LinearMap.map_finsupp_linearCombination, AlgHom.toLinearMap_apply, hc, map_mul, hy,
      mul_zero]
  have h : monomial u Λ a * φ y = 0 := by rw [← hz', ← hc, hzero, map_zero, map_zero]
  exact hφ (by rw [map_zero]; exact (isUnit_monomial u Λ a).mul_right_eq_zero.1 h)

end Canon.BasedQuantumTorus

namespace Canon.IdealTriangulation

open _root_.Canon.MarkedSurface BasedQuantumTorus

variable {S : MarkedSurface} (T : IdealTriangulation S)

/-- The numbers of ends of an edge at the points of the surface. -/
private def edgeEnds (i : Fin T.numEdges) (p : S.carrier) : ℕ :=
  open Classical in
  (if (T.edge i).toFun 0 = p then 1 else 0) + if (T.edge i).toFun 1 = p then 1 else 0

variable {T} {k : Type*} [CommRing k] {v : kˣ}

/-- A homomorphism of skein algebras that keeps tangles as point sets, from the marked points to
an end locus whose components separate them, takes the class of an edge link to an element with,
in the component of every marked point, the ends of its edge. -/
theorem IsEdgeLink.isHomogeneous_liftValue (hS : S.BoundaryMarked)
    (o : _root_.Manifold.Orientation (𝓡∂ 2) S.carrier) {P : Set S.carrier}
    (hsub : (S.marked : Set S.carrier) ⊆ P)
    (hsep : ∀ p ∈ S.marked, ∀ q ∈ S.marked, q ∈ connectedComponentIn P p → q = p)
    (F : _root_.Skein.MullerSkein o (S.marked : Set S.carrier) k (v ^ 2) →ₐ[k]
      _root_.Skein.MullerSkein o P k (v ^ 2))
    (hF : ∀ (U₀ : _root_.Skein.MarkedTangle (𝓡∂ 2) (S.marked : Set S.carrier))
      (U : _root_.Skein.MarkedTangle (𝓡∂ 2) P), U.1.1 = U₀.1.1 →
      F (_root_.Skein.MullerSkein.mk o _ k (v ^ 2) U₀) =
        _root_.Skein.MullerSkein.mk o P k (v ^ 2) U)
    {i : Fin T.numEdges} {L : MarkedSurface.Link S} (hL : T.IsEdgeLink i L) :
    _root_.Skein.MullerSkein.IsHomogeneous
      (fun p : S.marked => connectedComponentIn P (p : S.carrier)) (fun p => edgeEnds T i p.1)
      (F (liftValue hS o v L)) := by
  classical
  rw [liftValue, map_smul]
  refine _root_.Skein.MullerSkein.IsHomogeneous.smul _ ?_ _
  set H := (Link.exists_isLiftHeight hS L).choose_spec.2.choose_spec
  have hpar := (H.isTangleParam hS).of_subset_of_separated hsub hsep
  rw [liftClass, hF (liftTangle hS H)
    ⟨(liftTangle hS H).1, _, _, _, _, fun _ _ => (), hpar, rfl, rfl⟩ rfl]
  refine Submodule.subset_span ⟨_, funext fun p => ?_, rfl⟩
  refine Eq.trans (_root_.Skein.StatedTangle.endCount_eq _ hpar rfl _) ?_
  obtain ⟨⟨hn, -, harc⟩, hhom⟩ := hL
  have : Subsingleton (Fin L.numCurves) := hn ▸ inferInstance
  let j : Fin L.numCurves := ⟨0, hn ▸ zero_lt_one⟩
  have hcard : Fintype.card (ShiftBoxes.ArcIndex L) = 1 :=
    Fintype.card_eq_one_iff.2 ⟨⟨j, (harc j).1⟩, fun y => Subtype.ext (Subsingleton.elim _ _)⟩
  let z : Fin (Fintype.card (ShiftBoxes.ArcIndex L)) := ⟨0, hcard ▸ zero_lt_one⟩
  have : Unique (Fin (Fintype.card (ShiftBoxes.ArcIndex L))) :=
    { default := z, uniq := fun a => Fin.ext (by have := a.2; simp only [z]; omega) }
  obtain ⟨b, G, -, h0, h1, hs, -⟩ := hhom j
  have e0 : L.curve j 0 = (T.edge i).toFun (bif b then 1 - 0 else 0) :=
    ((hs 1 (by norm_num)).1).symm.trans (h1 0 (by norm_num))
  have e1 : L.curve j 1 = (T.edge i).toFun (bif b then 1 - 1 else 1) :=
    ((hs 1 (by norm_num)).2).symm.trans (h1 1 (by norm_num))
  have hj : ∀ a, ShiftBoxes.arcOf L a = j := fun a => Subsingleton.elim _ _
  have hmem : ∀ x ∈ S.marked, x ∈ connectedComponentIn P p.1 ↔ x = p.1 := fun x hx =>
    ⟨hsep p.1 p.2 x hx, fun h => by rw [h]; exact mem_connectedComponentIn (hsub p.2)⟩
  show _root_.Skein.paramEndCount (liftArc L _ _) (connectedComponentIn P p.1) = _
  rw [_root_.Skein.paramEndCount, Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_bool]
  simp only [liftArc, _root_.Skein.verticalBand, hj, _root_.Skein.endParam, Bool.cond_false,
    Bool.cond_true, e0, e1, edgeEnds]
  cases b <;> simp [hmem, (T.edge i).zero_mem, (T.edge i).one_mem, add_comm]

variable (T)

/-- **The comparison map is injective** when an algebra homomorphism to a ring without zero
divisors does not kill the edges and the parameter is not a root of unity. The end locus of the
skein algebra may be larger than the marked points, with one of them in each component at most. -/
theorem injective_of_apply_isEdgeLink_ne_zero [IsDomain k] (hS : S.BoundaryMarked)
    (o : _root_.Manifold.Orientation (𝓡∂ 2) S.carrier) (hv : ∀ n : ℤ, v ^ n = 1 → n = 0)
    {P : Set S.carrier} (hsub : (S.marked : Set S.carrier) ⊆ P)
    (hsep : ∀ p ∈ S.marked, ∀ q ∈ S.marked, q ∈ connectedComponentIn P p → q = p)
    (F : _root_.Skein.MullerSkein o (S.marked : Set S.carrier) k (v ^ 2) →ₐ[k]
      _root_.Skein.MullerSkein o P k (v ^ 2))
    (hF : ∀ (U₀ : _root_.Skein.MarkedTangle (𝓡∂ 2) (S.marked : Set S.carrier))
      (U : _root_.Skein.MarkedTangle (𝓡∂ 2) P), U.1.1 = U₀.1.1 →
      F (_root_.Skein.MullerSkein.mk o _ k (v ^ 2) U₀) =
        _root_.Skein.MullerSkein.mk o P k (v ^ 2) U)
    (ψ : MullerAlgebra S k v →ₐ[k] _root_.Skein.MullerSkein o P k (v ^ 2))
    (hψ : ∀ L, ψ (MullerAlgebra.mk k v L) = F (liftValue hS o v L)) {D : Type*} [Ring D]
    [NoZeroDivisors D] [Nontrivial D] [Algebra k D]
    (hD : Function.Injective (algebraMap k D))
    (θ : _root_.Skein.MullerSkein o P k (v ^ 2) →ₐ[k] D)
    (hθ : ∀ i L, T.IsEdgeLink i L → θ (F (liftValue hS o v L)) ≠ 0) : Function.Injective ψ := by
  classical
  obtain ⟨μ, hμ, hbal, hval⟩ := hS.hasBalancedTraces_any v T
  obtain ⟨φ, hφ, hφv, -⟩ := T.exists_torusEmbedding hS μ hμ hbal hval
  choose L hL using fun i => T.exists_isEdgeLink hS i
  set l := List.finRange T.numEdges
  refine injective_of_linearIndependent_prod_pow hφ (x := fun i => MullerAlgebra.mk k v (L i))
    (fun i => hφv i _ (hL i)) (List.nodup_finRange _) List.mem_finRange ψ ?_
  have hfun : (fun α : Fin T.numEdges → ℕ =>
      ψ (l.map fun e => MullerAlgebra.mk k v (L e) ^ α e).prod) =
      fun α => (l.map fun e => F (liftValue hS o v (L e)) ^ α e).prod := by
    funext α
    rw [map_list_prod, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun e _ => by simp [hψ])
  rw [hfun]
  refine _root_.Skein.MullerSkein.linearIndependent_prod_pow
    (C := fun p : S.marked => connectedComponentIn P (p : S.carrier)) ?_ hD θ v hv _
    (T.gluing.orientationMatrix - T.gluing.orientationMatrix.transpose) ?_
    (fun e => hθ e _ (hL e)) (n := fun i p => edgeEnds T i p.1)
    (fun e => (hL e).isHomogeneous_liftValue hS o hsub hsep F hF) l (List.nodup_finRange _)
    List.mem_finRange ?_
  · intro p x hx hxp
    rw [connectedComponentIn_eq hxp]
  · intro i j
    have h : MullerAlgebra.mk k v (L i) * MullerAlgebra.mk k v (L j) =
        ((v ^ (T.gluing.orientationMatrix i j - T.gluing.orientationMatrix j i) : kˣ) : k) •
          (MullerAlgebra.mk k v (L j) * MullerAlgebra.mk k v (L i)) := hφ (by
      rw [map_mul, map_smul, map_mul, hφv i _ (hL i), hφv j _ (hL j)]
      exact gen_mul_gen v _ i j)
    rw [← hψ, ← hψ, ← map_mul, h, map_smul, map_mul]
    rfl
  · intro x hx hdeg
    refine T.eq_zero_of_orientationMatrix_mulVec hS x ?_ fun p => ?_
    · have hΛ : T.gluing.orientationMatrix - T.gluing.orientationMatrix.transpose =
          (2 : ℤ) • T.gluing.orientationMatrix := Matrix.ext fun i j => by
        simp [TriangleGluing.orientationMatrix]
        ring
      rw [hΛ, Matrix.smul_mulVec] at hx
      exact (smul_eq_zero.1 hx).resolve_left two_ne_zero
    · by_cases hp : p ∈ S.marked
      · refine (Finset.sum_congr rfl fun e _ => ?_).trans (hdeg ⟨p, hp⟩)
        simp [edgeEnds]
      · refine Finset.sum_eq_zero fun e _ => ?_
        rw [if_neg fun h : (T.edge e).toFun 0 = p => hp (h ▸ (T.edge e).zero_mem),
          if_neg fun h : (T.edge e).toFun 1 = p => hp (h ▸ (T.edge e).one_mem), add_zero, mul_zero]

end Canon.IdealTriangulation

end
