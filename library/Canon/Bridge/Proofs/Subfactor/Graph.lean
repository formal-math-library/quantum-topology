import Canon.Bridge.Proofs.Subfactor.Lattice
import Canon.LambdaLattice.StronglyAmenable
import Canon.Subfactor.StronglyAmenable
import Canon.Other.Proofs.Lemmas.Subfactor.GraphNorm
import Canon.Other.Proofs.Lemmas.Subfactor.MinimalProjection
import Canon.Other.Proofs.Subfactor.StandardInvariant

/-!
# Bridge: principal graph and ergodic core of a standard invariant

A tower of the other part of the library whose algebras `A k` are the algebras `A 0 k` of a λ-lattice,
inclusions and Jones projections included, has a principal graph of the same norm, and the trace
of a λ-lattice that is extremal on `⋃ j, A i j` is an extreme tracial state of that sequence of
algebras. So a Jones tower with an amenable standard invariant whose trace is extremal on
`⋃ j, A 0 j` has an amenable principal graph and an extreme trace on the row `N′ ∩ M_k`.
-/

open scoped ENNReal ComplexOrder
open Module

namespace PointedGraph

universe u v

/-- Graphs of the two parts of the library with a bijection of vertices that keeps the edge counts have the
same norm. -/
theorem graphNorm_other_eq {V : Type u} (G : PointedGraph V) (G' : Canon.Subfactor.PointedGraph.{v})
    (f : V ≃ G'.V) (hadj : ∀ x y, G'.mult (f x) (f y) = G.adj x y) :
    G'.graphNorm = G.graphNorm := by
  let G'' : Canon.Subfactor.PointedGraph.{u} := ⟨V, G.adj, G.adj_comm, f.symm G'.base⟩
  have hiso : G''.IsIsomorphic G' := ⟨f, hadj, f.apply_symm_apply _⟩
  rw [← hiso.graphNorm_eq]
  exact iSup_subtype'

end PointedGraph

namespace Subfactor

universe v w

variable {𝔅 : Type v} [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
  {A : ℕ → Type w} [∀ k, Ring (A k)] [∀ k, Algebra ℂ (A k)] [∀ k, StarRing (A k)]

/-- A projection of a finite-dimensional subalgebra is minimal in the sense of the λ-lattice exactly when it has no
subprojections in it other than itself and zero. -/
theorem isMinimalProjection_iff_other (S : StarSubalgebra ℂ 𝔅) [FiniteDimensional ℂ S]
    (t : 𝔅 →ₗ[ℂ] ℂ) (ht : ∀ x ∈ S, x ≠ 0 → 0 < t (star x * x)) (p : S) :
    LambdaLattice.IsMinimalProjection S p.1 ↔ Canon.Subfactor.IsMinimalProjection p := by
  constructor
  · rintro ⟨-, hp, h0, hmin⟩
    refine ⟨⟨Subtype.ext hp.isIdempotentElem.eq, Subtype.ext hp.isSelfAdjoint⟩,
      fun h => h0 (congrArg Subtype.val h), fun q hq hqp => ?_⟩
    have hqp' : q.1 * p.1 = q.1 := congrArg Subtype.val hqp
    have hqs : star q.1 = q.1 := congrArg Subtype.val hq.isSelfAdjoint
    have hpq : p.1 * q.1 = q.1 := by
      have := congrArg star hqp'
      rwa [star_mul, hp.isSelfAdjoint.star_eq, hqs] at this
    obtain ⟨c, hc⟩ := hmin q.1 q.2
    rw [hpq, hqp'] at hc
    have h2 : q.1 * q.1 = q.1 := congrArg Subtype.val hq.isIdempotentElem.eq
    rw [hc, smul_mul_smul_comm, hp.isIdempotentElem.eq] at h2
    rcases eq_or_ne c 0 with rfl | hc0
    · exact Or.inl (Subtype.ext (by simpa using hc))
    · have h3 : c * c = c := smul_left_injective ℂ h0 h2
      exact Or.inr (Subtype.ext (by
        simpa [mul_left_cancel₀ hc0 (h3.trans (mul_one c).symm)] using hc))
  · intro h
    refine ⟨p.2, ⟨congrArg Subtype.val h.1.isIdempotentElem.eq,
      congrArg Subtype.val h.1.isSelfAdjoint⟩, fun h0 => h.2.1 (Subtype.ext h0), fun x hx => ?_⟩
    obtain ⟨c, hc⟩ := h.exists_mul_mul_eq_smul
      (φ := t.comp S.subtype.toAlgHom.toLinearMap)
      (fun y hy => ht y.1 y.2 fun h0 => hy (Subtype.ext h0)) ⟨x, hx⟩
    exact ⟨c, congrArg Subtype.val hc⟩

/-- Minimal projections in the sense of the other part of the library are kept by bijective maps of
star-algebras. -/
theorem isMinimalProjection_other_map_iff {B C : Type*} [Ring B] [StarRing B] [Algebra ℂ B]
    [Ring C] [StarRing C] [Algebra ℂ C] (g : B →⋆ₐ[ℂ] C) (hg : Function.Bijective g) (p : B) :
    Canon.Subfactor.IsMinimalProjection (g p) ↔ Canon.Subfactor.IsMinimalProjection p := by
  have hproj : ∀ q, IsStarProjection (g q) ↔ IsStarProjection q := fun q =>
    ⟨fun h => ⟨hg.1 (by rw [map_mul]; exact h.isIdempotentElem.eq),
      hg.1 (by rw [map_star]; exact h.isSelfAdjoint)⟩, fun h => h.map g⟩
  refine ⟨fun h => ⟨(hproj p).1 h.1, fun h0 => h.2.1 (by rw [h0, map_zero]), fun q hq hqp => ?_⟩,
    fun h => ⟨(hproj p).2 h.1, fun h0 => h.2.1 (hg.1 (h0.trans (map_zero g).symm)),
      fun q' hq hqp => ?_⟩⟩
  · exact (h.2.2 (g q) (hq.map g) (by rw [← map_mul, hqp])).imp
      (fun h => hg.1 (h.trans (map_zero g).symm)) fun h => hg.1 h
  · obtain ⟨q, rfl⟩ := hg.2 q'
    exact (h.2.2 q ((hproj q).1 hq) (hg.1 (by rw [map_mul, hqp]))).imp
      (fun h => by rw [h, map_zero]) fun h => by rw [h]

variable (A₀ : ℕ → StarSubalgebra ℂ 𝔅) (e₀ : ℕ → 𝔅) (e : ∀ k, A (k + 2)) (g : ∀ k, A₀ k →⋆ₐ[ℂ] A k)

/-- The basic ideals agree along levelwise isomorphisms that carry the Jones projections over. -/
theorem mem_basicIdeal_iff_other (he₀zero : e₀ 0 = 0)
    (he₀mem : ∀ k, e₀ (k + 1) ∈ A₀ (k + 2)) (hg : ∀ k, Function.Bijective (g k))
    (he : ∀ k (h : e₀ (k + 1) ∈ A₀ (k + 2)), g (k + 2) ⟨e₀ (k + 1), h⟩ = e k)
    (k : ℕ) (p : A₀ k) :
    g k p ∈ Canon.Subfactor.basicIdeal e k ↔ p.1 ∈ projectionIdeal A₀ e₀ k := by
  have hbot : ∀ m, m ≤ 1 → projectionIdeal A₀ e₀ m = ⊥ := fun m hm => by
    rw [projectionIdeal, Submodule.span_eq_bot]
    rintro a ⟨x, -, y, -, rfl⟩
    rw [show m - 1 = 0 by omega, he₀zero, mul_zero, zero_mul]
  have hsmall : ∀ m, m ≤ 1 → ∀ q : A₀ m, (g m q = 0 ↔ q.1 ∈ projectionIdeal A₀ e₀ m) := fun m hm q => by
    rw [hbot m hm, Submodule.mem_bot, map_eq_zero_iff _ (hg m).1, ← ZeroMemClass.coe_eq_zero]
  match k with
  | 0 => exact (Submodule.mem_bot ℂ).trans (hsmall 0 zero_le_one p)
  | 1 => exact (Submodule.mem_bot ℂ).trans (hsmall 1 le_rfl p)
  | k + 2 =>
    have hmem : e₀ (k + 1) ∈ A₀ (k + 2) :=
      he₀mem k
    let S : Submodule ℂ (A₀ (k + 2)) := Submodule.span ℂ
      (Set.range fun ab : A₀ (k + 2) × A₀ (k + 2) => ab.1 * ⟨_, hmem⟩ * ab.2)
    let s : A₀ (k + 2) →ₗ[ℂ] 𝔅 := (A₀ (k + 2)).toSubalgebra.val.toLinearMap
    let g' : A₀ (k + 2) →ₗ[ℂ] A (k + 2) := (g (k + 2)).toAlgHom.toLinearMap
    have h1 : projectionIdeal A₀ e₀ (k + 2) = S.map s := by
      rw [Submodule.map_span, projectionIdeal]
      refine congrArg (Submodule.span ℂ) (Set.ext fun a => ⟨?_, ?_⟩)
      · rintro ⟨x, hx, y, hy, rfl⟩
        exact ⟨_, ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩, rfl⟩
      · rintro ⟨_, ⟨⟨x, y⟩, rfl⟩, rfl⟩
        exact ⟨x, x.2, y, y.2, rfl⟩
    have h2 : Canon.Subfactor.basicIdeal e (k + 2) = S.map g' := by
      rw [Submodule.map_span, Canon.Subfactor.basicIdeal]
      refine congrArg (Submodule.span ℂ) (Set.ext fun a => ⟨?_, ?_⟩)
      · rintro ⟨⟨a, b⟩, rfl⟩
        obtain ⟨x, rfl⟩ := (hg _).2 a
        obtain ⟨y, rfl⟩ := (hg _).2 b
        refine ⟨_, ⟨(x, y), rfl⟩, ?_⟩
        show g (k + 2) (x * ⟨_, hmem⟩ * y) = _
        rw [map_mul, map_mul, he]
      · rintro ⟨_, ⟨⟨x, y⟩, rfl⟩, rfl⟩
        refine ⟨(g _ x, g _ y), ?_⟩
        show _ = g (k + 2) (x * ⟨_, hmem⟩ * y)
        rw [map_mul, map_mul, he]
    rw [h1, h2]
    refine ⟨fun ⟨q, hq, h⟩ => ?_, fun ⟨q, hq, h⟩ => ?_⟩
    · obtain rfl : q = p := (hg _).1 h
      exact ⟨q, hq, rfl⟩
    · obtain rfl : q = p := Subtype.ext h
      exact ⟨q, hq, rfl⟩

/-- The dimensions of the corners agree along injective levelwise maps. -/
theorem finrank_cornerSubspace_eq_corner (hg : ∀ k, Function.Bijective (g k)) (m : ℕ)
    (p q : A₀ m) :
    finrank ℂ (Canon.Subfactor.cornerSubspace (g m p) (g m q)) =
      finrank ℂ (projectionCorner A₀ m p.1 q.1) := by
  let s : A₀ m →ₗ[ℂ] 𝔅 := (A₀ m).toSubalgebra.val.toLinearMap
  let g' : A₀ m →ₗ[ℂ] A m := (g m).toAlgHom.toLinearMap
  let S := Canon.Subfactor.cornerSubspace p q
  have h1 : projectionCorner A₀ m p.1 q.1 = S.map s := by
    refine Submodule.ext fun a => ⟨?_, ?_⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨_, Canon.Subfactor.mem_cornerSubspace_iff.2 ⟨⟨y, hy⟩, rfl⟩, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨y, rfl⟩ := Canon.Subfactor.mem_cornerSubspace_iff.1 hz
      exact ⟨y, y.2, rfl⟩
  have h2 : Canon.Subfactor.cornerSubspace (g m p) (g m q) = S.map g' := by
    refine Submodule.ext fun a => ⟨fun ha => ?_, ?_⟩
    · obtain ⟨y, rfl⟩ := Canon.Subfactor.mem_cornerSubspace_iff.1 ha
      obtain ⟨y, rfl⟩ := (hg m).2 y
      refine ⟨_, Canon.Subfactor.mem_cornerSubspace_iff.2 ⟨y, rfl⟩, ?_⟩
      show g m (p * (y * q)) = _
      rw [map_mul, map_mul]
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨y, rfl⟩ := Canon.Subfactor.mem_cornerSubspace_iff.1 hz
      refine Canon.Subfactor.mem_cornerSubspace_iff.2 ⟨g m y, ?_⟩
      show _ = g m (p * (y * q))
      rw [map_mul, map_mul]
  rw [h1, h2, ← (Submodule.equivMapOfInjective s Subtype.val_injective S).finrank_eq,
    ← (Submodule.equivMapOfInjective g' (hg m).1 S).finrank_eq]

/-- If the algebras `A k` are the members `A₀ k` of an increasing sequence of subalgebras,
compatibly with inclusions and projections, then the principal graph of the sequence of the other
part of the library has the norm of the graph of new projections. -/
theorem graphNorm_principalPart_eq (ι : ∀ k, A k →⋆ₐ[ℂ] A (k + 1))
    (h₀ : Canon.Subfactor.IsMinimalProjection (1 : A 0))
    (h₁ : LambdaLattice.IsMinimalProjection (A₀ 0) 1 ∧ (1 : 𝔅) ∉ projectionIdeal A₀ e₀ 0)
    [∀ k, FiniteDimensional ℂ (A₀ k)] (t : 𝔅 →ₗ[ℂ] ℂ)
    (ht : ∀ k, ∀ x ∈ A₀ k, x ≠ 0 → 0 < t (star x * x))
    (he₀zero : e₀ 0 = 0) (he₀mem : ∀ k, e₀ (k + 1) ∈ A₀ (k + 2)) (hmono : ∀ k, A₀ k ≤ A₀ (k + 1))
    (hg : ∀ k, Function.Bijective (g k))
    (hι : ∀ k (x : A₀ k) (h : x.1 ∈ A₀ (k + 1)), ι k (g k x) = g (k + 1) ⟨x.1, h⟩)
    (he : ∀ k (h : e₀ (k + 1) ∈ A₀ (k + 2)), g (k + 2) ⟨e₀ (k + 1), h⟩ = e k) :
    (Canon.Subfactor.principalPart e ι h₀).graphNorm = (projectionGraph A₀ e₀ h₁).graphNorm := by
  let F : ∀ k, {p : 𝔅 // LambdaLattice.IsMinimalProjection (A₀ k) p ∧ p ∉ projectionIdeal A₀ e₀ k} →
      Canon.Subfactor.NewProjection e k := fun k p => ⟨g k ⟨p.1, p.2.1.1⟩,
    (isMinimalProjection_other_map_iff _ (hg k) _).2 ((isMinimalProjection_iff_other (A₀ k) t (ht k) _).1 p.2.1),
    fun h => p.2.2 ((mem_basicIdeal_iff_other A₀ e₀ e g he₀zero he₀mem hg he k _).1 h)⟩
  have hF : ∀ k p q, LambdaLattice.ProjectionEquiv (A₀ k) p.1 q.1 →
      (Canon.Subfactor.equivalenceSetoid e k).r (F k p) (F k q) := by
    rintro k p q ⟨v, hv, h1, h2⟩
    refine ⟨g k ⟨v, hv⟩, ?_, ?_⟩
    · rw [← map_star, ← map_mul]
      exact congrArg (g k) (Subtype.ext h1)
    · rw [← map_star, ← map_mul]
      exact congrArg (g k) (Subtype.ext h2)
  let f : ProjectionVertex A₀ e₀ → (Canon.Subfactor.principalPart e ι h₀).V := fun v =>
    ⟨v.1, Quot.map (F v.1) (hF v.1) v.2⟩
  have hinj : Function.Injective f := by
    rintro ⟨k, a⟩ ⟨l, b⟩ h
    obtain rfl : k = l := congrArg Sigma.fst h
    induction a using Quot.ind with | mk p => ?_
    induction b using Quot.ind with | mk q => ?_
    obtain ⟨v, h1, h2⟩ := Quotient.exact (s := Canon.Subfactor.equivalenceSetoid e k)
      (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
    obtain ⟨w, rfl⟩ := (hg k).2 v
    refine congrArg (Sigma.mk k) (Quot.sound ⟨w.1, w.2, ?_, ?_⟩)
    · rw [← map_star, ← map_mul] at h1
      exact congrArg Subtype.val ((hg k).1 h1)
    · rw [← map_star, ← map_mul] at h2
      exact congrArg Subtype.val ((hg k).1 h2)
  have hsurj : Function.Surjective f := by
    rintro ⟨k, b⟩
    induction b using Quotient.ind with | _ P => ?_
    obtain ⟨P, hP, hP'⟩ := P
    obtain ⟨p, rfl⟩ := (hg k).2 P
    exact ⟨⟨k, Quot.mk _ ⟨p.1, (isMinimalProjection_iff_other (A₀ k) t (ht k) p).2
      ((isMinimalProjection_other_map_iff _ (hg k) p).1 hP),
      fun h => hP' ((mem_basicIdeal_iff_other A₀ e₀ e g he₀zero he₀mem hg he k p).2 h)⟩⟩, rfl⟩
  have hcount : ∀ k (a : {p : 𝔅 // LambdaLattice.IsMinimalProjection (A₀ k) p ∧ p ∉ projectionIdeal A₀ e₀ k})
      (b : {p : 𝔅 // LambdaLattice.IsMinimalProjection (A₀ (k + 1)) p ∧ p ∉ projectionIdeal A₀ e₀ (k + 1)}),
      finrank ℂ (Canon.Subfactor.cornerSubspace (ι k (F k a).1) (F (k + 1) b).1) =
        finrank ℂ (projectionCorner A₀ (k + 1) a.1 b.1) := fun k a b => by
    have hmem : a.1 ∈ A₀ (k + 1) := hmono k a.2.1.1
    rw [show ι k (F k a).1 = g (k + 1) ⟨a.1, hmem⟩ from hι k ⟨a.1, a.2.1.1⟩ hmem]
    exact finrank_cornerSubspace_eq_corner A₀ g hg (k + 1) ⟨a.1, hmem⟩ ⟨b.1, b.2.1.1⟩
  have hup : ∀ (k : ℕ) (a : Quot fun p q : {p : 𝔅 //
      LambdaLattice.IsMinimalProjection (A₀ k) p ∧ p ∉ projectionIdeal A₀ e₀ k} =>
        LambdaLattice.ProjectionEquiv (A₀ k) p.1 q.1) (b : Quot fun p q : {p : 𝔅 //
      LambdaLattice.IsMinimalProjection (A₀ (k + 1)) p ∧ p ∉ projectionIdeal A₀ e₀ (k + 1)} =>
        LambdaLattice.ProjectionEquiv (A₀ (k + 1)) p.1 q.1),
      Canon.Subfactor.upEdges e ι (f ⟨k, a⟩) (f ⟨k + 1, b⟩) =
        finrank ℂ (projectionCorner A₀ (k + 1) a.out.1 b.out.1) := fun k a b => by
    rw [← hcount k a.out b.out, Canon.Subfactor.upEdges, dif_pos rfl]
    conv_lhs => rw [← Quot.out_eq a, ← Quot.out_eq b]
    rfl
  refine PointedGraph.graphNorm_other_eq (projectionGraph A₀ e₀ h₁) _ (Equiv.ofBijective f ⟨hinj, hsurj⟩)
    fun v w => ?_
  obtain ⟨k, a⟩ := v
  obtain ⟨l, b⟩ := w
  show Canon.Subfactor.upEdges e ι (f ⟨k, a⟩) (f ⟨l, b⟩) +
    Canon.Subfactor.upEdges e ι (f ⟨l, b⟩) (f ⟨k, a⟩) = _
  rcases eq_or_ne l (k + 1) with rfl | h1
  · rw [hup k a b]
    simp [Canon.Subfactor.upEdges, projectionGraph, f, show k ≠ k + 1 + 1 by omega]
  rcases eq_or_ne k (l + 1) with rfl | h2
  · rw [hup l b a]
    simp [Canon.Subfactor.upEdges, projectionGraph, f, show l ≠ l + 1 + 1 by omega]
  · simp [Canon.Subfactor.upEdges, projectionGraph, f, h1, h2]

end Subfactor

namespace LambdaLattice

variable {𝔄 : Type} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- The trace is positive on `star x * x`. -/
theorem tr_star_mul_self_nonneg (L : LambdaLattice 𝔄) (x : 𝔄) : 0 ≤ L.tr (star x * x) := by
  obtain ⟨r, hr, h⟩ := L.exists_tr_star_mul_self x
  rw [h]
  exact Complex.zero_le_real.2 hr

/-- An element of `⋃ j, A i j` lies in some `A i j`. -/
theorem exists_mem_alg_of_mem_core (L : LambdaLattice 𝔄) {i : ℕ} {x : 𝔄} (hx : x ∈ L.core i) :
    ∃ j, x ∈ L.alg i j := by
  have hd : Directed (· ≤ ·) fun j => L.alg i j :=
    Monotone.directed_le fun j k h => L.alg_mono i j i k le_rfl h
  have := StarSubalgebra.coe_iSup_of_directed hd
  rw [← SetLike.mem_coe, core, this] at hx
  exact Set.mem_iUnion.1 hx

section Graph

universe u

variable {A : ℕ → Type u} [∀ k, Ring (A k)] [∀ k, Algebra ℂ (A k)] [∀ k, StarRing (A k)]

variable (L : LambdaLattice 𝔄) (e : ∀ k, A (k + 2)) (g : ∀ k, L.alg 0 k →⋆ₐ[ℂ] A k)

/-- If the algebras `A k` are the algebras `A 0 k` of a λ-lattice, compatibly with inclusions and
Jones projections, then the principal graph of the sequence has the norm of the principal graph
of the λ-lattice. -/
theorem graphNorm_principalPart_eq (ι : ∀ k, A k →⋆ₐ[ℂ] A (k + 1))
    (h₀ : Canon.Subfactor.IsMinimalProjection (1 : A 0))
    (hg : ∀ k, Function.Bijective (g k))
    (hι : ∀ k (x : L.alg 0 k) (h : x.1 ∈ L.alg 0 (k + 1)), ι k (g k x) = g (k + 1) ⟨x.1, h⟩)
    (he : ∀ k (h : L.e (k + 1) ∈ L.alg 0 (k + 2)), g (k + 2) ⟨L.e (k + 1), h⟩ = e k) :
    (Canon.Subfactor.principalPart e ι h₀).graphNorm = L.principalGraph.graphNorm :=
  have := fun k => L.alg_finite 0 k
  Subfactor.graphNorm_principalPart_eq (fun k => L.alg 0 k) L.e e g ι h₀
    L.isMinimalProjection_one L.tr
    (fun k x _ hx => by
      obtain ⟨r, hr, hxr⟩ := L.tr_star_mul_self_pos x hx
      exact hxr.symm ▸ Complex.zero_lt_real.2 hr)
    L.e_zero (fun k => L.alg_mono _ _ _ _ (Nat.zero_le _) le_rfl (L.e_mem (k + 1) (by omega)))
    (fun k => L.alg_mono _ _ _ _ le_rfl k.le_succ) hg hι he

/-- If the algebras `A k` exhaust the union `⋃ j, A i j` of a λ-lattice compatibly with the
traces, extremality of the trace on that union makes the traces of the `A k` an extreme tracial
state of the sequence. -/
theorem isExtremeTracialState_of_isExtremalOn (i : ℕ) (ι : ∀ k, A k →⋆ₐ[ℂ] A (k + 1))
    (φ : ∀ k, A k →ₗ[ℂ] ℂ) (G : ∀ k, A k →⋆ₐ[ℂ] 𝔄) (hG : ∀ k, Function.Injective (G k))
    (hι : ∀ k x, G (k + 1) (ι k x) = G k x) (hmem : ∀ k x, G k x ∈ L.core i)
    (hsurj : ∀ z ∈ L.core i, ∃ k x, G k x = z) (hφ : ∀ k x, φ k x = L.tr (G k x))
    (h : L.IsExtremalOn (L.core i)) :
    Canon.Subfactor.IsExtremeTracialState ι φ := by
  have hφstate : Canon.Subfactor.IsTracialStateOnTower ι φ :=
    ⟨fun k x => by rw [hφ, hφ, hι], fun k => by rw [hφ, map_one, L.tr_one],
      fun k x y => by rw [hφ, hφ, map_mul (G k), map_mul (G k), L.tr_mul_comm],
      fun k x => by rw [hφ, map_mul (G k), map_star]; exact L.tr_star_mul_self_nonneg _⟩
  refine Canon.Subfactor.isExtremeTracialState_iff.2 ⟨hφstate, fun ψ χ hψ hχ t ht0 ht1 hconv => ?_⟩
  have hlift : ∀ k n, k ≤ n → ∀ x : A k, ∃ y : A n, G n y = G k x ∧ ψ n y = ψ k x := by
    intro k n hkn x
    induction n, hkn using Nat.le_induction with
    | base => exact ⟨x, rfl, rfl⟩
    | succ n hkn ih =>
      obtain ⟨y, hy, hy'⟩ := ih
      exact ⟨ι n y, (hι n y).trans hy, (hψ.1 n y).trans hy'⟩
  have hwd : ∀ k l (x : A k) (y : A l), G k x = G l y → ψ k x = ψ l y := fun k l x y hxy => by
    obtain ⟨x', hx, hx'⟩ := hlift k (max k l) (le_max_left k l) x
    obtain ⟨y', hy, hy'⟩ := hlift l (max k l) (le_max_right k l) y
    obtain rfl : x' = y' := hG _ (hx.trans (hxy.trans hy.symm))
    exact hx'.symm.trans hy'
  choose K X hKX using fun z : L.core i => hsurj z.1 z.2
  have hval : ∀ (z : L.core i) (k : ℕ) (x : A k), G k x = z.1 → ψ (K z) (X z) = ψ k x :=
    fun z k x hx => hwd _ _ _ _ ((hKX z).trans hx.symm)
  have hcommon : ∀ z z' : L.core i, ∃ (k : ℕ) (x y : A k), G k x = z.1 ∧ G k y = z'.1 := fun z z' =>
    have hz := hlift (K z) (max (K z) (K z')) (le_max_left _ _) (X z)
    have hz' := hlift (K z') (max (K z) (K z')) (le_max_right _ _) (X z')
    hz.elim fun x hx => hz'.elim fun y hy =>
      ⟨_, x, y, hx.1.trans (hKX z), hy.1.trans (hKX z')⟩
  let Φ : L.core i →ₗ[ℂ] ℂ :=
    { toFun := fun z => (t : ℂ) * ψ (K z) (X z)
      map_add' := fun z z' => by
        obtain ⟨k, x, y, hx, hy⟩ := hcommon z z'
        rw [hval z k x hx, hval z' k y hy,
          hval (z + z') k (x + y) (by rw [map_add, hx, hy]; rfl), map_add, mul_add]
      map_smul' := fun c z => by
        rw [hval (c • z) (K z) (c • X z) (by rw [map_smul, hKX]; rfl), map_smul, RingHom.id_apply,
          smul_eq_mul, smul_eq_mul, mul_left_comm] }
  have hΦ : ∀ (k : ℕ) (x : A k), Φ ⟨G k x, hmem k x⟩ = (t : ℂ) * ψ k x := fun k x => by
    show (t : ℂ) * ψ (K _) (X _) = _
    rw [hval ⟨G k x, hmem k x⟩ k x rfl]
  have hcomm : ∀ z z' : L.core i, Φ (z * z') = Φ (z' * z) := fun z z' => by
    obtain ⟨k, x, y, hx, hy⟩ := hcommon z z'
    show (t : ℂ) * ψ (K _) (X _) = (t : ℂ) * ψ (K _) (X _)
    rw [hval (z * z') k (x * y) (by rw [map_mul, hx, hy]; rfl),
      hval (z' * z) k (y * x) (by rw [map_mul, hx, hy]; rfl), hψ.2.2.1 k x y]
  have hbound : ∀ z : L.core i, ∃ r ∈ Set.Icc (0 : ℝ) (L.tr (star z * z : 𝔄)).re,
      Φ (star z * z) = r := fun z => by
    obtain ⟨x, hx⟩ : ∃ x, G (K z) x = z.1 := ⟨X z, hKX z⟩
    obtain ⟨h1, h2⟩ := Complex.nonneg_iff.1 (hψ.2.2.2 (K z) x)
    obtain ⟨h3, -⟩ := Complex.nonneg_iff.1 (hχ.2.2.2 (K z) x)
    have htr : (L.tr (star z * z : 𝔄)).re =
        t * (ψ (K z) (star x * x)).re + (1 - t) * (χ (K z) (star x * x)).re := by
      have := congrArg Complex.re (hconv (K z) (star x * x))
      rw [hφ, map_mul, map_star, hx] at this
      simpa using this
    have hval' : Φ (star z * z) = (t : ℂ) * ψ (K z) (star x * x) := by
      show (t : ℂ) * ψ (K _) (X _) = _
      rw [hval (star z * z) (K z) (star x * x) (by rw [map_mul, map_star, hx]; rfl)]
    refine ⟨t * (ψ (K z) (star x * x)).re,
      ⟨mul_nonneg ht0.le h1, htr ▸ le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 ht1.le) h3)⟩,
      hval'.trans ?_⟩
    apply Complex.ext <;> simp [← h2]
  obtain ⟨c, hc⟩ := h Φ hcomm hbound
  have hc1 := hc ⟨G 0 1, hmem 0 1⟩
  rw [hΦ 0 1] at hc1
  simp only [map_one, L.tr_one, mul_one, hψ.2.1] at hc1
  funext k
  refine LinearMap.ext fun x => ?_
  have := hc ⟨G k x, hmem k x⟩
  rw [hΦ, ← hc1, ← hφ] at this
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 ht0.ne') this

end Graph

section Tower

universe w

variable {M : Type w} [CStarAlgebra M] [Canon.FiniteVonNeumannAlgebra M] [Canon.IIOneFactor M]
  {N : Canon.Subfactor M} (T : N.JonesTower) (L : LambdaLattice 𝔄) (hL : L.IsStandard)

/-- A standard invariant read off a tower identifies `A i n` with the higher relative
commutants, compatibly with inclusions, traces and Jones projections. -/
theorem exists_commutantEquiv_of_isStandardInvariant (h : T.IsStandardInvariant (L.toOther hL)) :
    ∃ Γ : ∀ i n (hin : i ≤ n), L.alg i n ≃⋆ₐ[ℂ] T.higherRelativeCommutant hin,
      (∀ i n (hin : i ≤ n) (x : L.alg i n),
        Canon.FiniteVonNeumannAlgebra.tr (Γ i n hin x).1 = L.tr x.1) ∧
      (∀ i n (hin : i ≤ n) (x : L.alg i n) (hx : x.1 ∈ L.alg i (n + 1)),
        T.commutantIncl hin (Γ i n hin x) = Γ i (n + 1) (hin.trans n.le_succ) ⟨x.1, hx⟩) ∧
      ∀ n (hn : L.e (n + 1) ∈ L.alg 0 (n + 2)),
        Γ 0 (n + 2) (Nat.zero_le _) ⟨L.e (n + 1), hn⟩ = T.commutantProj (Nat.zero_le n) := by
  obtain ⟨-, g, hg, himg, hproj, htr⟩ := h
  have hinj : ∀ j, Function.Injective (g j) := fun j =>
    (injective_iff_map_eq_zero _).2 fun y hy => by
      by_contra hne
      obtain ⟨r, hr, hyr⟩ := L.tr_star_mul_self_pos y.1 fun h0 => hne (Subtype.ext h0)
      have h1 : Canon.FiniteVonNeumannAlgebra.tr (g j (star y * y)) = L.tr (star y.1 * y.1) :=
        htr j (star y * y)
      rw [map_mul, map_star, hy, mul_zero, map_zero, hyr] at h1
      exact hr.ne' (Complex.ofReal_eq_zero.1 h1.symm)
  let γ : ∀ i n (hin : i ≤ n), L.alg i n →⋆ₐ[ℂ] T.higherRelativeCommutant hin := fun i n hin =>
    ((g n).comp (StarSubalgebra.inclusion (L.alg_mono i n 0 n (Nat.zero_le i) le_rfl))).codRestrict
      _ fun x => by
        rw [← SetLike.mem_coe, ← himg i n hin]
        exact ⟨⟨x.1, L.alg_mono i n 0 n (Nat.zero_le i) le_rfl x.2⟩, x.2, rfl⟩
  have hbij : ∀ i n hin, Function.Bijective (γ i n hin) := fun i n hin => by
    refine ⟨fun x y hxy => ?_, fun y => ?_⟩
    · have h := hinj n (congrArg Subtype.val hxy)
      exact Subtype.ext (congrArg (fun z : L.alg 0 n => (z : 𝔄)) h)
    · obtain ⟨x, hx, hxy⟩ := (himg i n hin).symm.subset y.2
      exact ⟨⟨x.1, hx⟩, Subtype.ext hxy⟩
  refine ⟨fun i n hin => StarAlgEquiv.ofBijective (γ i n hin) (hbij i n hin),
    fun i n hin x => htr n _, fun i n hin x hx => Subtype.ext ?_, fun n hn => Subtype.ext ?_⟩
  · exact (hg n ⟨x.1, L.alg_mono i n 0 n (Nat.zero_le i) le_rfl x.2⟩).symm
  · exact hproj n

/-- A standard invariant read off a tower has a principal graph of the same norm as the
principal graph of the tower. -/
theorem graphNorm_principalGraph_other (h : T.IsStandardInvariant (L.toOther hL)) :
    T.principalGraph.graphNorm = L.principalGraph.graphNorm := by
  obtain ⟨Γ, -, hincl, hproj⟩ := L.exists_commutantEquiv_of_isStandardInvariant T hL h
  delta Canon.Subfactor.JonesTower.principalGraph Canon.Subfactor.principalGraph
  exact L.graphNorm_principalPart_eq (A := T.evenRow)
    (fun k => T.commutantProj (Nat.zero_le k))
    (fun k => (Γ 0 k (Nat.zero_le k)).toStarAlgHom)
    (fun k => T.commutantIncl (Nat.zero_le k)) (T.isMinimalProjection_one 0)
    (fun k => (Γ 0 k (Nat.zero_le k)).bijective) (fun k x hx => hincl 0 k (Nat.zero_le k) x hx)
    hproj

/-- A tower with an amenable standard invariant has an amenable principal graph. -/
theorem graphNorm_principalGraph_sq_other (h : T.IsStandardInvariant (L.toOther hL))
    (ha : L.IsAmenable) : T.principalGraph.graphNorm ^ 2 = N.index := by
  rw [L.graphNorm_principalGraph_other T hL h, ha, h.1]
  show _ = ENNReal.ofReal (L.modulus⁻¹ ^ 2)⁻¹
  rw [inv_pow, inv_inv]

/-- Extremality of the trace on `⋃ j, A 0 j` gives an extreme tracial state on the row
`N′ ∩ M_k` of higher relative commutants. -/
theorem isExtremeTracialState_commutantTr (h : T.IsStandardInvariant (L.toOther hL))
    (he : L.IsExtremalOn (L.core 0)) :
    Canon.Subfactor.IsExtremeTracialState (A := T.evenRow)
      (fun k => T.commutantIncl (Nat.zero_le k)) (fun k => T.commutantTr (Nat.zero_le k)) := by
  obtain ⟨Γ, htr, hincl, -⟩ := L.exists_commutantEquiv_of_isStandardInvariant T hL h
  let G : ∀ i n (hin : i ≤ n), T.higherRelativeCommutant hin →⋆ₐ[ℂ] 𝔄 := fun i n hin =>
    (L.alg i n).subtype.comp (Γ i n hin).symm.toStarAlgHom
  have hG : ∀ i n hin, Function.Injective (G i n hin) := fun i n hin =>
    Subtype.val_injective.comp (Γ i n hin).symm.injective
  have hmem : ∀ i n hin (x : T.higherRelativeCommutant hin), G i n hin x ∈ L.core i :=
    fun i n hin x => le_iSup (fun j => L.alg i j) n ((Γ i n hin).symm x).2
  have hGι : ∀ i n hin (x : T.higherRelativeCommutant hin),
      G i (n + 1) (hin.trans n.le_succ) (T.commutantIncl hin x) = G i n hin x := by
    intro i n hin x
    have hx := L.alg_mono i n i (n + 1) le_rfl n.le_succ ((Γ i n hin).symm x).2
    have := hincl i n hin ((Γ i n hin).symm x) hx
    rw [(Γ i n hin).apply_symm_apply] at this
    show ((Γ i (n + 1) _).symm (T.commutantIncl hin x)).1 = ((Γ i n hin).symm x).1
    rw [this, (Γ i (n + 1) _).symm_apply_apply]
  have hGtr : ∀ i n hin (x : T.higherRelativeCommutant hin),
      T.commutantTr hin x = L.tr (G i n hin x) := fun i n hin x => by
    have := htr i n hin ((Γ i n hin).symm x)
    rw [(Γ i n hin).apply_symm_apply] at this
    exact this
  have hsurj : ∀ i n (hin : i ≤ n) z, z ∈ L.alg i n → ∃ x, G i n hin x = z :=
    fun i n hin z hz => ⟨Γ i n hin ⟨z, hz⟩,
      congrArg Subtype.val ((Γ i n hin).symm_apply_apply ⟨z, hz⟩)⟩
  refine L.isExtremeTracialState_of_isExtremalOn 0 _ _ (fun k => G 0 k (Nat.zero_le k))
    (fun k => hG _ _ _) (fun k x => hGι _ _ _ x) (fun k x => hmem _ _ _ x) (fun z hz => ?_)
    (fun k x => hGtr _ _ _ x) he
  obtain ⟨j, hj⟩ := L.exists_mem_alg_of_mem_core hz
  exact ⟨j, hsurj 0 j _ z hj⟩

end Tower

end LambdaLattice
