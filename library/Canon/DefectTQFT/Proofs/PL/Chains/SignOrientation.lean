/-
Orientations from cancelling signs on the top simplices of a triangulation.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Filling
import Canon.DefectTQFT.Proofs.PL.Chains.SignedTuples
import Canon.Lemmas.AlgebraicTopology.ChainSupport
import Canon.Lemmas.Triangulation.CofaceBound
import Canon.Lemmas.Triangulation.OrientationCycle
import Canon.Manifold.FundamentalCycle
import Canon.Other.Proofs.Lemmas.Manifold.Stellar.Linearize
import Canon.Triangulation.FundamentalClass
import Mathlib.GroupTheory.Perm.Fin

/-!
# The orientation of signs

Signs on the top simplices of a triangulation give an alternating function on the orderings of
their vertices, pushed along an injection of the vertices. Signs that cancel on the ridges off a
set of boundary faces so give an orientation relative to it; the signs of a fundamental cycle
cancel on every ridge with an inner point in the interior of the manifold.

* `DefectTQFT.finsum_push_signedTuples_cons`: the boundary of the pushed signs at a ridge.
* `DefectTQFT.isOrientation_push_signedTuples`: cancelling signs give an orientation.
* `DefectTQFT.sum_face_sign_eq_zero`: fundamental signs cancel at ridges with an interior point.
-/

open Finset Function Equiv Pachner AlgebraicTopology
open Canon.Stellar (baseFaces push exists_of_mem_support_push)

noncomputable section

namespace DefectTQFT

section Push

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X} {V : Type*} [DecidableEq V]
  {d : ℕ} {φ : Fin T.numVertices ↪ V} {ε : T.Simplex d → ℤˣ}

omit [DecidableEq V] in
/-- The value at an ordering of a simplex. -/
theorem push_signedTuples_vertex_comp (s : T.Simplex d) (π : Perm (Fin (d + 1))) :
    push φ (signedTuples T ε) (φ ∘ s.vertex ∘ π) = (Perm.sign π : ℤ) * (ε s : ℤ) :=
  (Finsupp.mapDomain_apply φ.injective.comp_left _ _).trans (signedTuples_vertex_comp ε s π)

omit [DecidableEq V] in
/-- An ordering with a value is one of a simplex. -/
theorem exists_of_push_signedTuples_ne_zero {g : Fin (d + 1) → V}
    (h : push φ (signedTuples T ε) g ≠ 0) :
    ∃ (s : T.Simplex d) (π : Perm (Fin (d + 1))), g = φ ∘ s.vertex ∘ π := by
  obtain ⟨f, hf, rfl⟩ := exists_of_mem_support_push (Finsupp.mem_support_iff.2 h)
  obtain ⟨hi, hm⟩ := mem_of_signedTuples_ne_zero (Finsupp.mem_support_iff.1 hf)
  obtain ⟨s, π, rfl⟩ := Canon.Stellar.exists_vertex_comp_eq hi hm
  exact ⟨s, π, rfl⟩

/-- An injective ordering whose vertices span a simplex is one of that simplex. -/
theorem exists_eq_comp_vertex_comp {g : Fin (d + 1) → V} (hg : Injective g)
    (hmem : univ.image g ∈ rename φ (baseFaces T.complex)) :
    ∃ (s : T.Simplex d) (π : Perm (Fin (d + 1))), g = φ ∘ s.vertex ∘ π := by
  obtain ⟨u, hu, hug⟩ := hmem
  have hug' : u.image φ = univ.image g := hug
  choose v hv hvg using fun i => mem_image.1 (hug'.symm ▸ mem_image_of_mem g (mem_univ i))
  have hgv : g = φ ∘ v := funext fun i => (hvg i).symm
  subst hgv
  rw [← image_image, (image_injective φ.injective).eq_iff] at hug'
  obtain ⟨s, π, rfl⟩ := Canon.Stellar.exists_vertex_comp_eq (T := T) (hg.of_comp)
    (hug' ▸ hu.resolve_left (ne_empty_of_mem (hv 0)))
  exact ⟨s, π, rfl⟩

omit [DecidableEq V] in
/-- An ordering determines its simplex and its permutation. -/
theorem comp_vertex_comp_inj {s s' : T.Simplex d} {π π' : Perm (Fin (d + 1))}
    (h : φ ∘ s.vertex ∘ π = φ ∘ s'.vertex ∘ π') : s = s' ∧ π = π' :=
  Canon.Stellar.vertex_comp_inj (φ.injective.comp_left h)

omit [DecidableEq V] in
/-- Reordering multiplies by the sign. -/
theorem push_signedTuples_comp (g : Fin (d + 1) → V) (σ : Perm (Fin (d + 1))) :
    push φ (signedTuples T ε) (g ∘ σ) = (Perm.sign σ : ℤ) * push φ (signedTuples T ε) g := by
  by_cases h : ∃ f, φ ∘ f = g
  · obtain ⟨f, rfl⟩ := h
    exact (Finsupp.mapDomain_apply φ.injective.comp_left _ (f ∘ σ)).trans
      ((signedTuples_comp ε f σ).trans
        (congrArg _ (Finsupp.mapDomain_apply φ.injective.comp_left _ f).symm))
  · rw [not_not.1 (mt exists_of_push_signedTuples_ne_zero fun ⟨s, π, e⟩ => h ⟨_, e.symm⟩),
      mul_zero]
    refine not_not.1 (mt exists_of_push_signedTuples_ne_zero fun ⟨s, π, e⟩ =>
      h ⟨s.vertex ∘ π ∘ σ.symm, funext fun i => ?_⟩)
    simpa using (congrFun e (σ.symm i)).symm

end Push

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X} {V : Type*} [DecidableEq V]
  {d : ℕ} {φ : Fin T.numVertices ↪ V} {ε : T.Simplex (d + 1) → ℤˣ} {B : Set (Finset V)}

/-- Orderings that start with the position `i` and list the others through `ρ`. -/
theorem bijective_cycleRange_mul :
    Bijective fun p : Fin (d + 2) × Perm (Fin (d + 1)) =>
      p.1.cycleRange.symm * Perm.decomposeFin.symm (0, p.2) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun p q h => ?_, ?_⟩
  · have h0 := congrArg (fun f : Perm (Fin (d + 2)) => f 0) h
    simp only [Perm.mul_apply, Perm.decomposeFin_symm_apply_zero, Fin.cycleRange_symm_zero] at h0
    refine Prod.ext h0 ?_
    simp only [h0, mul_right_inj] at h
    have h' : ((0 : Fin (d + 2)), p.2) = (0, q.2) := Perm.decomposeFin.symm.injective h
    simpa using h'
  · simp [Fintype.card_perm, Nat.factorial_succ]

/-- The values at the orderings with a tail. -/
theorem finsum_push_signedTuples_cons_eq (h : Fin (d + 1) → V) :
    ∑ᶠ x, push φ (signedTuples T ε) (Fin.cons x h) = ∑ s : T.Simplex (d + 1),
      ∑ π : Perm (Fin (d + 2)), if (fun j => φ (s.vertex (π j.succ))) = h
        then (Perm.sign π : ℤ) * (ε s : ℤ) else 0 := by
  rw [finsum_eq_sum_of_support_subset _ (s := univ.image φ) fun x hx => ?_]
  · simp only [Canon.Stellar.push, signedTuples, Finsupp.mapDomain_finsetSum,
      Finsupp.mapDomain_single, Finsupp.finsetSum_apply, Finsupp.single_apply]
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun π _ => ?_
    rw [sum_eq_single (φ (s.vertex (π 0))) (fun x _ hx => if_neg fun e => hx ?_)
      (fun h => absurd (mem_image_of_mem φ (mem_univ _)) h)]
    · refine if_congr ⟨fun e => funext fun j => ?_, fun e => funext fun j => ?_⟩ rfl rfl
      · simpa using congrFun e j.succ
      · cases j using Fin.cases with
        | zero => simp
        | succ j => simp [← congrFun e j]
    · simpa using (congrFun e 0).symm
  · obtain ⟨s, π, e⟩ := exists_of_push_signedTuples_ne_zero hx
    have := congrFun e 0
    simp only [Fin.cons_zero, comp_apply] at this
    exact mem_coe.2 (this ▸ mem_image_of_mem φ (mem_univ _))

/-- The values at the orderings that end in an ordering of a simplex are its coefficient in the
boundary. -/
theorem finsum_push_signedTuples_cons (t : T.Simplex d) (ρ₀ : Perm (Fin (d + 1))) :
    ∑ᶠ x, push φ (signedTuples T ε) (Fin.cons x (φ ∘ t.vertex ∘ ρ₀)) =
      (Perm.sign ρ₀ : ℤ) * ∑ s : T.Simplex (d + 1), ∑ i : Fin (d + 2),
        (if s.face i = t then (-1) ^ (i : ℕ) * ((ε s : ℤˣ) : ℤ) else 0) := by
  rw [finsum_push_signedTuples_cons_eq, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [← Fintype.sum_bijective _ bijective_cycleRange_mul _ _ (fun _ => rfl),
    Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have key : ∀ ρ : Perm (Fin (d + 1)),
      (fun j : Fin (d + 1) => φ (s.vertex ((i.cycleRange.symm *
        Perm.decomposeFin.symm (0, ρ)) j.succ))) = φ ∘ (s.face i).vertex ∘ ρ := fun ρ => by
    funext j
    simp [Perm.decomposeFin_symm_apply_succ, Fin.cycleRange_symm_succ,
      TriangulationB.Simplex.face_vertex]
  simp only [key]
  by_cases hi : s.face i = t
  · rw [if_pos hi, sum_eq_single ρ₀ (fun ρ _ hρ => if_neg fun e => hρ (comp_vertex_comp_inj e).2)
      (fun h => absurd (mem_univ ρ₀) h), if_pos (by rw [hi])]
    rw [map_mul, Perm.decomposeFin.symm_sign, if_pos rfl, one_mul, Perm.sign_symm,
      Fin.sign_cycleRange]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    ring
  · rw [if_neg hi, mul_zero]
    exact sum_eq_zero fun ρ _ => if_neg fun e => hi (comp_vertex_comp_inj e).1

/-- **Cancelling signs give an orientation.** -/
theorem isOrientation_push_signedTuples
    (hcancel : ∀ t : T.Simplex d, t.1.image φ ∉ B → ∑ s : T.Simplex (d + 1), ∑ i : Fin (d + 2),
      (if s.face i = t then (-1) ^ (i : ℕ) * ((ε s : ℤˣ) : ℤ) else 0) = 0) :
    IsOrientation (d + 1) B (rename φ (baseFaces T.complex)) (push φ (signedTuples T ε)) where
  mem_of_ne_zero g hg := by
    obtain ⟨s, π, rfl⟩ := exists_of_push_signedTuples_ne_zero hg
    refine ⟨φ.injective.comp (s.vertex.injective.comp π.injective), s.1, Or.inr s.2.1, ?_⟩
    rw [← image_image, ← image_image, image_univ_equiv, TriangulationB.Simplex.vertex,
      image_orderEmbOfFin_univ]
  finite := by
    refine (Set.finite_range fun p : T.Simplex (d + 1) × Perm (Fin (d + 2)) =>
      φ ∘ p.1.vertex ∘ p.2).subset fun g hg => ?_
    obtain ⟨s, π, rfl⟩ := exists_of_push_signedTuples_ne_zero hg
    exact ⟨(s, π), rfl⟩
  natAbs_eq g hg hmem := by
    obtain ⟨s, π, rfl⟩ := exists_eq_comp_vertex_comp hg hmem
    rw [push_signedTuples_vertex_comp, Int.natAbs_mul, Int.units_natAbs, Int.units_natAbs]
  alternating := push_signedTuples_comp
  boundary h hh := by
    by_cases ht : ∃ (t : T.Simplex d) (ρ : Perm (Fin (d + 1))), h = φ ∘ t.vertex ∘ ρ
    · obtain ⟨t, ρ₀, rfl⟩ := ht
      have htB : t.1.image φ ∉ B := by
        rwa [← image_image, ← image_image, image_univ_equiv, TriangulationB.Simplex.vertex,
          image_orderEmbOfFin_univ] at hh
      rw [finsum_push_signedTuples_cons, hcancel t htB, mul_zero]
    · rw [finsum_push_signedTuples_cons_eq]
      refine sum_eq_zero fun s _ => sum_eq_zero fun π _ => if_neg fun e => ht ?_
      subst e
      refine exists_eq_comp_vertex_comp (fun a b hab => ?_) ?_
      · exact Fin.succ_injective _ (π.injective (s.vertex.injective (φ.injective hab)))
      · refine ⟨univ.image fun j : Fin (d + 1) => s.vertex (π j.succ), Or.inr ?_, ?_⟩
        · refine (T.complex.isRelLowerSet_faces s.2.1).2 (fun x hx => ?_) (univ_nonempty.image _)
          obtain ⟨j, -, rfl⟩ := mem_image.1 hx
          exact orderEmbOfFin_mem s.1 s.2.2 _
        · exact image_image

section Fundamental

open Module
open scoped Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {T : TriangulationB M} {d : ℕ} {ε : T.Simplex (d + 1) → ℤˣ}

/-- The signs of a fundamental cycle cancel at a ridge with a point in the interior. -/
theorem sum_face_sign_eq_zero {o : Manifold.Orientation I M}
    (hε : Manifold.IsFundamentalCycle o (T.signedChain ε)) (t : T.Simplex d)
    {b : stdSimplex ℝ (Fin (d + 1))} (hint : I.IsInteriorPoint (t.toSingular b)) :
    ∑ s : T.Simplex (d + 1), ∑ i : Fin (d + 2),
      (if s.face i = t then (-1) ^ (i : ℕ) * ((ε s : ℤˣ) : ℤ) else 0) = 0 := by
  classical
  by_contra hne
  have hbd := (mem_singularChainsIn_iff _).1 hε.2.1 t.toSSet ?_ b
  · rw [TriangulationB.Simplex.toMap_toSSet, ← I.compl_interior] at hbd
    exact hbd hint
  rw [Finsupp.mem_support_iff, TriangulationB.singularChainBoundary_signedChain,
    Finsupp.finsetSum_apply, sum_eq_single t]
  · rw [Finsupp.single_eq_same]
    refine fun h0 => hne (Eq.trans (sum_congr rfl fun s _ => sum_congr rfl fun i _ => ?_) h0)
    by_cases h : s.face i = t
    · rw [if_pos h, if_pos (show s.1.erase (s.vertex i) = t.1 from congrArg Subtype.val h)]
    · rw [if_neg h, if_neg fun h' : s.1.erase (s.vertex i) = t.1 => h (Subtype.ext h')]
  · intro t' _ ht'
    refine Finsupp.single_eq_of_ne fun e => ht' ?_
    refine TriangulationB.Simplex.eq_of_toSingular_eq
      (b := (stdSimplex.barycenter : stdSimplex ℝ (Fin (d + 1))))
      (y := stdSimplex.barycenter) (fun i => ?_) ?_
    · show (stdSimplex.barycenter : stdSimplex ℝ (Fin (d + 1))).1 i ≠ 0
      simp [stdSimplex.barycenter_apply, Nat.cast_add_one_ne_zero]
    rw [← TriangulationB.Simplex.toMap_toSSet, ← e, TriangulationB.Simplex.toMap_toSSet]
  · exact fun h => absurd (mem_univ t) h

end Fundamental

end DefectTQFT
