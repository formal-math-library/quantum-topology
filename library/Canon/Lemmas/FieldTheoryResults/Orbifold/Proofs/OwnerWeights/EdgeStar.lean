/-
The tetrahedra at an edge of a triangulated three-manifold and moves of units between them.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.OfTriangulation

/-!
# The tetrahedra at an edge

The tetrahedra at an edge of a triangulated compact three-manifold with boundary follow each
other across the triangles at the edge.  A property of distributions of units that is kept when
one unit changes its place within a class depends on the sums over the classes only.

## Main results

* `TriangulationB.reflTransGen_partner_edge`: the passages across triangles at an edge.
* `FieldTheoryResults.Orbifold.iff_of_fibre_sum_eq`: distributions with equal sums over the classes.
-/

open Finset Function
open scoped Manifold

noncomputable section

namespace TriangulationB

open DefectTQFT.TetraSystem

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] (T : TriangulationB M)

/-- **The tetrahedra at an edge follow each other** across the triangles at the edge. -/
theorem reflTransGen_partner_edge {e : Finset (Fin T.numVertices)} (he : e ∈ T.faces)
    (h2 : e.card = 2) {s t : T.Simplex 3} (hs : e ⊆ s.1) (ht : e ⊆ t.1) :
    Relation.ReflTransGen (fun u u' : T.Simplex 3 =>
      ∃ i i', partner T (u, i) = some (u', i') ∧ e ⊆ (u.face i).1) s t := by
  classical
  set R := fun u u' : T.Simplex 3 =>
    ∃ i i', partner T (u, i) = some (u', i') ∧ e ⊆ (u.face i).1
  have hX := T.isPLManifoldSet_toPolyhedral
  let d : Finset (Fin T.numVertices) → ZMod 2 := fun q =>
    if ∃ u : T.Simplex 3, u.1 = q ∧ Relation.ReflTransGen R s u then 1 else 0
  have mem : ∀ u : T.Simplex 3, e ⊆ u.1 → u.1 ∈ T.toPolyhedral.tetraComplex.tetsAt e :=
    fun u hu => Finset.mem_filter.2 ⟨T.toPolyhedral.mem_tets.2 ⟨u.2.1, u.2.2⟩, hu⟩
  have hd := (T.toPolyhedral.isPseudoManifold_tetraComplex
    isTopologicalManifoldWithBoundary_three).star_connected e
      ((Canon.Triangulation.mem_edges_iff hX).2 ⟨he, h2⟩) d (fun F hF q hq r hr => ?_)
      s.1 (mem s hs) t.1 (mem t ht)
  · simp only [d, if_pos (show ∃ u : T.Simplex 3, u.1 = s.1 ∧ Relation.ReflTransGen R s u from
      ⟨s, rfl, .refl⟩)] at hd
    split_ifs at hd with h
    · obtain ⟨u, hu, hsu⟩ := h
      exact (Subtype.ext hu : u = t) ▸ hsu
    · exact absurd hd one_ne_zero
  · obtain ⟨hF, heF⟩ := Finset.mem_filter.1 hF
    obtain ⟨hFf, hF3⟩ := (Canon.Triangulation.mem_triangles_iff hX).1 hF
    let F' : T.Simplex 2 := ⟨F, hFf, hF3⟩
    suffices h : ∀ q ∈ T.toPolyhedral.tetraComplex.tetsAt F,
        ∀ r ∈ T.toPolyhedral.tetraComplex.tetsAt F,
        (∃ u : T.Simplex 3, u.1 = q ∧ Relation.ReflTransGen R s u) →
          ∃ u : T.Simplex 3, u.1 = r ∧ Relation.ReflTransGen R s u from
      if_congr ⟨h q hq r hr, h r hr q hq⟩ rfl rfl
    rintro q hq r hr ⟨u, rfl, hsu⟩
    obtain ⟨a, ha, hFa⟩ := exists_tetFace_of_mem_tetsAt T (t := F') hq
    obtain ⟨b, hb, hFb⟩ := exists_tetFace_of_mem_tetsAt T (t := F') hr
    obtain rfl : a.1 = u := Subtype.ext ha
    by_cases hab : b.1 = a.1
    · exact ⟨a.1, (congrArg Subtype.val hab.symm).trans hb, hsu⟩
    · refine ⟨b.1, hb, hsu.tail ⟨a.2, b.2,
        (partner_eq_some_iff T a b).2 ⟨hab, hFb.trans hFa.symm⟩, ?_⟩⟩
      rw [show (a.1.face a.2).1 = F from congrArg Subtype.val hFa]
      exact heF

end TriangulationB

namespace FieldTheoryResults.Orbifold

/-- A property kept when one unit changes its place within a class depends only on the sums over
the classes. -/
theorem iff_of_fibre_sum_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (f : ι → κ) (P : (ι → ℕ) → Prop)
    (h : ∀ (V : ι → ℕ) (p p' : ι), f p = f p' →
      (P (V + Pi.single p 1) ↔ P (V + Pi.single p' 1)))
    (W W' : ι → ℕ)
    (hW : ∀ c, (∑ p, if f p = c then W p else 0) = ∑ p, if f p = c then W' p else 0) :
    P W ↔ P W' := by
  obtain ⟨N, hN⟩ : ∃ N, N = ∑ p, W p := ⟨_, rfl⟩
  induction N generalizing P W W' with
  | zero =>
    have h0 : ∀ p, W p = 0 := fun p =>
      Finset.sum_eq_zero_iff.1 hN.symm p (Finset.mem_univ p)
    suffices W = W' by rw [this]
    funext p
    have hp := hW (f p)
    simp only [h0, ite_self, Finset.sum_const_zero] at hp
    rw [h0]
    simpa using (Finset.sum_eq_zero_iff.1 hp.symm p (Finset.mem_univ p)).symm
  | succ N ih =>
    obtain ⟨p, -, hp⟩ : ∃ p ∈ Finset.univ, W p ≠ 0 := Finset.exists_ne_zero_of_sum_ne_zero
      (by omega)
    obtain ⟨p', -, hp'⟩ : ∃ p' ∈ Finset.univ, (if f p' = f p then W' p' else 0) ≠ 0 :=
      Finset.exists_ne_zero_of_sum_ne_zero (by
        rw [← hW]
        intro h0
        exact hp (by simpa using Finset.sum_eq_zero_iff.1 h0 p (Finset.mem_univ p)))
    have hff : f p' = f p := by_contra fun hne => hp' (if_neg hne)
    rw [if_pos hff] at hp'
    obtain ⟨V, rfl⟩ : ∃ V, W = V + Pi.single p 1 := ⟨Function.update W p (W p - 1), by
      funext x
      by_cases hx : x = p
      · subst hx
        simp
        omega
      · simp [hx]⟩
    obtain ⟨V', rfl⟩ : ∃ V', W' = V' + Pi.single p' 1 := ⟨Function.update W' p' (W' p' - 1), by
      funext x
      by_cases hx : x = p'
      · subst hx
        simp
        omega
      · simp [hx]⟩
    rw [h V p p' hff.symm]
    refine ih (fun U => P (U + Pi.single p' 1)) (fun U a b hab => ?_) V V' (fun c => ?_) ?_
    · simp only [add_right_comm U _ (Pi.single p' 1)]
      exact h _ a b hab
    · have hc := hW c
      have split : ∀ (U : ι → ℕ) (a : ι), (∑ x, if f x = c then (U + (Pi.single a 1 : ι → ℕ)) x else 0) =
          (∑ x, if f x = c then U x else 0) + if f a = c then 1 else 0 := fun U a => by
        rw [show (if f a = c then 1 else 0) =
          ∑ x, if f x = c then (Pi.single a 1 : ι → ℕ) x else 0 by
            rw [Finset.sum_eq_single a (fun x _ hx => by simp [hx]) (by simp)]
            simp, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ => by split <;> simp
      rw [split, split, hff] at hc
      omega
    · simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single',
        Finset.mem_univ, if_true] at hN
      omega

end FieldTheoryResults.Orbifold

end
