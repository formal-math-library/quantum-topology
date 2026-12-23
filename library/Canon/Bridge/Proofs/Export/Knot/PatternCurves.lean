import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Circle
import Mathlib.Logic.Relation

/-!
# Curves of a pattern by arcs, pseudomanifolds by chains

The older part of the library reads the curves of a pattern on a tetrahedron as the cycles of a successor
permutation, and connectedness of an edge star by constancy of labellings. Both are the usual
relations: being joined by arcs, and being joined through shared triangles.

## Main results

* `Canon.TetraComplex.Pattern.onSameCurve_iff_eqvGen`
* `Canon.TetraComplex.isPseudoManifold_of_eqvGen`
-/

namespace Canon.TetraComplex

variable {V : Type*} [LinearOrder V] {K : TetraComplex V}

namespace Pattern

variable {P : K.Pattern} {s : Finset V}

/-- Two points of a tetrahedron are on one curve exactly when arcs in its triangles join them. -/
theorem onSameCurve_iff_eqvGen (hs : s ∈ K.tets) (x y : P.ptsIn s) :
    P.OnSameCurve hs x y ↔
      Relation.EqvGen (fun a b : Finset V × ℤ => a ∈ P.pts ∧
        ∃ F ∈ K.triangles, F ⊆ s ∧ a.1 ⊆ F ∧ P.partner F a = b) x y := by
  set R := fun a b : Finset V × ℤ => a ∈ P.pts ∧
    ∃ F ∈ K.triangles, F ⊆ s ∧ a.1 ⊆ F ∧ P.partner F a = b
  constructor
  · rintro ⟨i, rfl⟩
    have step : ∀ z : P.ptsIn s,
        Relation.EqvGen R (z : Finset V × ℤ) (P.nextPoint hs z) := by
      intro z
      obtain ⟨hF, hFs, -⟩ := exitFace_spec hs 1 z
      exact .rel _ _ ⟨(Finset.mem_filter.1 z.2).1, _, (Finset.mem_filter.1 hF).1, hFs,
        (Finset.mem_filter.1 hF).2, rfl⟩
    induction i using Int.induction_on with
    | zero => exact .refl _
    | succ i ih =>
      rw [add_comm (i : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply]
      exact ih.trans _ _ _ (step _)
    | pred i ih =>
      refine ih.trans _ _ _ (Relation.EqvGen.symm _ _ ?_)
      have h := step ((P.nextPoint hs ^ (-(i : ℤ) - 1)) x)
      rwa [← Equiv.Perm.mul_apply, mul_self_zpow, sub_add_cancel] at h
  · intro h
    have key : ∀ a b, Relation.EqvGen R a b →
        (a ∈ P.ptsIn s ↔ b ∈ P.ptsIn s) ∧
          ∀ (ha : a ∈ P.ptsIn s) (hb : b ∈ P.ptsIn s), P.OnSameCurve hs ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b h
      induction h with
      | rel a b hab =>
        obtain ⟨ha, F, hF, hFs, haF, rfl⟩ := hab
        have hmem : a ∈ P.ptsIn s := Finset.mem_filter.2 ⟨ha, haF.trans hFs⟩
        refine ⟨iff_of_true hmem (isClosedIn_ptsIn.partner_mem _ hmem _
          (Finset.mem_filter.2 ⟨hF, haF⟩) hFs), fun ha' hb => ?_⟩
        obtain ⟨z, hz, hc⟩ :=
          onSameCurve_partner hs ⟨a, ha'⟩ (Finset.mem_filter.2 ⟨hF, haF⟩) hFs
        rwa [show z = ⟨_, hb⟩ from Subtype.ext hz] at hc
      | refl a => exact ⟨Iff.rfl, fun _ _ => Equiv.Perm.SameCycle.refl _ _⟩
      | symm a b _ ih => exact ⟨ih.1.symm, fun hb ha => Equiv.Perm.SameCycle.symm (ih.2 ha hb)⟩
      | trans a b c _ _ ih₁ ih₂ =>
        exact ⟨ih₁.1.trans ih₂.1, fun ha hc =>
          Equiv.Perm.SameCycle.trans (ih₁.2 ha (ih₁.1.1 ha)) (ih₂.2 _ hc)⟩
    exact (key _ _ h).2 x.2 y.2

/-- A pattern is reduced exactly when no two points of one edge of a tetrahedron are joined by
arcs in its triangles. -/
theorem isReduced_iff_eqvGen :
    P.IsReduced ↔ ∀ s ∈ K.tets, ∀ x ∈ P.pts, ∀ y ∈ P.pts, x.1 ⊆ s → y.1 ⊆ s →
      Relation.EqvGen (fun a b : Finset V × ℤ => a ∈ P.pts ∧
        ∃ F ∈ K.triangles, F ⊆ s ∧ a.1 ⊆ F ∧ P.partner F a = b) x y →
      x.1 = y.1 → x = y := by
  constructor
  · intro h s hs x hx y hy hxs hys hxy he
    exact congrArg Subtype.val (h s hs ⟨x, Finset.mem_filter.2 ⟨hx, hxs⟩⟩
      ⟨y, Finset.mem_filter.2 ⟨hy, hys⟩⟩ ((onSameCurve_iff_eqvGen hs _ _).2 hxy) he)
  · intro h s hs x y hxy he
    exact Subtype.ext (h s hs x (Finset.mem_filter.1 x.2).1 y (Finset.mem_filter.1 y.2).1
      (Finset.mem_filter.1 x.2).2 (Finset.mem_filter.1 y.2).2
      ((onSameCurve_iff_eqvGen hs x y).1 hxy) he)

end Pattern

/-- Edge stars connected by chains through shared triangles make a pseudomanifold in the older
sense, where labellings agreeing across those triangles are constant. -/
theorem isPseudoManifold_of_eqvGen (hle : ∀ F ∈ K.triangles, (K.tetsAt F).card ≤ 2)
    (hconn : ∀ e ∈ K.edges, ∀ s ∈ K.tetsAt e, ∀ t ∈ K.tetsAt e,
      Relation.EqvGen (fun u w => ∃ F ∈ K.trianglesAt e, u ∈ K.tetsAt F ∧ w ∈ K.tetsAt F) s t) :
    K.IsPseudoManifold where
  card_tetsAt_le := hle
  star_connected e he _ hd s hs t ht :=
    Relation.EqvGen.rec (fun u w ⟨F, hF, hu, hw⟩ => hd F hF u hu w hw) (fun _ => rfl)
      (fun _ _ _ h => h.symm) (fun _ _ _ _ _ h h' => h.trans h') (hconn e he s hs t ht)

end Canon.TetraComplex
