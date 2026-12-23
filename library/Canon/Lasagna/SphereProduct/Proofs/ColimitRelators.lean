/-
The colimit of the cables is their cabled homology.
-/
import Canon.Lasagna.SphereProduct.Proofs.CapCup.Ranges
import Canon.Lasagna.SphereProduct.Proofs.Shapes.AnnulusDots
import Canon.Lasagna.SphereProduct.Proofs.Shapes.DottedAnnuli
import Canon.Lemmas.StatementNotions.CabledColimit.Quotient
import Canon.Lemmas.StatementNotions.PairInsertion.Basic
import Canon.Lemmas.StatementNotions.StrandPermutation.ExactlyOne
import Canon.StatementNotions.CabledColimit

/-!
# The relators of the colimit of the cables

In the colimit of the homologies of the cables of a framed link every class is identified with its
images under all permutations of the parallels.  In the cabled homology it is identified with its
images under braids only, and the undotted annuli are killed.  These are the same relations: the
exchange of two parallels of opposite directions is `id - ⌣ ∘ ⌢`, and the images of `⌣ ∘ ⌢` are
those of the undotted annulus.

## Main results

* `StatementNotions.span_relators_eq`: the two sets of relators have the same span.
* `StatementNotions.exists_cabledColimit_equiv`: the colimit is the cabled homology.
-/

open scoped Manifold ContDiff DirectSum
open Metric Lasagna

noncomputable section

namespace StatementNotions

attribute [local instance] optionOrder

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {F : Type} [Field F] {A : Theory.{0} F 2} {α : Fin m → ℤ}

/-- A further pair of parallels keeps the class. -/
theorem addPair_sub_eq {c : (Fin m → ℕ) × (Fin m → ℕ)} (hc : ∀ j, (c.1 j : ℤ) - c.2 j = α j)
    (i : Fin m) : ∀ j, ((addPair c i).1 j : ℤ) - (addPair c i).2 j = α j :=
  (Multiplicity.addPair ⟨c, hc⟩ i).2

/-- The classes of one cable in the sum of the cables. -/
def cableInclusion (A : Theory.{0} F 2) (T : Knot.Tube L) {c : (Fin m → ℕ) × (Fin m → ℕ)}
    (hc : ∀ i, (c.1 i : ℤ) - c.2 i = α i) :
    (⨁ d, A.space (cable T c) d) →ₗ[F] CableSum A T α :=
  DirectSum.toModule F (ℤ × ℤ) _ fun d => DirectSum.lof F (Multiplicity α × (ℤ × ℤ))
    (fun q : Multiplicity α × (ℤ × ℤ) => A.space (cable T q.1.1) q.2) (⟨c, hc⟩, d)

theorem cableInclusion_of {c : (Fin m → ℕ) × (Fin m → ℕ)} (hc : ∀ i, (c.1 i : ℤ) - c.2 i = α i)
    (d : ℤ × ℤ) (v : A.space (cable T c) d) :
    cableInclusion A T hc (DirectSum.of (fun d => A.space (cable T c) d) d v) =
      DirectSum.of (fun q : Multiplicity α × (ℤ × ℤ) => A.space (cable T q.1.1) q.2)
        (⟨c, hc⟩, d) v := by
  rw [cableInclusion, ← DirectSum.lof_eq_of F, ← DirectSum.lof_eq_of F, DirectSum.toModule_lof]

/-- The image of a class under a bare annulus is a relator. -/
theorem cableInclusion_bareMap_mem (c : Multiplicity α) (i : Fin m)
    (w : ⨁ d, A.space (cable T c.1) d) :
    cableInclusion A T (addPair_sub_eq c.2 i) (A.bareMap T c.1 i w) ∈
      Submodule.span F (lowDotRelators A T α) := by
  obtain ⟨D, hb, hS⟩ := Shape.exists_roundLayer T c.1 i
  obtain ⟨E, hE⟩ := Diagram.exists_isDottedAnnulus T c.1 i
  obtain ⟨U, hUc, hUf, hUn⟩ := exists_flatDiscDiagram
  have hU : (U.surface.degree 2 fun e : Empty => e.elim) = (0, -1) := by
    rw [Surface.degree, hUc, DotSlide.eulerCharacteristic_flatDisc]
    simp
  have key : ∀ (P : ℤ × ℤ) (y : A.space roundUnknot P), P = (0, -1) →
      A.dotMap E y = A.bareMap T c.1 i →
      ∃ y : A.space roundUnknot (0, -1), A.dotMap E y = A.bareMap T c.1 i := by
    rintro P y rfl hy
    exact ⟨y, hy⟩
  obtain ⟨y, hy⟩ := key _ _ hU
    ((A.dotMap_disc_eq_totalMap (hE.isDottedOn hb hS).1 hUc hUf hUn).trans
      (A.totalMap_eq_bareMap_of_roundShape D hb hS))
  rw [← hy]
  induction w using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]; exact zero_mem _
  | add v w hv hw => rw [map_add, map_add]; exact add_mem hv hw
  | of d v =>
    rw [Theory.dotMap_of]
    refine Submodule.subset_span ⟨c, i, E, -1, y, d, v, by norm_num, hE, ?_⟩
    exact cableInclusion_of _ _ _

/-- An annulus with fewer dots is a multiple of a bare one. -/
theorem exists_eq_cableInclusion_bareMap [CharZero F] (hA : A.IsKhRTwo) {r : CableSum A T α}
    (hr : r ∈ lowDotRelators A T α) : ∃ (c : Multiplicity α) (i : Fin m)
      (w : ⨁ d, A.space (cable T c.1) d),
      r = cableInclusion A T (addPair_sub_eq c.2 i) (A.bareMap T c.1 i w) := by
  obtain ⟨c, i, E, j, x, d, v, hj, hE, rfl⟩ := hr
  obtain ⟨a, ha⟩ := Theory.exists_dotMap_eq_smul_bareMap hA.hasUnlinkValues hE (by simpa using hj) x
  refine ⟨c, i, a • DirectSum.of (fun d => A.space (cable T c.1) d) d v, ?_⟩
  rw [map_smul, ← LinearMap.smul_apply, ← ha, Theory.dotMap_of]
  exact (cableInclusion_of (A := A) (T := T) (addPair_sub_eq c.2 i) _ _).symm

/-- The map of an annulus in the sum of the cables. -/
theorem cableInclusion_of_inTheory {c : Multiplicity α} {i : Fin m}
    {E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T c.1)
      (cable T (c.1.1 + Pi.single i 1, c.1.2 + Pi.single i 1))}
    {x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)} {d : ℤ × ℤ} {v : A.space (cable T c.1) d}
    {w : A.space (cable T (c.1.1 + Pi.single i 1, c.1.2 + Pi.single i 1))
      (d + (0, 2 * (((2 : ℕ) : ℤ) - 1)))}
    (h : DirectSum.of (fun p => A.space (cable T (c.1.1 + Pi.single i 1, c.1.2 + Pi.single i 1)) p)
        (E.surface.degree 2 fun b : Option Unit => b.elim (0, ((2 : ℕ) : ℤ) - 1) fun _ => d)
        (A.evaluate E (fun b : Option Unit => b.elim (0, ((2 : ℕ) : ℤ) - 1) fun _ => d)
          fun b => match b with
          | none => x
          | some () => v) =
      DirectSum.of (fun p => A.space (cable T (c.1.1 + Pi.single i 1, c.1.2 + Pi.single i 1)) p)
        _ w) :
    DirectSum.of (fun q : Multiplicity α × (ℤ × ℤ) => A.space (cable T q.1.1) q.2)
        (c.addPair i, E.surface.degree 2 fun b : Option Unit =>
          b.elim (0, ((2 : ℕ) : ℤ) - 1) fun _ => d)
        (A.evaluate E (fun b : Option Unit => b.elim (0, ((2 : ℕ) : ℤ) - 1) fun _ => d)
          fun b => match b with
          | none => x
          | some () => v) = CabledColimit.cableClass A T (c.addPair i) _ w := by
  have h' := congrArg (cableInclusion A T (addPair_sub_eq c.2 i)) h
  exact (cableInclusion_of _ _ _).symm.trans (h'.trans (cableInclusion_of _ _ _))

/-- **The colimit of the cables has the relations of their cabled homology.** -/
theorem span_relators_eq [CharZero F] (hA : A.IsKhRTwo) :
    Submodule.span F (CabledColimit.relators A T α (fun _ => IsStrandPermutation.InTheory A T)
      fun _ => IsPairInsertion.InTheory A T) = Submodule.span F (cabledRelators A T α) := by
  have act : ∀ {c : (Fin m → ℕ) × (Fin m → ℕ)}
      {E : Diagram (fun _ : Unit => cable T c) (cable T c)}
      {f : ∀ d, Module.End F (A.space (cable T c) d)}, ActsBy A E f → ∀ d v,
      A.totalMap E (DirectSum.of (fun d => A.space (cable T c) d) d v) =
        DirectSum.of (fun d => A.space (cable T c) d) d (f d v) :=
    fun hf d v => (A.totalMap_of _ d v).trans (hf d v)
  have low : Submodule.span F (lowDotRelators A T α) ≤ Submodule.span F (cabledRelators A T α) :=
    Submodule.span_mono (Set.subset_union_right.trans Set.subset_union_right)
  have key : ∀ {c : (Fin m → ℕ) × (Fin m → ℕ)} {σ : ∀ i, Equiv.Perm (Fin (c.1 i) ⊕ Fin (c.2 i))}
      {f : ∀ d, Module.End F (A.space (cable T c) d)}, IsStrandPermutation.InTheory A T σ f →
      ∀ (hc : ∀ i, (c.1 i : ℤ) - c.2 i = α i) d v,
        cableInclusion A T hc (DirectSum.of (fun d => A.space (cable T c) d) d (v - f d v)) ∈
          Submodule.span F (cabledRelators A T α) := by
    intro c σ f hf
    induction hf using IsStrandPermutation.InTheory.induction with
    | braid b E f hE hf =>
      intro hc d v
      refine Submodule.subset_span (.inl ⟨⟨_, hc⟩, b, E, d, v, hE, ?_⟩)
      rw [map_sub, map_sub, ← act hf, A.totalMap_of, cableInclusion_of, cableInclusion_of]
    | exchange i E f hE hf =>
      intro hc d v
      rename_i c
      have e : v - (1 - f) d v = f d v := by
        show v - (v - f d v) = _
        rw [sub_sub_cancel]
      have hmem : A.totalMap E (DirectSum.of (fun d => A.space (cable T (addPair c i)) d) d v) ∈
          LinearMap.range (A.bareMap T c i) := hE.range_totalMap hA ▸ LinearMap.mem_range_self _ _
      obtain ⟨w, hw⟩ := hmem
      rw [e, ← act hf, ← hw]
      have hc' : ∀ j, (c.1 j : ℤ) - c.2 j = α j := fun j => by
        have := hc j
        simp only [addPair, Pi.add_apply, Nat.cast_add] at this
        omega
      exact low (cableInclusion_bareMap_mem ⟨c, hc'⟩ i w)
    | mul hσ hτ ih ih' =>
      intro hc d v
      rename_i c σ τ f g
      have e : v - (f * g) d v = (v - g d v) + (g d v - f d (g d v)) := by
        rw [sub_add_sub_cancel]
        rfl
      rw [e, map_add, map_add]
      exact add_mem (ih' hc d v) (ih hc d _)
  have class_sub : ∀ (c : Multiplicity α) d (v w : A.space (cable T c.1) d),
      CabledColimit.cableClass A T c d v - CabledColimit.cableClass A T c d w =
        cableInclusion A T c.2 (DirectSum.of (fun d => A.space (cable T c.1) d) d (v - w)) :=
    fun c d v w => by
      rw [cableInclusion_of]
      exact (map_sub _ _ _).symm
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ (⟨c, σ, f, hf, d, v, rfl⟩ | ⟨c, i, φ, ⟨E, x, hE, hφ⟩, d, v, rfl⟩)
    · rw [SetLike.mem_coe, class_sub]
      exact key hf c.2 d v
    · refine Submodule.subset_span (.inr (.inl ⟨c, i, E, x, d, v, hE.1, hE.2, ?_⟩))
      exact congrArg (_ - ·) (cableInclusion_of_inTheory (hφ d v)).symm
  · rw [Submodule.span_le]
    rintro r (⟨⟨c, hc⟩, b, E, d, v, hE, rfl⟩ | ⟨c, i, E, x, d, v, hx, hE, rfl⟩ | hr)
    · obtain ⟨f, hf⟩ := exists_actsBy A E fun d => hE.isBraidDiagram.degree_eq b.isBraidPath 2 d
      refine Submodule.subset_span (.inl ⟨⟨c, hc⟩, _, f, .braid hE hf, d, v, ?_⟩)
      rw [class_sub, ← cableInclusion_of hc, ← cableInclusion_of hc, map_sub, map_sub, ← act hf,
        A.totalMap_of]
    · obtain ⟨φ, hφ, h⟩ := IsPairInsertion.exists_inTheory (A := A) (T := T) ⟨hx, hE⟩
      refine Submodule.subset_span (.inr ⟨c, i, φ, hφ, d, v, ?_⟩)
      exact congrArg (_ - ·) (cableInclusion_of_inTheory (h d v))
    · obtain ⟨⟨c, hc⟩, i, w, rfl⟩ := exists_eq_cableInclusion_bareMap hA hr
      obtain ⟨E, hE⟩ := exists_capCupDiagram T c i
      obtain ⟨f, hf⟩ := exists_actsBy A E fun d => hE.degree_eq 2 d
      have hmem : A.bareMap T c i w ∈ LinearMap.range (A.totalMap E) :=
        hE.range_totalMap hA ▸ LinearMap.mem_range_self _ _
      obtain ⟨u, hu⟩ := hmem
      rw [← hu]
      clear hu
      induction u using DirectSum.induction_on with
      | zero => rw [map_zero, map_zero]; exact zero_mem _
      | add v w hv hw => rw [map_add, map_add]; exact add_mem hv hw
      | of d v =>
        refine Submodule.subset_span
          (.inl ⟨⟨_, addPair_sub_eq hc i⟩, _, 1 - f, .exchange hE hf, d, v, ?_⟩)
        rw [act hf, class_sub]
        refine congrArg _ (congrArg _ ?_)
        show f d v = v - (v - f d v)
        rw [sub_sub_cancel]

/-- **The colimit of the cables is their cabled homology**, with the same classes in the same
bidegrees. -/
theorem exists_cabledColimit_equiv {k : Type} [Field k] [CharZero k]
    (K : {A : Theory.{0} k 2 // FoamCat.IsFoamKhRAlgebra A}) (hK : K.1.IsKhRTwo) (T : Knot.Tube L)
    (α : Fin m → ℤ) :
    ∃ e : CabledColimit K T α ≃ₗ[k] CabledHomology K.1 T α,
      (∀ (c : (Fin m → ℕ) × (Fin m → ℕ)) (hc : ∀ i, (c.1 i : ℤ) - c.2 i = α i) (d : ℤ × ℤ)
        (v : K.1.space (cable T c) d), e (CabledColimit.mk c hc d v) = CabledHomology.mk c hc d v) ∧
      ∀ p : ℤ × ℤ, (CabledColimit.gradedPiece K T α p).map e.toLinearMap =
        CabledHomology.gradedPiece K.1 T α p := by
  obtain ⟨q, hq⟩ := Supplements.exists_cabledColimit_equiv_quotient (K := K) (T := T) (α := α)
  let r := Submodule.quotEquivOfEq _ _ (span_relators_eq (T := T) (α := α) hK)
  let e : CabledColimit K T α ≃ₗ[k] CabledHomology K.1 T α := q.trans r
  have he : ∀ (c : (Fin m → ℕ) × (Fin m → ℕ)) (hc : ∀ i, (c.1 i : ℤ) - c.2 i = α i) (d : ℤ × ℤ)
      (v : K.1.space (cable T c) d), e (CabledColimit.mk c hc d v) = CabledHomology.mk c hc d v :=
    fun c hc d v => (congrArg r (hq c hc d v)).trans (Submodule.quotEquivOfEq_mk _ _ _ _)
  refine ⟨e, he, fun p => ?_⟩
  have hd : ∀ (c : (Fin m → ℕ) × (Fin m → ℕ)) (d : ℤ × ℤ), CabledColimit.shiftedDegree c d =
      d + (0, (1 - ((2 : ℕ) : ℤ)) * ∑ i, ((c.1 i : ℤ) + c.2 i)) := fun c d =>
    Prod.ext (by simp [CabledColimit.shiftedDegree]) (by
      simp only [CabledColimit.shiftedDegree, Prod.snd_sub, Prod.snd_add]
      push_cast
      ring)
  rw [Supplements.gradedPiece_eq_span, Submodule.map_span]
  refine congrArg (Submodule.span k) (Set.ext fun y => ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨c, hc, d, v, hp, rfl⟩, rfl⟩
    exact ⟨c, hc, d, v, (hd c d).symm.trans hp, he c hc d v⟩
  · rintro ⟨c, hc, d, v, hp, rfl⟩
    exact ⟨_, ⟨c, hc, d, v, (hd c d).trans hp, rfl⟩, he c hc d v⟩

end StatementNotions

end
