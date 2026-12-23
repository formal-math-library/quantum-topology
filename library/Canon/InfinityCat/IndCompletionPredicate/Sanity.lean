import Canon.InfinityCat.FullyFaithful.Sanity
import Canon.InfinityCat.IndCompletionPredicate
import Canon.Lemmas.Checks.IndCompletions
import Canon.Lemmas.InfinityCat.NatIndCompletion
import Canon.Lemmas.InfinityCat.NerveCompact
import Canon.Lemmas.SSet.NerveColimitExists
import Canon.Lemmas.SSet.NerveSmall
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Countable.Small

/-!
# Tests for the recognition of Ind-completions

In the nerve of a preorder a colimit is a least upper bound and a filtered diagram has directed
image, so an element is compact when it lies under a member of each directed set under whose
least upper bound it lies.  The inclusion of the natural numbers in the extended natural numbers
exhibits an Ind-completion.  Each of the four conditions is needed: the identity of the natural
numbers lacks colimits, the identity of the extended natural numbers has the non-compact value
`⊤`, the map of `0 < 1` to a point is not fully faithful, and a point does not generate `0 < 1`.
For the nerves of categories the notion is that of category theory.
-/

namespace InfinityCat.IndCompletionPredicateSanity

universe w v

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  SSet.CommaNerve InfinityCat.NerveCompact
open scoped Cardinal

/-- For categories the notion is that of category theory: a functor exhibits its target as the
Ind-completion of its source exactly when its nerve does. -/
theorem isIndCompletion_nerveMap_iff {C D : Type (w + 1)} [Category.{w} C] [Category.{w} D]
    (F : C ⥤ D) : IsIndCompletion.{w} (nerveMap F) ↔ PrTensor.IsIndCompletion F :=
  Checks.IndCompletions.isIndCompletion_nerveMap_iff F

/-- A natural number, as an extended natural number. -/
def natEmbedding : ℕ ↪o ℕ∞ where
  toFun n := (n : ℕ∞)
  inj' _ _ h := ENat.natCast_inj.1 h
  map_rel_iff' := ENat.natCast_le_natCast

/-- Example of the source's kind: the inclusion of the natural numbers in the extended natural
numbers exhibits an Ind-completion, the one new object being the colimit of the whole chain. -/
theorem isIndCompletion_nat :
    IsIndCompletion.{w} (nerveMap natEmbedding.monotone.functor) :=
  NatIndCompletion.isIndCompletion

/-- The identity of the natural numbers exhibits no Ind-completion: the chain of all numbers
has no colimit. -/
theorem not_isIndCompletion_id_nat : ¬ IsIndCompletion.{w} (𝟙 (nerve ℕ)) := by
  rintro ⟨_, _, hcol, -, -, -⟩
  obtain ⟨b, hb⟩ := (NerveColimit.exists_isColimitCocone_iff (𝟙 (nerve ℕ))).1
    (hcol (nerve ℕ) (fun n => small_nerve_obj.{w} ℕ n) (𝟙 _) isCardinalFiltered_nerve_nat)
  have h : b + 1 ≤ b := hb.1 ⟨nerveEquiv.symm (b + 1), rfl⟩
  omega

/-- The identity of the extended natural numbers exhibits no Ind-completion: its value `⊤` is
not compact. -/
theorem not_isIndCompletion_id_eNat : ¬ IsIndCompletion.{w} (𝟙 (nerve ℕ∞)) := by
  rintro ⟨_, _, -, -, hcpt, -⟩
  let p := nerveMap natEmbedding.monotone.functor
  have hl : IsLUB (Set.range fun k : (nerve ℕ) _⦋0⦌ => nerveEquiv (p.app _ k)) (⊤ : ℕ∞) := by
    refine ⟨fun _ _ => le_top, fun b hb => ?_⟩
    exact le_of_eq (ENat.eq_top_iff_forall_ge.2 fun n => hb ⟨nerveEquiv.symm n, rfl⟩).symm
  obtain ⟨c, hc⟩ := (NerveColimit.exists_isColimitCocone_iff p).2 ⟨⊤, hl⟩
  have htop : nerveEquiv (coconeApex c) = ⊤ :=
    ((NerveLimit.isColimitCocone_iff_isLUB p c).1 hc).unique hl
  have hw := hcpt (nerveEquiv.symm ⊤) (nerve ℕ) (fun n => small_nerve_obj.{w} ℕ n) p c
    isCardinalFiltered_nerve_nat hc
  set T := comma.toProd (SSet.const (X := Δ[0]) (nerveEquiv.symm (⊤ : ℕ∞))) (coconeHomotopy c)
  set j : (Δ[0] : SSet.{0}) ⊗ nerve ℕ ⟶ Δ[0] ⊗ (Δ[1] ⊗ nerve ℕ) :=
    Δ[0] ◁ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (nerve ℕ))
  have hE : IsEmpty ((Limits.pullback T j) _⦋0⦌) := ⟨fun v => by
    have hle := le_of_comma_vertex _ _ ((Limits.pullback.fst T j).app _ v)
    have hv : T.app _ ((Limits.pullback.fst T j).app _ v) =
        j.app _ ((Limits.pullback.snd T j).app _ v) :=
      congrArg (fun χ : Limits.pullback T j ⟶ _ => χ.app _ v) Limits.pullback.condition
    rw [hv] at hle
    obtain ⟨k, hk⟩ : ∃ k, k = ((Limits.pullback.snd T j).app _ v).2 := ⟨_, rfl⟩
    have h0 : (coconeHomotopy c).app _
        (j.app _ ((Limits.pullback.snd T j).app _ v)).2 = p.app _ k := by
      subst hk
      exact (congrArg (fun χ : ((Δ[1] : SSet.{0}) ⊗ nerve ℕ) ⟶ nerve ℕ∞ =>
          χ.app (op ⦋0⦌) (j.app _ ((Limits.pullback.snd T j).app _ v)).2)
        (coconeHomotopy_eq_braiding_coconeCylinder c)).trans
        (congrArg (fun χ : nerve ℕ ⟶ nerve ℕ∞ =>
          χ.app (op ⦋0⦌) ((Limits.pullback.snd T j).app _ v).2) (ι₀_coconeCylinder c))
    rw [h0] at hle
    obtain ⟨n, rfl⟩ := nerveEquiv.symm.surjective k
    have ht := le_trans (le_of_eq ((Equiv.apply_symm_apply nerveEquiv (⊤ : ℕ∞)).symm.trans
      (congrArg nerveEquiv (SSet.const_app_vertex (Z := Δ[0]) (Y := nerve ℕ∞)
        (nerveEquiv.symm (⊤ : ℕ∞)) _).symm))) hle
    exact ENat.natCast_ne_top n (top_le_iff.1 ht)⟩
  obtain ⟨t, ht⟩ := exists_comma_vertex
    (SSet.const (X := Δ[0]) (nerveEquiv.symm (⊤ : ℕ∞))) (coconeHomotopy c)
    ((stdSimplex.obj₀Equiv.symm 0,
      ((stdSimplex.obj₀Equiv.symm 1, nerveEquiv.symm 0) : ((Δ[1] : SSet.{0}) ⊗ nerve ℕ) _⦋0⦌)))
    (by
      rw [coconeHomotopy_eq_braiding_coconeCylinder]
      have h1 := congrArg (fun χ : nerve ℕ ⟶ nerve ℕ∞ =>
        nerveEquiv (χ.app (op ⦋0⦌) ((nerveEquiv.symm 0 : (nerve ℕ) _⦋0⦌))))
          (ι₁_coconeCylinder c)
      refine le_trans le_top (le_of_eq (htop.symm.trans (Eq.trans ?_ h1.symm)))
      exact (congrArg nerveEquiv (InitialVertex.const_app_zero _ _)).symm)
  exact (isEmpty_vertices_of_isWeakEquivalence hw hE).false t

/-- The map of `0 < 1` to a point exhibits no Ind-completion: it is not fully faithful. -/
theorem not_isIndCompletion_collapse :
    ¬ IsIndCompletion.{w} (SSet.const (nerveEquiv.symm (0 : Fin 1)) :
      nerve (Fin 2) ⟶ nerve (Fin 1)) := by
  rintro ⟨_, _, -, hff, -, -⟩
  obtain ⟨g, -, -⟩ := hff (nerveEquiv.symm 1) (nerveEquiv.symm 0)
  have key : ∀ u v : (nerve (Fin 1)) _⦋0⦌,
      Nonempty ((Δ[0] : SSet.{0}) ⟶ homSpace (nerve (Fin 1)) u v) := fun u v => by
    obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective u
    obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective v
    exact ⟨(isTerminalHomSpaceNerveOfLE (le_of_eq (Subsingleton.elim a b))).from _⟩
  exact absurd (le_of_hom_homSpace_nerve ((key _ _).some ≫ g) : (1 : Fin 2) ≤ 0) (by decide)

/-- The map to the point of the Kan complex of two-cocycles of `ℤ/2` exhibits no Ind-completion:
it is bijective on homotopy classes of arrows, but not an equivalence of mapping spaces. -/
theorem not_isIndCompletion_loop :
    ¬ IsIndCompletion.{w} (stdSimplex.isTerminalObj₀.from RepresentableExamples.K.{v}.op.op) := by
  rintro ⟨_, _, -, hff, -, -⟩
  exact FullyFaithfulSanity.not_isFullyFaithful_loop
    ((FullyFaithfulSanity.isFullyFaithful_iff_quasicategory _).2 hff)

/-- The point `0` of `0 < 1` exhibits no Ind-completion: it does not generate `1`, as a colimit
of copies of `0` is `0`. -/
theorem not_isIndCompletion_point :
    ¬ IsIndCompletion.{w} (SSet.const (nerveEquiv.symm (0 : Fin 2)) :
      (Δ[0] : SSet.{0}) ⟶ nerve (Fin 2)) := by
  rintro ⟨_, _, -, -, -, hgen⟩
  have h := hgen (fun x => nerveEquiv x = 0) (fun a =>
      (congrArg nerveEquiv (InitialVertex.const_app_zero _ a)).trans (Equiv.apply_symm_apply _ _))
    (fun K _ p c _ hc hk => le_antisymm
      (((NerveLimit.isColimitCocone_iff_isLUB p c).1 hc).2 fun _ ⟨k, e⟩ => by
        simp [← e, hk k]) (Fin.zero_le _)) (nerveEquiv.symm 1)
  simp at h

end InfinityCat.IndCompletionPredicateSanity
