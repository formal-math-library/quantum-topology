/-
The colimit of the cables with annuli that act on one cable.
-/
import Canon.Lasagna.KhovanovTheory.Proofs.Existence
import Canon.Lasagna.SphereProduct.Proofs.ColimitRelators
import Canon.Models.FurtherNotions.ParallelBraids

/-!
# Annuli that act on one cable

The colimit of the cables of a framed link kills the images of the annuli without dots that are born
along a component.  For `N = 2` these relations can be stated inside one cable: on a cable with a
pair of opposite parallels the annuli act by the cobordism `⌣ ∘ ⌢`, which caps the pair off and
bears it anew, and the colimit kills the images of this action.  Together with the braids of equally
directed parallels the action makes all permutations of the parallels of a component trivial.

## Main results

* `FurtherNotions.cableColimit.span_relators_eq`: the colimit has the relations of the braids, of the
  cobordisms `⌣ ∘ ⌢` and of the dotted annuli.
* `FurtherNotions.cableColimit.span_braid_union_capCup`: the first two of these are the relations of all
  permutations of the parallels of the components with a handle.
* `FurtherNotions.exists_cableColimit_equiv_action`: the colimit is the quotient by these relations.
-/

open scoped Manifold DirectSum
open Metric Lasagna StatementNotions

noncomputable section

namespace FurtherNotions

attribute [local instance] optionOrder

namespace cableColimit

open IsParallelAction (KeepsSides)

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {F : Type} [Field F]

section Relators

variable (A : Theory.{0} F 2) (T : Knot.Tube L) (J : Finset (Fin m)) (α : Fin m → ℤ)

/-- The differences of a class and its images under braids of equally directed parallels. -/
def braidRelators : Set (cableColimit.Sum A T J α) :=
  {r | ∃ (k : cableColimit.Index J α) (b : CableBraid k.1)
    (E : Diagram (fun _ : Unit => cable T k.1) (cable T k.1)) (d : ℤ × ℤ)
    (v : A.space (cable T k.1) d), KeepsSides b ∧ E.IsBraid T b ∧
    r = cableColimit.of A T k d v - cableColimit.of A T k (E.surface.degree 2 fun _ => d)
      (A.evaluate E (fun _ => d) fun _ => v)}

/-- The images of the annuli that act on one cable: they cap a pair of opposite parallels of a
component with a handle off and bear it anew. -/
def capCupRelators : Set (cableColimit.Sum A T J α) :=
  {r | ∃ (k : cableColimit.Index J α) (i : Fin m) (hi : i ∉ J)
    (E : Diagram (fun _ : Unit => cable T (addPair k.1 i)) (cable T (addPair k.1 i))) (d : ℤ × ℤ)
    (v : A.space (cable T (addPair k.1 i)) d), IsCapCup T i E ∧
    r = cableColimit.of A T (k.addPair hi) (E.surface.degree 2 fun _ => d)
      (A.evaluate E (fun _ => d) fun _ => v)}

/-- The differences of a class and its images under annuli with a dot. -/
def dotRelators : Set (cableColimit.Sum A T J α) :=
  {r | ∃ (k : cableColimit.Index J α) (i : Fin m) (hi : i ∉ J)
    (E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k.1)
      (cable T (addPair k.1 i))) (x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)) (d : ℤ × ℤ)
    (v : A.space (cable T k.1) d), E.IsDottedAnnulus T i ∧ A.IsDot x ∧
    r = cableColimit.of A T k d v - cableColimit.annulus A k hi E x v}

/-- The differences of a class and its images under all permutations of the parallels of the
components. -/
def permutationRelators : Set (cableColimit.Sum A T J α) :=
  {r | ∃ (k : cableColimit.Index J α) (σ : ∀ i, Equiv.Perm (Fin (k.1.1 i) ⊕ Fin (k.1.2 i)))
    (f : ∀ d, Module.End F (A.space (cable T k.1) d)) (d : ℤ × ℤ) (v : A.space (cable T k.1) d),
    IsStrandPermutation.InTheory A T σ f ∧
    r = cableColimit.of A T k d v - cableColimit.of A T k d (f d v)}

end Relators

variable {A : Theory.{0} F 2} {T : Knot.Tube L} {J : Finset (Fin m)} {α : Fin m → ℤ}

/-- A further pair of parallels keeps the class. -/
theorem hasClass_addPair (k : cableColimit.Index J α) {i : Fin m} (hi : i ∉ J) :
    cableColimit.HasClass J α (addPair k.1 i) :=
  (k.addPair hi).2

/-- The classes of one cable in the sum of the cables. -/
def inclusion (A : Theory.{0} F 2) (T : Knot.Tube L) {c : (Fin m → ℕ) × (Fin m → ℕ)}
    (hc : cableColimit.HasClass J α c) :
    (⨁ d, A.space (cable T c) d) →ₗ[F] cableColimit.Sum A T J α :=
  DirectSum.toModule F (ℤ × ℤ) _ fun d => DirectSum.lof F (cableColimit.Index J α × (ℤ × ℤ))
    (fun q : cableColimit.Index J α × (ℤ × ℤ) => A.space (cable T q.1.1) q.2) (⟨c, hc⟩, d)

theorem inclusion_of {c : (Fin m → ℕ) × (Fin m → ℕ)} (hc : cableColimit.HasClass J α c)
    (d : ℤ × ℤ) (v : A.space (cable T c) d) :
    inclusion A T hc (DirectSum.of (fun d => A.space (cable T c) d) d v) =
      cableColimit.of A T ⟨c, hc⟩ d v := by
  rw [inclusion, ← DirectSum.lof_eq_of F, DirectSum.toModule_lof]
  rfl

/-- The image of a class under a cobordism of its cable to itself. -/
theorem inclusion_totalMap {c : (Fin m → ℕ) × (Fin m → ℕ)} (hc : cableColimit.HasClass J α c)
    (E : Diagram (fun _ : Unit => cable T c) (cable T c)) (d : ℤ × ℤ)
    (v : A.space (cable T c) d) :
    inclusion A T hc (A.totalMap E (DirectSum.of (fun d => A.space (cable T c) d) d v)) =
      cableColimit.of A T ⟨c, hc⟩ (E.surface.degree 2 fun _ => d)
        (A.evaluate E (fun _ => d) fun _ => v) := by
  rw [A.totalMap_of, inclusion_of]

/-- The image of a class under a dotted annulus. -/
theorem inclusion_dotMap (k : cableColimit.Index J α) {i : Fin m} (hi : i ∉ J)
    (E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k.1)
      (cable T (addPair k.1 i))) {j : ℤ} (x : A.space roundUnknot (0, j)) (d : ℤ × ℤ)
    (v : A.space (cable T k.1) d) :
    inclusion A T (hasClass_addPair k hi)
        (A.dotMap E x (DirectSum.of (fun d => A.space (cable T k.1) d) d v)) =
      cableColimit.annulus A k hi E x v := by
  rw [Theory.dotMap_of, inclusion_of]
  rfl

/-! ### The images of the annuli -/

/-- The image of a class under an annulus without dots is among the relations. -/
theorem inclusion_bareMap_mem (k : cableColimit.Index J α) {i : Fin m} (hi : i ∉ J)
    (w : ⨁ d, A.space (cable T k.1) d) :
    inclusion A T (hasClass_addPair k hi) (A.bareMap T k.1 i w) ∈
      Submodule.span F (cableColimit.relators A T J α) := by
  obtain ⟨D, hb, hS⟩ := Shape.exists_roundLayer T k.1 i
  obtain ⟨E, hE⟩ := Diagram.exists_isDottedAnnulus T k.1 i
  obtain ⟨U, hUc, hUf, hUn⟩ := exists_flatDiscDiagram
  have hU : (U.surface.degree 2 fun e : Empty => e.elim) = (0, -1) := by
    rw [Surface.degree, hUc, DotSlide.eulerCharacteristic_flatDisc]
    simp
  have key : ∀ (P : ℤ × ℤ) (y : A.space roundUnknot P), P = (0, -1) →
      A.dotMap E y = A.bareMap T k.1 i →
      ∃ y : A.space roundUnknot (0, -1), A.dotMap E y = A.bareMap T k.1 i := by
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
    rw [inclusion_dotMap k hi]
    exact Submodule.subset_span (.inr ⟨k, i, hi, E, d, v, hE, .inr ⟨-1, y, by norm_num, rfl⟩⟩)

/-- The image of a class under an annulus without dots is a sum of images under `⌣ ∘ ⌢`. -/
theorem inclusion_bareMap_mem_capCup [CharZero F] (hA : A.IsKhRTwo) (k : cableColimit.Index J α)
    {i : Fin m} (hi : i ∉ J) (w : ⨁ d, A.space (cable T k.1) d) :
    inclusion A T (hasClass_addPair k hi) (A.bareMap T k.1 i w) ∈
      Submodule.span F (capCupRelators A T J α) := by
  obtain ⟨E, hE⟩ := exists_capCupDiagram T k.1 i
  have hmem : A.bareMap T k.1 i w ∈ LinearMap.range (A.totalMap E) :=
    hE.range_totalMap hA ▸ LinearMap.mem_range_self _ _
  obtain ⟨u, hu⟩ := hmem
  rw [← hu]
  clear hu
  induction u using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]; exact zero_mem _
  | add v w hv hw => rw [map_add, map_add]; exact add_mem hv hw
  | of d v => exact Submodule.subset_span ⟨k, i, hi, E, d, v, hE, inclusion_totalMap _ E d v⟩

/-- **The relations of the colimit of the cables.**  The annuli with fewer dots may be replaced by
those that act on one cable: the colimit makes the braids of equally directed parallels act
trivially, kills the action of the annuli `⌣ ∘ ⌢` and identifies a class with its images under the
dotted annuli. -/
theorem span_relators_eq [CharZero F] (hA : A.IsKhRTwo) :
    Submodule.span F (cableColimit.relators A T J α) = Submodule.span F
      (braidRelators A T J α ∪ capCupRelators A T J α ∪ dotRelators A T J α) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro r (⟨k, b, E, d, v, hb, hE, rfl⟩ |
      ⟨k, i, hi, E, d, v, hE, ⟨x, hx, rfl⟩ | ⟨j, x, hj, rfl⟩⟩)
    · exact Submodule.subset_span (.inl (.inl ⟨k, b, E, d, v, hb, hE, rfl⟩))
    · exact Submodule.subset_span (.inr ⟨k, i, hi, E, x, d, v, hE, hx, rfl⟩)
    · obtain ⟨a, ha⟩ :=
        Theory.exists_dotMap_eq_smul_bareMap hA.hasUnlinkValues hE (by simpa using hj) x
      rw [← inclusion_dotMap, ha, LinearMap.smul_apply, map_smul]
      exact Submodule.smul_mem _ _ (Submodule.span_mono
        (Set.subset_union_right.trans Set.subset_union_left)
        (inclusion_bareMap_mem_capCup hA k hi _))
  · rw [Submodule.span_le]
    rintro r ((⟨k, b, E, d, v, hb, hE, rfl⟩ | ⟨k, i, hi, E, d, v, hE, rfl⟩) |
      ⟨k, i, hi, E, x, d, v, hE, hx, rfl⟩)
    · exact Submodule.subset_span (.inl ⟨k, b, E, d, v, hb, hE, rfl⟩)
    · have hmem : A.totalMap E (DirectSum.of (fun d => A.space (cable T (addPair k.1 i)) d) d v) ∈
          LinearMap.range (A.bareMap T k.1 i) := hE.range_totalMap hA ▸ LinearMap.mem_range_self _ _
      obtain ⟨w, hw⟩ := hmem
      have h := inclusion_bareMap_mem k hi w
      rw [hw, inclusion_totalMap] at h
      exact h
    · exact Submodule.subset_span (.inr ⟨k, i, hi, E, d, v, hE, .inl ⟨x, hx, rfl⟩⟩)

/-! ### All permutations of the parallels -/

/-- A class and its image under any braid differ by relations of braids of equally directed
parallels. -/
theorem inclusion_sub_totalMap_mem {c : (Fin m → ℕ) × (Fin m → ℕ)}
    (hfac : A.FactorsThroughSymmetricGroups T c) (hc : cableColimit.HasClass J α c)
    {b : CableBraid c} {E : Diagram (fun _ : Unit => cable T c) (cable T c)} (hE : E.IsBraid T b)
    (d : ℤ × ℤ) (v : A.space (cable T c) d) :
    cableColimit.of A T ⟨c, hc⟩ d v - inclusion A T hc
        (A.totalMap E (DirectSum.of (fun d => A.space (cable T c) d) d v)) ∈
      Submodule.span F (braidRelators A T J α) := by
  obtain ⟨ρ, hρ⟩ := hfac
  obtain ⟨b', hb', hb⟩ := exists_keepsSides_perm b.perm
  obtain ⟨E', hE'⟩ := exists_diagram_isBraid T b'
  have h : A.totalMap E (DirectSum.of (fun d => A.space (cable T c) d) d v) =
      A.totalMap E' (DirectSum.of (fun d => A.space (cable T c) d) d v) := by
    rw [A.totalMap_of, A.totalMap_of]
    exact (hρ b E hE d v).trans (hb ▸ (hρ b' E' hE' d v).symm)
  rw [h, inclusion_totalMap]
  exact Submodule.subset_span ⟨⟨c, hc⟩, b', E', d, v, hb', hE', rfl⟩

/-- A class and its image under a permutation of the parallels differ by relations of braids and of
cobordisms `⌣ ∘ ⌢`. -/
theorem of_sub_of_mem (hfac : ∀ c, A.FactorsThroughSymmetricGroups T c)
    {c : (Fin m → ℕ) × (Fin m → ℕ)} {σ : ∀ i, Equiv.Perm (Fin (c.1 i) ⊕ Fin (c.2 i))}
    {f : ∀ d, Module.End F (A.space (cable T c) d)} (hf : IsStrandPermutation.InTheory A T σ f) :
    ∀ (hc : cableColimit.HasClass J α c) (d : ℤ × ℤ) (v : A.space (cable T c) d),
      cableColimit.of A T ⟨c, hc⟩ d v - cableColimit.of A T ⟨c, hc⟩ d (f d v) ∈
        Submodule.span F (braidRelators A T J α ∪ capCupRelators A T J α) := by
  have act : ∀ {c : (Fin m → ℕ) × (Fin m → ℕ)}
      {E : Diagram (fun _ : Unit => cable T c) (cable T c)}
      {f : ∀ d, Module.End F (A.space (cable T c) d)}, ActsBy A E f → ∀ d v,
      A.totalMap E (DirectSum.of (fun d => A.space (cable T c) d) d v) =
        DirectSum.of (fun d => A.space (cable T c) d) d (f d v) :=
    fun hf d v => (A.totalMap_of _ d v).trans (hf d v)
  induction hf using IsStrandPermutation.InTheory.induction with
  | braid b E f hE hf =>
    intro hc d v
    rename_i c
    rw [← inclusion_of hc d (f d v), ← act hf]
    exact Submodule.span_mono Set.subset_union_left (inclusion_sub_totalMap_mem (hfac c) hc hE d v)
  | exchange i E f hE hf =>
    intro hc d v
    rename_i c
    have hi : i ∉ J := fun hi => by simpa [addPair] using (hc.1 i hi).2
    have hc' : cableColimit.HasClass J α c := ⟨fun j hj => by
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      simpa [addPair, Pi.single_eq_of_ne hji] using hc.1 j hj, fun j hj => by
      have := hc.2 j hj
      simp only [addPair, Pi.add_apply, Nat.cast_add] at this
      omega⟩
    have e : cableColimit.of A T ⟨addPair c i, hc⟩ d v -
        cableColimit.of A T ⟨addPair c i, hc⟩ d ((1 - f) d v) =
          cableColimit.of A T ⟨addPair c i, hc⟩ d (f d v) := by
      refine (map_sub _ _ _).symm.trans (congrArg _ ?_)
      show v - (v - f d v) = _
      rw [sub_sub_cancel]
    rw [e, ← inclusion_of, ← act hf]
    exact Submodule.subset_span
      (.inr ⟨⟨c, hc'⟩, i, hi, E, d, v, hE, inclusion_totalMap hc E d v⟩)
  | mul hσ hτ ih ih' =>
    intro hc d v
    rename_i c σ τ f g
    rw [← sub_add_sub_cancel _ (cableColimit.of A T ⟨c, hc⟩ d (g d v))]
    exact add_mem (ih' hc d v) (ih hc d _)

/-- **Full symmetrisation.**  The relations of the braids of equally directed parallels and of the
cobordisms `⌣ ∘ ⌢` are those of all permutations of the parallels of the components. -/
theorem span_braid_union_capCup [CharZero F] (hA : A.IsKhRTwo) :
    Submodule.span F (braidRelators A T J α ∪ capCupRelators A T J α) =
      Submodule.span F (permutationRelators A T J α) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro r (⟨k, b, E, d, v, -, hE, rfl⟩ | ⟨k, i, hi, E, d, v, hE, rfl⟩)
    · obtain ⟨f, hf⟩ := exists_actsBy A E fun d => hE.isBraidDiagram.degree_eq b.isBraidPath 2 d
      refine Submodule.subset_span ⟨k, _, f, d, v, .braid hE hf, ?_⟩
      have h := inclusion_totalMap k.2 E d v
      rw [A.totalMap_of, hf, inclusion_of] at h
      exact congrArg (_ - ·) h.symm
    · obtain ⟨f, hf⟩ := exists_actsBy A E fun d => hE.degree_eq 2 d
      refine Submodule.subset_span
        ⟨⟨_, hasClass_addPair k hi⟩, _, 1 - f, d, v, .exchange hE hf, ?_⟩
      have h := inclusion_totalMap (hasClass_addPair k hi) E d v
      rw [A.totalMap_of, hf, inclusion_of] at h
      refine h.symm.trans (Eq.trans (congrArg _ ?_) (map_sub _ _ _))
      show f d v = v - (v - f d v)
      rw [sub_sub_cancel]
  · rw [Submodule.span_le]
    rintro r ⟨k, σ, f, d, v, hf, rfl⟩
    exact of_sub_of_mem (hA.factorsThroughSymmetricGroups T) hf k.2 d v

end cableColimit

/-- **The colimit of the cables with annuli that act on one cable.**  For the `gl₂` homology the
colimit is the quotient of the sum of the cables by three relations, class by class: the braids of
equally directed parallels act trivially, the action of the annuli `⌣ ∘ ⌢` is killed, and a class is
identified with its images under the dotted annuli. -/
theorem exists_cableColimit_equiv_action {m : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {F : Type} [Field F]
    [CharZero F] (K : {A : Theory.{0} F 2 // FoamCat.IsFoamKhRAlgebra A}) (T : Knot.Tube L)
    (J : Finset (Fin m)) (α : Fin m → ℤ) :
    ∃ e : (⨁ p, cableColimit K T J α p) ≃ₗ[F] cableColimit.Sum K.1 T J α ⧸ Submodule.span F
        (cableColimit.braidRelators K.1 T J α ∪ cableColimit.capCupRelators K.1 T J α ∪
          cableColimit.dotRelators K.1 T J α),
      ∀ k d v p (y : cableColimit.part K.1 T J α p),
        y.1 = Submodule.Quotient.mk (cableColimit.of K.1 T k d v) →
        e (DirectSum.of (fun p => cableColimit K T J α p) p y) =
          Submodule.Quotient.mk (cableColimit.of K.1 T k d v) := by
  let S := cableColimit.part K.1 T J α
  have hK := GlTwo.isKhRTwo_of_isFoamKhRAlgebra K.2
  let r := Submodule.quotEquivOfEq _ _
    (cableColimit.span_relators_eq (T := T) (J := J) (α := α) hK)
  refine ⟨(LinearEquiv.ofBijective (DirectSum.coeLinearMap S) (isInternal_part K.1 T J α)).trans r,
    fun k d v p y hy => ?_⟩
  exact (congrArg r ((DirectSum.coeLinearMap_of S p y).trans hy)).trans
    (Submodule.quotEquivOfEq_mk _ _ _ _)

end FurtherNotions

end
