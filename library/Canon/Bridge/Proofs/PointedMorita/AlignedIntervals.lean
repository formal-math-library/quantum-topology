import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.OpenCoverNerve
import Mathlib.Analysis.Convex.Contractible

/-!
# Aligned systems of intervals around the points of a convex set

Let `X` be a convex set of families of real numbers `x r`, each with a direction.  A family of open
intervals is aligned if any two intervals of one direction are equal or disjoint.  Around every
point of `X` there are small aligned intervals, and two aligned families around one point meet in an
aligned family.  So the aligned families that hold a point of `X`, ordered by inclusion, model the
convex set `X`, and their nerve is weakly contractible.

## Main definitions and results

* `FactorizationHomology.AlignedIntervals`: the ordered set of aligned families around points of
  `X`.
* `FactorizationHomology.AlignedIntervals.isContractible_nerve`
-/

open CategoryTheory Simplicial Filter Topology Set

namespace FactorizationHomology

variable {R D : Type}

/-- A family of open intervals, one for each index `r`, between the bounds `a r` and `b r`, such
that any two intervals of one direction are equal or disjoint and some point of `X` lies in them. -/
structure AlignedIntervals (dir : R → D) (a b : R → ℝ) (X : Set (R → ℝ)) : Type where
  /-- The lower ends. -/
  lo : R → ℝ
  /-- The upper ends. -/
  hi : R → ℝ
  le_lo : ∀ r, a r ≤ lo r
  hi_le : ∀ r, hi r ≤ b r
  aligned : ∀ r s, dir r = dir s → lo r = lo s ∧ hi r = hi s ∨ hi r ≤ lo s ∨ hi s ≤ lo r
  nonempty : ∃ x ∈ X, ∀ r, x r ∈ Ioo (lo r) (hi r)

namespace AlignedIntervals

variable {dir : R → D} {a b : R → ℝ} {X : Set (R → ℝ)}

/-- The points of `X` in the intervals. -/
def points (u : AlignedIntervals dir a b X) : Set (R → ℝ) :=
  X ∩ univ.pi fun r => Ioo (u.lo r) (u.hi r)

/-- The points in the intervals, as a set of points of `X`. -/
def region (u : AlignedIntervals dir a b X) : Set (TopCat.of X) :=
  (↑) ⁻¹' univ.pi fun r => Ioo (u.lo r) (u.hi r)

instance : PartialOrder (AlignedIntervals dir a b X) where
  le u v := ∀ r, v.lo r ≤ u.lo r ∧ u.hi r ≤ v.hi r
  le_refl _ _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h h' r := ⟨(h' r).1.trans (h r).1, (h r).2.trans (h' r).2⟩
  le_antisymm u v h h' := by
    have hlo : u.lo = v.lo := funext fun r => le_antisymm (h' r).1 (h r).1
    have hhi : u.hi = v.hi := funext fun r => le_antisymm (h r).2 (h' r).2
    cases u; cases v; cases hlo; cases hhi; rfl

theorem monotone_region : Monotone (region : AlignedIntervals dir a b X → _) :=
  fun _ _ h _ hx r _ => ⟨(h r).1.trans_lt (hx r trivial).1, (hx r trivial).2.trans_le (h r).2⟩

theorem isOpen_region [Finite R] (u : AlignedIntervals dir a b X) : IsOpen u.region :=
  (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo).preimage continuous_subtype_val

theorem contractibleSpace_region (hX : Convex ℝ X) (u : AlignedIntervals dir a b X) :
    ContractibleSpace u.region := by
  have hc : Convex ℝ u.points := hX.inter (convex_pi fun _ _ => convex_Ioo _ _)
  have := hc.contractibleSpace (u.nonempty.imp fun x hx => ⟨hx.1, fun r _ => hx.2 r⟩)
  exact ({ toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
           invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
           left_inv := fun _ => rfl
           right_inv := fun _ => rfl
           continuous_toFun := by fun_prop
           continuous_invFun := by fun_prop } : u.region ≃ₜ u.points).contractibleSpace

/-- Two aligned families around one point meet in an aligned family. -/
theorem exists_isGLB (u v : AlignedIntervals dir a b X) (h : (u.region ∩ v.region).Nonempty) :
    ∃ w, IsGLB {u, v} w ∧ u.region ∩ v.region ⊆ w.region := by
  obtain ⟨x, hx, hx'⟩ := h
  let w : AlignedIntervals dir a b X :=
    { lo := fun r => max (u.lo r) (v.lo r)
      hi := fun r => min (u.hi r) (v.hi r)
      le_lo := fun r => (u.le_lo r).trans (le_max_left _ _)
      hi_le := fun r => (min_le_left _ _).trans (u.hi_le r)
      aligned := fun r s hrs => by
        rcases u.aligned r s hrs with ⟨h₁, h₂⟩ | h₁ | h₁
        · rcases v.aligned r s hrs with ⟨h₃, h₄⟩ | h₃ | h₃
          · exact .inl ⟨by rw [h₁, h₃], by rw [h₂, h₄]⟩
          · exact .inr (.inl ((min_le_right _ _).trans (h₃.trans (le_max_right _ _))))
          · exact .inr (.inr ((min_le_right _ _).trans (h₃.trans (le_max_right _ _))))
        · exact .inr (.inl ((min_le_left _ _).trans (h₁.trans (le_max_left _ _))))
        · exact .inr (.inr ((min_le_left _ _).trans (h₁.trans (le_max_left _ _))))
      nonempty := ⟨x.1, x.2, fun r => ⟨max_lt (hx r trivial).1 (hx' r trivial).1,
        lt_min (hx r trivial).2 (hx' r trivial).2⟩⟩ }
  refine ⟨w, ⟨?_, fun c hc r => ⟨max_le (hc (mem_insert _ _) r).1
    (hc (mem_insert_of_mem _ rfl) r).1, le_min (hc (mem_insert _ _) r).2
    (hc (mem_insert_of_mem _ rfl) r).2⟩⟩, fun z hz r _ =>
      ⟨max_lt (hz.1 r trivial).1 (hz.2 r trivial).1, lt_min (hz.1 r trivial).2 (hz.2 r trivial).2⟩⟩
  rintro c (rfl | rfl) r
  · exact ⟨le_max_left _ _, min_le_left _ _⟩
  · exact ⟨le_max_right _ _, min_le_right _ _⟩

/-- Every point of `X` lies in small aligned intervals. -/
theorem exists_mem [Finite R] (hX : ∀ x ∈ X, ∀ r, x r ∈ Ioo (a r) (b r)) (x : TopCat.of X) :
    ∃ u : AlignedIntervals dir a b X, x ∈ u.region := by
  have hsmall : ∀ {c d : ℝ}, c < d → ∀ᶠ ε in 𝓝[>] (0 : ℝ), c + ε ≤ d - ε := fun {c d} hcd =>
    ((Continuous.tendsto' (f := fun ε : ℝ => c + ε - (d - ε)) (by fun_prop) 0 (c - d)
      (by simp)).eventually_le_const (sub_neg.2 hcd)).filter_mono nhdsWithin_le_nhds |>.mono
        fun ε hε => sub_nonpos.1 hε
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∀ r, a r + ε ≤ x.1 r - ε ∧ x.1 r + ε ≤ b r - ε) ∧
      ∀ r s, x.1 r < x.1 s → x.1 r + ε ≤ x.1 s - ε :=
    (eventually_all.2 fun r => (hsmall (hX _ x.2 r).1).and (hsmall (hX _ x.2 r).2)).and
      (eventually_all.2 fun r => eventually_all.2 fun s => by
        by_cases h : x.1 r < x.1 s
        · exact (hsmall h).mono fun _ hε _ => hε
        · exact .of_forall fun _ h' => absurd h' h)
  obtain ⟨ε, hε, hin, hgap⟩ := (eventually_mem_nhdsWithin.and hev).exists
  have hε : 0 < ε := hε
  have hmem : ∀ r, x.1 r ∈ Ioo (x.1 r - ε) (x.1 r + ε) := fun r =>
    ⟨sub_lt_self _ hε, lt_add_of_pos_right _ hε⟩
  refine ⟨{ lo := fun r => x.1 r - ε
            hi := fun r => x.1 r + ε
            le_lo := fun r => by linarith [(hin r).1]
            hi_le := fun r => by linarith [(hin r).2]
            aligned := fun r s _ => ?_
            nonempty := ⟨x.1, x.2, hmem⟩ }, fun r _ => hmem r⟩
  rcases lt_trichotomy (x.1 r) (x.1 s) with h | h | h
  · exact .inr (.inl (hgap _ _ h))
  · exact .inl ⟨by rw [h], by rw [h]⟩
  · exact .inr (.inr (hgap _ _ h))

/-- **The aligned families of intervals around the points of a convex set have a weakly contractible
nerve.** -/
theorem isContractible_nerve [Finite R] (hX : Convex ℝ X) (hne : X.Nonempty)
    (hab : ∀ x ∈ X, ∀ r, x r ∈ Ioo (a r) (b r)) :
    Canon.IsContractibleSSet (nerve (AlignedIntervals dir a b X)) := by
  have := contractibleSpace_region (dir := dir) (a := a) (b := b) hX
  have := hX.contractibleSpace hne
  have : ContractibleSpace (univ : Set (TopCat.of X)) :=
    (Homeomorph.Set.univ (TopCat.of X)).contractibleSpace
  have e : Canon.singularIn (univ : Set (TopCat.of X)) = ⊤ := top_unique fun _ _ _ _ => trivial
  have : IsIso (Canon.singularIn (univ : Set (TopCat.of X))).ι := by
    rw [e]
    infer_instance
  have hS : Canon.IsContractibleSSet (TopCat.toSSet.obj (TopCat.of X)) :=
    .of_isWeakEquivalence _ (.of_isIso (Canon.singularIn univ).ι) Canon.singularIn.isContractible
  have h := (Canon.singularIn.isWeakEquivalence_snd (region (dir := dir) (a := a) (b := b) (X := X))
    isOpen_region (exists_mem hab) exists_isGLB).comp hS
  rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (SSet.stdSimplex.isTerminalObj₀.from _)] at h
  exact .of_isWeakEquivalence _ (Canon.singularIn.isWeakEquivalence_fst _ monotone_region) h

end AlignedIntervals

end FactorizationHomology
