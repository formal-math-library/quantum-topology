import Canon.CobordismProgram.CobordismCategory.Proofs.Delooping.Joined
import Canon.CobordismProgram.CobordismCategory.Proofs.Delooping.Levels
import Canon.CobordismProgram.Submanifolds.Proofs.Confined

/-!
# Classes of families bounded in one height

Fix a coordinate `i` of `ℝ^N` and call it the height.  Among the families confined from `i + 1`
on there are those bounded below in height over bounded first `i` coordinates, and those whose
members are joined to the empty member; among those confined from `i` on, those below a height
and those in a slab.  A family confined from `i + 1` on is confined from `i` on exactly when it is
bounded above and below in height over bounded first coordinates.

## Main definitions

* `CobordismProgram.Delooping.IsBoundedBelow`, `IsBoundedAbove`: bounds over windows.
* `CobordismProgram.Delooping.lowerClass`: confined from `i + 1` on and bounded below.
* `CobordismProgram.Delooping.nullClass`: confined from `i + 1` on, joined to the empty member.
* `CobordismProgram.Delooping.belowClass`, `slotClass`: confined from `i` on, below a height or
  between two heights.
* `CobordismProgram.Delooping.WindowEmpty`: some height has no point over the unit ball.

## Main results

* `CobordismProgram.Delooping.isConfined_of_bounded`: the criterion for confinement from `i` on.
-/

open Set Filter CobordismProgram.Submanifolds
open scoped Topology unitInterval

noncomputable section

namespace CobordismProgram.Delooping

variable {N : ℕ} {D : FieldKind (EuclideanSpace ℝ (Fin N))} (i : Fin N)
  {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q]

/-- The height: the coordinate `i`. -/
abbrev height : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ := EuclideanSpace.proj i

/-- The first `i` coordinates. -/
def horizontal : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin (i : ℕ)) :=
  ((EuclideanSpace.equiv (Fin (i : ℕ)) ℝ).symm : (Fin (i : ℕ) → ℝ) →L[ℝ] _).comp
    (ContinuousLinearMap.pi fun j => EuclideanSpace.proj (Fin.castLE i.2.le j))

/-- The horizontal part keeps the first coordinates. -/
theorem horizontal_apply (e : EuclideanSpace ℝ (Fin N)) (j : Fin (i : ℕ)) :
    horizontal i e j = e (Fin.castLE i.2.le j) :=
  rfl

/-- Over bounded first `i` coordinates the height is bounded below, locally uniformly in the
parameter. -/
def IsBoundedBelow (v : P → Member D) : Prop :=
  ∀ (s₀ : P) (R : ℝ), ∃ c : ℝ, ∀ᶠ s in 𝓝 s₀, ∀ e ∈ carrier (v s),
    InWindow (i : ℕ) R e → c ≤ e i

/-- Over bounded first `i` coordinates the height is bounded above, locally uniformly in the
parameter. -/
def IsBoundedAbove (v : P → Member D) : Prop :=
  ∀ (s₀ : P) (R : ℝ), ∃ c : ℝ, ∀ᶠ s in 𝓝 s₀, ∀ e ∈ carrier (v s),
    InWindow (i : ℕ) R e → e i ≤ c

variable {i}

/-- Boundedness below pulls back along maps of parameters. -/
theorem IsBoundedBelow.comp {v : P → Member D} (hv : IsBoundedBelow i v) (φ : C(Q, P)) :
    IsBoundedBelow i (v ∘ φ) := fun s₀ R => by
  obtain ⟨c, hc⟩ := hv (φ s₀) R
  exact ⟨c, φ.continuous.continuousAt.eventually hc⟩

/-- Boundedness below may be checked on a finite closed cover of the parameters. -/
theorem IsBoundedBelow.of_closedCover {ι : Type*} [Finite ι] {v : P → Member D} (C : ι → Set P)
    (hC : ∀ j, IsClosed (C j)) (hcov : ∀ s, ∃ j, s ∈ C j)
    (hv : ∀ j, IsBoundedBelow i fun s : C j => v s) : IsBoundedBelow i v := by
  classical
  intro s₀ R
  cases nonempty_fintype ι
  choose c hc using fun (j : ι) (h : s₀ ∈ C j) => hv j ⟨s₀, h⟩ R
  let B : ι → ℝ := fun j => if h : s₀ ∈ C j then |c j h| else 0
  have hB : ∀ j, 0 ≤ B j := fun j => by by_cases h : s₀ ∈ C j <;> simp [B, h]
  refine ⟨-∑ j, B j, ?_⟩
  have h₁ : ∀ j, ∀ᶠ s in 𝓝 s₀, s ∈ C j → ∀ e ∈ carrier (v s),
      InWindow (i : ℕ) R e → -B j ≤ e i := fun j => by
    by_cases h : s₀ ∈ C j
    · have h₂ := hc j h
      rw [nhds_subtype_eq_comap, eventually_comap] at h₂
      filter_upwards [h₂] with s hs hsC e he hR
      simpa [B, h] using (neg_abs_le (c j h)).trans (hs ⟨s, hsC⟩ rfl e he hR)
    · filter_upwards [(hC j).isOpen_compl.mem_nhds h] with s hs hsC
      exact absurd hsC hs
  filter_upwards [eventually_all.2 h₁] with s hs e he hR
  obtain ⟨j, hj⟩ := hcov s
  exact (neg_le_neg (Finset.single_le_sum (fun j _ => hB j) (Finset.mem_univ j))).trans
    (hs j hj e he hR)

/-- A family confined from `i + 1` on and bounded in height on both sides is confined from `i`
on. -/
theorem isConfined_of_bounded {v : P → Member D} (hv : IsConfined ((i : ℕ) + 1) v)
    (hl : IsBoundedBelow i v) (hu : IsBoundedAbove i v) : IsConfined (i : ℕ) v := fun s₀ R => by
  obtain ⟨a, ha⟩ := hl s₀ R
  obtain ⟨b, hb⟩ := hu s₀ R
  obtain ⟨C, hC⟩ := hv s₀ (max R (max |a| |b|))
  refine ⟨max C (max |a| |b|), ?_⟩
  filter_upwards [ha, hb, hC] with s hsa hsb hs e he hR j hj
  have hi : |e i| ≤ max |a| |b| := abs_le.2
    ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le a).trans (hsa e he hR)),
      ((hsb e he hR).trans (le_abs_self b)).trans (le_max_right _ _)⟩
  have hw : InWindow ((i : ℕ) + 1) (max R (max |a| |b|)) e := fun l hl => by
    rcases (Nat.lt_succ_iff.1 hl).lt_or_eq with h | h
    · exact (hR l h).trans (le_max_left _ _)
    · exact (Fin.ext h : l = i) ▸ hi.trans (le_max_right _ _)
  rcases hj.lt_or_eq with h | h
  · exact (hs e he hw j h).trans (le_max_left _ _)
  · exact (Fin.ext h.symm : j = i) ▸ hi.trans (le_max_right _ _)

/-- A family inside a confined one is confined. -/
theorem _root_.CobordismProgram.Submanifolds.IsConfined.of_carrier_subset {k : ℕ}
    {v w : P → Member D} (hv : IsConfined k v)
    (h : ∀ s, carrier (w s) ⊆ carrier (v s)) : IsConfined k w := fun s₀ R => by
  obtain ⟨C, hC⟩ := hv s₀ R
  exact ⟨C, hC.mono fun s hs e he => hs e (h s he)⟩

/-- A family confined from the height on is bounded below. -/
theorem _root_.CobordismProgram.Submanifolds.IsConfined.isBoundedBelow {v : P → Member D}
    (hv : IsConfined (i : ℕ) v) :
    IsBoundedBelow i v := fun s₀ R => by
  obtain ⟨C, hC⟩ := hv s₀ R
  exact ⟨-C, hC.mono fun s hs e he hR => (abs_le.1 (hs e he hR i le_rfl)).1⟩

variable (D) (d : ℕ) (i)

/-- The families confined from `i + 1` on and bounded below in height. -/
def lowerClass : FamilyClass (Member D) where
  IsMember v := (confinedClass D d ((i : ℕ) + 1)).IsMember v ∧ IsBoundedBelow i v
  comp hv φ := ⟨FamilyClass.comp _ hv.1 φ, hv.2.comp φ⟩
  glue C hC hcov hv := ⟨FamilyClass.glue _ C hC hcov fun j => (hv j).1,
    IsBoundedBelow.of_closedCover C hC hcov fun j => (hv j).2⟩

/-- The member is joined to the empty member by a path of confined members. -/
def IsNull (k : ℕ) (μ : Member D) : Prop :=
  IsJoined (confinedClass D d k) μ (emptyMember D)

/-- The families confined from `i + 1` on all of whose members are joined to the empty one. -/
def nullClass : FamilyClass (Member D) :=
  (confinedClass D d ((i : ℕ) + 1)).sub (IsNull D d ((i : ℕ) + 1))

/-- The families confined from `i` on lying below the height `a`. -/
def belowClass (a : ℝ) : FamilyClass (Member D) :=
  (confinedClass D d (i : ℕ)).sub fun μ => ∀ e ∈ carrier μ, e i < a

/-- The families confined from `i` on lying strictly between the heights `a` and `b`. -/
def slotClass (a b : ℝ) : FamilyClass (Member D) :=
  (confinedClass D d (i : ℕ)).sub fun μ => ∀ e ∈ carrier μ, a < e i ∧ e i < b

/-- The member has no point at height `a` over the closed unit ball of the first coordinates. -/
def WindowEmptyAt (a : ℝ) (μ : Member D) : Prop :=
  ∀ e ∈ carrier μ, ‖horizontal i e‖ ≤ 1 → e i ≠ a

/-- Some height has no point over the closed unit ball of the first coordinates. -/
def WindowEmpty (μ : Member D) : Prop := ∃ a, WindowEmptyAt D i a μ

/-- The families of members joined to the empty one each of which has a height without points
over the unit ball. -/
def windowClass : FamilyClass (Member D) := (nullClass D i d).sub (WindowEmpty D i)

end CobordismProgram.Delooping
