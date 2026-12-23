/-
The limit term of the spectral sequence of a filtered complex.
-/
import Canon.Lemmas.Checks.ExactCouplePages
import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.Data.Finsupp.Indicator
import Mathlib.Tactic.Ring

/-!
# The limit term of the spectral sequence of a filtered complex

The limit term of an exact couple is `k⁻¹(⋂ Im i^r) / j(⋃ Ker i^r)`.  For every filtered complex it
is `FilteredComplex.pageInfty`, which is formed from the elements that are, up to the next step of
the filtration, cycles up to every filtration.  The quotient that is formed from the elements which
are themselves cycles up to every filtration agrees with it for a filtration that reaches zero, and
can differ otherwise: a class can have representatives that are cycles up to every given filtration,
and none that serves for all of them.

The graded pieces of the homology, `FilteredComplex.grHomology`, are the quotients of the images of
the homology of the steps.

## Main statements

* `Checks.ExactCouple.exists_pageInfty_equiv`: the two limit terms agree.
* `Checks.ExactCouple.subsingleton_and_nontrivial_pageInfty`: an example where the quotient of the
  cycles up to every filtration is zero and the limit term is not.
* `Checks.ExactCouple.exists_grHomology_equiv`: the graded pieces of the homology.
* `Checks.ExactCouple.converges_iff_exists_limitTerm_equiv`: the spectral sequence converges exactly
  if the limit terms are the graded pieces of the homology.
-/

noncomputable section

namespace Checks.ExactCouple

open FilteredComplex

variable {R : Type*} [Ring R] {A B C D : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B]
  [Module R B] [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]

section Limit

variable (dIn : A →ₗ[R] B) (dOut : B →ₗ[R] C) (dNext : C →ₗ[R] D) (FA : ℤ → Submodule R A)
  (FB : ℤ → Submodule R B) (FC : ℤ → Submodule R C) (hA : Antitone FA) (hB : Antitone FB)
  (hC : Antitone FC) (hIn : dOut ∘ₗ dIn = 0) (hOut : dNext ∘ₗ dOut = 0)

/-- The submodule `k⁻¹(⋂ Im i^r)` of the homology of the quotient. -/
def limitCycles (p : ℤ) : Submodule R (GradedHomology dIn dOut FA FB FC p) :=
  (⨅ r : ℕ, LinearMap.range
    (toStep dOut dNext FB FC hB hC (p := p + 1 + r) (q := p + 1) (by omega))).comap
      (connecting dIn dOut FA FB FC dNext hIn hOut p)

/-- The submodule `j(⋃ Ker i^r)` of the homology of the quotient. -/
def limitBoundaries (p : ℤ) : Submodule R (GradedHomology dIn dOut FA FB FC p) :=
  (⨆ r : ℕ, LinearMap.ker (toStep dIn dOut FA FB hA hB (p := p) (q := p - r) (by omega))).map
    (toGraded dIn dOut FA FB FC p)

/-- The limit term `k⁻¹(⋂ Im i^r) / j(⋃ Ker i^r)` of the exact couple. -/
abbrev LimitTerm (p : ℤ) : Type _ :=
  ↥(limitCycles dIn dOut dNext FA FB FC hB hC hIn hOut p) ⧸
    (limitBoundaries dIn dOut FA FB FC hA hB p).submoduleOf
      (limitCycles dIn dOut dNext FA FB FC hB hC hIn hOut p)

variable {dIn dOut dNext FA FB FC}

/-- The steps of the union `⋃ Ker i^r` increase. -/
theorem mem_iSup_ker_toStep {p : ℤ} (x : StepHomology dIn dOut FA FB p) :
    (x ∈ ⨆ r : ℕ, LinearMap.ker
      (toStep dIn dOut FA FB hA hB (p := p) (q := p - r) (by omega))) ↔
      ∃ r : ℕ, toStep dIn dOut FA FB hA hB (p := p) (q := p - r) (by omega) x = 0 := by
  refine Submodule.mem_iSup_of_directed _ (Monotone.directed_le fun r s hrs y hy => ?_)
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [LinearMap.mem_ker, toStep_mk, mk_eq_zero] at hy ⊢
  exact Submodule.map_mono (hA (by omega)) hy

/-- An element is a cycle up to every filtration exactly if it lies in the step `p` and its boundary
lies in that step and in all later ones. -/
theorem mem_iInf_cycles {p : ℤ} {x : B} :
    (x ∈ ⨅ r : ℕ, cycles dOut FB FC r p) ↔ x ∈ FB p ∧ ∀ r : ℕ, dOut x ∈ FC (p + r) := by
  rw [Submodule.mem_iInf]
  exact ⟨fun h => ⟨(h 0).1, fun r => (h r).2⟩, fun h r => Submodule.mem_inf.2 ⟨h.1, h.2 r⟩⟩

/-- An element that is, up to the next step, a cycle up to every filtration is a cycle modulo the
next step. -/
theorem mem_graded_of_mem_iInf (hB : Antitone FB) (hout : ∀ q, ∀ b ∈ FB q, dOut b ∈ FC q) {p : ℤ}
    {x : B} (hx : x ∈ ⨅ r : ℕ, (cycles dOut FB FC r p ⊔ FB (p + 1))) :
    x ∈ FB p ⊓ (FC (p + 1)).comap dOut := by
  obtain ⟨z, hz, u, hu, rfl⟩ := Submodule.mem_sup.1 ((Submodule.mem_iInf _).1 hx 1)
  refine Submodule.mem_inf.2 ⟨add_mem hz.1 (hB (by omega) hu), ?_⟩
  rw [Submodule.mem_comap, map_add]
  exact add_mem (by simpa using hz.2) (hout _ u hu)

/-- The boundaries in the step `p` of elements of any step. -/
theorem mem_iSup_map_cycles (hA : Antitone FA) {p : ℤ} {x : B} :
    (x ∈ ⨆ r : ℕ, (cycles dIn FA FB (r - 1) (p - r + 1)).map dIn) ↔
      ∃ r : ℕ, ∃ a ∈ FA (p - r + 1), dIn a ∈ FB p ∧ dIn a = x := by
  have key (r : ℕ) (y : B) : y ∈ (cycles dIn FA FB (r - 1) (p - r + 1)).map dIn ↔
      ∃ a ∈ FA (p - r + 1), dIn a ∈ FB p ∧ dIn a = y := by
    constructor
    · rintro ⟨a, ha, e⟩
      refine ⟨a, ha.1, ?_, e⟩
      have := ha.2
      rwa [SetLike.mem_coe, Submodule.mem_comap, show p - r + 1 + (r - 1 : ℤ) = p by ring] at this
    · rintro ⟨a, ha, ha', e⟩
      refine ⟨a, Submodule.mem_inf.2 ⟨ha, ?_⟩, e⟩
      rwa [Submodule.mem_comap, show p - r + 1 + (r - 1 : ℤ) = p by ring]
  rw [Submodule.mem_iSup_of_directed _ (Monotone.directed_le fun r s hrs y hy => ?_)]
  · exact exists_congr fun r => key r x
  · obtain ⟨a, ha, h⟩ := (key r y).1 hy
    exact (key s y).2 ⟨a, hA (by omega) ha, h⟩

/-- The class of an element that is, up to the next step, a cycle up to every filtration is a limit
cycle. -/
theorem mk_mem_limitCycles (hout : ∀ q, ∀ b ∈ FB q, dOut b ∈ FC q) {p : ℤ}
    (x : ↥(⨅ r : ℕ, (cycles dOut FB FC r p ⊔ FB (p + 1)))) :
    (Submodule.Quotient.mk ⟨x, mem_graded_of_mem_iInf hB hout x.2⟩ :
      GradedHomology dIn dOut FA FB FC p) ∈
        limitCycles dIn dOut dNext FA FB FC hB hC hIn hOut p := by
  refine (Submodule.mem_iInf _).2 fun r => ?_
  obtain ⟨z, hz, u, hu, e⟩ := Submodule.mem_sup.1 ((Submodule.mem_iInf _).1 x.2 (r + 1))
  refine ⟨Submodule.Quotient.mk ⟨dOut z, Submodule.mem_inf.2 ⟨?_, LinearMap.congr_fun hOut z⟩⟩, ?_⟩
  · have := hz.2
    rwa [SetLike.mem_coe, Submodule.mem_comap, Nat.cast_succ, add_comm (r : ℤ), ← add_assoc] at this
  · rw [toStep_mk, connecting_mk hIn hOut _
      (apply_mem_step hOut (mem_graded_of_mem_iInf hB hout x.2)), mk_eq_mk]
    refine ⟨-u, neg_mem hu, ?_⟩
    show dOut (-u) = dOut z - dOut x
    rw [← e, map_add, map_neg, sub_add_cancel_left]

variable (dNext) in
/-- The map to the limit term from the elements that are, up to the next step, cycles up to every
filtration. -/
def cyclesToLimit (hout : ∀ q, ∀ b ∈ FB q, dOut b ∈ FC q) (p : ℤ) :
    ↥(⨅ r : ℕ, (cycles dOut FB FC r p ⊔ FB (p + 1))) →ₗ[R]
      LimitTerm dIn dOut dNext FA FB FC hA hB hC hIn hOut p :=
  Submodule.mkQ _ ∘ₗ
    ((Submodule.mkQ _ ∘ₗ Submodule.inclusion fun _ hx =>
      mem_graded_of_mem_iInf hB hout hx).codRestrict
        (limitCycles dIn dOut dNext FA FB FC hB hC hIn hOut p)
        (mk_mem_limitCycles hB hC hIn hOut hout))

/-- An element goes to zero in the limit term exactly if it is the sum of the boundary of an element
of some step and an element of the next step. -/
theorem ker_cyclesToLimit (hin : ∀ q, ∀ a ∈ FA q, dIn a ∈ FB q)
    (hout : ∀ q, ∀ b ∈ FB q, dOut b ∈ FC q) (p : ℤ) :
    LinearMap.ker (cyclesToLimit (dIn := dIn) (FA := FA) dNext hA hB hC hIn hOut hout p) =
      ((⨆ r : ℕ, (cycles dIn FA FB (r - 1) (p - r + 1)).map dIn) ⊔ FB (p + 1)).submoduleOf
          (⨅ r : ℕ, (cycles dOut FB FC r p ⊔ FB (p + 1))) := by
  ext x
  rw [LinearMap.mem_ker]
  refine (Submodule.Quotient.mk_eq_zero _).trans ?_
  show (Submodule.Quotient.mk ⟨x, mem_graded_of_mem_iInf hB hout x.2⟩ :
      GradedHomology dIn dOut FA FB FC p) ∈ limitBoundaries dIn dOut FA FB FC hA hB p ↔
    (x : B) ∈ (⨆ r : ℕ, (cycles dIn FA FB (r - 1) (p - r + 1)).map dIn) ⊔ FB (p + 1)
  constructor
  · rintro ⟨y, hy, e⟩
    obtain ⟨r, hy⟩ := (mem_iSup_ker_toStep hA hB y).1 hy
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [toStep_mk, mk_eq_zero] at hy
    rw [toGraded_mk _ (mem_graded_of_mem_step y.2), mk_eq_mk] at e
    obtain ⟨a, ha, hay : dIn a = y⟩ := hy
    obtain ⟨u, hu, _, ⟨b, hb, rfl⟩, hub : u + dIn b = y - x⟩ := Submodule.mem_sup.1 e
    have hx : (x : B) = dIn (a - b) + -u := by
      rw [map_sub, hay, ← sub_sub_self (y : B) x, ← hub]
      abel
    rw [hx]
    refine add_mem (Submodule.mem_sup_left ((mem_iSup_map_cycles hA).2
      ⟨r + 1, a - b, ?_, ?_, rfl⟩)) (Submodule.mem_sup_right (neg_mem hu))
    · rw [show p - ((r + 1 : ℕ) : ℤ) + 1 = p - r by push_cast; ring]
      exact sub_mem ha (hA (by omega) hb)
    · rw [map_sub, hay]
      exact sub_mem y.2.1 (hin p b hb)
  · intro hx
    obtain ⟨v, hv, u, hu, e⟩ := Submodule.mem_sup.1 hx
    obtain ⟨r, a, ha, hap, rfl⟩ := (mem_iSup_map_cycles hA).1 hv
    have ha' : dIn a ∈ FB p ⊓ LinearMap.ker dOut :=
      Submodule.mem_inf.2 ⟨hap, LinearMap.congr_fun hIn a⟩
    refine ⟨Submodule.Quotient.mk ⟨dIn a, ha'⟩, (mem_iSup_ker_toStep hA hB _).2 ⟨r, ?_⟩, ?_⟩
    · rw [toStep_mk, mk_eq_zero]
      exact ⟨a, hA (by omega) ha, rfl⟩
    · rw [toGraded_mk _ (mem_graded_of_mem_step ha'), mk_eq_mk]
      refine Submodule.mem_sup_left ?_
      show dIn a - (x : B) ∈ FB (p + 1)
      rw [← e, sub_add_cancel_left]
      exact neg_mem hu

/-- Every class of the limit term has a representative which is, up to the next step, a cycle up to
every filtration. -/
theorem cyclesToLimit_surjective (hout : ∀ q, ∀ b ∈ FB q, dOut b ∈ FC q) (p : ℤ) :
    Function.Surjective
      (cyclesToLimit (dIn := dIn) (FA := FA) dNext hA hB hC hIn hOut hout p) := by
  intro x
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  refine ⟨⟨x, (Submodule.mem_iInf _).2 fun r => ?_⟩, rfl⟩
  obtain ⟨y, hy⟩ := (Submodule.mem_iInf _).1 hx r
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [toStep_mk, connecting_mk hIn hOut _ (apply_mem_step hOut x.2), mk_eq_mk] at hy
  obtain ⟨u, hu, e : dOut u = y - dOut x⟩ := hy
  refine Submodule.mem_sup.2 ⟨x + u, Submodule.mem_inf.2 ⟨add_mem x.2.1 (hB (by omega) hu), ?_⟩, -u,
    neg_mem hu, add_neg_cancel_right _ _⟩
  rw [Submodule.mem_comap, map_add, e, add_sub_cancel]
  exact hC (by omega) y.2.1

/-- **The limit term of the exact couple is `FilteredComplex.pageInfty`**, for every filtered
complex. -/
theorem exists_pageInfty_equiv (hin : ∀ q, ∀ a ∈ FA q, dIn a ∈ FB q)
    (hout : ∀ q, ∀ b ∈ FB q, dOut b ∈ FC q) (p : ℤ) :
    ∃ e : pageInfty dIn dOut FA FB FC p ≃ₗ[R]
      LimitTerm dIn dOut dNext FA FB FC hA hB hC hIn hOut p,
        ∀ x : ↥(⨅ r : ℕ, (cycles dOut FB FC r p ⊔ FB (p + 1))), e (Submodule.Quotient.mk x) =
          Submodule.Quotient.mk
            ⟨Submodule.Quotient.mk ⟨x, mem_graded_of_mem_iInf hB hout x.2⟩,
              mk_mem_limitCycles hB hC hIn hOut hout x⟩ :=
  ⟨(Submodule.quotEquivOfEq _ _ (ker_cyclesToLimit hA hB hC hIn hOut hin hout p).symm).trans
    ((cyclesToLimit dNext hA hB hC hIn hOut hout p).quotKerEquivOfSurjective
      (cyclesToLimit_surjective hA hB hC hIn hOut hout p)), fun _ => rfl⟩

end Limit

section Graded

variable (dIn : A →ₗ[R] B) (dOut : B →ₗ[R] C) (FA : ℤ → Submodule R A) (FB : ℤ → Submodule R B)

/-- The map from the homology of the step `p` to the homology of the whole complex at `B`. -/
def toHomology (p : ℤ) : StepHomology dIn dOut FA FB p →ₗ[R]
    (↥(LinearMap.ker dOut) ⧸ (LinearMap.range dIn).submoduleOf (LinearMap.ker dOut)) :=
  subquotientMap LinearMap.id (fun _ hx => hx.2) fun _ _ hx => LinearMap.map_le_range hx

/-- The map from the cycles in the step `p` to the graded piece of the filtration by images. -/
def cyclesToGr (p : ℤ) : ↥(FB p ⊓ LinearMap.ker dOut) →ₗ[R]
    (↥(LinearMap.range (toHomology dIn dOut FA FB p)) ⧸
      (LinearMap.range (toHomology dIn dOut FA FB (p + 1))).submoduleOf
        (LinearMap.range (toHomology dIn dOut FA FB p))) :=
  Submodule.mkQ _ ∘ₗ (toHomology dIn dOut FA FB p).rangeRestrict ∘ₗ Submodule.mkQ _

/-- **The graded piece of the homology is `F^p H / F^(p+1) H`**, where `F^p H` is the image of the
homology of the step `p`. -/
theorem exists_grHomology_equiv (hB : Antitone FB) (p : ℤ) :
    ∃ e : grHomology dIn dOut FB p ≃ₗ[R]
      (↥(LinearMap.range (toHomology dIn dOut FA FB p)) ⧸
        (LinearMap.range (toHomology dIn dOut FA FB (p + 1))).submoduleOf
          (LinearMap.range (toHomology dIn dOut FA FB p))),
      ∀ x : ↥(FB p ⊓ LinearMap.ker dOut), e (Submodule.Quotient.mk x) =
        Submodule.Quotient.mk ⟨toHomology dIn dOut FA FB p (Submodule.Quotient.mk x), _, rfl⟩ := by
  have hs : Function.Surjective (cyclesToGr dIn dOut FA FB p) := by
    rintro x
    obtain ⟨⟨_, y, rfl⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact ⟨y, rfl⟩
  have hk : LinearMap.ker (cyclesToGr dIn dOut FA FB p) =
      ((FB (p + 1) ⊓ LinearMap.ker dOut) ⊔ (FB p ⊓ LinearMap.range dIn)).submoduleOf
        (FB p ⊓ LinearMap.ker dOut) := by
    ext x
    rw [LinearMap.mem_ker]
    refine (mk_eq_zero (M := LinearMap.range (toHomology dIn dOut FA FB p))).trans ?_
    show (Submodule.Quotient.mk ⟨x, x.2.2⟩ : ↥(LinearMap.ker dOut) ⧸ _) ∈
      LinearMap.range (toHomology dIn dOut FA FB (p + 1)) ↔
        (x : B) ∈ (FB (p + 1) ⊓ LinearMap.ker dOut) ⊔ (FB p ⊓ LinearMap.range dIn)
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      obtain ⟨a, ha : dIn a = y - x⟩ := mk_eq_mk.1 hy
      rw [← sub_sub_self (y : B) x, ← ha]
      refine sub_mem (Submodule.mem_sup_left y.2)
        (Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨?_, a, rfl⟩))
      rw [ha]
      exact sub_mem (hB (by omega) y.2.1) x.2.1
    · intro hx
      obtain ⟨u, hu, _, ⟨hv, a, rfl⟩, e⟩ := Submodule.mem_sup.1 hx
      refine ⟨Submodule.Quotient.mk ⟨u, hu⟩, mk_eq_mk.2 ⟨-a, ?_⟩⟩
      show dIn (-a) = u - x
      rw [← e, map_neg, sub_add_cancel_left]
  exact ⟨(Submodule.quotEquivOfEq _ _ hk.symm).trans
    ((cyclesToGr dIn dOut FA FB p).quotKerEquivOfSurjective hs), fun _ => rfl⟩

end Graded

/-- **Convergence**: a filtered complex `Converges` exactly if the limit term of the exact couple is
`F^p H / F^(p+1) H` for every `p`, the classes of a cycle of the step `p` corresponding. -/
theorem converges_iff_exists_limitTerm_equiv {dIn : A →ₗ[R] B} {dOut : B →ₗ[R] C}
    {dNext : C →ₗ[R] D} {FA : ℤ → Submodule R A} {FB : ℤ → Submodule R B} {FC : ℤ → Submodule R C}
    (hA : Antitone FA) (hB : Antitone FB) (hC : Antitone FC) (hIn : dOut ∘ₗ dIn = 0)
    (hOut : dNext ∘ₗ dOut = 0) (hin : ∀ q, FA q ≤ (FB q).comap dIn)
    (hout : ∀ q, FB q ≤ (FC q).comap dOut) :
    Converges dIn dOut FA FB FC ↔ ∀ p : ℤ,
      ∃ e : LimitTerm dIn dOut dNext FA FB FC hA hB hC hIn hOut p ≃ₗ[R]
        (↥(LinearMap.range (toHomology dIn dOut FA FB p)) ⧸
          (LinearMap.range (toHomology dIn dOut FA FB (p + 1))).submoduleOf
            (LinearMap.range (toHomology dIn dOut FA FB p))),
        ∀ x : ↥(FB p ⊓ LinearMap.ker dOut),
          ∃ hx : toGraded dIn dOut FA FB FC p (Submodule.Quotient.mk x) ∈
            limitCycles dIn dOut dNext FA FB FC hB hC hIn hOut p,
          e (Submodule.Quotient.mk ⟨toGraded dIn dOut FA FB FC p (Submodule.Quotient.mk x), hx⟩) =
            Submodule.Quotient.mk
              ⟨toHomology dIn dOut FA FB p (Submodule.Quotient.mk x), _, rfl⟩ := by
  constructor
  · intro h p
    obtain ⟨e₁, h₁⟩ := exists_pageInfty_equiv (dNext := dNext) hA hB hC hIn hOut hin hout p
    obtain ⟨e₂, h₂⟩ := h.2 p
    obtain ⟨e₃, h₃⟩ := exists_grHomology_equiv dIn dOut FA FB hB p
    refine ⟨e₁.symm.trans (e₂.trans e₃), fun x => ?_⟩
    have hx : (x : B) ∈ ⨅ r : ℕ, (cycles dOut FB FC r p ⊔ FB (p + 1)) :=
      (Submodule.mem_iInf _).2 fun r => Submodule.mem_sup_left (Submodule.mem_inf.2 ⟨x.2.1, by
        rw [Submodule.mem_comap, LinearMap.mem_ker.1 x.2.2]
        exact zero_mem _⟩)
    refine ⟨mk_mem_limitCycles hB hC hIn hOut hout ⟨x, hx⟩, ?_⟩
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, ← h₃ x, ← h₂ ⟨x, hx⟩ x rfl]
    exact congrArg (fun z => e₃ (e₂ z)) ((LinearEquiv.symm_apply_eq _).2 (h₁ ⟨x, hx⟩).symm)
  · refine fun h => ⟨⟨hIn, fun p => hA (by omega), fun p => hB (by omega), fun p => hC (by omega),
      hin, hout⟩, fun p => ?_⟩
    obtain ⟨e₁, h₁⟩ := exists_pageInfty_equiv (dNext := dNext) hA hB hC hIn hOut hin hout p
    obtain ⟨e₂, h₂⟩ := h p
    obtain ⟨e₃, h₃⟩ := exists_grHomology_equiv dIn dOut FA FB hB p
    refine ⟨e₁.trans (e₂.trans e₃.symm), ?_⟩
    rintro ⟨x, hx⟩ y (rfl : x = y)
    obtain ⟨_, hy⟩ := h₂ y
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq, h₁, h₃]
    exact hy

section Example

/-- The map with `x ↦ (1, 1, …)` and `b_n ↦ e_n` from the space with the basis `x, b_0, b_1, …` to
the space of all sequences. -/
def tailMap : ℚ × (ℕ →₀ ℚ) →ₗ[ℚ] ℕ → ℚ where
  toFun z n := z.1 + z.2 n
  map_add' z w := funext fun n => add_add_add_comm z.1 w.1 (z.2 n) (w.2 n)
  map_smul' c z := funext fun n => (mul_add c z.1 (z.2 n)).symm

/-- The step `p` consists of the sequences that vanish below `p`. -/
def tailTarget (p : ℤ) : Submodule ℚ (ℕ → ℚ) where
  carrier := {c | ∀ n : ℕ, (n : ℤ) < p → c n = 0}
  add_mem' ha hb n hn := by rw [Pi.add_apply, ha n hn, hb n hn, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' c a ha n hn := by rw [Pi.smul_apply, ha n hn, smul_zero]

/-- The step `p` is spanned by the `b_n` with `n ≥ p`, and by `x` if `p ≤ 0`. -/
def tailSource (p : ℤ) : Submodule ℚ (ℚ × (ℕ →₀ ℚ)) where
  carrier := {z | (0 < p → z.1 = 0) ∧ ∀ n : ℕ, (n : ℤ) < p → z.2 n = 0}
  add_mem' ha hb := ⟨fun h => by rw [Prod.fst_add, ha.1 h, hb.1 h, add_zero], fun n hn => by
    rw [Prod.snd_add, Finsupp.add_apply, ha.2 n hn, hb.2 n hn, add_zero]⟩
  zero_mem' := ⟨fun _ => rfl, fun _ _ => rfl⟩
  smul_mem' c a ha := ⟨fun h => by rw [Prod.smul_fst, ha.1 h, smul_zero], fun n hn => by
    rw [Prod.smul_snd, Finsupp.smul_apply, ha.2 n hn, smul_zero]⟩

/-- The steps of the space of sequences decrease. -/
theorem antitone_tailTarget : Antitone tailTarget := fun _ _ h _ hc n hn => hc n (hn.trans_le h)

/-- The steps of the space with the basis `x, b_0, b_1, …` decrease. -/
theorem antitone_tailSource : Antitone tailSource := fun _ _ h _ hc =>
  ⟨fun h0 => hc.1 (h0.trans_le h), fun n hn => hc.2 n (hn.trans_le h)⟩

/-- The map is injective: a finitely supported sequence is constant only if it vanishes. -/
theorem eq_zero_of_tailMap_eq_zero {z : ℚ × (ℕ →₀ ℚ)} (hz : tailMap z = 0) : z = 0 := by
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset z.2.support
  have h1 : z.1 = 0 := by
    have := congrFun hz n
    rwa [show tailMap z n = z.1 + z.2 n from rfl, Finsupp.notMem_support_iff.1 hn, add_zero] at this
  refine Prod.ext h1 (Finsupp.ext fun m => ?_)
  have := congrFun hz m
  rwa [show tailMap z m = z.1 + z.2 m from rfl, h1, zero_add] at this

/-- **The cycles up to every filtration do not suffice**: in the example the class of `x - b_0` has
for every `r` a representative whose image vanishes below `r`, and no representative with image
zero.  The limit term is not zero, but the quotient of the elements that are cycles up to every
filtration is. -/
theorem subsingleton_and_nontrivial_pageInfty :
    Subsingleton (↥(⨅ r : ℕ, cycles tailMap tailSource tailTarget r 0) ⧸
        ((⨅ r : ℕ, cycles tailMap tailSource tailTarget r (0 + 1)) ⊔ ⨆ r : ℕ,
          (cycles (0 : ℚ →ₗ[ℚ] _) (fun _ => ⊥) tailSource (r - 1) (0 - r + 1)).map
            (0 : ℚ →ₗ[ℚ] _)).submoduleOf (⨅ r : ℕ, cycles tailMap tailSource tailTarget r 0)) ∧
      Nontrivial (pageInfty (0 : ℚ →ₗ[ℚ] _) tailMap (fun _ => ⊥) tailSource tailTarget 0) := by
  constructor
  · refine ⟨fun a b => ?_⟩
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    have key (c : ↥(⨅ r : ℕ, cycles tailMap tailSource tailTarget r 0)) : c = 0 :=
      Subtype.ext (eq_zero_of_tailMap_eq_zero (funext fun n =>
        (mem_iInf_cycles.1 c.2).2 (n + 1) n (by push_cast; omega)))
    rw [key a, key b]
  · let z : ℚ × (ℕ →₀ ℚ) := (1, -Finsupp.single 0 1)
    have hz : z ∈ ⨅ r : ℕ, (cycles tailMap tailSource tailTarget r 0 ⊔ tailSource (0 + 1)) := by
      refine (Submodule.mem_iInf _).2 fun r => ?_
      let u : ℚ × (ℕ →₀ ℚ) := (0, -Finsupp.indicator (Finset.Ico 1 r) fun _ _ => 1)
      have hu : u ∈ tailSource (0 + 1) := ⟨fun _ => rfl, fun n hn => by
        rw [Finsupp.neg_apply, Finsupp.indicator_of_notMem (by rw [Finset.mem_Ico]; omega),
          neg_zero]⟩
      refine Submodule.mem_sup.2 ⟨z + u, Submodule.mem_inf.2 ⟨⟨fun h => absurd h (lt_irrefl _),
        fun n hn => by omega⟩, fun n hn => ?_⟩, -u, neg_mem hu, add_neg_cancel_right _ _⟩
      show (1 + 0 : ℚ) + ((-Finsupp.single 0 1 : ℕ →₀ ℚ) n +
        (-Finsupp.indicator (Finset.Ico 1 r) fun _ _ => (1 : ℚ)) n) = 0
      simp only [Finsupp.neg_apply, Finsupp.indicator_apply, Finsupp.single_apply, Finset.mem_Ico]
      split_ifs <;> first | omega | norm_num
    refine ⟨Submodule.Quotient.mk ⟨z, hz⟩, 0, fun h => ?_⟩
    obtain ⟨v, hv, u, hu, e⟩ := Submodule.mem_sup.1 (mk_eq_zero.1 h)
    obtain ⟨_, a, _, _, rfl⟩ := (mem_iSup_map_cycles antitone_const).1 hv
    have h1 := congrArg Prod.fst e
    rw [LinearMap.zero_apply, zero_add, hu.1 one_pos] at h1
    exact zero_ne_one h1

end Example

end Checks.ExactCouple

end
