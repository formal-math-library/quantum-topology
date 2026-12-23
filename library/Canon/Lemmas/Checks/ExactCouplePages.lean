/-
The spectral sequence of a filtered complex from its exact couple.
-/
import Canon.Homology.SpectralSequence
import Mathlib.Algebra.Exact.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic.Abel

/-!
# The spectral sequence of a filtered complex from its exact couple

A decreasing filtration of a complex gives short exact sequences `F^(p+1) → F^p → F^p/F^(p+1)`, and
their long exact homology sequences form an exact couple.  Its derived couples have the terms
`E_r = k⁻¹(Im i^(r-1)) / j(Ker i^(r-1))` and the differentials `j ∘ (i^(r-1))⁻¹ ∘ k`.  They are the
terms `FilteredComplex.page` and the maps `FilteredComplex.pageDifferential`.

## Main definitions

* `Checks.ExactCouple.StepHomology`, `Checks.ExactCouple.GradedHomology`: the two modules `D` and
  `E` of the exact couple, with the maps `toStep` (the powers of `i`), `toGraded` (`j`) and
  `connecting` (`k`).
* `Checks.ExactCouple.DerivedTerm`: the term `k⁻¹(Im i^(r-1)) / j(Ker i^(r-1))`.

## Main statements

* `Checks.ExactCouple.exact_toStep_toGraded`, `Checks.ExactCouple.exact_connecting_toStep`: the
  couple is exact.
* `Checks.ExactCouple.pageEquiv`: the term is `FilteredComplex.page`.
* `Checks.ExactCouple.pageEquiv_pageDifferential`: the differential is that of the derived couple.
-/

noncomputable section

namespace Checks.ExactCouple

open FilteredComplex

variable {R : Type*} [Ring R]

section Subquotient

variable {V W : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- The map which `f` induces from the quotient of `M` by `N` to the quotient of `M'` by `N'`. -/
def subquotientMap (f : V →ₗ[R] W) {M N : Submodule R V} {M' N' : Submodule R W}
    (hM : ∀ x ∈ M, f x ∈ M') (hN : ∀ x ∈ M, x ∈ N → f x ∈ N') :
    (↥M ⧸ N.submoduleOf M) →ₗ[R] (↥M' ⧸ N'.submoduleOf M') :=
  Submodule.mapQ _ _ (f.restrict hM) fun x hx => hN x x.2 hx

/-- Two elements have the same class in a subquotient exactly if their difference lies in the
submodule that is divided out. -/
theorem mk_eq_mk {M N : Submodule R V} {x y : ↥M} :
    (Submodule.Quotient.mk x : ↥M ⧸ N.submoduleOf M) = Submodule.Quotient.mk y ↔
      (x : V) - y ∈ N :=
  Submodule.Quotient.eq _

/-- An element has the class zero in a subquotient exactly if it lies in the submodule that is
divided out. -/
theorem mk_eq_zero {M N : Submodule R V} {x : ↥M} :
    (Submodule.Quotient.mk x : ↥M ⧸ N.submoduleOf M) = 0 ↔ (x : V) ∈ N :=
  Submodule.Quotient.mk_eq_zero _

end Subquotient

variable {A B C D : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]

/-- The homology at `B` of the step `p` of the filtration of `A → B → C`. -/
abbrev StepHomology (dIn : A →ₗ[R] B) (dOut : B →ₗ[R] C) (FA : ℤ → Submodule R A)
    (FB : ℤ → Submodule R B) (p : ℤ) : Type _ :=
  ↥(FB p ⊓ LinearMap.ker dOut) ⧸ ((FA p).map dIn).submoduleOf (FB p ⊓ LinearMap.ker dOut)

/-- The homology at `B` of the quotient of the step `p` by the step `p + 1`: the elements of the
step `p` whose image lies in the step `p + 1`, modulo the step `p + 1` and the boundaries. -/
abbrev GradedHomology (dIn : A →ₗ[R] B) (dOut : B →ₗ[R] C) (FA : ℤ → Submodule R A)
    (FB : ℤ → Submodule R B) (FC : ℤ → Submodule R C) (p : ℤ) : Type _ :=
  ↥(FB p ⊓ (FC (p + 1)).comap dOut) ⧸
    (FB (p + 1) ⊔ (FA p).map dIn).submoduleOf (FB p ⊓ (FC (p + 1)).comap dOut)

section Maps

variable (dIn : A →ₗ[R] B) (dOut : B →ₗ[R] C) (FA : ℤ → Submodule R A) (FB : ℤ → Submodule R B)
  (FC : ℤ → Submodule R C)

/-- The inclusion of the step `p` in the larger step `q` on homology: the power `i^(p - q)`. -/
def toStep (hA : Antitone FA) (hB : Antitone FB) {p q : ℤ} (h : q ≤ p) :
    StepHomology dIn dOut FA FB p →ₗ[R] StepHomology dIn dOut FA FB q :=
  subquotientMap LinearMap.id (fun _ hx => Submodule.mem_inf.2 ⟨hB h hx.1, hx.2⟩)
    fun _ _ hx => Submodule.map_mono (hA h) hx

/-- The map `j` from the homology of the step `p` to that of the quotient. -/
def toGraded (p : ℤ) : StepHomology dIn dOut FA FB p →ₗ[R] GradedHomology dIn dOut FA FB FC p :=
  subquotientMap LinearMap.id (fun x hx => Submodule.mem_inf.2 ⟨hx.1, by
    rw [LinearMap.id_apply, Submodule.mem_comap, LinearMap.mem_ker.1 hx.2]
    exact zero_mem _⟩) fun _ _ hx => Submodule.mem_sup_right hx

/-- The connecting map `k` from the homology of the quotient at `B` to that of the step `p + 1`
at `C`. -/
def connecting (dNext : C →ₗ[R] D) (hIn : dOut ∘ₗ dIn = 0) (hOut : dNext ∘ₗ dOut = 0) (p : ℤ) :
    GradedHomology dIn dOut FA FB FC p →ₗ[R] StepHomology dOut dNext FB FC (p + 1) :=
  subquotientMap dOut (fun x hx => Submodule.mem_inf.2 ⟨hx.2, LinearMap.congr_fun hOut x⟩)
    fun x _ hx => by
      obtain ⟨u, hu, _, ⟨a, -, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hx
      rw [map_add, show dOut (dIn a) = 0 from LinearMap.congr_fun hIn a, add_zero]
      exact ⟨u, hu, rfl⟩

variable {dIn dOut FA FB FC}

/-- The inclusion of a step in a larger one takes the class of a cycle to the class of the same
cycle. -/
theorem toStep_mk (hA : Antitone FA) (hB : Antitone FB) {p q : ℤ} (h : q ≤ p)
    (x : ↥(FB p ⊓ LinearMap.ker dOut)) :
    toStep dIn dOut FA FB hA hB h (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨x, Submodule.mem_inf.2 ⟨hB h x.2.1, x.2.2⟩⟩ :=
  rfl

/-- The map `j` takes the class of a cycle to the class of the same cycle modulo the next step. -/
theorem toGraded_mk {p : ℤ} (x : ↥(FB p ⊓ LinearMap.ker dOut))
    (hx : (x : B) ∈ FB p ⊓ (FC (p + 1)).comap dOut) :
    toGraded dIn dOut FA FB FC p (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨x, hx⟩ :=
  rfl

/-- The connecting map takes the class of `x` to the class of the boundary of `x`. -/
theorem connecting_mk {dNext : C →ₗ[R] D} (hIn : dOut ∘ₗ dIn = 0) (hOut : dNext ∘ₗ dOut = 0)
    {p : ℤ} (x : ↥(FB p ⊓ (FC (p + 1)).comap dOut))
    (hx : dOut x ∈ FC (p + 1) ⊓ LinearMap.ker dNext) :
    connecting dIn dOut FA FB FC dNext hIn hOut p (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨dOut x, hx⟩ :=
  rfl

end Maps

section Exact

variable {dIn : A →ₗ[R] B} {dOut : B →ₗ[R] C} {dNext : C →ₗ[R] D} {FA : ℤ → Submodule R A}
  {FB : ℤ → Submodule R B} {FC : ℤ → Submodule R C}

/-- A cycle in the step `p` is a cycle modulo the next step. -/
theorem mem_graded_of_mem_step {p : ℤ} {x : B} (hx : x ∈ FB p ⊓ LinearMap.ker dOut) :
    x ∈ FB p ⊓ (FC (p + 1)).comap dOut :=
  Submodule.mem_inf.2 ⟨hx.1, by
    rw [Submodule.mem_comap, LinearMap.mem_ker.1 hx.2]
    exact zero_mem _⟩

/-- The boundary of a cycle modulo the next step is a cycle in that step. -/
theorem apply_mem_step (hOut : dNext ∘ₗ dOut = 0) {p : ℤ} {x : B}
    (hx : x ∈ FB p ⊓ (FC (p + 1)).comap dOut) : dOut x ∈ FC (p + 1) ⊓ LinearMap.ker dNext :=
  Submodule.mem_inf.2 ⟨hx.2, LinearMap.congr_fun hOut x⟩

/-- The couple is exact at the homology of the step `p`: the kernel of `j` is the image of `i`. -/
theorem exact_toStep_toGraded (hA : Antitone FA) (hB : Antitone FB) (hIn : dOut ∘ₗ dIn = 0)
    (p : ℤ) :
    Function.Exact (toStep dIn dOut FA FB hA hB (p := p + 1) (q := p) (by omega))
      (toGraded dIn dOut FA FB FC p) := by
  intro x
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [toGraded_mk x (mem_graded_of_mem_step x.2), mk_eq_zero]
  constructor
  · intro hx
    obtain ⟨u, hu, _, ⟨a, ha, rfl⟩, e⟩ := Submodule.mem_sup.1 hx
    have hu' : dOut u = 0 := by
      have := LinearMap.mem_ker.1 x.2.2
      rwa [← show u + dIn a = x from e, map_add,
        show dOut (dIn a) = 0 from LinearMap.congr_fun hIn a, add_zero] at this
    refine ⟨Submodule.Quotient.mk ⟨u, Submodule.mem_inf.2 ⟨hu, hu'⟩⟩, ?_⟩
    rw [toStep_mk, mk_eq_mk]
    refine ⟨-a, neg_mem ha, ?_⟩
    rw [map_neg, ← show u + dIn a = x from e]
    exact (sub_add_cancel_left u (dIn a)).symm
  · rintro ⟨y, hy⟩
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [toStep_mk, mk_eq_mk] at hy
    have := sub_mem (Submodule.mem_sup_left (T := (FA p).map dIn) y.2.1)
      (Submodule.mem_sup_right (S := FB (p + 1)) hy)
    rwa [sub_sub_cancel] at this

/-- The couple is exact at the homology of the quotient: the kernel of `k` is the image of `j`. -/
theorem exact_toGraded_connecting (hB : Antitone FB) (hIn : dOut ∘ₗ dIn = 0)
    (hOut : dNext ∘ₗ dOut = 0) (p : ℤ) :
    Function.Exact (toGraded dIn dOut FA FB FC p)
      (connecting dIn dOut FA FB FC dNext hIn hOut p) := by
  intro x
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [connecting_mk hIn hOut x (apply_mem_step hOut x.2), mk_eq_zero]
  constructor
  · rintro ⟨u, hu, e⟩
    have hx : (x : B) - u ∈ FB p ⊓ LinearMap.ker dOut :=
      Submodule.mem_inf.2 ⟨sub_mem x.2.1 (hB (by omega) hu), by
        rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
        exact e.symm⟩
    refine ⟨Submodule.Quotient.mk ⟨x - u, hx⟩, ?_⟩
    rw [toGraded_mk _ (mem_graded_of_mem_step hx), mk_eq_mk]
    refine Submodule.mem_sup_left ?_
    simpa using hu
  · rintro ⟨y, hy⟩
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [toGraded_mk _ (mem_graded_of_mem_step y.2), mk_eq_mk] at hy
    obtain ⟨u, hu, _, ⟨a, -, rfl⟩, e⟩ := Submodule.mem_sup.1 hy
    refine ⟨-u, neg_mem hu, ?_⟩
    have := congrArg dOut e
    rw [map_add, show dOut (dIn a) = 0 from LinearMap.congr_fun hIn a, add_zero, map_sub,
      LinearMap.mem_ker.1 y.2.2, zero_sub] at this
    rw [map_neg, this, neg_neg]

/-- The couple is exact at the homology of the step `p + 1`: the kernel of `i` is the image
of `k`. -/
theorem exact_connecting_toStep (hB : Antitone FB) (hC : Antitone FC)
    (hIn : dOut ∘ₗ dIn = 0) (hOut : dNext ∘ₗ dOut = 0) (p : ℤ) :
    Function.Exact (connecting dIn dOut FA FB FC dNext hIn hOut p)
      (toStep dOut dNext FB FC hB hC (p := p + 1) (q := p) (by omega)) := by
  intro x
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [toStep_mk, mk_eq_zero]
  constructor
  · rintro ⟨b, hb, e⟩
    have hb' : b ∈ FB p ⊓ (FC (p + 1)).comap dOut :=
      Submodule.mem_inf.2 ⟨hb, by rw [Submodule.mem_comap, e]; exact x.2.1⟩
    refine ⟨Submodule.Quotient.mk ⟨b, hb'⟩, ?_⟩
    rw [connecting_mk hIn hOut _ (apply_mem_step hOut hb'), mk_eq_mk]
    rw [show dOut b - (x : C) = 0 from sub_eq_zero.2 e]
    exact zero_mem _
  · rintro ⟨y, hy⟩
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [connecting_mk hIn hOut _ (apply_mem_step hOut y.2), mk_eq_mk] at hy
    obtain ⟨b, hb, e⟩ := hy
    refine ⟨y - b, sub_mem y.2.1 (hB (by omega) hb), ?_⟩
    rw [map_sub, e]
    exact sub_sub_cancel _ _

end Exact

section Derived

variable (dIn : A →ₗ[R] B) (dOut : B →ₗ[R] C) (dNext : C →ₗ[R] D) (FA : ℤ → Submodule R A)
  (FB : ℤ → Submodule R B) (FC : ℤ → Submodule R C) (hA : Antitone FA) (hB : Antitone FB)
  (hC : Antitone FC) (hIn : dOut ∘ₗ dIn = 0) (hOut : dNext ∘ₗ dOut = 0)

/-- The submodule `k⁻¹(Im i^(r-1))` of the homology of the quotient, for `r ≥ 1`. -/
def derivedCycles {r : ℤ} (hr : 1 ≤ r) (p : ℤ) :
    Submodule R (GradedHomology dIn dOut FA FB FC p) :=
  (LinearMap.range (toStep dOut dNext FB FC hB hC (p := p + r) (q := p + 1) (by omega))).comap
    (connecting dIn dOut FA FB FC dNext hIn hOut p)

/-- The submodule `j(Ker i^(r-1))` of the homology of the quotient, for `r ≥ 1`. -/
def derivedBoundaries {r : ℤ} (hr : 1 ≤ r) (p : ℤ) :
    Submodule R (GradedHomology dIn dOut FA FB FC p) :=
  (LinearMap.ker (toStep dIn dOut FA FB hA hB (p := p) (q := p - r + 1) (by omega))).map
    (toGraded dIn dOut FA FB FC p)

/-- The term `k⁻¹(Im i^(r-1)) / j(Ker i^(r-1))` of the derived couple, for `r ≥ 1`. -/
abbrev DerivedTerm {r : ℤ} (hr : 1 ≤ r) (p : ℤ) : Type _ :=
  ↥(derivedCycles dIn dOut dNext FA FB FC hB hC hIn hOut hr p) ⧸
    (derivedBoundaries dIn dOut FA FB FC hA hB hr p).submoduleOf
      (derivedCycles dIn dOut dNext FA FB FC hB hC hIn hOut hr p)

variable {dIn dOut dNext FA FB FC}

/-- A cycle up to filtration `r ≥ 1` is a cycle modulo the next step. -/
theorem mem_graded_of_mem_cycles (hC : Antitone FC) {r : ℤ} (hr : 1 ≤ r) {p : ℤ} {x : B}
    (hx : x ∈ cycles dOut FB FC r p) : x ∈ FB p ⊓ (FC (p + 1)).comap dOut :=
  Submodule.mem_inf.2 ⟨hx.1, hC (by omega) hx.2⟩

/-- The class of a cycle up to filtration `r` lies in `k⁻¹(Im i^(r-1))`. -/
theorem mk_mem_derivedCycles {r : ℤ} (hr : 1 ≤ r) {p : ℤ} (x : ↥(cycles dOut FB FC r p)) :
    (Submodule.Quotient.mk ⟨x, mem_graded_of_mem_cycles hC hr x.2⟩ :
      GradedHomology dIn dOut FA FB FC p) ∈
        derivedCycles dIn dOut dNext FA FB FC hB hC hIn hOut hr p := by
  refine ⟨Submodule.Quotient.mk ⟨dOut x, Submodule.mem_inf.2 ⟨x.2.2, ?_⟩⟩, rfl⟩
  exact LinearMap.congr_fun hOut x

variable (dNext) in
/-- The map from the cycles up to filtration `r` to the term of the derived couple. -/
def cyclesToDerived {r : ℤ} (hr : 1 ≤ r) (p : ℤ) :
    ↥(cycles dOut FB FC r p) →ₗ[R] DerivedTerm dIn dOut dNext FA FB FC hA hB hC hIn hOut hr p :=
  Submodule.mkQ _ ∘ₗ
    ((Submodule.mkQ _ ∘ₗ Submodule.inclusion fun _ hx =>
      mem_graded_of_mem_cycles hC hr hx).codRestrict
        (derivedCycles dIn dOut dNext FA FB FC hB hC hIn hOut hr p)
        (mk_mem_derivedCycles hB hC hIn hOut hr))

/-- A cycle up to filtration `r` goes to zero in the derived term exactly if it lies in the
submodule that is divided out in the term `E_r`. -/
theorem ker_cyclesToDerived (hin : ∀ q, ∀ a ∈ FA q, dIn a ∈ FB q) {r : ℤ} (hr : 1 ≤ r) (p : ℤ) :
    LinearMap.ker (cyclesToDerived (dIn := dIn) (FA := FA) dNext hA hB hC hIn hOut hr p) =
      (boundaries dIn dOut FA FB FC r p).submoduleOf (cycles dOut FB FC r p) := by
  ext x
  rw [LinearMap.mem_ker]
  refine (Submodule.Quotient.mk_eq_zero _).trans ?_
  show (Submodule.Quotient.mk ⟨x, mem_graded_of_mem_cycles hC hr x.2⟩ :
      GradedHomology dIn dOut FA FB FC p) ∈ derivedBoundaries dIn dOut FA FB FC hA hB hr p ↔
    (x : B) ∈ boundaries dIn dOut FA FB FC r p
  constructor
  · rintro ⟨y, hy, e⟩
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [SetLike.mem_coe, LinearMap.mem_ker, toStep_mk, mk_eq_zero] at hy
    rw [toGraded_mk _ (mem_graded_of_mem_step y.2), mk_eq_mk] at e
    obtain ⟨a, ha, hay : dIn a = y⟩ := hy
    obtain ⟨u, hu, _, ⟨b, hb, rfl⟩, hub : u + dIn b = y - x⟩ := Submodule.mem_sup.1 e
    have hx : (x : B) = -u + dIn (a - b) := by
      rw [map_sub, hay, ← sub_sub_self (y : B) x, ← hub]
      abel
    have h0 : dOut (dIn (a - b)) = 0 := LinearMap.congr_fun hIn _
    have hxu : dOut x = dOut (-u) := by rw [hx, map_add, h0, add_zero]
    rw [hx]
    refine add_mem (Submodule.mem_sup_left (Submodule.mem_inf.2 ⟨neg_mem hu, ?_⟩))
      (Submodule.mem_sup_right
        ⟨a - b, Submodule.mem_inf.2 ⟨sub_mem ha (hA (by omega) hb), ?_⟩, rfl⟩)
    · rw [Submodule.mem_comap, ← hxu, show p + 1 + (r - 1) = p + r by ring]
      exact x.2.2
    · rw [Submodule.mem_comap, map_sub, hay, show p - r + 1 + (r - 1) = p by ring]
      exact sub_mem y.2.1 (hin p b hb)
  · intro hx
    obtain ⟨u, hu, _, ⟨a, ha, rfl⟩, e⟩ := Submodule.mem_sup.1 hx
    have hap : dIn a ∈ FB p := by
      have := ha.2
      rwa [SetLike.mem_coe, Submodule.mem_comap, show p - r + 1 + (r - 1) = p by ring] at this
    have ha' : dIn a ∈ FB p ⊓ LinearMap.ker dOut :=
      Submodule.mem_inf.2 ⟨hap, LinearMap.congr_fun hIn a⟩
    refine ⟨Submodule.Quotient.mk ⟨dIn a, ha'⟩, ?_, ?_⟩
    · rw [SetLike.mem_coe, LinearMap.mem_ker, toStep_mk, mk_eq_zero]
      exact ⟨a, ha.1, rfl⟩
    · rw [toGraded_mk _ (mem_graded_of_mem_step ha'), mk_eq_mk]
      refine Submodule.mem_sup_left ?_
      show dIn a - (x : B) ∈ FB (p + 1)
      rw [← e, sub_add_cancel_right]
      exact neg_mem hu.1

/-- Every class in the derived term comes from a cycle up to filtration `r`. -/
theorem cyclesToDerived_surjective {r : ℤ} (hr : 1 ≤ r) (p : ℤ) : Function.Surjective
    (cyclesToDerived (dIn := dIn) (FA := FA) dNext hA hB hC hIn hOut hr p) := by
  intro x
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨y, hy⟩ := hx
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [toStep_mk, connecting_mk hIn hOut _ (apply_mem_step hOut x.2), mk_eq_mk] at hy
  obtain ⟨u, hu, e : dOut u = y - dOut x⟩ := hy
  refine ⟨⟨x + u, Submodule.mem_inf.2 ⟨add_mem x.2.1 (hB (by omega) hu), ?_⟩⟩, ?_⟩
  · rw [Submodule.mem_comap, map_add, e, add_sub_cancel]
    exact y.2.1
  · refine congrArg Submodule.Quotient.mk (Subtype.ext (mk_eq_mk.2 ?_))
    refine Submodule.mem_sup_left ?_
    show (x : B) + u - x ∈ FB (p + 1)
    rwa [add_sub_cancel_left]

/-- **The term of the spectral sequence is the term of the derived couple.** -/
def pageEquiv (hin : ∀ q, ∀ a ∈ FA q, dIn a ∈ FB q) {r : ℤ} (hr : 1 ≤ r) (p : ℤ) :
    page dIn dOut FA FB FC r p ≃ₗ[R]
      DerivedTerm dIn dOut dNext FA FB FC hA hB hC hIn hOut hr p :=
  (Submodule.quotEquivOfEq _ _ (ker_cyclesToDerived hA hB hC hIn hOut hin hr p).symm).trans
    ((cyclesToDerived dNext hA hB hC hIn hOut hr p).quotKerEquivOfSurjective
      (cyclesToDerived_surjective hA hB hC hIn hOut hr p))

/-- The equivalence sends the class of a cycle up to filtration `r` to its class in the homology of
the quotient. -/
theorem pageEquiv_mk (hin : ∀ q, ∀ a ∈ FA q, dIn a ∈ FB q) {r : ℤ} (hr : 1 ≤ r) {p : ℤ}
    (x : ↥(cycles dOut FB FC r p)) :
    pageEquiv (dNext := dNext) hA hB hC hIn hOut hin hr p (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨Submodule.Quotient.mk ⟨x, mem_graded_of_mem_cycles hC hr x.2⟩,
        mk_mem_derivedCycles hB hC hIn hOut hr x⟩ :=
  rfl

variable {E : Type*} [AddCommGroup E] [Module R E] {dLast : D →ₗ[R] E} {FD : ℤ → Submodule R D}
  (hD : Antitone FD) (hNext : dLast ∘ₗ dNext = 0)

/-- The image of `j` lies in `k⁻¹(Im i^(r-1))`. -/
theorem toGraded_mem_derivedCycles {r : ℤ} (hr : 1 ≤ r) {p : ℤ}
    (y : StepHomology dIn dOut FA FB p) :
    toGraded dIn dOut FA FB FC p y ∈ derivedCycles dIn dOut dNext FA FB FC hB hC hIn hOut hr p := by
  have : connecting dIn dOut FA FB FC dNext hIn hOut p (toGraded dIn dOut FA FB FC p y) = 0 :=
    (exact_toGraded_connecting hB hIn hOut p).apply_apply_eq_zero y
  rw [derivedCycles, Submodule.mem_comap, this]
  exact zero_mem _

/-- **The differential of the spectral sequence is that of the derived couple**: on a class `x` with
`k x = i^(r-1) y` it is the class of `j y`. -/
theorem pageEquiv_pageDifferential (hin : ∀ q, ∀ a ∈ FA q, dIn a ∈ FB q)
    (hout : ∀ q, ∀ b ∈ FB q, dOut b ∈ FC q) {r : ℤ} (hr : 1 ≤ r) {p : ℤ}
    (x : ↥(derivedCycles dIn dOut dNext FA FB FC hB hC hIn hOut hr p))
    (y : StepHomology dOut dNext FB FC (p + r))
    (hxy : connecting dIn dOut FA FB FC dNext hIn hOut p x =
      toStep dOut dNext FB FC hB hC (by omega) y) :
    pageEquiv hB hC hD hOut hNext hout hr (p + r)
        (pageDifferential dIn dOut dNext FA FB FC FD hIn hOut r p
          ((pageEquiv hA hB hC hIn hOut hin hr p).symm (Submodule.Quotient.mk x))) =
      Submodule.Quotient.mk ⟨toGraded dOut dNext FB FC FD (p + r) y,
        toGraded_mem_derivedCycles hC hD hOut hNext hr y⟩ := by
  obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _
    ((pageEquiv hA hB hC hIn hOut hin hr p).symm (Submodule.Quotient.mk x))
  rw [← hz]
  have hzx := (LinearEquiv.eq_symm_apply _).1 hz
  rw [pageEquiv_mk, mk_eq_mk] at hzx
  obtain ⟨w, -, hw⟩ := hzx
  have hz' : dOut z ∈ FC (p + r) ⊓ LinearMap.ker dNext :=
    Submodule.mem_inf.2 ⟨z.2.2, LinearMap.congr_fun hOut z⟩
  have hk : toStep dOut dNext FB FC hB hC (q := p + 1) (by omega)
      (Submodule.Quotient.mk ⟨dOut z, hz'⟩) =
        connecting dIn dOut FA FB FC dNext hIn hOut p x := by
    have h0 : connecting dIn dOut FA FB FC dNext hIn hOut p (toGraded dIn dOut FA FB FC p w) = 0 :=
      (exact_toGraded_connecting hB hIn hOut p).apply_apply_eq_zero w
    rw [hw, map_sub, sub_eq_zero] at h0
    exact h0
  have hy (q : ℤ) (hq : q = p + 1) : toStep dOut dNext FB FC hB hC (q := q) (by omega)
      (Submodule.Quotient.mk ⟨dOut z, hz'⟩ - y) = 0 := by
    subst hq
    rw [map_sub, hk, hxy, sub_self]
  have hd : pageDifferential dIn dOut dNext FA FB FC FD hIn hOut r p (Submodule.Quotient.mk z) =
    Submodule.Quotient.mk (cyclesMap dOut dNext FB FC FD hOut r p z) := rfl
  rw [hd, pageEquiv_mk, mk_eq_mk]
  refine ⟨Submodule.Quotient.mk ⟨dOut z, hz'⟩ - y, LinearMap.mem_ker.2 (hy _ (by ring)), ?_⟩
  rw [map_sub, toGraded_mk _ (mem_graded_of_mem_step hz')]
  rfl

end Derived

end Checks.ExactCouple

end
