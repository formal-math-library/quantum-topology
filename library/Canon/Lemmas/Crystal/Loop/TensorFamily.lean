/-
The tensor product rule on families that lift the crystal of an integrable module.
-/
import Canon.Lemmas.Crystal.Loop.Output
import Canon.Lemmas.Crystal.Loop.TensorStep

/-!
# The tensor product rule on lifts of the crystal

Let `g` be a family of weight vectors of `V(λ)` that is linearly independent over `ℚ(q)`, spans
the crystal lattice `L(λ)` over the ring `A₀` of functions regular at `q = 0`, and whose members
are congruent modulo `q L(λ)` to monomials `f̃_{i₁} ⋯ f̃_{iᵣ} v_λ`: a lift of the crystal `B(λ)`
(the lower global basis is one).

* `exists_family_sub_mono_mem`: every monomial outside `q L(λ)` is congruent to a member of `g`;
* `exists_head_of_family`: each member is congruent, modulo `q` times the complete `i`-strings of
  `L(λ)`, to a divided power `F_i^(a) u` of a vector `u ∈ L(λ)` killed by `E_i`;
* `kashiwaraF_family_sub_mem_or`: `f̃_i` sends a member to a member or to zero, modulo `q L(λ)`;
* `tensorKashiwaraF_tmul_family_sub_mem_or`: Kashiwara's tensor product rule for two such
  families: `f̃_i (g b ⊗ g' b')` is congruent modulo `q (L(λ) ⊗ L(μ))` to a tensor
  `g b₁ ⊗ g' b₁'` of two members or to zero.
-/

namespace Crystal

open scoped Pointwise

variable {V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V]

/-- A member of a family that is linearly independent over `ℚ(q)` does not lie in `q` times the
`A₀`-span of the family. -/
theorem not_mem_X_smul_span_of_linearIndependent {β : Type*} {g : β → V}
    (hg : LinearIndependent (RatFunc ℚ) g) (b : β) :
    g b ∉ (RatFunc.X : RatFunc ℚ) • Submodule.span regularAtZero (Set.range g) := by
  classical
  intro h
  obtain ⟨y, hy, hXy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp h
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hy
  have key : Finsupp.linearCombination (RatFunc ℚ) g
      (Finsupp.single b 1 - c.mapRange (fun a : regularAtZero => RatFunc.X * (a : RatFunc ℚ))
        (by simp)) = 0 := by
    rw [map_sub, Finsupp.linearCombination_single, one_smul, sub_eq_zero, ← hXy,
      Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp), Finsupp.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change RatFunc.X • c j • g j = (RatFunc.X * (c j : RatFunc ℚ)) • g j
    rw [mul_smul, Subalgebra.smul_def]
  have h0 := DFunLike.congr_fun (linearIndependent_iff.mp hg _ key) b
  rw [Finsupp.sub_apply, Finsupp.single_eq_same, Finsupp.mapRange_apply, Finsupp.zero_apply,
    sub_eq_zero] at h0
  have h1 : algebraMap ℚ (RatFunc ℚ) 1 = RatFunc.X * (c b : RatFunc ℚ) := by rw [map_one, h0]
  exact one_ne_zero (rat_eq_zero_of_eq_X_mul (c b).2 h1)

/-- The classes modulo `q L` of a family that spans an `A₀`-lattice `L` span the classes of the
elements of `L` over `ℚ`. -/
theorem mk_mem_span_range_mk_of_span_eq [Module ℚ V] {β : Type*} {g : β → V}
    {L : Submodule regularAtZero V} (hg : Submodule.span regularAtZero (Set.range g) = L)
    {x : V} (hx : x ∈ L) :
    (Submodule.Quotient.mk x : V ⧸ (RatFunc.X : RatFunc ℚ) • L) ∈
      Submodule.span ℚ (Set.range fun b =>
        (Submodule.Quotient.mk (g b) : V ⧸ (RatFunc.X : RatFunc ℚ) • L)) := by
  have key : ∀ y ∈ Submodule.span regularAtZero (Set.range g), y ∈ L ∧
      (Submodule.Quotient.mk y : V ⧸ (RatFunc.X : RatFunc ℚ) • L) ∈
        Submodule.span ℚ (Set.range fun b =>
          (Submodule.Quotient.mk (g b) : V ⧸ (RatFunc.X : RatFunc ℚ) • L)) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b, rfl⟩ := hy
      exact ⟨hg ▸ Submodule.subset_span ⟨b, rfl⟩, Submodule.subset_span ⟨b, rfl⟩⟩
    | zero => exact ⟨zero_mem _, by rw [Submodule.Quotient.mk_zero]; exact zero_mem _⟩
    | add y z _ _ hy hz =>
      exact ⟨add_mem hy.1 hz.1, by rw [Submodule.Quotient.mk_add]; exact add_mem hy.2 hz.2⟩
    | smul a y _ hy =>
      refine ⟨Submodule.smul_mem _ a hy.1, ?_⟩
      obtain ⟨c, hc⟩ := exists_rat_mk_smul L a hy.1
      rw [hc]
      exact Submodule.smul_mem _ c hy.2
  exact (key x (hg ▸ hx)).2

end Crystal

namespace QuantumGroup

namespace IntegrableModule.RootForm

open Crystal (regularAtZero)

open scoped TensorProduct Pointwise

variable {I : Type*} {C : CartanDatum I} {n m : I → ℕ}

section Family

variable {β : Type*} {g : β → IntegrableModule.RootForm C n}

/-- A member of a family that is linearly independent over `ℚ(q)` and spans `L(λ)` over `A₀`
does not lie in `q L(λ)`. -/
theorem family_not_mem_X_smul_crystalLattice (hli : LinearIndependent (RatFunc ℚ) g)
    (hsp : Submodule.span regularAtZero (Set.range g) = crystalLattice C n) (b : β) :
    g b ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
  rw [← hsp]
  exact Crystal.not_mem_X_smul_span_of_linearIndependent hli b

/-- A monomial to which a member of the family is congruent modulo `q L(λ)` lies outside
`q L(λ)`. -/
theorem mono_not_mem_of_family_sub_mem (hli : LinearIndependent (RatFunc ℚ) g)
    (hsp : Submodule.span regularAtZero (Set.range g) = crystalLattice C n) {b : β} {w : List I}
    (hw : g b - mono C n w ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) :
    mono C n w ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n := fun h =>
  family_not_mem_X_smul_crystalLattice hli hsp b (by simpa using add_mem hw h)

/-- **The family exhausts the crystal.**  Every monomial outside `q L(λ)` is congruent modulo
`q L(λ)` to a member of the family: the classes of the members are linearly independent members
of `B(λ)` that span `L(λ) / q L(λ)`, and `B(λ)` is linearly independent. -/
theorem exists_family_sub_mono_mem (hli : LinearIndependent (RatFunc ℚ) g)
    (hsp : Submodule.span regularAtZero (Set.range g) = crystalLattice C n)
    (hmo : ∀ b, ∃ w : List I, g b - mono C n w ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n)
    {w : List I} (hw : mono C n w ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) :
    ∃ b, g b - mono C n w ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
  by_contra hno
  rw [not_exists] at hno
  have hB := linearIndependent_crystalImage_of_loopInv (loopInv C) n
  have hc : (Submodule.Quotient.mk (mono C n w) : IntegrableModule.RootForm C n ⧸
      (RatFunc.X : RatFunc ℚ) • crystalLattice C n) ∈ crystalImage C n :=
    ⟨fun h0 => hw ((Submodule.Quotient.mk_eq_zero _).mp h0), w, rfl⟩
  refine hB.notMem_span_image (s := {c | c ≠ ⟨_, hc⟩}) (x := ⟨_, hc⟩) (fun h => h rfl) ?_
  refine Submodule.span_mono ?_ (Crystal.mk_mem_span_range_mk_of_span_eq hsp
    (mono_mem_crystalLattice C n w))
  rintro _ ⟨b, rfl⟩
  obtain ⟨w', hw'⟩ := hmo b
  have hb : (Submodule.Quotient.mk (g b) : IntegrableModule.RootForm C n ⧸
      (RatFunc.X : RatFunc ℚ) • crystalLattice C n) ∈ crystalImage C n :=
    ⟨fun h0 => family_not_mem_X_smul_crystalLattice hli hsp b
      ((Submodule.Quotient.mk_eq_zero _).mp h0), w', (Submodule.Quotient.eq _).mpr hw'⟩
  refine ⟨⟨_, hb⟩, fun h => hno b ?_, rfl⟩
  exact (Submodule.Quotient.eq _).mp (congrArg Subtype.val h)

/-- **Strings of the members.**  A member of the family is congruent, modulo `q` times the part
of `L(λ)` made of complete `i`-strings, to a vector `F_i^(a) u` with `u ∈ L(λ)` killed by `E_i`,
on which `K_i` acts as `q_i ^ k` with `k ≥ a`. -/
theorem exists_head_of_family (hli : LinearIndependent (RatFunc ℚ) g)
    (hsp : Submodule.span regularAtZero (Set.range g) = crystalLattice C n)
    (hwt : ∀ b, ∃ ν, g b ∈ weightSpace C n ν)
    (hmo : ∀ b, ∃ w : List I, g b - mono C n w ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n)
    (i : I) (b : β) :
    ∃ (a k : ℕ) (u : IntegrableModule.RootForm C n), a ≤ k ∧ u ∈ crystalLattice C n ∧
      opE C n i u = 0 ∧
      opK C n i u = (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^
        (k : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • u ∧
      g b - Crystal.dividedPowerInt
        (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opF C n i) a u ∈
        (RatFunc.X : RatFunc ℚ) •
          Crystal.stringPart (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
            (opE C n i) (opF C n i) (opK C n i) (crystalLattice C n) := by
  obtain ⟨w, hw⟩ := hmo b
  obtain ⟨ν, hν⟩ := hwt b
  have hm := mono_not_mem_of_family_sub_mem hli hsp hw
  have hνw : ν = LusztigFree.weight w := by
    by_contra hne
    have h1 : mono C n w - g b ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
      simpa using neg_mem hw
    exact family_not_mem_X_smul_crystalLattice hli hsp b
      (mem_X_smul_crystalLattice_of_sub_mem_of_ne (Ne.symm hne) (mono_mem_weightSpace C n w) hν h1)
  subst hνw
  obtain ⟨a, k, u, hak, -, hu, huE, huK, hsub⟩ :=
    (loopInv C w.length).exists_head_of_mono n i le_rfl hm
  refine ⟨a, k, u, hak, hu, huE, huK, ?_⟩
  have h2 := (loopInv C w.length).mem_X_smul_stringPart i (degree_weight w).le hw
    (sub_mem hν (mono_mem_weightSpace C n w))
  simpa using add_mem h2 hsub

/-- **`f̃_i` on the members.**  Modulo `q L(λ)`, Kashiwara's operator `f̃_i` sends a member of
the family to a member of the family or to zero. -/
theorem kashiwaraF_family_sub_mem_or (hli : LinearIndependent (RatFunc ℚ) g)
    (hsp : Submodule.span regularAtZero (Set.range g) = crystalLattice C n)
    (hmo : ∀ b, ∃ w : List I, g b - mono C n w ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n)
    (i : I) (b : β) :
    (∃ b₁, kashiwaraF C n i (g b) - g b₁ ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) ∨
      kashiwaraF C n i (g b) ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
  obtain ⟨w, hw⟩ := hmo b
  have h1 : kashiwaraF C n i (g b) - mono C n (i :: w) ∈
      (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
    rw [mono_cons, ← map_sub]
    exact Crystal.map_mem_X_smul (kashiwaraF C n i)
      (fun y hy => kashiwaraF_mem_crystalLattice C n i hy) hw
  by_cases h0 : mono C n (i :: w) ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n
  · exact Or.inr (by simpa using add_mem h1 h0)
  · obtain ⟨b₁, hb₁⟩ := exists_family_sub_mono_mem hli hsp hmo h0
    exact Or.inl ⟨b₁, by simpa using sub_mem h1 hb₁⟩

end Family

/-- **The tensor product rule on lifts of the crystals.**  Let `g` and `g'` be families of
weight vectors of `V(λ)` and `V(μ)`, linearly independent over `ℚ(q)`, spanning the crystal
lattices over `A₀`, whose members are congruent modulo `q` to monomials in Kashiwara's operators
applied to the highest weight vectors.  Then `f̃_i (g b ⊗ g' b')` is congruent modulo
`q (L(λ) ⊗ L(μ))` to a tensor `g b₁ ⊗ g' b₁'` of two members, or to zero. -/
theorem tensorKashiwaraF_tmul_family_sub_mem_or {β β' : Type*}
    {g : β → IntegrableModule.RootForm C n} {g' : β' → IntegrableModule.RootForm C m}
    (hli : LinearIndependent (RatFunc ℚ) g)
    (hsp : Submodule.span regularAtZero (Set.range g) = crystalLattice C n)
    (hwt : ∀ b, ∃ ν, g b ∈ weightSpace C n ν)
    (hmo : ∀ b, ∃ w : List I, g b - mono C n w ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n)
    (hli' : LinearIndependent (RatFunc ℚ) g')
    (hsp' : Submodule.span regularAtZero (Set.range g') = crystalLattice C m)
    (hwt' : ∀ b, ∃ ν, g' b ∈ weightSpace C m ν)
    (hmo' : ∀ b, ∃ w : List I,
      g' b - mono C m w ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C m)
    (i : I) (p : β × β') :
    (∃ p' : β × β', tensorKashiwaraF C n m i (g p.1 ⊗ₜ[RatFunc ℚ] g' p.2) -
        g p'.1 ⊗ₜ[RatFunc ℚ] g' p'.2 ∈ (RatFunc.X : RatFunc ℚ) • tensorLattice C n m) ∨
      tensorKashiwaraF C n m i (g p.1 ⊗ₜ[RatFunc ℚ] g' p.2) ∈
        (RatFunc.X : RatFunc ℚ) • tensorLattice C n m := by
  obtain ⟨a, k₁, u, hak, hu, huE, huK, hx⟩ := exists_head_of_family hli hsp hwt hmo i p.1
  obtain ⟨b, k₂, w, hbk, hw, hwE, hwK, hy⟩ := exists_head_of_family hli' hsp' hwt' hmo' i p.2
  have hgL : g p.1 ∈ crystalLattice C n := hsp ▸ Submodule.subset_span ⟨p.1, rfl⟩
  have hgL' : g' p.2 ∈ crystalLattice C m := hsp' ▸ Submodule.subset_span ⟨p.2, rfl⟩
  have hrule := tensorKashiwaraF_tmul_sub_mem_of_sub_mem C n m i hu huE huK hw hwE hwK hak hbk
    hx hy
  by_cases hab : a + b < k₁
  · rw [if_pos hab] at hrule
    rcases kashiwaraF_family_sub_mem_or hli hsp hmo i p.1 with ⟨b₁, hb₁⟩ | h0
    · refine Or.inl ⟨(b₁, p.2), ?_⟩
      have h1 := add_mem hrule (tmul_mem_smul_tensorLattice_left hb₁ hgL')
      rwa [TensorProduct.sub_tmul, sub_add_sub_cancel] at h1
    · refine Or.inr ?_
      have h1 := add_mem hrule (tmul_mem_smul_tensorLattice_left h0 hgL')
      rwa [sub_add_cancel] at h1
  · rw [if_neg hab] at hrule
    rcases kashiwaraF_family_sub_mem_or hli' hsp' hmo' i p.2 with ⟨b₁, hb₁⟩ | h0
    · refine Or.inl ⟨(p.1, b₁), ?_⟩
      have h1 := add_mem hrule (tmul_mem_smul_tensorLattice_right hgL hb₁)
      rwa [TensorProduct.tmul_sub, sub_add_sub_cancel] at h1
    · refine Or.inr ?_
      have h1 := add_mem hrule (tmul_mem_smul_tensorLattice_right hgL h0)
      rwa [sub_add_cancel] at h1

end IntegrableModule.RootForm

end QuantumGroup
