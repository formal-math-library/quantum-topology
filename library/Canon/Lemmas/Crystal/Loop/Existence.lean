/-
Kashiwara's grand loop: the crystal basis of `V(λ)` from the induction hypothesis at all heights.
-/
import Canon.Lemmas.Crystal.Loop.MonomialString
import Canon.Lemmas.Crystal.Loop.SelfDual
import Canon.Lemmas.Crystal.Sl2Tensor
import Canon.Lemmas.Crystal.InfinityImage
import Canon.Lemmas.Crystal.HighestWeightImage

/-!
# The crystal basis of `V(λ)` from the statements of the grand loop

If the induction hypothesis `LoopInv C l` of Kashiwara's grand loop holds at every height `l`,
then `(L(λ), B(λ))` is a crystal basis of the integrable highest weight module `V(λ)`.

* `exists_monomialRepresentatives`: a set of words whose monomials represent, modulo `q L(λ)`,
  all the monomials outside `q L(λ)`, span `L(λ)` over `A₀` and span `V(λ)` over `ℚ(q)`;
* `kashiwaraE_mem_crystalLattice_of_loopInv`: `ẽ_i L(λ) ⊆ L(λ)`;
* `linearIndependent_mono_of_loopInv`, `linearIndependent_mk_mono_of_loopInv`: pairwise
  incongruent monomials outside `q L(λ)` are linearly independent over `ℚ(q)`, and their classes
  modulo `q L(λ)` are linearly independent over `ℚ`;
* `isCrystalBasis_of_loopInv`: `(L(λ), B(λ))` is a crystal basis of `V(λ)`.
-/

namespace QuantumGroup

namespace IntegrableModule.RootForm

open scoped Pointwise

open Crystal (regularAtZero evalZero)

variable {I : Type*} {C : CartanDatum I}

/-! ### Representatives of the monomials modulo `q` -/

/-- There is a set `T` of words whose monomials lie outside `q L(λ)`, are pairwise incongruent
modulo `q L(λ)`, represent every monomial outside `q L(λ)` modulo `q L(λ)`, span `L(λ)` over `A₀`
and span `V(λ)` over `ℚ(q)`. -/
theorem exists_monomialRepresentatives (C : CartanDatum I) (n : I → ℕ) :
    ∃ T : Set (List I),
      (∀ w ∈ T, mono C n w ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) ∧
      (∀ w ∈ T, ∀ w' ∈ T, w ≠ w' →
        mono C n w - mono C n w' ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) ∧
      (∀ w : List I, mono C n w ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n →
        ∃ w' ∈ T, mono C n w - mono C n w' ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) ∧
      crystalLattice C n = Submodule.span regularAtZero (mono C n '' T) ∧
      Submodule.span (RatFunc ℚ) (mono C n '' T) = ⊤ := by
  classical
  choose s hs using exists_isMonomialRepresentatives C n
  refine ⟨{w | w ∈ s (LusztigFree.weight w)}, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    exact (hs _).not_mem w hw
  · intro w hw w' hw' hne hmem
    by_cases hww : LusztigFree.weight w = LusztigFree.weight w'
    · have hw'' : w' ∈ s (LusztigFree.weight w) := by
        rw [hww]
        exact hw'
      exact (hs _).sub_not_mem w hw w' hw'' hne hmem
    · exact (hs _).not_mem w hw (mem_smul_crystalLattice_of_sub_mem C n hww
        (mono_mem_weightSpace C n w) (mono_mem_weightSpace C n w') hmem)
  · intro w hw
    obtain ⟨w', hw', hsub⟩ := (hs _).exists_sub_mem w rfl hw
    refine ⟨w', ?_, hsub⟩
    change w' ∈ s (LusztigFree.weight w')
    rw [(hs _).weight_eq w' hw']
    exact hw'
  · apply le_antisymm
    · refine (crystalLattice_eq_iSup C n).le.trans (iSup_le fun ξ => ?_)
      change latticePart C n ξ ≤ _
      rw [(hs ξ).latticePart_eq]
      refine Submodule.span_mono (Set.image_mono ?_)
      intro w hw
      change w ∈ s (LusztigFree.weight w)
      rw [(hs ξ).weight_eq w hw]
      exact hw
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨w, -, rfl⟩
      exact mono_mem_crystalLattice C n w
  · rw [eq_top_iff, ← iSup_weightSpace C n]
    refine iSup_le fun ξ => ((hs ξ).weightSpace_le_span).trans (Submodule.span_mono ?_)
    rintro _ ⟨w, rfl⟩
    refine ⟨w, ?_, rfl⟩
    change (w : List I) ∈ s (LusztigFree.weight (w : List I))
    rw [(hs ξ).weight_eq _ w.2]
    exact w.2

/-! ### Consequences of the induction hypothesis at all heights -/

/-- If the induction hypothesis of the grand loop holds at every height, `ẽ_i` maps `L(λ)` into
`L(λ)`. -/
theorem kashiwaraE_mem_crystalLattice_of_loopInv (h : ∀ l, LoopInv C l) (n : I → ℕ) (i : I)
    {x : IntegrableModule.RootForm C n} (hx : x ∈ crystalLattice C n) :
    kashiwaraE C n i x ∈ crystalLattice C n := by
  refine Crystal.map_mem_of_mem_span (kashiwaraE C n i) ?_ hx
  rintro _ ⟨w, rfl⟩
  change kashiwaraE C n i (mono C n w) ∈ _
  exact (h w.length).stable n (LusztigFree.weight w) (by rw [degree_weight]) i _
    (mono_mem_crystalLattice C n w) (mono_mem_weightSpace C n w)

/-- If the induction hypothesis of the grand loop holds at every height, the polarization of two
monomials is regular at `q = 0`. -/
theorem polarization_mono_mem_of_loopInv (h : ∀ l, LoopInv C l) (n : I → ℕ) (w w' : List I) :
    polarization C n (mono C n w) (mono C n w') ∈ regularAtZero := by
  by_cases hww : LusztigFree.weight w = LusztigFree.weight w'
  · exact (h w.length).form_mem n (LusztigFree.weight w) (by rw [degree_weight]) _
      (mono_mem_crystalLattice C n w) (mono_mem_weightSpace C n w) _
      (mono_mem_crystalLattice C n w') (hww ▸ mono_mem_weightSpace C n w')
  · rw [polarization_eq_zero_of_mem_weightSpace C n (mono_mem_weightSpace C n w)
      (mono_mem_weightSpace C n w') hww]
    exact zero_mem _

/-- If the induction hypothesis of the grand loop holds at every height, the polarization of a
vector of `L(λ)` with a monomial is regular at `q = 0`. -/
theorem polarization_mono_right_mem_of_loopInv (h : ∀ l, LoopInv C l) (n : I → ℕ)
    {x : IntegrableModule.RootForm C n} (hx : x ∈ crystalLattice C n) (w : List I) :
    polarization C n x (mono C n w) ∈ regularAtZero := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w', rfl⟩ := hx
    exact polarization_mono_mem_of_loopInv h n w' w
  | zero =>
    rw [map_zero, LinearMap.zero_apply]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add, LinearMap.add_apply]
    exact add_mem hx hy
  | smul a x _ hx =>
    rw [Subalgebra.smul_def, map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact mul_mem a.2 hx

/-- If the induction hypothesis of the grand loop holds at every height, a monomial outside
`q L(λ)` has norm `1` at `q = 0`. -/
theorem evalZero_polarization_mono_self_of_loopInv (h : ∀ l, LoopInv C l) (n : I → ℕ)
    {w : List I} (hw : mono C n w ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) :
    evalZero (polarization C n (mono C n w) (mono C n w)) = 1 :=
  ((h w.length).form_mono n w w le_rfl rfl hw hw).1 (by rw [sub_self]; exact zero_mem _)

/-- If the induction hypothesis of the grand loop holds at every height, two monomials outside
`q L(λ)` that are not congruent modulo `q L(λ)` are orthogonal at `q = 0`. -/
theorem evalZero_polarization_mono_of_loopInv (h : ∀ l, LoopInv C l) (n : I → ℕ)
    {w w' : List I} (hw : mono C n w ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n)
    (hw' : mono C n w' ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n)
    (hne : mono C n w - mono C n w' ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) :
    evalZero (polarization C n (mono C n w) (mono C n w')) = 0 := by
  by_cases hww : LusztigFree.weight w = LusztigFree.weight w'
  · exact ((h w.length).form_mono n w w' le_rfl hww hw hw').2 hne
  · rw [polarization_eq_zero_of_mem_weightSpace C n (mono_mem_weightSpace C n w)
      (mono_mem_weightSpace C n w') hww, Crystal.evalZero_zero]

/-- If the induction hypothesis of the grand loop holds at every height, monomials outside
`q L(λ)` that are pairwise incongruent modulo `q L(λ)` are linearly independent over `ℚ(q)`. -/
theorem linearIndependent_mono_of_loopInv (h : ∀ l, LoopInv C l) (n : I → ℕ)
    {T : Set (List I)}
    (hT1 : ∀ w ∈ T, mono C n w ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n)
    (hT2 : ∀ w ∈ T, ∀ w' ∈ T, w ≠ w' →
      mono C n w - mono C n w' ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) :
    LinearIndependent (RatFunc ℚ) (fun w : T => mono C n (w : List I)) :=
  Crystal.linearIndependent_of_evalZero_bilin (polarization C n) _
    (fun j k => polarization_mono_mem_of_loopInv h n j k)
    (fun j k hjk => evalZero_polarization_mono_of_loopInv h n (hT1 j j.2) (hT1 k k.2)
      (hT2 j j.2 k k.2 fun e => hjk (Subtype.ext e)))
    (fun j => evalZero_polarization_mono_self_of_loopInv h n (hT1 j j.2))

/-- If the induction hypothesis of the grand loop holds at every height, the classes modulo
`q L(λ)` of monomials outside `q L(λ)` that are pairwise incongruent modulo `q L(λ)` are linearly
independent over `ℚ`. -/
theorem linearIndependent_mk_mono_of_loopInv (h : ∀ l, LoopInv C l) (n : I → ℕ)
    {T : Set (List I)}
    (hT1 : ∀ w ∈ T, mono C n w ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n)
    (hT2 : ∀ w ∈ T, ∀ w' ∈ T, w ≠ w' →
      mono C n w - mono C n w' ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) :
    LinearIndependent ℚ (fun w : T => (Submodule.Quotient.mk (mono C n (w : List I)) :
      IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n)) := by
  rw [linearIndependent_iff']
  intro s c hc k hk
  have hx : (Submodule.Quotient.mk
      (∑ j ∈ s, algebraMap ℚ (RatFunc ℚ) (c j) • mono C n (j : List I)) :
      IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) = 0 := by
    rw [← hc, ← Submodule.mkQ_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [algebraMap_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_smul]
  obtain ⟨y, hy, hxy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp
    ((Submodule.Quotient.mk_eq_zero _).mp hx)
  have h1 := (Crystal.evalZero_bilin_sum_smul s (polarization C n)
    (fun w : T => mono C n (w : List I))
    (fun j _ k _ => polarization_mono_mem_of_loopInv h n j k)
    (fun j _ k _ hjk => evalZero_polarization_mono_of_loopInv h n (hT1 j j.2) (hT1 k k.2)
      (hT2 j j.2 k k.2 fun e => hjk (Subtype.ext e)))
    (fun j _ => evalZero_polarization_mono_self_of_loopInv h n (hT1 j j.2))
    (c := fun j => algebraMap ℚ (RatFunc ℚ) (c j))
    (fun j _ => Subalgebra.algebraMap_mem regularAtZero (c j)) hk).2
  rw [← hxy, map_smul, LinearMap.smul_apply, smul_eq_mul,
    Crystal.evalZero_X_mul (polarization_mono_right_mem_of_loopInv h n hy k),
    Crystal.evalZero_algebraMap] at h1
  exact h1.symm

/-- If the induction hypothesis of the grand loop holds at every height, the members of `B(λ)`
are linearly independent over `ℚ`. -/
theorem linearIndependent_crystalImage_of_loopInv (h : ∀ l, LoopInv C l) (n : I → ℕ) :
    LinearIndependent ℚ (fun b : crystalImage C n =>
      (b : IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n)) := by
  obtain ⟨T, hT1, hT2, hT3, -, -⟩ := exists_monomialRepresentatives C n
  have hrange : Set.range (fun w : T => (Submodule.Quotient.mk (mono C n (w : List I)) :
      IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n)) =
      crystalImage C n := by
    ext b
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨fun h0 => hT1 w w.2 ((Submodule.Quotient.mk_eq_zero _).mp h0), w, rfl⟩
    · rintro ⟨hb0, l, rfl⟩
      have hl : mono C n l ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n := fun hl =>
        hb0 ((Submodule.Quotient.mk_eq_zero _).mpr hl)
      obtain ⟨w', hw', hsub⟩ := hT3 l hl
      exact ⟨⟨w', hw'⟩, ((Submodule.Quotient.eq _).mpr hsub).symm⟩
  exact LinearIndependent.linearIndepOn_id' (linearIndependent_mk_mono_of_loopInv h n hT1 hT2)
    hrange

/-- If the induction hypothesis of the grand loop holds at every height, `ẽ_i` maps `B(λ)` into
`B(λ) ∪ {0}`. -/
theorem mk_kashiwaraE_mem_crystalImage_or_of_loopInv (h : ∀ l, LoopInv C l) (n : I → ℕ) (i : I)
    {x : IntegrableModule.RootForm C n}
    (hb : (Submodule.Quotient.mk x :
      IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) ∈ crystalImage C n) :
    (Submodule.Quotient.mk (kashiwaraE C n i x) :
        IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) ∈ crystalImage C n ∨
      (Submodule.Quotient.mk (kashiwaraE C n i x) :
        IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) = 0 := by
  obtain ⟨-, w, hw⟩ := hb
  have h1 : x - mono C n w ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n :=
    (Submodule.Quotient.eq _).mp hw
  have h2 : kashiwaraE C n i x - kashiwaraE C n i (mono C n w) ∈
      (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
    rw [← map_sub]
    exact Crystal.map_mem_X_smul (kashiwaraE C n i)
      (fun y hy => kashiwaraE_mem_crystalLattice_of_loopInv h n i hy) h1
  by_cases h0 : (Submodule.Quotient.mk (kashiwaraE C n i x) :
      IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) = 0
  · exact Or.inr h0
  · left
    refine ⟨h0, ?_⟩
    rcases (h w.length).raise_mono n w le_rfl i with h3 | ⟨w', h3⟩
    · exfalso
      apply h0
      rw [Submodule.Quotient.mk_eq_zero]
      have h4 := add_mem h2 h3
      rwa [sub_add_cancel] at h4
    · refine ⟨w', (Submodule.Quotient.eq _).mpr ?_⟩
      have h4 := add_mem h2 h3
      rwa [sub_add_sub_cancel] at h4

/-- `f̃_i` maps `B(λ)` into `B(λ) ∪ {0}`. -/
theorem mk_kashiwaraF_mem_crystalImage_or (C : CartanDatum I) (n : I → ℕ) (i : I)
    {x : IntegrableModule.RootForm C n}
    (hb : (Submodule.Quotient.mk x :
      IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) ∈ crystalImage C n) :
    (Submodule.Quotient.mk (kashiwaraF C n i x) :
        IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) ∈ crystalImage C n ∨
      (Submodule.Quotient.mk (kashiwaraF C n i x) :
        IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) = 0 := by
  obtain ⟨-, w, hw⟩ := hb
  have h1 : x - mono C n w ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n :=
    (Submodule.Quotient.eq _).mp hw
  have h2 : kashiwaraF C n i x - mono C n (i :: w) ∈
      (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
    rw [mono_cons, ← map_sub]
    exact Crystal.map_mem_X_smul (kashiwaraF C n i)
      (fun y hy => kashiwaraF_mem_crystalLattice C n i hy) h1
  by_cases h0 : (Submodule.Quotient.mk (kashiwaraF C n i x) :
      IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) = 0
  · exact Or.inr h0
  · exact Or.inl ⟨h0, i :: w, (Submodule.Quotient.eq _).mpr h2⟩

/-- If the induction hypothesis of the grand loop holds at every height, then for `b`, `b'` in
`B(λ)` one has `f̃_i b = b'` if and only if `ẽ_i b' = b`. -/
theorem mk_kashiwaraF_eq_iff_of_loopInv (h : ∀ l, LoopInv C l) (n : I → ℕ) (i : I)
    {x y : IntegrableModule.RootForm C n}
    (hbx : (Submodule.Quotient.mk x :
      IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) ∈ crystalImage C n)
    (hby : (Submodule.Quotient.mk y :
      IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) ∈ crystalImage C n) :
    (Submodule.Quotient.mk (kashiwaraF C n i x) :
        IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) =
        Submodule.Quotient.mk y ↔
      (Submodule.Quotient.mk (kashiwaraE C n i y) :
        IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) =
        Submodule.Quotient.mk x := by
  obtain ⟨hx0, w, hw⟩ := hbx
  obtain ⟨hy0, w', hw'⟩ := hby
  have h1 : x - mono C n w ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n :=
    (Submodule.Quotient.eq _).mp hw
  have h1' : y - mono C n w' ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n :=
    (Submodule.Quotient.eq _).mp hw'
  have hxq : x ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n := fun hq =>
    hx0 ((Submodule.Quotient.mk_eq_zero _).mpr hq)
  have hyq : y ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n := fun hq =>
    hy0 ((Submodule.Quotient.mk_eq_zero _).mpr hq)
  have hqE : ∀ z ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n,
      kashiwaraE C n i z ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n := fun z hz =>
    Crystal.map_mem_X_smul (kashiwaraE C n i)
      (fun y hy => kashiwaraE_mem_crystalLattice_of_loopInv h n i hy) hz
  have hqF : ∀ z ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n,
      kashiwaraF C n i z ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n := fun z hz =>
    Crystal.map_mem_X_smul (kashiwaraF C n i)
      (fun y hy => kashiwaraF_mem_crystalLattice C n i hy) hz
  rw [Submodule.Quotient.eq, Submodule.Quotient.eq]
  constructor
  · intro hf
    have h2 : kashiwaraF C n i (mono C n w) - y ∈
        (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
      have e : kashiwaraF C n i (mono C n w) - y =
          kashiwaraF C n i x - y - kashiwaraF C n i (x - mono C n w) := by
        rw [map_sub]
        abel
      rw [e]
      exact sub_mem hf (hqF _ h1)
    have h3 : kashiwaraF C n i (mono C n w) ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
      intro hq
      have h4 := sub_mem hq h2
      rw [sub_sub_cancel] at h4
      exact hyq h4
    have h4 := (h w.length).kashiwaraE_kashiwaraF_mono le_rfl i h3
    have e2 : kashiwaraE C n i y - x =
        kashiwaraE C n i (kashiwaraF C n i (mono C n w)) - mono C n w -
          kashiwaraE C n i (kashiwaraF C n i (mono C n w) - y) - (x - mono C n w) := by
      rw [map_sub]
      abel
    rw [e2]
    exact sub_mem (sub_mem h4 (hqE _ h2)) h1
  · intro he
    have h2 : kashiwaraE C n i (mono C n w') - x ∈
        (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
      have e : kashiwaraE C n i (mono C n w') - x =
          kashiwaraE C n i y - x - kashiwaraE C n i (y - mono C n w') := by
        rw [map_sub]
        abel
      rw [e]
      exact sub_mem he (hqE _ h1')
    have h3 : kashiwaraE C n i (mono C n w') ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
      intro hq
      have h4 := sub_mem hq h2
      rw [sub_sub_cancel] at h4
      exact hxq h4
    have h4 := (h w'.length).lower_raise n w' le_rfl i h3
    have e2 : kashiwaraF C n i x - y =
        kashiwaraF C n i (kashiwaraE C n i (mono C n w')) - mono C n w' -
          kashiwaraF C n i (kashiwaraE C n i (mono C n w') - x) - (y - mono C n w') := by
      rw [map_sub]
      abel
    rw [e2]
    exact sub_mem (sub_mem h4 (hqF _ h2)) h1'

/-! ### The crystal basis -/

/-- **Existence of the crystal basis of `V(λ)`, from the grand loop.**  If the induction
hypothesis of the grand loop holds at every height, then `(L(λ), B(λ))` is a crystal basis of the
integrable highest weight module `V(λ)`. -/
theorem isCrystalBasis_of_loopInv (h : ∀ l, LoopInv C l) (n : I → ℕ) :
    Crystal.IsCrystalBasis (weightSpace C n) (kashiwaraE C n) (kashiwaraF C n)
      (crystalLattice C n) (crystalImage C n) where
  lattice := by
    obtain ⟨T, hT1, hT2, -, hT4, hT5⟩ := exists_monomialRepresentatives C n
    refine ⟨mono C n '' T, ?_, hT5, hT4⟩
    exact LinearIndependent.linearIndepOn_id' (linearIndependent_mono_of_loopInv h n hT1 hT2)
      (Set.image_eq_range _ _).symm
  basis_indep := linearIndependent_crystalImage_of_loopInv h n
  basis_span := fun _ hx => mk_mem_span_crystalImage C n hx
  basis_mem := fun _ hb => exists_mem_weightSpace_of_mem_crystalImage C n hb
  weight_sum := crystalLattice_eq_iSup C n
  stable_e := fun i _ hx => kashiwaraE_mem_crystalLattice_of_loopInv h n i hx
  stable_f := fun i _ hx => kashiwaraF_mem_crystalLattice C n i hx
  e_basis := fun i _ _ hb => mk_kashiwaraE_mem_crystalImage_or_of_loopInv h n i hb
  f_basis := fun i _ _ hb => mk_kashiwaraF_mem_crystalImage_or C n i hb
  f_eq_iff := fun i _ _ _ _ hbx hby => mk_kashiwaraF_eq_iff_of_loopInv h n i hbx hby

end IntegrableModule.RootForm

end QuantumGroup
