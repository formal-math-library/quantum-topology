import Canon.AlgebraicGeometry.Perverse.SemisimpleTrace
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

open CategoryTheory Module AlgebraicGeometry

namespace SemisimpleTraceSanity

/-- `dim Q/(P ∩ Q) + dim P = dim Q` for `P ≤ Q`. -/
theorem finrank_quotient_comap_subtype_add {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] {P Q : Submodule K W} (h : P ≤ Q) :
    finrank K (Q ⧸ P.comap Q.subtype) + finrank K P = finrank K Q := by
  rw [← (Submodule.comapSubtypeEquivOfLe h).finrank_eq]
  exact Submodule.finrank_quotient_add_finrank _

section General

variable {Λ Γ W : Type*} [Field Λ] [Group Γ] [AddCommGroup W] [Module Λ W]
  {ρ : Representation Λ Γ W} {I : Subgroup Γ}

/-- If `g` acts on `V` by a scalar `c`, it acts on every `gr_k` by `c`. -/
theorem graded_eq_of_eq_smul (F : ρ.AdmissibleFiltration I) (k : Fin F.length) (g : Γ) (c : Λ)
    (h : ρ g = c • 1) : F.graded k g = c • 1 := by
  apply Submodule.linearMap_qext
  ext w
  change Submodule.Quotient.mk (p := (F.step k.castSucc).comap (F.step k.succ).subtype)
      ((Representation.subrepresentation ρ (F.step k.succ) (F.le_comap k.succ) g) w) =
    c • Submodule.Quotient.mk (p := (F.step k.castSucc).comap (F.step k.succ).subtype) w
  rw [← Submodule.Quotient.mk_smul]
  congr 1
  ext
  simp [h]

/-- If `Φ` acts by a scalar `c` then `Tr^ss(Φ) = Σ_k c · dim gr_k^I`. -/
theorem semisimpleTrace_eq_of_eq_smul [CharZero Λ] [FiniteDimensional Λ W] [I.Normal]
    (F : ρ.AdmissibleFiltration I) (Φ : Γ) (c : Λ) (h : ρ Φ = c • 1) :
    F.semisimpleTrace Φ =
      ∑ k, c * finrank Λ (Representation.invariants ((F.graded k).comp I.subtype)) := by
  refine Finset.sum_congr rfl fun k _ => ?_
  have hg := graded_eq_of_eq_smul F k Φ c h
  have hi : (F.graded k).toInvariants I Φ = c • 1 := by
    ext ⟨x, hx⟩
    simp [hg]
  rw [hi, map_smul, LinearMap.trace_one, smul_eq_mul]

/-- On the zero space every semi-simple trace vanishes. -/
theorem semisimpleTrace_of_subsingleton [CharZero Λ] [Subsingleton W] [I.Normal]
    (F : ρ.AdmissibleFiltration I) (Φ : Γ) : F.semisimpleTrace Φ = 0 := by
  refine Finset.sum_eq_zero fun k _ => ?_
  have : ∀ {P Q : Submodule Λ W} (x y : Q ⧸ P.comap Q.subtype), x = y := fun x y =>
    Submodule.Quotient.induction_on _ x fun a => Submodule.Quotient.induction_on _ y fun b =>
      congrArg _ (Subsingleton.elim a b)
  have hz : (F.graded k).toInvariants I Φ = 0 := LinearMap.ext fun x => Subtype.ext (this _ _)
  rw [hz, map_zero]

/-- If `I` acts trivially on `gr_k`, then `dim gr_k^I + dim V_k = dim V_{k+1}`. -/
theorem finrank_invariants_of_trivial [FiniteDimensional Λ W] (F : ρ.AdmissibleFiltration I)
    (k : Fin F.length) (h : ∀ g ∈ I, F.graded k g = 1) :
    finrank Λ (Representation.invariants ((F.graded k).comp I.subtype)) +
      finrank Λ (F.step k.castSucc) = finrank Λ (F.step k.succ) := by
  have htop : Representation.invariants ((F.graded k).comp I.subtype) = ⊤ := by
    ext x
    simp only [Submodule.mem_top, iff_true, Representation.mem_invariants]
    rintro ⟨g, hg⟩
    simp [h g hg]
  rw [htop, finrank_top]
  exact finrank_quotient_comap_subtype_add (F.monotone (Fin.castSucc_le_succ k))

/-- The filtration `0 ⊂ W` with trivial inertia `⊥`. -/
def oneStep (σ : Representation Λ Γ W) : σ.AdmissibleFiltration ⊥ where
  length := 1
  step := ![⊥, ⊤]
  monotone := Fin.monotone_iff_le_succ.2 fun i => by fin_cases i; simp
  step_zero := rfl
  step_last := rfl
  le_comap k g := by fin_cases k <;> simp
  finite_quotient := ⟨⊥, le_rfl, by rw [Subgroup.subgroupOf_self]; infer_instance,
    fun n hn k v _ => by simp [Subgroup.mem_bot.1 hn]⟩

/-- `Tr^ss(Φ) = c · dim W` for the one-step filtration and `Φ` acting by `c`. -/
theorem oneStep_semisimpleTrace [CharZero Λ] [FiniteDimensional Λ W] (σ : Representation Λ Γ W)
    (Φ : Γ) (c : Λ) (h : σ Φ = c • 1) : (oneStep σ).semisimpleTrace Φ = c * finrank Λ W := by
  rw [semisimpleTrace_eq_of_eq_smul _ Φ c h]
  change ∑ k : Fin 1, _ = _
  rw [Fin.sum_univ_one]
  have hq := finrank_invariants_of_trivial (oneStep σ) (0 : Fin 1) fun g hg => by
    rw [Subgroup.mem_bot.1 hg]; exact map_one _
  rw [show finrank Λ ((oneStep σ).step (Fin.castSucc (0 : Fin 1))) = 0 from finrank_bot Λ W,
    show finrank Λ ((oneStep σ).step (Fin.succ (0 : Fin 1))) = finrank Λ W from finrank_top Λ W,
    add_zero] at hq
  rw [hq]

end General

/-- `N(x₀, x₁) = (x₁, 0)`, so `N² = 0`. -/
def nilp : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
  LinearMap.single ℚ (fun _ : Fin 2 => ℚ) 0 ∘ₗ LinearMap.proj 1

/-- `ℤ × ℤ`, multiplicatively. -/
abbrev Γ₂ := Multiplicative ℤ × Multiplicative ℤ

/-- The inertia `0 × ℤ ≤ ℤ × ℤ`. -/
def inertia : Subgroup Γ₂ := (⊥ : Subgroup (Multiplicative ℤ)).prod ⊤

/-- `(a, b) ↦ 2^a (1 + bN)` on `ℚ²`: `Φ = (1, 0)` acts by `2`, inertia unipotently. -/
def unipotentRep : Representation ℚ Γ₂ (Fin 2 → ℚ) where
  toFun g := ((2 : ℚ) ^ Multiplicative.toAdd g.1) •
    (1 + ((Multiplicative.toAdd g.2 : ℤ) : ℚ) • nilp)
  map_one' := by ext; simp
  map_mul' g h := by
    refine LinearMap.ext fun v => funext fun i => ?_
    fin_cases i <;> simp [nilp, zpow_add₀ (two_ne_zero' ℚ)] <;> ring

theorem unipotentRep_apply (g : Γ₂) (v : Fin 2 → ℚ) :
    unipotentRep g v = ((2 : ℚ) ^ Multiplicative.toAdd g.1) •
      (v + ((Multiplicative.toAdd g.2 : ℤ) : ℚ) • nilp v) := by
  simp [unipotentRep]

/-- The line `ℚe₀ = ker N = im N`. -/
def lineL : Submodule ℚ (Fin 2 → ℚ) := ℚ ∙ Pi.single 0 1

theorem nilp_mem (v : Fin 2 → ℚ) : nilp v ∈ lineL :=
  Submodule.mem_span_singleton.2 ⟨v 1, by ext i; fin_cases i <;> simp [nilp]⟩

theorem nilp_eq_zero {v : Fin 2 → ℚ} (hv : v ∈ lineL) : nilp v = 0 := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hv
  ext i; fin_cases i <;> simp [nilp]

theorem inertia_fst {g : Γ₂} (hg : g ∈ inertia) : g.1 = 1 :=
  Subgroup.mem_bot.1 (Subgroup.mem_prod.1 hg).1

/-- `0 ⊂ ℚe₀ ⊂ ℚ²`: inertia acts trivially on both graded pieces (the kernel filtration of `N`
under unipotent inertia). -/
def unipotentFiltration : unipotentRep.AdmissibleFiltration inertia where
  length := 2
  step := ![⊥, lineL, ⊤]
  monotone := Fin.monotone_iff_le_succ.2 fun i => by fin_cases i <;> simp
  step_zero := rfl
  step_last := rfl
  le_comap k g := by
    fin_cases k
    · simp
    · intro v hv
      simp only [Submodule.mem_comap]
      rw [unipotentRep_apply, nilp_eq_zero hv, smul_zero, add_zero]
      exact lineL.smul_mem _ hv
    · simp
  finite_quotient := ⟨inertia, le_rfl, by rw [Subgroup.subgroupOf_self]; infer_instance,
    fun n hn k v hv => by
      rw [unipotentRep_apply, inertia_fst hn]
      fin_cases k
      · simp [nilp_eq_zero hv]
      · simpa using lineL.smul_mem _ (nilp_mem v)⟩

/-- Frobenius `Φ = (1, 0)`. -/
abbrev frob : Γ₂ := (Multiplicative.ofAdd 1, 1)

/-- The inertia generator `σ = (0, 1)`. -/
abbrev sigma : Γ₂ := (1, Multiplicative.ofAdd 1)

theorem unipotentRep_frob : unipotentRep frob = (2 : ℚ) • 1 := by
  ext v i; simp [unipotentRep_apply]

theorem unipotent_graded_inertia (k : Fin 2) {g : Γ₂} (hg : g ∈ inertia) :
    unipotentFiltration.graded k g = 1 := by
  apply Submodule.linearMap_qext
  ext w
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply, Module.End.one_apply]
  refine (Submodule.Quotient.eq _).2 ?_
  change unipotentRep g w - w ∈ unipotentFiltration.step k.castSucc
  rw [unipotentRep_apply, inertia_fst hg, toAdd_one, zpow_zero, one_smul, add_sub_cancel_left]
  have hw := w.2
  fin_cases k
  · rw [nilp_eq_zero (show (w : Fin 2 → ℚ) ∈ lineL from hw), smul_zero]
    exact zero_mem _
  · exact lineL.smul_mem _ (nilp_mem w)

theorem unipotent_invariants (k : Fin 2) :
    Representation.invariants ((unipotentFiltration.graded k).comp inertia.subtype) = ⊤ := by
  ext x
  simp only [Submodule.mem_top, iff_true, Representation.mem_invariants]
  rintro ⟨g, hg⟩
  simp [unipotent_graded_inertia k hg]

theorem finrank_lineL : finrank ℚ lineL = 1 :=
  finrank_span_singleton (by simp)

/-- `ℤ × ℤˣ`, the first factor multiplicatively. -/
abbrev Γs := Multiplicative ℤ × ℤˣ

/-- The inertia `0 × ℤˣ`, a finite group. -/
def inertiaS : Subgroup Γs := (⊥ : Subgroup (Multiplicative ℤ)).prod ⊤

instance : Finite inertiaS :=
  Finite.of_injective (fun x : inertiaS => (x : Γs).2) fun x y h => Subtype.ext <|
    Prod.ext ((Subgroup.mem_bot.1 (Subgroup.mem_prod.1 x.2).1).trans
      (Subgroup.mem_bot.1 (Subgroup.mem_prod.1 y.2).1).symm) h

/-- `(a, u) ↦ 2^a u` on `ℚ`: inertia acts through the sign. -/
def signRep : Representation ℚ Γs ℚ where
  toFun g := ((2 : ℚ) ^ Multiplicative.toAdd g.1 * ((g.2 : ℤ) : ℚ)) • 1
  map_one' := by ext; simp
  map_mul' g h := by
    ext; simp [zpow_add₀ (two_ne_zero' ℚ)]; ring

/-- `0 ⊂ ℚ`, admissible since the inertia `0 × ℤˣ` is finite. -/
def signFiltration : signRep.AdmissibleFiltration inertiaS where
  length := 1
  step := ![⊥, ⊤]
  monotone := Fin.monotone_iff_le_succ.2 fun i => by fin_cases i; simp
  step_zero := rfl
  step_last := rfl
  le_comap k g := by fin_cases k <;> simp
  finite_quotient := ⟨⊥, bot_le, inferInstance, fun n hn k v _ => by simp [Subgroup.mem_bot.1 hn]⟩

/-- `Φ = (1, 1)` in `ℤ × ℤˣ`. -/
abbrev frobS : Γs := (Multiplicative.ofAdd 1, 1)

/-- The group `ℤ`, multiplicatively, with `Φ = 1` acting on `ℚ` by `2`. -/
def twoRep : Representation ℚ (Multiplicative ℤ) ℚ where
  toFun g := ((2 : ℚ) ^ Multiplicative.toAdd g) • 1
  map_one' := by ext; simp
  map_mul' g h := by ext; simp [zpow_add₀ (two_ne_zero' ℚ)]; ring

/-- The stalk `ℚ(2)[-j]`: `ℚ` with `Φ = 2`, concentrated in degree `j`. -/
noncomputable def stalk (j : ℤ) : CochainComplex (Rep.{0} ℚ (Multiplicative ℤ)) ℤ :=
  (HomologicalComplex.single _ (ComplexShape.up ℤ) j).obj (Rep.of twoRep)

/-- The point `Spec ℚ → Spec ℚ` has one `ℚ`-point. -/
noncomputable instance : Unique (Scheme.rationalPoints (𝟙 (Spec (.of ℚ)))) where
  default := ⟨𝟙 _, Category.id_comp _⟩
  uniq x := Subtype.ext (by simpa using x.2)

noncomputable instance : Fintype (Scheme.rationalPoints (𝟙 (Spec (.of ℚ)))) := Fintype.ofFinite _

theorem subsingleton_homology {j i : ℤ} (h : i ≠ j) : Subsingleton ((stalk j).homology i).V := by
  have hz := HomologicalComplex.isZero_single_obj_homology (ComplexShape.up ℤ) j
    (Rep.of twoRep) i h
  refine ⟨fun a b => ?_⟩
  have e := hz.eq_of_src (𝟙 _) 0
  have ha := congr(Rep.Hom.hom $e a)
  have hb := congr(Rep.Hom.hom $e b)
  simp only [Rep.hom_id, Rep.zero_hom] at ha hb
  exact ha.trans hb.symm

theorem lefschetz_point (j : ℤ) :
    Scheme.semisimpleLefschetzNumber (𝟙 (Spec (.of ℚ))) (I := ⊥) (fun _ => stalk j)
      (fun _ _ => oneStep _) (Multiplicative.ofAdd 1) = (j.negOnePow : ℤ) • (2 : ℚ) := by
  simp only [Scheme.semisimpleLefschetzNumber, Fintype.sum_unique]
  rw [finsum_eq_single _ j fun i hi => by
    have := subsingleton_homology hi
    rw [semisimpleTrace_of_subsingleton, smul_zero]]
  let e : (stalk j).homology j ≅ Rep.of twoRep :=
    HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) j (Rep.of twoRep)
  let l := (Representation.equivOfIso e).toLinearEquiv
  have : FiniteDimensional ℚ ((stalk j).homology j).V := LinearEquiv.finiteDimensional l.symm
  have h2 : ((stalk j).homology j).ρ (Multiplicative.ofAdd 1) = (2 : ℚ) • 1 := by
    refine LinearMap.ext fun v => l.injective ?_
    have hi := Representation.IntertwiningMap.isIntertwining _ _ e.hom.hom
      (Multiplicative.ofAdd 1) v
    change e.hom.hom _ = e.hom.hom ((2 : ℚ) • v)
    rw [hi, map_smul]
    simp [twoRep]
  have hf : finrank ℚ (Rep.of twoRep).V = 1 := Module.finrank_self ℚ
  rw [oneStep_semisimpleTrace _ _ 2 h2, l.finrank_eq, hf]
  simp

/-- Non-instance: for the unipotent representation no admissible filtration has length `1`
(`0 ⊂ ℚ²`): inertia `ℤ` acts on `ℚ²` through an infinite quotient. -/
theorem unipotent_length_ne_one (F : unipotentRep.AdmissibleFiltration inertia) :
    F.length ≠ 1 := by
  rcases F with ⟨m, step, -, h0, hlast, -, N, -, hfin, hN⟩
  rintro (rfl : m = 1)
  obtain ⟨n, hn, -, hmem⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hfin.1
    (⟨sigma, Subgroup.mem_prod.2 ⟨Subgroup.one_mem _, Subgroup.mem_top _⟩⟩ : inertia)
  have key := hN _ (Subgroup.mem_subgroupOf.1 hmem) 0 (Pi.single 1 1)
    (by rw [show (0 : Fin 1).succ = Fin.last 1 from rfl, hlast]; trivial)
  rw [show (0 : Fin 1).castSucc = 0 from rfl, h0, Submodule.mem_bot, unipotentRep_apply] at key
  have hq : (n : ℚ) = 0 := by simpa [nilp, sigma] using congrFun key 0
  exact hn.ne' (by exact_mod_cast hq)

/-- Degenerate: an admissible filtration of length `0` exists only on the zero space. -/
theorem eq_zero_of_length_eq_zero {Λ Γ W : Type*} [Field Λ] [Group Γ] [AddCommGroup W]
    [Module Λ W] {ρ : Representation Λ Γ W} {I : Subgroup Γ} (F : ρ.AdmissibleFiltration I)
    (h : F.length = 0) (v : W) : v = 0 := by
  have hl : Fin.last F.length = (0 : Fin (F.length + 1)) := Fin.ext (by simp [h])
  have hb : (⊤ : Submodule Λ W) = ⊥ := by rw [← F.step_last, hl, F.step_zero]
  have hv : v ∈ (⊤ : Submodule Λ W) := Submodule.mem_top
  rw [hb] at hv
  exact (Submodule.mem_bot Λ).1 hv

/-- Test (graded pieces): inertia `σ` acts trivially on `gr_1 = ℚ²/ℚe₀` but not on `ℚ²`. -/
theorem graded_sigma :
    unipotentFiltration.graded (1 : Fin 2) sigma = 1 ∧ unipotentRep sigma ≠ 1 := by
  refine ⟨unipotent_graded_inertia 1
    (Subgroup.mem_prod.2 ⟨Subgroup.one_mem _, Subgroup.mem_top _⟩), fun h => ?_⟩
  have := congrFun (congrArg (fun f => f (Pi.single 1 1)) h) 0
  simp [unipotentRep_apply, nilp, sigma] at this

/-- `gr_k` is Mathlib's quotient of the subrepresentation `V_{k+1}` by `V_k`. -/
theorem graded_eq_quotient :
    unipotentFiltration.graded (1 : Fin 2) =
      Representation.quotient (Representation.subrepresentation unipotentRep
        (unipotentFiltration.step 2) (unipotentFiltration.le_comap 2)) _
        (fun g _ hv => unipotentFiltration.le_comap 1 g hv) := rfl

/-- For the unipotent representation `Tr^ss(Φ) = 2 + 2 = 4` (not `Tr(Φ | V^I) = 2`). -/
theorem semisimpleTrace_unipotent : unipotentFiltration.semisimpleTrace frob = 4 := by
  rw [semisimpleTrace_eq_of_eq_smul _ frob 2 unipotentRep_frob]
  change ∑ k : Fin 2, _ = _
  rw [Fin.sum_univ_two]
  have h0 := finrank_invariants_of_trivial unipotentFiltration (0 : Fin 2)
    fun g hg => unipotent_graded_inertia 0 hg
  have h1 := finrank_invariants_of_trivial unipotentFiltration (1 : Fin 2)
    fun g hg => unipotent_graded_inertia 1 hg
  rw [show finrank ℚ (unipotentFiltration.step (Fin.castSucc (0 : Fin 2))) = 0 from
      finrank_bot ℚ _,
    show finrank ℚ (unipotentFiltration.step (Fin.succ (0 : Fin 2))) = 1 from finrank_lineL,
    add_zero] at h0
  rw [show finrank ℚ (unipotentFiltration.step (Fin.castSucc (1 : Fin 2))) = 1 from
      finrank_lineL,
    show finrank ℚ (unipotentFiltration.step (Fin.succ (1 : Fin 2))) = 2 from
      (finrank_top ℚ _).trans (Module.finrank_fin_fun ℚ)] at h1
  rw [h0, Nat.add_right_cancel (h1.trans (rfl : 2 = 1 + 1))]
  norm_num

/-- Agreement: under unipotent inertia `Tr^ss(Φ)` is Mathlib's trace `LinearMap.trace` of `Φ`. -/
theorem semisimpleTrace_unipotent_eq_trace :
    unipotentFiltration.semisimpleTrace frob = LinearMap.trace ℚ _ (unipotentRep frob) := by
  rw [semisimpleTrace_unipotent, unipotentRep_frob, map_smul, LinearMap.trace_one,
    Module.finrank_fin_fun]
  norm_num

/-- Invariants matter: inertia acts on `ℚ` by the sign, so `Tr^ss(Φ) = 0` while `Tr(Φ) = 2`. -/
theorem semisimpleTrace_sign : signFiltration.semisimpleTrace frobS = 0 := by
  have hΦ : signRep frobS = (2 : ℚ) • 1 := by ext; simp [signRep]
  rw [semisimpleTrace_eq_of_eq_smul _ frobS 2 hΦ]
  change ∑ k : Fin 1, _ = _
  rw [Fin.sum_univ_one]
  have hbot : Representation.invariants
      ((signFiltration.graded (0 : Fin 1)).comp inertiaS.subtype) = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
    have hm : ((1 : Multiplicative ℤ), (-1 : ℤˣ)) ∈ inertiaS :=
      Subgroup.mem_prod.2 ⟨Subgroup.one_mem _, Subgroup.mem_top _⟩
    have hneg := graded_eq_of_eq_smul signFiltration (0 : Fin 1) (1, -1) (-1)
      (by ext; simp [signRep])
    have h' : ((-1 : ℚ) • (1 : Module.End ℚ _)) x = x := by
      rw [← hneg]; exact (Representation.mem_invariants _ x).1 hx ⟨_, hm⟩
    have h'' : -x = x := by rw [← neg_one_smul ℚ x]; exact h'
    have h2 : (2 : ℚ) • x = 0 := by
      rw [two_smul]; nth_rewrite 1 [← h'']; exact neg_add_cancel x
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  rw [hbot, finrank_bot, Nat.cast_zero, mul_zero]

/-- The point `Spec ℚ` with stalk `ℚ(2)[-1]` (degree `1`): `Lef^ss(Φ) = -2`. -/
theorem semisimpleLefschetzNumber_degree_one :
    Scheme.semisimpleLefschetzNumber (𝟙 (Spec (.of ℚ))) (I := ⊥) (fun _ => stalk 1)
      (fun _ _ => oneStep _) (Multiplicative.ofAdd 1) = -2 := by
  rw [lefschetz_point]; simp

/-- The point `Spec ℚ` with stalk `ℚ(2)` in degree `0`: `Lef^ss(Φ) = 2`. -/
theorem semisimpleLefschetzNumber_degree_zero :
    Scheme.semisimpleLefschetzNumber (𝟙 (Spec (.of ℚ))) (I := ⊥) (fun _ => stalk 0)
      (fun _ _ => oneStep _) (Multiplicative.ofAdd 1) = 2 := by
  rw [lefschetz_point]; simp

/-- Agreement (`M_λ = Scheme.Hom.image`): the closure of an orbit that is all of `M` is `M`. -/
theorem image_isIso_of_isIso {Q M : Scheme} (ι : Q ⟶ M) [IsIso ι] : IsIso ι.imageι :=
  (Scheme.isIso_subschemeι_iff_eq_bot _).2 ι.ker_eq_bot_of_isIso

/-- Degenerate: the closure of the empty orbit is empty. -/
theorem range_imageι_of_isEmpty {Q M : Scheme} (ι : Q ⟶ M) [IsEmpty Q] :
    Set.range ι.imageι = ∅ := by
  rw [Scheme.IdealSheafData.range_subschemeι, Scheme.ker_eq_top_of_isEmpty,
    Scheme.IdealSheafData.support_top]
  simp

end SemisimpleTraceSanity
