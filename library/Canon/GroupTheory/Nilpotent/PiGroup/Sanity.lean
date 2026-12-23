import Canon.GroupTheory.Nilpotent.PiGroup
import Mathlib.Algebra.Field.Rat
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.SpecificGroups.Dihedral

namespace PiGroupSanity

open MulDistribMulAction

/-- The cyclic group of order two, written multiplicatively. -/
abbrev C2 : Type := Multiplicative (ZMod 2)

/-- The cyclic group of order three, written multiplicatively. -/
abbrev C3 : Type := Multiplicative (ZMod 3)

/-- The Klein four-group `ℤ/2 × ℤ/2`, written multiplicatively. -/
abbrev V4 : Type := Multiplicative (ZMod 2 × ZMod 2)

/-- The dihedral group of order six. -/
abbrev D3 : Type := DihedralGroup 3

/-- The collection `Ab` of all abelian groups. -/
abbrev allAb : ∀ (M : Type) [CommGroup M], Prop := fun M [CommGroup M] => True

/-- The collection `A_ℚ` of abelian groups carrying a `ℚ`-module structure. -/
abbrev ratModules : ∀ (M : Type) [CommGroup M], Prop :=
  fun M [CommGroup M] => Nonempty (Module ℚ (Additive M))

/-- The category of all abelian groups and all homomorphisms. -/
def allAbCat : CommGroupSubcategory.{0, 0} where
  Str _ _ := Unit
  Hom _ _ _ := True
  id_mem _ := trivial
  comp_mem _ _ := trivial

/-- `π = ℤ` acts on `V4` through the coordinate swap (local to this file). -/
local instance : MulDistribMulAction (Multiplicative ℤ) V4 :=
  MulDistribMulAction.compHom V4
    (zpowersHom (MulAut V4) (AddEquiv.toMultiplicative AddEquiv.prodComm))

/-- `π = ℤ` acts trivially on `C2` (local to this file). -/
local instance : MulDistribMulAction (Multiplicative ℤ) C2 :=
  MulDistribMulAction.compHom C2 (1 : Multiplicative ℤ →* MulAut C2)

/-- `π = ℤ` acts trivially on `D3` (local to this file). -/
local instance : MulDistribMulAction (Multiplicative ℤ) D3 :=
  MulDistribMulAction.compHom D3 (1 : Multiplicative ℤ →* MulAut D3)

/-- Induction along an A-central π-series. -/
theorem mem_of_step {A : ∀ (M : Type) [CommGroup M], Prop} {π G : Type} [Group π] [Group G]
    [MulDistribMulAction π G] {H : ℕ → Subgroup G} {q : ℕ} (hH : Subgroup.IsACentralSeries A π H q)
    (step : ∀ j < q, (∀ g : G, g ∈ H j) → ∀ g : G, g ∈ H (j + 1)) :
    ∀ j ≤ q, ∀ g : G, g ∈ H j
  | 0, _, g => hH.zero_eq_top ▸ Subgroup.mem_top g
  | j + 1, hj, g => step j hj (mem_of_step hH step j (Nat.le_of_succ_le hj)) g

/-- The sequence `G, 1, 1, …` of subgroups. -/
def stepSeries (G : Type) [Group G] : ℕ → Subgroup G
  | 0 => ⊤
  | _ + 1 => ⊥

/-- The two-step series `G ⊇ 1` of an abelian group with trivial action. -/
theorem twoStep {A : ∀ (M : Type) [CommGroup M], Prop} {π G : Type} [Group π] [CommGroup G]
    [MulDistribMulAction π G] (hA : A G) (htriv : ∀ (σ : π) (g : G), σ • g = g) :
    Subgroup.IsACentralSeries A π (stepSeries G) 1 where
  zero_eq_top := rfl
  length_eq_bot := rfl
  succ_le _ _ := by simp [stepSeries]
  commutator_mem j hj g _ x := by
    obtain rfl : j = 0 := by omega
    simp [stepSeries, mul_comm g x]
  smul_mem j _ σ g hg := by rw [htriv]; exact hg
  smul_mul_inv_mem j hj σ g _ := by
    obtain rfl : j = 0 := by omega
    simp [stepSeries, htriv]
  quotient_mem j hj := by
    obtain rfl : j = 0 := by omega
    refine ⟨G, inferInstance, (⊤ : Subgroup G).subtype, hA, fun g => ⟨⟨g, Subgroup.mem_top g⟩, rfl⟩,
      ?_⟩
    simp only [stepSeries, Subgroup.bot_subgroupOf]
    exact (MonoidHom.ker_eq_bot_iff _).mpr Subtype.val_injective

theorem c2_mul_self (g : C2) : g * g = 1 := by
  have key : ∀ a : ZMod 2, a + a = 0 := by decide
  exact key (Multiplicative.toAdd g)

theorem conjAct_c2 (σ : ConjAct C2) (g : C2) : σ • g = g := by
  rw [ConjAct.smul_def, mul_comm, inv_mul_cancel_left]

/-- Degenerate: the trivial group is A-nilpotent of class `0`, for every `A` and `π`. -/
theorem nilpotencyClass_of_subsingleton (A : ∀ (M : Type) [CommGroup M], Prop) (π G : Type)
    [Group π] [Group G] [MulDistribMulAction π G] [Subsingleton G] :
    nilpotencyClass A π G = 0 := by
  have htop : (⊤ : Subgroup G) = ⊥ := by
    ext x; simp [Subsingleton.elim x 1]
  refine le_antisymm (iInf₂_le 0 ⟨fun _ => ⊤, ?_⟩) bot_le
  exact { zero_eq_top := rfl, length_eq_bot := htop, succ_le := by simp,
          commutator_mem := by simp, smul_mem := by simp, smul_mul_inv_mem := by simp,
          quotient_mem := by simp }

/-- `ℤ/2` with the trivial (conjugation) action has Ab-nilpotency class exactly `1`. -/
theorem nilpotencyClass_c2 : nilpotencyClass allAb (ConjAct C2) C2 = 1 := by
  refine le_antisymm (iInf₂_le 1 ⟨_, twoStep trivial conjAct_c2⟩) (le_iInf₂ fun q hq' => ?_)
  obtain ⟨H, hH⟩ := hq'
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have h := hH.length_eq_bot
    rw [hH.zero_eq_top] at h
    have : (Multiplicative.ofAdd (1 : ZMod 2) : C2) ∈ (⊥ : Subgroup C2) := h ▸ Subgroup.mem_top _
    exact absurd (Subgroup.mem_bot.mp this) (by decide)
  · exact_mod_cast (hq : 1 ≤ q)

/-- Non-instance: `ℤ/3` with `π = Aut(ℤ/3)` acting by automorphisms (inversion among them) is
abelian, but not a nilpotent π-group: inversion is nontrivial on every nonzero π-quotient. -/
theorem not_isNilpotent_c3_mulAut : ¬ IsNilpotent (MulAut C3) C3 := by
  rintro ⟨H, q, hH⟩
  have key : ∀ g : C3, g⁻¹ * g⁻¹ = g := fun g => by
    have h : ∀ a : ZMod 3, -a + -a = a := by decide
    exact h (Multiplicative.toAdd g)
  have hall := mem_of_step hH (fun j hj hj' g => by
    have := hH.smul_mul_inv_mem j hj (MulEquiv.inv C3) g (hj' g)
    rwa [MulAut.smul_def, MulEquiv.inv_apply, key] at this) q le_rfl
  have : (Multiplicative.ofAdd (1 : ZMod 3) : C3) ∈ (⊥ : Subgroup C3) :=
    hH.length_eq_bot ▸ hall _
  exact absurd (Subgroup.mem_bot.mp this) (by decide)

/-- Non-instance: `D₃` with `π = ℤ` acting trivially is not a nilpotent π-group, because
`⁅r 1, s r 0⁆ = (r 1)⁻¹`, so `r 1` survives every step. Only the centrality condition refutes it:
the action is trivial, and the series `D₃ ⊇ C₃ ⊇ 1` has abelian quotients. -/
theorem not_isNilpotent_d3_triv : ¬ IsNilpotent (Multiplicative ℤ) D3 := by
  rintro ⟨H, q, hH⟩
  have key : ∀ j ≤ q, DihedralGroup.r 1 ∈ H j := by
    intro j hj
    induction j with
    | zero => rw [hH.zero_eq_top]; exact Subgroup.mem_top _
    | succ j ih =>
      have h := hH.commutator_mem j (by omega) _ (ih (by omega)) (DihedralGroup.sr 0)
      have e : (DihedralGroup.r 1 : D3) * DihedralGroup.sr 0 * (DihedralGroup.r 1)⁻¹ *
          (DihedralGroup.sr 0)⁻¹ = (DihedralGroup.r 1)⁻¹ := by decide
      rw [e] at h
      simpa using inv_mem h
  have h := key q le_rfl
  rw [hH.length_eq_bot, Subgroup.mem_bot] at h
  exact absurd h (by decide)

/-- Agreement: `ℤ/2` (trivial action) is `ℤ`-nilpotent: every abelian group is a `ℤ`-module. -/
theorem isRNilpotent_int_c2 : IsRNilpotent (ConjAct C2) C2 ℤ := by
  unfold IsRNilpotent IsANilpotent
  exact ⟨_, 1, twoStep ⟨AddCommGroup.toIntModule _⟩ conjAct_c2⟩

/-- Non-instance: `ℤ/2` is not `ℚ`-nilpotent, for any action: no nonzero `ℚ`-module is killed by
`2`, so every step of an `A_ℚ`-central series of `ℤ/2` is trivial. -/
theorem not_isRNilpotent_rat_c2 (π : Type) [Group π] [MulDistribMulAction π C2] :
    ¬ IsRNilpotent π C2 ℚ := by
  rintro ⟨H, q, hH⟩
  have hall := mem_of_step hH (fun j hj hj' g => by
    obtain ⟨M, _, p, ⟨inst⟩, -, hker⟩ := hH.quotient_mem j hj
    have h2 : Additive.ofMul (p ⟨g, hj' g⟩) + Additive.ofMul (p ⟨g, hj' g⟩) = 0 := by
      rw [← ofMul_mul, ← map_mul, show (⟨g, hj' g⟩ * ⟨g, hj' g⟩ : H j) = 1 from
        Subtype.ext (c2_mul_self g), map_one, ofMul_one]
    have h0 : Additive.ofMul (p ⟨g, hj' g⟩) = 0 := by
      rw [← one_smul ℚ (Additive.ofMul (p ⟨g, hj' g⟩)),
        (inv_mul_cancel₀ (two_ne_zero : (2 : ℚ) ≠ 0)).symm,
        mul_smul, two_smul, h2, smul_zero]
    have hk : (⟨g, hj' g⟩ : H j) ∈ p.ker := MonoidHom.mem_ker.mpr h0
    rw [hker] at hk
    exact Subgroup.mem_subgroupOf.mp hk) q le_rfl
  have : (Multiplicative.ofAdd (1 : ZMod 2) : C2) ∈ (⊥ : Subgroup C2) :=
    hH.length_eq_bot ▸ hall _
  exact absurd (Subgroup.mem_bot.mp this) (by decide)

/-- Non-instance: the group `ℤ/2` is not `A_ℚ`-nilpotent as a plain group. -/
theorem group_not_isANilpotent_rat_c2 : ¬ Group.IsANilpotent ratModules C2 :=
  not_isRNilpotent_rat_c2 (ConjAct C2)

/-- Agreement: with `A = Ab`, a group is A-nilpotent (under conjugation) iff it is nilpotent in
Mathlib's sense. -/
theorem group_isANilpotent_allAb_iff (G : Type) [Group G] :
    Group.IsANilpotent allAb G ↔ Group.IsNilpotent G := by
  unfold Group.IsANilpotent IsANilpotent
  rw [Subgroup.nilpotent_iff_lowerCentralSeries]
  constructor
  · rintro ⟨H, q, hH⟩
    have hle : ∀ j ≤ q, Subgroup.lowerCentralSeries (⊤ : Subgroup G) j ≤ H j := by
      intro j
      induction j with
      | zero => intro _; rw [hH.zero_eq_top]; exact le_top
      | succ j ih =>
        intro hj
        rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]
        intro g hg x _
        rw [commutatorElement_def]
        exact hH.commutator_mem j hj g (ih (Nat.le_of_succ_le hj) hg) x
    exact ⟨q, le_bot_iff.mp (hH.length_eq_bot ▸ hle q le_rfl)⟩
  · rintro ⟨q, hq⟩
    have hD := Subgroup.lowerCentralSeries_isDescendingCentralSeries (G := G)
    have hcomm : ∀ j, ∀ g ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup G) j, ∀ x : G,
        g * x * g⁻¹ * x⁻¹ ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup G) (j + 1) :=
      fun j g hg x => by
      rw [← commutatorElement_def]; exact hD.2 g j hg x
    refine ⟨Subgroup.lowerCentralSeries (⊤ : Subgroup G), q,
      { zero_eq_top := hD.1
        length_eq_bot := hq
        succ_le := fun j _ => Subgroup.lowerCentralSeries_antitone ⊤ (Nat.le_succ j)
        commutator_mem := fun j _ => hcomm j
        smul_mem := fun j _ σ g hg => by
          rw [ConjAct.smul_def]
          exact (Subgroup.lowerCentralSeries_normal ⊤ j).conj_mem g hg _
        smul_mul_inv_mem := fun j _ σ g hg => by
          rw [ConjAct.smul_def]
          have := inv_mem (hcomm j g hg (ConjAct.ofConjAct σ))
          simpa [mul_assoc] using this
        quotient_mem := fun j _ => ?_ }⟩
    let N := (Subgroup.lowerCentralSeries (⊤ : Subgroup G) (j + 1)).subgroupOf
      (Subgroup.lowerCentralSeries (⊤ : Subgroup G) j)
    let inst : CommGroup (Subgroup.lowerCentralSeries (⊤ : Subgroup G) j ⧸ N) :=
      { (inferInstance : Group (Subgroup.lowerCentralSeries (⊤ : Subgroup G) j ⧸ N)) with
        mul_comm := fun a b => by
          induction a using QuotientGroup.induction_on with | H a => ?_
          induction b using QuotientGroup.induction_on with | H b => ?_
          rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq,
            Subgroup.mem_subgroupOf]
          have := hcomm j _ (b⁻¹).2 (a⁻¹ : Subgroup.lowerCentralSeries (⊤ : Subgroup G) j)
          simpa [mul_assoc] using this }
    exact ⟨_, inst, QuotientGroup.mk' N, trivial, QuotientGroup.mk'_surjective N,
      QuotientGroup.ker_mk' N⟩

/-- The identity of an A-nilpotent π-group is an A-morphism, for the same A-central π-series
with the same quotients on both sides. -/
theorem isAMorphism_id (A : CommGroupSubcategory.{0, 0}) (π G : Type) [Group π] [Group G]
    [MulDistribMulAction π G] {H : ℕ → Subgroup G} {q : ℕ}
    (hH : Subgroup.IsACentralSeries A.Obj π H q) (S : ComplementaryLemmas.SeriesQuotients A H q) :
    (MonoidHom.id G).IsAMorphism A π S S := by
  refine ⟨fun _ _ => rfl, hH, hH, fun j _ => by simp, fun j => ⟨MonoidHom.id _, A.id_mem _, ?_⟩⟩
  intro g k hgk
  rw [show g = k from Subtype.ext hgk]
  rfl

/-- A-morphisms compose, when the series and quotients in the middle agree. -/
theorem isAMorphism_comp {A : CommGroupSubcategory.{0, 0}} {π G K L : Type} [Group π] [Group G]
    [Group K] [Group L] [MulDistribMulAction π G] [MulDistribMulAction π K]
    [MulDistribMulAction π L] {HG : ℕ → Subgroup G} {HK : ℕ → Subgroup K} {HL : ℕ → Subgroup L}
    {q : ℕ} {S : ComplementaryLemmas.SeriesQuotients A HG q} {T : ComplementaryLemmas.SeriesQuotients A HK q}
    {R : ComplementaryLemmas.SeriesQuotients A HL q} {f : G →* K} {g : K →* L}
    (hf : f.IsAMorphism A π S T) (hg : g.IsAMorphism A π T R) :
    (g.comp f).IsAMorphism A π S R := by
  obtain ⟨hf₁, hf₂, -, hf₃, hf₄⟩ := hf
  obtain ⟨hg₁, -, hg₂, hg₃, hg₄⟩ := hg
  refine ⟨fun σ x => ?_, hf₂, hg₂, fun j hj => ?_, fun j => ?_⟩
  · rw [MonoidHom.comp_apply, hf₁, hg₁, MonoidHom.comp_apply]
  · rw [← Subgroup.map_map]
    exact (Subgroup.map_mono (hf₃ j hj)).trans (hg₃ j hj)
  · obtain ⟨φ, hφ, h₁⟩ := hf₄ j
    obtain ⟨ψ, hψ, h₂⟩ := hg₄ j
    refine ⟨ψ.comp φ, A.comp_mem hφ hψ, fun x y hxy => ?_⟩
    have hx : f x ∈ HK j := hf₃ j j.2.le ⟨x, x.2, rfl⟩
    rw [MonoidHom.comp_apply, h₁ x ⟨f x, hx⟩ rfl]
    exact h₂ ⟨f x, hx⟩ y hxy

/-- The projection `ℤ/2 × ℤ/2 → ℤ/2` onto the first factor. -/
abbrev fstV4 : V4 →* C2 := AddMonoidHom.toMultiplicative (AddMonoidHom.fst (ZMod 2) (ZMod 2))

/-- Non-instance: with `π = ℤ` acting on `ℤ/2 × ℤ/2` by the swap and trivially on `ℤ/2`, the first
projection is not an A-morphism (`A` = all abelian groups and homomorphisms), for any series,
because it is not π-equivariant; it would otherwise be one, for the series `V ⊇ Δ ⊇ 1` and
`ℤ/2 ⊇ ℤ/2 ⊇ 1`. -/
theorem not_isAMorphism_fstV4 {HG : ℕ → Subgroup V4} {HK : ℕ → Subgroup C2} {q : ℕ}
    (S : ComplementaryLemmas.SeriesQuotients allAbCat HG q)
    (T : ComplementaryLemmas.SeriesQuotients allAbCat HK q) :
    ¬ fstV4.IsAMorphism allAbCat (Multiplicative ℤ) S T := by
  rintro ⟨h, -⟩
  exact absurd (h (Multiplicative.ofAdd 1) (Multiplicative.ofAdd (1, 0))) (by decide)

/-- The category of all abelian groups whose maps are the isomorphisms. -/
def isoCat : CommGroupSubcategory.{0, 0} where
  Str _ _ := Unit
  Hom _ _ f := Function.Bijective f
  id_mem _ := Function.bijective_id
  comp_mem hf hg := hg.comp hf

/-- Non-instance: for `A` = abelian groups with isomorphisms only, the trivial endomorphism of
`ℤ/2` (conjugation action) is not an A-morphism, for any series: at the step where the generator
leaves the series of the source, the induced map kills a nonzero class, so it is not injective. Only
the requirement that the induced maps lie in `A` refutes it (compare `isAMorphism_one_allAbCat`). -/
theorem not_isAMorphism_one_isoCat {HG HK : ℕ → Subgroup C2} {q : ℕ}
    (S : ComplementaryLemmas.SeriesQuotients isoCat HG q) (T : ComplementaryLemmas.SeriesQuotients isoCat HK q) :
    ¬ (1 : C2 →* C2).IsAMorphism isoCat (ConjAct C2) S T := by
  rintro ⟨-, hG, -, hmap, hq⟩
  set a : C2 := Multiplicative.ofAdd 1
  have ha0 : a ∈ HG 0 := hG.zero_eq_top ▸ Subgroup.mem_top a
  have haq : a ∉ HG q := by
    rw [hG.length_eq_bot, Subgroup.mem_bot]; decide
  have step : ∀ n, a ∉ HG n → ∃ j < n, a ∈ HG j ∧ a ∉ HG (j + 1) := by
    intro n
    induction n with
    | zero => exact fun h => absurd ha0 h
    | succ n ih =>
      intro hn
      by_cases h : a ∈ HG n
      · exact ⟨n, Nat.lt_succ_self n, h, hn⟩
      · obtain ⟨j, hj, h1, h2⟩ := ih h
        exact ⟨j, Nat.lt_succ_of_lt hj, h1, h2⟩
  obtain ⟨j, hj, hin, hout⟩ := step q haq
  obtain ⟨φ, hφ, hcomm⟩ := hq ⟨j, hj⟩
  have h1 : (1 : C2) ∈ HK j := one_mem _
  have h : φ (S.proj ⟨j, hj⟩ ⟨a, hin⟩) = φ 1 := by
    rw [hcomm ⟨a, hin⟩ ⟨1, h1⟩ rfl, map_one φ]
    exact map_one (T.proj ⟨j, hj⟩)
  have hk : (⟨a, hin⟩ : HG j) ∈ (S.proj ⟨j, hj⟩).ker := hφ.1 h
  rw [S.ker_proj ⟨j, hj⟩, Subgroup.mem_subgroupOf] at hk
  exact hout hk

/-- The quotient of the series `G ⊇ 1` of an abelian group `G`, with a structure of `A` on
`G`. -/
def twoStepQuotients {A : CommGroupSubcategory.{0, 0}} {G : Type} [CommGroup G] (s : A.Str G) :
    ComplementaryLemmas.SeriesQuotients A (stepSeries G) 1 where
  carrier _ := G
  str _ := s
  proj j := (stepSeries G j).subtype
  proj_surjective j g := by
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact ⟨⟨g, Subgroup.mem_top g⟩, rfl⟩
  ker_proj j := by
    obtain rfl : j = 0 := Subsingleton.elim _ _
    simp only [stepSeries, Subgroup.bot_subgroupOf]
    exact (MonoidHom.ker_eq_bot_iff _).mpr Subtype.val_injective

/-- For abelian groups with trivial action and the series `G ⊇ 1`, `K ⊇ 1`, an A-morphism is
a map of `A`. -/
theorem isAMorphism_twoStep_iff {A : CommGroupSubcategory.{0, 0}} {π G K : Type} [Group π]
    [CommGroup G] [CommGroup K] [MulDistribMulAction π G] [MulDistribMulAction π K]
    (hG : ∀ (σ : π) (g : G), σ • g = g) (hK : ∀ (σ : π) (g : K), σ • g = g) (s : A.Str G)
    (t : A.Str K) (f : G →* K) :
    f.IsAMorphism A π (twoStepQuotients s) (twoStepQuotients t) ↔ A.Hom s t f := by
  constructor
  · rintro ⟨-, -, -, -, h⟩
    obtain ⟨φ, hφ, hf⟩ := h 0
    have : φ = f := MonoidHom.ext fun g =>
      hf ⟨g, Subgroup.mem_top g⟩ ⟨f g, Subgroup.mem_top _⟩ rfl
    exact this ▸ hφ
  · intro hf
    refine ⟨fun σ g => by rw [hG, hK], twoStep ⟨s⟩ hG, twoStep ⟨t⟩ hK, fun j hj => ?_, fun j =>
      ⟨f, hf, fun g k hgk => hgk⟩⟩
    match j, hj with
    | 0, _ => exact le_top
    | 1, _ => simp [stepSeries]

/-- Test (positive counterpart of `not_isAMorphism_one_isoCat`): for `A` = all abelian groups
and homomorphisms, the trivial endomorphism of `ℤ/2` (conjugation action) is an A-morphism, for
the series `ℤ/2 ⊇ 1` on both sides and the zero map on the quotient. -/
theorem isAMorphism_one_allAbCat : (1 : C2 →* C2).IsAMorphism allAbCat (ConjAct C2)
    (twoStepQuotients ()) (twoStepQuotients ()) :=
  (isAMorphism_twoStep_iff conjAct_c2 conjAct_c2 _ _ _).2 trivial

/-- The category of complex vector spaces and complex linear maps. -/
def complexCat : CommGroupSubcategory.{0, 0} where
  Str M _ := Module ℂ (Additive M)
  Hom s t f := @IsLinearMap ℂ _ _ _ _ _ s t (MonoidHom.toAdditive f)
  id_mem s := @IsLinearMap.mk _ _ _ _ _ _ s s _ (fun _ _ => rfl) fun _ _ => rfl
  comp_mem {_ _ _ _ _ _ s t r f g} hf hg := @IsLinearMap.mk _ _ _ _ _ _ s r _
    (map_add (MonoidHom.toAdditive (g.comp f))) fun c m =>
      (congrArg (MonoidHom.toAdditive g) (@IsLinearMap.map_smul _ _ _ _ _ _ s t _ hf c m)).trans
        (@IsLinearMap.map_smul _ _ _ _ _ _ t r _ hg c _)

/-- Complex conjugation, as an automorphism of the additive group of `ℂ`. -/
abbrev conjC : Multiplicative ℂ →* Multiplicative ℂ :=
  AddMonoidHom.toMultiplicative (starRingEnd ℂ).toAddMonoidHom

/-- The usual complex vector space `ℂ`. -/
abbrev lineC : complexCat.Str (Multiplicative ℂ) := inferInstanceAs (Module ℂ ℂ)

/-- The conjugate complex vector space, `z · m = z̄ m`. -/
abbrev conjLineC : complexCat.Str (Multiplicative ℂ) :=
  letI : Module ℂ (Additive (Multiplicative ℂ)) := lineC
  Module.compHom _ (starRingEnd ℂ)

theorem conjAct_multiplicative_complex (σ : ConjAct (Multiplicative ℂ)) (g : Multiplicative ℂ) :
    σ • g = g := by
  rw [ConjAct.smul_def, mul_comm, inv_mul_cancel_left]

/-- Non-instance: complex conjugation of the complex line `ℂ` is not a morphism for `A` = complex
vector spaces, although it is an automorphism of the group `ℂ`. -/
theorem not_isAMorphism_conj : ¬ conjC.IsAMorphism complexCat (ConjAct (Multiplicative ℂ))
    (twoStepQuotients lineC) (twoStepQuotients lineC) := by
  rw [isAMorphism_twoStep_iff conjAct_multiplicative_complex conjAct_multiplicative_complex]
  intro h
  have h1 : (starRingEnd ℂ) (Complex.I * 1) = Complex.I * (starRingEnd ℂ) 1 :=
    @IsLinearMap.map_smul _ _ _ _ _ _ lineC lineC _ h Complex.I (Additive.ofMul (.ofAdd 1))
  have h2 := congrArg Complex.im h1
  norm_num at h2

/-- Complex conjugation is a morphism from the conjugate of the complex line `ℂ` to `ℂ`: it
is linear for the structures that its source and target are given. -/
theorem isAMorphism_conj : conjC.IsAMorphism complexCat (ConjAct (Multiplicative ℂ))
    (twoStepQuotients conjLineC) (twoStepQuotients lineC) :=
  (isAMorphism_twoStep_iff conjAct_multiplicative_complex conjAct_multiplicative_complex _ _ _).2
    (@IsLinearMap.mk _ _ _ _ _ _ conjLineC lineC _ (map_add (starRingEnd ℂ)) fun c m =>
      (map_mul (starRingEnd ℂ) ((starRingEnd ℂ) c) m).trans
        (congrArg (· * (starRingEnd ℂ) m) (Complex.conj_conj c)))

/-- The condition on `K / L` to lie in `A` only depends on `K` and `L`. -/
theorem quotient_congr {A : ∀ (M : Type) [CommGroup M], Prop} {G : Type} [Group G]
    {K L K' L' : Subgroup G} (hK : K' = K) (hL : L' = L) (h : ∃ (M : Type) (_ : CommGroup M)
      (p : K →* M), A M ∧ Function.Surjective p ∧ p.ker = L.subgroupOf K) :
    ∃ (M : Type) (_ : CommGroup M) (p : K' →* M),
      A M ∧ Function.Surjective p ∧ p.ker = L'.subgroupOf K' := by
  subst hK hL
  exact h

/-- If `A` contains the trivial group, it contains `K / K`. -/
theorem quotient_self {A : ∀ (M : Type) [CommGroup M], Prop} (hA : A PUnit) {G : Type} [Group G]
    {K L : Subgroup G} (hK : K = L) : ∃ (M : Type) (_ : CommGroup M) (p : K →* M),
      A M ∧ Function.Surjective p ∧ p.ker = L.subgroupOf K :=
  ⟨PUnit, inferInstance, 1, hA, fun _ => ⟨1, rfl⟩, by
    rw [MonoidHom.ker_one, ← hK, Subgroup.subgroupOf_self]⟩

/-- An A-central π-series of length `p` followed by `r` repetitions of the trivial group. -/
theorem padAfter {A : ∀ (M : Type) [CommGroup M], Prop} (hA : A PUnit) {π G : Type} [Group π]
    [Group G] [MulDistribMulAction π G] {H : ℕ → Subgroup G} {p : ℕ}
    (hH : Subgroup.IsACentralSeries A π H p) (r : ℕ) :
    Subgroup.IsACentralSeries A π (fun j => H (min j p)) (p + r) := by
  have hlt : ∀ {j}, j < p → min j p = j ∧ min (j + 1) p = j + 1 := by omega
  have hle : ∀ {j}, ¬ j < p → min j p = p ∧ min (j + 1) p = p := by omega
  refine ⟨by simp [hH.zero_eq_top], by simp [hH.length_eq_bot], fun j _ => ?_, fun j _ => ?_,
    fun j _ σ g hg => hH.smul_mem _ (min_le_right j p) σ g hg, fun j _ => ?_, fun j _ => ?_⟩
  all_goals by_cases h : j < p
  · simpa only [hlt h] using hH.succ_le j h
  · simp only [hle h, le_refl]
  · simpa only [hlt h] using hH.commutator_mem j h
  · simp [hle h, hH.length_eq_bot, Subgroup.mem_bot]
  · simpa only [hlt h] using hH.smul_mul_inv_mem j h
  · simp [hle h, hH.length_eq_bot, Subgroup.mem_bot]
  · exact quotient_congr (by rw [(hlt h).1]) (by rw [(hlt h).2]) (hH.quotient_mem j h)
  · exact quotient_self hA (by rw [(hle h).1, (hle h).2])

/-- An A-central π-series after `p` repetitions of the whole group. -/
theorem padBefore {A : ∀ (M : Type) [CommGroup M], Prop} (hA : A PUnit) {π G : Type} [Group π]
    [Group G] [MulDistribMulAction π G] {H : ℕ → Subgroup G} {r : ℕ}
    (hH : Subgroup.IsACentralSeries A π H r) (p : ℕ) :
    Subgroup.IsACentralSeries A π (fun j => H (j - p)) (p + r) := by
  have hlt : ∀ {j}, j < p → j - p = 0 ∧ j + 1 - p = 0 := by omega
  have hle : ∀ {j}, ¬ j < p → j < p + r → j + 1 - p = j - p + 1 ∧ j - p < r := by omega
  refine ⟨by simp [hH.zero_eq_top], by simp [hH.length_eq_bot], fun j hj => ?_, fun j hj => ?_,
    fun j hj σ g hg => hH.smul_mem _ (by omega) σ g hg, fun j hj => ?_, fun j hj => ?_⟩
  all_goals by_cases h : j < p
  · simp only [hlt h, le_refl]
  · simpa only [hle h hj] using hH.succ_le _ (hle h hj).2
  · simp [hlt h, hH.zero_eq_top]
  · simpa only [hle h hj] using hH.commutator_mem _ (hle h hj).2
  · simp [hlt h, hH.zero_eq_top]
  · simpa only [hle h hj] using hH.smul_mul_inv_mem _ (hle h hj).2
  · exact quotient_self hA (by rw [(hlt h).1, (hlt h).2])
  · exact quotient_congr rfl (by rw [(hle h hj).1]) (hH.quotient_mem _ (hle h hj).2)

/-- The quotients of an A-central π-series can be given as objects of `A`. -/
theorem nonempty_seriesQuotients {A : CommGroupSubcategory.{0, 0}} {π G : Type} [Group π]
    [Group G] [MulDistribMulAction π G] {H : ℕ → Subgroup G} {q : ℕ}
    (hH : Subgroup.IsACentralSeries A.Obj π H q) :
    Nonempty (ComplementaryLemmas.SeriesQuotients A H q) := by
  choose M i p hM hs hk using fun j : Fin q => hH.quotient_mem j j.2
  exact ⟨⟨M, fun j => (hM j).some, p, hs, hk⟩⟩

/-- The condition printed in the source, that *some* A-central π-series of the two groups serve,
holds for every π-equivariant homomorphism of A-nilpotent π-groups as soon as the trivial group and
the trivial homomorphisms belong to `A`: let the series of the target begin where that of the source
ends. So `MonoidHom.IsAMorphism` has the series as data. -/
theorem exists_isAMorphism {A : CommGroupSubcategory.{0, 0}} (hA : A.Obj PUnit)
    (h1 : ∀ {M N : Type} [CommGroup M] [CommGroup N] (s : A.Str M) (t : A.Str N), A.Hom s t 1)
    {π G K : Type} [Group π] [Group G] [Group K] [MulDistribMulAction π G]
    [MulDistribMulAction π K] (hG : IsANilpotent A.Obj π G) (hK : IsANilpotent A.Obj π K)
    (f : G →* K) (hf : ∀ (σ : π) (g : G), f (σ • g) = σ • f g) :
    ∃ (HG : ℕ → Subgroup G) (HK : ℕ → Subgroup K) (q : ℕ)
      (S : ComplementaryLemmas.SeriesQuotients A HG q) (T : ComplementaryLemmas.SeriesQuotients A HK q),
      f.IsAMorphism A π S T := by
  obtain ⟨H, p, hH⟩ := hG
  obtain ⟨L, r, hL⟩ := hK
  obtain ⟨S⟩ := nonempty_seriesQuotients (padAfter hA hH r)
  obtain ⟨T⟩ := nonempty_seriesQuotients (padBefore hA hL p)
  refine ⟨_, _, _, S, T, hf, padAfter hA hH r, padBefore hA hL p, fun j _ => ?_, fun j =>
    ⟨1, h1 _ _, fun g k hgk => ?_⟩⟩
  · rcases le_total j p with h | h
    · simp [Nat.sub_eq_zero_of_le h, hL.zero_eq_top]
    · simp [min_eq_right h, hH.length_eq_bot]
  · have hk : k ∈ (T.proj j).ker := by
      rw [T.ker_proj, Subgroup.mem_subgroupOf]
      rcases Nat.lt_or_ge j p with h | h
      · have h0 : (j : ℕ) + 1 - p = 0 := by omega
        simp [h0, hL.zero_eq_top]
      · have hg : (g : G) ∈ H (min j p) := g.2
        rw [min_eq_right h, hH.length_eq_bot, Subgroup.mem_bot] at hg
        rw [← hgk, hg, map_one]
        exact one_mem _
    exact (MonoidHom.mem_ker.1 hk).symm

/-- The swap automorphism of `ℤ/2 × ℤ/2` through which `π = ℤ` acts. -/
abbrev swapV4 : MulAut V4 := AddEquiv.toMultiplicative AddEquiv.prodComm

theorem swapV4_sq : swapV4 ^ 2 = 1 := by
  ext x <;> rfl

/-- Every `σ ∈ π = ℤ` acts on `V4` either trivially or by the swap. -/
theorem smul_v4_cases (σ : Multiplicative ℤ) (g : V4) : σ • g = g ∨ σ • g = swapV4 g := by
  have h : σ • g = (swapV4 ^ (Multiplicative.toAdd σ % ((2 : ℕ) : ℤ))) g := by
    rw [← zpow_eq_zpow_emod' _ swapV4_sq]
    rfl
  rw [h]
  rcases Int.emod_two_eq_zero_or_one (Multiplicative.toAdd σ) with h2 | h2
  · left
    simp [h2]
  · right
    simp [h2]

/-- The diagonal `Δ = {(a, a)}` of `ℤ/2 × ℤ/2`. -/
def diagV4 : Subgroup V4 where
  carrier := {x | (Multiplicative.toAdd x).1 = (Multiplicative.toAdd x).2}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, toAdd_mul, Prod.fst_add, Prod.snd_add] at *
    rw [ha, hb]
  one_mem' := rfl
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq, toAdd_inv, Prod.fst_neg, Prod.snd_neg] at *
    rw [ha]

theorem swapV4_of_mem_diag {g : V4} (hg : g ∈ diagV4) : swapV4 g = g := by
  obtain ⟨a, b⟩ := g
  change a = b at hg
  subst hg
  rfl

/-- The series `ℤ/2 × ℤ/2 ⊇ Δ ⊇ 1 ⊇ 1 ⊇ ⋯`. -/
def v4Series : ℕ → Subgroup V4
  | 0 => ⊤
  | 1 => diagV4
  | _ + 2 => ⊥

/-- The sum map `ℤ/2 × ℤ/2 → ℤ/2`, `(a, b) ↦ a + b`, with kernel `Δ`. -/
abbrev sumV4 : V4 →* C2 :=
  AddMonoidHom.toMultiplicative ((AddMonoidHom.id (ZMod 2)).coprod (AddMonoidHom.id (ZMod 2)))

/-- Test (inhabitant): `π = ℤ` acting on `ℤ/2 × ℤ/2` by the swap is a nilpotent π-group, via the
Ab-central π-series `ℤ/2 × ℤ/2 ⊇ Δ ⊇ 1` of length `2`; both quotients are `ℤ/2`, and the swap
acts trivially on each although not on the group. -/
example : Subgroup.IsACentralSeries allAb (Multiplicative ℤ) v4Series 2 where
  zero_eq_top := rfl
  length_eq_bot := rfl
  succ_le j hj := by
    match j, hj with
    | 0, _ => exact le_top
    | 1, _ => exact bot_le
  commutator_mem j _ g _ x := by
    rw [mul_comm g x, mul_inv_cancel_right, mul_inv_cancel]
    exact one_mem _
  smul_mem j hj σ g hg := by
    match j, hj with
    | 0, _ => exact Subgroup.mem_top _
    | 1, _ =>
      rcases smul_v4_cases σ g with h | h <;> rw [h]
      · exact hg
      · rwa [swapV4_of_mem_diag hg]
    | 2, _ => rw [(Subgroup.mem_bot.mp hg), smul_one]; exact one_mem _
  smul_mul_inv_mem j hj σ g hg := by
    match j, hj with
    | 0, _ =>
      rcases smul_v4_cases σ g with h | h <;> rw [h]
      · rw [mul_inv_cancel]; exact one_mem _
      · obtain ⟨a, b⟩ := g
        change b + -a = a + -b
        exact (by decide : ∀ a b : ZMod 2, b + -a = a + -b) a b
    | 1, _ =>
      rcases smul_v4_cases σ g with h | h <;> rw [h]
      · rw [mul_inv_cancel]; exact one_mem _
      · rw [swapV4_of_mem_diag hg, mul_inv_cancel]; exact one_mem _
  quotient_mem j hj := by
    match j, hj with
    | 0, _ =>
      refine ⟨C2, inferInstance, sumV4.comp (⊤ : Subgroup V4).subtype, trivial,
        fun c => ⟨⟨Multiplicative.ofAdd (Multiplicative.toAdd c, 0), Subgroup.mem_top _⟩, ?_⟩, ?_⟩
      · change Multiplicative.toAdd c + 0 = Multiplicative.toAdd c
        rw [add_zero]
      · ext ⟨⟨a, b⟩, _⟩
        rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
        change a + b = 0 ↔ a = b
        exact (by decide : ∀ a b : ZMod 2, a + b = 0 ↔ a = b) a b
    | 1, _ =>
      refine ⟨C2, inferInstance, fstV4.comp (v4Series 1).subtype, trivial,
        fun c => ⟨⟨Multiplicative.ofAdd (Multiplicative.toAdd c, Multiplicative.toAdd c), rfl⟩,
          rfl⟩, ?_⟩
      ext ⟨⟨a, b⟩, hab⟩
      change a = b at hab
      subst hab
      rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
      change a = 0 ↔ Multiplicative.ofAdd (a, a) ∈ (⊥ : Subgroup V4)
      rw [Subgroup.mem_bot]
      exact (by decide : ∀ a : ZMod 2, a = 0 ↔ Multiplicative.ofAdd (a, a) = (1 : V4)) a

/-- Inhabitant: `π = ℤ` acting on the Klein four-group `ℤ/2 × ℤ/2` by the coordinate swap; the
series `ℤ/2 × ℤ/2 ⊇ Δ ⊇ 1` (`Δ` the diagonal) is an Ab-central π-series of length `2`. Both
quotients are `ℤ/2` (via the sum map and the first coordinate), and the swap acts trivially on
each although not on the group. The named form of the `example` above.
Catalogue: ht-def-a-central-series-and-a-nilpotent-group. -/
theorem kleinSwap_prepWitness :
    Subgroup.IsACentralSeries allAb (Multiplicative ℤ) v4Series 2 where
  zero_eq_top := rfl
  length_eq_bot := rfl
  succ_le j hj := by
    match j, hj with
    | 0, _ => exact le_top
    | 1, _ => exact bot_le
  commutator_mem j _ g _ x := by
    rw [mul_comm g x, mul_inv_cancel_right, mul_inv_cancel]
    exact one_mem _
  smul_mem j hj σ g hg := by
    match j, hj with
    | 0, _ => exact Subgroup.mem_top _
    | 1, _ =>
      rcases smul_v4_cases σ g with h | h <;> rw [h]
      · exact hg
      · rwa [swapV4_of_mem_diag hg]
    | 2, _ => rw [(Subgroup.mem_bot.mp hg), smul_one]; exact one_mem _
  smul_mul_inv_mem j hj σ g hg := by
    match j, hj with
    | 0, _ =>
      rcases smul_v4_cases σ g with h | h <;> rw [h]
      · rw [mul_inv_cancel]; exact one_mem _
      · obtain ⟨a, b⟩ := g
        change b + -a = a + -b
        exact (by decide : ∀ a b : ZMod 2, b + -a = a + -b) a b
    | 1, _ =>
      rcases smul_v4_cases σ g with h | h <;> rw [h]
      · rw [mul_inv_cancel]; exact one_mem _
      · rw [swapV4_of_mem_diag hg, mul_inv_cancel]; exact one_mem _
  quotient_mem j hj := by
    match j, hj with
    | 0, _ =>
      refine ⟨C2, inferInstance, sumV4.comp (⊤ : Subgroup V4).subtype, trivial,
        fun c => ⟨⟨Multiplicative.ofAdd (Multiplicative.toAdd c, 0), Subgroup.mem_top _⟩, ?_⟩, ?_⟩
      · change Multiplicative.toAdd c + 0 = Multiplicative.toAdd c
        rw [add_zero]
      · ext ⟨⟨a, b⟩, _⟩
        rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
        change a + b = 0 ↔ a = b
        exact (by decide : ∀ a b : ZMod 2, a + b = 0 ↔ a = b) a b
    | 1, _ =>
      refine ⟨C2, inferInstance, fstV4.comp (v4Series 1).subtype, trivial,
        fun c => ⟨⟨Multiplicative.ofAdd (Multiplicative.toAdd c, Multiplicative.toAdd c), rfl⟩,
          rfl⟩, ?_⟩
      ext ⟨⟨a, b⟩, hab⟩
      change a = b at hab
      subst hab
      rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
      change a = 0 ↔ Multiplicative.ofAdd (a, a) ∈ (⊥ : Subgroup V4)
      rw [Subgroup.mem_bot]
      exact (by decide : ∀ a : ZMod 2, a = 0 ↔ Multiplicative.ofAdd (a, a) = (1 : V4)) a

/-- Agreement: a π-group in the source's sense (a homomorphism `π → Aut G`) is exactly a
`MulDistribMulAction π G`: every homomorphism `φ : π →* MulAut G` is `toMulAut` of an action
(`σ • g = φ σ g`), and for every action `toMulAut π G σ` is the automorphism `g ↦ σ • g`, so the
action and its homomorphism determine each other.
Catalogue: ht-def-group-2. -/
theorem mulDistribMulAction_agreement (π G : Type*) [Group π] [Group G] :
    (∀ φ : π →* MulAut G, ∃ _ : MulDistribMulAction π G,
        MulDistribMulAction.toMulAut π G = φ ∧ ∀ (σ : π) (g : G), σ • g = φ σ g) ∧
      ∀ [MulDistribMulAction π G] (σ : π) (g : G),
        MulDistribMulAction.toMulAut π G σ g = σ • g :=
  ⟨fun φ => ⟨MulDistribMulAction.compHom G φ,
      MonoidHom.ext fun _ => MulEquiv.ext fun _ => rfl, fun _ _ => rfl⟩,
    fun _ _ => rfl⟩

end PiGroupSanity
