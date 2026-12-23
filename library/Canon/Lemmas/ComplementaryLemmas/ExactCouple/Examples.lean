import Canon.AlgebraicTopology.AdamsSpectralSequence.Basic.CoupleMap
import Canon.AlgebraicTopology.AdamsSpectralSequence.Sphere

/-!
# Examples of exact couples

The Adams couples of wedges of suspensions of `HF₂` and of `HZ`, the reduction `HZ → HF₂`, and the
couple of `X ∨ ΣᵏX` for the couple of `X`.
-/

universe w

noncomputable section

open CategoryTheory

namespace TmfAdams.CofiberSanity

/-- The subgroup `⊤` of `G` where `p` holds, `⊥` elsewhere. -/
def supp (G : Type) [AddCommGroup G] (p : Prop) [Decidable p] : AddSubgroup G :=
  if p then ⊤ else ⊥

/-- Membership in `supp G p`: `p` holds or the element is `0`. -/
theorem mem_supp {G : Type} [AddCommGroup G] {p : Prop} [Decidable p] {x : G} :
    x ∈ supp G p ↔ p ∨ x = 0 := by
  unfold supp
  split_ifs with h <;> simp only [AddSubgroup.mem_top, AddSubgroup.mem_bot, h, true_or, false_or]

/-- `i` of the couple of `⋁_{σ n} Σ^{-n} HF₂`: the inclusion `D^{s+1,n} ⊆ D^{s,n}`. -/
def emI (σ : ℤ → Prop) [DecidablePred σ] (s₀ s₁ : ℤ) (h : s₀ + 1 = s₁) (n : ℤ) :
    supp (ZMod 2) (s₁ ≤ 0 ∧ σ n) →+ supp (ZMod 2) (s₀ ≤ 0 ∧ σ n) where
  toFun x := ⟨x.1, by
    rcases mem_supp.1 x.2 with hx | hx
    · exact mem_supp.2 (.inl ⟨by omega, hx.2⟩)
    · exact mem_supp.2 (.inr hx)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- `j` of the couple of `⋁_{σ n} Σ^{-n} HF₂`: the identity `D^{0,n} → E^{0,n}`, `0` for
`s ≠ 0`. -/
def emJ (σ : ℤ → Prop) [DecidablePred σ] (s n : ℤ) :
    supp (ZMod 2) (s ≤ 0 ∧ σ n) →+ supp (ZMod 2) (s = 0 ∧ σ n) where
  toFun x := ⟨if s = 0 then x.1 else 0, by
    split_ifs with hs
    · rcases mem_supp.1 x.2 with hx | hx
      · exact mem_supp.2 (.inl ⟨hs, hx.2⟩)
      · exact mem_supp.2 (.inr hx)
    · exact zero_mem _⟩
  map_zero' := by ext; simp only [ZeroMemClass.coe_zero, ite_self]
  map_add' x y := by
    ext; split_ifs <;> simp only [AddSubgroup.coe_add, AddMemClass.mk_add_mk, add_zero]

/-- The Adams couple of the wedge `⋁_{σ n} Σ^{-n} HF₂` (one `HF₂` in each stem `-n` with `σ n`):
`Y_0 = K_0` the wedge, `Y_s = 0` for `s ≥ 1`, `Y_s = Y_0`, `K_s = 0` for `s < 0`. So
`D^{s,n} = 𝔽₂` (`s ≤ 0`, `σ n`), `E^{0,n} = 𝔽₂` (`σ n`), all other groups `0`; `k = 0`. For
`σ n ↔ n = 0` it is the couple of `HF₂ = HZ/2`. -/
def emCouple (σ : ℤ → Prop) [DecidablePred σ] : ExactCouple.{0} where
  D s n := AddCommGrpCat.of (supp (ZMod 2) (s ≤ 0 ∧ σ n))
  E s n := AddCommGrpCat.of (supp (ZMod 2) (s = 0 ∧ σ n))
  i s₀ s₁ h n := AddCommGrpCat.ofHom (emI σ s₀ s₁ h n)
  j s n := AddCommGrpCat.ofHom (emJ σ s n)
  k _ _ _ _ _ _ := 0
  i_j s₀ s₁ h n := by
    ext x
    change (if s₀ = 0 then x.1 else 0) = 0
    split_ifs with hs
    · rcases mem_supp.1 x.2 with hx | hx
      · omega
      · exact hx
    · rfl
  j_k _ _ _ _ _ _ := Limits.comp_zero
  k_i _ _ _ _ _ _ := Limits.zero_comp
  exact_i_j s₀ s₁ h n := (ShortComplex.ab_exact_iff _).2 fun y hy => by
    change emJ σ s₀ n y = 0 at hy
    change ∃ x, emI σ s₀ s₁ h n x = y
    have hy' := congrArg Subtype.val hy
    change (if s₀ = 0 then y.1 else 0) = 0 at hy'
    by_cases hs : s₀ < 0
    · refine ⟨⟨y.1, ?_⟩, rfl⟩
      rcases mem_supp.1 y.2 with hy | hy
      · exact mem_supp.2 (.inl ⟨by omega, hy.2⟩)
      · exact mem_supp.2 (.inr hy)
    · refine ⟨0, Subtype.ext ?_⟩
      change 0 = y.1
      by_cases h0 : s₀ = 0
      · rw [if_pos h0] at hy'; exact hy'.symm
      · rcases mem_supp.1 y.2 with hy | hy
        · omega
        · exact hy.symm
  exact_j_k s₀ s₁ h n₀ n₁ h' := (ShortComplex.ab_exact_iff _).2 fun y _ => by
    change ∃ x, emJ σ s₀ n₀ x = y
    rcases mem_supp.1 y.2 with hy | hy
    · refine ⟨⟨y.1, mem_supp.2 (.inl ⟨hy.1.le, hy.2⟩)⟩, Subtype.ext ?_⟩
      change (if s₀ = 0 then y.1 else 0) = y.1
      rw [if_pos hy.1]
    · exact ⟨0, Subtype.ext (by rw [map_zero, hy]; rfl)⟩
  exact_k_i s₀ s₁ h n₀ n₁ h' := (ShortComplex.ab_exact_iff _).2 fun y hy => by
    change emI σ s₀ s₁ h n₁ y = 0 at hy
    have : y = 0 := Subtype.ext (congrArg Subtype.val hy : _)
    exact ⟨0, by rw [this]; rfl⟩

/-- Every `i` of `emCouple σ` is injective (an inclusion). -/
theorem emCouple_i_injective (σ : ℤ → Prop) [DecidablePred σ] (s₀ s₁ : ℤ) (h : s₀ + 1 = s₁)
    (n : ℤ) : Function.Injective ((emCouple σ).i s₀ s₁ h n).hom :=
  fun _ _ e => Subtype.ext (congrArg Subtype.val e :)

/-- If every `i` of a couple is injective, every `ker iᵐ` is `0`. -/
theorem kernelIter_eq_bot (X : ExactCouple.{0})
    (hX : ∀ s₀ s₁ h n, Function.Injective (X.i s₀ s₁ h n).hom) :
    ∀ (m : ℕ) (s n : ℤ), X.kernelIter m s n = ⊥
  | 0, _, _ => rfl
  | m + 1, s, n => by
    change (X.kernelIter m (s - 1) n).comap (X.i (s - 1) s _ n).hom = ⊥
    rw [kernelIter_eq_bot X hX m (s - 1) n, AddMonoidHom.comap_bot]
    exact (AddMonoidHom.ker_eq_bot_iff _).2 (hX _ _ _ _)

/-- If every `i` of a couple is injective, a class of `E_∞` of the form `[j y]` is `0`
only if `j y = 0`. -/
theorem j_eq_zero_of_toPageInfty_eq_zero (X : ExactCouple.{0})
    (hX : ∀ s₀ s₁ h n, Function.Injective (X.i s₀ s₁ h n).hom) {s n : ℤ} (y : X.D s n)
    (h : X.toPageInfty s n y = 0) : X.j s n y = 0 := by
  have h' := AddSubgroup.mem_addSubgroupOf.1 ((QuotientAddGroup.eq_zero_iff _).1 h)
  simp only [kernelIter_eq_bot X hX, AddSubgroup.map_bot, iSup_bot] at h'
  exact (AddSubgroup.mem_bot).1 h'

/-- `i` of the couple of `⋁_{σ n} Σ^{-n} HF₂` with its cells in Adams filtration `f`: the
inclusion `D^{s+1,n} ⊆ D^{s,n}`. -/
def emIAt (f : ℤ) (σ : ℤ → Prop) [DecidablePred σ] (s₀ s₁ : ℤ) (h : s₀ + 1 = s₁) (n : ℤ) :
    supp (ZMod 2) (s₁ ≤ f ∧ σ n) →+ supp (ZMod 2) (s₀ ≤ f ∧ σ n) where
  toFun x := ⟨x.1, by
    rcases mem_supp.1 x.2 with hx | hx
    · exact mem_supp.2 (.inl ⟨by omega, hx.2⟩)
    · exact mem_supp.2 (.inr hx)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- `j` of the couple of `⋁_{σ n} Σ^{-n} HF₂` in Adams filtration `f`: the identity
`D^{f,n} → E^{f,n}`, `0` for `s ≠ f`. -/
def emJAt (f : ℤ) (σ : ℤ → Prop) [DecidablePred σ] (s n : ℤ) :
    supp (ZMod 2) (s ≤ f ∧ σ n) →+ supp (ZMod 2) (s = f ∧ σ n) where
  toFun x := ⟨if s = f then x.1 else 0, by
    split_ifs with hs
    · rcases mem_supp.1 x.2 with hx | hx
      · exact mem_supp.2 (.inl ⟨hs, hx.2⟩)
      · exact mem_supp.2 (.inr hx)
    · exact zero_mem _⟩
  map_zero' := by ext; simp only [ZeroMemClass.coe_zero, ite_self]
  map_add' x y := by
    ext; split_ifs <;> simp only [AddSubgroup.coe_add, AddMemClass.mk_add_mk, add_zero]

/-- The couple of the tower `Y_s = ⋁_{σ n} Σ^{-n} HF₂` (`s ≤ f`), `Y_s = 0` (`s > f`), whose one
nonzero cofibre is `K_f = Y_f`: the wedge with its cells in Adams filtration `f`. So
`D^{s,n} = 𝔽₂` (`s ≤ f`, `σ n`), `E^{f,n} = 𝔽₂` (`σ n`), all other groups `0`; `k = 0`. -/
def emCoupleAt (f : ℤ) (σ : ℤ → Prop) [DecidablePred σ] : ExactCouple.{0} where
  D s n := AddCommGrpCat.of (supp (ZMod 2) (s ≤ f ∧ σ n))
  E s n := AddCommGrpCat.of (supp (ZMod 2) (s = f ∧ σ n))
  i s₀ s₁ h n := AddCommGrpCat.ofHom (emIAt f σ s₀ s₁ h n)
  j s n := AddCommGrpCat.ofHom (emJAt f σ s n)
  k _ _ _ _ _ _ := 0
  i_j s₀ s₁ h n := by
    ext x
    change (if s₀ = f then x.1 else 0) = 0
    split_ifs with hs
    · rcases mem_supp.1 x.2 with hx | hx
      · omega
      · exact hx
    · rfl
  j_k _ _ _ _ _ _ := Limits.comp_zero
  k_i _ _ _ _ _ _ := Limits.zero_comp
  exact_i_j s₀ s₁ h n := (ShortComplex.ab_exact_iff _).2 fun y hy => by
    change emJAt f σ s₀ n y = 0 at hy
    change ∃ x, emIAt f σ s₀ s₁ h n x = y
    have hy' := congrArg Subtype.val hy
    change (if s₀ = f then y.1 else 0) = 0 at hy'
    by_cases hs : s₀ < f
    · refine ⟨⟨y.1, ?_⟩, rfl⟩
      rcases mem_supp.1 y.2 with hy | hy
      · exact mem_supp.2 (.inl ⟨by omega, hy.2⟩)
      · exact mem_supp.2 (.inr hy)
    · refine ⟨0, Subtype.ext ?_⟩
      change 0 = y.1
      by_cases h0 : s₀ = f
      · rw [if_pos h0] at hy'; exact hy'.symm
      · rcases mem_supp.1 y.2 with hy | hy
        · omega
        · exact hy.symm
  exact_j_k s₀ s₁ h n₀ n₁ h' := (ShortComplex.ab_exact_iff _).2 fun y _ => by
    change ∃ x, emJAt f σ s₀ n₀ x = y
    rcases mem_supp.1 y.2 with hy | hy
    · refine ⟨⟨y.1, mem_supp.2 (.inl ⟨hy.1.le, hy.2⟩)⟩, Subtype.ext ?_⟩
      change (if s₀ = f then y.1 else 0) = y.1
      rw [if_pos hy.1]
    · exact ⟨0, Subtype.ext (by rw [map_zero, hy]; rfl)⟩
  exact_k_i s₀ s₁ h n₀ n₁ h' := (ShortComplex.ab_exact_iff _).2 fun y hy => by
    change emIAt f σ s₀ s₁ h n₁ y = 0 at hy
    have : y = 0 := Subtype.ext (congrArg Subtype.val hy : _)
    exact ⟨0, by rw [this]; rfl⟩

/-- Every `i` of `emCoupleAt f σ` is injective (an inclusion). -/
theorem emCoupleAt_i_injective (f : ℤ) (σ : ℤ → Prop) [DecidablePred σ] (s₀ s₁ : ℤ)
    (h : s₀ + 1 = s₁) (n : ℤ) : Function.Injective ((emCoupleAt f σ).i s₀ s₁ h n).hom :=
  fun _ _ e => Subtype.ext (congrArg Subtype.val e :)

/-- Every `iᵐ` of `emCoupleAt f σ` keeps the underlying element of `𝔽₂`. -/
theorem emCoupleAt_iIter_val (f : ℤ) (σ : ℤ → Prop) [DecidablePred σ] :
    ∀ (m : ℕ) (s t n : ℤ) (h : s + m = t) (y : (emCoupleAt f σ).D t n),
      (((emCoupleAt f σ).iIter m s t n h).hom y :
        supp (ZMod 2) (s ≤ f ∧ σ n)).1 = (y : supp (ZMod 2) (t ≤ f ∧ σ n)).1
  | 0, s, t, n, h, y => by
    obtain rfl : t = s := by omega
    simp only [ExactCouple.iIter, eqToHom_refl, AddCommGrpCat.hom_id, AddMonoidHom.id_apply]
  | m + 1, s, t, n, h, y => by
    rw [ExactCouple.iIter, AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply]
    exact emCoupleAt_iIter_val f σ m (s + 1) t n (by omega) y

/-- The multiplier of `Y_{s+1} → Y_s` in the Adams tower of `HZ`: `2` for `s ≥ 0`, `1` below. -/
def hzScalar (s : ℤ) : ℤ := if 0 ≤ s then 2 else 1

/-- `i` of the Adams couple of `HZ`: multiplication by `hzScalar s₀` on `π_{-n}`. -/
def hzI (s₀ n : ℤ) : supp ℤ (n = 0) →+ supp ℤ (n = 0) where
  toFun x := ⟨hzScalar s₀ • x.1, AddSubgroup.zsmul_mem _ x.2 _⟩
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [mul_add]

/-- `j` of the Adams couple of `HZ`: reduction mod `2` in filtration `s ≥ 0`. -/
def hzJ (s n : ℤ) : supp ℤ (n = 0) →+ supp (ZMod 2) (0 ≤ s ∧ n = 0) where
  toFun x := ⟨if 0 ≤ s then (x.1 : ZMod 2) else 0, by
    rcases mem_supp.1 x.2 with h | h
    · split_ifs with hs
      · exact mem_supp.2 (.inl ⟨hs, h⟩)
      · exact zero_mem _
    · split_ifs <;> simp [h]⟩
  map_zero' := by ext; simp
  map_add' x y := by ext; split_ifs <;> simp

theorem hzI_apply (s₀ n : ℤ) (x : supp ℤ (n = 0)) : (hzI s₀ n x).1 = hzScalar s₀ * x.1 := rfl

theorem hzJ_apply (s n : ℤ) (x : supp ℤ (n = 0)) :
    (hzJ s n x).1 = if 0 ≤ s then (x.1 : ZMod 2) else 0 := rfl

theorem hzScalar_ne_zero (s : ℤ) : hzScalar s ≠ 0 := by
  unfold hzScalar; split_ifs <;> decide

/-- The Adams couple of `HZ` at `p = 2`: `Y_s = HZ` with `Y_{s+1} → Y_s` multiplication by `2`
(`s ≥ 0`), `K_s = HF₂` (`s ≥ 0`), `Y_s = Y_0`, `K_s = 0` for `s < 0`. So `D^{s,0} = ℤ`,
`E^{s,0} = ℤ/2` (`s ≥ 0`, the classes `h₀ˢ`), all other groups `0`; `k = 0`. -/
def hzCouple : ExactCouple.{0} where
  D _ n := AddCommGrpCat.of (supp ℤ (n = 0))
  E s n := AddCommGrpCat.of (supp (ZMod 2) (0 ≤ s ∧ n = 0))
  i s₀ _ _ n := AddCommGrpCat.ofHom (hzI s₀ n)
  j s n := AddCommGrpCat.ofHom (hzJ s n)
  k _ _ _ _ _ _ := 0
  i_j s₀ s₁ h n := by
    ext x
    change (hzJ s₀ n (hzI s₀ n x)).1 = 0
    rw [hzJ_apply, hzI_apply, hzScalar]
    split_ifs
    · rw [Int.cast_mul, (ZMod.intCast_zmod_eq_zero_iff_dvd 2 2).2 dvd_rfl, zero_mul]
    · rfl
  j_k _ _ _ _ _ _ := Limits.comp_zero
  k_i _ _ _ _ _ _ := Limits.zero_comp
  exact_i_j s₀ s₁ h n := (ShortComplex.ab_exact_iff _).2 fun y hy => by
    change hzJ s₀ n y = 0 at hy
    change ∃ x, hzI s₀ n x = y
    have hy' := congrArg Subtype.val hy
    rw [hzJ_apply] at hy'
    by_cases hs : 0 ≤ s₀
    · rw [if_pos hs] at hy'
      obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 hy'
      refine ⟨⟨q, ?_⟩, Subtype.ext ?_⟩
      · rcases mem_supp.1 y.2 with h | h
        · exact mem_supp.2 (.inl h)
        · exact mem_supp.2 (.inr (by simpa [h] using hq))
      · rw [hzI_apply, hzScalar, if_pos hs]; exact hq.symm
    · exact ⟨y, Subtype.ext (by rw [hzI_apply, hzScalar, if_neg hs, one_mul])⟩
  exact_j_k s₀ s₁ h n₀ n₁ h' := (ShortComplex.ab_exact_iff _).2 fun y _ => by
    change ∃ x, hzJ s₀ n₀ x = y
    rcases mem_supp.1 y.2 with hy | hy
    · refine ⟨⟨(y.1.val : ℤ), mem_supp.2 (.inl hy.2)⟩, Subtype.ext ?_⟩
      rw [hzJ_apply, if_pos hy.1]
      simp
    · exact ⟨0, Subtype.ext (by rw [map_zero, hy]; rfl)⟩
  exact_k_i s₀ s₁ h n₀ n₁ h' := (ShortComplex.ab_exact_iff _).2 fun y hy => by
    change hzI s₀ n₁ y = 0 at hy
    have hy' := congrArg Subtype.val hy
    rw [hzI_apply] at hy'
    have : y = 0 := Subtype.ext ((mul_eq_zero.1 hy').resolve_left (hzScalar_ne_zero _))
    exact ⟨0, by rw [this]; rfl⟩

/-- The Adams couple of `HF₂ = HZ/2`. -/
abbrev hf2Couple : ExactCouple.{0} := emCouple (· = 0)

/-- The map `HZ → HF₂` on the `D`-terms of the Adams couples: reduction mod `2` in filtration
`s ≤ 0`, where the tower of `HF₂` is nonzero. -/
def reduceD (s n : ℤ) : supp ℤ (n = 0) →+ supp (ZMod 2) (s ≤ 0 ∧ n = 0) where
  toFun x := ⟨if s ≤ 0 then (x.1 : ZMod 2) else 0, by
    split_ifs with hs
    · rcases mem_supp.1 x.2 with h | h
      · exact mem_supp.2 (.inl ⟨hs, h⟩)
      · simp [h]
    · exact zero_mem _⟩
  map_zero' := by ext; simp
  map_add' x y := by ext; split_ifs <;> simp

/-- The map `HZ → HF₂` on the `E`-terms: the identity of `E^{0,0} = 𝔽₂`, `0` elsewhere. -/
def reduceE (s n : ℤ) : supp (ZMod 2) (0 ≤ s ∧ n = 0) →+ supp (ZMod 2) (s = 0 ∧ n = 0) where
  toFun x := ⟨if s = 0 then x.1 else 0, by
    split_ifs with hs
    · rcases mem_supp.1 x.2 with h | h
      · exact mem_supp.2 (.inl ⟨hs, h.2⟩)
      · exact mem_supp.2 (.inr h)
    · exact zero_mem _⟩
  map_zero' := by ext; simp
  map_add' x y := by ext; split_ifs <;> simp

/-- `reduceD` on the couples. -/
def hzToHf2D (s n : ℤ) : hzCouple.D s n ⟶ hf2Couple.D s n := AddCommGrpCat.ofHom (reduceD s n)

/-- `reduceE` on the couples. -/
def hzToHf2E (s n : ℤ) : hzCouple.E s n ⟶ hf2Couple.E s n := AddCommGrpCat.ofHom (reduceE s n)

theorem hzToHf2_i (s₀ s₁ : ℤ) (h : s₀ + 1 = s₁) (n : ℤ) :
    hzCouple.i s₀ s₁ h n ≫ hzToHf2D s₀ n = hzToHf2D s₁ n ≫ hf2Couple.i s₀ s₁ h n := by
  ext x
  apply Subtype.ext
  change (if s₀ ≤ 0 then ((hzScalar s₀ * x.1 : ℤ) : ZMod 2) else 0) =
    (if s₁ ≤ 0 then (x.1 : ZMod 2) else 0)
  unfold hzScalar
  by_cases h0 : s₀ < 0
  · rw [if_pos h0.le, if_neg (by omega), if_pos (by omega), one_mul]
  · rw [if_neg (show ¬ s₁ ≤ 0 by omega)]
    split_ifs with h1 h2
    · rw [Int.cast_mul, (ZMod.intCast_zmod_eq_zero_iff_dvd 2 2).2 dvd_rfl, zero_mul]
    · omega
    · rfl

theorem hzToHf2_j (s n : ℤ) :
    hzCouple.j s n ≫ hzToHf2E s n = hzToHf2D s n ≫ hf2Couple.j s n := by
  ext x
  apply Subtype.ext
  change (if s = 0 then (if 0 ≤ s then (x.1 : ZMod 2) else 0) else 0) =
    (if s = 0 then (if s ≤ 0 then (x.1 : ZMod 2) else 0) else 0)
  split_ifs <;> first | rfl | omega

theorem hzToHf2_k (s₀ s₁ : ℤ) (h : s₀ + 1 = s₁) (n₀ n₁ : ℤ) (h' : n₀ + 1 = n₁) :
    hzCouple.k s₀ s₁ h n₀ n₁ h' ≫ hzToHf2D s₁ n₁ = hzToHf2E s₀ n₀ ≫ hf2Couple.k s₀ s₁ h n₀ n₁ h' :=
  Limits.zero_comp.trans Limits.comp_zero.symm

end TmfAdams.CofiberSanity

namespace ComplementaryLemmas

open TmfAdams.CofiberSanity

/-- The map of exact couples of the reduction `HZ → HF₂`. -/
def hzReduction : CoupleMap hzCouple hf2Couple 0 where
  D s n m hm := hzToHf2D s n ≫ eqToHom (by rw [← hm, add_zero])
  E s n m hm := hzToHf2E s n ≫ eqToHom (by rw [← hm, add_zero])
  i_comp s₀ s₁ h n m hm := by
    obtain rfl : n = m := by omega
    simpa using hzToHf2_i s₀ s₁ h n
  j_comp s n m hm := by
    obtain rfl : n = m := by omega
    simpa using hzToHf2_j s n
  k_comp s₀ s₁ h n₀ n₁ hn m₀ m₁ hm h₀ h₁ := by
    obtain rfl : n₀ = m₀ := by omega
    obtain rfl : n₁ = m₁ := by omega
    simpa using hzToHf2_k s₀ s₁ h n₀ n₁ hn

/-- The zero map of exact couples. -/
def zeroCoupleMap (X Y : ExactCouple.{w}) (d : ℤ) : CoupleMap X Y d where
  D _ _ _ _ := 0
  E _ _ _ _ := 0
  i_comp _ _ _ _ _ _ := Limits.comp_zero.trans Limits.zero_comp.symm
  j_comp _ _ _ _ := Limits.comp_zero.trans Limits.zero_comp.symm
  k_comp _ _ _ _ _ _ _ _ _ _ _ := Limits.comp_zero.trans Limits.zero_comp.symm

/-- The zero map of exact couples acts by `0` on every page. -/
theorem zeroCoupleMap_page (X Y : ExactCouple.{w}) (d : ℤ) (r : ℕ+) (s n m : ℤ) (hm : n + d = m)
    (z : X.page r s n) : (zeroCoupleMap X Y d).page r s n m hm z = 0 := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective z
  exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_addSubgroupOf.2 (zero_mem _))

/-- The couple of `X ∨ ΣᵏX`, for the couple `X` of a spectrum: `D^{s,n}(X) × D^{s,n+k}(X)` and
`E^{s,n}(X) × E^{s,n+k}(X)`. -/
def splitCouple (X : ExactCouple.{w}) (k : ℤ) : ExactCouple.{w} where
  D s n := AddCommGrpCat.of (X.D s n × X.D s (n + k))
  E s n := AddCommGrpCat.of (X.E s n × X.E s (n + k))
  i s₀ s₁ h n := AddCommGrpCat.ofHom ((X.i s₀ s₁ h n).hom.prodMap (X.i s₀ s₁ h (n + k)).hom)
  j s n := AddCommGrpCat.ofHom ((X.j s n).hom.prodMap (X.j s (n + k)).hom)
  k s₀ s₁ h n₀ n₁ h' := AddCommGrpCat.ofHom
    ((X.k s₀ s₁ h n₀ n₁ h').hom.prodMap (X.k s₀ s₁ h (n₀ + k) (n₁ + k) (by omega)).hom)
  i_j s₀ s₁ h n := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x =>
    Prod.ext (ConcreteCategory.congr_hom (X.i_j s₀ s₁ h n) x.1)
      (ConcreteCategory.congr_hom (X.i_j s₀ s₁ h (n + k)) x.2)
  j_k s₀ s₁ h n₀ n₁ h' := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x =>
    Prod.ext (ConcreteCategory.congr_hom (X.j_k s₀ s₁ h n₀ n₁ h') x.1)
      (ConcreteCategory.congr_hom (X.j_k s₀ s₁ h (n₀ + k) (n₁ + k) (by omega)) x.2)
  k_i s₀ s₁ h n₀ n₁ h' := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x =>
    Prod.ext (ConcreteCategory.congr_hom (X.k_i s₀ s₁ h n₀ n₁ h') x.1)
      (ConcreteCategory.congr_hom (X.k_i s₀ s₁ h (n₀ + k) (n₁ + k) (by omega)) x.2)
  exact_i_j s₀ s₁ h n := (ShortComplex.ab_exact_iff _).2 fun y hy => by
    obtain ⟨a, ha⟩ := (ShortComplex.ab_exact_iff _).1 (X.exact_i_j s₀ s₁ h n) y.1
      (congrArg Prod.fst hy)
    obtain ⟨b, hb⟩ := (ShortComplex.ab_exact_iff _).1 (X.exact_i_j s₀ s₁ h (n + k)) y.2
      (congrArg Prod.snd hy)
    exact ⟨(a, b), Prod.ext ha hb⟩
  exact_j_k s₀ s₁ h n₀ n₁ h' := (ShortComplex.ab_exact_iff _).2 fun y hy => by
    obtain ⟨a, ha⟩ := (ShortComplex.ab_exact_iff _).1 (X.exact_j_k s₀ s₁ h n₀ n₁ h') y.1
      (congrArg Prod.fst hy)
    obtain ⟨b, hb⟩ := (ShortComplex.ab_exact_iff _).1
      (X.exact_j_k s₀ s₁ h (n₀ + k) (n₁ + k) (by omega)) y.2 (congrArg Prod.snd hy)
    exact ⟨(a, b), Prod.ext ha hb⟩
  exact_k_i s₀ s₁ h n₀ n₁ h' := (ShortComplex.ab_exact_iff _).2 fun y hy => by
    obtain ⟨a, ha⟩ := (ShortComplex.ab_exact_iff _).1 (X.exact_k_i s₀ s₁ h n₀ n₁ h') y.1
      (congrArg Prod.fst hy)
    obtain ⟨b, hb⟩ := (ShortComplex.ab_exact_iff _).1
      (X.exact_k_i s₀ s₁ h (n₀ + k) (n₁ + k) (by omega)) y.2 (congrArg Prod.snd hy)
    exact ⟨(a, b), Prod.ext ha hb⟩

/-- The inclusion `X → X ∨ ΣᵏX` on couples. -/
def splitIncl (X : ExactCouple.{w}) (k : ℤ) : CoupleMap X (splitCouple X k) 0 where
  D s n m hm := eqToHom (by rw [← hm, add_zero]) ≫ AddCommGrpCat.ofHom (AddMonoidHom.inl _ _)
  E s n m hm := eqToHom (by rw [← hm, add_zero]) ≫ AddCommGrpCat.ofHom (AddMonoidHom.inl _ _)
  i_comp s₀ s₁ h n m hm := by
    obtain rfl : n = m := by omega
    exact AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x =>
      Prod.ext rfl (map_zero (X.i s₀ s₁ h (n + k)).hom).symm
  j_comp s n m hm := by
    obtain rfl : n = m := by omega
    exact AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x =>
      Prod.ext rfl (map_zero (X.j s (n + k)).hom).symm
  k_comp s₀ s₁ h n₀ n₁ hn m₀ m₁ hm h₀ h₁ := by
    obtain rfl : n₀ = m₀ := by omega
    obtain rfl : n₁ = m₁ := by omega
    exact AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x =>
      Prod.ext rfl (map_zero (X.k s₀ s₁ h (n₀ + k) (n₁ + k) (by omega)).hom).symm

/-- The projection `X ∨ ΣᵏX → ΣᵏX` on couples. -/
def splitProj (X : ExactCouple.{w}) (k : ℤ) : CoupleMap (splitCouple X k) X k where
  D s n m hm := AddCommGrpCat.ofHom (AddMonoidHom.snd _ _) ≫ eqToHom (by rw [← hm])
  E s n m hm := AddCommGrpCat.ofHom (AddMonoidHom.snd _ _) ≫ eqToHom (by rw [← hm])
  i_comp s₀ s₁ h n m hm := by subst hm; rfl
  j_comp s n m hm := by subst hm; rfl
  k_comp s₀ s₁ h n₀ n₁ hn m₀ m₁ hm h₀ h₁ := by subst h₀ h₁; rfl

/-- The image of `iᵃ` in the first factor of `splitCouple X k`. -/
theorem splitCouple_mem_imageIter (X : ExactCouple.{w}) (k : ℤ) (a : ℕ) :
    ∀ (s n : ℤ) (x : X.D s n × X.D s (n + k)),
      x ∈ (splitCouple X k).imageIter a s n → x.1 ∈ X.imageIter a s n := by
  induction a with
  | zero => exact fun _ _ _ _ => AddSubgroup.mem_top _
  | succ a ih =>
    rintro s n _ ⟨y, hy, rfl⟩
    exact ⟨y.1, ih _ _ _ hy, rfl⟩

/-- The kernel of `iᵃ` of `splitCouple X k` holds the kernel of `iᵃ` in its second factor. -/
theorem splitCouple_mem_kernelIter (X : ExactCouple.{w}) (k : ℤ) (a : ℕ) :
    ∀ (s n : ℤ) (y : X.D s (n + k)), y ∈ X.kernelIter a s (n + k) →
      ((0, y) : X.D s n × X.D s (n + k)) ∈ (splitCouple X k).kernelIter a s n := by
  induction a with
  | zero =>
    intro s n y hy
    obtain rfl : y = 0 := hy
    exact AddSubgroup.mem_bot.2 rfl
  | succ a ih =>
    intro s n y hy
    have e : ((splitCouple X k).i (s - 1) s (by omega) n).hom ((0, y) : X.D s n × X.D s (n + k)) =
        (0, (X.i (s - 1) s (by omega) (n + k)).hom y) :=
      Prod.ext (map_zero (X.i (s - 1) s (by omega) n).hom) rfl
    exact AddSubgroup.mem_comap.2 (e ▸ ih _ _ _ hy)

/-- `E_r^{s,n}(X) → E_r^{s,n}(X ∨ ΣᵏX) → E_r^{s,n+k}(X)` is exact. -/
theorem splitCouple_exact_page (X : ExactCouple.{w}) (k : ℤ) (r : ℕ+) (s n : ℤ) :
    Function.Exact ((splitIncl X k).page r s n n (add_zero n))
      ((splitProj X k).page r s n (n + k) rfl) := by
  intro z
  constructor
  · obtain ⟨⟨e, he⟩, rfl⟩ := QuotientAddGroup.mk_surjective z
    intro h
    obtain ⟨y, hy, hy'⟩ := AddSubgroup.mem_addSubgroupOf.1 ((QuotientAddGroup.eq_zero_iff _).1 h)
    refine ⟨QuotientAddGroup.mk ⟨(show X.E s n × X.E s (n + k) from e).1,
      splitCouple_mem_imageIter X k _ _ _ _ he⟩, QuotientAddGroup.eq.2
        (AddSubgroup.mem_addSubgroupOf.2 ⟨(0, y), splitCouple_mem_kernelIter X k _ _ _ _ hy, ?_⟩)⟩
    exact Prod.ext ((map_zero (X.j s n).hom).trans (neg_add_cancel _).symm)
      (hy'.trans ((congrArg (· + _) neg_zero).trans (zero_add _)).symm)
  · rintro ⟨x, rfl⟩
    obtain ⟨⟨e, he⟩, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_addSubgroupOf.2 (zero_mem _))

/-- Every `iᵃ` of `splitCouple X k` acts on `(y, 0)` by `iᵃ` of `X`. -/
theorem splitCouple_iIter (X : ExactCouple.{w}) (k : ℤ) : ∀ (a : ℕ) (s t n : ℤ) (h : s + a = t)
    (y : X.D t n), ((splitCouple X k).iIter a s t n h).hom ((y, 0) : X.D t n × X.D t (n + k)) =
      (((X.iIter a s t n h).hom y, 0) : X.D s n × X.D s (n + k))
  | 0, s, t, n, h, y => by
    obtain rfl : t = s := by omega
    rfl
  | a + 1, s, t, n, h, y =>
    (congrArg ((splitCouple X k).i s (s + 1) rfl n).hom
      (splitCouple_iIter X k a (s + 1) t n (by omega) y)).trans
      (Prod.ext rfl (map_zero (X.i s (s + 1) rfl (n + k)).hom))

end ComplementaryLemmas
