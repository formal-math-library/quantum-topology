import Canon.AlgebraicTopology.Spectrum.Symmetric.Telescope
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.Order.AtTopBotIxx

open Topology OnePoint Filter

noncomputable section

universe u

namespace SymmetricSpectrum.TelescopeSanity

variable {X : ℕ → SymmetricSpectrum.{u}} (f : ∀ i n, C((X i).X n, (X (i + 1)).X n))

open Classical in
/-- A point of `⊔ᵢ Xⁱₙ × I` that is free (off the basepoint lines, off the `1`-ends, and on
a `0`-end only in the first cylinder) is kept; every other point goes to `none`. -/
def freeKey (n : ℕ) (p : Σ i, (X i).X n × unitInterval) :
    Option (Σ i, (X i).X n × unitInterval) :=
  if p.2.1 ≠ (X p.1).base n ∧ p.2.2 ≠ 1 ∧ (p.2.2 = 0 → p.1 = 0) then Option.some p else none

/-- The gluing: `(x, 1)` in the `i`th cylinder is `(fⁱ x, 0)` in the `(i+1)`st. -/
theorem telescopeLevel_glue (n i : ℕ) (x : (X i).X n) :
    (Quot.mk _ ⟨i, (x, 1)⟩ : telescopeLevel f n) = Quot.mk _ ⟨i + 1, (f i n x, 0)⟩ :=
  Quot.sound (Or.inl ⟨i, x, rfl, rfl⟩)

/-- Reduced: every point `(∗, t)` of every cylinder is the basepoint `(∗, 0)` of the first. -/
theorem telescopeLevel_baseLine (n i : ℕ) (t : unitInterval) :
    (Quot.mk _ ⟨i, ((X i).base n, t)⟩ : telescopeLevel f n) = Quot.mk _ ⟨0, ((X 0).base n, 0)⟩ :=
  Quot.sound (Or.inr ⟨rfl, rfl⟩)

/-- Agreement with the unreduced telescope: level `n` is a continuous quotient of the space-level
`ContinuousMap.MappingTelescope` of `X⁰ₙ → X¹ₙ → ⋯`, through `[i, x, t] ↦ [i, x, t]`. -/
theorem telescopeLevel_quotient_mappingTelescope (n : ℕ) :
    ∃ q : ContinuousMap.MappingTelescope (fun i => f i n) → telescopeLevel f n,
      Continuous q ∧ Function.Surjective q ∧ ∀ i x t, q (Quot.mk _ ⟨i, (x, t)⟩) =
        Quot.mk _ ⟨i, (x, t)⟩ :=
  ⟨Quot.lift (Quot.mk _) fun _ _ ⟨i, x, h₁, h₂⟩ => Quot.sound (Or.inl ⟨i, x, h₁, h₂⟩),
    continuous_quot_lift _ continuous_quot_mk,
    fun y => Quot.inductionOn y fun p => ⟨Quot.mk _ p, rfl⟩, fun _ _ _ => rfl⟩

/-- Free points are identified with nothing else: the open cylinders `Xⁱₙ ∖ ∗ × (0, 1)` and the
start `X⁰ₙ ∖ ∗ × {0}` inject into the telescope. -/
theorem telescopeLevel_mk_eq_mk {n i j : ℕ} {x : (X i).X n} {y : (X j).X n}
    {t s : unitInterval} (hx : x ≠ (X i).base n) (ht : t ≠ 1) (ht₀ : t = 0 → i = 0)
    (hy : y ≠ (X j).base n) (hs : s ≠ 1) (hs₀ : s = 0 → j = 0)
    (h : (Quot.mk _ ⟨i, (x, t)⟩ : telescopeLevel f n) = Quot.mk _ ⟨j, (y, s)⟩) :
    (⟨i, (x, t)⟩ : Σ k, (X k).X n × unitInterval) = ⟨j, (y, s)⟩ := by
  have e := congrArg (Quot.lift (freeKey n) (by
    rintro p q (⟨k, z, rfl, rfl⟩ | ⟨hp, hq⟩)
    · simp [freeKey]
    · simp [freeKey, hp, hq])) h
  change freeKey n ⟨i, (x, t)⟩ = freeKey n ⟨j, (y, s)⟩ at e
  have c₁ : freeKey n ⟨i, (x, t)⟩ = Option.some ⟨i, (x, t)⟩ := if_pos ⟨hx, ht, ht₀⟩
  have c₂ : freeKey n ⟨j, (y, s)⟩ = Option.some ⟨j, (y, s)⟩ := if_pos ⟨hy, hs, hs₀⟩
  rw [c₁, c₂] at e
  exact Option.some.inj e

variable (ha : ∀ i n γ x, f i n ((X i).act n γ x) = (X (i + 1)).act n γ (f i n x))
  (hσ : ∀ i n x s, f i (n + 1) ((X i).σ n x s) = (X (i + 1)).σ n (f i n x) s)
  (hb : ∀ i, f i 0 ((X i).base 0) = (X (i + 1)).base 0)
  (hcg : ∀ n, CompactlyGeneratedSpace (telescopeLevel f n))
  (hwh : ∀ n (K : CompHaus.{u}) (g : C(K, telescopeLevel f n)), IsClosed (Set.range g))
  (hk : ∀ n (σ' : telescopeLevel f n → sphere 1 → telescopeLevel f (n + 1)),
    (∀ i x t s, σ' (Quot.mk _ ⟨i, (x, t)⟩) s = Quot.mk _ ⟨i, ((X i).σ n x s, t)⟩) →
    KContinuous.{u} fun p : telescopeLevel f n × sphere 1 => σ' p.1 p.2)

/-- The structure map of the telescope is not trivial: on an interior point `[i, x, t]` with
`σₙ(x, s) ≠ ∗` it is not the basepoint. -/
theorem telescope_σ_ne_base {n i : ℕ} {x : (X i).X n} {t : unitInterval} (s : sphere 1)
    (hx : (X i).σ n x s ≠ (X i).base (n + 1)) (ht₀ : t ≠ 0) (ht₁ : t ≠ 1) :
    (telescope f ha hσ hb hcg hwh hk).σ n (Quot.mk _ ⟨i, (x, t)⟩) s ≠
      (telescope f ha hσ hb hcg hwh hk).base (n + 1) := by
  intro h
  have e := congrArg (Quot.lift (freeKey (n + 1)) (by
    rintro p q (⟨k, z, rfl, rfl⟩ | ⟨hp, hq⟩)
    · simp [freeKey]
    · simp [freeKey, hp, hq])) h
  change freeKey (n + 1) ⟨i, ((X i).σ n x s, t)⟩ =
    freeKey (n + 1) ⟨0, ((X 0).base (n + 1), 0)⟩ at e
  have c₁ : freeKey (n + 1) ⟨i, ((X i).σ n x s, t)⟩ = Option.some ⟨i, ((X i).σ n x s, t)⟩ :=
    if_pos ⟨hx, ht₁, fun h => absurd h ht₀⟩
  have c₂ : freeKey (n + 1) ⟨0, ((X 0).base (n + 1), 0)⟩ = none := if_neg fun h => h.1 rfl
  rw [c₁, c₂] at e
  exact Option.some_ne_none _ e

/-- The `Σₙ`-action on the telescope is the action of the `Xⁱ`: if `γ` moves a point `x ≠ ∗` of
`Xⁱₙ`, it moves every interior point `[i, x, t]`. -/
theorem telescope_act_ne {n i : ℕ} {x : (X i).X n} {t : unitInterval} (γ : Equiv.Perm (Fin n))
    (hx : x ≠ (X i).base n) (hγ : (X i).act n γ x ≠ x) (ht₀ : t ≠ 0) (ht₁ : t ≠ 1) :
    (telescope f ha hσ hb hcg hwh hk).act n γ (Quot.mk _ ⟨i, (x, t)⟩) ≠ Quot.mk _ ⟨i, (x, t)⟩ := by
  intro h
  have e := congrArg (Quot.lift (freeKey n) (by
    rintro p q (⟨k, z, rfl, rfl⟩ | ⟨hp, hq⟩)
    · simp [freeKey]
    · simp [freeKey, hp, hq])) h
  change freeKey n ⟨i, ((X i).act n γ x, t)⟩ = freeKey n ⟨i, (x, t)⟩ at e
  have hax : (X i).act n γ x ≠ (X i).base n := fun h' =>
    hx (((X i).act n γ).injective (h'.trans ((X i).act_base n γ).symm))
  have c₁ : freeKey n ⟨i, ((X i).act n γ x, t)⟩ = Option.some ⟨i, ((X i).act n γ x, t)⟩ :=
    if_pos ⟨hax, ht₁, fun h => absurd h ht₀⟩
  have c₂ : freeKey n ⟨i, (x, t)⟩ = Option.some ⟨i, (x, t)⟩ :=
    if_pos ⟨hx, ht₁, fun h => absurd h ht₀⟩
  rw [c₁, c₂] at e
  exact hγ (congrArg Prod.fst (eq_of_heq (Sigma.mk.inj_iff.1 (Option.some.inj e)).2))

section Const

variable (E : SymmetricSpectrum.{u}) (n : ℕ)

local notation "T" => telescopeLevel (X := fun _ => E) (fun _ m => ContinuousMap.id (E.X m)) n

/-- The point `[⌊r⌋, x, r - ⌊r⌋]` at position `r` (clamped at `0`) along the ray of `x`. -/
def constRay (p : E.X n × ℝ) : T :=
  Quot.mk _ ⟨⌊p.2⌋₊, (p.1, Set.projIcc 0 1 zero_le_one (p.2 - ⌊p.2⌋₊))⟩

theorem constRay_eq (k : ℤ) (x : E.X n) {r : ℝ} (hr : r ∈ Set.Icc (k : ℝ) (k + 1)) :
    constRay E n (x, r) =
      Quot.mk _ ⟨k.toNat, (x, Set.projIcc 0 1 zero_le_one (r - k.toNat))⟩ := by
  rcases lt_or_ge k 0 with hk | hk
  · have hk' : (k : ℝ) + 1 ≤ 0 := by exact_mod_cast hk
    have hr0 : r ≤ 0 := hr.2.trans hk'
    have h0 : ⌊r⌋₊ = 0 := Nat.floor_eq_zero.2 (hr0.trans_lt one_pos)
    simp only [constRay, h0, Int.toNat_of_nonpos hk.le, Nat.cast_zero, sub_zero,
      Set.projIcc_of_le_left _ hr0]
  · have hkn : ((k.toNat : ℕ) : ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg hk
    rcases hr.2.lt_or_eq with h | h
    · have hr0 : 0 ≤ r := (by exact_mod_cast hk : (0 : ℝ) ≤ k).trans hr.1
      have : ⌊r⌋₊ = k.toNat := (Nat.floor_eq_iff hr0).2 ⟨hkn ▸ hr.1, hkn ▸ h⟩
      simp only [constRay, this]
    · have : ⌊r⌋₊ = k.toNat + 1 := by
        rw [h, ← hkn, ← Nat.cast_succ, Nat.floor_natCast]
      simp only [constRay, this]
      rw [h, ← hkn]
      have e₀ : Set.projIcc (0 : ℝ) 1 zero_le_one
          ((k.toNat : ℝ) + 1 - ((k.toNat + 1 : ℕ) : ℝ)) = 0 := by
        ext; push_cast; simp
      have e₁ : Set.projIcc (0 : ℝ) 1 zero_le_one ((k.toNat : ℝ) + 1 - k.toNat) = 1 := by
        ext; simp
      rw [e₀, e₁]
      refine (Quot.sound ?_).symm
      exact Or.inl ⟨k.toNat, x, rfl, rfl⟩

theorem continuous_constRay : Continuous (constRay E n) := by
  refine LocallyFinite.continuous (f := fun k : ℤ => Prod.snd ⁻¹' Set.Icc (k : ℝ) (k + 1))
    ((locallyFinite_Icc_of_tendsto (X := ℝ) (f := fun k : ℤ => (k : ℝ))
      (g := fun k : ℤ => (k : ℝ) + 1) ?_ ?_).preimage_continuous continuous_snd) ?_
    (fun k => isClosed_Icc.preimage continuous_snd) fun k => ?_
  · exact tendsto_intCast_atTop_atTop
  · exact tendsto_atBot_add_const_right _ _ (tendsto_intCast_atBot_iff.2 tendsto_id)
  · refine Set.eq_univ_of_forall fun p => Set.mem_iUnion.2 ⟨⌊p.2⌋, ?_⟩
    exact ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩
  · refine ContinuousOn.congr (f := fun p : E.X n × ℝ => (Quot.mk _ ⟨k.toNat, (p.1,
      Set.projIcc 0 1 zero_le_one (p.2 - k.toNat))⟩ : T)) ?_ fun p hp => constRay_eq E n k p.1 hp
    exact (continuous_quot_mk.comp (continuous_sigmaMk.comp (continuous_fst.prodMk
      (continuous_projIcc.comp (continuous_snd.sub continuous_const))))).continuousOn

/-- `[i, x, t] ↦ x`. -/
def constProj : C(T, E.X n) :=
  ⟨Quot.lift (fun p => p.2.1) (by
    rintro _ _ (⟨i, x, rfl, rfl⟩ | ⟨hp, hq⟩)
    · rfl
    · exact hp.trans hq.symm), continuous_quot_lift _ (continuous_sigma fun _ => continuous_fst)⟩

/-- Basedness: in the telescope of the identity sequence, whose level maps are based, the start
`[i + 1, x, 0]` of a later cylinder is the basepoint only if `x` is. (An unbased `f⁰` would glue
`[1, f⁰ ∗, 0]` to the basepoint.) -/
theorem telescopeLevel_const_id_mk_succ_ne_base (i : ℕ) {x : E.X n} (hx : x ≠ E.base n) :
    (Quot.mk _ ⟨i + 1, (x, 0)⟩ : T) ≠ Quot.mk _ ⟨0, (E.base n, 0)⟩ :=
  fun h => hx (congrArg (constProj E n) h)

/-- `x ↦ [0, x, 0]`. -/
def constIncl : C(E.X n, T) :=
  ⟨fun x => Quot.mk _ ⟨0, (x, 0)⟩,
    continuous_quot_mk.comp (continuous_sigmaMk.comp (continuous_id.prodMk continuous_const))⟩

/-- Sliding `[i, x, t]` along its ray: at time `s` it sits at position `s (i + t)`. -/
def constSlide (q : unitInterval × T) : T :=
  Quot.lift (fun p => constRay E n (p.2.1, (q.1 : ℝ) * (p.1 + (p.2.2 : ℝ)))) (by
    rintro _ _ (⟨i, x, rfl, rfl⟩ | ⟨hp, hq⟩)
    · change constRay E n (x, _) = constRay E n (x, _)
      congr 2
      push_cast
      ring
    · exact Quot.sound (Or.inr ⟨hp, hq⟩)) q.2

theorem continuous_constSlide : Continuous (constSlide E n) := by
  refine isQuotientMap_quot_mk.continuous_lift_prod_right ?_
  have h₂ : Continuous fun p : Σ _ : ℕ, E.X n × unitInterval => p.2 :=
    continuous_sigma fun _ => continuous_id
  have h₁ : Continuous fun p : Σ _ : ℕ, E.X n × unitInterval => (p.1 : ℝ) :=
    continuous_sigma fun i => continuous_const (y := (i : ℝ))
  exact (continuous_constRay E n).comp ((continuous_fst.comp (h₂.comp continuous_snd)).prodMk
    ((continuous_subtype_val.comp continuous_fst).mul ((h₁.comp continuous_snd).add
      (continuous_subtype_val.comp (continuous_snd.comp (h₂.comp continuous_snd))))))

/-- The sliding homotopy from `[i, x, t] ↦ [0, x, 0]` to the identity. -/
def constHomotopy : ((constIncl E n).comp (constProj E n)).Homotopy (ContinuousMap.id T) where
  toFun := constSlide E n
  continuous_toFun := continuous_constSlide E n
  map_zero_left y := by
    induction y using Quot.ind
    rename_i p
    change constRay E n (p.2.1, (0 : ℝ) * _) = Quot.mk _ ⟨0, (p.2.1, 0)⟩
    simp only [constRay, zero_mul, Nat.floor_zero, Nat.cast_zero, sub_zero]
    congr 3
    ext
    simp
  map_one_left y := by
    induction y using Quot.ind
    rename_i p
    obtain ⟨i, x, t⟩ := p
    change constRay E n (x, (1 : ℝ) * (i + t)) = Quot.mk _ ⟨i, (x, t)⟩
    rw [one_mul, constRay_eq E n i x (r := i + t) ⟨by simp [t.2.1], by simp [t.2.2]⟩]
    simp only [Int.toNat_natCast, add_sub_cancel_left, Set.projIcc_val]

end Const

/-- For the constant sequence of identities `X → X → ⋯`, level `n` of the telescope is
homotopy equivalent to `Xₙ`, through `[i, x, t] ↦ x`, `x ↦ [0, x, 0]` and sliding along the ray. -/
theorem telescopeLevel_const_id_homotopyEquiv (X : SymmetricSpectrum.{u}) (n : ℕ) :
    Nonempty (ContinuousMap.HomotopyEquiv
      (telescopeLevel (X := fun _ => X) (fun _ m => ContinuousMap.id (X.X m)) n) (X.X n)) :=
  ⟨⟨constProj X n, constIncl X n, ⟨constHomotopy X n⟩,
    ⟨ContinuousMap.Homotopy.refl (ContinuousMap.id (X.X n))⟩⟩⟩

end SymmetricSpectrum.TelescopeSanity
