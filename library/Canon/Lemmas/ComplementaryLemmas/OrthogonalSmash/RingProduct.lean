import Canon.Lemmas.ComplementaryLemmas.OrthogonalSmash.Multiplication

/-!
# The smash product of two orthogonal ring spectra

The smash product `E ∧ Y` of two orthogonal ring spectra is a ring spectrum. Its products are
`(x ∧ y)(x' ∧ y') = xx' ∧ yy'`, up to the order of the coordinates.

## Main definitions

* `smashRing E Y`: the ring spectrum `E ∧ Y`.
* `smashInl`, `smashInr`: the maps `x ↦ x ∧ 1` and `y ↦ 1 ∧ y`.

## Main statements

* `smashInl_mul_smashInr`: `(x ∧ 1)(1 ∧ y) = x ∧ y`.
* `smashInl_mul_smashInr_comm`: the elements `x ∧ 1` and `1 ∧ y` commute.
* `existsUnique_smashRing_hom`: the bimorphism `(x, y) ↦ (x ∧ 1)(1 ∧ y)` is universal.
-/

open CategoryTheory KTop Matrix OrthogonalSpectrum FurtherNotions Topology

namespace ComplementaryLemmas.OrthogonalSmash

variable {E Y : OrthogonalRing} {k l : ℕ}

/-- The orthogonal matrices of the two products of three expressions agree. -/
theorem mul_exchange_assoc {n n₁ n₂ m m₁ m₂ p p₁ p₂ a : ℕ} (hn : n₁ + n₂ = n) (hm : m₁ + m₂ = m)
    (hp : p₁ + p₂ = p) (h₁ : n + m = k) (h₂ : k + p = l) (h₃ : m + p = a) (h₄ : n + a = l)
    (C : orthogonalGroup (Fin n) ℝ) (C' : orthogonalGroup (Fin m) ℝ)
    (C'' : orthogonalGroup (Fin p) ℝ) :
    blockSum h₂ (blockSum h₁ C C' * exchange n₁ m₁ n₂ (by omega)) C'' *
        exchange (n₁ + m₁) p₁ (n₂ + m₂) (by omega) =
      blockSum h₄ C (blockSum h₃ C' C'' * exchange m₁ p₁ m₂ (by omega)) *
        exchange n₁ (m₁ + p₁) n₂ (by omega) :=
  orthogonal_ext fun w => by
    have e : n₁ + m₁ + p₁ + (n₂ + m₂ + p₂) = l := by omega
    have e₁ : n₁ + m₁ + (n₂ + m₂) = k := by omega
    have e₂ : n₁ + (m₁ + p₁) = n₁ + m₁ + p₁ := (Nat.add_assoc n₁ m₁ p₁).symm
    have e₃ : n₂ + (m₂ + p₂) = n₂ + m₂ + p₂ := (Nat.add_assoc n₂ m₂ p₂).symm
    have e₄ : m₁ + p₁ + (m₂ + p₂) = a := by omega
    obtain ⟨u, v, rfl⟩ := exists_join e w
    obtain ⟨u, u'', rfl⟩ := exists_join rfl u
    obtain ⟨u, u', rfl⟩ := exists_join rfl u
    obtain ⟨v, v'', rfl⟩ := exists_join rfl v
    obtain ⟨v, v', rfl⟩ := exists_join rfl v
    rw [mul_mulVec, exchange_join_join rfl rfl e e₁ hp h₂, blockSum_join, mul_mulVec,
      exchange_join_join rfl rfl e₁ hn hm h₁, blockSum_join, join_join h₁ h₂ h₃ h₄,
      join_join rfl rfl rfl e₂, join_join rfl rfl rfl e₃, mul_mulVec,
      exchange_join_join e₂ e₃ e hn e₄ h₄, blockSum_join, mul_mulVec,
      exchange_join_join rfl rfl e₄ hm hp h₃, blockSum_join]

/-- `y · σ(1, v) = σ(y, v)`. -/
theorem mul_σ_ι {n m p : ℕ} (hp : 0 + m = p) (h : n + m = k) (h' : n + p = k) (y : Y.X n)
    (v : OnePoint (Fin m → ℝ)) : Y.μ n p k h' y (Y.σ 0 m p hp Y.ι v) = Y.σ n m k h y v := by
  obtain rfl : m = p := by omega
  exact (Y.σ_eq_μ ..).symm

variable (E Y) in
/-- **The smash product of two orthogonal ring spectra** is a ring spectrum. -/
def smashRing : OrthogonalRing where
  toMatrixGroupSpectrum := smash E.toMatrixGroupSpectrum Y.toMatrixGroupSpectrum
  μ _ _ _ := mulLevel
  ι := ⟦pairWord (Nat.add_zero 0) E.ι Y.ι⟧
  kcont_μ _ _ _ := kContinuous_mulLevel
  μ_base n m k h := Quotient.ind fun w => Quotient.ind fun w' => by
    refine ⟨Quotient.sound fun Z _ b => ?_, Quotient.sound fun Z _ b => ?_⟩
    · rw [eval_baseWord]
      refine (congrArg (Z.act k _) ?_).trans (Z.act_base k _)
      exact (congrArg (b.map _ _ k _ · _) (E.μ_base _ _ _ _ (E.base 0) _).1).trans
        (b.map_base _ _ _ _ (E.base _) _).1
    · rw [eval_baseWord]
      refine (congrArg (Z.act k _) ?_).trans (Z.act_base k _)
      exact (congrArg (b.map _ _ k _ _ ·) (Y.μ_base _ _ _ _ _ (Y.base m)).2).trans
        (b.map_base _ _ _ _ _ (Y.base _)).2
  μ_equivariant n m k h C C' D hD := Quotient.ind fun w => Quotient.ind fun w' =>
    Quotient.sound fun Z _ b => by
      obtain rfl : D = blockSum h C C' := Subtype.ext hD
      have hw := w.1.2
      have hw' := w'.1.2
      rw [eval_actWord, eval_mulWord b h _ _ rfl rfl (by dsimp only [actWord]; omega),
        eval_mulWord b h _ _ rfl rfl (by omega), ← Z.act_mul, ← mul_assoc, ← blockSum_mul]
      rfl
  μ_assoc n m p k l h₁ h₂ := Quotient.ind fun w => Quotient.ind fun w' => Quotient.ind fun w'' =>
    Quotient.sound fun Z _ b => by
      obtain ⟨⟨⟨n₁, n₂⟩, hn⟩, C, z⟩ := w
      obtain ⟨⟨⟨m₁, m₂⟩, hm⟩, C', z'⟩ := w'
      obtain ⟨⟨⟨p₁, p₂⟩, hp⟩, C'', z''⟩ := w''
      have h₃ := Nat.add_assoc n₁ m₁ p₁
      have h₄ := Nat.add_assoc n₂ m₂ p₂
      have h₅ : n₁ + (m₁ + p₁) + (n₂ + (m₂ + p₂)) = l := by dsimp only at hn hm hp; omega
      rw [eval_mulWord b h₂ _ _ h₃ h₄ h₅, eval_mulWord b _ _ _ rfl rfl h₅]
      change Z.act l _ (b.map _ _ l h₅ (E.μ _ _ _ h₃ (E.μ n₁ m₁ _ rfl _ _) _)
        (Y.μ _ _ _ h₄ (Y.μ n₂ m₂ _ rfl _ _) _)) = _
      rw [E.μ_assoc, Y.μ_assoc]
      exact congrArg (fun C => Z.act l C _) (mul_exchange_assoc hn hm hp h₁ h₂ rfl _ C C' C'')
  μ_unit n := Quotient.ind fun w => by
    obtain ⟨⟨⟨n₁, n₂⟩, hn⟩, C, z⟩ := w
    refine ⟨Quotient.sound fun Z _ b => ?_, Quotient.sound fun Z _ b => ?_⟩
    · rw [eval_mulWord b _ _ _ (Nat.zero_add n₁) (Nat.zero_add n₂) hn]
      exact congrArg₂ (Z.act n) ((mul_exchange_zero_right _ _).trans (empty_blockSum C 1))
        (congrArg₂ (b.map n₁ n₂ n hn) (E.μ_unit n₁ _).1 (Y.μ_unit n₂ _).1)
    · rw [eval_mulWord b _ _ _ (Nat.add_zero n₁) (Nat.add_zero n₂) hn]
      exact congrArg₂ (Z.act n) ((mul_exchange_zero_mid _ _).trans (blockSum_empty C 1))
        (congrArg₂ (b.map n₁ n₂ n hn) (E.μ_unit n₁ _).2 (Y.μ_unit n₂ _).2)
  σ_eq_μ n m k h := Quotient.ind fun w v => Quotient.sound fun Z _ b => by
    obtain ⟨⟨⟨n₁, n₂⟩, hn⟩, C, z⟩ := w
    have h₁ : n₂ + (0 + m) = n₂ + m := by omega
    have h₂ : n₁ + (n₂ + m) = k := by dsimp only at hn; omega
    rw [eval_mulWord b _ _ _ (Nat.add_zero n₁) h₁ h₂]
    exact congrArg₂ (Z.act k) ((mul_exchange_zero_mid _ _).trans
      (congrArg (blockSum h C) (blockSum_one _))).symm
        (congrArg₂ (b.map n₁ (n₂ + m) k h₂) (E.μ_unit n₁ _).2.symm (mul_σ_ι rfl rfl h₁ _ v).symm)
  central n C hC := Quotient.ind fun w v => Quotient.sound fun Z _ b => by
    obtain ⟨⟨⟨n₁, n₂⟩, hn⟩, D, z⟩ := w
    have h₁ : 1 + n₂ = n₂ + 1 := Nat.add_comm 1 n₂
    have h₂ : n₁ + (n₂ + 1) = n + 1 := congrArg (· + 1) hn
    have h₃ : 1 + n = n + 1 := Nat.add_comm 1 n
    have hM : blockSum rfl D 1 * blockSum h₂ 1 (exchange 0 1 n₂ (by omega)) =
        C * (blockSum h₃ 1 D * exchange 0 n₁ 1 (by omega)) := orthogonal_ext fun w => by
      obtain ⟨u, w, rfl⟩ := exists_join h₂ w
      obtain ⟨z, v, rfl⟩ := exists_join h₁ w
      rw [mul_mulVec, blockSum_join, exchange_zero_join h₁ rfl, ← join_join hn rfl rfl h₂,
        blockSum_join, mul_mulVec, mul_mulVec, exchange_zero_join_join h₁ h₂ hn h₃, blockSum_join,
        eq_exchange hC, exchange_zero_join h₃ rfl]
      simp only [OneMemClass.coe_one, one_mulVec]
    have hb : b.map n₁ (n₂ + 1) (n + 1) h₂ (E.μ n₁ 0 n₁ rfl (fromK z).1 E.ι)
        (Y.μ n₂ 1 (n₂ + 1) rfl (fromK z).2 (Y.σ 0 1 1 rfl Y.ι v)) =
          Z.act (n + 1) (blockSum h₂ 1 (exchange 0 1 n₂ (by omega)))
            (b.map n₁ (n₂ + 1) (n + 1) h₂ (E.μ 0 n₁ n₁ (Nat.zero_add n₁) E.ι (fromK z).1)
              (Y.μ 1 n₂ (n₂ + 1) h₁ (Y.σ 0 1 1 rfl Y.ι v) (fromK z).2)) := by
      rw [(E.μ_unit n₁ _).1, (E.μ_unit n₁ _).2, FurtherNotions.mul_unit_comm Y rfl h₁,
        blockSwap_eq_exchange, ← b.map_equivariant _ _ _ h₂ 1 _ _ rfl, E.act_one]
    rw [eval_actWord, eval_mulWord b _ _ _ (Nat.add_zero n₁) rfl h₂,
      eval_mulWord b _ _ _ (Nat.zero_add n₁) h₁ h₂]
    refine (congrArg₂ (Z.act (n + 1)) ((mul_exchange_zero_mid _ _).trans
      (congrArg (blockSum rfl D) (blockSum_one _))) hb).trans ?_
    rw [← Z.act_mul, hM, Z.act_mul]
    exact congrArg (fun M => Z.act (n + 1) C (Z.act (n + 1) (blockSum h₃ M D * _) _))
      (blockSum_one _).symm

section Maps

/-- A function from a level of a spectrum with compactly generated levels is continuous if it is so
along maps from compact Hausdorff spaces. -/
theorem continuous_of_kContinuous {X Z : OrthogonalSpectrum.{0}} (hX : HasConvenientLevels X)
    {n m : ℕ} {f : X.X n → Z.X m} (hf : KContinuous.{0} f) : Continuous f := by
  have := (KTop.isGeneratedBy_iff _).2 (hX n).1
  exact (IsGeneratedBy.continuous_iff KTest.{0} f).2 fun K φ => hf φ

variable (Y) in
/-- The map `x ↦ x ∧ 1` of ring spectra. -/
def smashInl (hE : HasConvenientLevels E.toMatrixGroupSpectrum) : E ⟶ smashRing E Y where
  f n x := (pairing _ _).map n 0 n rfl x Y.ι
  continuous_f n := continuous_of_kContinuous hE fun K φ => (pairing _ _).continuous_map n 0 n rfl
    ⟨fun t => (φ t, Y.ι), φ.continuous.prodMk continuous_const⟩
  f_base n := ((pairing _ _).map_base n 0 n rfl (E.base n) Y.ι).1
  f_act n A x := by
    have := (pairing E.toMatrixGroupSpectrum Y.toMatrixGroupSpectrum).map_equivariant n 0 n rfl A 1
      A (congrArg Subtype.val (blockSum_empty A 1).symm) x Y.ι
    rwa [Y.act_one] at this
  f_σ n m k h x v := by
    have := (pairing E.toMatrixGroupSpectrum Y.toMatrixGroupSpectrum).map_σ_left n 0 m k n k h rfl
      rfl h 1 (fun a b c => (one_mulVec _).trans ((congrArg (join h · c) (join_empty a b)).trans
        (join_empty (join h a c) b).symm)) x Y.ι v
    rwa [(smash _ _).act_one] at this
  f_μ n m k h x x' := Quotient.sound fun Z _ b => by
    refine Eq.trans ?_ (eval_mulWord b h (pairWord rfl x Y.ι) (pairWord rfl x' Y.ι) h rfl rfl).symm
    exact congrArg₂ (Z.act k) (((mul_exchange_zero_right _ _).trans (blockSum_one h)).symm)
      (congrArg (b.map k 0 k rfl _) (Y.μ_unit 0 Y.ι).1.symm)
  f_ι := rfl

variable (E) in
/-- The map `y ↦ 1 ∧ y` of ring spectra. -/
def smashInr (hY : HasConvenientLevels Y.toMatrixGroupSpectrum) : Y ⟶ smashRing E Y where
  f n y := (pairing _ _).map 0 n n (Nat.zero_add n) E.ι y
  continuous_f n := continuous_of_kContinuous hY fun K φ => (pairing _ _).continuous_map 0 n n
    (Nat.zero_add n) ⟨fun t => (E.ι, φ t), continuous_const.prodMk φ.continuous⟩
  f_base n := ((pairing _ _).map_base 0 n n (Nat.zero_add n) E.ι (Y.base n)).2
  f_act n A y := by
    have := (pairing E.toMatrixGroupSpectrum Y.toMatrixGroupSpectrum).map_equivariant 0 n n
      (Nat.zero_add n) 1 A A (congrArg Subtype.val (empty_blockSum A 1).symm) E.ι y
    rwa [E.act_one] at this
  f_σ n m k h y v := (pairing _ _).map_σ_right 0 n m k n k h _ _ h E.ι y v
  f_μ n m k h y y' := Quotient.sound fun Z _ b => by
    rw [eval_mulWord b _ _ _ (Nat.add_zero 0) h (Nat.zero_add k)]
    exact congrArg₂ (Z.act k) (((mul_exchange_zero_mid _ _).trans (blockSum_one h)).symm)
      (congrArg (b.map 0 k k _ · _) (E.μ_unit 0 E.ι).1.symm)
  f_ι := rfl

variable (hE : HasConvenientLevels E.toMatrixGroupSpectrum)
  (hY : HasConvenientLevels Y.toMatrixGroupSpectrum)

/-- `(x ∧ 1)(1 ∧ y) = x ∧ y`. -/
theorem smashInl_mul_smashInr (n m k : ℕ) (h : n + m = k) (x : E.X n) (y : Y.X m) :
    (smashRing E Y).μ n m k h ((smashInl Y hE).f n x) ((smashInr E hY).f m y) =
      (pairing _ _).map n m k h x y :=
  Quotient.sound fun Z _ b => by
    rw [eval_mulWord b _ _ _ (Nat.add_zero n) (Nat.zero_add m) h]
    exact congrArg₂ (Z.act k) ((mul_exchange_zero_mid _ _).trans (blockSum_one h))
      (congrArg₂ (b.map n m k h) (E.μ_unit n x).2 (Y.μ_unit m y).1)

/-- The elements `x ∧ 1` and `1 ∧ y` commute, up to the order of the coordinates. -/
theorem smashInl_mul_smashInr_comm (n m k : ℕ) (h : n + m = k) (h' : m + n = k) (x : E.X n)
    (y : Y.X m) : (smashRing E Y).μ n m k h ((smashInl Y hE).f n x) ((smashInr E hY).f m y) =
      (smashRing E Y).act k (blockSwap n m k h)
        ((smashRing E Y).μ m n k h' ((smashInr E hY).f m y) ((smashInl Y hE).f n x)) := by
  rw [smashInl_mul_smashInr]
  refine Quotient.sound fun Z _ b => ?_
  have hM : blockSwap n m k h * (blockSum h' 1 1 * exchange 0 n m (by omega)) = 1 := by
    rw [blockSwap_eq_exchange, blockSum_one, one_mul, exchange_zero_mul_exchange_zero h h']
  rw [eval_actWord, eval_pairWord, eval_mulWord b _ _ _ (Nat.zero_add n) (Nat.add_zero m) h,
    ← Z.act_mul]
  exact ((congrArg₂ (Z.act k) hM (congrArg₂ (b.map n m k h) (E.μ_unit n x).1
    (Y.μ_unit m y).2)).trans (Z.act_one k _)).symm

/-- The products `(x ∧ 1)(1 ∧ y)` are universal among the bimorphisms from `(E, Y)`. -/
theorem existsUnique_smashRing_hom {Z : OrthogonalSpectrum.{0}} (hZ : HasConvenientLevels Z)
    (b : Bimorphism E.toMatrixGroupSpectrum Y.toMatrixGroupSpectrum Z) :
    ∃! φ : (smashRing E Y).toMatrixGroupSpectrum ⟶ Z, ∀ n m k h x y, φ.f k
      ((smashRing E Y).μ n m k h ((smashInl Y hE).f n x) ((smashInr E hY).f m y)) =
        b.map n m k h x y := by
  simp only [smashInl_mul_smashInr]
  refine ⟨desc b hZ, fun n m k h x y => eval_pairWord b h x y, fun φ hφ => smash_hom_ext ?_⟩
  rw [pairing_postcomp_desc]
  exact bimorphism_ext (funext fun n => funext fun m => funext fun k => funext fun h =>
    funext fun x => funext fun y => hφ n m k h x y)

end Maps

end ComplementaryLemmas.OrthogonalSmash
