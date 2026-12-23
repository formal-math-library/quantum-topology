import Canon.AlgebraicTopology.Quasicategory.TorsionObject
import Canon.AlgebraicTopology.Quasicategory.CommMon.Sanity
import Canon.AlgebraicTopology.Quasicategory.ExactFunctor.Sanity
import Canon.AlgebraicTopology.Chromatic.OrientedDeformation
import Mathlib.GroupTheory.PGroup

universe u

open CategoryTheory SimplicialCategory Limits Opposite MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed Simplicial SSet

noncomputable section

namespace TorsionObjectSanity

/-- A nonzero `n` is a power of the prime `p` iff `p` is its only prime factor. -/
theorem exists_eq_pow_iff (p : Nat.Primes) {n : ℕ} (hn : n ≠ 0) :
    (∃ k : ℕ, n = (p : ℕ) ^ k) ↔ ∀ q : Nat.Primes, (q : ℕ) ∣ n → q = p := by
  constructor
  · rintro ⟨k, rfl⟩ q hq
    exact Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.2 p.2).1 (q.2.dvd_of_dvd_pow hq))
  · intro h
    exact ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hn fun {d} hd hdn =>
      congrArg Subtype.val (h ⟨d, hd⟩ hdn)⟩

/-- The prime `2`. -/
abbrev two : Nat.Primes := ⟨2, Nat.prime_two⟩

/-- A prime dividing `2^k` is `2`. -/
theorem eq_two_of_dvd_pow {q : Nat.Primes} {k : ℕ} (hq : (q : ℕ) ∣ 2 ^ k) : q = two :=
  Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.2 Nat.prime_two).1 (q.2.dvd_of_dvd_pow hq))

/-- `ℤ/n` is an `S`-group when every prime factor of `n ≠ 0` lies in `S`. -/
theorem isAddSGroup_zmod {S : Set Nat.Primes} (n : ℕ) [NeZero n]
    (h : ∀ q : Nat.Primes, (q : ℕ) ∣ n → q ∈ S) : IsAddSGroup S (ZMod n) :=
  ⟨inferInstance, fun q hq => h q (by rwa [Nat.card_zmod] at hq)⟩

/-- The trivial group is an `S`-group for every `S`. -/
theorem isAddSGroup_punit (S : Set Nat.Primes) : IsAddSGroup S (AddCommGrpCat.of PUnit) :=
  ⟨inferInstance, fun p hp =>
    absurd (Nat.dvd_one.1 (by simpa only [Nat.card_unique] using hp)) p.2.ne_one⟩

/-- A group with a nonzero element killed by some `n ≠ 0` is not a lattice. -/
theorem not_isLattice_of_nsmul {A : Type} [AddCommGroup A] {a : A} (ha : a ≠ 0) {n : ℕ}
    (hn : n ≠ 0) (h : n • a = 0) : ¬ AddCommGroup.IsLattice A := by
  rintro ⟨k, ⟨e⟩⟩
  refine ha (e.injective ?_)
  rw [map_zero]
  funext j
  have hj : (n • e a) j = 0 := by simp only [← map_nsmul, h, map_zero, Pi.zero_apply]
  simpa only [Pi.zero_apply, Pi.smul_apply, Int.nsmul_eq_mul, mul_eq_zero, Int.natCast_eq_zero,
    hn, false_or] using hj

/-- Homomorphisms out of `ℤ/n` agreeing on `1` are equal. -/
theorem zmod_hom_ext {n : ℕ} {A : Type} [AddCommGroup A] {g₁ g₂ : ZMod n →+ A}
    (h : g₁ 1 = g₂ 1) : g₁ = g₂ :=
  AddMonoidHom.ext fun a => by
    obtain ⟨j, rfl⟩ := ZMod.intCast_surjective a
    rw [← zsmul_one j, map_zsmul, map_zsmul, h]

/-- `Hom(ℤ/n, ℚ/ℤ) ≅ ℤ/n`, `k ↦ (1 ↦ k/n)`. -/
theorem characterModule_zmod (n : ℕ) [NeZero n] :
    Nonempty (ZMod n ≃+ (ZMod n →+ AddCircle (1 : ℚ))) := by
  have : Fact ((0 : ℚ) < 1) := ⟨one_pos⟩
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨x, hx⟩ : ∃ x : AddCircle (1 : ℚ), x = ((1 / n : ℚ) : AddCircle (1 : ℚ)) := ⟨_, rfl⟩
  have hxo : addOrderOf x = n := by rw [hx]; exact AddCircle.addOrderOf_period_div hn
  have hnx : (zmultiplesHom _ x) (n : ℤ) = 0 := by
    rw [zmultiplesHom_apply, natCast_zsmul, ← hxo, addOrderOf_nsmul_eq_zero]
  let χ : ZMod n →+ AddCircle (1 : ℚ) := ZMod.lift n ⟨zmultiplesHom _ x, hnx⟩
  have hχ : χ 1 = x := by
    rw [← Int.cast_one (R := ZMod n)]
    exact (ZMod.lift_coe n _ 1).trans (one_zsmul x)
  have hsmul : ∀ (k : ℤ) (g : ZMod n →+ AddCircle (1 : ℚ)) (a : ZMod n), (k • g) a = k • g a :=
    fun _ _ _ => rfl
  have hnχ : (zmultiplesHom _ χ) (n : ℤ) = 0 := by
    rw [zmultiplesHom_apply]
    exact zmod_hom_ext (by rw [hsmul, hχ, AddMonoidHom.zero_apply, ← zmultiplesHom_apply, hnx])
  let Φ : ZMod n →+ (ZMod n →+ AddCircle (1 : ℚ)) := ZMod.lift n ⟨zmultiplesHom _ χ, hnχ⟩
  have hΦ : ∀ j : ℤ, Φ (j : ZMod n) = j • χ := fun j => ZMod.lift_coe n _ j
  have inj : Function.Injective Φ := by
    refine (ZMod.lift_injective n).2 fun m hm => ?_
    have h1 : m • x = 0 := by
      have := congrArg (fun g : ZMod n →+ AddCircle (1 : ℚ) => g 1) hm
      simpa only [zmultiplesHom_apply, hsmul, hχ, AddMonoidHom.zero_apply] using this
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd m n).2 ?_
    rw [← hxo]
    exact addOrderOf_dvd_iff_zsmul_eq_zero.2 h1
  have surj : Function.Surjective Φ := by
    intro f
    have hf : n • f 1 = 0 := by rw [← map_nsmul, nsmul_one, ZMod.natCast_self, map_zero]
    obtain ⟨m, -, hm⟩ := (AddCircle.nsmul_eq_zero_iff hn).1 hf
    refine ⟨((m : ℤ) : ZMod n), zmod_hom_ext ?_⟩
    rw [hΦ, hsmul, hχ, ← hm, AddCircle.natCast_div_mul_eq_nsmul, natCast_zsmul, hx]
  exact ⟨AddEquiv.ofBijective Φ ⟨inj, surj⟩⟩

/-- The object `ℤ/n` of `Ab_fin`. -/
def zmodObj (n : ℕ) [NeZero n] : AddCommGrpCat.FiniteAbGroup.{0} :=
  ⟨AddCommGrpCat.of (ZMod n), (inferInstance : Finite (ZMod n)), fun _ _ => Set.mem_univ _⟩

/-- Test (`S` all primes): a group is an `S`-group iff it is finite. -/
theorem isSGroup_univ_iff (G : Type) [Group G] : IsSGroup Set.univ G ↔ Finite G :=
  ⟨fun h => h.1, fun h => ⟨h, fun _ _ => Set.mem_univ _⟩⟩

/-- Test (`S = {p}`): the `{p}`-groups are exactly the finite `p`-groups (Mathlib's
`IsPGroup`). -/
theorem isSGroup_singleton_iff (p : Nat.Primes) (G : Type) [Group G] :
    IsSGroup {p} G ↔ Finite G ∧ IsPGroup (p : ℕ) G := by
  have : Fact (p : ℕ).Prime := ⟨p.2⟩
  constructor
  · rintro ⟨hf, h⟩
    exact ⟨hf, IsPGroup.iff_card.2 ((exists_eq_pow_iff p Nat.card_pos.ne').2 h)⟩
  · rintro ⟨hf, h⟩
    exact ⟨hf, (exists_eq_pow_iff p Nat.card_pos.ne').1 (IsPGroup.iff_card.1 h)⟩

/-- Non-instance: `ℤ` is not an `S`-group, even for `S` all primes (all primes divide
`Nat.card ℤ = 0`; finiteness excludes it). -/
theorem not_isSGroup_int : ¬ IsSGroup Set.univ (Multiplicative ℤ) := by
  rintro ⟨hf, -⟩
  exact @not_finite (Multiplicative ℤ) inferInstance hf

/-- Degenerate (`S = ∅`): the objects of `Ab^∅_fin` are the trivial groups. -/
theorem isFiniteSGroup_empty_iff (M : AddCommGrpCat.{0}) :
    AddCommGrpCat.IsFiniteSGroup ∅ M ↔ Subsingleton M := by
  constructor
  · rintro ⟨-, h⟩
    have h1 : Nat.card M = 1 :=
      Nat.eq_one_iff_not_exists_prime_dvd.2 fun q hq hdvd => h ⟨q, hq⟩ hdvd
    exact (Nat.card_eq_one_iff_unique.1 h1).1
  · intro hs
    have h1 : Nat.card M = 1 := Nat.card_eq_one_iff_unique.2 ⟨hs, inferInstance⟩
    exact ⟨Finite.of_subsingleton, fun q hq =>
      absurd (Nat.dvd_one.1 (h1 ▸ hq)) q.2.ne_one⟩

/-- Non-instance: the infinite `2`-torsion group `(ℤ/2)^ℕ` is not in `Ab_fin`. -/
theorem not_isFiniteSGroup_pi :
    ¬ AddCommGrpCat.IsFiniteSGroup Set.univ (AddCommGrpCat.of (ℕ → ZMod 2)) := by
  rintro ⟨hf, -⟩
  exact @not_finite (ℕ → ZMod 2) inferInstance hf

/-- `Ab_fin` contains every finite abelian group. -/
theorem exists_finiteAbGroup_iff (M : AddCommGrpCat.{0}) :
    (∃ X : AddCommGrpCat.FiniteAbGroup.{0}, X.obj = M) ↔ Finite M :=
  ⟨fun ⟨X, hX⟩ => by subst hX; exact X.property.1,
    fun h => ⟨⟨M, h, fun _ _ => Set.mem_univ _⟩, rfl⟩⟩

/-- Agreement: the objects of `Ab^p_fin` are those of the library's
`AddCommGrpCat.FinitePGroup p` (finite of order `p^k`). -/
theorem exists_finitePrimaryGroup_iff (p : Nat.Primes) (M : AddCommGrpCat.{0}) :
    (∃ X : AddCommGrpCat.FinitePrimaryGroup.{0} p, X.obj = M) ↔
      AddCommGrpCat.IsFinitePGroup (p : ℕ) M := by
  constructor
  · rintro ⟨⟨M, hf, h⟩, rfl⟩
    exact ⟨hf, (exists_eq_pow_iff p Nat.card_pos.ne').2 h⟩
  · rintro ⟨hf, h⟩
    exact ⟨⟨M, hf, (exists_eq_pow_iff p Nat.card_pos.ne').1 h⟩, rfl⟩

/-- `(ℤ/n)^* ≅ ℤ/n` for every `n ≥ 1`. -/
theorem pontryaginDual_zmod (n : ℕ) [NeZero n] :
    Nonempty ((AddCommGrpCat.FiniteSGroup.pontryaginDual Set.univ).obj (op (zmodObj n)) ≃+
      ZMod n) := by
  obtain ⟨e⟩ := characterModule_zmod n
  exact ⟨e.symm⟩

/-- Agreement: on objects, `M^*` is the library's `p`-group dual `AddCommGrpCat.pontryaginDual`
(`preadditiveYoneda` at `ℚ/ℤ`). -/
theorem pontryaginDual_agrees (S : Set Nat.Primes) (M : AddCommGrpCat.FiniteSGroup.{0} S) :
    Nonempty ((AddCommGrpCat.FiniteSGroup.pontryaginDual S).obj (op M) ≃+
      AddCommGrpCat.pontryaginDual.obj (op M.obj)) :=
  ⟨(AddCommGrpCat.homAddEquiv (M := M.obj)
    (N := AddCommGrpCat.of (AddCircle (1 : ℚ)))).symm⟩

/-- `ℤ¹` is an object of `Lat(S)` for every `S`. -/
theorem isLatticeOrFiniteSGroup_int (S : Set Nat.Primes) :
    AddCommGrpCat.IsLatticeOrFiniteSGroup S (AddCommGrpCat.of (Fin 1 → ℤ)) :=
  Or.inl ⟨1, ⟨AddEquiv.refl _⟩⟩

/-- Non-instance: `ℤ/p` is not in `Lat(S)` when `p ∉ S` (a finite group must be an `S`-group). -/
theorem not_isLatticeOrFiniteSGroup_zmod (S : Set Nat.Primes) (p : Nat.Primes) (hp : p ∉ S) :
    ¬ AddCommGrpCat.IsLatticeOrFiniteSGroup S (AddCommGrpCat.of (ZMod p)) := by
  have : Fact (p : ℕ).Prime := ⟨p.2⟩
  rintro (hl | ⟨-, hs⟩)
  · exact not_isLattice_of_nsmul (one_ne_zero : (1 : ZMod p) ≠ 0) p.2.ne_zero
      (by simp only [nsmul_eq_mul, CharP.cast_eq_zero, mul_one]) hl
  · exact hp (hs p (by rw [Nat.card_zmod]))

/-- Non-instance: `ℤ/2 × ℤ` (finitely generated, neither free nor finite) is not in `Lat(S)`. -/
theorem not_isLatticeOrFiniteSGroup_prod (S : Set Nat.Primes) :
    ¬ AddCommGrpCat.IsLatticeOrFiniteSGroup S (AddCommGrpCat.of (ZMod 2 × ℤ)) := by
  rintro (hl | ⟨hf, -⟩)
  · exact not_isLattice_of_nsmul (a := ((1 : ZMod 2), (0 : ℤ))) (by decide) two_ne_zero
      (by decide) hl
  · exact @not_finite (ZMod 2 × ℤ) inferInstance hf

/-- Every square in a terminal simplicial set is a pullback. -/
theorem mapsToFiberSquare_of_isTerminal {P : ObjectProperty AddCommGrpCat.{0}}
    (h0 : P (AddCommGrpCat.of PUnit)) {C : SSet.{1}} (hC : IsTerminal C)
    (F : nerve P.FullSubcategoryᵒᵖ ⟶ C) {M' M M'' : P.FullSubcategory} (i : M' ⟶ M)
    (q : M ⟶ M'') (h : Function.Exact i.hom.hom q.hom.hom) : MapsToFiberSquare h0 F i q h := by
  have e2 : ∀ a b : C _⦋2⦌, a = b := fun a b => yonedaEquiv.symm.injective (hC.hom_ext _ _)
  exact ⟨yonedaEquiv ((CompactSanity.isTerminalConeSpace hC _).from Δ[0]), e2 _ _, e2 _ _,
    e2 _ _, e2 _ _, CompactSanity.isLimitCone_of_isTerminal hC _⟩

/-- Test (the final object of `C = ∗`): every functor to a terminal ∞-category, the constant
functor at its final object, is an `S`-torsion object. -/
theorem isTorsionObject_of_isTerminal (S : Set Nat.Primes) {C : SSet.{1}} (hC : IsTerminal C)
    (X : nerve (AddCommGrpCat.FiniteSGroup.{0} S)ᵒᵖ ⟶ C) : IsTorsionObject S X := by
  refine ⟨CommMonSanity.preservesFiniteProducts_of_isTerminal hC X, ?_⟩
  intro M' M M'' i q _ _ h
  exact mapsToFiberSquare_of_isTerminal _ hC X i q h

/-- `x ↦ 2x : ℤ/2 → ℤ/4`. -/
def twoToFour : ZMod 2 →+ ZMod 4 :=
  AddMonoidHom.mk' (fun x => (2 * x.val : ZMod 4)) (by decide)

/-- Reduction `ℤ/4 → ℤ/2`. -/
def fourToTwo : ZMod 4 →+ ZMod 2 :=
  AddMonoidHom.mk' (fun y => (y.val : ZMod 2)) (by decide)

/-- `x ↦ 2x : ℤ/2 → ℤ/4` is injective. -/
theorem twoToFour_injective : Function.Injective twoToFour := by decide

/-- Reduction `ℤ/4 → ℤ/2` is surjective. -/
theorem fourToTwo_surjective : Function.Surjective fourToTwo := by decide

/-- `ℤ/2 → ℤ/4 → ℤ/2` is exact. -/
theorem exact_two_four : Function.Exact twoToFour fourToTwo := by
  intro y
  rw [Set.mem_range]
  revert y
  decide

/-- `ℤ/n` as an object of `Ab^S_fin`, for `n = 2^k`, `2 ∈ S`. -/
def zmodTwoPow {S : Set Nat.Primes} (h2 : two ∈ S) (k : ℕ) :
    AddCommGrpCat.FiniteSGroup.{0} S :=
  ⟨AddCommGrpCat.of (ZMod (2 ^ k)),
    isAddSGroup_zmod (2 ^ k) fun _ hq => (eq_two_of_dvd_pow hq) ▸ h2⟩

/-- Characterisation (non-split instance): an `S`-torsion object with `2 ∈ S` carries
`0 → ℤ/2 → ℤ/4 → ℤ/2 → 0` to a pullback, `X(ℤ/2) ≃ fib(X(ℤ/4) → X(ℤ/2))`. -/
theorem IsTorsionObject.mapsToFiberSquare_two_four {S : Set Nat.Primes} (h2 : two ∈ S)
    {C : SSet.{1}} {X : nerve (AddCommGrpCat.FiniteSGroup.{0} S)ᵒᵖ ⟶ C}
    (hX : IsTorsionObject S X) :
    MapsToFiberSquare (P := AddCommGrpCat.IsFiniteSGroup S) (isAddSGroup_punit S) X
      (ObjectProperty.homMk (AddCommGrpCat.ofHom twoToFour) :
        zmodTwoPow h2 1 ⟶ zmodTwoPow h2 2)
      (ObjectProperty.homMk (AddCommGrpCat.ofHom fourToTwo) :
        zmodTwoPow h2 2 ⟶ zmodTwoPow h2 1) exact_two_four :=
  hX.mapsToFiberSquare _ _ twoToFour_injective fourToTwo_surjective exact_two_four

/-- The legs of a cone at the vertex `e(0)` of the diagram, read at the apex end. -/
def legStart {K X : SSet.{u}} (p : K ⟶ X) (e : Δ[1] ⟶ K) : coneSpace p ⟶ X :=
  pullback.fst _ _ ≫
    lift (const (stdSimplex.obj₀Equiv.symm 0))
      (lift (const (stdSimplex.obj₀Equiv.symm 0) ≫ e) (𝟙 _) ≫ (ihom.ev K).app _) ≫
    (ihom.ev Δ[1]).app X

/-- `legStart` reads the vertex `(0, 0)` of the cone's naturality square along `e`. -/
theorem legStart_app {K X : SSet.{u}} (p : K ⟶ X) (e : Δ[1] ⟶ K)
    (c : (coneSpace p) _⦋0⦌) :
    (legStart p e).app _ c =
      X.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op (squareTriangle (coneSquare c e) 0) := by
  apply SSet.yonedaEquiv.symm.injective
  rw [← SSet.yonedaEquiv_symm_naturality_left, squareTriangle, Equiv.symm_apply_apply,
    ← SSet.yonedaEquiv_symm_comp, legStart, ← Category.assoc, SSet.yonedaEquiv_symm_comp]
  change SSet.yonedaEquiv.symm (coneLegs c) ≫ _ = _
  unfold coneSquare
  rw [uncurry_eq, uncurry_eq]
  have hM (i : Fin 2) : SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) ≫
      lift (SSet.yonedaEquiv.symm (stdSimplex.triangle (n := 1) 0 (1 - i) 1 (Fin.zero_le _)
          (Fin.le_last _)))
        (SSet.yonedaEquiv.symm (stdSimplex.triangle (n := 1) 0 i 1 (Fin.zero_le _)
          (Fin.le_last _))) =
      lift (const (stdSimplex.obj₀Equiv.symm 0)) (const (stdSimplex.obj₀Equiv.symm 0)) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, lift_fst, SSet.yonedaEquiv_symm_naturality_left,
        SSet.yonedaEquiv_symm_zero]
      apply congrArg
      apply SSet.stdSimplex.ext
      intro j
      fin_cases i <;> fin_cases j <;> rfl
    · rw [Category.assoc, lift_snd, lift_snd, SSet.yonedaEquiv_symm_naturality_left,
        SSet.yonedaEquiv_symm_zero]
      apply congrArg
      apply SSet.stdSimplex.ext
      intro j
      fin_cases i <;> fin_cases j <;> rfl
  rw [reassoc_of% hM]
  have ht {Z : SSet.{u}} (h : Δ[0] ⟶ Z) :
      const (stdSimplex.obj₀Equiv.symm 0) ≫ stdSimplex.isTerminalObj₀.from Δ[1] ≫ h = h := by
    rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (𝟙 _), Category.id_comp]
  simp only [lift_whiskerLeft_assoc, comp_lift_assoc, ht]
  ext n y
  rfl

/-- The vertex `0` of the 2-simplex of `τ : g ∘ f = h` is the source of `f`. -/
theorem compStruct_vertex_zero {X : SSet.{u}} {x₀ x₁ x₂ : X _⦋0⦌} {e₀₁ : Edge x₀ x₁}
    {e₁₂ : Edge x₁ x₂} {e₀₂ : Edge x₀ x₂} (τ : Edge.CompStruct e₀₁ e₁₂ e₀₂) :
    X.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op τ.simplex = x₀ := by
  have : SimplexCategory.const ⦋0⦌ ⦋2⦌ 0 = SimplexCategory.δ 1 ≫ SimplexCategory.δ 2 := by
    ext x
    fin_cases x
    rfl
  rw [this, op_comp, Functor.map_comp_apply]
  change X.δ 1 (X.δ 2 τ.simplex) = x₀
  rw [τ.d₂, e₀₁.src_eq]

/-- Characterisation (orientation of the fiber square): if `F` carries `M' → M → M''` to a fiber
square, then `F(M'')` is the apex of a limit cone over the cospan `F(M) → F(M') ← F(0)` whose leg
`F(M) → F(M')` is `F(i)`. -/
theorem MapsToFiberSquare.exists_isLimitCone {P : ObjectProperty AddCommGrpCat.{0}}
    (h0 : P (AddCommGrpCat.of PUnit)) {C : SSet.{1}} (F : nerve P.FullSubcategoryᵒᵖ ⟶ C)
    {M' M M'' : P.FullSubcategory} (i : M' ⟶ M) (q : M ⟶ M'')
    (h : Function.Exact i.hom.hom q.hom.hom) (hF : MapsToFiberSquare h0 F i q h) :
    ∃ (f : Edge (F.app (op ⦋0⦌) (nerveEquiv.symm (op M)))
        (F.app (op ⦋0⦌) (nerveEquiv.symm (op M'))))
      (g : Edge (F.app (op ⦋0⦌) (nerveEquiv.symm
        (op (⟨AddCommGrpCat.of PUnit, h0⟩ : P.FullSubcategory))))
        (F.app (op ⦋0⦌) (nerveEquiv.symm (op M'))))
      (c : (coneSpace (hornCospan f g)) _⦋0⦌),
      f = (nerve.edgeMk i.op).map F ∧ IsLimitCone c ∧
        (legStart (hornCospan f g) horn₂₂.ι₀₂).app _ c =
          F.app (op ⦋0⦌) (nerveEquiv.symm (op M'')) := by
  obtain ⟨c, h₂, -, -, -, hc⟩ := hF
  exact ⟨_, _, c, rfl, hc, by rw [legStart_app, h₂, compStruct_vertex_zero]⟩

/-- A vertex of `Fun((Ab^S_fin)^op, C)` lies in `Tors_S(C)` iff it is an `S`-torsion object. -/
theorem mem_torsionObjects_iff (S : Set Nat.Primes) {C : SSet.{1}}
    (F : ((ihom (nerve (AddCommGrpCat.FiniteSGroup.{0} S)ᵒᵖ)).obj C) _⦋0⦌) :
    F ∈ (torsionObjects S C).obj (op ⦋0⦌) ↔ IsTorsionObject S (homOfVertex F) := by
  refine ⟨fun h => ?_, fun h f => ?_⟩
  · simpa only [op_id, CategoryTheory.Functor.map_id, id_apply] using h (𝟙 _)
  · rw [show f = 𝟙 _ from SimplexCategory.isTerminalZero.hom_ext _ _]
    simpa only [op_id, CategoryTheory.Functor.map_id, id_apply] using h

/-- Degenerate (`C = ∗`): every vertex of `Fun((Ab^S_fin)^op, ∗)` lies in `Tors_S(∗)`. -/
theorem mem_torsionObjects_of_isTerminal (S : Set Nat.Primes) {C : SSet.{1}} (hC : IsTerminal C)
    (F : ((ihom (nerve (AddCommGrpCat.FiniteSGroup.{0} S)ᵒᵖ)).obj C) _⦋0⦌) :
    F ∈ (torsionObjects S C).obj (op ⦋0⦌) :=
  (mem_torsionObjects_iff S F).2 (isTorsionObject_of_isTerminal S hC _)

open ExactFunctorSanity in
/-- Into a terminal simplicial set every functor between quasi-categories is a right Kan
extension. -/
theorem isRightKanExtension_of_isTerminal {A B E : SSet.{u}} [hA : Quasicategory A]
    [hB' : Quasicategory B] (hE : IsTerminal E) (F : A ⟶ B)
    (Φ : A ⟶ E) (Ψ : B ⟶ E) (ε : Δ[1] ⊗ A ⟶ E) : IsRightKanExtension F Φ Ψ ε := by
  have hB : IsTerminal (sHom A E) := isTerminalIhom hE A
  have hC : IsTerminal (comma (eHomWhiskerRight SSet F E)
      (curry (fst A Δ[0] ≫ Φ) : Δ[0] ⟶ sHom A E)) :=
    isTerminalPullback _ _ (isTerminalIhom hB Δ[1])
      (isTerminalTensor (isTerminalIhom hE B) stdSimplex.isTerminalObj₀)
      (isTerminalIhom hB Δ[0]) (isTerminalIhom hB Δ[0])
  exact ⟨hB', hA, ⟨by intros; exact ⟨hE.from _, hE.hom_ext _ _⟩⟩,
    SSet.yonedaEquiv (hC.from Δ[0]), (isTerminalIhom hB Δ[1]).hom_ext _ _,
    (isTerminalIhom hE B).hom_ext _ _,
    fun w => trivialFibrations_toUnit_of_isTerminal (isTerminalHomSpace hC w _)⟩

/-- Degenerate (`C = ∗`): the laws of `X ↦ X[S^∞]` are satisfiable. -/
theorem nonempty_torsionPart_of_isTerminal (S : Set Nat.Primes) {C : SSet.{1}}
    (hC : IsTerminal C) : Nonempty (TorsionPart.{0} S C) := by
  have hT : ∀ K : SSet.{1}, IsTerminal ((ihom K).obj C) :=
    fun K => CompactSanity.isTerminalIhom K hC
  refine ⟨{ extend := (hT _).from _
            extend_restrict := (hT _).hom_ext _ _
            isRightKanExtension := ?_
            toFun := Subcomplex.lift ((hT _).from _) ?_
            toFun_ι := (hT _).hom_ext _ _ }⟩
  · exact fun A => isRightKanExtension_of_isTerminal hC _ _ _ _
  · intro n x _ f
    exact isTorsionObject_of_isTerminal S hC _

/-- `v ↦ 2v : ℤ¹ → ℤ¹`. -/
def twoMul : (Fin 1 → ℤ) →+ (Fin 1 → ℤ) :=
  AddMonoidHom.mk' (fun v => (2 : ℤ) • v) fun a b => smul_add _ a b

/-- Reduction `ℤ¹ → ℤ/2`. -/
def modTwo : (Fin 1 → ℤ) →+ ZMod 2 :=
  (Int.castAddHom (ZMod 2)).comp (Pi.evalAddMonoidHom (fun _ => ℤ) 0)

/-- Reduction `ℤ¹ → ℤ/2` is surjective. -/
theorem modTwo_surjective : Function.Surjective modTwo := fun y => by
  obtain ⟨j, rfl⟩ := ZMod.intCast_surjective y
  exact ⟨fun _ => j, rfl⟩

/-- `ℤ¹ → ℤ¹ → ℤ/2` is exact. -/
theorem exact_twoMul : Function.Exact twoMul modTwo := by
  intro y
  change ((y 0 : ℤ) : ZMod 2) = 0 ↔ _
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun _ => c, funext fun j => ?_⟩
    rw [Subsingleton.elim j 0]
    simp only [twoMul, zsmul_eq_mul, Int.cast_ofNat, Fin.isValue, AddMonoidHom.mk'_apply,
      Pi.mul_apply, Pi.ofNat_apply, hc, Nat.cast_ofNat]
  · rintro ⟨v, rfl⟩
    exact ⟨v 0, by simp only [twoMul, zsmul_eq_mul, Int.cast_ofNat, Fin.isValue,
      AddMonoidHom.mk'_apply, Pi.mul_apply, Pi.ofNat_apply, Nat.cast_ofNat]⟩

/-- `ℤ¹` in `Lat(S)`. -/
def latInt (S : Set Nat.Primes) : AddCommGrpCat.LatticeOrFiniteSGroup.{0} S :=
  ⟨AddCommGrpCat.of (Fin 1 → ℤ), isLatticeOrFiniteSGroup_int S⟩

/-- `ℤ/2` in `Lat(S)`, `2 ∈ S`. -/
def latTwo {S : Set Nat.Primes} (h2 : two ∈ S) : AddCommGrpCat.LatticeOrFiniteSGroup.{0} S :=
  ⟨AddCommGrpCat.of (ZMod 2), Or.inr (isAddSGroup_zmod 2 fun _ hq =>
    (eq_two_of_dvd_pow (k := 1) hq) ▸ h2)⟩

/-- Two `X ↦ X[S^∞]` with the same section `s` have the same `toFun`. -/
theorem TorsionPart.toFun_eq_of_extend_eq {S : Set Nat.Primes} {C : SSet.{1}}
    {T₁ T₂ : TorsionPart.{0} S C} (h : T₁.extend = T₂.extend) : T₁.toFun = T₂.toFun :=
  (cancel_mono (torsionObjects S C).ι).1 (by rw [T₁.toFun_ι, T₂.toFun_ι, h])

end TorsionObjectSanity
