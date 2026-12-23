/-
Tests for classes and the product of the Grothendieck ring of category O.
-/
import Canon.GarsideBaxter.GrothendieckRing
import Canon.Lemmas.GarsideBaxter.Baxter.OneDimensionalWeights
import Canon.Lemmas.GarsideBaxter.Borel.HighestWeight
import Canon.Lemmas.GarsideBaxter.Loop.BorelHopf
import Canon.Lemmas.GarsideBaxter.Loop.Tensor
import Canon.Lemmas.GarsideBaxter.QChar.DirectSum
import Canon.Lemmas.GarsideBaxter.QChar.GrothendieckMul
import Canon.Lemmas.GarsideBaxter.QChar.TrivialModule
import Canon.Lemmas.GarsideBaxter.Examples.CharacterClasses
import Canon.Lemmas.GarsideBaxter.Examples.EvalPair
import Canon.Lemmas.GarsideBaxter.Examples.PrefundamentalSlTwo

/-!
# Tests for the Grothendieck ring of category `O`

For `sl(2)` and `q` not a root of unity:

* the class of `[μ]` is `[L(μ)]`, that of two copies twice it, that of a sum of distinct
  `[μ_n]`, `n ≥ 0`, the sum of all the `[L(μ_n)]`; the infinite-dimensional `L^+_b` and the
  evaluation module are each their one simple class, and the self-extension of the latter, which
  is not split, is twice that class;
* the ring contains these classes, also the infinite sum `∑ [L(q^(-2n))]` and differences, and
  neither the sum `∑ [L(q^(2n))]` going up, nor that of all `[L(1 - b z)]` in one weight, nor the
  indicator of a non-invertible series;
* in general the classes are finite and additive on exact sequences, the group is that of the
  formal sums satisfying the conditions of `ℰ_ℓ`, and
  the product is that of tensor products, with unit `[1]` and finite sums;
* `[μ][ν] = [μν]` with coefficients, `[μ]` shifts an infinite sum, `[1]` fixes `[L^+_b]`, the
  product of the classes of the evaluation modules at `a` and `a q⁻²` contains `[L(1)]`, and
  nothing is produced from ℓ-weights without modules.
-/

namespace GarsideBaxter

namespace GrothendieckSanity

open QuantumGroup QuantumGroup.QuantumAffine QuantumGroup.QuantumAffine.Borel SlTwoModels
open scoped ModuleCat

section general

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- Property. The class of a simple module `L(Ψ)` is `[L(Ψ)]`, `Ψ` being its only highest
ℓ-weight. -/
theorem grothendieckClass_simple (V : ModuleCat.{0} (borel C q)) {Ψ : I → PowerSeries ℂ}
    (h : IsSimpleOfLWeight C q V Ψ) (huniq : ∀ Φ, IsHighestLWeight C q V Φ → Φ = Ψ) :
    Borel.grothendieckClass C q V = Borel.lClass Ψ := by
  have := h.1
  funext Φ
  rw [Borel.grothendieckClass, Borel.lClass]
  split_ifs with hΦ
  · subst hΦ
    simp [(Multiplicity.simple_multiplicity V Φ).1 h]
  · simp [(Multiplicity.simple_multiplicity V Φ).2 fun h' => hΦ (huniq Φ h'.2)]

/-- Property. Where a coefficient of a class is nonzero, the constant terms form a weight below
one of finitely many weights of the module. -/
theorem grothendieckClass_support {V : ModuleCat.{0} (borel C q)}
    (hV : IsCategoryO C q V) :
    ∃ S : Finset (I → ℂˣ), ∀ Φ, Borel.grothendieckClass C q V Φ ≠ 0 →
      ∃ top ∈ S, ∃ ω ∈ Borel.weightsBelow C q top,
        ∀ i, PowerSeries.constantCoeff (Φ i) = (ω i : ℂ) := by
  obtain ⟨hd, -, S, hS⟩ := hV
  refine ⟨S, fun Φ hΦ => ?_⟩
  by_contra hnone
  refine hΦ ?_
  rw [Borel.grothendieckClass, Multiplicity.eq_zero_of_no_step V Φ fun N P hNP hq' => hnone ?_]
  · rfl
  have := Borel.nontrivial_of_isSimpleOfLWeight hq'
  obtain ⟨v, hv, -, -, hphi⟩ := Borel.exists_generator hq'.2
  have hk : ∀ i, Borel.k C q 1 i • v = PowerSeries.constantCoeff (Φ i) • v := fun i => by
    obtain ⟨h, e⟩ := hphi i 0
    rwa [show (⟨_, h⟩ : borel C q) = Borel.k C q 1 i from
      Subtype.ext (congrArg (toLoop C q) (phi_zero 1 i)),
      PowerSeries.coeff_zero_eq_constantCoeff_apply] at e
  have hne : ∀ i, PowerSeries.constantCoeff (Φ i) ≠ 0 := fun i h0 => hv <| by
    have hinv : Borel.k C q (-1) i * Borel.k C q 1 i = 1 := Subtype.ext (by
      simpa [Borel.k, ← map_mul] using congrArg (toLoop C q) (k_mul_k_neg (-1 : ℤˣ) i))
    rw [← one_smul (borel C q) v, ← hinv, mul_smul, hk, h0, zero_smul, smul_zero]
  set ω : I → ℂˣ := fun i => Units.mk0 _ (hne i)
  have hω : Borel.weightSpace C q V ω ≠ ⊥ := fun hbot => hv <| by
    have := (QChar.weightSpace_subquotient_eq_bot_iff hd N P ω).2 fun x _ hx => by
      rw [hbot, Submodule.mem_bot] at hx
      exact hx ▸ N.zero_mem
    exact (Submodule.eq_bot_iff _).1 this v (QChar.mem_weightSpace.2 hk)
  obtain ⟨top, htop, n, hn⟩ := hS ω hω
  exact ⟨top, htop, ω, ⟨n, hn⟩, fun i => rfl⟩

/-- Property. Every element of the group has its constant terms below finitely many weights. -/
theorem grothendieckGroup_support {c : (I → PowerSeries ℂ) → ℤ}
    (hc : c ∈ Borel.grothendieckGroup C q) :
    ∃ S : Finset (I → ℂˣ), ∀ Φ, c Φ ≠ 0 → ∃ top ∈ S, ∃ ω ∈ Borel.weightsBelow C q top,
      ∀ i, PowerSeries.constantCoeff (Φ i) = (ω i : ℂ) := by
  classical
  induction hc using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨V, hV, rfl⟩ := hx
    exact grothendieckClass_support hV
  | zero => exact ⟨∅, fun Φ h => absurd rfl h⟩
  | add x y _ _ hx hy =>
    obtain ⟨S, hS⟩ := hx
    obtain ⟨T, hT⟩ := hy
    refine ⟨S ∪ T, fun Φ h => ?_⟩
    rcases ne_or_eq (x Φ) 0 with hx' | hx'
    · obtain ⟨top, ht, h'⟩ := hS Φ hx'
      exact ⟨top, Finset.mem_union_left _ ht, h'⟩
    · obtain ⟨top, ht, h'⟩ := hT Φ (by simpa [hx'] using h)
      exact ⟨top, Finset.mem_union_right _ ht, h'⟩
  | neg x _ hx =>
    obtain ⟨S, hS⟩ := hx
    exact ⟨S, fun Φ h => hS Φ (by simpa using h)⟩

section category

variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
include hC hind hq

/-- A term of the expansion, read on any simple object of that highest ℓ-weight. -/
theorem simpleTerm_eq {c : (I → PowerSeries ℂ) → ℤ} {Ψ : I → PowerSeries ℂ}
    {L : ModuleCat.{0} (borel C q)}
    (h : c Ψ ≠ 0 → IsCategoryO C q L ∧ IsSimpleOfLWeight C q L Ψ) (Φ : I → PowerSeries ℂ) :
    c Ψ * QChar.simpleCharacter C q Ψ Φ = c Ψ * Borel.qCharacter C q L Φ := by
  rcases eq_or_ne (c Ψ) 0 with hc | hc
  · rw [hc, zero_mul, zero_mul]
  · obtain ⟨hO, hs⟩ := h hc
    rw [QChar.simpleCharacter_eq hC hind hq hO hs ⟨L, hO, hs⟩]

/-- Link. The class with multiplicities in `ℕ∞` of `QuantumAffine.Borel.grothendieckClass` and the
integral class agree on objects of `O`: each coefficient is one and the same natural number. -/
theorem grothendieckClass_eq_borelClass {V : ModuleCat.{0} (borel C q)} (hV : IsCategoryO C q V)
    (Ψ : I → PowerSeries ℂ) :
    ∃ n : ℕ, QuantumAffine.Borel.grothendieckClass C q V Ψ = n ∧
      GarsideBaxter.Borel.grothendieckClass C q V Ψ = n :=
  ⟨_, (ENat.natCast_toNat (QChar.compositionMultiplicity_ne_top hC hind hq hV Ψ)).symm, rfl⟩

/-- Property. In category `O` every multiplicity is finite, so no infinite one is read as `0`. -/
theorem grothendieckClass_finite {V : ModuleCat.{0} (borel C q)} (hV : IsCategoryO C q V)
    (Ψ : I → PowerSeries ℂ) :
    compositionMultiplicity C q V Ψ ≠ ⊤ :=
  QChar.compositionMultiplicity_ne_top hC hind hq hV Ψ

/-- Property. Classes are additive on short exact sequences in `O`, split or not. -/
theorem grothendieckClass_exact {N V P : ModuleCat.{0} (borel C q)} (hV : IsCategoryO C q V)
    (f : N →ₗ[borel C q] V) (g : V →ₗ[borel C q] P) (hf : Function.Injective f)
    (hg : Function.Surjective g) (hex : Function.Exact f g) :
    Borel.grothendieckClass C q V = Borel.grothendieckClass C q N + Borel.grothendieckClass C q P :=
  QChar.grothendieckClass_add_of_exact hC hind hq hV f g hf hg hex

/-- Property. Objects of `O` with the same q-character have the same class. -/
theorem grothendieckClass_qCharacter {V W : ModuleCat.{0} (borel C q)} (hV : IsCategoryO C q V)
    (hW : IsCategoryO C q W) (h : Borel.qCharacter C q V = Borel.qCharacter C q W) :
    Borel.grothendieckClass C q V = Borel.grothendieckClass C q W :=
  QChar.grothendieckClass_eq_of_qCharacter_eq hC hind hq hV hW h

/-- Property. The class of a simple object `L(Ψ)` of `O` is `[L(Ψ)]`. -/
theorem grothendieckClass_simple_object {V : ModuleCat.{0} (borel C q)} (hV : IsCategoryO C q V)
    {Ψ : I → PowerSeries ℂ} (h : IsSimpleOfLWeight C q V Ψ) :
    Borel.grothendieckClass C q V = Borel.lClass Ψ :=
  QChar.grothendieckClass_simple hC hind hq hV h

/-- Property. The q-character of an object is the expansion of its class in the q-characters
of the simple objects, each simple factor being an object of `O`. -/
theorem grothendieckClass_expansion {V : ModuleCat.{0} (borel C q)} (hV : IsCategoryO C q V) :
    (∀ Ψ, Borel.grothendieckClass C q V Ψ ≠ 0 →
      ∃ L : ModuleCat.{0} (borel C q), IsCategoryO C q L ∧ IsSimpleOfLWeight C q L Ψ) ∧
    ∀ L : (I → PowerSeries ℂ) → ModuleCat.{0} (borel C q),
      (∀ Ψ, Borel.grothendieckClass C q V Ψ ≠ 0 →
        IsCategoryO C q (L Ψ) ∧ IsSimpleOfLWeight C q (L Ψ) Ψ) →
      ∀ Φ, Borel.qCharacter C q V Φ =
        ∑ᶠ Ψ, Borel.grothendieckClass C q V Ψ * Borel.qCharacter C q (L Ψ) Φ := by
  refine ⟨(QChar.grothendieckClass_mem_admissible hC hind hq hV).1, fun L hL Φ => ?_⟩
  rw [← QChar.expansion_grothendieckClass hC hind hq hV]
  exact finsum_congr fun Ψ => simpleTerm_eq hC hind hq (hL Ψ) Φ

/-- Property. The elements of the group are formal sums of rational ℓ-weights, with weights
below finitely many and finitely many ℓ-weights of each weight. -/
theorem grothendieckGroup_le : Borel.grothendieckGroup C q ≤ Borel.lCharacterGroup C q :=
  QChar.grothendieckGroup_le_lCharacterGroup hC hind hq

/-- Property. The group is that of all formal sums of simple classes whose ℓ-weights meet the
finiteness conditions of `ℰ_ℓ`: each such sum is a difference of the classes of two objects. -/
theorem grothendieckGroup_eq : Borel.grothendieckGroup C q = Borel.lCharacterGroup C q :=
  le_antisymm (QChar.grothendieckGroup_le_lCharacterGroup hC hind hq)
    (QChar.lCharacterGroup_le_grothendieckGroup hC hind hq)

/-- Property. The supremum in `tensorMultiplicity` has one value: it is read on any tensor
product of simple objects of these highest ℓ-weights. -/
theorem tensorMultiplicity_unique {M N T : ModuleCat.{0} (borel C q)} {Ψ Λ : I → PowerSeries ℂ}
    (hM : IsCategoryO C q M) (hMs : IsSimpleOfLWeight C q M Ψ) (hN : IsCategoryO C q N)
    (hNs : IsSimpleOfLWeight C q N Λ)
    (hT : QuantumAffine.Borel.IsTensorProduct C q ![M, N] T) :
    Borel.tensorMultiplicity C q Ψ Λ = Borel.grothendieckClass C q T :=
  QChar.tensorMultiplicity_eq_grothendieckClass hC hind hq hM hMs hN hNs hT

/-- Property. For two elements of the group each coefficient of the product is a finite sum. -/
theorem grothendieckMul_finite {x y : (I → PowerSeries ℂ) → ℤ}
    (hx : x ∈ Borel.grothendieckGroup C q) (hy : y ∈ Borel.grothendieckGroup C q)
    (Φ : I → PowerSeries ℂ) :
    (Function.support fun p : (I → PowerSeries ℂ) × (I → PowerSeries ℂ) =>
      x p.1 * y p.2 * Borel.tensorMultiplicity C q p.1 p.2 Φ).Finite :=
  QChar.finite_grothendieckMul_terms hC hind hq
    (fun _ _ => Borel.exists_tensorProduct hC hind hq _) hx hy Φ

/-- Property. `[M ⊗ N] = [M][N]` for all objects of `O`, simple or not. -/
theorem grothendieckMul_grothendieckClass {M N T : ModuleCat.{0} (borel C q)} (hM : IsCategoryO C q
    M)
    (hN : IsCategoryO C q N) (hT : QuantumAffine.Borel.IsTensorProduct C q ![M, N] T) :
    Borel.grothendieckClass C q T =
      Borel.grothendieckMul C q (Borel.grothendieckClass C q M) (Borel.grothendieckClass C q N) :=
  QChar.grothendieckClass_tensorProduct hC hind hq (fun _ _ => Borel.exists_tensorProduct hC hind hq
      _)
    hM hN hT

/-- Property. The group is closed under the product. -/
theorem grothendieckMul_mem {x y : (I → PowerSeries ℂ) → ℤ}
    (hx : x ∈ Borel.grothendieckGroup C q) (hy : y ∈ Borel.grothendieckGroup C q) :
    Borel.grothendieckMul C q x y ∈ Borel.grothendieckGroup C q :=
  QChar.grothendieckMul_mem_grothendieckGroup hC hind hq
    (fun _ _ => Borel.exists_tensorProduct hC hind hq _) hx hy

/-- Property. The expansion in the q-characters of the simple objects carries the product of
the group to the product of `ℰ_ℓ`. -/
theorem grothendieckMul_expansion (L : (I → PowerSeries ℂ) → ModuleCat.{0} (borel C q))
    (hL : ∀ Ψ, IsRationalLWeight Ψ → IsCategoryO C q (L Ψ) ∧ IsSimpleOfLWeight C q (L Ψ) Ψ)
    {x y : (I → PowerSeries ℂ) → ℤ}
    (hx : x ∈ Borel.grothendieckGroup C q) (hy : y ∈ Borel.grothendieckGroup C q) :
    (fun Φ => ∑ᶠ Ψ, Borel.grothendieckMul C q x y Ψ * Borel.qCharacter C q (L Ψ) Φ) =
      Borel.lCharacterMul (fun Φ => ∑ᶠ Ψ, x Ψ * Borel.qCharacter C q (L Ψ) Φ)
        (fun Φ => ∑ᶠ Ψ, y Ψ * Borel.qCharacter C q (L Ψ) Φ) := by
  have hA := QChar.grothendieckGroup_le_admissible hC hind hq
  have hE := QChar.grothendieckGroup_le_lCharacterGroup hC hind hq
  have key : ∀ {c}, c ∈ Borel.grothendieckGroup C q →
      (fun Φ => ∑ᶠ Ψ, c Ψ * Borel.qCharacter C q (L Ψ) Φ) = QChar.expansion C q c :=
    fun hc => funext fun Φ => finsum_congr fun Ψ =>
      (simpleTerm_eq hC hind hq (fun h => hL Ψ ((hE hc).1 Ψ h)) Φ).symm
  rw [key hx, key hy, key (grothendieckMul_mem hC hind hq hx hy)]
  exact QChar.expansion_grothendieckMul hC hind hq
    (fun _ _ => Borel.exists_tensorProduct hC hind hq _) (hA hx) (hE hx) (hA hy) (hE hy)

/-- Property. The class of the trivial module is the unit of the whole ring. -/
theorem grothendieckMul_trivial {V : ModuleCat.{0} (borel C q)} (hV : IsSimpleOfLWeight C q V 1)
    {x : (I → PowerSeries ℂ) → ℤ} (hx : x ∈ Borel.grothendieckGroup C q) :
    Borel.grothendieckMul C q (Borel.grothendieckClass C q V) x = x :=
  QChar.grothendieckMul_one hC hind hq (fun _ _ => Borel.exists_tensorProduct hC hind hq _) hV hx

/-- Property. On the group the product is commutative, associative and additive in each
factor. -/
theorem grothendieckMul_laws {x y z : (I → PowerSeries ℂ) → ℤ}
    (hx : x ∈ Borel.grothendieckGroup C q) (hy : y ∈ Borel.grothendieckGroup C q)
    (hz : z ∈ Borel.grothendieckGroup C q) :
    Borel.grothendieckMul C q x y = Borel.grothendieckMul C q y x ∧
      Borel.grothendieckMul C q (Borel.grothendieckMul C q x y) z =
        Borel.grothendieckMul C q x (Borel.grothendieckMul C q y z) ∧
      Borel.grothendieckMul C q (x + y) z =
        Borel.grothendieckMul C q x z + Borel.grothendieckMul C q y z := by
  have hex : ∀ M N : ModuleCat.{0} (borel C q),
      ∃ T, QuantumAffine.Borel.IsTensorProduct C q ![M, N] T :=
    fun _ _ => Borel.exists_tensorProduct hC hind hq _
  have hA := QChar.grothendieckGroup_le_admissible hC hind hq
  have hL := grothendieckGroup_le hC hind hq
  have hM := fun {a b : (I → PowerSeries ℂ) → ℤ} (ha : a ∈ Borel.grothendieckGroup C q)
    (hb : b ∈ Borel.grothendieckGroup C q) => grothendieckMul_mem hC hind hq ha hb
  have he := fun {a b : (I → PowerSeries ℂ) → ℤ} (ha : a ∈ Borel.grothendieckGroup C q)
    (hb : b ∈ Borel.grothendieckGroup C q) =>
      QChar.expansion_grothendieckMul hC hind hq hex (hA ha) (hL ha) (hA hb) (hL hb)
  refine ⟨QChar.eq_of_expansion_eq hC hind hq (hA (hM hx hy)) (hA (hM hy hx)) ?_,
    QChar.eq_of_expansion_eq hC hind hq (hA (hM (hM hx hy) hz)) (hA (hM hx (hM hy hz))) ?_, ?_⟩
  · rw [he hx hy, he hy hx, Baxter.lCharacterMul_comm]
  · have hE := fun {a : (I → PowerSeries ℂ) → ℤ} (ha : a ∈ Borel.grothendieckGroup C q) =>
      QChar.expansion_mem_lCharacterGroup hC hind hq ha
    rw [he (hM hx hy) hz, he hx hy, he hx (hM hy hz), he hy hz,
      Baxter.lCharacterMul_assoc hC hq (hE hx) (hE hy) (hE hz)]
  · funext Φ
    simp only [Borel.grothendieckMul, Pi.add_apply, add_mul]
    exact finsum_add_distrib (grothendieckMul_finite hC hind hq hx hz Φ)
      (grothendieckMul_finite hC hind hq hy hz Φ)

end category

/-- Non-example. The indicator of a series that is not invertible is not in the group. -/
theorem lClass_X_notMem [Nonempty I] :
    Borel.lClass (fun _ : I => (PowerSeries.X : PowerSeries ℂ)) ∉ Borel.grothendieckGroup C q := by
  intro h
  obtain ⟨S, hS⟩ := grothendieckGroup_support h
  obtain ⟨-, -, ω, -, hω⟩ := hS (fun _ => PowerSeries.X) (by simp [Borel.lClass])
  exact (ω (Classical.arbitrary I)).ne_zero (by simpa using (hω (Classical.arbitrary I)).symm)

open Classical in
/-- Value. Only the ℓ-weights with modules contribute: a class without one gives zero. -/
theorem grothendieckMul_X [Nonempty I] (d : (I → PowerSeries ℂ) → ℤ) :
    Borel.grothendieckMul C q (Borel.lClass fun _ => PowerSeries.X) d = 0 := by
  funext Φ
  refine finsum_eq_zero_of_forall_eq_zero fun p => ?_
  rcases eq_or_ne p.1 fun _ => PowerSeries.X with h | h
  · have hnone : ∀ M : ModuleCat.{0} (borel C q), ¬ IsSimpleOfLWeight C q M p.1 := by
      intro M hM
      have := Borel.nontrivial_of_isSimpleOfLWeight hM
      obtain ⟨v, hv, -, -, hphi⟩ := Borel.exists_generator hM.2
      obtain ⟨i⟩ := ‹Nonempty I›
      obtain ⟨hm, e⟩ := hphi i 0
      rw [show (⟨_, hm⟩ : borel C q) = Borel.k C q 1 i from
        Subtype.ext (congrArg (toLoop C q) (phi_zero 1 i)), h] at e
      have hinv : Borel.k C q (-1) i * Borel.k C q 1 i = 1 := Subtype.ext (by
        simpa [Borel.k, ← map_mul] using congrArg (toLoop C q) (k_mul_k_neg (-1 : ℤˣ) i))
      refine hv ?_
      rw [← one_smul (borel C q) v, ← hinv, mul_smul, e]
      simp
    have h0 : Borel.tensorMultiplicity C q p.1 p.2 Φ = 0 := by
      have : ∀ M N T : ModuleCat.{0} (borel C q), ¬ (IsSimpleOfLWeight C q M p.1 ∧
          IsSimpleOfLWeight C q N p.2 ∧ QuantumAffine.Borel.IsTensorProduct C q ![M, N] T) :=
        fun M N T hh => hnone M hh.1
      simp [Borel.tensorMultiplicity, this]
    rw [h0, mul_zero]
  · simp [Borel.lClass, h]

end general

variable {q : ℂˣ} (hq : ¬ IsOfFinOrder q) {ι : Type} (μ : ι → ℂˣ)

open Classical in
/-- Value. The class of a sum of distinct `[μ_p]` is `∑_p [L(μ_p)]`, however many there are. -/
theorem grothendieckClass_charSum (hμ : Function.Injective μ) :
    Borel.grothendieckClass CartanDatum.slTwo q (charSum hq μ) =
      fun Φ => if ∃ p, Φ = constantLWeight (fun _ => μ p) then 1 else 0 := by
  funext Φ
  rw [Borel.grothendieckClass]
  split_ifs with h
  · obtain ⟨p, rfl⟩ := h
    simp [multiplicity_charSum hq μ hμ p]
  · simp [multiplicity_charSum_eq_zero hq μ hμ h]

/-- Value. The class of `[μ]` is `[L(μ)]`. -/
theorem grothendieckClass_char (ν : ℂˣ) :
    Borel.grothendieckClass CartanDatum.slTwo q (charSum hq fun _ : Fin 1 => ν) =
      Borel.lClass (constantLWeight fun _ => ν) := by
  rw [grothendieckClass_charSum hq _ fun a b _ => Subsingleton.elim a b]
  funext Φ
  by_cases h : Φ = constantLWeight fun _ => ν <;> simp [Borel.lClass, h]

/-- Value. The class of the zero module is `0`. -/
theorem grothendieckClass_zero :
    Borel.grothendieckClass CartanDatum.slTwo q (charSum hq (fun x : Fin 0 => x.elim0)) = 0 := by
  rw [grothendieckClass_charSum hq _ fun a => a.elim0]
  funext Φ
  simp

/-- Value. Two copies of `[ν]` have the class `2 [L(ν)]`: not the class of the support. -/
theorem grothendieckClass_double (ν : ℂˣ) :
    Borel.grothendieckClass CartanDatum.slTwo q (charSum hq fun _ : Fin 2 => ν) (constantLWeight fun
        _ => ν)
        = 2 := by
  rw [Borel.grothendieckClass, multiplicity_charSum_double hq ν]
  rfl

/-- The module `L^+_b`. -/
noncomputable abbrev prefundamental (b : ℂˣ) : ModuleCat.{0} (borel CartanDatum.slTwo q) :=
  RepModule.cat (SlTwo.prefundamentalRep hq b)

/-- `L^+_b` is the simple module of highest ℓ-weight `1 - b z`. -/
theorem prefundamental_simple (b : ℂˣ) :
    IsSimpleOfLWeight CartanDatum.slTwo q (prefundamental hq b) (prefundamentalLWeight 0 b 1) :=
  Multiplicity.isSimpleOfLWeight_congr (RepModule.catEquiv _)
    (SlTwo.prefundamental_isSimpleOfLWeight hq b)

/-- Value. The class of the infinite-dimensional `L^+_b` is `[L(1 - b z)]`. -/
theorem grothendieckClass_prefundamental (b : ℂˣ) :
    Borel.grothendieckClass CartanDatum.slTwo q (prefundamental hq b) = Borel.lClass
        (prefundamentalLWeight 0
        b 1) :=
  grothendieckClass_simple _ (prefundamental_simple hq b) fun _ hΦ =>
    Borel.IsHighestLWeight.unique (C := CartanDatum.slTwo) (CartanDatum.isFiniteType_typeA 1)
      SlTwo.slTwo_isIndecomposable hq hΦ (prefundamental_simple hq b).2

include hq in
/-- Example. Classes, differences of classes and the sum `∑_n [L(q^(-2n))]` are in the ring. -/
theorem mem_examples (b : ℂˣ) :
    Borel.lClass (prefundamentalLWeight 0 b 1) - 2 • Borel.lClass (constantLWeight fun _ => b) ∈
        Borel.grothendieckGroup CartanDatum.slTwo q ∧
      (open Classical in fun Φ : Fin 1 → PowerSeries ℂ =>
          if ∃ n : ℕ, Φ = constantLWeight (fun _ => qPow CartanDatum.slTwo q 0 ^ (-2 * (n : ℤ)))
              then (1 : ℤ)
          else 0) ∈ Borel.grothendieckGroup CartanDatum.slTwo q := by
  refine ⟨sub_mem ?_ (nsmul_mem ?_ 2), ?_⟩
  · rw [← grothendieckClass_prefundamental hq b]
    refine AddSubgroup.subset_closure ⟨_, ?_, rfl⟩
    exact QChar.isCategoryO_of_injective (SlTwo.prefundamental_isCategoryO hq b)
      (f := (RepModule.catEquiv _).symm.toLinearMap) (RepModule.catEquiv _).symm.injective
  · rw [← grothendieckClass_char hq b]
    exact AddSubgroup.subset_closure ⟨_, charSum_isCategoryO hq _
      (fun x y _ => Subsingleton.elim x y) b fun _ => ⟨0, by simp⟩, rfl⟩
  · have hinj : Function.Injective fun n : ℕ => qPow CartanDatum.slTwo q 0 ^ (-2 * (n : ℤ)) :=
      fun m n h => SlTwo.qPow_zpow_injective hq h
    rw [← grothendieckClass_charSum hq _ hinj]
    exact AddSubgroup.subset_closure ⟨_, charSum_isCategoryO hq _ hinj 1 fun n => ⟨n, by simp⟩,
      rfl⟩

include hq in
/-- Non-example. The sum `∑_n [L(q^(2n))]` going up is not in the ring. -/
theorem upSum_notMem :
    (open Classical in fun Φ : Fin 1 → PowerSeries ℂ =>
        if ∃ n : ℕ, Φ = constantLWeight (fun _ => qPow CartanDatum.slTwo q 0 ^ (2 * (n : ℤ))) then
            (1 : ℤ)
        else 0) ∉ Borel.grothendieckGroup CartanDatum.slTwo q := by
  classical
  intro h
  obtain ⟨S, hS⟩ := grothendieckGroup_support h
  have hbound : ∀ n : ℕ, ∃ top ∈ S, ∃ k : ℕ,
      qPow CartanDatum.slTwo q 0 ^ (2 * (n : ℤ) + 2 * (k : ℤ)) = top 0 := by
    intro n
    obtain ⟨top, htop, ω, ⟨k, hk⟩, hω⟩ :=
      hS (constantLWeight fun _ => qPow CartanDatum.slTwo q 0 ^ (2 * (n : ℤ)))
        (by rw [if_pos ⟨n, rfl⟩]; exact one_ne_zero)
    refine ⟨top, htop, k 0, ?_⟩
    have h0 := congrFun hk 0
    have hω0 : qPow CartanDatum.slTwo q 0 ^ (2 * (n : ℤ)) = ω 0 :=
      Units.ext (by simpa [constantLWeight] using hω 0)
    simp only [Borel.weightCharacter, Pi.mul_apply, Pi.inv_apply, Pi.pow_apply,
      Fin.prod_univ_one, CartanDatum.slTwo.cartan_diag] at h0
    rw [zpow_add, hω0, h0, ← zpow_natCast (qPow CartanDatum.slTwo q 0 ^ (2 : ℤ)), ← zpow_mul,
      inv_mul_cancel_right]
  have hinj := injective_zpow_iff_not_isOfFinOrder.2 (SlTwo.qPow_not_isOfFinOrder hq)
  have hfin : ({z : ℤ | ∃ top ∈ S, qPow CartanDatum.slTwo q 0 ^ z = top 0}).Finite := by
    refine Set.Finite.of_finite_image (f := fun z => qPow CartanDatum.slTwo q 0 ^ z) ?_ hinj.injOn
    refine (S.finite_toSet.image fun t => t 0).subset ?_
    rintro _ ⟨z, ⟨top, ht, he⟩, rfl⟩
    exact ⟨top, ht, he.symm⟩
  obtain ⟨B, hB⟩ := hfin.bddAbove
  obtain ⟨top, htop, k, hk⟩ := hbound (B.toNat + 1)
  have := hB ⟨top, htop, hk⟩
  omega

include hq in
/-- Non-example. The sum of all `[L(1 - b z)]`, which have one weight, is not in the ring. -/
theorem oneWeightSum_notMem :
    (open Classical in fun Φ : Fin 1 → PowerSeries ℂ =>
        if ∃ b : ℂˣ, Φ = prefundamentalLWeight 0 b 1 then (1 : ℤ) else 0) ∉
      Borel.grothendieckGroup CartanDatum.slTwo q := by
  classical
  intro h
  have hinj : Function.Injective fun b : ℂˣ =>
      (prefundamentalLWeight 0 b 1 : Fin 1 → PowerSeries ℂ) := fun b b' e => Units.ext <| by
    simpa [prefundamentalLWeight] using congrArg (PowerSeries.coeff 1) (congrFun e 0)
  have : Infinite ℂˣ := Infinite.of_injective
    (fun n : ℕ => qPow CartanDatum.slTwo q 0 ^ (-2 * (n : ℤ)))
    fun _ _ h => SlTwo.qPow_zpow_injective hq h
  refine Set.infinite_range_of_injective hinj (((grothendieckGroup_le (C := CartanDatum.slTwo)
    (CartanDatum.isFiniteType_typeA 1) SlTwo.slTwo_isIndecomposable hq h).2.2 1).subset ?_)
  rintro _ ⟨b, rfl⟩
  exact ⟨by beta_reduce; rw [if_pos ⟨b, rfl⟩]; exact one_ne_zero,
    fun i => by simp [prefundamentalLWeight, Fin.eq_zero i]⟩

/-- `[ν]` is the simple module of the constant ℓ-weight `ν`. -/
theorem char_simple (ν : ℂˣ) :
    IsSimpleOfLWeight CartanDatum.slTwo q (charSum hq fun _ : Fin 1 => ν) (constantLWeight fun _ =>
        ν) := by
  refine Baxter.isSimpleOfLWeight_of_finrank_eq_one (C := CartanDatum.slTwo)
      (CartanDatum.isFiniteType_typeA 1)
    SlTwo.slTwo_isIndecomposable hq ?_ ((Submodule.ne_bot_iff _).2
      ⟨_, single_mem_weightSpace _ (fun _ : Fin 1 => ν) 0 1,
        (RepModule.toCat _).map_eq_zero_iff.not.2 (by simp)⟩)
  rw [← (RepModule.toCat (diagHom (SlTwo.qPow_sub_inv_ne_zero hq) fun _ : Fin 1 => ν)).finrank_eq]
  simp

include hq in
/-- Any module `L([ν])` is the character `ν`: one line on which `b` is `ν(b)`. -/
theorem exists_line (ν : ℂˣ) {M : ModuleCat.{0} (borel CartanDatum.slTwo q)}
    (hM : IsSimpleOfLWeight CartanDatum.slTwo q M (constantLWeight fun _ => ν)) :
    ∃ ψ : ℂ ≃ₗ[ℂ] M, ∀ (b : borel CartanDatum.slTwo q) (c : ℂ),
      b • ψ c = ψ (borelCharacter (SlTwo.qPow_sub_inv_ne_zero hq) ν b * c) := by
  obtain ⟨θ⟩ := Borel.IsSimpleOfLWeight.nonempty_equiv (C := CartanDatum.slTwo)
    (CartanDatum.isFiniteType_typeA 1) SlTwo.slTwo_isIndecomposable hq (char_simple hq ν) hM
  let u : ℂ ≃ₗ[ℂ] (Fin 1 →₀ ℂ) :=
    ((LinearEquiv.funUnique (Fin 1) ℂ ℂ).symm).trans
      (Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin 1)).symm
  refine ⟨(u.trans (RepModule.toCat (diagHom (SlTwo.qPow_sub_inv_ne_zero hq) fun _ => ν))).trans
    (θ.restrictScalars ℂ), fun b c => ?_⟩
  show b • θ (RepModule.toCat _ (u c)) = θ (RepModule.toCat _ (u _))
  rw [← map_smul, RepModule.smul_toCat]
  refine congrArg _ (congrArg _ (Finsupp.ext fun p => ?_))
  simp [u, diagHom_apply]

include hq in
/-- A twist of `N` by `ν` is the tensor product `[ν] ⊗ N`. -/
theorem isTensorProduct_line (ν : ℂˣ) {M N T : ModuleCat.{0} (borel CartanDatum.slTwo q)}
    (hM : IsSimpleOfLWeight CartanDatum.slTwo q M (constantLWeight fun _ => ν)) (g : N ≃ₗ[ℂ] T)
    (hk : ∀ s n, Borel.k CartanDatum.slTwo q s 0 • g n = ((ν ^ (s : ℤ) : ℂˣ) : ℂ) • g (Borel.k
        CartanDatum.slTwo q s 0 • n))
    (he : ∀ n, Borel.e CartanDatum.slTwo q 0 • g n = (ν : ℂ) • g (Borel.e CartanDatum.slTwo q 0 •
        n))
    (h0 : ∀ (h : toLoop CartanDatum.slTwo q (eZero CartanDatum.slTwo q [] 0) ∈ borel
        CartanDatum.slTwo q) n,
      (⟨_, h⟩ : borel CartanDatum.slTwo q) • g n = ((ν⁻¹ : ℂˣ) : ℂ) • g ((⟨_, h⟩ : borel
          CartanDatum.slTwo q) • n)) :
    QuantumAffine.Borel.IsTensorProduct CartanDatum.slTwo q ![M, N] T := by
  obtain ⟨ψ, hψ⟩ := exists_line hq ν hM
  refine Borel.isTensorProduct_pair
    ((TensorProduct.congr ψ.symm g).trans (TensorProduct.lid ℂ T)) (fun s i m n => ?_)
    (fun i m n => ?_) fun p m n => ?_
  · obtain ⟨c, rfl⟩ := ψ.surjective m
    rw [Fin.eq_zero i, hψ, borelCharacter_k]
    simp only [LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.symm_apply_apply,
      TensorProduct.lid_tmul]
    rw [smul_comm, hk, smul_smul, mul_comm]
  · obtain ⟨c, rfl⟩ := ψ.surjective m
    rw [Fin.eq_zero i, hψ, hψ, borelCharacter_e, borelCharacter_k]
    simp only [LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.symm_apply_apply,
      TensorProduct.lid_tmul, Units.val_one, zpow_one, zero_mul, zero_smul, zero_add]
    rw [smul_comm, he, smul_smul, mul_comm]
  · obtain ⟨⟨l, j⟩, hlj⟩ := p
    obtain ⟨rfl, rfl⟩ := isHighestRootPath_slTwo hlj
    obtain ⟨c, rfl⟩ := ψ.surjective m
    have hmem : toLoop CartanDatum.slTwo q (eZero CartanDatum.slTwo q [] 0) ∈ borel
        CartanDatum.slTwo q :=
      Algebra.subset_adjoin (Or.inr (Or.inr ⟨[], 0, hlj, rfl⟩))
    rw [show Borel.eNought CartanDatum.slTwo q ⟨([], 0), hlj⟩ = ⟨_, hmem⟩ from rfl, hψ, hψ,
        borelCharacter_eZero,
      borelCharacter_kZero]
    simp only [LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.symm_apply_apply,
      TensorProduct.lid_tmul, zero_mul, zero_smul, zero_add]
    rw [smul_comm, h0, smul_smul, mul_comm]

include hq in
/-- Value. The only simple factor of `L(μ) ⊗ L(ν)` is `L(μν)`, once. -/
theorem tensorMultiplicity_char (μ ν : ℂˣ) (Φ : Fin 1 → PowerSeries ℂ) :
    Borel.tensorMultiplicity CartanDatum.slTwo q (constantLWeight fun _ => μ) (constantLWeight fun
        _ => ν) Φ =
      Borel.lClass (constantLWeight fun _ => μ * ν) Φ := by
  rw [← grothendieckClass_char hq (μ * ν), Borel.grothendieckClass, Borel.tensorMultiplicity]
  congr 2
  have hT : ∀ {M N : ModuleCat.{0} (borel CartanDatum.slTwo q)},
      IsSimpleOfLWeight CartanDatum.slTwo q M (constantLWeight fun _ => μ) →
      IsSimpleOfLWeight CartanDatum.slTwo q N (constantLWeight fun _ => ν) →
        QuantumAffine.Borel.IsTensorProduct CartanDatum.slTwo q ![M, N] (charSum hq fun _ : Fin 1
            => μ * ν) := by
    intro M N hM hN
    obtain ⟨ψ, hψ⟩ := exists_line hq ν hN
    let u : ℂ ≃ₗ[ℂ] (Fin 1 →₀ ℂ) :=
      ((LinearEquiv.funUnique (Fin 1) ℂ ℂ).symm).trans
        (Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin 1)).symm
    refine isTensorProduct_line hq μ hM (ψ.symm.trans (u.trans (RepModule.toCat _)))
      (fun s n => ?_) (fun n => ?_) fun h n => ?_ <;> obtain ⟨c, rfl⟩ := ψ.surjective n <;>
      simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, hψ,
        RepModule.smul_toCat, ← map_smul] <;>
      refine congrArg _ (Finsupp.ext fun p => ?_) <;>
      simp [u, diagHom_apply, borelCharacter_k, borelCharacter_e, borelCharacter_eZero,
        mul_zpow, mul_assoc]
  refine le_antisymm (iSup_le fun M => iSup_le fun N => iSup_le fun T => iSup_le fun h => ?_) ?_
  · obtain ⟨e⟩ := Baxter.nonempty_equiv_of_isTensorProduct (hT h.1 h.2.1) h.2.2
    refine le_of_eq ?_
    refine (Multiplicity.multiplicity_congr e Φ).symm
  · have hμ := (lineStep hq (fun _ : Fin 1 => μ) 0).2
    have hν := (lineStep hq (fun _ : Fin 1 => ν) 0).2
    exact le_iSup_of_le (ModuleCat.of _ _) (le_iSup_of_le (ModuleCat.of _ _)
      (le_iSup_of_le _ (le_iSup_of_le ⟨hμ, hν, hT (M := ModuleCat.of _ _)
        (N := ModuleCat.of _ _) hμ hν⟩ le_rfl)))

include hq in
/-- Value. `a[μ] · b[ν] = a b [μν]`. -/
theorem grothendieckMul_char (μ ν : ℂˣ) (a b : ℤ) :
    Borel.grothendieckMul CartanDatum.slTwo q (a • Borel.lClass (constantLWeight fun _ => μ))
        (b • Borel.lClass (constantLWeight fun _ => ν)) =
      (a * b) • Borel.lClass (constantLWeight fun _ => μ * ν) := by
  funext Φ
  rw [Borel.grothendieckMul, finsum_eq_single _
    ((constantLWeight fun _ => μ), (constantLWeight fun _ => ν))
    fun p hp => by
      by_cases h1 : p.1 = constantLWeight fun _ => μ
      · have h2 : p.2 ≠ constantLWeight fun _ => ν := fun h2 => hp (Prod.ext h1 h2)
        simp [Borel.lClass, h2]
      · simp [Borel.lClass, h1]]
  rw [tensorMultiplicity_char hq]
  simp [Borel.lClass]

include hq in
open Classical in
/-- Value. The product is extended to infinite sums: `[μ] ∑_n [L(q^(-2n))]` is the shifted
sum. -/
theorem grothendieckMul_infinite (μ : ℂˣ) :
    Borel.grothendieckMul CartanDatum.slTwo q (Borel.lClass (constantLWeight fun _ => μ))
        (fun Φ => if ∃ n : ℕ, Φ = constantLWeight (fun _ => qPow CartanDatum.slTwo q 0 ^ (-2 * (n :
            ℤ))) then 1
          else 0) =
      fun Φ => if ∃ n : ℕ, Φ = constantLWeight (fun _ => μ * qPow CartanDatum.slTwo q 0 ^ (-2 * (n
          : ℤ))) then 1
          else 0 := by
  have hconst : ∀ {x y : ℂˣ}, (constantLWeight fun _ : Fin 1 => x) = constantLWeight (fun _ => y) →
      x = y := fun {x y} h => Units.ext <| by
    simpa [constantLWeight] using congrArg PowerSeries.constantCoeff (congrFun h 0)
  funext Φ
  rw [Borel.grothendieckMul]
  by_cases h : ∃ n : ℕ, Φ = constantLWeight (fun _ => μ * qPow CartanDatum.slTwo q 0 ^ (-2 * (n :
      ℤ)))
  · obtain ⟨n, rfl⟩ := h
    rw [if_pos ⟨n, rfl⟩, finsum_eq_single _
      ((constantLWeight fun _ => μ), constantLWeight fun _ => qPow CartanDatum.slTwo q 0 ^ (-2 * (n
          : ℤ)))
      fun p hp => by
        by_cases h1 : p.1 = constantLWeight fun _ => μ
        · by_cases h2 : ∃ m : ℕ, p.2 = constantLWeight (fun _ => qPow CartanDatum.slTwo q 0 ^ (-2 *
            (m : ℤ)))
          · obtain ⟨m, hm⟩ := h2
            rw [h1, hm, tensorMultiplicity_char hq]
            have hne : (constantLWeight fun _ : Fin 1 => μ * qPow CartanDatum.slTwo q 0 ^ (-2 * (n
                : ℤ))) ≠
                constantLWeight fun _ => μ * qPow CartanDatum.slTwo q 0 ^ (-2 * (m : ℤ)) := fun e =>
              hp (Prod.ext h1 (by rw [hm, mul_left_cancel (hconst e)]))
            simp only [Borel.lClass]
            rw [if_neg hne]
            simp
          · rw [if_neg h2]; simp
        · simp [Borel.lClass, h1]]
    rw [tensorMultiplicity_char hq, Borel.lClass, Borel.lClass, if_pos rfl, if_pos rfl,
      if_pos ⟨n, rfl⟩]
    norm_num
  · rw [if_neg h, finsum_eq_zero_of_forall_eq_zero fun p => ?_]
    by_cases h1 : p.1 = constantLWeight fun _ => μ
    · by_cases h2 : ∃ m : ℕ, p.2 = constantLWeight (fun _ => qPow CartanDatum.slTwo q 0 ^ (-2 * (m
        : ℤ)))
      · obtain ⟨m, hm⟩ := h2
        rw [h1, hm, tensorMultiplicity_char hq]
        simp only [Borel.lClass]
        rw [if_neg fun e => h ⟨m, e⟩]
        simp
      · rw [if_neg h2]
        simp
    · simp [Borel.lClass, h1]

/-- Value. `[1]` fixes the class of the infinite-dimensional `L^+_b`. -/
theorem grothendieckMul_unit (b : ℂˣ) :
    Borel.grothendieckMul CartanDatum.slTwo q (Borel.lClass 1) (Borel.lClass (prefundamentalLWeight
        0 b 1)) =
      Borel.grothendieckClass CartanDatum.slTwo q (prefundamental hq b) := by
  funext Φ
  rw [Borel.grothendieckMul, finsum_eq_single _ (1, prefundamentalLWeight 0 b 1) fun p hp => by
      by_cases h1 : p.1 = 1
      · have h2 : p.2 ≠ prefundamentalLWeight 0 b 1 := fun h2 => hp (Prod.ext h1 h2)
        simp [Borel.lClass, h2]
      · simp [Borel.lClass, h1]]
  simp only [Borel.lClass, if_pos, one_mul, Borel.grothendieckClass, Borel.tensorMultiplicity]
  congr 2
  have h1 : (1 : Fin 1 → PowerSeries ℂ) = constantLWeight fun _ => (1 : ℂˣ) :=
    funext fun i => by simp [constantLWeight]
  have hT : ∀ {M N : ModuleCat.{0} (borel CartanDatum.slTwo q)}, IsSimpleOfLWeight
      CartanDatum.slTwo q M 1 →
      QuantumAffine.Borel.IsTensorProduct CartanDatum.slTwo q ![M, N] N := fun {M N} hM =>
    isTensorProduct_line hq 1 (h1 ▸ hM) (LinearEquiv.refl ℂ N) (fun s n => by simp)
      (fun n => by simp) fun h n => by simp
  refine le_antisymm (iSup_le fun M => iSup_le fun N => iSup_le fun T => iSup_le fun h => ?_) ?_
  · obtain ⟨e⟩ := Baxter.nonempty_equiv_of_isTensorProduct (hT h.1) h.2.2
    obtain ⟨θ⟩ := Borel.IsSimpleOfLWeight.nonempty_equiv (C := CartanDatum.slTwo)
      (CartanDatum.isFiniteType_typeA 1) SlTwo.slTwo_isIndecomposable hq h.2.1
      (prefundamental_simple hq b)
    exact le_of_eq ((Multiplicity.multiplicity_congr (θ.symm.trans e) Φ).symm)
  · have hμ : IsSimpleOfLWeight CartanDatum.slTwo q (charSum hq fun _ : Fin 1 => (1 : ℂˣ)) 1 :=
      h1 ▸ char_simple hq 1
    exact le_iSup_of_le _ (le_iSup_of_le _ (le_iSup_of_le _
      (le_iSup_of_le ⟨hμ, prefundamental_simple hq b, hT hμ⟩ le_rfl)))

/-- Value. The class of the evaluation module at `a` is `[L(q (1 - a q⁻² z) / (1 - a z))]`. -/
theorem grothendieckClass_eval (a : ℂˣ) :
    Borel.grothendieckClass CartanDatum.slTwo q (evalBorelModule hq a) =
      Borel.lClass (evalTopSeries q a) :=
  grothendieckClass_simple _ (evalModule_isSimpleOfLWeight hq a) fun _ hΦ =>
    Borel.IsHighestLWeight.unique (C := CartanDatum.slTwo) (CartanDatum.isFiniteType_typeA 1)
      SlTwo.slTwo_isIndecomposable hq hΦ (evalModule_isSimpleOfLWeight hq a).2

/-- The self-extension of the evaluation module. -/
noncomputable abbrev jetBorelModule (a : ℂˣ) : ModuleCat.{0} (borel CartanDatum.slTwo q) :=
  RepModule.cat (jetHom (SlTwo.qPow_sub_inv_ne_zero hq) a)

/-- An element acts by a block triangular matrix with the evaluation module on the diagonal. -/
theorem jetHom_blocks (a : ℂˣ) (b : borel CartanDatum.slTwo q) :
    ∃ D : Matrix (Fin 2) (Fin 2) ℂ, ∀ l r : Fin 2 → ℂ,
      jetHom (SlTwo.qPow_sub_inv_ne_zero hq) a b (Sum.elim l r) = Sum.elim
        (evalHom (SlTwo.qPow_sub_inv_ne_zero hq) a b l + D.mulVec r)
        (evalHom (SlTwo.qPow_sub_inv_ne_zero hq) a b r) := by
  obtain ⟨u, hu⟩ := RingQuot.mkAlgHom_surjective ℂ _ (b : QuantumLoop CartanDatum.slTwo q)
  have hb : toLoop CartanDatum.slTwo q u ∈ borel CartanDatum.slTwo q := hu ▸ b.2
  obtain rfl : b = ⟨_, hb⟩ := Subtype.ext hu.symm
  refine ⟨evalDeriv a (SlTwo.qPow_sub_inv_ne_zero hq) u, fun l r => ?_⟩
  rw [jetHom, evalHom, restrictHom_apply, restrictHom_apply]
  change (Matrix.fromBlocks (evalRep CartanDatum.slTwo q a _ u) (evalDeriv a _ u)
    (0 : Matrix (Fin 2) (Fin 2) ℂ) (evalRep CartanDatum.slTwo q a _ u)).mulVec _ = _
  rw [Matrix.fromBlocks_mulVec]
  simp [evalEnd_apply, Function.comp_def]

/-- The self-extension is in category `O`. -/
theorem jetBorelModule_isCategoryO (a : ℂˣ) :
    IsCategoryO CartanDatum.slTwo q (jetBorelModule hq a) := by
  have hv := SlTwo.qPow_sub_inv_ne_zero hq
  set ι := RepModule.toCat (jetHom (SlTwo.qPow_sub_inv_ne_zero hq) a)
  have : FiniteDimensional ℂ (jetBorelModule hq a) := Module.Finite.equiv ι
  have h0 : toLoop CartanDatum.slTwo q (phi CartanDatum.slTwo q 1 0 (0 : ℕ)) =
      Borel.k CartanDatum.slTwo q 1 0 := congrArg (toLoop CartanDatum.slTwo q) (phi_zero 1 0)
  set g : Fin 2 ⊕ Fin 2 → ℂˣ := Sum.elim ![q, q⁻¹] ![q, q⁻¹]
  have hk : ∀ w, Borel.k CartanDatum.slTwo q 1 0 • ι w = ι fun s => (g s : ℂ) * w s := fun w => by
    rw [show Borel.k CartanDatum.slTwo q 1 0 =
      (⟨_, h0 ▸ (Borel.k CartanDatum.slTwo q 1 0).2⟩ : borel CartanDatum.slTwo q) from
        Subtype.ext h0.symm, RepModule.smul_toCat, jetHom_phi]
    refine congrArg ι (funext fun s => ?_)
    rcases s with s | s <;> fin_cases s <;> simp [g, evalCoeff, jetCoeff]
  have hline : ∀ s, ι (Pi.single s 1) ∈
      Borel.weightSpace CartanDatum.slTwo q (jetBorelModule hq a) (fun _ => g s) := fun s =>
    QChar.mem_weightSpace.2 fun i => by
      rw [Fin.eq_zero i, hk, ← map_smul]
      refine congrArg ι (funext fun t => ?_)
      rcases eq_or_ne t s with rfl | h <;> simp [*]
  refine ⟨Submodule.eq_top_iff'.2 fun x => ?_, fun ω => inferInstance,
    {fun _ => q, fun _ => q⁻¹}, fun ω hω => ?_⟩
  · obtain ⟨w, rfl⟩ := ι.surjective x
    rw [pi_eq_sum_univ' w, map_sum]
    refine Submodule.sum_mem _ fun s _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem _ (hline s))
  · obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hω
    obtain ⟨w, rfl⟩ := ι.surjective x
    obtain ⟨s, hs⟩ : ∃ s, w s ≠ 0 := Function.ne_iff.1 fun h => hx0 (by rw [show w = 0 from h, map_zero])
    have e := (QChar.mem_weightSpace.1 hx) 0
    rw [hk, ← map_smul, ι.injective.eq_iff] at e
    have e := congrFun e s
    rw [Pi.smul_apply, smul_eq_mul] at e
    refine ⟨ω, ?_, 0, by simp⟩
    have hω : ω = fun _ => g s := funext fun i => by
      rw [Fin.eq_zero i]; exact Units.ext (mul_right_cancel₀ hs e).symm
    rw [hω, Finset.mem_insert, Finset.mem_singleton]
    rcases s with s | s <;> fin_cases s <;> simp [g]

/-- Value. The class of the self-extension, which is not split, is twice that of the simple
module. -/
theorem grothendieckClass_jet (a : ℂˣ) :
    Borel.grothendieckClass CartanDatum.slTwo q (jetBorelModule hq a) =
      2 • Borel.lClass (evalTopSeries q a) := by
  set ι := RepModule.toCat (jetHom (SlTwo.qPow_sub_inv_ne_zero hq) a)
  set η := evalVector hq a
  let f : evalBorelModule hq a →ₗ[borel CartanDatum.slTwo q] jetBorelModule hq a :=
    { toFun := fun x => ι (Sum.elim (η.symm x) 0)
      map_add' := fun x y => by rw [← map_add]; congr 1; ext (s | s) <;> simp
      map_smul' := fun b x => by
        obtain ⟨w, rfl⟩ := η.surjective x
        obtain ⟨D, hD⟩ := jetHom_blocks hq a b
        simp only [η, ι, RingHom.id_apply, RepModule.smul_toCat, LinearEquiv.symm_apply_apply, hD]
        congr 1; ext (s | s) <;> simp }
  let g : jetBorelModule hq a →ₗ[borel CartanDatum.slTwo q] evalBorelModule hq a :=
    { toFun := fun x => η (ι.symm x ∘ Sum.inr)
      map_add' := fun x y => by rw [← map_add]; rfl
      map_smul' := fun b x => by
        obtain ⟨w, rfl⟩ := ι.surjective x
        obtain ⟨D, hD⟩ := jetHom_blocks hq a b
        simp only [η, ι, RingHom.id_apply, RepModule.smul_toCat, LinearEquiv.symm_apply_apply]
        congr 1
        rw [← Sum.elim_comp_inl_inr w, hD]
        rfl }
  have hsum := grothendieckClass_exact (C := CartanDatum.slTwo) (CartanDatum.isFiniteType_typeA 1)
    SlTwo.slTwo_isIndecomposable hq (jetBorelModule_isCategoryO hq a) f g
    (fun x y h => η.symm.injective (funext fun p => congrFun (ι.injective h) (.inl p)))
    (fun y => ⟨ι (Sum.elim 0 (η.symm y)), by simp [g]⟩) fun x => ?_
  · rw [hsum, grothendieckClass_eval, two_smul]
  · obtain ⟨w, rfl⟩ := ι.surjective x
    change η (ι.symm (ι w) ∘ Sum.inr) = 0 ↔ ∃ y, ι (Sum.elim (η.symm y) 0) = ι w
    rw [ι.symm_apply_apply, η.map_eq_zero_iff]
    refine ⟨fun h => ⟨η (w ∘ Sum.inl), ?_⟩, ?_⟩
    · rw [η.symm_apply_apply, ← h, Sum.elim_comp_inl_inr]
    · rintro ⟨y, hy⟩
      rw [← ι.injective hy]
      rfl

include hq in
/-- Value. The product is that of the modules, not of the ℓ-weights: for `b = a q⁻²` the product
of the classes of the evaluation modules at `a` and `b` contains `[L(1)]`, and the product of
their highest ℓ-weights is not `1`. -/
theorem grothendieckMul_eval_pair (a : ℂˣ) :
    1 ≤ Borel.grothendieckMul CartanDatum.slTwo q (Borel.lClass (evalTopSeries q a))
        (Borel.lClass (evalTopSeries q (a * q⁻¹ * q⁻¹))) 1 ∧
      evalTopSeries q a * evalTopSeries q (a * q⁻¹ * q⁻¹) ≠ 1 := by
  set b := a * q⁻¹ * q⁻¹
  refine ⟨?_, fun h => hq ?_⟩
  · rw [Borel.grothendieckMul, finsum_eq_single _ (evalTopSeries q a, evalTopSeries q b)
      fun p hp => by
        by_cases h1 : p.1 = evalTopSeries q a
        · have h2 : p.2 ≠ evalTopSeries q b := fun h2 => hp (Prod.ext h1 h2)
          simp [Borel.lClass, h2]
        · simp [Borel.lClass, h1]]
    simp only [Borel.lClass, if_pos, one_mul, Borel.tensorMultiplicity]
    obtain ⟨T, hT⟩ := Borel.exists_tensorProduct (C := CartanDatum.slTwo)
      (CartanDatum.isFiniteType_typeA 1) SlTwo.slTwo_isIndecomposable hq
      ![evalBorelModule hq a, evalBorelModule hq b]
    set S := ⨆ (M : ModuleCat.{0} (borel CartanDatum.slTwo q))
      (N : ModuleCat.{0} (borel CartanDatum.slTwo q))
      (T : ModuleCat.{0} (borel CartanDatum.slTwo q))
      (_ : IsSimpleOfLWeight CartanDatum.slTwo q M (evalTopSeries q a) ∧
        IsSimpleOfLWeight CartanDatum.slTwo q N (evalTopSeries q b) ∧
        QuantumAffine.Borel.IsTensorProduct CartanDatum.slTwo q ![M, N] T),
      compositionMultiplicity CartanDatum.slTwo q T 1
    have h1 : 1 ≤ S := (multiplicity_one_eval_pair hq a hT).trans
      (le_iSup_of_le _ (le_iSup_of_le _ (le_iSup_of_le T (le_iSup_of_le
        ⟨evalModule_isSimpleOfLWeight hq a, evalModule_isSimpleOfLWeight hq b, hT⟩ le_rfl))))
    have h4 : S ≤ 4 := iSup_le fun M => iSup_le fun N => iSup_le fun T => iSup_le fun h =>
      multiplicity_le_four hq a b h.1 h.2.1 h.2.2 1
    lift S to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top 4) h4 with n hn
    exact_mod_cast h1
  · have h0 := congrArg PowerSeries.constantCoeff (congrFun h 0)
    simp only [Pi.mul_apply, map_mul, evalTopSeries_constantCoeff, Pi.one_apply, map_one] at h0
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, Units.ext (by
      rw [Units.val_pow_eq_pow_val, sq, h0]; rfl)⟩

end GrothendieckSanity

end GarsideBaxter
