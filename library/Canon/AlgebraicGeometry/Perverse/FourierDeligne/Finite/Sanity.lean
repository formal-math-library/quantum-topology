import Canon.AlgebraicGeometry.Perverse.FourierDeligne.Finite
import Canon.AlgebraicGeometry.Perverse.FourierDeligne.Sanity
import Canon.Lemmas.ComplementaryLemmas.ShriekSheaf.Compactified
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Analysis.Fourier.ZMod

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace VectorFourier

/-- On `ZMod N` over a one-point base, with the standard character and the pairing `vw`, the
finite transform is Mathlib's discrete Fourier transform at `−w`:
`f̂(w) = Σ_v f(v) ψ(vw) = (ZMod.dft f)(−w)`.
Catalogue: rt-def-finite-fourier-transform. -/
theorem finiteFourierTransform_eq_dft_neg (N : ℕ) [NeZero N] (Φ : ZMod N → ℂ) (w : ZMod N) :
    finiteFourierTransform (S := Unit) (V := fun _ => ZMod N) (W := fun _ => ZMod N)
      ZMod.stdAddChar (fun _ => LinearMap.mul (ZMod N) (ZMod N)) (fun x => Φ x.2) ⟨(), w⟩ =
      ZMod.dft Φ (-w) := by
  rw [finiteFourierTransform_apply, ZMod.dft_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.mul_apply', smul_eq_mul, mul_comm (Φ j), mul_neg, neg_neg]

/-- The additive character `ψ(x) = 2^x` of `𝔽₃` with values in `ZMod 7`
(`2` is a primitive cube root of unity mod `7`). -/
def psiThree : AddChar (ZMod 3) (ZMod 7) where
  toFun x := 2 ^ x.val
  map_zero_eq_one' := rfl
  map_add_eq_mul' := by decide

/-- The transform on `𝔽₃` over a one-point base, with `ψ = psiThree` and `⟨v, w⟩ = vw`. -/
abbrev fourierThree : ((Σ _ : Unit, ZMod 3) → ZMod 7) →ₗ[ZMod 7] ((Σ _ : Unit, ZMod 3) → ZMod 7) :=
  finiteFourierTransform (V := fun _ => ZMod 3) (W := fun _ => ZMod 3) psiThree
    (fun _ => LinearMap.mul (ZMod 3) (ZMod 3))

/-- On `𝔽₃`, the transform of the skyscraper at `1` is the character itself, `δ̂₁(w) = ψ(w)`.
Catalogue: rt-def-finite-fourier-transform. -/
theorem finiteFourierTransform_delta_one :
    fourierThree (fun x => if x.2 = 1 then 1 else 0) = fun x => psiThree x.2 := by
  funext ⟨⟨⟩, w⟩
  revert w
  decide

/-- On `𝔽₃` with `ψ` nontrivial, the transform of the constant function `1` is `3·δ₀`
(`Σ_v ψ(vw)` is `3` at `w = 0` and `1 + 2 + 4 = 0` in `ZMod 7` otherwise).
Catalogue: rt-def-finite-fourier-transform. -/
theorem finiteFourierTransform_one :
    fourierThree (fun _ => 1) = fun x => if x.2 = 0 then 3 else 0 := by
  funext ⟨⟨⟩, w⟩
  revert w
  decide

/-- On a rank-zero bundle (every fibre of `E` is `0`), `f̂(s, w) = f(s, 0)` for every
character, pairing and coefficient semiring.
Catalogue: rt-def-finite-fourier-transform. -/
theorem finiteFourierTransform_rankZero {S k R : Type*} [CommSemiring k] [CommSemiring R]
    {W : S → Type*} [∀ s, AddCommMonoid (W s)] [∀ s, Module k (W s)] (ψ : AddChar k R)
    (B : ∀ s, PUnit.{1} →ₗ[k] W s →ₗ[k] k) (f : (Σ _ : S, PUnit.{1}) → R) (s : S) (w : W s) :
    finiteFourierTransform (V := fun _ => PUnit.{1}) ψ B f ⟨s, w⟩ = f ⟨s, 0⟩ := by
  rw [finiteFourierTransform_apply, Fintype.sum_unique, Subsingleton.elim default 0, map_zero,
    LinearMap.zero_apply, AddChar.map_zero_eq_one, mul_one]

end VectorFourier

namespace CategoryTheory.ShriekSheafFormalism

/-- Formula (1.4.1.1) in every formalism: the transform through the compactified kernel is the
Fourier–Deligne transform extended by zero along `a'`.
Catalogue: rt-con-rank-1-fourier-deligne-transform-spec-projective-compactific. -/
theorem rankOneFourierDeligneCompactified_iso {C : Type*} [Category C]
    [CartesianMonoidalCategory C] (F : ShriekSheafFormalism C) {A A' D D' G : C} [AddMonObj G]
    (a : A ⟶ D) (a' : A' ⟶ D') [Mono a] (pairing : A ⊗ A' ⟶ G) (L : F.NontrivialCharacterSheaf G)
    (ha : F.compactifiable a) (ha' : F.compactifiable a') (hD : F.compactifiable (snd D D'))
    (hA : F.compactifiable (snd A A')) (K : F.D A) :
    Nonempty ((F.rankOneFourierDeligneCompactified a a' pairing L ha ha' hD).obj K ≅
      (F.pushShriek a').obj ((F.fourierDeligne pairing L 1 hA).obj K)) :=
  ComplementaryLemmas.ShriekSheaf.nonempty_rankOneFourierDeligneCompactified F a a' pairing L ha ha' hD
    hA K

/-- The compactification `𝔽₂ ↪ ℙ¹(𝔽₂) = 𝔽₂ ⊔ {∞}` (`∞ = none`). -/
def lineInclusion : Fin 2 ⟶ Option (Fin 2) := ↾some

/-- Maps of finite sets are compactifiable in the model. -/
lemma compactifiable_model {X Y : Type} [Finite X] (f : X ⟶ Y) : model.compactifiable f :=
  fun _ => Set.toFinite _

/-- The compactified kernel on `ℙ¹(𝔽₂) × ℙ¹(𝔽₂)` is `ψ(xy)` at `(x, y)` and vanishes on the
boundary (extension by zero), in degree `0`.
Catalogue: rt-con-rank-1-fourier-deligne-transform-spec-projective-compactific. -/
theorem compactifiedKernel_model :
    model.compactifiedKernel lineInclusion lineInclusion mulPairing psiSheaf
      (compactifiable_model _) (compactifiable_model _) =
      (⟨(1, fun p => match p with
        | (some x, some y) => psi (x * y)
        | _ => 0)⟩ : model.D (Option (Fin 2) × Option (Fin 2))) := by
  refine Discrete.ext (Prod.ext rfl (funext fun p => ?_))
  change ∑ᶠ q ∈ {q : Fin 2 × Fin 2 | (some q.1, some q.2) = p}, psi (q.1 * q.2) = _
  rw [finsum_mem_def, finsum_eq_sum_of_fintype, Fintype.sum_prod_type, Fin.sum_univ_two,
    Fin.sum_univ_two, Fin.sum_univ_two]
  rcases p with ⟨_ | x, _ | y⟩
  all_goals try fin_cases x
  all_goals try fin_cases y
  all_goals simp only [Prod.mk.injEq, reduceCtorEq, and_self, Set.ofPred_false, psi, Fin.isValue,
    Set.mem_empty_iff_false, not_false_eq_true, Set.indicator_of_notMem, add_zero, Fin.zero_eta,
    Fin.mk_one, Option.some.injEq, false_and, and_false, Set.mem_ofPred_eq, Set.indicator_of_mem,
    mul_zero, ↓reduceIte, one_ne_zero, and_true, zero_ne_one, mul_one, zero_add]

/-- The compactified transform on `𝔽₂` in the model. -/
abbrev compactifiedTwo {D D' : Type} [Finite D] [Finite D'] (a : Fin 2 ⟶ D) (a' : Fin 2 ⟶ D') :
    model.D (Fin 2) ⥤ model.D D' :=
  model.rankOneFourierDeligneCompactified a a' mulPairing psiSheaf (compactifiable_model _)
    (compactifiable_model _) (compactifiable_of_finite _)

/-- Formula (1.4.1.1) in the model: on every object of `D(𝔽₂)`,
`pr'_!(pr^*(a_!K) ⊗ S(xx'))[1] = a'_! F(K)` on `D' = ℙ¹(𝔽₂)`, with `F = fourierDeligne … 1`,
at every point of `D'`, including the value `0` at `∞' = none`.
Catalogue: rt-con-rank-1-fourier-deligne-transform-spec-projective-compactific. -/
theorem rankOneFourierDeligneCompactified_model (K : model.D (Fin 2)) :
    (compactifiedTwo lineInclusion lineInclusion).obj K =
      (model.pushShriek lineInclusion).obj
        (fourierTwo.obj K) := by
  obtain ⟨d, φ⟩ := K
  refine Discrete.ext (Prod.ext ?_ (funext fun y => ?_))
  · show Multiplicative.ofAdd (-(1 : ℤ)) * (d * 1) =
      Multiplicative.ofAdd (-((1 : ℕ) : ℤ)) * (d * 1)
    rw [Nat.cast_one]
  · change ∑ᶠ p ∈ {p : Option (Fin 2) × Option (Fin 2) | p.2 = y},
        (∑ᶠ x ∈ {x : Fin 2 | some x = p.1}, φ x) *
          (∑ᶠ q ∈ {q : Fin 2 × Fin 2 | (some q.1, some q.2) = p}, psi (q.1 * q.2)) =
      ∑ᶠ z ∈ {z : Fin 2 | some z = y},
        ∑ᶠ p ∈ {p : Fin 2 × Fin 2 | p.2 = z}, φ p.1 * psi (p.1 * p.2)
    simp only [finsum_eq_sum_of_fintype, Fintype.sum_prod_type, Fintype.sum_option,
      Fin.sum_univ_two]
    rcases y with _ | y
    all_goals try fin_cases y
    all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Set.mem_ofPred_eq, reduceCtorEq,
      Set.ofPred_false, Set.mem_empty_iff_false, finsum_false, add_zero, Prod.mk.injEq, and_self,
      psi, mul_zero, ↓reduceIte, mul_one, one_ne_zero, finsum_zero, Option.some.injEq, false_and,
      and_true, zero_ne_one, Set.ofPred_eq_eq_singleton, Set.mem_singleton_iff, finsum_true,
      and_false, zero_add, mul_neg]

/-- In the model, the restriction `a'^*` to `A' = 𝔽₂` of the compactified formula agrees with the
Fourier–Deligne transform `pr'_!(pr^*K ⊗ L(xx'))[1]` on every object of `D(𝔽₂)` (the corollary
of (1.4.1.1), by `a'^* a'_! = id` for the open immersion `a'`).
Catalogue: rt-con-rank-1-fourier-deligne-transform-spec-projective-compactific. -/
theorem pull_rankOneFourierDeligneCompactified_model (K : model.D (Fin 2)) :
    (model.pull lineInclusion).obj ((compactifiedTwo lineInclusion lineInclusion).obj K) =
      fourierTwo.obj K := by
  rw [rankOneFourierDeligneCompactified_model]
  refine Discrete.ext (Prod.ext rfl (funext fun y => ?_))
  change ∑ᶠ z ∈ {z : Fin 2 | some z = some y}, (fourierTwo.obj K).as.2 z = (fourierTwo.obj K).as.2 y
  simp only [Option.some.injEq, Set.ofPred_eq_eq_singleton, finsum_mem_singleton]

/-- In the model, the compactified transform of the constant sheaf on `𝔽₂` is `2·δ₀[1]` pushed
forward to `ℙ¹(𝔽₂)`: `2` at `0`, and `0` at `1` and at `∞'`.
Catalogue: rt-con-rank-1-fourier-deligne-transform-spec-projective-compactific. -/
theorem rankOneFourierDeligneCompactified_unit :
    (compactifiedTwo lineInclusion lineInclusion).obj (𝟙_ (model.D (Fin 2))) =
      (⟨(Multiplicative.ofAdd (-1), fun y => if y = some 0 then 2 else 0)⟩ :
        model.D (Option (Fin 2))) := by
  rw [rankOneFourierDeligneCompactified_model, fourierDeligne_unit]
  refine Discrete.ext (Prod.ext rfl (funext fun y => ?_))
  change ∑ᶠ z ∈ {z : Fin 2 | some z = y}, (if z = 0 then (2 : ℚ) else 0) = _
  rw [finsum_mem_def, finsum_eq_sum_of_fintype, Fin.sum_univ_two]
  rcases y with _ | y
  all_goals try fin_cases y
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Set.mem_ofPred_eq, reduceCtorEq,
    Set.ofPred_false, Set.mem_empty_iff_false, not_false_eq_true, Set.indicator_of_notMem,
    Set.indicator_of_mem, Option.some.injEq, ↓reduceIte, one_ne_zero, zero_ne_one, add_zero]

/-- Degenerate case (trivial compactifications `a = 𝟙`, `a' = 𝟙`, so `D' = A'`): in the model
the compactified formula is the Fourier–Deligne transform `fourierDeligne … 1` on every object
of `D(𝔽₂)`, with the shift kept at `[1]`.
Catalogue: rt-con-rank-1-fourier-deligne-transform-spec-projective-compactific. -/
theorem rankOneFourierDeligneCompactified_id_model (K : model.D (Fin 2)) :
    (compactifiedTwo (𝟙 (Fin 2)) (𝟙 (Fin 2))).obj K = fourierTwo.obj K := by
  obtain ⟨d, φ⟩ := K
  refine Discrete.ext (Prod.ext ?_ (funext fun y => ?_))
  · show Multiplicative.ofAdd (-(1 : ℤ)) * (d * 1) =
      Multiplicative.ofAdd (-((1 : ℕ) : ℤ)) * (d * 1)
    rw [Nat.cast_one]
  · change ∑ᶠ p ∈ {p : Fin 2 × Fin 2 | p.2 = y},
        (∑ᶠ x ∈ {x : Fin 2 | x = p.1}, φ x) *
          (∑ᶠ q ∈ {q : Fin 2 × Fin 2 | (q.1, q.2) = p}, psi (q.1 * q.2)) =
      ∑ᶠ p ∈ {p : Fin 2 × Fin 2 | p.2 = y}, φ p.1 * psi (p.1 * p.2)
    simp only [finsum_eq_sum_of_fintype, Fintype.sum_prod_type, Fin.sum_univ_two]
    fin_cases y
    all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Set.mem_ofPred_eq,
      Set.ofPred_eq_eq_singleton, Set.mem_singleton_iff, finsum_true, one_ne_zero, finsum_false,
      add_zero, Prod.mk.eta, psi, mul_zero, ↓reduceIte, Prod.mk.injEq, and_false, mul_one,
      and_true, and_self, zero_ne_one, zero_add, mul_neg]

end CategoryTheory.ShriekSheafFormalism
