import Canon.AlgebraicTopology.KTheory.Global.Connective.RankFiltration.Sanity
import Canon.AlgebraicTopology.KTheory.Global.Connective.Real
import Canon.Lemmas.FoundationalLemmas.GlobalKTheory.KoLevels
import Canon.Lemmas.GlobalKTheory.Conjugation
import Canon.Lemmas.GlobalKTheory.Examples

/-!
# Tests for `ko` and its rank filtration

The correspondence between real subspaces and complex subspaces stable under conjugation, with
its dimensions and inner products, and examples inside and outside `ko` and `ko[1]`.
-/

noncomputable section

namespace GlobalKTheoryRealSanity

open CategoryTheory MvPolynomial
open scoped InnerProductSpace OnePoint Matrix
open GlobalKTheory

variable {n : ℕ}

/-- A polynomial with real coefficients as an element of the complex symmetric algebra. -/
def toFock (n : ℕ) : MvPolynomial (Fin n) ℝ →ₗ[ℝ] Fock n where
  toFun p := Fock.poly.symm (MvPolynomial.map Complex.ofRealHom p)
  map_add' p q := by simp
  map_smul' r p := by
    show MvPolynomial.map Complex.ofRealHom (r • p) =
      (r : ℂ) • MvPolynomial.map Complex.ofRealHom p
    simp [smul_eq_C_mul]

/-- The real parts of the coefficients. -/
def realPart (n : ℕ) : Fock n →ₗ[ℝ] MvPolynomial (Fin n) ℝ where
  toFun f := ∑ α ∈ (Fock.poly f).support, monomial α (coeff α (Fock.poly f)).re
  map_add' f g := by
    refine MvPolynomial.ext _ _ fun α => ?_
    classical
    simp only [coeff_add, coeff_sum, coeff_monomial, Finset.sum_ite_eq', map_add, mem_support_iff]
    split_ifs <;> simp_all [← Complex.add_re]
  map_smul' r f := by
    refine MvPolynomial.ext _ _ fun α => ?_
    classical
    show coeff α (∑ β ∈ (Fock.poly ((r : ℂ) • f)).support,
      monomial β (coeff β (Fock.poly ((r : ℂ) • f))).re) = coeff α (r • _)
    simp only [coeff_smul, coeff_sum, coeff_monomial, Finset.sum_ite_eq', map_smul,
      mem_support_iff, smul_eq_mul]
    split_ifs <;> simp_all

/-- The coefficients of the real part. -/
theorem coeff_realPart (f : Fock n) (α : Fin n →₀ ℕ) :
    coeff α (realPart n f) = (coeff α (Fock.poly f)).re := by
  classical
  show coeff α (∑ β ∈ (Fock.poly f).support, monomial β (coeff β (Fock.poly f)).re) = _
  rw [coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.1 h, Complex.zero_re]

/-- The coefficients of a real polynomial. -/
theorem coeff_toFock (p : MvPolynomial (Fin n) ℝ) (α : Fin n →₀ ℕ) :
    coeff α (Fock.poly (toFock n p)) = Complex.ofReal (coeff α p) :=
  MvPolynomial.coeff_map Complex.ofRealHom p α

/-- The complexification of a real subspace. -/
def complexify (F : Submodule ℝ (MvPolynomial (Fin n) ℝ)) : Submodule ℂ (Fock n) :=
  Submodule.span ℂ (toFock n '' F)

/-- The real polynomials in a complex subspace. -/
def realPoints (S : Submodule ℂ (Fock n)) : Submodule ℝ (MvPolynomial (Fin n) ℝ) :=
  (S.restrictScalars ℝ).comap (toFock n)

/-- A complexification is stable under conjugation. -/
theorem conj_mem_complexify (F : Submodule ℝ (MvPolynomial (Fin n) ℝ)) {x : Fock n}
    (hx : x ∈ complexify F) : Fock.conj n x ∈ complexify F := by
  refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => ?_) (fun c a _ ha => ?_) hx
  · rintro _ ⟨p, hp, rfl⟩
    have e : Fock.conj n (toFock n p) = toFock n p := by
      show MvPolynomial.map (starRingEnd ℂ) (MvPolynomial.map Complex.ofRealHom p) =
        MvPolynomial.map Complex.ofRealHom p
      rw [MvPolynomial.map_map, show (starRingEnd ℂ).comp Complex.ofRealHom = Complex.ofRealHom
        from RingHom.ext Complex.conj_ofReal]
    rw [e]
    exact Submodule.subset_span ⟨p, hp, rfl⟩
  · rw [map_add]; exact Submodule.add_mem _ ha hb
  · rw [LinearMap.map_smulₛₗ]; exact Submodule.smul_mem _ _ ha

/-- A real subspace is recovered from its complexification. -/
theorem realPoints_complexify (F : Submodule ℝ (MvPolynomial (Fin n) ℝ)) :
    realPoints (complexify F) = F := by
  refine le_antisymm (fun p hp => ?_) fun p hp => Submodule.subset_span ⟨p, hp, rfl⟩
  have key : ∀ x ∈ complexify F, ∀ c : ℂ, realPart n (c • x) ∈ F := fun x hx => by
    refine Submodule.span_induction ?_ (fun c => by simp) (fun a b _ _ ha hb c => ?_)
      (fun d a _ ha c => ?_) hx
    · rintro _ ⟨q, hq, rfl⟩ c
      have e : realPart n (c • toFock n q) = c.re • q := MvPolynomial.ext _ _ fun α => by
        rw [coeff_realPart, map_smul, coeff_smul, coeff_smul, coeff_toFock, smul_eq_mul,
          smul_eq_mul, Complex.re_mul_ofReal]
      rw [e]
      exact F.smul_mem _ hq
    · rw [smul_add, map_add]; exact F.add_mem (ha c) (hb c)
    · rw [smul_smul]; exact ha _
  have e : realPart n ((1 : ℂ) • toFock n p) = p := MvPolynomial.ext _ _ fun α => by
    rw [one_smul, coeff_realPart, coeff_toFock, Complex.ofReal_re]
  exact e ▸ key _ hp 1

/-- A subspace stable under conjugation is the complexification of its real points. -/
theorem complexify_realPoints (S : Submodule ℂ (Fock n))
    (hS : ∀ x ∈ S, Fock.conj n x ∈ S) : complexify (realPoints S) = S := by
  refine le_antisymm (Submodule.span_le.2 ?_) fun x hx => ?_
  · rintro _ ⟨p, hp, rfl⟩
    exact hp
  have hconj : ∀ α, coeff α (Fock.poly (Fock.conj n x)) =
      starRingEnd ℂ (coeff α (Fock.poly x)) := fun α => MvPolynomial.coeff_map _ _ α
  have h1 : realPart n x ∈ realPoints S := by
    have e : toFock n (realPart n x) = (1 / 2 : ℂ) • (x + Fock.conj n x) :=
      Fock.poly.injective (MvPolynomial.ext _ _ fun α => by
        rw [coeff_toFock, coeff_realPart, map_smul, map_add, coeff_smul, coeff_add, hconj,
          Complex.add_conj, smul_eq_mul]
        push_cast
        ring)
    show toFock n _ ∈ S
    rw [e]
    exact S.smul_mem _ (S.add_mem hx (hS x hx))
  have h2 : realPart n ((-Complex.I) • x) ∈ realPoints S := by
    have e : toFock n (realPart n ((-Complex.I) • x)) =
        (-Complex.I / 2) • (x - Fock.conj n x) :=
      Fock.poly.injective (MvPolynomial.ext _ _ fun α => by
        rw [coeff_toFock, coeff_realPart]
        simp only [map_smul, map_sub, coeff_smul, coeff_sub, hconj, smul_eq_mul]
        apply Complex.ext <;> simp; ring)
    show toFock n _ ∈ S
    rw [e]
    exact S.smul_mem _ (S.sub_mem hx (hS x hx))
  have e : x = toFock n (realPart n x) + Complex.I • toFock n (realPart n ((-Complex.I) • x)) :=
    Fock.poly.injective (MvPolynomial.ext _ _ fun α => by
      simp only [map_add, map_smul, coeff_add, coeff_smul, coeff_toFock, coeff_realPart,
        smul_eq_mul]
      apply Complex.ext <;> simp)
  rw [e]
  exact Submodule.add_mem _ (Submodule.subset_span ⟨_, h1, rfl⟩)
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h2, rfl⟩))

/-- The complex dimension of a complexification is the real dimension. -/
theorem finrank_complexify (F : Submodule ℝ (MvPolynomial (Fin n) ℝ)) [FiniteDimensional ℝ F] :
    Module.finrank ℂ ↥(complexify F) = Module.finrank ℝ F := by
  set b := Module.finBasis ℝ F
  set v : Fin (Module.finrank ℝ F) → Fock n := fun i => toFock n (b i : MvPolynomial (Fin n) ℝ)
  have hspan : complexify F = Submodule.span ℂ (Set.range v) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨p, hp, rfl⟩
      have hp' := congrArg Subtype.val (b.sum_repr ⟨p, hp⟩)
      simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul] at hp'
      rw [← hp', map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [map_smul]
      exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨_, (b i).2, rfl⟩
  have hli : LinearIndependent ℂ v := Fintype.linearIndependent_iff.2 fun g hg i => by
    have hre : ∀ c : ℂ, ∑ j, (c * g j).re • (b j : MvPolynomial (Fin n) ℝ) = 0 := fun c => by
      have h0 := congrArg (fun x => realPart n (c • x)) hg
      simp only [smul_zero, map_zero, Finset.smul_sum, smul_smul, map_sum] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun j _ => MvPolynomial.ext _ _ fun α => ?_
      rw [coeff_realPart, map_smul, coeff_smul, coeff_smul, coeff_toFock, smul_eq_mul, smul_eq_mul,
        Complex.re_mul_ofReal]
    have hb : ∀ c : ℂ, (c * g i).re = 0 := fun c =>
      Fintype.linearIndependent_iff.1 b.linearIndependent _
        (Subtype.ext (by simpa using hre c)) i
    refine Complex.ext ?_ ?_
    · simpa using hb 1
    · simpa using hb (-Complex.I)
  rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]

/-- Complexification preserves inner products. -/
theorem inner_toFock (p q : MvPolynomial (Fin n) ℝ) :
    ⟪toFock n p, toFock n q⟫_ℂ =
      ((∑ α ∈ p.support, Fock.weight α * (coeff α p * coeff α q) : ℝ) : ℂ) := by
  show Fock.pairing _ _ = _
  rw [Fock.pairing_eq_sum _ (s := p.support) (fun α hα => ?_), Complex.ofReal_sum]
  · refine Finset.sum_congr rfl fun α _ => ?_
    rw [show coeff α (Fock.poly (toFock n p)) = _ from coeff_toFock p α,
      show coeff α (Fock.poly (toFock n q)) = _ from coeff_toFock q α, Complex.conj_ofReal]
    push_cast
    rfl
  · rw [mem_support_iff] at hα ⊢
    exact fun h0 => hα ((coeff_toFock p α).trans (by rw [h0, Complex.ofReal_zero]))

/-- The line of `1 + c X` at the label `0`. -/
def lineAt (c : ℂ) : Level 1 :=
  labelledLines (r := 1) (fun _ => varPow 0 0 + c • varPow 0 1)
    (fun a b h => absurd (Subsingleton.elim a b) h) fun _ => 0

/-- The member of the line at `0`. -/
theorem space_lineAt (c : ℂ) :
    (lineAt c).space ((0 : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ)) =
      ℂ ∙ (varPow (0 : Fin 1) 0 + c • varPow 0 1) := by
  rw [lineAt, space_labelledLines]
  exact le_antisymm (iSup₂_le fun _ _ => le_rfl)
    (le_iSup₂ (f := fun (_ : Fin 1) (_ : (0 : Fin 1 → ℝ) = 0) =>
      ℂ ∙ (varPow (0 : Fin 1) 0 + c • varPow 0 1)) 0 rfl)

/-- A power of a variable is fixed by conjugation. -/
theorem conj_varPow (i : Fin n) (j : ℕ) : Fock.conj n (varPow i j) = varPow i j := by
  show MvPolynomial.map (starRingEnd ℂ) ((X i : MvPolynomial (Fin n) ℂ) ^ j) = X i ^ j
  rw [map_pow, map_X]

/-- Labelled lines through fixed vectors are real. -/
theorem isReal_labelledLines {r : ℕ} (v : Fin r → Fock n)
    (hv : ∀ a b, a ≠ b → ⟪v a, v b⟫_ℂ = 0) (k : Fin r → (Fin n → ℝ))
    (hfix : ∀ a, Fock.conj n (v a) = v a) : IsRealConfiguration (labelledLines v hv k) := by
  intro w x hx
  induction w using OnePoint.rec with
  | infty =>
    rw [(labelledLines v hv k).space_basepoint, Submodule.mem_bot] at hx
    rw [hx, map_zero]
    exact Submodule.zero_mem _
  | coe w =>
    rw [space_labelledLines] at hx ⊢
    rw [iSup_subtype'] at hx ⊢
    refine Submodule.iSup_induction' _
      (motive := fun x _ => Fock.conj n x ∈ ⨆ a : {a // k a = w}, ℂ ∙ v a.1) ?_ (by simp)
      (fun a b _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb) hx
    intro a y hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
    rw [LinearMap.map_smulₛₗ, hfix]
    exact Submodule.mem_iSup_of_mem a
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

/-- A line through a real vector is a point of `ko`. -/
theorem one_add_X_real : IsRealConfiguration (lineAt 1) :=
  isReal_labelledLines _ _ _ fun _ => by
    rw [map_add, LinearMap.map_smulₛₗ, conj_varPow, conj_varPow, map_one]

/-- A line through `1 + iX` is a point of `ku` and not of `ko`. -/
theorem one_add_I_X_not_real :
    ¬ ∃ x : ko.obj.X 1, (x : {E : Level 1 // IsRealConfiguration E}).1 =
      labelledLines (r := 1) (fun _ => varPow 0 0 + Complex.I • varPow 0 1)
        (fun a b h => absurd (Subsingleton.elim a b) h) (fun _ => 0) := by
  rintro ⟨⟨E, hE⟩, rfl : E = lineAt Complex.I⟩
  have hu : varPow (0 : Fin 1) 0 + Complex.I • varPow 0 1 ∈
      (lineAt Complex.I).space ((0 : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ)) := by
    rw [space_lineAt]
    exact Submodule.mem_span_singleton_self _
  have h := hE _ _ hu
  rw [space_lineAt, map_add, LinearMap.map_smulₛₗ, conj_varPow, conj_varPow,
    Complex.conj_I, Submodule.mem_span_singleton] at h
  obtain ⟨c, hc⟩ := h
  have h0 := congrArg (fun x => ⟪varPow (0 : Fin 1) 0, x⟫_ℂ) hc
  have h1 := congrArg (fun x => ⟪varPow (0 : Fin 1) 1, x⟫_ℂ) hc
  simp only [inner_add_right, inner_smul_right, inner_varPow, if_pos, Nat.factorial_zero,
    Nat.factorial_one, Nat.cast_one, zero_ne_one, one_ne_zero, if_false, mul_zero, add_zero,
    zero_add, mul_one] at h0 h1
  rw [h0, one_mul] at h1
  exact Complex.I_ne_zero (by linear_combination (1 / 2 : ℂ) * h1)

/-- Two orthogonal real lines form a point of `ko[2]` and not of `ko[1]`. -/
theorem two_not_mem_one :
    ∃ E : ko.obj.X 1, E ∈ koRankFiltration.level 2 1 ∧ totalDim
      (E : {E : Level 1 // IsRealConfiguration E}).1 = 2 ∧ E ∉ koRankFiltration.level 1 1 := by
  set v : Fin 2 → Fock 1 := fun a => varPow 0 a.1
  have hv : ∀ a b, a ≠ b → ⟪v a, v b⟫_ℂ = 0 := fun a b h => by
    rw [inner_varPow, if_neg fun e => h (Fin.ext e)]
  have hr : IsRealConfiguration (labelledLines v hv fun _ => 0) :=
    isReal_labelledLines v hv _ fun a => conj_varPow 0 a.1
  have hd : totalDim (labelledLines v hv fun _ => 0) = 2 :=
    finrank_labelledLines v hv (fun a => varPow_ne_zero 0 a.1) _
  refine ⟨⟨_, hr⟩, hd.le, hd, fun h => ?_⟩
  have h' : totalDim (labelledLines v hv fun _ => 0) ≤ 1 := h
  omega

/-- The union of the steps is `ko`, and each is the part of a step of `ku` in `ko`. -/
theorem steps_spec (m : ℕ) :
    (∀ E : ko.obj.X n, E ∈ koRankFiltration.level m n ↔
      (E : {E : Level n // IsRealConfiguration E}).1 ∈ kuRankFiltration.level m n) ∧
      (⋃ j, koRankFiltration.level j n) = Set.univ :=
  ⟨fun _ => Iff.rfl,
    Set.eq_univ_of_forall fun E => Set.mem_iUnion.2 (koRankFiltration.exhaustive n E)⟩

/-- The line of `1 + X`, a real line that mixes the degrees, is a point of `ko`. -/
theorem one_add_X_mem_ko :
    ∃ x : ko.obj.X 1, (x : {E : Level 1 // IsRealConfiguration E}).1 =
      labelledLines (r := 1) (fun _ => varPow 0 0 + (1 : ℂ) • varPow 0 1)
        (fun a b h => absurd (Subsingleton.elim a b) h) (fun _ => 0) :=
  ⟨⟨_, one_add_X_real⟩, rfl⟩

/-- A point of `ku` lies in `ko` exactly when each of its members is the complexification of a
real subspace, whichever that subspace is. -/
theorem mem_ko_iff_complexify (E : Level n) :
    (∃ x : ko.obj.X n, (x : {E : Level n // IsRealConfiguration E}).1 = E) ↔
      ∀ a, ∃ F : Submodule ℝ (MvPolynomial (Fin n) ℝ), E.space a = complexify F := by
  refine ⟨?_, fun h => ⟨⟨E, fun a y hy => ?_⟩, rfl⟩⟩
  · rintro ⟨x, rfl⟩ a
    exact ⟨realPoints (x.1.space a), (complexify_realPoints _ (x.2 a)).symm⟩
  · obtain ⟨F, hF⟩ := h a
    rw [hF] at hy ⊢
    exact conj_mem_complexify F hy

/-- A point of `ku` lies in `ko` exactly when complex conjugation fixes it. -/
theorem mem_ko_iff_levelConj (E : Level n) :
    (∃ x : ko.obj.X n, (x : {E : Level n // IsRealConfiguration E}).1 = E) ↔ levelConj E = E := by
  rw [levelConj_eq_self_iff]
  refine ⟨?_, fun h => ⟨⟨E, h⟩, rfl⟩⟩
  rintro ⟨x, rfl⟩
  exact x.2

/-- The unit of `ko` is that of `ku` and its product is the product of `ku`. -/
theorem ko_operations :
    (ko.obj.ι : {E : Level 0 // IsRealConfiguration E}).1 = ku.obj.ι ∧
      ∀ (n m k : ℕ) (h : n + m = k) (x : ko.obj.X n) (y : ko.obj.X m),
        (ko.obj.μ n m k h x y : {E : Level k // IsRealConfiguration E}).1 =
          ku.obj.μ n m k h (x : {E : Level n // IsRealConfiguration E}).1
            (y : {E : Level m // IsRealConfiguration E}).1 :=
  ⟨rfl, fun _ _ _ _ _ _ => rfl⟩

/-- The complexification `ko → ku` is a morphism of ultra-commutative ring spectra and, at each
level, a closed embedding onto the configurations fixed by conjugation. -/
theorem exists_complexification :
    ∃ c : ko ⟶ ku, (∀ (n : ℕ) (x : ko.obj.X n),
        c.hom.f n x = (x : {E : Level n // IsRealConfiguration E}).1) ∧
      ∀ n, @Topology.IsClosedEmbedding (ko.obj.X n) (ku.obj.X n) (ko.obj.top n) (ku.obj.top n)
          (c.hom.f n) ∧
        Set.range (c.hom.f n) = {E : Level n | levelConj E = E} :=
  FoundationalLemmas.KoLevels.exists_complexification

/-- The unit `S⁰ → ko(0)` is a bijection. -/
theorem bijective_unit_zero : Function.Bijective fun v : OnePoint (Fin 0 → ℝ) =>
    ko.obj.σ 0 0 0 (Nat.zero_add 0) ko.obj.ι v :=
  FoundationalLemmas.KoLevels.bijective_unit_zero

/-- The zeroth step is the basepoint alone. -/
theorem level_zero (n : ℕ) : koRankFiltration.level 0 n = {ko.obj.base n} :=
  FoundationalLemmas.KoLevels.level_zero n

/-- The product of `ko` restricts to pairings `ko[a] ∧ ko[b] → ko[a * b]`. -/
theorem μ_mem_level (a b n m k : ℕ) (h : n + m = k) (x : ko.obj.X n) (y : ko.obj.X m)
    (hx : x ∈ koRankFiltration.level a n) (hy : y ∈ koRankFiltration.level b m) :
    ko.obj.μ n m k h x y ∈ koRankFiltration.level (a * b) k :=
  FoundationalLemmas.KoLevels.μ_mem_level h hx hy

/-- The sequence increases strictly at every positive level. -/
theorem exists_mem_level_succ_not_mem (n m : ℕ) :
    ∃ E : ko.obj.X (n + 1), E ∈ koRankFiltration.level (m + 1) (n + 1) ∧
      E ∉ koRankFiltration.level m (n + 1) :=
  FoundationalLemmas.KoLevels.exists_mem_level_succ_not_mem n m

/-- A point of `ko` is in `ko[m]` exactly when the real dimensions of its real subspaces add up to
at most `m`. -/
theorem mem_koRank_iff (m : ℕ) (x : ko.obj.X n) :
    x ∈ koRankFiltration.level m n ↔
      ∑ᶠ a, Module.finrank ℝ
        ↥(realPoints ((x : {E : Level n // IsRealConfiguration E}).1.space a)) ≤ m := by
  change {E : Level n // IsRealConfiguration E} at x
  have hdim : ∀ a, Module.finrank ℝ ↥(realPoints (x.1.space a)) =
      Module.finrank ℂ ↥(x.1.space a) := fun a => by
    have := Config.finiteDimensional_space x.1 a
    have : Module.Finite ℝ ↥(x.1.space a) := Module.Finite.trans ℂ _
    have hmem : ∀ p : ↥(realPoints (x.1.space a)), toFock n p.1 ∈ x.1.space a := fun p => p.2
    let g : ↥(realPoints (x.1.space a)) →ₗ[ℝ] ↥(x.1.space a) :=
      { toFun := fun p => ⟨toFock n p.1, hmem p⟩
        map_add' := fun p q => Subtype.ext (map_add (toFock n) p.1 q.1)
        map_smul' := fun r p => Subtype.ext (map_smul (toFock n) r p.1) }
    have hg : Function.Injective g := fun p q h => by
      have h' := congrArg Subtype.val h
      refine Subtype.ext (MvPolynomial.ext _ _ fun α => ?_)
      have h'' := congrArg (fun f => (coeff α (Fock.poly f)).re) h'
      simpa [g, coeff_toFock] using h''
    have : FiniteDimensional ℝ ↥(realPoints (x.1.space a)) := FiniteDimensional.of_injective g hg
    have h := finrank_complexify (realPoints (x.1.space a))
    rw [complexify_realPoints _ (x.2 a)] at h
    exact h.symm
  show totalDim x.1 ≤ m ↔ ∑ᶠ a, Module.finrank ℝ ↥(realPoints (x.1.space a)) ≤ m
  rw [finsum_congr hdim, GlobalKTheoryRankFiltrationSanity.totalDim_eq_finsum]

end GlobalKTheoryRealSanity

end
