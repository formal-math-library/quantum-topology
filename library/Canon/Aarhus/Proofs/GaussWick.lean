import Canon.Aarhus.Proofs.GaussRecursion

/-!
# Wick's formula for the negative-dimensional Gaussian integral

The negative-dimensional integral of a graph against the Gaussian of a symmetric matrix `Λ` with
inverse `Λ'` is the value of the Gaussian alone times the Wick sum of the graph: the sum over the
ways of joining all its legs in pairs, an edge between colours `a` and `b` weighing `-Λ' a b`.
This is Proposition 1.3 of part III of the work of Bar-Natan, Garoufalidis, Rozansky and
Thurston, up to the value of the Gaussian alone.

## Main definitions

* `Canon.FiniteType.LeggedGraph.wickTerm`, `wick`: the Wick sum.
* `Canon.FiniteType.LeggedGraph.constantTerm`: the coefficient of the empty graph.
* `Canon.FiniteType.LeggedGraph.gaussScalar`: the value of the Gaussian alone.

## Main results

* `Canon.FiniteType.LeggedGraph.wick_eq_sum_partner`: the Wick sum split at the partner of a leg.
* `Canon.FiniteType.LeggedGraph.gaussValue_eq_smul_wick`: Wick's formula.
-/

noncomputable section

namespace Canon.FiniteType.LeggedGraph

variable {L L' ι : Type}

/-- The pairing of the ends of `m` struts. -/
def strutPairing (m : ℕ) : LegPairing (Fin m × Fin 2) :=
  ⟨(Equiv.refl (Fin m)).prodCongr (Equiv.swap 0 1),
    fun p => Prod.ext rfl (Equiv.swap_apply_self _ _ p.2),
    fun p h => swap_two_ne p.2 (congrArg Prod.snd h)⟩

/-- The ends of the struts other than the strut `j`, among the ends other than the two of `j`. -/
def strutsRest {m : ℕ} (j : Fin (m + 1)) (k : Fin 2) :
    Fin m × Fin 2 ≃
      {p : Fin (m + 1) × Fin 2 // p ≠ (j, k) ∧ p ≠ (j, Equiv.swap 0 1 k)} where
  toFun p := ⟨(j.succAbove p.1, p.2), by simp [Fin.succAbove_ne], by simp [Fin.succAbove_ne]⟩
  invFun p := ((strutSplit j).symm p.1).elim id fun _ => (⟨0, by
    obtain ⟨⟨i, i'⟩, h₁, h₂⟩ := p
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exfalso
      obtain rfl : i = j := Fin.ext (by omega)
      exact h₂ (by
        rw [(by decide : ∀ a b : Fin 2, a ≠ b → a = Equiv.swap 0 1 b) i' k fun e => h₁ (by rw [e])])
    · exact hm⟩, 0)
  left_inv p := by simp [strutSplit]
  right_inv := by
    rintro ⟨⟨i, i'⟩, h₁, h₂⟩
    induction i using Fin.succAboveCases j with
    | x =>
      exact absurd (by
        rw [(by decide : ∀ a b : Fin 2, a ≠ b → a = Equiv.swap 0 1 b) i' k fun e => h₁ (by rw [e])])
        h₂
    | p i => simp [strutSplit]

theorem strutEnds_ne {m : ℕ} (x : Fin m × Fin 2) :
    x ≠ (x.1, Equiv.swap 0 1 x.2) := fun h => swap_two_ne x.2 (congrArg Prod.snd h).symm

section Extend

variable [DecidableEq L]

/-- A bijection of the legs with the ends of `m + 1` struts, from the end `x` of the leg `ℓ`, the
leg `y` at the other end of the same strut, and a bijection of the other legs. -/
def extendStruts {m : ℕ} {ℓ y : L} (h : ℓ ≠ y) (x : Fin (m + 1) × Fin 2)
    (e : {l : L // l ≠ ℓ ∧ l ≠ y} ≃ Fin m × Fin 2) : L ≃ Fin (m + 1) × Fin 2 :=
  (pairFirst h).symm.trans
    (((Equiv.refl (Fin 2)).sumCongr (e.trans (strutsRest x.1 x.2))).trans
      (pairFirst (strutEnds_ne x)))

/-- An extended bijection, on the names that set `ℓ` and `y` apart. -/
theorem extendStruts_pairFirst {m : ℕ} {ℓ y : L} (h : ℓ ≠ y) (x : Fin (m + 1) × Fin 2)
    (e : {l : L // l ≠ ℓ ∧ l ≠ y} ≃ Fin m × Fin 2) (z : Fin 2 ⊕ {l : L // l ≠ ℓ ∧ l ≠ y}) :
    extendStruts h x e (pairFirst h z) =
      pairFirst (strutEnds_ne x) (Sum.map id (fun l => strutsRest x.1 x.2 (e l)) z) := by
  rw [extendStruts, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

/-- The leg `ℓ` of an extended bijection is at `x`. -/
theorem extendStruts_self {m : ℕ} {ℓ y : L} (h : ℓ ≠ y) (x : Fin (m + 1) × Fin 2)
    (e : {l : L // l ≠ ℓ ∧ l ≠ y} ≃ Fin m × Fin 2) : extendStruts h x e ℓ = x :=
  extendStruts_pairFirst h x e (.inl 0)

/-- The leg `y` of an extended bijection is at the other end. -/
theorem extendStruts_other {m : ℕ} {ℓ y : L} (h : ℓ ≠ y) (x : Fin (m + 1) × Fin 2)
    (e : {l : L // l ≠ ℓ ∧ l ≠ y} ≃ Fin m × Fin 2) :
    extendStruts h x e y = (x.1, Equiv.swap 0 1 x.2) :=
  extendStruts_pairFirst h x e (.inl 1)

/-- The other legs of an extended bijection keep their ends. -/
theorem extendStruts_inr {m : ℕ} {ℓ y : L} (h : ℓ ≠ y) (x : Fin (m + 1) × Fin 2)
    (e : {l : L // l ≠ ℓ ∧ l ≠ y} ≃ Fin m × Fin 2) (l : {l : L // l ≠ ℓ ∧ l ≠ y}) :
    extendStruts h x e l = (x.1.succAbove (e l).1, (e l).2) :=
  extendStruts_pairFirst h x e (.inr l)

/-- Every bijection of the legs with the ends of `m + 1` struts is extended from exactly one
partner, one end and one bijection of the other legs. -/
theorem extendStruts_bijective {m : ℕ} (ℓ : L) :
    Function.Bijective
      fun p : (y : {y : L // ℓ ≠ y}) ×
          ((Fin (m + 1) × Fin 2) × ({l : L // l ≠ ℓ ∧ l ≠ (y : L)} ≃ Fin m × Fin 2)) =>
        extendStruts p.1.2 p.2.1 p.2.2 := by
  constructor
  · rintro ⟨⟨y, hy⟩, x, e⟩ ⟨⟨y', hy'⟩, x', e'⟩ h
    dsimp only at h
    obtain rfl : x = x' := by rw [← extendStruts_self hy x e, h, extendStruts_self]
    obtain rfl : y = y' := (extendStruts hy' x e').injective (by
      rw [extendStruts_other, ← h, extendStruts_other])
    obtain rfl : e = e' := Equiv.ext fun l => by
      have := congrArg (fun f : L ≃ Fin (m + 1) × Fin 2 => f l) h
      simp only [extendStruts_inr, Prod.mk.injEq, Fin.succAbove_right_inj] at this
      exact Prod.ext this.1 this.2
    rfl
  · intro e
    set x := e ℓ
    set y := e.symm (x.1, Equiv.swap 0 1 x.2)
    have hy : ℓ ≠ y := fun he => by
      have := congrArg e he
      rw [Equiv.apply_symm_apply] at this
      exact strutEnds_ne x this
    let e' : {l : L // l ≠ ℓ ∧ l ≠ y} ≃ Fin m × Fin 2 :=
      (e.subtypeEquiv fun l => by
        rw [Ne, Ne, Ne, Ne, ← e.apply_eq_iff_eq (x := l) (y := ℓ),
          ← e.apply_eq_iff_eq (x := l) (y := y), Equiv.apply_symm_apply]).trans
        (strutsRest x.1 x.2).symm
    refine ⟨⟨⟨y, hy⟩, x, e'⟩, Equiv.ext fun l => ?_⟩
    obtain ⟨z, rfl⟩ := (pairFirst hy).surjective l
    rcases z with i | z
    · fin_cases i
      · exact extendStruts_self hy x e'
      · exact (extendStruts_other hy x e').trans (e.apply_symm_apply _).symm
    · refine (extendStruts_inr hy x e' z).trans ?_
      exact congrArg Subtype.val ((strutsRest x.1 x.2).apply_symm_apply _)

/-- The pairing of an extended bijection joins `ℓ` to `y`. -/
theorem congr_extendStruts {m : ℕ} {ℓ y : L} (h : ℓ ≠ y) (x : Fin (m + 1) × Fin 2)
    (e : {l : L // l ≠ ℓ ∧ l ≠ y} ≃ Fin m × Fin 2) :
    LegPairing.congr (extendStruts h x e).symm (strutPairing (m + 1)) =
      LegPairing.congr (pairFirst h)
        (swapPairing (LegPairing.congr e.symm (strutPairing m))) := by
  refine Subtype.ext (Equiv.ext fun l => ?_)
  obtain ⟨z, rfl⟩ := (pairFirst h).surjective l
  rw [LegPairing.congr_apply]
  obtain ⟨w, hw⟩ := (extendStruts h x e).symm.surjective (pairFirst h z)
  rw [← hw, LegPairing.congr_apply, Equiv.symm_apply_eq]
  rw [Equiv.symm_apply_eq] at hw
  subst hw
  rcases z with i | z
  · fin_cases i
    · exact ((congrArg (strutPairing (m + 1)).1 (extendStruts_self h x e)).trans rfl).trans
        (extendStruts_other h x e).symm
    · refine ((congrArg (strutPairing (m + 1)).1 (extendStruts_other h x e)).trans ?_).trans
        (extendStruts_self h x e).symm
      simp [strutPairing, Equiv.swap_apply_self]
  · refine ((congrArg (strutPairing (m + 1)).1 (extendStruts_inr h x e z)).trans ?_).trans
      (extendStruts_inr h x e _).symm
    simp [strutPairing, LegPairing.coe_congr]

end Extend

variable {R : Type} [CommRing R] [Fintype L] [Fintype L'] {M : Type*} [AddCommGroup M] [Module R M]
  (φ : LeggedSpace R Empty →ₗ[R] M) (δ : R) (n : ℕ)

open scoped Classical in
/-- The ways of joining the legs to the ends of `m` struts, a strut between colours `a` and `b`
weighing `B a b`. -/
def wickTerm (B : Matrix ι ι R) (m : ℕ) (c : L → ι) : LeggedSpace R L →ₗ[R] M :=
  ∑ e : L ≃ Fin m × Fin 2, (∏ j, B (c (e.symm (j, 0))) (c (e.symm (j, 1)))) •
    φ ∘ₗ joinLegsCls R δ (LegPairing.congr e.symm (strutPairing m)).2.1
      (LegPairing.congr e.symm (strutPairing m)).2.2 ∘ₗ
      mapLegsCls R (Equiv.sumEmpty L Empty).symm

open scoped Classical in
/-- The value of a term of the Wick sum. -/
theorem wickTerm_apply (B : Matrix ι ι R) (m : ℕ) (c : L → ι) (u : LeggedSpace R L) :
    wickTerm φ δ B m c u = ∑ e : L ≃ Fin m × Fin 2,
      (∏ j, B (c (e.symm (j, 0))) (c (e.symm (j, 1)))) •
        φ (joinLegsCls R δ (LegPairing.congr e.symm (strutPairing m)).2.1
          (LegPairing.congr e.symm (strutPairing m)).2.2
          (mapLegsCls R (Equiv.sumEmpty L Empty).symm u)) := by
  simp [wickTerm, LinearMap.sum_apply]

/-- Only half as many struts as legs take part. -/
theorem wickTerm_eq_zero (B : Matrix ι ι R) {m : ℕ} (hm : Fintype.card L ≠ 2 * m) (c : L → ι) :
    wickTerm φ δ B m c = 0 := by
  classical
  refine Finset.sum_eq_zero fun e _ => absurd (Fintype.card_congr e) ?_
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  omega

variable [Algebra ℚ R]

/-- The Wick sum of a graph for the weights `B`: the sum, over the ways of joining its legs in
pairs, of the products of the weights of the pairs and the joined graph. -/
def wick (B : Matrix ι ι R) (c : L → ι) : LeggedSpace R L →ₗ[R] M :=
  ∑ m ∈ Finset.range (Fintype.card L + 1), gaussCoeff R m • wickTerm φ δ B m c

/-- The Wick sum from any long enough range. -/
theorem wick_eq_sum_range (B : Matrix ι ι R) (c : L → ι) {N : ℕ} (hN : Fintype.card L + 1 ≤ N) :
    wick φ δ B c = ∑ m ∈ Finset.range N, gaussCoeff R m • wickTerm φ δ B m c := by
  refine Finset.sum_subset (Finset.range_subset_range.2 hN) fun m _ hm => ?_
  rw [Finset.mem_range, not_lt] at hm
  rw [wickTerm_eq_zero φ δ B (by omega), smul_zero]

variable {φ δ}

omit [Algebra ℚ R] in
/-- A term of the Wick sum, split at the partner of `ℓ`. -/
theorem wickTerm_succ [dL : DecidableEq L] {B : Matrix ι ι R} (hB : B.IsSymm) (m : ℕ) (c : L → ι)
    (ℓ : L) (u : LeggedSpace R L) :
    wickTerm φ δ B (m + 1) c u = (2 * (m + 1 : ℕ) : R) •
      ∑ y : {y : L // ℓ ≠ y}, B (c ℓ) (c y) •
        wickTerm φ δ B m (fun l : {l : L // l ≠ ℓ ∧ l ≠ (y : L)} => c l) (joinPair δ y.2 u) := by
  classical
  obtain rfl : dL = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  rw [wickTerm_apply]
  refine Eq.trans ((extendStruts_bijective (m := m) ℓ).sum_comp _).symm ?_
  rw [Fintype.sum_sigma, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  dsimp only
  rw [wickTerm_apply, Fintype.sum_prod_type, Finset.smul_sum, Finset.smul_sum]
  have hterm : ∀ (x : Fin (m + 1) × Fin 2)
      (e : {l : L // l ≠ ℓ ∧ l ≠ (y : L)} ≃ Fin m × Fin 2),
      (∏ j, B (c ((extendStruts y.2 x e).symm (j, 0))) (c ((extendStruts y.2 x e).symm (j, 1)))) •
          φ (joinLegsCls R δ (LegPairing.congr (extendStruts y.2 x e).symm (strutPairing (m + 1))).2.1
            (LegPairing.congr (extendStruts y.2 x e).symm (strutPairing (m + 1))).2.2
            (mapLegsCls R (Equiv.sumEmpty L Empty).symm u)) =
        B (c ℓ) (c y) • ((∏ j, B (c (e.symm (j, 0))) (c (e.symm (j, 1)))) •
          φ (joinLegsCls R δ (LegPairing.congr e.symm (strutPairing m)).2.1
            (LegPairing.congr e.symm (strutPairing m)).2.2
            (mapLegsCls R (Equiv.sumEmpty _ Empty).symm (joinPair δ y.2 u)))) := by
    intro x e
    set E := extendStruts y.2 x e
    have hj : ∀ (i : Fin m) (k : Fin 2), E.symm (x.1.succAbove i, k) = e.symm (i, k) := by
      intro i k
      rw [Equiv.symm_apply_eq, extendStruts_inr, Equiv.apply_symm_apply]
    have h0 : B (c (E.symm (x.1, 0))) (c (E.symm (x.1, 1))) = B (c ℓ) (c y) := by
      obtain ⟨j, k⟩ := x
      have h₁ : E.symm (j, k) = ℓ := E.symm_apply_eq.2 (extendStruts_self y.2 (j, k) e).symm
      have h₂ : E.symm (j, Equiv.swap 0 1 k) = y :=
        E.symm_apply_eq.2 (extendStruts_other y.2 (j, k) e).symm
      fin_cases k
      · simp only [Fin.zero_eta, Equiv.swap_apply_left] at h₁ h₂
        rw [h₁, h₂]
      · simp only [Fin.mk_one, Equiv.swap_apply_right] at h₁ h₂
        rw [h₁, h₂, hB.apply]
    rw [Fin.prod_univ_succAbove _ x.1, h0, ← smul_smul]
    simp only [hj]
    rw [congr_extendStruts, joinLegsCls_pairFirst]
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun e _ => hterm x e]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul R, ← Finset.smul_sum]
  rw [mul_comm (m + 1) 2, Nat.cast_mul, Nat.cast_ofNat]
  congr!

/-- The Wick sum split at the partner of the leg `ℓ`. -/
theorem wick_eq_sum_partner [DecidableEq L] {B : Matrix ι ι R} (hB : B.IsSymm) (c : L → ι)
    (ℓ : L) (u : LeggedSpace R L) :
    wick φ δ B c u = ∑ y : {y : L // ℓ ≠ y}, B (c ℓ) (c y) •
      wick φ δ B (fun l : {l : L // l ≠ ℓ ∧ l ≠ (y : L)} => c l) (joinPair δ y.2 u) := by
  have hne : Fintype.card L ≠ 0 := (Fintype.card_pos_iff.2 ⟨ℓ⟩).ne'
  rw [wick, LinearMap.sum_apply, Finset.sum_range_succ', wickTerm_eq_zero φ δ B (by omega),
    smul_zero, LinearMap.zero_apply, add_zero]
  refine Eq.trans ?_ (Finset.sum_congr rfl fun y _ => congrArg (B (c ℓ) (c y) • ·)
    (LinearMap.congr_fun (wick_eq_sum_range φ δ B _ (N := Fintype.card L)
      (Fintype.card_subtype_lt (p := fun l => l ≠ ℓ ∧ l ≠ (y : L)) (x := ℓ) (by simp))) _).symm)
  simp only [LinearMap.sum_apply, Finset.smul_sum, LinearMap.smul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [wickTerm_succ hB m c ℓ u, smul_smul, gaussCoeff_succ, Finset.smul_sum]
  exact Finset.sum_congr rfl fun y _ => smul_comm _ _ _

omit [Fintype L] [CommRing R] [Algebra ℚ R] in
/-- Joining no legs closes no circle. -/
theorem numJoinCircles_of_isEmpty {V J : Type} [IsEmpty J] (G : LeggedGraph V (J ⊕ L))
    (σ : Equiv.Perm J) : numJoinCircles G σ = 0 := by
  have : IsEmpty (ClosedComponent G.mate (legGluing (V := V) (L := L) σ)) := ⟨fun C =>
    Quot.inductionOn (motive := fun c =>
        (∀ p, Quot.mk _ p = c → legGluing σ p ≠ p) → False) C.1
      (fun p hp => by
        rcases p with q | (l | l)
        · exact hp _ rfl rfl
        · exact isEmptyElim l
        · exact hp _ rfl rfl) C.2⟩
  exact Nat.card_of_isEmpty

/-- The Wick sum of a graph without legs is the graph. -/
theorem wick_empty (B : Matrix ι ι R) (c : Empty → ι) (x : LeggedSpace R Empty) :
    wick φ δ B c x = φ x := by
  classical
  rw [wick, LinearMap.sum_apply, Fintype.card_empty, Finset.sum_range_one, LinearMap.smul_apply,
    wickTerm_apply]
  refine (congrArg _ (Finset.sum_eq_single (Equiv.equivOfIsEmpty Empty (Fin 0 × Fin 2))
    (fun e _ he => absurd (Equiv.ext fun l => l.elim) he)
    fun h => absurd (Finset.mem_univ _) h)).trans ?_
  have hc : gaussCoeff R 0 = 1 := by simp [gaussCoeff]
  rw [hc, one_smul, Finset.univ_eq_empty, Finset.prod_empty, one_smul]
  refine congrArg φ (LinearMap.congr_fun (f := joinLegsCls R δ _ _ ∘ₗ
    mapLegsCls R (Equiv.sumEmpty Empty Empty).symm) (g := LinearMap.id) (hom_ext fun v G => ?_) x)
  rw [LinearMap.comp_apply, LinearMap.id_apply, mapLegsCls_cls, joinLegsCls_cls, joinValue]
  set H := G.mapLegs (Equiv.sumEmpty Empty Empty).symm
  set σ := LegPairing.congr (Equiv.equivOfIsEmpty Empty (Fin 0 × Fin 2)).symm (strutPairing 0)
  rw [numJoinCircles_of_isEmpty, pow_zero, one_smul]
  refine congrArg (cls R) (eq_of_mate fun p => ?_)
  rcases p with p | l
  · refine joinLegs_mate_of_mate H σ.1 _ _ ?_
    refine (map_mate ((Equiv.refl _).sumCongr (Equiv.sumEmpty Empty Empty).symm) G (.inl p)).trans ?_
    rcases G.mate (.inl p) with q | l
    · rfl
    · exact l.elim
  · exact l.elim

/-- The Wick sum does not see the names of the legs. -/
theorem wick_mapLegsCls (B : Matrix ι ι R) {c : L → ι} {c' : L' → ι} (π : L ≃ L')
    (h : ∀ l, c' (π l) = c l) (u : LeggedSpace R L) :
    wick φ δ B c' (mapLegsCls R π u) = wick φ δ B c u := by
  classical
  rw [wick, wick, LinearMap.sum_apply, LinearMap.sum_apply, Fintype.card_congr π]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, wickTerm_apply, wickTerm_apply]
  refine congrArg _ (Fintype.sum_equiv (π.equivCongr (Equiv.refl _)) _ _ fun e => ?_).symm
  set e' := (π.equivCongr (Equiv.refl (Fin m × Fin 2))) e
  have hs : ∀ z, e'.symm z = π (e.symm z) := fun z => rfl
  simp only [hs, h]
  refine congrArg _ (congrArg φ ?_)
  refine Eq.trans ((joinLegsCls_mapLegsCls δ
    (LegPairing.congr e.symm (strutPairing m)).2.1 (LegPairing.congr e.symm (strutPairing m)).2.2
    (LegPairing.congr e'.symm (strutPairing m)).2.1 (LegPairing.congr e'.symm (strutPairing m)).2.2
    π (Equiv.refl Empty) (fun j => ?_) _).trans (mapLegsCls_refl _)).symm ?_
  · obtain ⟨z, rfl⟩ := e.symm.surjective j
    rw [LegPairing.congr_apply, ← hs, ← hs, LegPairing.congr_apply]
  · rw [mapLegsCls_trans, mapLegsCls_trans]
    refine congrArg (joinLegsCls R δ _ _)
      (LinearMap.congr_fun (congrArg (mapLegsCls R) (Equiv.ext fun l => ?_)) u)
    rfl

omit [Algebra ℚ R] in
/-- The coefficient of the empty graph in a combination of graphs without legs. -/
def constantTerm : LeggedSpace R Empty →ₗ[R] R :=
  liftSpace R (fun v _ => if v = 0 then 1 else 0)
    (fun _ _ _ σ => by simp [Fin.equiv_iff_eq.1 ⟨σ⟩])
    (fun v _ w _ => by rw [if_neg (Nat.pos_iff_ne_zero.1 w.pos), smul_zero])
    (fun v _ w _ _ _ => by rw [if_neg (Nat.pos_iff_ne_zero.1 w.pos)]; simp)

omit [Algebra ℚ R] in
open scoped Classical in
/-- The coefficient of the empty graph on the class of a graph. -/
theorem constantTerm_cls {V : Type} [Fintype V] (G : LeggedGraph V Empty) :
    constantTerm (cls R G) = if Fintype.card V = 0 then 1 else 0 :=
  liftSpace_cls _ _ _ _ G (Fintype.equivFin V)

attribute [local instance] LegPairing.fintype in
omit [Algebra ℚ R] in
/-- With a circle counting `-2n` the coefficient of the empty graph kills the sums over all
pairings of `2n + 2` legs. -/
theorem constantTerm_joinAllPairings (n : ℕ) (J : Type) [Fintype J]
    (hJ : Fintype.card J = 2 * n + 2) (u : LeggedSpace R (J ⊕ Empty)) :
    constantTerm (joinAllPairings R J Empty (-(2 * n : R)) u) = 0 := by
  classical
  refine LinearMap.congr_fun (f := constantTerm ∘ₗ joinAllPairings R J Empty (-(2 * n : R)))
    (g := 0) (hom_ext fun v G => ?_) u
  rw [LinearMap.comp_apply, LinearMap.zero_apply]
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · obtain ⟨a⟩ : Nonempty J := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨b, hb⟩ : ∃ b, G.mate (.inr (.inl a)) = .inr (.inl b) := by
      rcases hG : G.mate (.inr (.inl a)) with ⟨w, _⟩ | b | l
      · exact w.elim0
      · exact ⟨b, rfl⟩
      · exact l.elim
    rw [joinAllPairings_cls_of_mate_leg G _ hb, hJ, Nat.add_sub_cancel, Nat.cast_mul,
      Nat.cast_ofNat, neg_add_cancel, zero_smul, map_zero]
  · rw [joinAllPairings_apply, map_sum]
    refine Finset.sum_eq_zero fun σ _ => ?_
    rw [joinLegsCls_cls, joinValue, map_smul, constantTerm_cls, Fintype.card_fin,
      if_neg hv.ne', smul_zero]

/-- The value of the Gaussian of `Λ` alone: the negative-dimensional integral of the empty graph,
as a scalar. -/
def gaussScalar [Fintype ι] (δ : R) (n : ℕ) (Λ : Matrix ι ι R) : R :=
  gaussValue constantTerm δ n Λ Empty.elim (cls R emptyLegged)

omit [Algebra ℚ R] in
/-- Struts beside a graph without legs: the pairings within colours only make circles. -/
theorem colourSum_unionCls_struts {m : ℕ} (col : Empty ⊕ Fin m × Fin 2 → ι)
    (x : LeggedSpace R Empty) :
    colourSum φ δ col (unionCls R x (cls R (struts m))) =
      colourSum constantTerm δ col (unionCls R (cls R emptyLegged) (cls R (struts m))) • φ x := by
  classical
  rw [colourSum_apply, colourSum_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  set J := Empty ⊕ Fin m × Fin 2
  set S := cls R (struts m)
  set G := (struts m).mapLegs ((Equiv.emptySum Empty _).symm.trans (Equiv.sumEmpty J Empty).symm)
  have key : ∀ z : LeggedSpace R Empty,
      joinLegsCls R δ σ.1.2.1 σ.1.2.2 (mapLegsCls R (Equiv.sumEmpty J Empty).symm
        (unionCls R z S)) = δ ^ numJoinCircles G σ.1.1 • z := by
    intro z
    have hu : mapLegsCls R (Equiv.sumEmpty J Empty).symm (unionCls R z S) =
        mapLegsCls R ((Equiv.refl J).sumCongr (Equiv.sumEmpty Empty Empty))
          (mapLegsCls R (Equiv.sumAssoc J Empty Empty) (unionCls R (cls R G) z)) := by
      rw [← mapLegsCls_cls, unionCls_mapLegsCls_left, unionCls_comm z S, mapLegsCls_trans,
        mapLegsCls_trans, mapLegsCls_trans]
      refine LinearMap.congr_fun (congrArg (mapLegsCls R) (Equiv.ext fun l => ?_)) _
      rcases l with e | p
      · exact e.elim
      · rfl
    rw [hu, joinLegsCls_mapLegsCls δ σ.1.2.1 σ.1.2.2 σ.1.2.1 σ.1.2.2 (Equiv.refl J)
      (Equiv.sumEmpty Empty Empty) (fun _ => rfl), ← unionCls_joinLegsCls, joinLegsCls_cls,
      joinValue, map_smul, LinearMap.smul_apply, map_smul, cls_eq_cls_emptyLegged,
      unionCls_comm z (cls R emptyLegged), mapLegsCls_trans]
    refine congrArg (δ ^ _ • ·) (Eq.trans ?_ (unionCls_empty z))
    refine LinearMap.congr_fun (congrArg (mapLegsCls R) (Equiv.ext fun l => ?_)) _
    rcases l with l | l <;> exact l.elim
  rw [key, key, map_smul, map_smul, constantTerm_cls]
  simp

/-- The negative-dimensional integral of a graph without legs is the graph times that of the
Gaussian alone. -/
theorem gaussValue_empty [Fintype ι] (Λ : Matrix ι ι R) (x : LeggedSpace R Empty) :
    gaussValue φ δ n Λ Empty.elim x = gaussScalar δ n Λ • φ x := by
  rw [gaussScalar, gaussValue, gaussValue, LinearMap.sum_apply, LinearMap.sum_apply,
    Finset.sum_smul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, mul_smul, gaussTerm_apply,
    gaussTerm_apply, Finset.sum_smul]
  refine congrArg _ (Finset.sum_congr rfl fun p _ => ?_)
  rw [smul_eq_mul, mul_smul]
  refine congrArg _ ?_
  by_cases h : IsBalanced n (Sum.elim (Empty.elim : Empty → ι) (strutColour p))
  · rw [balancedSum_of_isBalanced φ δ h, balancedSum_of_isBalanced constantTerm δ h,
      colourSum_unionCls_struts]
  · rw [balancedSum_of_not_isBalanced φ δ h, balancedSum_of_not_isBalanced constantTerm δ h,
      zero_smul]

/-- The negative-dimensional integral does not see the names of the legs. -/
theorem gaussValue_mapLegsCls [Fintype ι] (Λ : Matrix ι ι R) {c : L → ι} {c' : L' → ι}
    (π : L ≃ L') (h : ∀ l, c' (π l) = c l) (u : LeggedSpace R L) :
    gaussValue φ δ n Λ c' (mapLegsCls R π u) = gaussValue φ δ n Λ c u := by
  simp only [gaussValue, LinearMap.sum_apply, LinearMap.smul_apply, gaussTerm_apply]
  refine Finset.sum_congr rfl fun m _ => congrArg _ (Finset.sum_congr rfl fun p _ => congrArg _ ?_)
  rw [← mapLegsCls_refl (cls R (struts m)), unionCls_mapLegsCls, mapLegsCls_refl]
  refine balancedSum_mapLegsCls φ δ n _ ?_ _
  rintro (l | x)
  · exact h l
  · rfl

variable {n} [Fintype ι] [DecidableEq ι] {Λ Λ' : Matrix ι ι R}

/-- Integration by parts, solved for the graph with the leg `ℓ`. -/
theorem gaussValue_update [DecidableEq L]
    (hφ : ∀ (J : Type) [Fintype J], Fintype.card J = 2 * n + 2 →
      ∀ v : LeggedSpace R (J ⊕ Empty), φ (joinAllPairings R J Empty δ v) = 0)
    (hΛ : Λ.IsSymm) (hΛ' : Λ' * Λ = 1) (c : L → ι) (ℓ : L) (a : ι) (u : LeggedSpace R L) :
    gaussValue φ δ n Λ (Function.update c ℓ a) u = -∑ y : {y : L // ℓ ≠ y}, Λ' a (c y) •
      gaussValue φ δ n Λ (fun l : {l : L // l ≠ ℓ ∧ l ≠ (y : L)} => c l) (joinPair δ y.2 u) := by
  classical
  set G := fun y => gaussValue φ δ n Λ (Function.update c ℓ y) u
  set H := fun y : {y : L // ℓ ≠ y} =>
    gaussValue φ δ n Λ (fun l : {l : L // l ≠ ℓ ∧ l ≠ (y : L)} => c l) (joinPair δ y.2 u)
  have h : ∀ b, (∑ y, Λ b y • G y) + ∑ y : {y : L // ℓ ≠ y}, (if c y = b then H y else 0) = 0 := by
    intro b
    refine Eq.trans (congrArg _ ?_) (gaussValue_by_parts hφ hΛ c ℓ b u)
    rw [← Finset.sum_filter]
    refine Finset.sum_bij' (fun y hy => ⟨y, y.2, (Finset.mem_filter.1 hy).2⟩)
      (fun y _ => ⟨y, y.2.1⟩) (fun _ _ => Finset.mem_univ _)
      (fun y _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, y.2.2⟩) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl)
  have hinv : ∀ y, ∑ b, Λ' a b * Λ b y = if a = y then 1 else 0 := fun y => by
    rw [← Matrix.mul_apply, hΛ', Matrix.one_apply]
  have hsum : ∑ b, Λ' a b • ((∑ y, Λ b y • G y) +
      ∑ y : {y : L // ℓ ≠ y}, (if c y = b then H y else 0)) = 0 :=
    Finset.sum_eq_zero fun b _ => by rw [h b, smul_zero]
  simp only [smul_add, Finset.smul_sum, Finset.sum_add_distrib, smul_smul, smul_ite,
    smul_zero] at hsum
  have hG : ∑ b, ∑ y, (Λ' a b * Λ b y) • G y = G a := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, hinv, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
  have hH : ∑ b, ∑ y : {y : L // ℓ ≠ y}, (if c y = b then Λ' a b • H y else 0) =
      ∑ y : {y : L // ℓ ≠ y}, Λ' a (c y) • H y := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [hG, hH] at hsum
  exact eq_neg_of_add_eq_zero_left hsum

/-- **Wick's formula.** If `φ` kills the sums over all pairings of `2n + 2` legs and `Λ'` is the
inverse of the symmetric matrix `Λ`, the negative-dimensional integral of a graph against the
Gaussian of `Λ` is that of the Gaussian alone times the Wick sum of the graph for `-Λ'`. -/
theorem gaussValue_eq_smul_wick
    (hφ : ∀ (J : Type) [Fintype J], Fintype.card J = 2 * n + 2 →
      ∀ v : LeggedSpace R (J ⊕ Empty), φ (joinAllPairings R J Empty δ v) = 0)
    (hΛ : Λ.IsSymm) (hΛs : Λ'.IsSymm) (hΛ' : Λ' * Λ = 1) (c : L → ι) (u : LeggedSpace R L) :
    gaussValue φ δ n Λ c u = gaussScalar δ n Λ • wick φ δ (-Λ') c u := by
  classical
  induction hd : Fintype.card L using Nat.strong_induction_on generalizing L with
  | _ d ih =>
    rcases isEmpty_or_nonempty L with hL | ⟨⟨ℓ⟩⟩
    · obtain ⟨x, rfl⟩ : ∃ x, mapLegsCls R (Equiv.equivOfIsEmpty Empty L) x = u :=
        ⟨mapLegsCls R (Equiv.equivOfIsEmpty L Empty) u, by
          rw [mapLegsCls_trans]
          exact (LinearMap.congr_fun (congrArg (mapLegsCls R)
            (Equiv.ext fun l => isEmptyElim l)) u).trans (mapLegsCls_refl u)⟩
      rw [gaussValue_mapLegsCls n Λ _ (c := Empty.elim) fun l => l.elim,
        wick_mapLegsCls _ _ (c := Empty.elim) fun l => l.elim, gaussValue_empty, wick_empty]
    · have hB : (-Λ').IsSymm := hΛs.neg
      conv_lhs => rw [← Function.update_eq_self ℓ c]
      rw [gaussValue_update hφ hΛ hΛ', wick_eq_sum_partner hB c ℓ u, Finset.smul_sum,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [ih _ (hd ▸ Fintype.card_subtype_lt (p := fun l => l ≠ ℓ ∧ l ≠ (y : L)) (x := ℓ)
        (by simp)) _ _ rfl, Matrix.neg_apply, smul_comm, neg_smul, smul_neg]

end Canon.FiniteType.LeggedGraph

end
