import Canon.RingTheory.FormalGroup.FormalAModule.CartierDieudonne
import Mathlib.RingTheory.WittVector.Frobenius
import Mathlib.FieldTheory.Finite.Polynomial
import Mathlib.NumberTheory.Basic

noncomputable section

universe v

namespace HT.Witnesses.RingTheory.FormalGroup.FormalAModule.CartierDieudonne

open MvPolynomial

variable (p : ℕ) [hp : Fact p.Prime]

local notation "𝕎" => WittVector p

/-- The ghost component as a sum: `w_n(x) = Σ_{i ≤ n} p^i x_i^{p^{n-i}}`. -/
theorem ghost_eq_sum {S : Type*} [CommRing S] (x : 𝕎 S) (n : ℕ) :
    WittVector.ghostComponent n x =
      ∑ i ∈ Finset.range (n + 1), (p : S) ^ i * x.coeff i ^ p ^ (n - i) := by
  rw [WittVector.ghostComponent_apply, aeval_wittPolynomial]

/-- `w_{n+1}(x) = Σ_{i ≤ n} p^i x_i^{p^{n+1-i}} + p^{n+1} x_{n+1}`. -/
theorem ghost_succ_eq {S : Type*} [CommRing S] (x : 𝕎 S) (n : ℕ) :
    WittVector.ghostComponent (n + 1) x =
      ∑ i ∈ Finset.range (n + 1), (p : S) ^ i * x.coeff i ^ p ^ (n + 1 - i) +
        (p : S) ^ (n + 1) * x.coeff (n + 1) := by
  rw [ghost_eq_sum, Finset.sum_range_succ, Nat.sub_self, pow_zero, pow_one]

/-- `w_n ∘ 𝕎(f) = f ∘ w_n`. -/
theorem ghost_map {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T) (x : 𝕎 S) (n : ℕ) :
    WittVector.ghostComponent n (WittVector.map f x) = f (WittVector.ghostComponent n x) := by
  simp [ghost_eq_sum, map_sum]

omit hp in
/-- `p^k ∣ a - b` with `k ≥ 1` gives `p^{k+1} ∣ a^p - b^p`. -/
theorem pow_succ_dvd_sub_pow {S : Type*} [CommRing S] {a b : S} {k : ℕ} (hk : 1 ≤ k)
    (h : (p : S) ^ k ∣ a - b) : (p : S) ^ (k + 1) ∣ a ^ p - b ^ p := by
  have h1 : (p : S) ∣ a - b := (dvd_pow_self _ (by omega)).trans h
  rw [← geom_sum₂_mul, pow_succ']
  refine mul_dvd_mul ?_ h
  let f : S →+* S ⧸ Ideal.span {(p : S)} := Ideal.Quotient.mk _
  have hf : ∀ r : S, (p : S) ∣ r ↔ f r = 0 := fun r ↦ by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  rw [hf, map_sub, sub_eq_zero] at h1
  rw [hf, RingHom.map_geom_sum₂, h1, geom_sum₂_self, mul_eq_zero_of_left]
  rw [← map_natCast f, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

/-- `S` has no `p`-torsion. -/
def PTorsionFree (S : Type*) [CommRing S] : Prop := ∀ a : S, (p : S) * a = 0 → a = 0

omit hp in
theorem PTorsionFree.pow_mul_cancel {S : Type*} [CommRing S] (hS : PTorsionFree p S) (n : ℕ)
    {a b : S} (h : (p : S) ^ n * a = (p : S) ^ n * b) : a = b := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    refine ih (sub_eq_zero.1 (hS _ ?_))
    rw [mul_sub, sub_eq_zero, ← mul_assoc, ← mul_assoc, ← pow_succ', h]

/-- Over a ring without `p`-torsion a Witt vector is determined by its ghost components. -/
theorem ghost_injective {S : Type*} [CommRing S] (hS : PTorsionFree p S) {x y : 𝕎 S}
    (h : ∀ n, WittVector.ghostComponent n x = WittVector.ghostComponent n y) : x = y := by
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hn := h n
    rw [ghost_eq_sum, ghost_eq_sum, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_congr rfl fun i hi ↦ by rw [ih i (Finset.mem_range.1 hi)]] at hn
    simpa using hS.pow_mul_cancel p n (add_left_cancel hn)

theorem PTorsionFree.witt {S : Type*} [CommRing S] (hS : PTorsionFree p S) :
    PTorsionFree p (𝕎 S) := fun z hz ↦ ghost_injective p hS fun n ↦ by
  have h := congrArg (WittVector.ghostComponent n) hz
  rw [map_mul, map_natCast, map_zero] at h
  rw [hS _ h, map_zero]

open Classical in
/-- The coordinates of the Witt vector with prescribed ghost components `g` (Dwork's lemma). -/
def dworkCoeff {S : Type*} [CommRing S] (g : ℕ → S) (n : ℕ) : S :=
  if h : (p : S) ^ n ∣ g n - ∑ i : Fin n, (p : S) ^ (i : ℕ) * dworkCoeff g i ^ p ^ (n - i)
  then h.choose else 0
termination_by n
decreasing_by exact i.isLt

/-- Dwork's lemma: over a ring without `p`-torsion with a Frobenius lift `ψ`, a sequence `g`
with `g_{n+1} ≡ ψ(g_n) mod p^{n+1}` is the ghost sequence of a Witt vector. -/
theorem dwork {S : Type*} [CommRing S] (ψ : S →+* S) (hψ : ∀ s, (p : S) ∣ ψ s - s ^ p)
    (g : ℕ → S) (hg : ∀ n, (p : S) ^ (n + 1) ∣ g (n + 1) - ψ (g n)) (n : ℕ) :
    WittVector.ghostComponent n (WittVector.mk p (dworkCoeff p g)) = g n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    set x := WittVector.mk p (dworkCoeff p g)
    have hdiv : (p : S) ^ n ∣ g n - ∑ i : Fin n, (p : S) ^ (i : ℕ) *
        dworkCoeff p g i ^ p ^ (n - i) := by
      cases n with
      | zero => simp
      | succ m =>
        have hm := ih m (Nat.lt_succ_self m)
        rw [ghost_eq_sum] at hm
        rw [Fin.sum_univ_eq_sum_range (fun i ↦ (p : S) ^ i * dworkCoeff p g i ^
          p ^ (m + 1 - i)), show g (m + 1) - _ = (g (m + 1) - ψ (g m)) + (ψ (g m) -
          ∑ i ∈ Finset.range (m + 1), (p : S) ^ i * dworkCoeff p g i ^ p ^ (m + 1 - i))
          by ring]
        refine dvd_add (hg m) ?_
        rw [← hm, map_sum, ← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun i hi ↦ ?_
        have hi := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        have e1 : (p : S) ^ (m + 1) = (p : S) ^ i * (p : S) ^ (m - i + 1) := by
          rw [← pow_add]; congr 1; omega
        have e2 : dworkCoeff p g i ^ p ^ (m + 1 - i) = (x.coeff i ^ p) ^ p ^ (m - i) := by
          rw [← pow_mul, ← pow_succ', show m + 1 - i = m - i + 1 by omega]; rfl
        rw [map_mul, map_pow, map_natCast, map_pow, ← mul_sub, e1, e2]
        exact mul_dvd_mul_left _ (dvd_sub_pow_of_dvd_sub (hψ _) _)
    have hx : x.coeff n = hdiv.choose := by
      change dworkCoeff p g n = _
      rw [dworkCoeff, dif_pos hdiv]
    rw [ghost_eq_sum, Finset.sum_range_succ, Nat.sub_self, pow_zero, pow_one, hx,
      ← hdiv.choose_spec, ← Fin.sum_univ_eq_sum_range (fun i ↦ (p : S) ^ i * x.coeff i ^
        p ^ (n - i))]
    simp only [x, WittVector.coeff_mk]; ring

omit hp in
theorem PTorsionFree.dvd_of_pow_succ_dvd_mul {S : Type*} [CommRing S] (hS : PTorsionFree p S)
    {a : S} {k : ℕ} (h : (p : S) ^ (k + 1) ∣ (p : S) * a) : (p : S) ^ k ∣ a := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, hS.pow_mul_cancel p 1 (by rw [pow_one, hc, pow_succ']; ring)⟩

omit hp in
theorem torsionFree_of_charZero {S : Type*} [CommRing S] [IsDomain S] [CharZero S] (hp0 : p ≠ 0) :
    PTorsionFree p S := fun _ h ↦ (mul_eq_zero.1 h).resolve_left (Nat.cast_ne_zero.2 hp0)

/-- `w_{n+1}(x) = ψ(w_n(x)) + p^{n+1} x_{n+1}` when `ψ(x_i) = x_i^p` for all `i`. -/
theorem ghost_succ_eq_map {S : Type*} [CommRing S] (ψ : S →+* S) (x : 𝕎 S)
    (hx : ∀ i, ψ (x.coeff i) = x.coeff i ^ p) (n : ℕ) :
    WittVector.ghostComponent (n + 1) x =
      ψ (WittVector.ghostComponent n x) + (p : S) ^ (n + 1) * x.coeff (n + 1) := by
  rw [ghost_succ_eq, ghost_eq_sum, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [map_mul, map_pow, map_natCast, map_pow, hx, ← pow_mul, ← pow_succ',
    show n + 1 - i = n - i + 1 by omega]

/-- The universal polynomial ring `ℤ[X_0, X_1, …]`. -/
abbrev Univ := MvPolynomial ℕ ℤ

/-- The universal Witt vector `(X_0, X_1, …)`. -/
def univ : 𝕎 Univ := WittVector.mk p X

/-- Evaluation at the coordinates of `x`. -/
def ev {B : Type*} [CommRing B] (x : 𝕎 B) : Univ →+* B := eval₂Hom (Int.castRingHom B) x.coeff

theorem map_ev_univ {B : Type*} [CommRing B] (x : 𝕎 B) : WittVector.map (ev p x) (univ p) = x := by
  ext n; simp [ev, univ]

theorem torsionFree_univ : PTorsionFree p Univ := torsionFree_of_charZero p hp.out.ne_zero

theorem dvd_expand_sub_pow (f : Univ) : (p : Univ) ∣ expand p f - f ^ p := by
  rw [← C_eq_coe_nat, C_dvd_iff_zmod, map_sub, sub_eq_zero, map_expand, map_pow,
    MvPolynomial.expand_zmod]

/-- The Frobenius lift `X_i ↦ X_i^p` of `ℤ[X]`. -/
def expandHom : Univ →+* Univ := (expand p : Univ →ₐ[ℤ] Univ).toRingHom

omit hp in
theorem expandHom_apply (f : Univ) : expandHom p f = expand p f := rfl

theorem map_frobenius {B C : Type*} [CommRing B] [CommRing C] (f : B →+* C) (x : 𝕎 B) :
    WittVector.map f (WittVector.frobenius x) = WittVector.frobenius (WittVector.map f x) :=
  WittVector.ext fun n ↦ by
    rw [WittVector.map_coeff, WittVector.coeff_frobenius, WittVector.coeff_frobenius]
    exact (DFunLike.congr_fun (comp_aeval (R := ℤ) x.coeff f.toIntAlgHom)
      (WittVector.frobeniusPoly p n) : _)

/-- `f_p(X) ≡ X^p mod p 𝕎(ℤ[X])` for the universal Witt vector. -/
theorem exists_frobenius_univ :
    ∃ y : 𝕎 Univ, (p : 𝕎 Univ) * y = WittVector.frobenius (univ p) - univ p ^ p := by
  set U := univ p
  have hU : ∀ i, expand p (U.coeff i) = U.coeff i ^ p := fun i ↦ by
    simp only [U, univ, WittVector.coeff_mk, expand_X]
  have key := ghost_succ_eq_map p (expand p).toRingHom U hU
  have hdiv (n : ℕ) : (p : Univ) ∣ WittVector.ghostComponent (n + 1) U -
      WittVector.ghostComponent n U ^ p := by
    rw [key, add_sub_right_comm]
    exact dvd_add (dvd_expand_sub_pow p _) (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _)
  let h n := (hdiv n).choose
  have hh (n : ℕ) : (p : Univ) * h n = WittVector.ghostComponent (n + 1) U -
      WittVector.ghostComponent n U ^ p := (hdiv n).choose_spec.symm
  have hg (n : ℕ) : (p : Univ) ^ (n + 1) ∣ h (n + 1) - expand p (h n) := by
    refine (torsionFree_univ p).dvd_of_pow_succ_dvd_mul p ?_
    have e : (p : Univ) * (h (n + 1) - expand p (h n)) = (p : Univ) ^ (n + 2) * U.coeff (n + 2) -
        (WittVector.ghostComponent (n + 1) U ^ p -
          expand p (WittVector.ghostComponent n U) ^ p) := by
      have e2 := congrArg (expand p) (hh n)
      rw [map_mul, map_natCast, map_sub, map_pow] at e2
      have k1 := key (n + 1)
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at k1
      rw [mul_sub, e2, hh]
      linear_combination k1
    rw [e]
    refine dvd_sub (dvd_mul_right _ _) (pow_succ_dvd_sub_pow p (k := n + 1) (by omega) ?_)
    have k0 := key n
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at k0
    rw [k0, add_sub_cancel_left]
    exact dvd_mul_right _ _
  refine ⟨WittVector.mk p (dworkCoeff p h), ghost_injective p (torsionFree_univ p) fun n ↦ ?_⟩
  have hd := dwork p (expandHom p) (fun s ↦ by rw [expandHom_apply]; exact dvd_expand_sub_pow p s)
    h (fun n ↦ by rw [expandHom_apply]; exact hg n) n
  rw [map_mul, map_natCast, hd, hh, map_sub, map_pow, WittVector.ghostComponent_frobenius]

/-- `f_p(x) ≡ x^p mod p 𝕎(B)` for every commutative ring `B`. -/
theorem dvd_frobenius_sub_pow {B : Type*} [CommRing B] (x : 𝕎 B) :
    (p : 𝕎 B) ∣ WittVector.frobenius x - x ^ p := by
  obtain ⟨y, hy⟩ := exists_frobenius_univ p
  refine ⟨WittVector.map (ev p x) y, ?_⟩
  have := congrArg (WittVector.map (ev p x)) hy
  rw [map_mul, map_natCast, map_sub, map_pow, map_frobenius, map_ev_univ] at this
  exact this.symm

/-- The `p`-typical Witt vector functor `𝕎(ℤ[X])` has no `p`-torsion. -/
theorem torsionFree_witt_univ : PTorsionFree p (𝕎 Univ) := (torsionFree_univ p).witt p

theorem frobenius_pow_succ_apply {B : Type*} [CommRing B] (j : ℕ) (x : 𝕎 B) :
    (WittVector.frobenius ^ (j + 1) : 𝕎 B →+* 𝕎 B) x =
      WittVector.frobenius ((WittVector.frobenius ^ j : 𝕎 B →+* 𝕎 B) x) := by
  rw [pow_succ', RingHom.mul_def, RingHom.comp_apply]

/-- The Frobenius powers `f^j(X)` of the universal Witt vector. -/
def frobUnivSeq (j : ℕ) : 𝕎 Univ := (WittVector.frobenius ^ j : 𝕎 Univ →+* 𝕎 Univ) (univ p)

/-- The universal Artin–Hasse exponential `Δ(X) ∈ 𝕎(𝕎(ℤ[X]))`, ghost components `f^j(X)`:
Dwork's lemma for `𝕎(ℤ[X])` with its Frobenius lift `f`. -/
def univArtinHasse : 𝕎 (𝕎 Univ) := WittVector.mk p (dworkCoeff p (frobUnivSeq p))

theorem ghost_univArtinHasse (j : ℕ) :
    WittVector.ghostComponent j (univArtinHasse p) =
      (WittVector.frobenius ^ j : 𝕎 Univ →+* 𝕎 Univ) (univ p) :=
  dwork p WittVector.frobenius (dvd_frobenius_sub_pow p) (frobUnivSeq p)
    (fun n ↦ by rw [frobUnivSeq, frobUnivSeq, frobenius_pow_succ_apply, sub_self];
                exact dvd_zero _) j

/-- The Artin–Hasse exponential `Δ : 𝕎(B) → 𝕎(𝕎(B))`, `Δ(x) = 𝕎(𝕎(ev_x))(Δ(X))`. -/
def artinHasse {B : Type*} [CommRing B] (x : 𝕎 B) : 𝕎 (𝕎 B) :=
  WittVector.map (WittVector.map (ev p x)) (univArtinHasse p)

theorem map_frobenius_pow {B C : Type*} [CommRing B] [CommRing C] (f : B →+* C) (j : ℕ)
    (x : 𝕎 B) : WittVector.map f ((WittVector.frobenius ^ j : 𝕎 B →+* 𝕎 B) x) =
      (WittVector.frobenius ^ j : 𝕎 C →+* 𝕎 C) (WittVector.map f x) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [frobenius_pow_succ_apply, frobenius_pow_succ_apply, map_frobenius, ih]

/-- The ghost law `w_j ∘ Δ = f^j`. -/
theorem ghost_artinHasse {B : Type*} [CommRing B] (x : 𝕎 B) (j : ℕ) :
    WittVector.ghostComponent j (artinHasse p x) = (WittVector.frobenius ^ j : 𝕎 B →+* 𝕎 B) x := by
  rw [artinHasse, ghost_map, ghost_univArtinHasse, map_frobenius_pow, map_ev_univ]

theorem map_comp_witt {B C D : Type*} [CommRing B] [CommRing C] [CommRing D] (f : C →+* D)
    (g : B →+* C) (x : 𝕎 B) :
    WittVector.map (f.comp g) x = WittVector.map f (WittVector.map g x) := by
  ext n; simp

theorem ev_map {B C : Type*} [CommRing B] [CommRing C] (f : B →+* C) (x : 𝕎 B) :
    ev p (WittVector.map f x) = f.comp (ev p x) :=
  MvPolynomial.ringHom_ext (fun r ↦ by simp [ev]) (fun i ↦ by simp [ev])

/-- Naturality: `Δ ∘ 𝕎(f) = 𝕎(𝕎(f)) ∘ Δ`. -/
theorem artinHasse_map {B C : Type*} [CommRing B] [CommRing C] (f : B →+* C) (x : 𝕎 B) :
    artinHasse p (WittVector.map f x) = WittVector.map (WittVector.map f) (artinHasse p x) := by
  rw [artinHasse, artinHasse, ev_map, ← map_comp_witt]
  congr 1

/-- The universal pair `ℤ[X_{b,n}]`, `b ∈ Bool`. -/
abbrev Univ₂ := MvPolynomial (Bool × ℕ) ℤ

/-- The two universal Witt vectors over `ℤ[X_{b,n}]`. -/
def univ₂ (b : Bool) : 𝕎 Univ₂ := WittVector.mk p fun n ↦ X (b, n)

/-- Evaluation at the coordinates of `x` (`b = false`) and `y` (`b = true`). -/
def ev₂ {B : Type*} [CommRing B] (x y : 𝕎 B) : Univ₂ →+* B :=
  eval₂Hom (Int.castRingHom B) fun bn ↦ if bn.1 then y.coeff bn.2 else x.coeff bn.2

theorem map_ev₂_false {B : Type*} [CommRing B] (x y : 𝕎 B) :
    WittVector.map (ev₂ p x y) (univ₂ p false) = x := by
  ext n; simp [ev₂, univ₂]

theorem map_ev₂_true {B : Type*} [CommRing B] (x y : 𝕎 B) :
    WittVector.map (ev₂ p x y) (univ₂ p true) = y := by
  ext n; simp [ev₂, univ₂]

theorem torsionFree_witt_univ₂ : PTorsionFree p (𝕎 Univ₂) :=
  (torsionFree_of_charZero p hp.out.ne_zero).witt p

theorem artinHasse_add {B : Type*} [CommRing B] (x y : 𝕎 B) :
    artinHasse p (x + y) = artinHasse p x + artinHasse p y := by
  have key : artinHasse p (univ₂ p false + univ₂ p true) =
      artinHasse p (univ₂ p false) + artinHasse p (univ₂ p true) :=
    ghost_injective p (torsionFree_witt_univ₂ p) fun n ↦ by
      rw [map_add, ghost_artinHasse, ghost_artinHasse, ghost_artinHasse, map_add]
  have := congrArg (WittVector.map (WittVector.map (ev₂ p x y))) key
  rwa [map_add, ← artinHasse_map, ← artinHasse_map, ← artinHasse_map, map_add, map_ev₂_false,
    map_ev₂_true] at this

theorem artinHasse_mul {B : Type*} [CommRing B] (x y : 𝕎 B) :
    artinHasse p (x * y) = artinHasse p x * artinHasse p y := by
  have key : artinHasse p (univ₂ p false * univ₂ p true) =
      artinHasse p (univ₂ p false) * artinHasse p (univ₂ p true) :=
    ghost_injective p (torsionFree_witt_univ₂ p) fun n ↦ by
      rw [map_mul, ghost_artinHasse, ghost_artinHasse, ghost_artinHasse, map_mul]
  have := congrArg (WittVector.map (WittVector.map (ev₂ p x y))) key
  rwa [map_mul, ← artinHasse_map, ← artinHasse_map, ← artinHasse_map, map_mul, map_ev₂_false,
    map_ev₂_true] at this

theorem artinHasse_one {B : Type*} [CommRing B] : artinHasse p (1 : 𝕎 B) = 1 := by
  have key : artinHasse p (1 : 𝕎 ℤ) = 1 :=
    ghost_injective p ((torsionFree_of_charZero p hp.out.ne_zero).witt p) fun n ↦ by
      rw [ghost_artinHasse, map_one, map_one]
  have := congrArg (WittVector.map (WittVector.map (Int.castRingHom B))) key
  rwa [← artinHasse_map, map_one, map_one] at this

/-- The Artin–Hasse exponential `Δ : 𝕎(B) →+* 𝕎(𝕎(B))`. -/
def artinHasseHom (B : Type*) [CommRing B] : 𝕎 B →+* 𝕎 (𝕎 B) where
  toFun := artinHasse p
  map_one' := artinHasse_one p
  map_mul' := artinHasse_mul p
  map_zero' := by
    have h := artinHasse_add p (0 : 𝕎 B) 0
    rw [add_zero] at h
    exact (add_eq_left.1 h.symm)
  map_add' := artinHasse_add p

open CategoryTheory

omit hp in
theorem ghostPolynomial_int (n : ℕ) :
    RamifiedWittVector.ghostPolynomial (p : ℤ) p n = wittPolynomial p ℤ n := by
  rw [wittPolynomial_eq_sum_C_mul_X_pow]
  rfl

/-- Mathlib's `p`-typical Witt vectors `𝕎` with `WittVector.map`, `WittVector.ghostComponent` and
`WittVector.frobenius`, as a ramified Witt vector functor for `A = ℤ`, `π = q = p`. -/
def wittVectorFunctor : RamifiedWittVectorFunctor.{0, v} ℤ (p : ℤ) p :=
   { toFunctor :=
      { obj := fun B ↦ CommAlgCat.of ℤ (WittVector p B)
        map := fun φ ↦ CommAlgCat.ofHom (WittVector.map φ.hom.toRingHom).toIntAlgHom
        map_id := fun _ ↦ by ext; rfl
        map_comp := fun _ _ ↦ by ext; rfl }
     coord := fun _ ↦ ⟨WittVector.coeff, WittVector.mk p, fun _ ↦ rfl, fun _ ↦ rfl⟩
     coord_map := fun _ _ ↦ rfl
     ghost := fun n B ↦
      { toRingHom := WittVector.ghostComponent (p := p) (R := B) n
        commutes' := fun r ↦ by simp }
     ghost_apply := fun n B x ↦ by
      change WittVector.ghostComponent n x = _
      rw [WittVector.ghostComponent_apply, ghostPolynomial_int]
      exact congrArg (fun I : Algebra ℤ B ↦ @MvPolynomial.aeval ℤ B ℕ _ _ I x.coeff
        (wittPolynomial p ℤ n)) (Subsingleton.elim _ _)
     frobenius :=
      { app := fun B ↦ CommAlgCat.ofHom (WittVector.frobenius (p := p) (R := B)).toIntAlgHom
        naturality := fun _ _ φ ↦ CommAlgCat.hom_ext (AlgHom.ext fun x ↦
          (map_frobenius p φ.hom.toRingHom x).symm) }
     ghost_frobenius := fun n _ x ↦ WittVector.ghostComponent_frobenius n x }

/-- The classical Artin–Hasse exponential `Δ : 𝕎 p → 𝕎 p ∘ 𝕎 p` on commutative rings (the case
`A = ℤ`, `π = q = p` of Hazewinkel (18.6.13)), with `w_i ∘ Δ = f^i`. -/
def artinHasseExp : (wittVectorFunctor.{v} p).ArtinHasseExp where
  toNatTrans :=
    { app := fun B ↦ CommAlgCat.ofHom (artinHasseHom p B).toIntAlgHom
      naturality := fun _ _ φ ↦ CommAlgCat.hom_ext (AlgHom.ext fun x ↦
        artinHasse_map p φ.hom.toRingHom x) }
  ghost_app i B x := by
    have h := ghost_artinHasse p (B := B) x i
    rw [RingHom.coe_pow] at h
    exact h

/-- The Artin–Hasse exponential `Δ : W_{2^∞}(-) → W_{2^∞}(W_{2^∞}(-))` of the `2`-typical Witt
vectors, `w_i ∘ Δ = f_2^i` (Hazewinkel, Formal Groups and Applications, (18.6.13) at `A = ℤ`,
`π = q = 2`, the unramified classical case; existence by Dwork's lemma for `𝕎(ℤ[X])`). -/
def artinHasseExpTwo : (wittVectorFunctor.{0} 2).ArtinHasseExp :=
  artinHasseExp 2

end HT.Witnesses.RingTheory.FormalGroup.FormalAModule.CartierDieudonne
