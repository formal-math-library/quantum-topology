import Canon.Lemmas.Soergel.Cartan.Summands
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Idempotents

/-!
# Soergel bimodules as sums of direct summands

A Soergel bimodule is a finite direct sum of grading shifts of direct summands of Bott–Samelson
bimodules.  The terms of the complexes of `Soergel.IsSoergelComplex` are direct summands of finite
direct sums of such shifts.  This is the same by the existence half of the Krull–Schmidt theorem:
the endomorphisms of a term act faithfully on finitely many of its parts, which have finite
dimension.

## Main results

* `Checks.SoergelSummands.exists_orthogonalIdempotents`: an idempotent that is a sum of elements
  `a t` is a sum of orthogonal idempotents, each of them a multiple of one `a t`.
* `Checks.SoergelSummands.isSoergelComplex_iff`: the two descriptions of the terms agree.
-/

noncomputable section

open Polynomial Soergel BimoduleComplex

namespace Checks.SoergelSummands

/-- An algebraic element that is not nilpotent divides a nonzero idempotent, a polynomial in it. -/
theorem exists_isIdempotentElem_mul {k A : Type*} [Field k] [Ring A] [Algebra k A] {x : A}
    (hx : IsAlgebraic k x) (hn : ¬ IsNilpotent x) :
    ∃ g : A, Commute x g ∧ IsIdempotentElem (x * g) ∧ x * g ≠ 0 := by
  obtain ⟨p, hp0, hp⟩ := hx
  obtain ⟨q, hq, hq0⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp0 0
  set a := p.rootMultiplicity 0
  rw [C_0, sub_zero] at hq hq0
  obtain ⟨u, v, huv⟩ := (((irreducible_X (R := k)).coprime_iff_not_dvd).2 hq0).pow_left (m := a + 1)
  have hl (P : k[X]) : x * aeval x P = aeval x (X * P) := by rw [map_mul, aeval_X]
  have h1 : x * aeval x (u * X ^ a) + aeval x (v * q) = 1 := by
    rw [hl, ← map_add, show X * (u * X ^ a) + v * q = 1 by rw [← huv]; ring, map_one]
  have h0 (P : k[X]) : aeval x (P * X ^ a) * aeval x (v * q) = 0 := by
    rw [← map_mul, show P * X ^ a * (v * q) = P * v * (X ^ a * q) by ring, ← hq, map_mul, hp,
      mul_zero]
  refine ⟨aeval x (u * X ^ a), ?_, ?_, fun h => hn ⟨a, ?_⟩⟩
  · rw [Commute, SemiconjBy, hl, mul_comm, map_mul, aeval_X]
  · have h := congrArg (x * aeval x (u * X ^ a) * ·) h1
    rw [IsIdempotentElem]
    simpa only [mul_add, mul_one, mul_assoc, h0, mul_zero, add_zero] using h
  · rw [h, zero_add] at h1
    simpa [h1] using h0 1

/-- **The existence half of the Krull–Schmidt theorem.**  Let the sum of elements `a t` of an
algebra over a field of characteristic zero be an idempotent on which a finite-dimensional
representation is faithful.  Then it is a sum of orthogonal idempotents, each of which is a multiple
of one `a t`. -/
theorem exists_orthogonalIdempotents {k A F ι : Type*} [Field k] [CharZero k] [Ring A]
    [Algebra k A] [AddCommGroup F] [Module k F] [FiniteDimensional k F] [Fintype ι]
    (ρ : A →ₐ[k] Module.End k F) (a : ι → A) (ha : IsIdempotentElem (∑ t, a t))
    (hρ : ∀ f, ρ f = 0 → f * ∑ t, a t = 0) :
    ∃ (κ : Type) (_ : Fintype κ) (e : κ → A), OrthogonalIdempotents e ∧ ∑ j, e j = ∑ t, a t ∧
      ∀ j, ∃ t x y, e j = x * a t * y := by
  suffices H : ∀ (N : ℕ) (p : A), IsIdempotentElem p → p * ∑ t, a t = p → (∑ t, a t) * p = p →
      Module.finrank k (LinearMap.range (ρ p)) ≤ N →
      ∃ (κ : Type) (_ : Fintype κ) (e : κ → A), OrthogonalIdempotents e ∧ ∑ j, e j = p ∧
        ∀ j, ∃ t x y, e j = x * a t * y from H _ _ ha ha ha le_rfl
  have h0 : ∀ p : A, p * ∑ t, a t = p → ρ p = 0 → p = 0 := fun p hp h => hp ▸ hρ p h
  have htr : ∀ p : A, IsIdempotentElem p → LinearMap.trace k F (ρ p) =
      Module.finrank k (LinearMap.range (ρ p)) := fun p hp =>
    (LinearMap.IsIdempotentElem.isProj_range _ (hp.map ρ)).trace
  intro N
  induction N with
  | zero =>
    intro p hp hl hr hN
    have : p = 0 := h0 p hl (LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1
      (Nat.le_zero.1 hN)))
    exact ⟨Empty, inferInstance, fun j => j.elim, ⟨fun j => j.elim, fun j => j.elim⟩,
      by simp [this], fun j => j.elim⟩
  | succ N ih =>
    intro p hp hl hr hN
    rcases eq_or_ne p 0 with rfl | hp0
    · exact ih 0 hp hl hr (by rw [map_zero, LinearMap.range_zero, finrank_bot]; exact N.zero_le)
    -- one of the terms has a trace, so it is not nilpotent
    obtain ⟨t, ht⟩ : ∃ t, LinearMap.trace k F (ρ (p * a t * p)) ≠ 0 := by
      by_contra! h
      refine hp0 (h0 p hl (LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero (hp.map ρ) ?_))
      rw [show p = ∑ t, p * a t * p by rw [← Finset.sum_mul, ← Finset.mul_sum, hl, hp.eq], map_sum,
        map_sum]
      exact Finset.sum_eq_zero fun t _ => h t
    obtain ⟨x, hx⟩ : ∃ x, x = p * a t * p := ⟨_, rfl⟩
    have hpx : p * x = x := by rw [hx, ← mul_assoc, ← mul_assoc, hp.eq]
    have hxp : x * p = x := by rw [hx, mul_assoc, hp.eq]
    have hsx : (∑ t, a t) * x = x := by rw [← hpx, ← mul_assoc, hr]
    obtain ⟨g, hg, hidem, hne⟩ := exists_isIdempotentElem_mul (k := k) (x := x)
      ⟨(ρ x).charpoly * X, mul_ne_zero (LinearMap.charpoly_monic _).ne_zero X_ne_zero, by
        have h := congrArg (· * x) (hρ (aeval x (ρ x).charpoly) (by
          rw [← aeval_algHom_apply, LinearMap.aeval_self_charpoly]))
        rw [map_mul, aeval_X]
        rwa [mul_assoc, hsx, zero_mul] at h⟩
      fun h => ht (hx ▸ (LinearMap.isNilpotent_trace_of_isNilpotent (h.map ρ)).eq_zero)
    have hpe : p * (x * g) = x * g := by rw [← mul_assoc, hpx]
    have hep : x * g * p = x * g := by rw [hg.eq, mul_assoc, hxp]
    have hsub : IsIdempotentElem (p - x * g) := by
      rw [IsIdempotentElem, mul_sub, sub_mul, sub_mul, hp.eq, hpe, hep, hidem.eq, sub_self,
        sub_zero]
    have hes : x * g * ∑ t, a t = x * g := by rw [← hep, mul_assoc (x * g), hl]
    have hsl : (p - x * g) * ∑ t, a t = p - x * g := by rw [sub_mul, hl, hes]
    have hsr : (∑ t, a t) * (p - x * g) = p - x * g := by
      rw [mul_sub, hr, ← mul_assoc, hsx]
    obtain ⟨κ, _, e, he, hsum, hfac⟩ := ih (p - x * g) hsub hsl hsr (by
      have h1 := htr _ hsub
      rw [map_sub, map_sub, htr p hp, htr _ hidem, sub_eq_iff_eq_add] at h1
      have h2 : Module.finrank k (LinearMap.range (ρ (x * g))) ≠ 0 := fun h =>
        hne (h0 _ hes (LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 h)))
      rw [map_sub]
      norm_cast at h1
      omega)
    refine ⟨Option κ, inferInstance, fun j => j.elim (x * g) e, he.option _ hidem ?_ ?_, ?_, ?_⟩
    · rw [hsum, mul_sub, hep, hidem.eq, sub_self]
    · rw [hsum, sub_mul, hpe, hidem.eq, sub_self]
    · rw [Fintype.sum_option]
      simp [hsum]
    · rintro (_ | j)
      · exact ⟨t, p, p * g, by simp only [Option.elim_none, hx, mul_assoc]⟩
      · exact hfac j

variable {k : Type} [Field k] {n : ℕ}

/-- The terms of homological degree `b` have finite dimension, and finitely many of them generate
the whole as a right module. -/
private def IsFinite (X : BimoduleComplex k n) (b : ℤ) : Prop :=
  (∀ a, Module.Finite k (X.piece a b)) ∧ ∃ S : Finset ℤ, ∀ N : Submodule k X.carrier,
    (∀ i, ∀ x ∈ N, X.xr i x ∈ N) → (∀ a ∈ S, X.piece a b ≤ N) → N = ⊤

private theorem isFinite_regular : IsFinite (regular k n) 0 := by
  refine ⟨fun a => ?_, {0}, fun N hN h => ?_⟩
  · change Module.Finite k (if (0 : ℤ) = 0 then polyPiece k n a else ⊥ : Submodule k _)
    rw [if_pos rfl]
    exact finite_polyPiece k n a
  · rw [eq_top_iff]
    rintro f -
    have h1 : (1 : MvPolynomial (Fin n) k) ∈ N := by
      refine h 0 (Finset.mem_singleton_self 0) ?_
      change (1 : MvPolynomial (Fin n) k) ∈ (if (0 : ℤ) = 0 then polyPiece k n 0 else ⊥)
      rw [if_pos rfl]
      exact one_mem_polyPiece k n
    induction f using MvPolynomial.induction_on with
    | C c => exact MvPolynomial.C_eq_smul_one (σ := Fin n) (a := c) ▸ N.smul_mem c h1
    | add p q hp hq => exact N.add_mem hp hq
    | mul_X p i hp => exact mul_comm p (MvPolynomial.X i) ▸ hN i p hp

private theorem IsFinite.of_equiv {X Y : BimoduleComplex k n} {b : ℤ} (h : IsFinite X b)
    (e : X.carrier ≃ₗ[k] Y.carrier) (he : IsBimodHom X Y 0 0 e.toLinearMap) : IsFinite Y b := by
  obtain ⟨hfin, S, hS⟩ := h
  refine ⟨fun a => ?_, S, fun N hN hNS => ?_⟩
  · have := hfin a
    refine Module.Finite.of_injective ((e.symm.toLinearMap ∘ₗ (Y.piece a b).subtype).codRestrict
      (X.piece a b) fun y => ?_) fun y z h => ?_
    · simpa using (IsBimodHom.symm e he).mem a b y y.2
    · exact Subtype.ext (e.symm.injective (congrArg Subtype.val h))
  · have h := hS (N.comap e.toLinearMap) (fun i x hx => ?_) fun a ha x hx => ?_
    · rw [eq_top_iff]
      rintro y -
      have hy : e.symm y ∈ N.comap e.toLinearMap := h ▸ Submodule.mem_top
      simpa using hy
    · rw [Submodule.mem_comap, he.xr]
      exact hN i _ hx
    · simpa using hNS a ha (by simpa using he.mem a b x hx)

private theorem IsFinite.shift {X : BimoduleComplex k n} (h : IsFinite X 0) (m b : ℤ) :
    IsFinite (X.shift m b) b := by
  obtain ⟨hfin, S, hS⟩ := h
  refine ⟨fun a => ?_, S.map (Equiv.addRight m).toEmbedding, fun N hN hNS => hS N hN fun a ha => ?_⟩
  · change Module.Finite k (X.piece (a - m) (b - b))
    rw [sub_self]
    exact hfin _
  · have h := hNS (a + m) (Finset.mem_map_of_mem _ ha)
    change X.piece (a + m - m) (b - b) ≤ N at h
    rwa [add_sub_cancel_right, sub_self] at h

variable [CharZero k] {C : QuantumGroup.CartanDatum (Fin n)}

omit [CharZero k] in
private theorem IsFinite.pairs {X : BimoduleComplex k n} (h : IsFinite X 0) (i : Fin n) :
    IsFinite (CBfun C i X) 0 := by
  obtain ⟨hfin, S, hS⟩ := h
  refine ⟨fun a => ?_, S.image (· - 1) ∪ S.image (· + 1), fun N hN hNS => ?_⟩
  · change Module.Finite k ((X.piece (a + 1) 0).prod (X.piece (a - 1) 0))
    have h1 := hfin (a + 1)
    have h2 := hfin (a - 1)
    rw [Module.Finite.iff_fg] at h1 h2 ⊢
    exact h1.prod h2
  · have h1 : N.comap (CBfun.inl (C := C) (i := i)) = ⊤ := by
      refine hS _ (fun p x hx => ?_) fun a ha x hx => ?_
      · rw [Submodule.mem_comap, CBfun.inl_isRHom.xr]
        exact hN p _ hx
      · exact hNS (a - 1) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha))
          (CBfun.inl_isRHom.mem a 0 x hx)
    have h2 : N.comap (CBfun.inr (C := C) (i := i)) = ⊤ := by
      refine hS _ (fun p x hx => ?_) fun a ha x hx => ?_
      · rw [Submodule.mem_comap, CBfun.inr_isRHom.xr]
        exact hN p _ hx
      · exact hNS (a + 1) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha))
          (CBfun.inr_isRHom.mem a 0 x hx)
    rw [eq_top_iff]
    rintro u -
    rw [show u = CBfun.inl (CBfun.fst u) + CBfun.inr (CBfun.snd u) from
      CBfun.ext (by simp) (by simp)]
    exact N.add_mem (Submodule.eq_top_iff'.1 h1 _) (Submodule.eq_top_iff'.1 h2 _)

private theorem isFinite_cartanBottSamelson (w : List (Fin n)) :
    IsFinite (cartanBottSamelson k (C.rootRealization k) w) 0 := by
  induction w with
  | nil => exact isFinite_regular
  | cons i w ih =>
    exact (ih.pairs i).of_equiv (reflectionTensorEquiv k C i _)
      (reflectionTensorEquiv_isBimodHom k C i _)

/-- The bimodule endomorphisms of a complex that preserve both degrees. -/
private def endomorphisms (M : BimoduleComplex k n) : Subalgebra k (Module.End k M.carrier) where
  carrier := {f | IsBimodHom M M 0 0 f}
  mul_mem' hf hg := hf.comp hg
  add_mem' hf hg := hf.add hg
  algebraMap_mem' c := (IsBimodHom.id M).smul c

private theorem exists_summands {M : BimoduleComplex k n} {r : ℕ} {X : Fin r → BimoduleComplex k n}
    {b : ℤ} (hX : ∀ t, IsFinite (X t) b) {ι : ∀ t, M.carrier →ₗ[k] (X t).carrier}
    {π : ∀ t, (X t).carrier →ₗ[k] M.carrier} (hι : ∀ t, IsBimodHom M (X t) 0 0 (ι t))
    (hπ : ∀ t, IsBimodHom (X t) M 0 0 (π t)) (hM : ∀ a, ∀ x ∈ M.piece a b, ∑ t, π t (ι t x) = x) :
    ∃ (r' : ℕ) (τ : Fin r' → Fin r) (ι' : ∀ j, M.carrier →ₗ[k] (X (τ j)).carrier)
      (π' : ∀ j, (X (τ j)).carrier →ₗ[k] M.carrier), (∀ j, IsBimodHom M (X (τ j)) 0 0 (ι' j)) ∧
        (∀ j, IsBimodHom (X (τ j)) M 0 0 (π' j)) ∧ (∀ i j, i ≠ j → ι' i ∘ₗ π' j = 0) ∧
          (∀ j, IsIdempotentElem (ι' j ∘ₗ π' j)) ∧
            ∀ a, ∀ x ∈ M.piece a b, ∑ j, π' j (ι' j x) = x := by
  choose hfin S hS using hX
  let a (t : Fin r) : endomorphisms M := ⟨π t ∘ₗ ι t, (hπ t).comp (hι t)⟩
  -- the endomorphisms act on finitely many pieces of the term, and faithfully
  let F : Submodule k M.carrier := ⨆ t, ⨆ c : S t, M.piece c b
  have hpiece (t) (c : S t) : M.piece c b ≤ F := le_iSup_of_le t (le_iSup_of_le c le_rfl)
  have hfinM (c : ℤ) : Module.Finite k (M.piece c b) := by
    have (t : Fin r) := hfin t c
    refine Submodule.finiteDimensional_of_le (S₂ := ⨆ t, ((X t).piece c b).map (π t)) fun x hx => ?_
    rw [← hM c x hx]
    exact sum_mem fun t _ => Submodule.mem_iSup_of_mem t
      ⟨ι t x, by simpa using (hι t).mem c b x hx, rfl⟩
  have hF (f : endomorphisms M) : ∀ x ∈ F, f.1 x ∈ F := by
    refine fun x hx => (iSup_le fun t => iSup_le fun c y hy => ?_ : F ≤ F.comap f.1) hx
    exact hpiece t c (by simpa using f.2.mem c b y hy)
  let ρ : endomorphisms M →ₐ[k] Module.End k F := AlgHom.ofLinearMap
    { toFun := fun f => f.1.restrict (hF f)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } rfl fun _ _ => rfl
  have hker (f : endomorphisms M) (h : ∀ t (c : S t), ∀ x ∈ M.piece c b, f.1 x = 0) (t : Fin r) :
      f.1 ∘ₗ π t = 0 := by
    refine LinearMap.ker_eq_top.1 (hS t _ (fun i x hx => ?_) fun c hc x hx => ?_)
    · rw [LinearMap.mem_ker, LinearMap.comp_apply] at hx ⊢
      rw [(hπ t).xr, f.2.xr, hx, map_zero]
    · exact h t ⟨c, hc⟩ _ (by simpa using (hπ t).mem c b x hx)
  have hmul (f : endomorphisms M) (h : ∀ t (c : S t), ∀ x ∈ M.piece c b, f.1 x = 0) :
      f * ∑ t, a t = 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun t _ => Subtype.ext ?_
    change f.1 ∘ₗ π t ∘ₗ ι t = 0
    rw [← LinearMap.comp_assoc, hker f h, LinearMap.zero_comp]
  have hsum (x : M.carrier) : (∑ t, a t).1 x = ∑ t, π t (ι t x) := by
    rw [AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply]
    rfl
  have ha : IsIdempotentElem (∑ t, a t) := by
    have h := hmul (∑ t, a t - 1) fun t c x hx => by
      change (∑ t, a t).1 x - x = 0
      rw [hsum, hM c x hx, sub_self]
    rwa [sub_mul, one_mul, sub_eq_zero] at h
  obtain ⟨κ, _, e, he, hes, hfac⟩ := exists_orthogonalIdempotents ρ a ha fun f hf => hmul f
    fun t c x hx => congrArg Subtype.val (LinearMap.congr_fun hf ⟨x, hpiece t c hx⟩)
  choose τ x y hxy using hfac
  have h (j : κ) : (e j).1 ∘ₗ (x j).1 ∘ₗ (π (τ j) ∘ₗ ι (τ j)) ∘ₗ (y j).1 ∘ₗ (e j).1 = (e j).1 :=
    congrArg Subtype.val (show e j * (x j * (a (τ j) * (y j * e j))) = e j by
      rw [← mul_assoc (a _), ← mul_assoc (x j), ← mul_assoc (x j), ← hxy, he.idem j, he.idem j])
  let φ := (Fintype.equivFin κ).symm
  refine ⟨Fintype.card κ, fun j => τ (φ j), fun j => ι (τ (φ j)) ∘ₗ (y (φ j)).1 ∘ₗ (e (φ j)).1,
    fun j => (e (φ j)).1 ∘ₗ (x (φ j)).1 ∘ₗ π (τ (φ j)), fun j => ?_, fun j => ?_, fun i j hij => ?_,
    fun j => ?_, fun c v hv => ?_⟩
  · exact (hι _).comp ((y _).2.comp (e _).2)
  · exact (e _).2.comp ((x _).2.comp (hπ _))
  · have h : (e (φ i)).1 ∘ₗ (e (φ j)).1 = 0 := congrArg Subtype.val (he.ortho (φ.injective.ne hij))
    change (ι _ ∘ₗ (y _).1) ∘ₗ ((e (φ i)).1 ∘ₗ (e (φ j)).1) ∘ₗ (x _).1 ∘ₗ π _ = 0
    rw [h, LinearMap.zero_comp, LinearMap.comp_zero]
  · have he (v) : (e (φ j)).1 ((e (φ j)).1 v) = (e (φ j)).1 v :=
      LinearMap.congr_fun (congrArg Subtype.val (he.idem (φ j))) v
    refine LinearMap.ext fun v => ?_
    have h := LinearMap.congr_fun (h (φ j)) ((x (φ j)).1 (π _ v))
    simp only [LinearMap.comp_apply] at h
    simp only [Module.End.mul_apply, LinearMap.comp_apply, he, h]
  · refine (φ.sum_comp fun j =>
      (e j).1 ((x j).1 (π (τ j) (ι (τ j) ((y j).1 ((e j).1 v)))))).trans ?_
    refine (Finset.sum_congr rfl fun j _ => LinearMap.congr_fun (h j) v).trans ?_
    rw [← LinearMap.sum_apply, ← AddSubmonoidClass.coe_finsetSum, hes, hsum, hM c v hv]

variable (C) in
/-- The term of homological degree `b` of `M` is a finite direct sum of grading shifts of direct
summands of Bott–Samelson bimodules: the idempotents `ι t ∘ π t` cut out summands of shifted
Bott–Samelson bimodules, and the maps `ι t` and `π t` make the term their direct sum. -/
def IsSumOfSummands (M : BimoduleComplex k n) (b : ℤ) : Prop :=
  ∃ (r : ℕ) (w : Fin r → List (Fin n)) (m : Fin r → ℤ),
    let X (t : Fin r) := (cartanBottSamelson k (C.rootRealization k) (w t)).shift (m t) b
    ∃ (ι : ∀ t, M.carrier →ₗ[k] (X t).carrier) (π : ∀ t, (X t).carrier →ₗ[k] M.carrier),
      (∀ t, M.IsHom (X t) 0 (ι t)) ∧ (∀ t, (X t).IsHom M 0 (π t)) ∧
        (∀ s t, s ≠ t → ι s ∘ₗ π t = 0) ∧ (∀ t, IsIdempotentElem (ι t ∘ₗ π t)) ∧
          ∀ a, ∀ x ∈ M.piece a b, ∑ t, π t (ι t x) = x

/-- **Complexes of Soergel bimodules by sums of summands.**  A bounded complex whose terms are
direct summands of finite direct sums of shifts of Bott–Samelson bimodules has terms that are finite
direct sums of shifts of direct summands of single Bott–Samelson bimodules, and conversely. -/
theorem isSoergelComplex_iff {M : BimoduleComplex k n} :
    IsSoergelComplex k (C.rootRealization k) M ↔
      (∃ N : ℕ, ∀ a b : ℤ, (N : ℤ) < |b| → M.piece a b = ⊥) ∧ ∀ b, IsSumOfSummands C M b := by
  refine and_congr_right fun _ => forall_congr' fun b => ⟨?_, ?_⟩
  · rintro ⟨r, w, m, ι, π, hι, hπ, hM⟩
    obtain ⟨r', τ, ι', π', hι', hπ', h⟩ := exists_summands
      (fun t => (isFinite_cartanBottSamelson (C := C) (w t)).shift (m t) b)
      (fun t => (isBimodHom_zero_iff_isHom 0 _).2 (hι t))
      (fun t => (isBimodHom_zero_iff_isHom 0 _).2 (hπ t)) hM
    exact ⟨r', w ∘ τ, m ∘ τ, ι', π', fun j => (isBimodHom_zero_iff_isHom 0 _).1 (hι' j),
      fun j => (isBimodHom_zero_iff_isHom 0 _).1 (hπ' j), h⟩
  · rintro ⟨r, w, m, ι, π, hι, hπ, -, -, hM⟩
    exact ⟨r, w, m, ι, π, hι, hπ, hM⟩

end Checks.SoergelSummands
