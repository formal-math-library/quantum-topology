import Canon.Lemmas.CobordismLow.HandleMoves
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Noetherian.Orzech

/-!
# Injectivity by counting classes of parameters

Suppose that parameters of connected surfaces are evaluated, that every value met geometrically is
reached, and that geometric cells have coordinates, all classes of parameters occurring, which are
invariant up to moves. Then evaluation separates the classes. When there are finitely many classes
this is a count. In genus zero, and for a handle without legs of nonzero degree, it also needs
that the coordinates change affinely with the parameters.

## Main results

* `CobordismLow.HandleMoves.equiv_of_eval_eq`: evaluation separates the classes.
-/

namespace CobordismLow.HandleMoves

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ι → ℤ} {V R : Type*}

omit [Fintype ι] in
/-- With finitely many classes, an evaluation that reaches every geometric value separates them. -/
private theorem equiv_of_finite {g : ℕ} {E : Params ι → V} {cls : R → V} {crd : R → Params ι}
    {α : Type*} [Finite α] (inv : Params ι → α)
    (hclass : ∀ x y : Params ι, x.handles.length = g → y.handles.length = g →
      (Equiv q x y ↔ inv x = inv y))
    (hE : ∀ x y, Equiv q x y → E x = E y) (hlen : ∀ T, (crd T).handles.length = g)
    (hinv : ∀ T T', cls T = cls T' → Equiv q (crd T) (crd T'))
    (hreach : ∀ x : Params ι, x.handles.length = g → ∃ T, Equiv q (crd T) x)
    (hsurj : ∀ T, ∃ x : Params ι, x.handles.length = g ∧ E x = cls T)
    {x y : Params ι} (hx : x.handles.length = g) (hy : y.handles.length = g) (h : E x = E y) :
    Equiv q x y := by
  classical
  let C := {c : α // ∃ z : Params ι, z.handles.length = g ∧ inv z = c}
  have hC : ∀ c : C, ∃ (T : R) (z : Params ι), z.handles.length = g ∧ E z = cls T ∧
      inv (crd T) = c.1 := by
    rintro ⟨c, z, hz, rfl⟩
    obtain ⟨T, hT⟩ := hreach z hz
    obtain ⟨w, hw, e⟩ := hsurj T
    exact ⟨T, w, hw, e, (hclass _ _ (hlen T) hz).1 hT⟩
  choose T z hz hzT hTc using hC
  let f : C → C := fun c => ⟨inv (z c), z c, hz c, rfl⟩
  have hf : Function.Injective f := by
    intro c d e
    have h₁ := hE _ _ ((hclass _ _ (hz c) (hz d)).2 (congrArg Subtype.val e))
    rw [hzT, hzT] at h₁
    apply Subtype.ext
    rw [← hTc c, ← hTc d]
    exact (hclass _ _ (hlen _) (hlen _)).1 (hinv _ _ h₁)
  have key : ∀ w : Params ι, w.handles.length = g → ∃ c, E w = cls (T c) ∧ inv w = inv (z c) := by
    intro w hw
    obtain ⟨c, hc⟩ := (Finite.injective_iff_surjective.1 hf) ⟨inv w, w, hw, rfl⟩
    have e : inv (z c) = inv w := congrArg Subtype.val hc
    exact ⟨c, (hE _ _ ((hclass _ _ hw (hz c)).2 e.symm)).trans (hzT c), e.symm⟩
  obtain ⟨c, hcx, ex⟩ := key x hx
  obtain ⟨d, hdy, ey⟩ := key y hy
  obtain rfl : c = d := by
    apply Subtype.ext
    rw [← hTc c, ← hTc d]
    exact (hclass _ _ (hlen _) (hlen _)).1 (hinv _ _ (by rw [← hcx, ← hdy, h]))
  exact (hclass _ _ hx hy).2 (ex.trans ey.symm)

/-- In genus zero, an affine map of the lattice classes onto themselves is injective. -/
private theorem equiv_of_genus_zero {E : Params ι → V} {cls : R → V} {crd : R → Params ι}
    (hE : ∀ x y, Equiv q x y → E x = E y) (hlen : ∀ T, (crd T).handles.length = 0)
    (hinv : ∀ T T', cls T = cls T' → Equiv q (crd T) (crd T'))
    (hreach : ∀ x : Params ι, x.handles.length = 0 → ∃ T, Equiv q (crd T) x)
    (hsurj : ∀ T, ∃ x : Params ι, x.handles.length = 0 ∧ E x = cls T)
    (hleg : ∀ i, ∃ δ : ι → ℤ, ∀ (x : Params ι) (T : R) (m : ℤ), x.handles.length = 0 →
      E x = cls T → ∃ T', E ⟨x.handles, x.shift + Pi.single i m⟩ = cls T' ∧
        Equiv q (crd T') ⟨(crd T).handles, (crd T).shift + m • δ⟩)
    {x y : Params ι} (hx : x.handles.length = 0) (hy : y.handles.length = 0) (h : E x = E y) :
    Equiv q x y := by
  classical
  let L : Submodule ℤ (ι → ℤ) := AddSubgroup.toIntSubmodule (zeroLattice q)
  have hmk : ∀ s t : ι → ℤ, Equiv q ⟨[], s⟩ ⟨[], t⟩ ↔
      Submodule.Quotient.mk (p := L) s = Submodule.Quotient.mk t := fun s t => by
    rw [equiv_genus_zero_iff, Submodule.Quotient.eq]
    refine (neg_mem_iff (H := zeroLattice q)).symm.trans ?_
    rw [neg_sub]
    rfl
  have hnil : ∀ T, crd T = ⟨[], (crd T).shift⟩ := fun T =>
    Params.ext (List.length_eq_zero_iff.1 (hlen T)) rfl
  choose δ hδ using hleg
  let ψ : (ι → ℤ) →ₗ[ℤ] ((ι → ℤ) ⧸ L) :=
    Fintype.linearCombination ℤ fun i => Submodule.Quotient.mk (p := L) (δ i)
  have hψ : ∀ (v : ι → ℤ) (i : ι) (m : ℤ),
      ψ (v + Pi.single i m) = ψ v + m • Submodule.Quotient.mk (p := L) (δ i) := by
    intro v i m
    rw [map_add]
    congr 1
    simp [ψ, Fintype.linearCombination_apply, Pi.single_apply]
  obtain ⟨T₀, -⟩ := hreach ⟨[], 0⟩ rfl
  obtain ⟨⟨l₀, t₀⟩, hl₀, h₀⟩ := hsurj T₀
  obtain rfl := List.length_eq_zero_iff.1 hl₀
  have coords : ∀ v : ι → ℤ, ∃ T, E ⟨[], t₀ + v⟩ = cls T ∧
      Submodule.Quotient.mk (p := L) (crd T).shift =
        Submodule.Quotient.mk (p := L) (crd T₀).shift + ψ v := by
    suffices ∀ (s : Finset ι) (v : ι → ℤ), (∀ i ∉ s, v i = 0) → ∃ T, E ⟨[], t₀ + v⟩ = cls T ∧
        Submodule.Quotient.mk (p := L) (crd T).shift =
          Submodule.Quotient.mk (p := L) (crd T₀).shift + ψ v from
      fun v => this Finset.univ v (by simp)
    intro s
    induction s using Finset.induction with
    | empty =>
      intro v hv
      obtain rfl : v = 0 := funext fun i => hv i (Finset.notMem_empty i)
      exact ⟨T₀, by rw [add_zero]; exact h₀, by simp⟩
    | insert i s hi ih =>
      intro v hv
      obtain ⟨T, e, hc⟩ := ih (v + Pi.single i (-v i)) fun j hj => by
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji, hv j (by simp [hji, hj])]
      obtain ⟨T', e', hc'⟩ := hδ i ⟨[], t₀ + (v + Pi.single i (-v i))⟩ T (v i) rfl e
      have hv' : v + Pi.single i (-v i) + Pi.single i (v i) = v := by
        rw [add_assoc, ← Pi.single_add, neg_add_cancel, Pi.single_zero, add_zero]
      refine ⟨T', by rw [← e', add_assoc, hv'], ?_⟩
      rw [hnil T', hnil T] at hc'
      rw [(hmk _ _).1 hc', Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul, hc, add_assoc,
        ← hψ, hv']
  choose T hT hTc using coords
  have hker : L ≤ LinearMap.ker ψ := by
    intro v hv
    have e : E ⟨[], t₀ + v⟩ = E ⟨[], t₀ + 0⟩ := hE _ _ ((hmk _ _).2 (by
      rw [add_zero, Submodule.Quotient.eq, add_sub_cancel_left]; exact hv))
    rw [hT, hT] at e
    have e' := hinv _ _ e
    rw [hnil, hnil (T 0), hmk, hTc, hTc, map_zero, add_right_inj] at e'
    exact e'
  have hs : Function.Surjective (L.liftQ ψ hker) := by
    intro z
    obtain ⟨u, hu⟩ := Submodule.Quotient.mk_surjective L
      (Submodule.Quotient.mk (p := L) (crd T₀).shift + z)
    obtain ⟨T', hT'⟩ := hreach ⟨[], u⟩ rfl
    obtain ⟨⟨l, w⟩, hl, hw⟩ := hsurj T'
    obtain rfl := List.length_eq_zero_iff.1 hl
    refine ⟨Submodule.Quotient.mk (w - t₀), ?_⟩
    have e := hT (w - t₀)
    rw [add_sub_cancel, hw] at e
    have e' := hinv _ _ e
    rw [hnil] at hT'
    rw [hnil, hnil (T (w - t₀)), hmk, hTc, (hmk _ _).1 hT', hu, add_right_inj] at e'
    rw [Submodule.liftQ_apply, ← e']
  have hi := IsNoetherian.injective_of_surjective_endomorphism (L.liftQ ψ hker) hs
  obtain ⟨l, s⟩ := x
  obtain ⟨l', t⟩ := y
  obtain rfl := List.length_eq_zero_iff.1 hx
  obtain rfl := List.length_eq_zero_iff.1 hy
  rw [show s = t₀ + (s - t₀) by abel, show t = t₀ + (t - t₀) by abel, hT, hT] at h
  have e' := hinv _ _ h
  rw [hnil, hnil (T (t - t₀)), hmk, hTc, hTc, add_right_inj] at e'
  rw [hmk, Submodule.Quotient.eq]
  have e := (Submodule.Quotient.eq L).1 (@hi (Submodule.Quotient.mk (s - t₀))
    (Submodule.Quotient.mk (t - t₀)) (by simpa using e'))
  rwa [sub_sub_sub_cancel_right] at e

/-- Without legs of nonzero degree, a handle is classified by the absolute value of its turn. -/
private theorem equiv_of_mid {E : Params ι → V} {cls : R → V} {crd : R → Params ι}
    (hq₀ : ∀ i, q i = 0) (hE : ∀ x y, Equiv q x y → E x = E y)
    (hinv : ∀ T T', cls T = cls T' → Equiv q (crd T) (crd T'))
    (hreach : ∀ x : Params ι, x.handles.length = 1 → ∃ T, Equiv q (crd T) x)
    (hsurj : ∀ T, ∃ x : Params ι, x.handles.length = 1 ∧ E x = cls T)
    (hmid : ∃ (a b c e : ℤ) (t s : ι → ℤ), ∀ d : ℤ, ∃ T, E ⟨[(0, d)], 0⟩ = cls T ∧
      Equiv q (crd T) ⟨[(a + d * c, b + d * e)], t + d • s⟩)
    {x y : Params ι} (hx : x.handles.length = 1) (hy : y.handles.length = 1) (h : E x = E y) :
    Equiv q x y := by
  classical
  have hdiv : ∀ (a b : ℤ) (t : ι → ℤ), divisor q ⟨[(a, b)], t⟩ = Int.gcd a b := fun a b t => by
    simp [divisor, Finset.gcd_eq_zero_iff.2 fun i _ => hq₀ i]
  have hnorm : ∀ z : Params ι, z.handles.length = 1 →
      ∃ d : ℕ, Equiv q z ⟨[(0, (d : ℤ))], 0⟩ := by
    rintro ⟨l, t⟩ hz
    obtain ⟨l', hlen', he⟩ := exists_equiv_shift_zero (q := q) (l := l)
      (by rintro rfl; simp at hz) t
    obtain ⟨⟨a, b⟩, rfl⟩ := List.length_eq_one_iff.1 (hlen'.trans hz)
    refine ⟨Int.gcd a b, he.trans _ _ _ ((equiv_gcd a b [] 0).trans _ _ _ ?_)⟩
    have h₁ := equiv_turn_symm (q := q) (Int.gcd a b : ℤ) 0 [] 0
    rwa [neg_zero] at h₁
  obtain ⟨a, b, c, e, t, s, hd⟩ := hmid
  choose T hT hTc using hd
  let n : ℤ → ℕ := fun d => Int.gcd (a + d * c) (b + d * e)
  have hn : ∀ d, divisor q (crd (T d)) = n d := fun d => (hTc d).divisor_eq.trans (hdiv _ _ _)
  have heven : ∀ d, n (-d) = n d := fun d => by
    have e₁ : E ⟨[(0, -d)], 0⟩ = E ⟨[(0, d)], 0⟩ := hE _ _ (by
      have h₁ := equiv_neg (q := q) 0 d [] 0
      rw [neg_zero] at h₁
      exact h₁.symm)
    rw [hT, hT] at e₁
    rw [← hn, ← hn]
    exact (hinv _ _ e₁).divisor_eq
  have honto : ∀ k : ℕ, ∃ d, n d = k := fun k => by
    obtain ⟨T', hT'⟩ := hreach ⟨[((k : ℤ), 0)], 0⟩ rfl
    obtain ⟨z, hz, hzT⟩ := hsurj T'
    obtain ⟨d, hzd⟩ := hnorm z hz
    refine ⟨d, ?_⟩
    have e₁ : cls (T d) = cls T' := by rw [← hT, ← hE _ _ hzd, hzT]
    rw [← hn, (hinv _ _ e₁).divisor_eq, hT'.divisor_eq, hdiv]
    simp
  obtain ⟨d₀, h₀⟩ := honto 0
  obtain ⟨ha, hb⟩ := Int.gcd_eq_zero_iff.1 h₀
  have hlin : ∀ d, n d = (d - d₀).natAbs * Int.gcd c e := fun d => by
    simp only [n]
    rw [show a + d * c = (d - d₀) * c by linear_combination ha,
      show b + d * e = (d - d₀) * e by linear_combination hb, Int.gcd_mul_left]
  obtain ⟨d₁, h₁⟩ := honto 1
  rw [hlin] at h₁
  have hk : Int.gcd c e = 1 := Nat.eq_one_of_mul_eq_one_left h₁
  have hd₀ : d₀ = 0 := by
    have := heven 1
    rw [hlin, hlin, hk] at this
    omega
  obtain ⟨u, hu⟩ := hnorm x hx
  obtain ⟨v, hv⟩ := hnorm y hy
  have huv : u = v := by
    have e₁ : cls (T u) = cls (T v) := by rw [← hT, ← hT, ← hE _ _ hu, ← hE _ _ hv, h]
    have := (hinv _ _ e₁).divisor_eq
    rw [hn, hn, hlin, hlin, hk, hd₀] at this
    simpa using this
  subst huv
  exact hu.trans _ _ _ hv.symm

/-- An evaluation of parameters of genus `g`, constant on classes, separates the classes as soon
as there are coordinates on the geometric cells, reaching every class and invariant up to moves,
every value of a geometric cell is reached, rotating a leg changes the coordinates linearly (used
in genus zero) and so does turning a single handle (used when all degrees vanish). -/
theorem equiv_of_eval_eq (g : ℕ) (hq : ∑ i, q i + 2 * (g : ℤ) = 2) (E : Params ι → V) (cls : R → V)
    (crd : R → Params ι) (hE : ∀ x y, Equiv q x y → E x = E y)
    (hlen : ∀ T, (crd T).handles.length = g)
    (hinv : ∀ T T', cls T = cls T' → Equiv q (crd T) (crd T'))
    (hreach : ∀ x : Params ι, x.handles.length = g → ∃ T, Equiv q (crd T) x)
    (hsurj : ∀ T, ∃ x : Params ι, x.handles.length = g ∧ E x = cls T)
    (hleg : g = 0 → ∀ i, ∃ δ : ι → ℤ, ∀ (x : Params ι) (T : R) (m : ℤ), x.handles.length = 0 →
      E x = cls T → ∃ T', E ⟨x.handles, x.shift + Pi.single i m⟩ = cls T' ∧
        Equiv q (crd T') ⟨(crd T).handles, (crd T).shift + m • δ⟩)
    (hmid : g = 1 → (∀ i, q i = 0) → ∃ (a b c e : ℤ) (t s : ι → ℤ), ∀ d : ℤ, ∃ T,
      E ⟨[(0, d)], 0⟩ = cls T ∧ Equiv q (crd T) ⟨[(a + d * c, b + d * e)], t + d • s⟩)
    {x y : Params ι} (hx : x.handles.length = g) (hy : y.handles.length = g) (h : E x = E y) :
    Equiv q x y := by
  have hq' : Even (∑ i, q i) := ⟨1 - g, by omega⟩
  rcases g with _ | _ | g
  · exact equiv_of_genus_zero hE hlen hinv hreach hsurj (hleg rfl) hx hy h
  · by_cases hq₀ : ∀ i, q i = 0
    · exact equiv_of_mid hq₀ hE hinv hreach hsurj (hmid rfl hq₀) hx hy h
    · push Not at hq₀
      obtain ⟨i, hi⟩ := hq₀
      have hG : Finset.univ.gcd q ≠ 0 := fun e =>
        hi (Finset.gcd_eq_zero_iff.1 e i (Finset.mem_univ i))
      have hbound : ∀ z : Params ι, divisor q z < (Finset.univ.gcd q).natAbs + 1 := by
        intro z
        unfold divisor
        split
        · exact Nat.lt_succ_of_le (Nat.le_of_dvd (Int.natAbs_pos.2 hG) (Nat.gcd_dvd_right _ _))
        · exact Nat.succ_pos _
      refine equiv_of_finite
        (fun z => ((⟨divisor q z, hbound z⟩ : Fin ((Finset.univ.gcd q).natAbs + 1)), arf q z))
        (fun a b ha hb => ?_) hE hlen hinv hreach hsurj hx hy h
      simpa [Prod.ext_iff, Fin.ext_iff] using equiv_genus_one_iff hq' ha hb
  · exact equiv_of_finite (arf q)
      (fun a b ha hb => equiv_genus_ge_two_iff hq' (by omega) (ha.trans hb.symm))
      hE hlen hinv hreach hsurj hx hy h

end CobordismLow.HandleMoves
