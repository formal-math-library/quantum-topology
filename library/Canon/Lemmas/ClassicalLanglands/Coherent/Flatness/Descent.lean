/-
Descent of flatness to a finitely generated subalgebra.
-/
import Canon.Lemmas.ClassicalLanglands.Coherent.Flatness.Presentation
import Mathlib.Algebra.Module.Submodule.RestrictScalars
import Mathlib.Order.WellFounded
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Descent of flatness along the finitely generated subalgebras

Let `A₀` be Noetherian, `A` an `A₀`-algebra and `K` a submodule of `(A₀[X₁, …, Xₙ])ᵐ` whose base
change to `A` has a flat quotient. Then the base change to a large enough finitely generated
subalgebra has a flat quotient. The proof is by Noetherian induction on an ideal `I` of `A₀`, for
the statement that flatness holds near the closed set of `I`: for a prime `I` one inverts the
element given by generic freeness, uses the local criterion for the finitely many relations that
die in `A`, and Krull's intersection theorem.

## Main results

* `ClassicalLanglands.Flatness.exists_fg_forall_flat_quotient`: the descent, for a presentation.
-/

namespace ClassicalLanglands.Flatness

open MvPolynomial Submodule

universe u v w

variable {A₀ : Type u} [CommRing A₀] {n m : ℕ} {A : Type v} [CommRing A] [Algebra A₀ A]

/-- The map between the vectors of polynomials over a subalgebra and over the algebra. -/
noncomputable def inclVec (B : Subalgebra A₀ A) :
    (Fin m → MvPolynomial (Fin n) B) →ₗ[A₀] (Fin m → MvPolynomial (Fin n) A) :=
  (MvPolynomial.mapAlgHom B.val).toLinearMap.compLeft (Fin m)

/-- The inclusion of the vectors of polynomials is injective. -/
theorem inclVec_injective (B : Subalgebra A₀ A) :
    Function.Injective (inclVec (n := n) (m := m) B) :=
  fun _ _ h => funext fun i =>
    MvPolynomial.map_injective (B.val : B →+* A) Subtype.val_injective (congrFun h i)

/-- The inclusion is compatible with the extension of scalars. -/
theorem inclVec_extendVec (B : Subalgebra A₀ A) (f : Fin m → MvPolynomial (Fin n) A₀) :
    inclVec B (extendVec B f) = extendVec A f := by
  funext i
  show MvPolynomial.map (B.val : B →+* A) (MvPolynomial.map (algebraMap A₀ B) (f i)) = _
  rw [MvPolynomial.map_map]
  rfl

/-- The inclusion is semilinear over the subalgebra. -/
theorem inclVec_smul (B : Subalgebra A₀ A) (b : B) (f : Fin m → MvPolynomial (Fin n) B) :
    inclVec B (b • f) = (b : A) • inclVec B f := by
  funext i
  show MvPolynomial.map (B.val : B →+* A) (b • f i) = (b : A) • MvPolynomial.map _ (f i)
  rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C, MvPolynomial.smul_eq_C_mul]
  rfl

/-- What lies in `I` times the extension of `K` over `A` comes from every large finitely
generated subalgebra. -/
theorem exists_fg_forall_mem_smul (I : Ideal A₀)
    (K : Submodule (MvPolynomial (Fin n) A₀) (Fin m → MvPolynomial (Fin n) A₀))
    {z : Fin m → MvPolynomial (Fin n) A}
    (hz : z ∈ I.map (algebraMap A₀ A) • (extendSub A K).restrictScalars A) :
    ∃ B₀ : Subalgebra A₀ A, B₀.FG ∧ ∀ B : Subalgebra A₀ A, B.FG → B₀ ≤ B →
      ∃ w ∈ I.map (algebraMap A₀ B) • (extendSub B K).restrictScalars B, inclVec B w = z := by
  classical
  have hr : ∀ r ∈ I.map (algebraMap A₀ A), ∃ B₀ : Subalgebra A₀ A, B₀.FG ∧
      ∀ B : Subalgebra A₀ A, B₀ ≤ B → ∃ r' ∈ I.map (algebraMap A₀ B), (r' : A) = r := by
    intro r hr
    rw [Ideal.map] at hr
    refine span_induction (fun x hx => ?_) ⟨⊥, Subalgebra.fg_bot, fun B _ => ⟨0, zero_mem _, rfl⟩⟩
      (fun x y _ _ hx hy => ?_) (fun a x _ hx => ?_) hr
    · obtain ⟨i, hi, rfl⟩ := hx
      exact ⟨⊥, Subalgebra.fg_bot, fun B _ => ⟨_, Ideal.mem_map_of_mem _ hi, rfl⟩⟩
    · obtain ⟨B₁, h₁, k₁⟩ := hx
      obtain ⟨B₂, h₂, k₂⟩ := hy
      refine ⟨B₁ ⊔ B₂, h₁.sup h₂, fun B hB => ?_⟩
      obtain ⟨x', hx', rfl⟩ := k₁ B (le_sup_left.trans hB)
      obtain ⟨y', hy', rfl⟩ := k₂ B (le_sup_right.trans hB)
      exact ⟨_, add_mem hx' hy', rfl⟩
    · obtain ⟨B₁, h₁, k₁⟩ := hx
      refine ⟨B₁ ⊔ Algebra.adjoin A₀ {a}, h₁.sup ⟨{a}, by simp⟩, fun B hB => ?_⟩
      obtain ⟨x', hx', rfl⟩ := k₁ B (le_sup_left.trans hB)
      exact ⟨⟨a, le_sup_right.trans hB (Algebra.self_mem_adjoin_singleton A₀ a)⟩ * x',
        Ideal.mul_mem_left _ _ hx', rfl⟩
  refine Submodule.smul_induction_on hz (fun r hr' y hy => ?_) (fun x y hx hy => ?_)
  · obtain ⟨B₁, h₁, k₁⟩ := hr r hr'
    obtain ⟨t, b, k, hk, rfl⟩ := exists_sum_of_mem_extendSub A hy
    refine ⟨B₁ ⊔ Algebra.adjoin A₀ (Set.range b),
      h₁.sup ⟨Finset.univ.image b, by simp⟩, fun B _ hB => ?_⟩
    obtain ⟨r', hr'', rfl⟩ := k₁ B (le_sup_left.trans hB)
    let b' : Fin t → B := fun j =>
      ⟨b j, le_sup_right.trans hB (Algebra.subset_adjoin ⟨j, rfl⟩)⟩
    refine ⟨r' • ∑ j, b' j • extendVec B (k j), smul_mem_smul hr''
      (sum_mem fun j _ => smul_mem _ _ (subset_span ⟨k j, hk j, rfl⟩ : _ ∈ extendSub B K)), ?_⟩
    simp only [inclVec_smul, map_sum, inclVec_extendVec, b']
  · obtain ⟨B₁, h₁, k₁⟩ := hx
    obtain ⟨B₂, h₂, k₂⟩ := hy
    refine ⟨B₁ ⊔ B₂, h₁.sup h₂, fun B hB hle => ?_⟩
    obtain ⟨x', hx', rfl⟩ := k₁ B hB (le_sup_left.trans hle)
    obtain ⟨y', hy', rfl⟩ := k₂ B hB (le_sup_right.trans hle)
    exact ⟨_, add_mem hx' hy', map_add _ _ _⟩

/-- The multiples by an ideal of the coefficients form a submodule over the polynomials. -/
theorem polynomial_smul_mem {B : Type w} [CommRing B] (J : Ideal B)
    (M : Submodule (MvPolynomial (Fin n) B) (Fin m → MvPolynomial (Fin n) B))
    (p : MvPolynomial (Fin n) B) {y : Fin m → MvPolynomial (Fin n) B}
    (hy : y ∈ J • M.restrictScalars B) : p • y ∈ J • M.restrictScalars B := by
  refine Submodule.smul_induction_on hy (fun r hr z hz => ?_) (fun a b ha hb => ?_)
  · rw [smul_comm]
    exact smul_mem_smul hr (M.smul_mem p hz)
  · rw [smul_add]
    exact add_mem ha hb

/-- The polynomials whose multiple of `x` lies in `J` times a submodule. -/
noncomputable def stabiliser {B : Type w} [CommRing B] (J : Ideal B)
    (M : Submodule (MvPolynomial (Fin n) B) (Fin m → MvPolynomial (Fin n) B))
    (x : Fin m → MvPolynomial (Fin n) B) : Ideal (MvPolynomial (Fin n) B) where
  carrier := {p | p • x ∈ J • M.restrictScalars B}
  add_mem' {p q} hp hq := by
    show (p + q) • x ∈ J • M.restrictScalars B
    rw [add_smul]
    exact add_mem hp hq
  zero_mem' := by simp
  smul_mem' p q hq := by
    show (p * q) • x ∈ J • M.restrictScalars B
    rw [mul_smul]
    exact polynomial_smul_mem J M p hq

/-- Krull's intersection theorem, in the form used for descent. -/
theorem exists_mem_stabiliser_sup_eq_top {B : Type w} [CommRing B] [IsNoetherianRing B]
    (J I : Ideal B)
    (M : Submodule (MvPolynomial (Fin n) B) (Fin m → MvPolynomial (Fin n) B))
    (x : Fin m → MvPolynomial (Fin n) B)
    (h : ∀ k : ℕ, x ∈ (J ⊔ I ^ k) • M.restrictScalars B) :
    stabiliser J M x ⊔ I.map C = ⊤ := by
  let S : Submodule (MvPolynomial (Fin n) B) (Fin m → MvPolynomial (Fin n) B) :=
    { toAddSubmonoid := (J • M.restrictScalars B).toAddSubmonoid
      smul_mem' := fun p y hy => polynomial_smul_mem J M p hy }
  have hmem : S.mkQ x ∈ (⨅ k : ℕ, (I.map (C : B →+* MvPolynomial (Fin n) B)) ^ k • ⊤ :
      Submodule (MvPolynomial (Fin n) B) ((Fin m → MvPolynomial (Fin n) B) ⧸ S)) := by
    refine Submodule.mem_iInf _ |>.2 fun k => ?_
    obtain ⟨a, ha, b, hb, hab⟩ := mem_sup.1 (sup_smul J (I ^ k) (M.restrictScalars B) ▸ h k)
    rw [← hab, map_add, mkQ_apply, mkQ_apply, (Submodule.Quotient.mk_eq_zero S).2 ha, zero_add,
      ← Ideal.map_pow, ← mkQ_apply]
    refine Submodule.smul_induction_on hb (fun r hr z _ => ?_) (fun y z hy hz => ?_)
    · rw [← algebraMap_smul (MvPolynomial (Fin n) B) r z, map_smul]
      exact smul_mem_smul (Ideal.mem_map_of_mem _ hr) mem_top
    · rw [map_add]
      exact add_mem hy hz
  obtain ⟨⟨r, hr⟩, hrx⟩ :=
    (Ideal.mem_iInf_smul_pow_eq_bot_iff (I.map (C : B →+* MvPolynomial (Fin n) B)) _).1 hmem
  rw [Ideal.eq_top_iff_one, show (1 : MvPolynomial (Fin n) B) = (1 - r) + r by ring]
  refine add_mem (mem_sup_left ?_) (mem_sup_right hr)
  show (1 - r) • x ∈ S
  rw [← Submodule.Quotient.mk_eq_zero S, ← mkQ_apply, map_smul, sub_smul, one_smul, hrx, sub_self]

/-- The relations in `I F₀` are finitely generated, so over a large subalgebra they lie in `I`
times the extension of `K`, as they do over `A` by flatness. -/
theorem exists_fg_forall_extendVec_mem [IsNoetherianRing A₀]
    (K : Submodule (MvPolynomial (Fin n) A₀) (Fin m → MvPolynomial (Fin n) A₀))
    (hflat : Module.Flat A ((Fin m → MvPolynomial (Fin n) A) ⧸
      (extendSub A K).restrictScalars A)) (I : Ideal A₀) :
    ∃ B₀ : Subalgebra A₀ A, B₀.FG ∧ ∀ B : Subalgebra A₀ A, B.FG → B₀ ≤ B →
      ∀ k ∈ K, k ∈ I • (⊤ : Submodule A₀ (Fin m → MvPolynomial (Fin n) A₀)) →
        extendVec B k ∈ I.map (algebraMap A₀ B) • (extendSub B K).restrictScalars B := by
  classical
  let L : Submodule (MvPolynomial (Fin n) A₀) (Fin m → MvPolynomial (Fin n) A₀) :=
    { carrier := {f | f ∈ K ∧ extendVec (A₀ ⧸ I) f = 0}
      add_mem' := fun ha hb => ⟨add_mem ha.1 hb.1, by rw [map_add, ha.2, hb.2, add_zero]⟩
      zero_mem' := ⟨K.zero_mem, map_zero _⟩
      smul_mem' := fun p f hf => ⟨K.smul_mem p hf.1, by rw [extendVec_smul, hf.2, smul_zero]⟩ }
  obtain ⟨G, hG⟩ := (IsNoetherian.noetherian L)
  have hGA : ∀ f : G, extendVec A (f : Fin m → MvPolynomial (Fin n) A₀) ∈
      I.map (algebraMap A₀ A) • (extendSub A K).restrictScalars A := fun f => by
    have hfL : (f : Fin m → MvPolynomial (Fin n) A₀) ∈ L := hG ▸ subset_span f.2
    exact mem_smul_of_flat_quotient (subset_span ⟨_, hfL.1, rfl⟩ : _ ∈ extendSub A K)
      (extendVec_mem_smul_top A ((extendVec_quotient_eq_zero_iff _).1 hfL.2))
  choose Bg hBg kBg using fun f : G => exists_fg_forall_mem_smul I K (hGA f)
  have hfg : ∀ S : Finset G, (S.sup Bg).FG := by
    intro S
    induction S using Finset.induction with
    | empty => rw [Finset.sup_empty]; exact Subalgebra.fg_bot
    | insert a S _ hS => rw [Finset.sup_insert]; exact (hBg a).sup hS
  refine ⟨Finset.univ.sup Bg, hfg _, fun B hB hle k hk hkI => ?_⟩
  have hkL : k ∈ span (MvPolynomial (Fin n) A₀) (G : Set _) := by
    rw [hG]
    exact ⟨hk, (extendVec_quotient_eq_zero_iff k).2 hkI⟩
  refine span_induction (fun f hf => ?_) (by simp) (fun a b _ _ ha hb => ?_)
    (fun p a _ ha => ?_) hkL
  · obtain ⟨w, hw, hwf⟩ := kBg ⟨f, hf⟩ B hB ((Finset.le_sup (Finset.mem_univ _)).trans hle)
    rw [← inclVec_extendVec B] at hwf
    exact inclVec_injective B hwf ▸ hw
  · rw [map_add]; exact add_mem ha hb
  · rw [extendVec_smul]; exact polynomial_smul_mem _ _ _ ha

/-- **The step at a prime.** If the criterion holds near `I + (g)`, it holds up to powers of `g`
for the ideals containing a power of `I`, and hence near `I`. -/
theorem stabiliser_sup_eq_top_of_prime {B : Type w} [CommRing B] [IsNoetherianRing B]
    (M : Submodule (MvPolynomial (Fin n) B) (Fin m → MvPolynomial (Fin n) B)) (I : Ideal B)
    (g : B) (hpow : ∀ (k : ℕ) (J : Ideal B), I ^ k ≤ J → ∀ x ∈ M.restrictScalars B,
      x ∈ J • (⊤ : Submodule B (Fin m → MvPolynomial (Fin n) B)) →
        ∃ N : ℕ, g ^ N • x ∈ J • M.restrictScalars B)
    (J : Ideal B) (x : Fin m → MvPolynomial (Fin n) B) (hx : x ∈ M.restrictScalars B)
    (hxJ : x ∈ J • (⊤ : Submodule B (Fin m → MvPolynomial (Fin n) B)))
    (e₁ : (stabiliser J M x ⊔ I.map C) ⊔ Ideal.span {C g} = ⊤) :
    stabiliser J M x ⊔ I.map C = ⊤ := by
  refine exists_mem_stabiliser_sup_eq_top J I M x fun k => ?_
  obtain ⟨N, hN⟩ := hpow k (J ⊔ I ^ k) le_sup_right x hx (smul_mono_left le_sup_left hxJ)
  set J' := J ⊔ I ^ k
  have hgmem : C g ^ N ∈ stabiliser J' M x := by
    show _ • x ∈ J' • M.restrictScalars B
    rw [← map_pow, ← MvPolynomial.algebraMap_eq, algebraMap_smul]
    exact hN
  have hle' : stabiliser J M x ≤ stabiliser J' M x :=
    fun p hp => smul_mono_left le_sup_left hp
  have e₂ : stabiliser J' M x ⊔ I.map C = ⊤ := by
    rw [← top_le_iff, ← Ideal.sup_pow_eq_top (n := N) e₁, Ideal.span_singleton_pow]
    exact sup_le (sup_le_sup_right hle' _)
      ((Ideal.span_singleton_le_iff_mem _).2 (mem_sup_left hgmem))
  have e₃ := Ideal.sup_pow_eq_top (n := k) e₂
  rw [← Ideal.map_pow, Ideal.eq_top_iff_one] at e₃
  obtain ⟨p, hp, q, hq, hpq⟩ := mem_sup.1 e₃
  rw [← one_smul (MvPolynomial (Fin n) B) x, ← hpq, add_smul]
  refine add_mem hp ?_
  refine span_induction (fun y hy => ?_) (by simp) (fun a b _ _ ha hb => ?_)
    (fun r a _ ha => ?_) hq
  · obtain ⟨c, hc, rfl⟩ := hy
    rw [← MvPolynomial.algebraMap_eq, algebraMap_smul]
    exact smul_mem_smul (mem_sup_right hc) hx
  · rw [add_smul]; exact add_mem ha hb
  · rw [smul_eq_mul, mul_smul]; exact polynomial_smul_mem _ _ _ ha

/-- **Descent of flatness, for a presentation.** If the base change of `F₀ ⧸ K` to `A` is flat,
then so is that to every large enough finitely generated subalgebra of `A`. -/
theorem exists_fg_forall_flat_quotient [IsNoetherianRing A₀]
    (K : Submodule (MvPolynomial (Fin n) A₀) (Fin m → MvPolynomial (Fin n) A₀))
    (hflat : Module.Flat A ((Fin m → MvPolynomial (Fin n) A) ⧸
      (extendSub A K).restrictScalars A)) :
    ∃ B₀ : Subalgebra A₀ A, B₀.FG ∧ ∀ B : Subalgebra A₀ A, B.FG → B₀ ≤ B →
      Module.Flat B ((Fin m → MvPolynomial (Fin n) B) ⧸ (extendSub B K).restrictScalars B) := by
  classical
  suffices key : ∀ I : Ideal A₀, ∃ B₀ : Subalgebra A₀ A, B₀.FG ∧
      ∀ B : Subalgebra A₀ A, B.FG → B₀ ≤ B → ∀ J : Ideal B,
        ∀ x ∈ (extendSub B K).restrictScalars B,
        x ∈ J • (⊤ : Submodule B (Fin m → MvPolynomial (Fin n) B)) →
          stabiliser J (extendSub B K) x ⊔ (I.map (algebraMap A₀ B)).map C = ⊤ by
    obtain ⟨B₀, h₀, k₀⟩ := key ⊥
    refine ⟨B₀, h₀, fun B hB hle => ?_⟩
    have : Module.Flat B (Fin m → MvPolynomial (Fin n) B) := Module.Flat.of_free
    refine flat_quotient_of_inter_le fun J x hx hxJ => ?_
    have h := k₀ B hB hle J x hx hxJ
    rw [Ideal.map_bot, Ideal.map_bot, sup_bot_eq] at h
    have h1 : (1 : MvPolynomial (Fin n) B) • x ∈ J • (extendSub B K).restrictScalars B :=
      (show (1 : MvPolynomial (Fin n) B) ∈ stabiliser J (extendSub B K) x from h ▸ mem_top)
    rwa [one_smul] at h1
  intro I
  induction I using IsNoetherian.induction with | _ I ih =>
  by_cases htop : I = ⊤
  · exact ⟨⊥, Subalgebra.fg_bot, fun B _ _ J x _ _ => by simp [htop, Ideal.map_top]⟩
  by_cases hprime : Ideal.IsPrime I
  swap
  · -- two larger ideals with product in `I`
    obtain ⟨a, b, hab, ha, hb⟩ : ∃ a b, a * b ∈ I ∧ a ∉ I ∧ b ∉ I := by
      by_contra hne
      push Not at hne
      exact hprime ⟨htop, fun {a b} h => or_iff_not_imp_left.2 (hne a b h)⟩
    obtain ⟨B₁, h₁, k₁⟩ := ih (I ⊔ Ideal.span {a})
      (lt_of_le_not_ge le_sup_left fun h =>
        ha (h (mem_sup_right (Ideal.mem_span_singleton_self a))))
    obtain ⟨B₂, h₂, k₂⟩ := ih (I ⊔ Ideal.span {b})
      (lt_of_le_not_ge le_sup_left fun h =>
        hb (h (mem_sup_right (Ideal.mem_span_singleton_self b))))
    refine ⟨B₁ ⊔ B₂, h₁.sup h₂, fun B hB hle J x hx hxJ => ?_⟩
    have e₁ := k₁ B hB (le_sup_left.trans hle) J x hx hxJ
    have e₂ := k₂ B hB (le_sup_right.trans hle) J x hx hxJ
    rw [← top_le_iff, ← Ideal.sup_mul_eq_of_coprime_left e₁ |>.trans e₂]
    refine sup_le_sup_left ?_ _
    rw [← Ideal.map_mul, ← Ideal.map_mul]
    refine Ideal.map_mono (Ideal.map_mono ?_)
    rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup, Ideal.span_singleton_mul_span_singleton]
    refine sup_le (sup_le Ideal.mul_le_right Ideal.mul_le_left)
      (sup_le Ideal.mul_le_right ((Ideal.span_singleton_le_iff_mem I).2 hab))
  -- the prime case
  obtain ⟨g, hg, hsplit⟩ := exists_notMem_forall_splitting (I := I) K
  obtain ⟨B₁, h₁, k₁⟩ := ih (I ⊔ Ideal.span {g})
    (lt_of_le_not_ge le_sup_left fun h => hg (h (mem_sup_right (Ideal.mem_span_singleton_self g))))
  obtain ⟨B₂, h₂, k₂⟩ := exists_fg_forall_extendVec_mem K hflat I
  refine ⟨B₁ ⊔ B₂, h₁.sup h₂, fun B hB hle J x hx hxJ => ?_⟩
  have : Algebra.FiniteType A₀ B := ⟨(Subalgebra.fg_top B).2 hB⟩
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing A₀ B
  refine stabiliser_sup_eq_top_of_prime (extendSub B K) _ (algebraMap A₀ B g)
    (exists_pow_smul_mem_of_pow_le (vecBasis B)
      (exists_pow_smul_mem_baseChange B hsplit (k₂ B hB (le_sup_right.trans hle)))) J x hx hxJ ?_
  have h := k₁ B hB (le_sup_left.trans hle) J x hx hxJ
  rwa [Ideal.map_sup, Ideal.map_sup, Ideal.map_span, Ideal.map_span, Set.image_singleton,
    Set.image_singleton, ← sup_assoc] at h

end ClassicalLanglands.Flatness
