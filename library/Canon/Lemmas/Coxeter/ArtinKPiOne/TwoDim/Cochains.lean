import Canon.Lemmas.Algebra.CochainExtension
import Canon.Lemmas.Coxeter.ArtinKPiOne.TwoDim.Strata

/-!
# Cochains on the triangles of chambers, lines and cells

For finitely many elements, lines and cells of an Artin group with flat triangles, an assignment on
the triangles with values in any abelian group is one on the incidences of elements and lines, up
to coboundaries from the incidences with the cells: the boundary is injective modulo every
integer, so assignments extend along it.

* `CoxeterMatrix.exists_triangle_cochain`: the statement.
-/

open Finset

namespace CoxeterMatrix

variable {B : Type*} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B}

omit [Fintype B] [DecidableEq B] in
/-- Fibrewise sums of a finitely supported map. -/
theorem mapDomain_apply_eq_sum {T Z : Type*} [Fintype T] [DecidableEq Z] (f : T → Z) (b : T →₀ ℤ)
    (z : Z) : b.mapDomain f z = ∑ t, if f t = z then b t else 0 := by
  rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum_fintype _ _ fun t => by simp]
  exact Finset.sum_congr rfl fun t _ => Finsupp.single_apply

/-- **Cochains extend.** Values on finitely many triangles are `ω + τ₁ - τ₀`. -/
theorem exists_triangle_cochain (hM : M.IsTwoDimensional) (n₀ n₁ n₂ : ℕ)
    (i₀ : Fin n₀ → M.BraidGroup) (i₁ : Fin n₁ → M.ArtinLine) (i₂ : Fin n₂ → M.ArtinCell)
    (h₀ : Function.Injective i₀) (h₁ : Function.Injective i₁) (h₂ : Function.Injective i₂)
    (A : Type*) [AddCommGroup A] (k : Fin n₀ → Fin n₁ → Fin n₂ → A) :
    ∃ (τ₀ : Fin n₀ → Fin n₂ → A) (τ₁ : Fin n₁ → Fin n₂ → A) (ω : Fin n₀ → Fin n₁ → A),
      ∀ x y c, (tubeStrata hM).r₀₁ (i₀ x) (i₁ y) → (tubeStrata hM).r₁₂ (i₁ y) (i₂ c) →
        k x y c = ω x y + τ₁ y c - τ₀ x c := by
  classical
  let T := {t : Fin n₀ × Fin n₁ × Fin n₂ //
    (tubeStrata hM).r₀₁ (i₀ t.1) (i₁ t.2.1) ∧ (tubeStrata hM).r₁₂ (i₁ t.2.1) (i₂ t.2.2)}
  let e₀₁ : T → Fin n₀ × Fin n₁ := fun t => (t.1.1, t.1.2.1)
  let e₀₂ : T → Fin n₀ × Fin n₂ := fun t => (t.1.1, t.1.2.2)
  let e₁₂ : T → Fin n₁ × Fin n₂ := fun t => (t.1.2.1, t.1.2.2)
  let δ : (T → ℤ) →ₗ[ℤ] ((Fin n₀ × Fin n₁) ⊕ (Fin n₀ × Fin n₂) ⊕ (Fin n₁ × Fin n₂) → ℤ) :=
    { toFun := fun b => Sum.elim (fun p => ∑ t, if e₀₁ t = p then b t else 0)
        (Sum.elim (fun p => -∑ t, if e₀₂ t = p then b t else 0)
          fun p => ∑ t, if e₁₂ t = p then b t else 0)
      map_add' := fun b b' => by
        funext e
        rcases e with p | p | p <;>
          simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply, ite_add_zero, sum_add_distrib,
            neg_add]
      map_smul' := fun n b => by
        funext e
        rcases e with p | p | p <;>
          simp only [Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
            mul_sum, mul_neg, mul_ite, mul_zero] }
  have hcoset : ∀ t : T, (⟨(i₁ t.1.2.1).1, i₀ t.1.1⟩ : M.ArtinLine) = i₁ t.1.2.1 := fun t =>
    congrArg (Sigma.mk _) t.2.1
  let Φ : T → M.BraidGroup × B × M.ArtinCell := fun t =>
    (i₀ t.1.1, (i₁ t.1.2.1).1, i₂ t.1.2.2)
  have hΦ : Function.Injective Φ := fun t t' h => by
    simp only [Φ, Prod.mk.injEq] at h
    refine Subtype.ext (Prod.ext (h₀ h.1) (Prod.ext (h₁ ?_) (h₂ h.2.2)))
    rw [← hcoset t, ← hcoset t', h.1, h.2.1]
  have htri : M.HasFlatTriangles := fun s t u hst htu hus a b c =>
    hM.sum_inv_le_one hst htu hus a b c
  let q : M.BraidGroup × B → M.ArtinLine := fun p => ⟨p.2, p.1⟩
  have hq : ∀ g s g' s', q (g, s) = q (g', s') ↔
      s = s' ∧ ∃ k : ℤ, g' = g * M.braidGenerator s ^ k := fun g s g' s' => by
    constructor
    · intro h
      obtain rfl : s = s' := congrArg Sigma.fst h
      exact ⟨rfl, M.mk_line_eq_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 h).2)⟩
    · rintro ⟨rfl, hk⟩
      exact congrArg (Sigma.mk s) (M.mk_line_eq_iff.2 hk)
  have hdvd : ∀ (n : ℤ) (b : T → ℤ), (∀ e, n ∣ δ b e) → ∀ t, n ∣ b t := by
    intro n b hb t₀
    let bb : M.BraidGroup × B × M.ArtinCell →₀ ℤ :=
      (Finsupp.equivFunOnFinite.symm b).mapDomain Φ
    have hval : ∀ {Z : Type _} (f : M.BraidGroup × B × M.ArtinCell → Z) (z : Z),
        bb.mapDomain f z = ∑ t, if f (Φ t) = z then b t else 0 := fun f z => by
      rw [← Finsupp.mapDomain_comp, mapDomain_apply_eq_sum]
      exact sum_congr rfl fun t _ => rfl
    have hzero : ∀ {Z Y : Type _} [DecidableEq Y] (f : M.BraidGroup × B × M.ArtinCell → Z)
        (e : T → Y) (he : ∀ t t', f (Φ t) = f (Φ t') ↔ e t = e t'),
        (∀ y, n ∣ ∑ t, if e t = y then b t else 0) → ∀ z, n ∣ bb.mapDomain f z := by
      intro Z Y _ f e he hy z
      rw [hval]
      by_cases h : ∃ t, f (Φ t) = z
      · obtain ⟨t, rfl⟩ := h
        convert hy (e t) using 1
        exact sum_congr rfl fun t' _ => if_congr (he t' t) rfl rfl
      · rw [sum_eq_zero fun (t : T) _ => if_neg fun ht => h ⟨t, ht⟩]
        exact dvd_zero n
    have key := M.dvd_of_dvd_cellBoundary htri q hq n bb (fun p hp => ?_)
      (hzero _ e₀₁ (fun t t' => ?_) fun p => hb (.inl p))
      (hzero _ e₀₂ (fun t t' => ?_) fun p => dvd_neg.1 (hb (.inr (.inl p))))
      (hzero _ e₁₂ (fun t t' => ?_) fun p => hb (.inr (.inr p))) (Φ t₀)
    · simpa [bb, Finsupp.mapDomain_apply hΦ] using key
    · obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hp)
      exact ⟨t.2.2.1, t.2.2.2 _ t.2.1⟩
    · simp only [Φ, e₀₁, Prod.mk.injEq, h₀.eq_iff]
      exact and_congr_right fun h => ⟨fun hs => h₁ (by rw [← hcoset t, ← hcoset t', h, hs]),
        fun h' => h' ▸ rfl⟩
    · simp only [Φ, e₀₂, Prod.mk.injEq, h₀.eq_iff, h₂.eq_iff]
    · simp only [Φ, e₁₂, q, Prod.mk.injEq]
      simp only [hcoset, h₁.eq_iff, Prod.mk.injEq]
      exact and_congr_right fun _ => h₂.eq_iff
  obtain ⟨τ, hτ⟩ := exists_cochain_of_dvd δ hdvd (fun t : T => k t.1.1 t.1.2.1 t.1.2.2)
  refine ⟨fun x c => τ (.inr (.inl (x, c))), fun y c => τ (.inr (.inr (y, c))),
    fun x y => τ (.inl (x, y)), fun x y c hxy hyc => ?_⟩
  refine (hτ ⟨(x, y, c), hxy, hyc⟩).trans ?_
  have hs : ∀ {Z : Type} [DecidableEq Z] (e : T → Z) (t₀ : T) (p : Z),
      (∑ t, if e t = p then (Pi.single t₀ 1 : T → ℤ) t else 0) = if e t₀ = p then 1 else 0 :=
    fun e t₀ p => by
      rw [sum_eq_single t₀ (fun t _ ht => by simp [ht]) (by simp)]
      simp
  simp only [δ, LinearMap.coe_mk, AddHom.coe_mk, hs, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, neg_smul, sum_neg_distrib, ite_smul, one_smul, zero_smul, sum_ite_eq,
    mem_univ, if_true, e₀₁, e₀₂, e₁₂]
  abel

end CoxeterMatrix
