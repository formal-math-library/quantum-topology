/-
Quasi-isomorphisms reduced modulo a regular element.
-/
import Canon.Lemmas.Algebra.Homology.QuasiIsoElements
import Mathlib.RingTheory.AdicCompletion.Basic

/-!
# Quasi-isomorphisms modulo a regular element

If two complexes of modules have no torsion for an element, a quasi-isomorphism between them is one
modulo this element.  When they are complete the converse holds.

## Main results

* `CochainComplex.quasiIso_of_reduction`
* `CochainComplex.quasiIso_of_quasiIso_reduction`
-/

universe v v' u u'

open CategoryTheory

namespace CochainComplex

variable {R : Type u} [Ring R] {S : Type u'} [Ring S] {K L : CochainComplex (ModuleCat.{v} R) ℤ}
  {K' L' : CochainComplex (ModuleCat.{v'} S) ℤ}

/-- **A quasi-isomorphism reduces to one modulo a regular element.**  The maps `π` and `ρ` reduce
two complexes modulo `t`. -/
theorem quasiIso_of_reduction {φ : K ⟶ L} {φ' : K' ⟶ L'} {t : R} (π : ∀ p, K.X p →+ K'.X p)
    (ρ : ∀ p, L.X p →+ L'.X p) (hπ : ∀ p, Function.Surjective (π p))
    (hρ : ∀ p, Function.Surjective (ρ p)) (hπ0 : ∀ p a, π p a = 0 ↔ ∃ b, a = t • b)
    (hρ0 : ∀ p a, ρ p a = 0 ↔ ∃ b, a = t • b) (hK : ∀ p (a : K.X p), t • a = 0 → a = 0)
    (hL : ∀ p (a : L.X p), t • a = 0 → a = 0)
    (hπd : ∀ p q a, K'.d p q (π p a) = π q (K.d p q a))
    (hρd : ∀ p q a, L'.d p q (ρ p a) = ρ q (L.d p q a))
    (hφ : ∀ p a, φ'.f p (π p a) = ρ p (φ.f p a)) [QuasiIso φ] : QuasiIso φ' := by
  rw [quasiIso_iff_relativeBoundary]
  intro k n m o hk hn hm x y hx hxy
  obtain ⟨x, rfl⟩ := hπ m x
  obtain ⟨y, rfl⟩ := hρ n y
  rw [hπd] at hx
  rw [hφ, hρd, ← map_add] at hxy
  obtain ⟨a, ha⟩ := (hπ0 o _).1 hx
  obtain ⟨b, hb⟩ := (hρ0 m _).1 hxy
  have hda : K.d o (o + 1) a = 0 := hK _ _ <| by
    rw [← map_smul, ← ha, ← ConcreteCategory.comp_apply, HomologicalComplex.d_comp_d]
    rfl
  have hab : φ.f o a + L.d m o (-b) = 0 := hL _ _ <| by
    rw [smul_add, ← map_smul, ← map_smul, smul_neg, ← ha, ← hb, map_neg, map_add,
      ← ConcreteCategory.comp_apply (L.d n m), HomologicalComplex.d_comp_d, ← f_d_apply]
    exact (congrArg _ (congrArg Neg.neg (add_zero _))).trans (add_neg_cancel _)
  obtain ⟨a', b', ha', hb'⟩ := (quasiIso_iff_relativeBoundary φ).1 inferInstance n m o (o + 1)
    hn hm rfl a (-b) hda hab
  obtain ⟨x', y', hx', hy'⟩ := (quasiIso_iff_relativeBoundary φ).1 inferInstance k n m o hk hn hm
    (x + t • a') (y + t • b')
    (by rw [map_add, map_smul, ha, ha', ← smul_add, add_neg_cancel, smul_zero])
    (by
      rw [map_add, map_add, map_smul, map_smul, add_add_add_comm, hb, ← smul_add, ← smul_add, hb',
        add_neg_cancel, smul_zero])
  refine ⟨π n x', ρ k y', ?_, ?_⟩
  · rw [hπd, hx', map_neg, map_add, (hπ0 m _).2 ⟨a', rfl⟩, add_zero]
  · rw [hφ, hρd, ← map_add, hy', map_add, (hρ0 n _).2 ⟨b', rfl⟩, add_zero]

section Complete

variable {R : Type u} [CommRing R] {K L : CochainComplex (ModuleCat.{v} R) ℤ}

/-- In a complete module the series of multiples of powers of an element converge. -/
theorem exists_sub_sum_mem {M : Type*} [AddCommGroup M] [Module R M] (t : R)
    [IsAdicComplete (Ideal.span {t}) M] (w : ℕ → M) :
    ∃ a : M, ∀ N, a - ∑ i ∈ Finset.range N, t ^ i • w i ∈
      Ideal.span {t} ^ N • (⊤ : Submodule R M) := by
  obtain ⟨a, ha⟩ := IsPrecomplete.prec (I := Ideal.span {t}) inferInstance
    (f := fun N => ∑ i ∈ Finset.range N, t ^ i • w i) fun {m n} hmn => by
      rw [SModEq.comm, SModEq.sub_mem, ← Finset.sum_Ico_eq_sub _ hmn]
      exact sum_mem fun i hi => Submodule.smul_mem_smul (Ideal.pow_le_pow_right
        (Finset.mem_Ico.1 hi).1 (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self t) i)) trivial
  exact ⟨a, fun N => SModEq.sub_mem.1 (ha N).symm⟩

/-- **A map of complete complexes is a quasi-isomorphism if it is one modulo a regular element.**
The maps `π` and `ρ` reduce the two complexes modulo `t`. -/
theorem quasiIso_of_quasiIso_reduction {φ : K ⟶ L} {φ' : K' ⟶ L'} {t : R}
    (hKc : ∀ p, IsAdicComplete (Ideal.span {t}) (K.X p))
    (hLc : ∀ p, IsAdicComplete (Ideal.span {t}) (L.X p)) (π : ∀ p, K.X p →+ K'.X p)
    (ρ : ∀ p, L.X p →+ L'.X p) (hπ : ∀ p, Function.Surjective (π p))
    (hρ : ∀ p, Function.Surjective (ρ p)) (hπ0 : ∀ p a, π p a = 0 ↔ ∃ b, a = t • b)
    (hρ0 : ∀ p a, ρ p a = 0 ↔ ∃ b, a = t • b) (hK : ∀ p (a : K.X p), t • a = 0 → a = 0)
    (hL : ∀ p (a : L.X p), t • a = 0 → a = 0)
    (hπd : ∀ p q a, K'.d p q (π p a) = π q (K.d p q a))
    (hρd : ∀ p q a, L'.d p q (ρ p a) = ρ q (L.d p q a))
    (hφ : ∀ p a, φ'.f p (π p a) = ρ p (φ.f p a)) [QuasiIso φ'] : QuasiIso φ := by
  rw [quasiIso_iff_relativeBoundary]
  intro k n m o hk hn hm x y hx hxy
  -- one step of the correction
  have step : ∀ z : K.X m × L.X n, K.d m o z.1 = 0 ∧ φ.f m z.1 + L.d n m z.2 = 0 →
      ∃ (w : K.X n × L.X k) (z' : K.X m × L.X n),
        (K.d m o z'.1 = 0 ∧ φ.f m z'.1 + L.d n m z'.2 = 0) ∧
          z.1 = t • z'.1 - K.d n m w.1 ∧ z.2 = t • z'.2 + (φ.f n w.1 + L.d k n w.2) := by
    rintro ⟨x, y⟩ ⟨hx, hxy⟩
    obtain ⟨x', y', hx', hy'⟩ := (quasiIso_iff_relativeBoundary φ').1 inferInstance k n m o hk hn hm
      (π m x) (ρ n y) (by rw [hπd, hx, map_zero]) (by rw [hφ, hρd, ← map_add, hxy, map_zero])
    obtain ⟨x', rfl⟩ := hπ n x'
    obtain ⟨y', rfl⟩ := hρ k y'
    obtain ⟨a, ha⟩ := (hπ0 m (x + K.d n m x')).1 (by rw [map_add, ← hπd, hx', add_neg_cancel])
    obtain ⟨b, hb⟩ := (hρ0 n (y - (φ.f n x' + L.d k n y'))).1
      (by rw [map_sub, map_add, ← hφ, ← hρd, hy', sub_self])
    refine ⟨(x', y'), (a, b), ⟨hK _ _ ?_, hL _ _ ?_⟩, ?_, ?_⟩
    · rw [← map_smul, ← ha, map_add, hx, zero_add, ← ConcreteCategory.comp_apply,
        HomologicalComplex.d_comp_d]
      rfl
    · have h0 : L.d n m (L.d k n y') = 0 := by
        rw [← ConcreteCategory.comp_apply, HomologicalComplex.d_comp_d]
        rfl
      rw [smul_add, ← map_smul, ← map_smul, ← ha, ← hb, map_add, map_sub, map_add, h0, add_zero,
        ← f_d_apply, add_add_sub_cancel, hxy]
    · exact eq_sub_of_add_eq ha
    · exact sub_eq_iff_eq_add.1 hb
  choose! w z' hz' h1 h2 using step
  let s : ℕ → K.X m × L.X n := fun N => z'^[N] (x, y)
  have hs : ∀ N, K.d m o (s N).1 = 0 ∧ φ.f m (s N).1 + L.d n m (s N).2 = 0 := fun N => by
    induction N with
    | zero => exact ⟨hx, hxy⟩
    | succ N ih =>
      rw [show s (N + 1) = z' (s N) from Function.iterate_succ_apply' z' N _]
      exact hz' _ ih
  have hs' : ∀ N, s (N + 1) = z' (s N) := fun N => Function.iterate_succ_apply' z' N _
  let X : ℕ → K.X n := fun N => ∑ i ∈ Finset.range N, t ^ i • (w (s i)).1
  let Y : ℕ → L.X k := fun N => ∑ i ∈ Finset.range N, t ^ i • (w (s i)).2
  have hX : ∀ N, K.d n m (X N) + x = t ^ N • (s N).1 := fun N => by
    induction N with
    | zero => simp [X, s]
    | succ N ih =>
      rw [show X (N + 1) = X N + t ^ N • (w (s N)).1 from Finset.sum_range_succ _ N, map_add,
        map_smul, add_right_comm, ih, h1 _ (hs N), ← smul_add, sub_add_cancel, hs', pow_succ,
        mul_smul]
  have hY : ∀ N, φ.f n (X N) + L.d k n (Y N) = y - t ^ N • (s N).2 := fun N => by
    induction N with
    | zero => simp [X, Y, s]
    | succ N ih =>
      rw [show X (N + 1) = X N + t ^ N • (w (s N)).1 from Finset.sum_range_succ _ N,
        show Y (N + 1) = Y N + t ^ N • (w (s N)).2 from Finset.sum_range_succ _ N, map_add, map_add,
        map_smul, map_smul, add_add_add_comm, ih, h2 _ (hs N), ← smul_add, hs', pow_succ, mul_smul,
        smul_add, sub_add_eq_sub_sub, sub_add_cancel]
  obtain ⟨a, ha⟩ := exists_sub_sum_mem t fun N => (w (s N)).1
  obtain ⟨b, hb⟩ := exists_sub_sum_mem t fun N => (w (s N)).2
  have hmem : ∀ {M : Type v} [AddCommGroup M] [Module R M] N (c : M),
      t ^ N • c ∈ Ideal.span {t} ^ N • (⊤ : Submodule R M) := fun N c =>
    Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self t) N) trivial
  have haus : ∀ {M : Type v} [AddCommGroup M] [Module R M] [IsAdicComplete (Ideal.span {t}) M]
      {c : M}, (∀ N, c ∈ Ideal.span {t} ^ N • (⊤ : Submodule R M)) → c = 0 := fun h =>
    IsHausdorff.haus (I := Ideal.span {t}) inferInstance _ fun N => SModEq.zero.2 (h N)
  refine ⟨a, b, eq_neg_of_add_eq_zero_left (haus fun N => ?_), sub_eq_zero.1 (haus fun N => ?_)⟩
  · have e : K.d n m a + x = K.d n m (a - X N) + t ^ N • (s N).1 := by
      rw [← hX, map_sub, ← add_assoc, sub_add_cancel]
    rw [e]
    exact add_mem (Submodule.smul_top_le_comap_smul_top _ (K.d n m).hom (ha N)) (hmem N _)
  · have e : φ.f n a + L.d k n b - y =
        φ.f n (a - X N) + L.d k n (b - Y N) - t ^ N • (s N).2 := by
      rw [map_sub, map_sub, sub_add_sub_comm, hY]
      abel
    rw [e]
    exact sub_mem (add_mem (Submodule.smul_top_le_comap_smul_top _ (φ.f n).hom (ha N))
      (Submodule.smul_top_le_comap_smul_top _ (L.d k n).hom (hb N))) (hmem N _)

end Complete

end CochainComplex
