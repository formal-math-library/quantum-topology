import Canon.Lemmas.ClassicalLanglands.DeRham.Koszul
import Canon.Lemmas.ClassicalLanglands.Koszul.Symbol.Deriv
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The Koszul complex in terms of cochains

The Koszul complex of commuting endomorphisms of a module is exact in a degree if and only if all
cocycles of this degree are coboundaries.

## Main results

* `Koszul.koszulProj_d`: the differential in coordinates.
* `Koszul.exactAt_koszulComplex_iff`: exactness.
-/

noncomputable section

open CategoryTheory

universe u v

namespace Koszul

/-- A coboundary of one degree is the coboundary of a cochain of one degree. -/
theorem exists_deriv_eq_of_card {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {n : ℕ}
    {f : Fin n → Module.End R M} {b : Finset (Fin n) → M} {p : ℤ}
    (hb : ∀ t : Finset (Fin n), (t.card : ℤ) ≠ p + 1 → deriv f b t = 0) :
    ∃ b' : Finset (Fin n) → M, (∀ t : Finset (Fin n), (t.card : ℤ) ≠ p → b' t = 0) ∧
      deriv f b' = deriv f b := by
  refine ⟨fun t => if (t.card : ℤ) = p then b t else 0, fun t ht => if_neg ht, funext fun t => ?_⟩
  by_cases ht : (t.card : ℤ) = p + 1
  · rw [deriv_apply, deriv_apply]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [if_pos]
    have := Finset.card_erase_add_one hi
    omega
  · rw [hb t ht, deriv_apply]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [if_neg, map_zero, smul_zero]
    have := Finset.card_erase_add_one hi
    omega

variable {A : Type u} [CommRing A] {N : ModuleCat.{v} A} {n : ℕ} (f : Fin n → (N ⟶ N))
  (h : ∀ i j, f i ≫ f j = f j ≫ f i)

/-- The differential of the Koszul complex in terms of chains. -/
theorem koszulProj_d (m : ℤ) (x : (CochainComplex.koszulComplex n f h).X m) :
    (fun t => CochainComplex.koszulProj n f h (m + 1) t
      ((CochainComplex.koszulComplex n f h).d m (m + 1) x)) =
      deriv (fun i => (f i).hom) fun s => CochainComplex.koszulProj n f h m s x := by
  ext t
  have := congr($(CochainComplex.koszul_d_proj n f h m t).hom x)
  simp only [ModuleCat.hom_comp, ModuleCat.hom_sum, ModuleCat.hom_zsmul, LinearMap.comp_apply,
    LinearMap.sum_apply, LinearMap.smul_apply] at this
  rw [deriv_apply]
  exact this

variable {f h}

/-- The elements of the Koszul complex are determined by their coordinates. -/
theorem koszulProj_ext {m : ℤ} {x y : (CochainComplex.koszulComplex n f h).X m}
    (hxy : ∀ t, CochainComplex.koszulProj n f h m t x = CochainComplex.koszulProj n f h m t y) :
    x = y := by
  have h1 (z : (CochainComplex.koszulComplex n f h).X m) : z = ∑ s,
      CochainComplex.koszulIncl n f h m s (CochainComplex.koszulProj n f h m s z) := by
    have := congr($(CochainComplex.sum_koszulProj_incl n f h m).hom z)
    simp only [ModuleCat.hom_comp, ModuleCat.hom_sum, LinearMap.comp_apply,
      LinearMap.sum_apply] at this
    exact this.symm
  rw [h1 x, h1 y]
  exact Finset.sum_congr rfl fun s _ => by rw [hxy s]

variable (f h) in
/-- The cochains of one degree are the coordinates of elements of the Koszul complex. -/
theorem exists_koszulProj_eq {m : ℤ} {c : Finset (Fin n) → N}
    (hc : ∀ t : Finset (Fin n), (t.card : ℤ) ≠ m + n → c t = 0) :
    ∃ x, ∀ t, CochainComplex.koszulProj n f h m t x = c t := by
  let s₀ := Finset.univ.filter fun s : Finset (Fin n) => (s.card : ℤ) = m + n
  refine ⟨∑ s ∈ s₀, CochainComplex.koszulIncl n f h m s (c s), fun t => ?_⟩
  rw [map_sum]
  have h1 : ∀ s ∈ s₀, CochainComplex.koszulProj n f h m t
      (CochainComplex.koszulIncl n f h m s (c s)) = if s = t then c s else 0 := fun s hs => by
    have := congr($(CochainComplex.koszulIncl_proj n f h m s t (Finset.mem_filter.1 hs).2).hom
      (c s))
    rw [ModuleCat.hom_comp, LinearMap.comp_apply] at this
    refine this.trans ?_
    split_ifs <;> rfl
  rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']
  by_cases ht : (t.card : ℤ) = m + n
  · simp [s₀, ht]
  · simp [s₀, ht, hc t ht]

variable (f h) in
/-- **The Koszul complex is exact** in a degree if and only if the cocycles of this degree are
coboundaries. -/
theorem exactAt_koszulComplex_iff {m : ℤ} : (CochainComplex.koszulComplex n f h).ExactAt m ↔
    ∀ c : Finset (Fin n) → N, (∀ t : Finset (Fin n), (t.card : ℤ) ≠ m + n → c t = 0) →
      deriv (fun i => (f i).hom) c = 0 → ∃ b, deriv (fun i => (f i).hom) b = c := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [HomologicalComplex.exactAt_iff' _ m (m + 1) (m + 1 + 1) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  change (∀ x, (CochainComplex.koszulComplex n f h).d (m + 1) (m + 1 + 1) x = 0 →
    ∃ y, (CochainComplex.koszulComplex n f h).d m (m + 1) y = x) ↔ _
  refine ⟨fun hex c hc h0 => ?_, fun hex x hx => ?_⟩
  · obtain ⟨x, hx⟩ := exists_koszulProj_eq f h hc
    obtain ⟨y, rfl⟩ := hex x (koszulProj_ext fun t => by
      rw [map_zero, congrFun (koszulProj_d f h (m + 1) x) t, funext hx, h0]
      rfl)
    exact ⟨_, (koszulProj_d f h m y).symm.trans (funext hx)⟩
  · have h1 (t : Finset (Fin n)) (ht : (t.card : ℤ) ≠ m + 1 + n) :
        CochainComplex.koszulProj n f h (m + 1) t x = 0 :=
      congr($(CochainComplex.koszulProj_eq_zero n f h (m + 1) t ht).hom x)
    obtain ⟨b, hb⟩ := hex (fun t => CochainComplex.koszulProj n f h (m + 1) t x) h1 (by
      rw [← koszulProj_d, hx]
      exact funext fun t => map_zero _)
    obtain ⟨b', hb', hbb⟩ := exists_deriv_eq_of_card (f := fun i => (f i).hom) (b := b)
      (p := m + n) fun t ht => (congrFun hb t).trans (h1 t (by rwa [add_right_comm]))
    obtain ⟨y, hy⟩ := exists_koszulProj_eq f h hb'
    refine ⟨y, koszulProj_ext fun t => ?_⟩
    rw [congrFun (koszulProj_d f h m y) t, funext hy, hbb, hb]

end Koszul

end
