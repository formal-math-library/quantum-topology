/-
Augmented bicomplexes of modules with exact rows.
-/
import Canon.Lemmas.ClassicalLanglands.PerfectComplex.QuasiIso
import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits

/-!
# Augmented bicomplexes with exact rows

For a bicomplex `K` in two degrees `(q, m)` of natural numbers and a map `D` from its total
complex to a complex `C` that is zero for `m > 0`, if every row `K q` augmented by `D` is exact
then `D` is a quasi-isomorphism.  An element of total degree `n` has the components `(n - m, m)`
for `m ≤ n` only, so cycles in the kernel are moved to larger `m` until none is left.

## Main results

* `FieldTheoryResults.BlobGluing.quasiIso_of_exact_rows`
-/

open CategoryTheory Limits HomologicalComplex₂

universe v u

noncomputable section

namespace FieldTheoryResults.BlobGluing

variable {R : Type u} [CommRing R]
  (K : HomologicalComplex₂ (ModuleCat.{v} R) (ComplexShape.down ℕ) (ComplexShape.down ℕ))
  [K.HasTotal (ComplexShape.down ℕ)]

/-- The component at `(q, m)` of degree `n` of the total complex. -/
def rowComponent (n q m : ℕ) : (K.total (ComplexShape.down ℕ)).X n ⟶ (K.X q).X m :=
  K.totalDesc fun i j _ => if h : i = q ∧ j = m then (K.XXIsoOfEq _ _ _ h.1 h.2).hom else 0

theorem rowComponent_self {n q m : ℕ} (h : q + m = n) (y : (K.X q).X m) :
    rowComponent K n q m (K.ιTotal (ComplexShape.down ℕ) q m n h y) = y := by
  have e : K.ιTotal (ComplexShape.down ℕ) q m n h ≫ rowComponent K n q m = 𝟙 _ := by
    simp [rowComponent]
  exact congr($e y)

theorem rowComponent_ne {n i j q m : ℕ} (h : i + j = n) (hne : j ≠ m) (y : (K.X i).X j) :
    rowComponent K n q m (K.ιTotal (ComplexShape.down ℕ) i j n h y) = 0 := by
  have e : K.ιTotal (ComplexShape.down ℕ) i j n h ≫ rowComponent K n q m = 0 := by
    simp [rowComponent, dif_neg (fun h' : i = q ∧ j = m => hne h'.2)]
  exact congr($e y)

/-- An element of degree `n` is the sum of its components. -/
theorem sum_rowComponent {n : ℕ} (x : (K.total (ComplexShape.down ℕ)).X n) :
    x = ∑ m : Fin (n + 1), K.ιTotal (ComplexShape.down ℕ) (n - m) m n (by
      show n - (m : ℕ) + (m : ℕ) = n
      omega) (rowComponent K n (n - m) m x) := by
  have key : 𝟙 ((K.total (ComplexShape.down ℕ)).X n) = ∑ m : Fin (n + 1),
      rowComponent K n (n - m) m ≫ K.ιTotal (ComplexShape.down ℕ) (n - m) m n
        (by show n - (m : ℕ) + (m : ℕ) = n; omega) := by
    refine total.hom_ext _ fun i j hij => ?_
    have hij' : i + j = n := hij
    rw [Category.comp_id, Preadditive.comp_sum, Finset.sum_eq_single ⟨j, by omega⟩]
    · obtain rfl : i = n - j := by omega
      simp [rowComponent]
    · intro m _ hm
      have : j ≠ (m : ℕ) := fun e => hm (Fin.ext e.symm)
      simp [rowComponent, this]
    · simp
  have := congr($key x)
  simpa [ModuleCat.hom_sum, LinearMap.sum_apply] using this

/-- An element all whose components vanish is zero. -/
theorem eq_zero_of_rowComponent {n : ℕ} (x : (K.total (ComplexShape.down ℕ)).X n)
    (h : ∀ q m, q + m = n → rowComponent K n q m x = 0) : x = 0 := by
  rw [sum_rowComponent K x]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [h _ _ (by omega), map_zero]

/-- The differential on a summand. -/
theorem d_ιTotal {q m n n' : ℕ} (h : q + m = n + 1) (hn : n' = n) (y : (K.X q).X m) :
    (K.total (ComplexShape.down ℕ)).d (n + 1) n' (K.ιTotal (ComplexShape.down ℕ) q m (n + 1) h y) =
      K.d₁ (ComplexShape.down ℕ) q m n' y + K.d₂ (ComplexShape.down ℕ) q m n' y := by
  subst hn
  have e : K.ιTotal (ComplexShape.down ℕ) q m (n' + 1) h ≫
      (K.total (ComplexShape.down ℕ)).d (n' + 1) n' =
      K.d₁ (ComplexShape.down ℕ) q m n' + K.d₂ (ComplexShape.down ℕ) q m n' := by
    rw [total_d, Preadditive.comp_add, ι_D₁, ι_D₂]
  exact congr($e y)

/-- The horizontal part of the differential leaves `m` alone. -/
theorem rowComponent_d₁ {q m n i j : ℕ} (hij : j ≠ m) (y : (K.X q).X m) :
    rowComponent K n i j (K.d₁ (ComplexShape.down ℕ) q m n y) = 0 := by
  rcases q with _ | q
  · rw [K.d₁_eq_zero (ComplexShape.down ℕ) 0 m n (by simp)]
    simp
  · by_cases h : q + m = n
    · rw [K.d₁_eq (ComplexShape.down ℕ) (i₁' := q) (by simp) m n h]
      simp only [ModuleCat.hom_smul, ModuleCat.hom_comp,
        LinearMap.smul_apply, LinearMap.comp_apply, Units.smul_def, map_zsmul]
      rw [rowComponent_ne K h hij.symm, smul_zero]
    · rw [K.d₁_eq' (ComplexShape.down ℕ) (i₁' := q) (by simp) m n, K.ιTotalOrZero_eq_zero _ _ _ _ h]
      simp

/-- The vertical part of the differential lowers `m` by one, with a sign. -/
theorem d₂_apply {q m n : ℕ} (h : q + m = n) (y : (K.X q).X (m + 1)) :
    K.d₂ (ComplexShape.down ℕ) q (m + 1) n y =
      ComplexShape.ε₂ (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ) (q, m + 1) •
          K.ιTotal (ComplexShape.down ℕ) q m n h ((K.X q).d (m + 1) m y) := by
  rw [K.d₂_eq (ComplexShape.down ℕ) q (i₂' := m) (by simp) n h]
  rfl

/-- The vertical part vanishes in the lowest row degree. -/
theorem d₂_zero {q n : ℕ} (y : (K.X q).X 0) : K.d₂ (ComplexShape.down ℕ) q 0 n y = 0 := by
  rw [K.d₂_eq_zero (ComplexShape.down ℕ) q 0 n (by simp)]
  rfl

/-- The component of the differential in the row degree just below that of a summand. -/
theorem rowComponent_d_self {q m n : ℕ} (h : q + m = n) (y : (K.X q).X (m + 1)) :
    rowComponent K n q m
        ((K.total (ComplexShape.down ℕ)).d (n + 1) n
          (K.ιTotal (ComplexShape.down ℕ) q (m + 1) (n + 1) (by
          show q + (m + 1) = n + 1
          omega) y)) =
      ComplexShape.ε₂ (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ) (q, m + 1) •
          (K.X q).d (m + 1) m y := by
  rw [d_ιTotal K _ rfl, map_add, rowComponent_d₁ K (by omega), zero_add, d₂_apply K h,
    Units.smul_def, map_zsmul, rowComponent_self]
  rfl

/-- The differential changes `m` by at most one, downwards. -/
theorem rowComponent_d_of_lt {q m n i j : ℕ} (h : q + m = n + 1) (hj : j + 1 < m)
    (y : (K.X q).X m) :
    rowComponent K n i j ((K.total (ComplexShape.down ℕ)).d (n + 1) n
        (K.ιTotal (ComplexShape.down ℕ) q m (n + 1) h y)) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [d_ιTotal K _ rfl, map_add, rowComponent_d₁ K (by omega), zero_add,
    d₂_apply K (by omega : q + m = n), Units.smul_def, map_zsmul,
    rowComponent_ne K _ (by omega), smul_zero]

variable {K} {C : ChainComplex (ModuleCat.{v} R) ℕ} (D : K.total (ComplexShape.down ℕ) ⟶ C)

/-- The augmentation of the row at `q`. -/
def rowAugmentation (q : ℕ) : (K.X q).X 0 ⟶ C.X q :=
  K.ιTotal (ComplexShape.down ℕ) q 0 q rfl ≫ D.f q

/-- The value of `D` sees only the component with `m = 0`. -/
theorem D_apply
    (hD : ∀ q m n (h : q + (m + 1) = n), K.ιTotal (ComplexShape.down ℕ) q (m + 1) n h ≫ D.f n = 0)
    {n : ℕ} (x : (K.total (ComplexShape.down ℕ)).X n) :
    D.f n x = rowAugmentation D n (rowComponent K n n 0 x) := by
  conv_lhs => rw [sum_rowComponent K x]
  rw [map_sum, Fin.sum_univ_succ]
  refine (congrArg (_ + ·) (Finset.sum_eq_zero fun m _ => ?_)).trans (add_zero _)
  exact congr($(hD _ _ n (by simp only [Fin.val_succ]; omega)) _)

variable
  (hD : ∀ q m n (h : q + (m + 1) = n), K.ιTotal (ComplexShape.down ℕ) q (m + 1) n h ≫ D.f n = 0)
  (hrow : ∀ q m (z : (K.X q).X (m + 1)), (K.X q).d (m + 1) m z = 0 →
    ∃ w, (K.X q).d (m + 2) (m + 1) w = z)
  (hker : ∀ q (z : (K.X q).X 0), rowAugmentation D q z = 0 → ∃ w, (K.X q).d 1 0 w = z)

include hD hrow hker in
/-- A cycle killed by `D` whose components below `m` vanish is a boundary of an element killed
by `D`. -/
theorem exists_d_eq_of_kernel {n : ℕ} : ∀ (l m : ℕ), m + l = n + 1 →
    ∀ x : (K.total (ComplexShape.down ℕ)).X n, (K.total (ComplexShape.down ℕ)).d n (n - 1) x = 0 →
        D.f n x = 0 →
      (∀ q j, j < m → rowComponent K n q j x = 0) →
        ∃ y, (K.total (ComplexShape.down ℕ)).d (n + 1) n y = x ∧ D.f (n + 1) y = 0 := by
  intro l
  induction l with
  | zero =>
    intro m hm x _ _ hlow
    exact ⟨0, by rw [map_zero]; exact (eq_zero_of_rowComponent K x fun q j h =>
      hlow q j (by omega)).symm, map_zero _⟩
  | succ l ih =>
    intro m hm x hx hDx hlow
    obtain ⟨q, hq⟩ : ∃ q, q + m = n := ⟨n - m, by omega⟩
    -- the lowest component is a cycle of its augmented row
    obtain ⟨w, hw⟩ : ∃ w, (K.X q).d (m + 1) m w = rowComponent K n q m x := by
      rcases m with _ | m
      · refine hker q _ ?_
        obtain rfl : q = n := by omega
        rw [← D_apply D hD, hDx]
      · refine hrow q m _ ?_
        obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
        have hx' : (K.total (ComplexShape.down ℕ)).d (n + 1) n x = 0 := hx
        have h0 := congr(rowComponent K n q m $hx')
        simp only [map_zero] at h0
        have hrest : ∀ j : Fin (n + 1 + 1), (j : ℕ) ≠ m + 1 → rowComponent K n q m
            ((K.total (ComplexShape.down ℕ)).d (n + 1) n
                (K.ιTotal (ComplexShape.down ℕ) (n + 1 - j) j (n + 1) (by
              show n + 1 - (j : ℕ) + (j : ℕ) = n + 1
              omega) (rowComponent K (n + 1) (n + 1 - j) j x))) = 0 := fun j hj => by
          by_cases hjm : (j : ℕ) < m + 1
          · rw [hlow _ _ hjm]
            simp
          · exact rowComponent_d_of_lt K _ (by omega) _
        rw [sum_rowComponent K x] at h0
        simp only [map_sum] at h0
        rw [Finset.sum_eq_single ⟨m + 1, by omega⟩ (fun j _ hj => hrest j fun e => hj (Fin.ext e))
          (by simp)] at h0
        have hqm : n + 1 - (m + 1) = q := by omega
        subst hqm
        rw [rowComponent_d_self K (by omega)] at h0
        exact (smul_eq_zero_iff_eq _).1 h0
    set s := ComplexShape.ε₂ (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)
        (q, m + 1)
    have hqm1 : q + (m + 1) = n + 1 := by omega
    set z := K.ιTotal (ComplexShape.down ℕ) q (m + 1) (n + 1) hqm1 ((s : ℤ) • w)
    have hDz : D.f (n + 1) z = 0 := congr($(hD q m (n + 1) hqm1) ((s : ℤ) • w))
    have hcomp : ∀ i j, j < m + 1 →
        rowComponent K n i j (x - (K.total (ComplexShape.down ℕ)).d (n + 1) n z) = 0 := by
      intro i j hj
      rw [map_sub]
      rcases (Nat.lt_succ_iff.1 hj).lt_or_eq with hj' | rfl
      · rw [hlow _ _ hj', rowComponent_d_of_lt K _ (by omega), sub_zero]
      · by_cases hi : i = q
        · subst hi
          rw [rowComponent_d_self K hq, map_zsmul, hw, Units.smul_def, smul_smul,
            Int.units_coe_mul_self, one_smul, sub_self]
        · have hne : ∀ v : (K.total (ComplexShape.down ℕ)).X n, rowComponent K n i j v = 0 := by
            intro v
            rw [sum_rowComponent K v, map_sum]
            refine Finset.sum_eq_zero fun a _ => ?_
            have e : K.ιTotal (ComplexShape.down ℕ) (n - a) a n
                (by show n - (a : ℕ) + (a : ℕ) = n; omega) ≫
                rowComponent K n i j = 0 := by
              simp [rowComponent, dif_neg (show ¬(n - (a : ℕ) = i ∧ (a : ℕ) = j) by omega)]
            exact congr($e _)
          simp [hne]
    obtain ⟨y, hy, hDy⟩ := ih (m + 1) (by omega) (x - (K.total (ComplexShape.down ℕ)).d (n + 1) n z)
      (by
        have hdd : (K.total (ComplexShape.down ℕ)).d n (n - 1)
            ((K.total (ComplexShape.down ℕ)).d (n + 1) n z) = 0 :=
          congr($((K.total (ComplexShape.down ℕ)).d_comp_d (n + 1) n (n - 1)) z)
        rw [map_sub, hx, hdd, sub_zero])
      (by
        rw [map_sub, hDx]
        have := congr($(D.comm (n + 1) n) z)
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
        rw [← this, hDz, map_zero, sub_zero])
      hcomp
    exact ⟨y + z, by rw [map_add, hy, sub_add_cancel], by rw [map_add, hDy, hDz, add_zero]⟩

include hD hrow hker in
/-- **Exact rows.** A map out of the total complex that vanishes for `m > 0` and augments every
row to an exact one is a quasi-isomorphism. -/
theorem quasiIso_of_exact_rows (hsurj : ∀ q, Function.Surjective (rowAugmentation D q)) :
    QuasiIso D := by
  have lift : ∀ n (b : C.X n), ∃ w, D.f n w = b := fun n b => by
    obtain ⟨v, hv⟩ := hsurj n b
    exact ⟨K.ιTotal (ComplexShape.down ℕ) n 0 n rfl v, hv⟩
  have comm : ∀ i j (w : (K.total (ComplexShape.down ℕ)).X i), C.d i j (D.f i w) =
      D.f j ((K.total (ComplexShape.down ℕ)).d i j w) :=
    fun i j w => congr($(D.comm i j) w)
  have dd : ∀ i j l (w : (K.total (ComplexShape.down ℕ)).X i),
      (K.total (ComplexShape.down ℕ)).d j l ((K.total (ComplexShape.down ℕ)).d i j w) = 0 :=
    fun i j l w => congr($((K.total (ComplexShape.down ℕ)).d_comp_d i j l) w)
  have acyclic : ∀ n (x : (K.total (ComplexShape.down ℕ)).X n),
      (K.total (ComplexShape.down ℕ)).d n (n - 1) x = 0 → D.f n x = 0 →
      ∃ y, (K.total (ComplexShape.down ℕ)).d (n + 1) n y = x ∧ D.f (n + 1) y = 0 :=
    fun n x hx hDx => exists_d_eq_of_kernel D hD hrow hker (n + 1) 0 (by omega) x hx hDx
      fun _ j hj => absurd hj (Nat.not_lt_zero j)
  rw [quasiIso_iff]
  intro n
  rw [HomologicalComplex.moduleCat_quasiIsoAt_iff D (n + 1) n (n - 1) (by simp) (by
    rcases n with _ | n <;> simp)]
  refine ⟨fun z hz => ?_, fun x b hx hb => ?_⟩
  · obtain ⟨v, hv⟩ := lift n z
    rcases n with _ | n
    · exact ⟨v, 0, by simp, by rw [map_zero, add_zero]; exact hv.symm⟩
    · obtain ⟨y, hy, hDy⟩ := acyclic n ((K.total (ComplexShape.down ℕ)).d (n + 1) n v) (dd _ _ _ v)
        (by rw [← comm, hv]; exact hz)
      refine ⟨v - y, 0, ?_, ?_⟩
      · show (K.total (ComplexShape.down ℕ)).d (n + 1) n (v - y) = 0
        rw [map_sub, hy, sub_self]
      · rw [map_sub, hv, hDy, sub_zero, map_zero, add_zero]
  · obtain ⟨v, hv⟩ := lift (n + 1) b
    obtain ⟨y, hy, -⟩ := acyclic n (x - (K.total (ComplexShape.down ℕ)).d (n + 1) n v)
      (by rw [map_sub, hx, dd, sub_zero]) (by rw [map_sub, ← comm, hv, hb, sub_self])
    exact ⟨v + y, by rw [map_add, hy, add_sub_cancel]⟩

end FieldTheoryResults.BlobGluing

end
