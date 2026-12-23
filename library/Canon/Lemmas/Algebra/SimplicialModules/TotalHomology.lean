import Canon.Lemmas.Algebra.SimplicialModules.DifferentialGroup
import Canon.Lemmas.Algebra.SimplicialModules.Total
import Mathlib.AlgebraicTopology.SimplicialObject.ChainHomotopy

/-!
# Exactness of totalizations

Levelwise exactness gives total exactness, levelwise short exact sequences let total exactness
pass to the middle term, and simplicial homotopies compatible with the differentials do nothing
on total homology.

## Main results

* `SimplicialDifferential.exact_totalMap_of_exact`, `exact_totalMap_middle`.
* `SimplicialDifferential.exists_totalMap_eq_totalHom_sub`: homotopic maps differ by boundaries on
  cycles.
-/

universe u

open CategoryTheory Opposite Simplicial DirectSum AlgebraicTopology PresheafOfModules

namespace SimplicialDifferential

variable {A : SimplicialObject CommRingCat.{u}}
  {K L K' : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)}

/-- Equal morphisms agree on the elements of each level. -/
theorem app_congr {f g : K ⟶ L} (h : f = g) (n : SimplexCategoryᵒᵖ) (z : K.obj n) :
    f.app n z = g.app n z := by
  rw [h]

/-- The map of totalizations with the sign of the level. -/
noncomputable def signedHom (f : K ⟶ L) :
    (⨁ p : ℕ, K.obj (op ⦋p⦌)) →+ ⨁ p : ℕ, L.obj (op ⦋p⦌) :=
  DirectSum.map fun p => ((-1 : ℤ) ^ p) • (f.app (op ⦋p⦌)).hom.toAddMonoidHom

/-- The components of the signed map. -/
theorem signedHom_apply (f : K ⟶ L) (x : ⨁ p : ℕ, K.obj (op ⦋p⦌)) (p : ℕ) :
    signedHom f x p = ((-1 : ℤ) ^ p) • f.app (op ⦋p⦌) (x p) := by
  simp [signedHom]

/-- A morphism that moves the differential across with an error term. -/
theorem totalHom_totalMap_eq_add (φ : K ⟶ L) (ψ : K ⟶ K') (e : K' ⟶ L) (d : K ⟶ K) (d' : L ⟶ L)
    (h : d ≫ φ = φ ≫ d' + ψ ≫ e) (x : ⨁ p : ℕ, K.obj (op ⦋p⦌)) :
    totalHom K φ (totalMap K d x) =
      totalMap L d' (totalHom K φ x) + signedHom e (totalHom K ψ x) := by
  refine DFinsupp.ext fun p => ?_
  rw [DirectSum.add_apply, totalHom_apply, totalMap_apply, totalMap_apply, signedHom_apply,
    totalHom_apply, totalHom_apply, totalHom_apply, map_add, map_zsmul, app_faceSum,
    show φ.app (op ⦋p⦌) (d.app (op ⦋p⦌) (x p)) = d'.app (op ⦋p⦌) (φ.app (op ⦋p⦌) (x p)) +
      e.app (op ⦋p⦌) (ψ.app (op ⦋p⦌) (x p)) from app_congr h _ (x p), smul_add]
  abel

/-- A degreewise short exact sequence gives exactness of the middle totalization. -/
theorem exact_totalMap_middle (f : K' ⟶ K) (g : K ⟶ L) {d₁ : K' ⟶ K'} {d : K ⟶ K} {d₃ : L ⟶ L}
    (hf : ∀ n, Function.Injective (f.app n)) (hfg : ∀ n, Function.Exact (f.app n) (g.app n))
    (hg : ∀ n, Function.Surjective (g.app n)) (h₁ : d₁ ≫ f = f ≫ d) (h₃ : d ≫ g = g ≫ d₃)
    (hd : d ≫ d = 0) (he₁ : Function.Exact (totalMap K' d₁) (totalMap K' d₁))
    (he₃ : Function.Exact (totalMap L d₃) (totalMap L d₃)) :
    Function.Exact (totalMap K d) (totalMap K d) := by
  refine exact_middle (totalHom K' f) (totalHom K g)
    ((DirectSum.map_injective _).2 fun p => hf _) ?_
    ((DirectSum.map_surjective _).2 fun p => hg _) (totalHom_totalMap K' f d₁ d h₁)
    (totalHom_totalMap K g d d₃ h₃) he₁ he₃ (totalMap_totalMap K d hd)
  classical
  intro x
  refine ⟨fun hx => ?_, ?_⟩
  · have hx' : ∀ p, ∃ a, f.app (op ⦋p⦌) a = x p := fun p =>
      (hfg _ (x p)).1 (by rw [← totalHom_apply, hx]; rfl)
    choose a ha using hx'
    refine ⟨DirectSum.mk _ x.support fun p => a p, DFinsupp.ext fun p => ?_⟩
    rw [totalHom_apply]
    by_cases hp : p ∈ x.support
    · rw [DirectSum.mk_apply_of_mem hp, ha]
    · rw [DirectSum.mk_apply_of_notMem hp, map_zero, DFinsupp.notMem_support_iff.1 hp]
  · rintro ⟨y, rfl⟩
    refine DFinsupp.ext fun p => ?_
    rw [totalHom_apply, totalHom_apply]
    exact (hfg _).apply_apply_eq_zero _

/-- Exactness on every level gives total exactness. -/
theorem exact_totalMap_of_exact (d : K ⟶ K)
    (h : ∀ n, Function.Exact (d.app n) (d.app n)) :
    Function.Exact (totalMap K d) (totalMap K d) := by
  have hd : d ≫ d = 0 := by
    ext n x
    exact (h n).apply_apply_eq_zero x
  refine exact_of_filtration _
    (fun n => ⨅ (p : ℕ) (_ : n ≤ p), (DFinsupp.evalAddMonoidHom p).ker) ?_ (fun x => ?_)
    (totalMap_totalMap K d hd) fun n x hx hDx => ?_
  · exact eq_bot_iff.2 fun x hx => AddSubgroup.mem_bot.2 <| DFinsupp.ext fun p =>
      AddSubgroup.mem_iInf.1 (AddSubgroup.mem_iInf.1 hx p) (Nat.zero_le p)
  · classical
    refine ⟨x.support.sup id + 1, ?_⟩
    simp only [AddSubgroup.mem_iInf, AddMonoidHom.mem_ker]
    intro p hp
    by_contra hne
    exact absurd (Finset.le_sup (f := id) (DFinsupp.mem_support_iff.2 hne)) (by simp; omega)
  simp only [AddSubgroup.mem_iInf, AddMonoidHom.mem_ker] at hx ⊢
  change ∀ p, n + 1 ≤ p → x p = 0 at hx
  have hcyc : ((-1 : ℤ) ^ n) • d.app (op ⦋n⦌) (x n) = 0 := by
    have h' := totalMap_apply K d x n
    rw [hDx, hx (n + 1) le_rfl, map_zero, add_zero] at h'
    exact h'.symm
  obtain ⟨w, hw⟩ := (h (op ⦋n⦌) (((-1 : ℤ) ^ n) • x n)).1 (by rw [map_zsmul, hcyc])
  refine ⟨DirectSum.of _ n w, fun p hp => ?_⟩
  change (x - totalMap K d _) p = 0
  rw [DirectSum.sub_apply, totalMap_apply,
    DirectSum.of_eq_of_ne _ _ _ (show p + 1 ≠ n by omega), map_zero, add_zero]
  rcases eq_or_lt_of_le hp with rfl | hlt
  · rw [DirectSum.of_eq_same, hw, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul,
      sub_self]
  · rw [DirectSum.of_eq_of_ne _ _ _ hlt.ne', map_zero, smul_zero, sub_zero, hx p (by omega)]

/-- On cycles, maps with a simplicial homotopy that commutes with the differentials differ by
boundaries. -/
theorem exists_totalMap_eq_totalHom_sub {f g : K ⟶ L} (d : K ⟶ K) (d' : L ⟶ L)
    (H : SimplicialObject.Homotopy ((toPresheaf _).map f) ((toPresheaf _).map g))
    (hH : ∀ (n : ℕ) (i : Fin (n + 1)) x,
      H.h i (d.app (op ⦋n⦌) x) = d'.app (op ⦋n + 1⦌) (H.h i x))
    (x : ⨁ p : ℕ, K.obj (op ⦋p⦌)) (hx : totalMap K d x = 0) :
    ∃ y, totalMap L d' y = totalHom K f x - totalHom K g x := by
  let k : ∀ p, K.obj (op ⦋p⦌) →+ L.obj (op ⦋p + 1⦌) := fun p =>
    (SimplicialObject.Homotopy.ToChainHomotopy.hom H p (p + 1)).hom
  let h : ∀ (p : ℕ) (i : Fin (p + 1)), K.obj (op ⦋p⦌) →+ L.obj (op ⦋p + 1⦌) :=
    fun p i => (H.h i).hom
  have hh : ∀ p i z, h p i (d.app (op ⦋p⦌) z) = d'.app (op ⦋p + 1⦌) (h p i z) := hH
  have hsum : ∀ (p : ℕ) (z : K.obj (op ⦋p⦌)),
      k p z = -∑ i : Fin (p + 1), ((-1 : ℤ) ^ (i : ℕ)) • h p i z := fun p z => by
    rw [show k p = -∑ i : Fin (p + 1), ((-1 : ℤ) ^ (i : ℕ)) • (H.h i).hom from
      (congrArg AddCommGrpCat.homAddEquiv
        (SimplicialObject.Homotopy.ToChainHomotopy.hom_eq H p)).trans ((map_neg _ _).trans
          (congrArg Neg.neg ((map_sum AddCommGrpCat.homAddEquiv _ _).trans
            (Finset.sum_congr rfl fun i _ => rfl))))]
    exact (AddMonoidHom.neg_apply _ _).trans (congrArg Neg.neg
      (AddMonoidHom.finsetSum_apply (fun i : Fin (p + 1) =>
        ((-1 : ℤ) ^ (i : ℕ)) • (H.h i).hom) _ z))
  have hk : ∀ p z, k p (d.app (op ⦋p⦌) z) = d'.app (op ⦋p + 1⦌) (k p z) := fun p z => by
    rw [hsum, hsum, map_neg, map_sum]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ =>
      (congrArg _ (hh p i z)).trans (map_zsmul _ _ _).symm)
  let T : (⨁ p : ℕ, K.obj (op ⦋p⦌)) →+ ⨁ p : ℕ, L.obj (op ⦋p⦌) :=
    DirectSum.toAddMonoid fun p => (DirectSum.of _ (p + 1)).comp (k p)
  suffices key : ∀ z, totalMap L d' (T z) + T (totalMap K d z) = totalHom K f z - totalHom K g z by
    exact ⟨T x, by rw [← key x, hx, map_zero, add_zero]⟩
  have hT : ∀ z, T z 0 = 0 ∧ ∀ q, T z (q + 1) = k q (z q) := fun z => by
    induction z using DirectSum.induction_on with
    | zero => simp
    | add a b ha hb =>
      exact ⟨by rw [map_add, DirectSum.add_apply, ha.1, hb.1, add_zero],
        fun q => by rw [map_add, DirectSum.add_apply, DirectSum.add_apply, ha.2, hb.2, map_add]⟩
    | of p z =>
      simp only [T, DirectSum.toAddMonoid_of, AddMonoidHom.comp_apply]
      refine ⟨DirectSum.of_eq_of_ne _ _ _ (Nat.succ_ne_zero p).symm, fun q => ?_⟩
      rcases eq_or_ne q p with rfl | hne
      · simp
      · simp [DirectSum.of_eq_of_ne _ _ _ hne,
          DirectSum.of_eq_of_ne _ _ _ (show q + 1 ≠ p + 1 by omega)]
  intro z
  refine DFinsupp.ext fun p => ?_
  have hc := ConcreteCategory.congr_hom (H.toChainHomotopy.comm p) (z p)
  rw [DirectSum.add_apply, DirectSum.sub_apply, totalMap_apply, totalHom_apply, totalHom_apply,
    (hT z).2 p]
  cases p with
  | zero =>
    rw [prevD_eq (j' := 1) (w := by simp), dNext_eq_zero _ _ (by simp), zero_add] at hc
    have hc' : f.app (op ⦋0⦌) (z 0) = faceSum L 0 (k 0 (z 0)) + g.app (op ⦋0⦌) (z 0) := by
      simpa [faceSum_eq_objD, k, SimplicialObject.Homotopy.toChainHomotopy,
        -SimplicialObject.Homotopy.ToChainHomotopy.hom_eq] using! hc
    rw [hc', (hT z).1, (hT (totalMap K d z)).1, map_zero, smul_zero, zero_add, add_zero,
      add_sub_cancel_right]
  | succ q =>
    rw [dNext_eq (i' := q) (w := by simp), prevD_eq (j' := q + 2) (w := by simp)] at hc
    have hc' : f.app (op ⦋q + 1⦌) (z (q + 1)) = k q (faceSum K q (z (q + 1))) +
        faceSum L (q + 1) (k (q + 1) (z (q + 1))) + g.app (op ⦋q + 1⦌) (z (q + 1)) := by
      simpa [faceSum_eq_objD, k, SimplicialObject.Homotopy.toChainHomotopy,
        -SimplicialObject.Homotopy.ToChainHomotopy.hom_eq] using! hc
    rw [hc', (hT z).2 q, (hT (totalMap K d z)).2 q, totalMap_apply, map_add, map_zsmul, hk,
      add_sub_cancel_right, pow_succ, mul_neg_one, neg_smul]
    abel

end SimplicialDifferential
