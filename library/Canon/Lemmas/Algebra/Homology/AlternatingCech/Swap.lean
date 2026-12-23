import Canon.Lemmas.Algebra.Homology.AlternatingCech.Basic

/-!
# Iterated alternating Čech complexes

For a system of complexes indexed by two families of subsets, the total complex in the first
index of the total complexes in the second is isomorphic to that in the other order, by the sign
`(-1) ^ ((1 - #s) * (1 - #t))` at `(s, t)`.

## Main results

* `CategoryTheory.AlternatingCech.swapIso`: the isomorphism.
* `CategoryTheory.AlternatingCech.swapIso_naturality`: it is natural.
-/

universe w w' v u

open CategoryTheory Limits

noncomputable section

namespace CategoryTheory.AlternatingCech

variable {ι : Type w} {κ : Type w'} [LinearOrder ι] [LinearOrder κ] {A : Type u} [Category.{v} A]
  [Preadditive A] [HasFiniteProducts A]

/-- The sign of exchanging the two indices. -/
def swapSign (s : Finset ι) (t : Finset κ) : ℤ :=
  ((((1 : ℤ) - s.card) * (1 - t.card)).negOnePow : ℤ)

omit [LinearOrder ι] [LinearOrder κ] in
lemma swapSign_comm (s : Finset ι) (t : Finset κ) : swapSign t s = swapSign s t := by
  rw [swapSign, swapSign, mul_comm]

omit [LinearOrder ι] [LinearOrder κ] in
lemma swapSign_mul_self (s : Finset ι) (t : Finset κ) : swapSign s t * swapSign s t = 1 :=
  Int.units_coe_mul_self _

omit [LinearOrder κ] in
lemma swapSign_erase {s : Finset ι} {i : ι} (hi : i ∈ s) (t : Finset κ) :
    swapSign (s.erase i) t = swapSign s t * levelSign t := by
  have h : ((s.erase i).card : ℤ) = s.card - 1 := by
    have := Finset.card_erase_add_one hi
    omega
  rw [swapSign, swapSign, levelSign, h, ← Units.val_mul, ← Int.negOnePow_add]
  congr 2
  ring

variable (K : Finset ι ⥤ Finset κ ⥤ CochainComplex A ℤ) {U : Finset (Finset ι)}
  {V : Finset (Finset κ)} (hU : IsUpperFamily U) (hV : IsUpperFamily V)

/-- The projection of the iterated complex to the inner complex at `s` in degree `p`. -/
def outerProj (n : ℤ) (s : Finset ι) (p : ℤ) :
    obj (K ⋙ totalFunctor hV) U n ⟶ obj (K.obj s) V p :=
  proj (K ⋙ totalFunctor hV) U n s p

/-- The projection of the iterated complex to the part of degree `q` at `(s, t)`. -/
def pairProj (n : ℤ) (s : Finset ι) (t : Finset κ) (q : ℤ) :
    obj (K ⋙ totalFunctor hV) U n ⟶ ((K.obj s).obj t).X q :=
  outerProj K hV n s (q + t.card - 1) ≫ proj (K.obj s) V (q + t.card - 1) t q

lemma pairProj_eq_zero {n : ℤ} {s : Finset ι} {t : Finset κ} {q : ℤ}
    (h : ¬(s ∈ U ∧ t ∈ V ∧ q + (s.card : ℤ) + t.card = n + 2)) :
    pairProj (U := U) K hV n s t q = 0 := by
  by_cases hs : s ∈ U ∧ q + (t.card : ℤ) - 1 + s.card = n + 1
  · rw [pairProj, proj_eq_zero (s := t) fun ht ↦ h ⟨hs.1, ht.1, by omega⟩]
    exact comp_zero
  · rw [pairProj, show outerProj (U := U) K hV n s (q + t.card - 1) = 0 from proj_eq_zero hs,
      zero_comp]

lemma hom_ext₂ {Z : A} {n : ℤ} {f g : Z ⟶ obj (K ⋙ totalFunctor hV) U n}
    (h : ∀ s ∈ U, ∀ t ∈ V, ∀ q : ℤ, q + (s.card : ℤ) + t.card = n + 2 →
      f ≫ pairProj K hV n s t q = g ≫ pairProj K hV n s t q) : f = g := by
  refine hom_ext fun s hs p hp ↦ hom_ext (G := K.obj s) fun t ht q hq ↦ ?_
  obtain rfl : p = q + t.card - 1 := by omega
  change (f ≫ outerProj K hV n s _) ≫ _ = (g ≫ outerProj K hV n s _) ≫ _
  rw [Category.assoc, Category.assoc]
  exact h s hs t ht q (by omega)

include hU in
lemma d_pairProj (n : ℤ) (s : Finset ι) (t : Finset κ) (q : ℤ) :
    d (K ⋙ totalFunctor hV) U n (n + 1) ≫ pairProj K hV (n + 1) s t q =
      (∑ i ∈ s, FinsetComplex.sign i s • (pairProj K hV n (s.erase i) t q ≫
        ((FinsetComplex.trans K (Finset.erase_subset i s)).app t).f q)) +
      levelSign s • ((∑ k ∈ t, FinsetComplex.sign k t • (pairProj K hV n s (t.erase k) q ≫
        (FinsetComplex.trans (K.obj s) (Finset.erase_subset k t)).f q)) +
        levelSign t • (pairProj K hV n s t (q - 1) ≫ ((K.obj s).obj t).d (q - 1) q)) := by
  have houter : d (K ⋙ totalFunctor hV) U n (n + 1) ≫ outerProj K hV (n + 1) s (q + t.card - 1) =
      (∑ i ∈ s, FinsetComplex.sign i s • (outerProj K hV n (s.erase i) (q + t.card - 1) ≫
        mapObj V (FinsetComplex.trans K (Finset.erase_subset i s)) (q + t.card - 1))) +
      levelSign s • (outerProj K hV n s (q + t.card - 1 - 1) ≫
        d (K.obj s) V (q + t.card - 1 - 1) (q + t.card - 1)) :=
    d_proj hU n s _
  rw [pairProj, ← Category.assoc, houter, Preadditive.add_comp, Preadditive.sum_comp,
    Preadditive.zsmul_comp]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Preadditive.zsmul_comp, Category.assoc, mapObj_proj, pairProj, Category.assoc]
  · congr 1
    have hd : d (K.obj s) V (q + t.card - 1 - 1) (q + t.card - 1) ≫
        proj (K.obj s) V (q + t.card - 1) t q = dComp (K.obj s) V (q + t.card - 1 - 1) t q := by
      have h := d_proj (G := K.obj s) hV (q + t.card - 1 - 1) t q
      rwa [show q + (t.card : ℤ) - 1 - 1 + 1 = q + t.card - 1 by omega] at h
    rw [Category.assoc, hd, dComp, Preadditive.comp_add, Preadditive.comp_sum,
      Preadditive.comp_zsmul]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Preadditive.comp_zsmul, ← Category.assoc, pairProj,
        show q + ((t.erase k).card : ℤ) - 1 = q + t.card - 1 - 1 by
          have := Finset.card_erase_add_one hk
          omega]
    · rw [← Category.assoc, pairProj, show q - 1 + (t.card : ℤ) - 1 = q + t.card - 1 - 1 by omega]

/-- The exchange in degree `n`. -/
def swapHom (n : ℤ) :
    obj (K ⋙ totalFunctor hV) U n ⟶ obj (K.flip ⋙ totalFunctor hU) V n :=
  liftHom (G := K.flip ⋙ totalFunctor hU) n fun t r ↦
    liftHom (G := K.flip.obj t) (U := U) r fun s q ↦ swapSign s t • pairProj K hV n s t q

lemma swapHom_pairProj (n : ℤ) (t : Finset κ) (s : Finset ι) (q : ℤ) :
    swapHom K hU hV n ≫ pairProj (U := V) K.flip hU n t s q =
      swapSign s t • pairProj K hV n s t q := by
  by_cases h : s ∈ U ∧ t ∈ V ∧ q + (s.card : ℤ) + t.card = n + 2
  · have h₁ : swapHom K hU hV n ≫ outerProj K.flip hU n t (q + s.card - 1) =
        liftHom (G := K.flip.obj t) (U := U) (q + s.card - 1)
          (fun s q ↦ swapSign s t • pairProj K hV n s t q) :=
      liftHom_proj _ h.2.1 (by omega)
    rw [pairProj, ← Category.assoc, h₁]
    exact liftHom_proj _ h.1 (by omega)
  · rw [pairProj_eq_zero K hV h, smul_zero,
      pairProj_eq_zero K.flip hU fun h' ↦ h ⟨h'.2.1, h'.1, by omega⟩, comp_zero]

lemma swapHom_comm (n : ℤ) :
    swapHom K hU hV n ≫ d (K.flip ⋙ totalFunctor hU) V n (n + 1) =
      d (K ⋙ totalFunctor hV) U n (n + 1) ≫ swapHom K hU hV (n + 1) := by
  refine hom_ext₂ K.flip hU fun t _ s _ q _ ↦ ?_
  rw [Category.assoc, Category.assoc, swapHom_pairProj, d_pairProj K.flip hV hU,
    Preadditive.comp_zsmul, d_pairProj K hU hV, Preadditive.comp_add, Preadditive.comp_sum,
    Preadditive.comp_zsmul, Preadditive.comp_add, Preadditive.comp_sum, Preadditive.comp_zsmul]
  simp only [Preadditive.comp_zsmul, ← Category.assoc, swapHom_pairProj,
    Preadditive.zsmul_comp, smul_add, Finset.smul_sum, smul_smul]
  rw [add_left_comm]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i hi ↦ ?_)
    (congrArg₂ (· + ·) (Finset.sum_congr rfl fun k hk ↦ ?_) ?_)
  · rw [swapSign_erase hi t]
    congr 1
    linear_combination (FinsetComplex.sign i s * swapSign s t) * levelSign_mul_self t
  · rw [← swapSign_comm s (t.erase k), swapSign_erase hk s, swapSign_comm s t]
    congr 1
    ring
  · congr 1
    ring

/-- **The two orders of iterating alternating Čech complexes agree.** -/
def swapIso : (totalFunctor hU).obj (K ⋙ totalFunctor hV) ≅
    (totalFunctor hV).obj (K.flip ⋙ totalFunctor hU) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦
      { hom := swapHom K hU hV n
        inv := swapHom K.flip hV hU n
        hom_inv_id := hom_ext₂ K hV fun s _ t _ q _ ↦ by
          change ((swapHom K hU hV n ≫ swapHom K.flip hV hU n :
            obj (K ⋙ totalFunctor hV) U n ⟶ obj (K.flip.flip ⋙ totalFunctor hV) U n)) ≫
              pairProj (U := U) K.flip.flip hV n s t q = 𝟙 _ ≫ pairProj (U := U) K hV n s t q
          rw [Category.assoc]
          rw [swapHom_pairProj K.flip hV hU n s t q]
          rw [Preadditive.comp_zsmul, swapHom_pairProj, smul_smul, swapSign_comm,
            swapSign_mul_self, one_smul]
          exact (Category.id_comp _).symm
        inv_hom_id := hom_ext₂ K.flip hU fun t _ s _ q _ ↦ by
          change ((swapHom K.flip hV hU n ≫ (swapHom K hU hV n :
            obj (K.flip.flip ⋙ totalFunctor hV) U n ⟶ obj (K.flip ⋙ totalFunctor hU) V n) :
              obj (K.flip ⋙ totalFunctor hU) V n ⟶ obj (K.flip ⋙ totalFunctor hU) V n)) ≫
              pairProj (U := V) K.flip hU n t s q = 𝟙 _ ≫ pairProj (U := V) K.flip hU n t s q
          rw [Category.assoc, swapHom_pairProj, Preadditive.comp_zsmul]
          erw [swapHom_pairProj K.flip hV hU n s t q]
          rw [smul_smul, swapSign_comm, swapSign_mul_self, one_smul]
          exact (Category.id_comp _).symm })
    fun n m hnm ↦ by
      obtain rfl : n + 1 = m := hnm
      exact swapHom_comm K hU hV n

variable {K} {K' : Finset ι ⥤ Finset κ ⥤ CochainComplex A ℤ}

lemma mapObj_pairProj (α : K ⟶ K') (n : ℤ) (s : Finset ι) (t : Finset κ) (q : ℤ) :
    mapObj U (Functor.whiskerRight α (totalFunctor hV)) n ≫ pairProj K' hV n s t q =
      pairProj K hV n s t q ≫ ((α.app s).app t).f q := by
  have h₁ : mapObj U (Functor.whiskerRight α (totalFunctor hV)) n ≫
      outerProj K' hV n s (q + t.card - 1) =
        outerProj K hV n s (q + t.card - 1) ≫ mapObj V (α.app s) (q + t.card - 1) :=
    mapObj_proj _ _ _ _
  rw [pairProj, pairProj, ← Category.assoc, h₁, Category.assoc, mapObj_proj, Category.assoc]

lemma swapIso_naturality (α : K ⟶ K') :
    (totalFunctor hU).map (Functor.whiskerRight α (totalFunctor hV)) ≫ (swapIso K' hU hV).hom =
      (swapIso K hU hV).hom ≫ (totalFunctor hV).map
        (Functor.whiskerRight ((flipFunctor _ _ _).map α) (totalFunctor hU)) := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ hom_ext₂ K'.flip hU fun t _ s _ q _ ↦ ?_
  change (mapObj U (Functor.whiskerRight α (totalFunctor hV)) n ≫ swapHom K' hU hV n) ≫ _ =
    (swapHom K hU hV n ≫ mapObj V
      (Functor.whiskerRight ((flipFunctor _ _ _).map α) (totalFunctor hU)) n) ≫ _
  rw [Category.assoc, swapHom_pairProj, Category.assoc, Preadditive.comp_zsmul,
    mapObj_pairProj hV α]
  erw [mapObj_pairProj hU ((flipFunctor _ _ _).map α)]
  exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (swapHom_pairProj K hU hV n t s q)).trans
    (Preadditive.zsmul_comp _ _ _))).symm

end CategoryTheory.AlternatingCech
