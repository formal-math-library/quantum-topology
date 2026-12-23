import Canon.Lemmas.Algebra.Homology.AlternatingCech.Basic
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex

/-!
# Cochains between total alternating Čech complexes

A family of cochains of degree `k` between the values of two systems, natural in the subset,
induces a cochain between the total complexes, with the sign `(-1) ^ (k * (1 - #s))` at `s`.  The
construction commutes with the differential of cochains and with composition, so homotopies,
mapping cones and shifts pass to total complexes.

## Main results

* `CategoryTheory.AlternatingCech.totalCochain`: the induced cochain.
* `CategoryTheory.AlternatingCech.δ_totalCochain`, `totalCochain_comp`: the two compatibilities.
-/

universe w v u

open CategoryTheory Limits CochainComplex.HomComplex

noncomputable section

namespace CategoryTheory.AlternatingCech

variable {ι : Type w} [LinearOrder ι] {A : Type u} [Category.{v} A] [Preadditive A]
  [HasFiniteProducts A] {F G H : Finset ι ⥤ CochainComplex A ℤ} {U : Finset (Finset ι)}

/-- The sign at `s` of a cochain of degree `k`. -/
def cochainSign (k : ℤ) (s : Finset ι) : ℤ := ((k * (1 - (s.card : ℤ))).negOnePow : ℤ)

omit [LinearOrder ι] in
lemma cochainSign_zero (s : Finset ι) : cochainSign 0 s = 1 := by simp [cochainSign]

omit [LinearOrder ι] in
lemma cochainSign_add (k l : ℤ) (s : Finset ι) :
    cochainSign (k + l) s = cochainSign k s * cochainSign l s := by
  rw [cochainSign, cochainSign, cochainSign, add_mul, Int.negOnePow_add, Units.val_mul]

omit [LinearOrder ι] in
lemma cochainSign_one (s : Finset ι) : cochainSign 1 s = levelSign s := by
  simp [cochainSign, levelSign]

lemma cochainSign_erase {s : Finset ι} {i : ι} (hi : i ∈ s) (k : ℤ) :
    cochainSign k (s.erase i) = cochainSign k s * (k.negOnePow : ℤ) := by
  have h : ((s.erase i).card : ℤ) = s.card - 1 := by
    have := Finset.card_erase_add_one hi
    omega
  rw [cochainSign, cochainSign, h, ← Units.val_mul, ← Int.negOnePow_add]
  congr 2
  ring

/-- A family of cochains between the values of two systems commutes with the transition maps. -/
def IsNaturalFamily {k : ℤ} (z : ∀ s, Cochain (F.obj s) (G.obj s) k) : Prop :=
  ∀ ⦃s t : Finset ι⦄ (h : s ⊆ t) (p q : ℤ) (hpq : p + k = q),
    (FinsetComplex.trans F h).f p ≫ (z t).v p q hpq =
      (z s).v p q hpq ≫ (FinsetComplex.trans G h).f q

/-- The component from degree `n` to degree `m` of the induced cochain. -/
def cochainHom {k : ℤ} (z : ∀ s, Cochain (F.obj s) (G.obj s) k) (n m : ℤ) (_ : n + k = m) :
    obj F U n ⟶ obj G U m :=
  liftHom m fun s q ↦
    cochainSign k s • (proj F U n s (q - k) ≫ (z s).v (q - k) q (by omega))

/-- The cochain between total complexes induced by a family of cochains. -/
def totalCochain (hU : IsUpperFamily U) {k : ℤ} (z : ∀ s, Cochain (F.obj s) (G.obj s) k) :
    Cochain ((totalFunctor hU).obj F) ((totalFunctor hU).obj G) k :=
  Cochain.mk (cochainHom z)

lemma cochainHom_proj {k : ℤ} (z : ∀ s, Cochain (F.obj s) (G.obj s) k) (n m : ℤ)
    (hnm : n + k = m) (s : Finset ι) (q : ℤ) :
    cochainHom (U := U) z n m hnm ≫ proj G U m s q =
      cochainSign k s • (proj F U n s (q - k) ≫ (z s).v (q - k) q (by omega)) := by
  refine liftHom_proj_of _ (fun s q h ↦ ?_) s q
  rw [proj_eq_zero fun h' ↦ h ⟨h'.1, by omega⟩, zero_comp, smul_zero]

variable (hU : IsUpperFamily U)

lemma proj_comp_v_congr {k : ℤ} {n : ℤ} {s : Finset ι} {K : CochainComplex A ℤ}
    (z : Cochain (F.obj s) K k) {p p' q : ℤ} (e : p = p') (hp : p + k = q) :
    proj F U n s p ≫ z.v p q hp = proj F U n s p' ≫ z.v p' q (e ▸ hp) := by
  subst e
  rfl

/-- The induced cochain of a family with naturality commutes with the differential. -/
lemma δ_totalCochain {k l : ℤ} (hkl : k + 1 = l) (z : ∀ s, Cochain (F.obj s) (G.obj s) k)
    (hz : IsNaturalFamily z) :
    δ k l (totalCochain hU z) = totalCochain hU fun s ↦ δ k l (z s) := by
  ext n m hnm
  refine hom_ext fun s _ q _ ↦ ?_
  rw [δ_v k l hkl _ n m hnm (m - 1) (n + 1) rfl rfl]
  have hd : d G U (m - 1) m ≫ proj G U m s q = dComp G U (m - 1) s q := by
    have h := d_proj (G := G) hU (m - 1) s q
    rwa [show m - 1 + 1 = m by omega] at h
  change (cochainHom (U := U) z n (m - 1) (by omega) ≫
      d G U (m - 1) m + l.negOnePow • d F U n (n + 1) ≫
        cochainHom (U := U) z (n + 1) m (by omega)) ≫ proj G U m s q =
      cochainHom (U := U) (fun s ↦ δ k l (z s)) n m hnm ≫ proj G U m s q
  rw [cochainHom_proj (fun s ↦ δ k l (z s))]
  rw [Preadditive.add_comp, Linear.units_smul_comp, Category.assoc, Category.assoc, hd,
    cochainHom_proj, Preadditive.comp_zsmul, ← Category.assoc (d F U n (n + 1)),
    d_proj hU, dComp, dComp, Preadditive.comp_add, Preadditive.comp_sum, Preadditive.add_comp,
    Preadditive.sum_comp, Preadditive.comp_zsmul, smul_add, smul_add, Finset.smul_sum,
    Finset.smul_sum, δ_v k l hkl _ (q - l) q (by omega) (q - 1) (q - k) rfl (by omega),
    Preadditive.comp_add, Linear.comp_units_smul, smul_add]
  simp only [Preadditive.comp_zsmul, ← Category.assoc, cochainHom_proj,
    Preadditive.zsmul_comp, smul_smul, Units.smul_def]
  have hsum : ∀ i ∈ s,
      (FinsetComplex.sign i s * cochainSign k (s.erase i)) •
          ((proj F U n (s.erase i) (q - k) ≫ (z (s.erase i)).v (q - k) q (by omega)) ≫
            (FinsetComplex.trans G (Finset.erase_subset i s)).f q) +
        ((l.negOnePow : ℤ) * (cochainSign k s * FinsetComplex.sign i s)) •
          ((proj F U n (s.erase i) (q - k) ≫
            (FinsetComplex.trans F (Finset.erase_subset i s)).f (q - k)) ≫
              (z s).v (q - k) q (by omega)) = 0 := by
    intro i hi
    rw [Category.assoc, Category.assoc, hz, ← add_smul, cochainSign_erase hi k, ← hkl,
      Int.negOnePow_succ, Units.val_neg]
    convert zero_smul ℤ _
    ring
  rw [add_add_add_comm, ← Finset.sum_add_distrib, Finset.sum_eq_zero hsum, zero_add,
    show cochainSign l s = cochainSign k s * levelSign s by
      rw [← hkl, cochainSign_add, cochainSign_one]]
  have e₁ : proj F U n s (q - 1 - k) ≫ (z s).v (q - 1 - k) (q - 1) (by omega) =
      proj F U n s (q - l) ≫ (z s).v (q - l) (q - 1) (by omega) :=
    proj_comp_v_congr _ (by omega) _
  have e₂ : proj F U n s (q - k - 1) ≫ (F.obj s).d (q - k - 1) (q - k) =
      proj F U n s (q - l) ≫ (F.obj s).d (q - l) (q - k) := by
    rw [show q - k - 1 = q - l by omega]
  rw [e₁, e₂]
  simp only [Category.assoc]
  congr 1 <;> congr 1 <;> ring

/-- The induced cochains compose. -/
lemma totalCochain_comp {k l m : ℤ} (h : k + l = m) (z : ∀ s, Cochain (F.obj s) (G.obj s) k)
    (z' : ∀ s, Cochain (G.obj s) (H.obj s) l) :
    (totalCochain hU z).comp (totalCochain hU z') h =
      totalCochain hU fun s ↦ (z s).comp (z' s) h := by
  ext n n' hn
  refine hom_ext fun s _ q _ ↦ ?_
  rw [Cochain.comp_v _ _ h n (n + k) n' rfl (by omega)]
  change (cochainHom (U := U) z n (n + k) rfl ≫
    cochainHom (U := U) z' (n + k) n' (by omega)) ≫ proj H U n' s q =
      cochainHom (U := U) (fun s ↦ (z s).comp (z' s) h) n n' hn ≫ proj H U n' s q
  rw [cochainHom_proj (fun s ↦ (z s).comp (z' s) h),
    Cochain.comp_v _ _ h (q - m) (q - l) q (by omega) (by omega)]
  rw [Category.assoc, cochainHom_proj, Preadditive.comp_zsmul, ← Category.assoc,
    cochainHom_proj, Preadditive.zsmul_comp, smul_smul,
    show cochainSign m s = cochainSign l s * cochainSign k s by
      rw [← h, cochainSign_add, mul_comm],
    ← Category.assoc (proj F U n s (q - m)),
    proj_comp_v_congr (z s) (show q - l - k = q - m by omega)]

/-- A map of systems induces the degree zero cochain of the induced map. -/
lemma totalCochain_ofHom (α : F ⟶ G) :
    totalCochain hU (fun s ↦ Cochain.ofHom (α.app s)) =
      Cochain.ofHom ((totalFunctor hU).map α) := by
  ext n
  refine hom_ext fun s _ q _ ↦ ?_
  rw [Cochain.ofHom_v]
  change cochainHom (U := U) (fun s ↦ Cochain.ofHom (α.app s)) n n (add_zero n) ≫
    proj G U n s q = mapObj U α n ≫ proj G U n s q
  rw [cochainHom_proj, mapObj_proj, cochainSign_zero, one_smul]
  rw [proj_comp_v_congr (p' := q) _ (sub_zero q), Cochain.ofHom_v]

lemma totalCochain_add {k : ℤ} (z z' : ∀ s, Cochain (F.obj s) (G.obj s) k) :
    totalCochain hU (fun s ↦ z s + z' s) = totalCochain hU z + totalCochain hU z' := by
  ext n m hnm
  refine hom_ext fun s _ q _ ↦ ?_
  change cochainHom (U := U) (fun s ↦ z s + z' s) n m hnm ≫ proj G U m s q =
    (cochainHom (U := U) z n m hnm + cochainHom (U := U) z' n m hnm) ≫ proj G U m s q
  rw [cochainHom_proj, Preadditive.add_comp, cochainHom_proj,
    cochainHom_proj,
    Cochain.add_v, Preadditive.comp_add, smul_add]

lemma totalCochain_zero {k : ℤ} :
    totalCochain hU (fun s ↦ (0 : Cochain (F.obj s) (G.obj s) k)) = 0 := by
  ext n m hnm
  refine hom_ext fun s _ q _ ↦ ?_
  change cochainHom (U := U) (fun s ↦ (0 : Cochain (F.obj s) (G.obj s) k)) n m hnm ≫
      proj G U m s q =
    (0 : obj F U n ⟶ obj G U m) ≫ proj G U m s q
  rw [cochainHom_proj, Cochain.zero_v, comp_zero, smul_zero, zero_comp]

lemma totalCochain_neg {k : ℤ} (z : ∀ s, Cochain (F.obj s) (G.obj s) k) :
    totalCochain hU (fun s ↦ -z s) = -totalCochain hU z := by
  rw [eq_neg_iff_add_eq_zero, ← totalCochain_add]
  simp only [neg_add_cancel, totalCochain_zero]

end CategoryTheory.AlternatingCech
