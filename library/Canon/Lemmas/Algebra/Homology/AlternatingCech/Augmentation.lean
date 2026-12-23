import Canon.Lemmas.Algebra.Homology.AlternatingCech.Basic
import Mathlib.Algebra.Homology.Homotopy

/-!
# A contracting index of an alternating Čech complex

The Čech complex of a diagram of complexes receives the value at the empty set.  If one index `j`
has all transition maps `G s ⟶ G (insert j s)` invertible, as when the member `j` of a cover
contains the whole space, this augmentation is a homotopy equivalence.

## Main results

* `CategoryTheory.AlternatingCech.augmentation`: the map from the value at the empty set.
* `CategoryTheory.AlternatingCech.contractionEquiv`: it is a homotopy equivalence if one index
  contracts.
-/

universe w v u

open CategoryTheory Limits

noncomputable section

namespace CategoryTheory.AlternatingCech

variable {ι : Type w} [LinearOrder ι] [Fintype ι] {A : Type u} [Category.{v} A] [Preadditive A]
  [HasFiniteProducts A] (G : Finset ι ⥤ CochainComplex A ℤ)

omit [LinearOrder ι] in
lemma mem_nonemptyFamily {s : Finset ι} : s ∈ nonemptyFamily ι ↔ s.Nonempty := by simp

/-- The component of the augmentation at `(s, p)`. -/
def augComp (n : ℤ) (s : Finset ι) (p : ℤ) : (G.obj ∅).X n ⟶ (G.obj s).X p :=
  if h : s.card = 1 ∧ p = n then
    ((G.obj ∅).XIsoOfEq h.2.symm).hom ≫ (FinsetComplex.trans G (Finset.empty_subset s)).f p
  else 0

omit [Fintype ι] [LinearOrder ι] [HasFiniteProducts A] in
lemma augComp_of_card_one {n : ℤ} {s : Finset ι} (hs : s.card = 1) :
    augComp G n s n = (FinsetComplex.trans G (Finset.empty_subset s)).f n := by
  simp [augComp, hs]

omit [Fintype ι] [LinearOrder ι] [HasFiniteProducts A] in
lemma augComp_eq_zero {n : ℤ} {s : Finset ι} {p : ℤ} (h : ¬(s.card = 1 ∧ p = n)) :
    augComp G n s p = 0 := dif_neg h

/-- The augmentation in degree `n`. -/
def augHom (n : ℤ) : (G.obj ∅).X n ⟶ obj G (nonemptyFamily ι) n :=
  Pi.lift fun s ↦ augComp G n s.1 (n + 1 - (s.1.card : ℤ))

lemma augHom_proj (n : ℤ) (s : Finset ι) (p : ℤ) :
    augHom G n ≫ proj G (nonemptyFamily ι) n s p = augComp G n s p := by
  refine liftHom_proj_of (augComp G n) (fun s p h ↦ augComp_eq_zero G fun h' ↦ h ?_) s p
  exact ⟨mem_nonemptyFamily.2 (Finset.card_pos.1 (by omega)), by omega⟩

lemma augHom_comm (n : ℤ) :
    augHom G n ≫ d G (nonemptyFamily ι) n (n + 1) =
      (G.obj ∅).d n (n + 1) ≫ augHom G (n + 1) := by
  refine hom_ext fun t ht p hp ↦ ?_
  rw [Category.assoc, d_proj (isUpperFamily_nonemptyFamily ι), Category.assoc, augHom_proj,
    dComp, Preadditive.comp_add, Preadditive.comp_sum, Preadditive.comp_zsmul, ← Category.assoc,
    augHom_proj]
  simp only [Preadditive.comp_zsmul, ← Category.assoc, augHom_proj]
  rcases Nat.lt_trichotomy t.card 1 with h | h | h
  · exact absurd (Finset.card_pos.2 (mem_nonemptyFamily.1 ht)) (by omega)
  · obtain rfl : p = n + 1 := by omega
    rw [Finset.sum_eq_zero fun i hi ↦ by
      rw [augComp_eq_zero G (by simp [Finset.card_erase_of_mem hi, h]), zero_comp, smul_zero],
      zero_add, show n + 1 - 1 = n by omega, augComp_of_card_one G h, augComp_of_card_one G h,
      show levelSign t = 1 by simp [levelSign, h], one_smul,
      (FinsetComplex.trans G (Finset.empty_subset t)).comm]
  · rw [augComp_eq_zero G (s := t) (p := p - 1) (by omega), zero_comp, smul_zero, add_zero,
      augComp_eq_zero G (s := t) (p := p) (by omega), comp_zero]
    by_cases h₂ : t.card = 2
    · obtain rfl : p = n := by omega
      obtain ⟨a, b, hab, rfl⟩ : ∃ a b, a < b ∧ t = {a, b} := by
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h₂
        rcases lt_or_gt_of_ne hxy with h | h
        · exact ⟨x, y, h, rfl⟩
        · exact ⟨y, x, h, Finset.pair_comm x y⟩
      rw [Finset.sum_pair hab.ne,
        augComp_of_card_one G (by rw [Finset.card_erase_of_mem (by simp), h₂]),
        augComp_of_card_one G (by rw [Finset.card_erase_of_mem (by simp), h₂]),
        ← HomologicalComplex.comp_f, ← HomologicalComplex.comp_f, FinsetComplex.trans_comp,
        FinsetComplex.trans_comp, ← add_smul]
      convert zero_smul ℤ _
      simp [FinsetComplex.sign, Finset.filter_insert, Finset.filter_singleton, hab,
        lt_asymm hab]
    · exact Finset.sum_eq_zero fun i hi ↦ by
        rw [augComp_eq_zero G (by simp [Finset.card_erase_of_mem hi]; omega), zero_comp, smul_zero]

/-- The augmentation of the Čech complex by the value at the empty set. -/
def augmentation : G.obj ∅ ⟶ (cech ι A).obj G where
  f := augHom G
  comm' n m h := by
    obtain rfl : n + 1 = m := h
    exact augHom_comm G n

@[simp] lemma augmentation_f (n : ℤ) : (augmentation G).f n = augHom G n := rfl

variable (j : ι) [∀ s, IsIso (FinsetComplex.trans G (Finset.subset_insert j s))]

/-- The inverse of the augmentation in degree `n`. -/
def retractHom (n : ℤ) : obj G (nonemptyFamily ι) n ⟶ (G.obj ∅).X n :=
  proj G (nonemptyFamily ι) n (insert j ∅) n ≫
    (inv (FinsetComplex.trans G (Finset.subset_insert j ∅))).f n

lemma retractHom_comm (n : ℤ) :
    retractHom G j n ≫ (G.obj ∅).d n (n + 1) =
      d G (nonemptyFamily ι) n (n + 1) ≫ retractHom G j (n + 1) := by
  have he : ∀ i ∈ insert j (∅ : Finset ι), (insert j (∅ : Finset ι)).erase i = ∅ := by simp
  rw [retractHom, retractHom, ← Category.assoc (d G _ n (n + 1)),
    d_proj (isUpperFamily_nonemptyFamily ι), dComp,
    Finset.sum_eq_zero fun i hi ↦ by
      rw [proj_eq_zero_of_notMem _ _ (by rw [he i hi]; simp), zero_comp,
        smul_zero],
    zero_add, show levelSign (insert j (∅ : Finset ι)) = 1 by simp [levelSign], one_smul,
    show n + 1 - 1 = n by omega, Category.assoc, Category.assoc,
    (inv (FinsetComplex.trans G (Finset.subset_insert j ∅))).comm]

/-- The inverse of the augmentation. -/
def retraction : (cech ι A).obj G ⟶ G.obj ∅ where
  f := retractHom G j
  comm' n m h := by
    obtain rfl : n + 1 = m := h
    exact retractHom_comm G j n

lemma augmentation_retraction : augmentation G ≫ retraction G j = 𝟙 _ := by
  ext n
  change augHom G n ≫ retractHom G j n = 𝟙 _
  rw [retractHom, ← Category.assoc, augHom_proj, augComp_of_card_one G (by simp),
    ← HomologicalComplex.comp_f, IsIso.hom_inv_id, HomologicalComplex.id_f]

/-- The component at `(s, p)` of the contracting homotopy out of degree `n`. -/
def contractComp (n : ℤ) (s : Finset ι) (p : ℤ) :
    obj G (nonemptyFamily ι) n ⟶ (G.obj s).X p :=
  if j ∈ s ∨ s = ∅ then 0 else FinsetComplex.sign j (insert j s) •
    (proj G (nonemptyFamily ι) n (insert j s) p ≫
      (inv (FinsetComplex.trans G (Finset.subset_insert j s))).f p)

/-- The contracting homotopy. -/
def contractHom (n m : ℤ) : obj G (nonemptyFamily ι) n ⟶ obj G (nonemptyFamily ι) m :=
  if m + 1 = n then liftHom m (contractComp G j n) else 0

lemma contractHom_proj (m : ℤ) (s : Finset ι) (p : ℤ) :
    contractHom G j (m + 1) m ≫ proj G (nonemptyFamily ι) m s p =
      contractComp G j (m + 1) s p := by
  rw [contractHom, if_pos rfl]
  refine liftHom_proj_of _ (fun s p h ↦ ?_) s p
  unfold contractComp
  split_ifs with h'
  · rfl
  · rw [not_or] at h'
    rw [proj_eq_zero, zero_comp, smul_zero]
    rintro ⟨_, hp⟩
    refine h ⟨mem_nonemptyFamily.2 (Finset.nonempty_iff_ne_empty.2 h'.2), ?_⟩
    rw [Finset.card_insert_of_notMem h'.1] at hp
    omega

lemma contractHom_proj' {n m : ℤ} (h : m + 1 = n) (s : Finset ι) (p : ℤ) :
    contractHom G j n m ≫ proj G (nonemptyFamily ι) m s p = contractComp G j n s p := by
  subst h
  exact contractHom_proj G j m s p

omit [Fintype ι] [HasFiniteProducts A] in
lemma inv_trans_comm {s t : Finset ι} (h : s ⊆ t) (p : ℤ) :
    (inv (FinsetComplex.trans G (Finset.subset_insert j s))).f p ≫
        (FinsetComplex.trans G h).f p =
      (FinsetComplex.trans G (Finset.insert_subset_insert j h)).f p ≫
        (inv (FinsetComplex.trans G (Finset.subset_insert j t))).f p := by
  rw [← HomologicalComplex.comp_f, ← HomologicalComplex.comp_f, FinsetComplex.inv_trans_comp]

lemma contractHom_homotopy (i : ℤ) :
    d G (nonemptyFamily ι) i (i + 1) ≫ contractHom G j (i + 1) i +
        contractHom G j i (i - 1) ≫ d G (nonemptyFamily ι) (i - 1) i +
      retractHom G j i ≫ augHom G i = 𝟙 _ := by
  refine hom_ext fun s hs p hp ↦ ?_
  have hd : d G (nonemptyFamily ι) (i - 1) i ≫ proj G (nonemptyFamily ι) i s p =
      dComp G (nonemptyFamily ι) (i - 1) s p := by
    have h := d_proj (G := G) (isUpperFamily_nonemptyFamily ι) (i - 1) s p
    rwa [show i - 1 + 1 = i by omega] at h
  rw [Preadditive.add_comp, Preadditive.add_comp, Category.id_comp, Category.assoc,
    contractHom_proj, Category.assoc, hd, Category.assoc, augHom_proj, dComp,
    Preadditive.comp_add, Preadditive.comp_sum, Preadditive.comp_zsmul]
  simp only [Preadditive.comp_zsmul, ← Category.assoc,
    contractHom_proj' G j (show i - 1 + 1 = i by omega)]
  have hne : s.Nonempty := mem_nonemptyFamily.1 hs
  by_cases hjs : j ∈ s
  · rw [show contractComp G j (i + 1) s p = 0 by simp [contractComp, hjs],
      show contractComp G j i s (p - 1) = 0 by simp [contractComp, hjs], comp_zero, zero_comp,
      smul_zero, add_zero, zero_add, Finset.sum_eq_single j]
    · by_cases h1 : s.erase j = ∅
      · have hsj : s = insert j ∅ := by rw [← Finset.insert_erase hjs, h1]
        subst hsj
        obtain rfl : p = i := by simp at hp; omega
        rw [show contractComp G j p ((insert j ∅ : Finset ι).erase j) p = 0 from
            if_pos (Or.inr h1), zero_comp, smul_zero, zero_add,
          augComp_of_card_one G (by simp), retractHom, Category.assoc,
          ← HomologicalComplex.comp_f, IsIso.inv_hom_id, HomologicalComplex.id_f,
          Category.comp_id]
      · rw [augComp_eq_zero G (s := s) (p := p) (by
            rintro ⟨h, -⟩
            exact h1 (Finset.card_eq_zero.1 (by rw [Finset.card_erase_of_mem hjs, h]))),
          comp_zero, add_zero]
        unfold contractComp
        rw [if_neg (by simp [h1]), Preadditive.zsmul_comp, smul_smul,
          congrArg (FinsetComplex.sign j) (Finset.insert_erase hjs),
          FinsetComplex.sign_mul_self, one_smul, Category.assoc, ← HomologicalComplex.comp_f]
        have e : inv (FinsetComplex.trans G (Finset.subset_insert j (s.erase j))) ≫
            FinsetComplex.trans G (Finset.erase_subset j s) =
              FinsetComplex.trans G (Finset.insert_erase hjs).le := by
          rw [IsIso.inv_comp_eq, FinsetComplex.trans_comp]
        rw [e, proj_trans_congr _ (Finset.insert_erase hjs)]
        simp [FinsetComplex.trans]
    · intro k hk hkj
      simp [contractComp, hjs, hkj.symm]
    · exact fun h ↦ (h hjs).elim
  · have hj' : j ∈ insert j s := Finset.mem_insert_self j s
    unfold contractComp
    rw [if_neg (by simp [hjs, hne.ne_empty]), if_neg (by simp [hjs, hne.ne_empty]),
      Preadditive.comp_zsmul, ← Category.assoc, d_proj (isUpperFamily_nonemptyFamily ι), dComp,
      Preadditive.add_comp, Preadditive.sum_comp, smul_add, Finset.smul_sum,
      Finset.sum_insert hjs, Preadditive.zsmul_comp, smul_smul, FinsetComplex.sign_mul_self,
      one_smul, proj_trans_congr _ (Finset.erase_insert hjs), Category.assoc,
      ← HomologicalComplex.comp_f, IsIso.hom_inv_id, HomologicalComplex.id_f, Category.comp_id]
    have hint : FinsetComplex.sign j (insert j s) • ((levelSign (insert j s) •
          (proj G (nonemptyFamily ι) i (insert j s) (p - 1) ≫
            (G.obj (insert j s)).d (p - 1) p)) ≫
          (inv (FinsetComplex.trans G (Finset.subset_insert j s))).f p) +
        levelSign s • ((FinsetComplex.sign j (insert j s) •
          (proj G (nonemptyFamily ι) i (insert j s) (p - 1) ≫
            (inv (FinsetComplex.trans G (Finset.subset_insert j s))).f (p - 1))) ≫
          (G.obj s).d (p - 1) p) = 0 := by
      rw [Preadditive.zsmul_comp, Preadditive.zsmul_comp, Category.assoc, Category.assoc,
        (inv (FinsetComplex.trans G (Finset.subset_insert j s))).comm, smul_smul, smul_smul,
        ← add_smul, levelSign_eq_neg (Finset.card_insert_of_notMem hjs)]
      convert zero_smul ℤ _
      ring
    have hkey : ∀ k ∈ s, FinsetComplex.sign j (insert j s) •
        ((FinsetComplex.sign k (insert j s) •
          (proj G (nonemptyFamily ι) i ((insert j s).erase k) p ≫
            (FinsetComplex.trans G (Finset.erase_subset k (insert j s))).f p)) ≫
          (inv (FinsetComplex.trans G (Finset.subset_insert j s))).f p) =
        -((FinsetComplex.sign k s * FinsetComplex.sign j (insert j (s.erase k))) •
          ((proj G (nonemptyFamily ι) i (insert j (s.erase k)) p ≫
            (inv (FinsetComplex.trans G (Finset.subset_insert j (s.erase k)))).f p) ≫
              (FinsetComplex.trans G (Finset.erase_subset k s)).f p)) := by
      intro k hk
      have hkj : k ≠ j := fun h ↦ hjs (h ▸ hk)
      have hk' : k ∈ insert j s := Finset.mem_insert_of_mem hk
      have he : (insert j s).erase k = insert j (s.erase k) :=
        Finset.erase_insert_of_ne hkj.symm
      have key : FinsetComplex.sign k (insert j s) *
          FinsetComplex.sign j ((insert j s).erase k) =
          -(FinsetComplex.sign j (insert j s) * FinsetComplex.sign k s) := by
        conv_rhs => rw [show s = (insert j s).erase j from (Finset.erase_insert hjs).symm,
          Finset.insert_erase hj']
        rcases lt_or_gt_of_ne hkj with h | h
        · rw [FinsetComplex.sign_mul_sign_erase hk' hj' h, neg_neg]
        · exact FinsetComplex.sign_mul_sign_erase hj' hk' h
      have hsign : FinsetComplex.sign j (insert j s) * FinsetComplex.sign k (insert j s) =
          -(FinsetComplex.sign k s * FinsetComplex.sign j (insert j (s.erase k))) := by
        rw [← he]
        linear_combination (FinsetComplex.sign k (insert j s) * FinsetComplex.sign k s) * key +
          (-(FinsetComplex.sign j (insert j s) * FinsetComplex.sign k (insert j s))) *
            FinsetComplex.sign_mul_self k s +
          (-(FinsetComplex.sign k s * FinsetComplex.sign j ((insert j s).erase k))) *
            FinsetComplex.sign_mul_self k (insert j s)
      rw [Preadditive.zsmul_comp, smul_smul, hsign, neg_smul, proj_trans_congr _ he,
        Category.assoc, Category.assoc, inv_trans_comm]
    rw [Finset.sum_congr rfl hkey, Finset.sum_neg_distrib]
    rcases Nat.eq_or_lt_of_le (Finset.card_pos.2 hne) with h1 | h1
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h1.symm
      obtain rfl : p = i := by simp at hp; omega
      rw [Finset.sum_singleton, Finset.sum_singleton, if_pos (by simp), zero_comp, smul_zero,
        zero_add, augComp_of_card_one G (by simp), retractHom]
      have hsgn : FinsetComplex.sign a ({a} : Finset ι) *
          FinsetComplex.sign j (insert j (({a} : Finset ι).erase a)) = 1 := by
        simp [FinsetComplex.sign, Finset.filter_singleton]
      rw [hsgn, one_smul]
      have hz : insert j (({a} : Finset ι).erase a) = insert j ∅ := by simp
      have hc : (proj G (nonemptyFamily ι) p (insert j (({a} : Finset ι).erase a)) p ≫
            (inv (FinsetComplex.trans G
              (Finset.subset_insert j (({a} : Finset ι).erase a)))).f p) ≫
            (FinsetComplex.trans G (Finset.erase_subset a {a})).f p =
          (proj G (nonemptyFamily ι) p (insert j ∅) p ≫
            (inv (FinsetComplex.trans G (Finset.subset_insert j ∅))).f p) ≫
            (FinsetComplex.trans G (Finset.empty_subset {a})).f p := by
        rw [Category.assoc, Category.assoc, inv_trans_comm, inv_trans_comm, ← Category.assoc,
          ← Category.assoc, proj_trans_congr _ hz]
      rw [hc]
      linear_combination (norm := abel) hint
    · rw [augComp_eq_zero G (s := s) (p := p) (by omega), comp_zero, add_zero]
      have hsum : ∀ k ∈ s, FinsetComplex.sign k s •
          ((if j ∈ s.erase k ∨ s.erase k = ∅ then 0 else
            FinsetComplex.sign j (insert j (s.erase k)) •
              (proj G (nonemptyFamily ι) i (insert j (s.erase k)) p ≫
                (inv (FinsetComplex.trans G (Finset.subset_insert j (s.erase k)))).f p)) ≫
            (FinsetComplex.trans G (Finset.erase_subset k s)).f p) =
          (FinsetComplex.sign k s * FinsetComplex.sign j (insert j (s.erase k))) •
            ((proj G (nonemptyFamily ι) i (insert j (s.erase k)) p ≫
              (inv (FinsetComplex.trans G (Finset.subset_insert j (s.erase k)))).f p) ≫
                (FinsetComplex.trans G (Finset.erase_subset k s)).f p) := by
        intro k hk
        have hk' : s.erase k ≠ ∅ := fun h ↦ by
          have := Finset.card_erase_add_one hk
          rw [h] at this
          simp at this
          omega
        rw [if_neg (by simp [hjs, hk']), Preadditive.zsmul_comp, smul_smul]
      rw [Finset.sum_congr rfl hsum]
      linear_combination (norm := abel) hint

/-- The augmentation followed by the retraction is homotopic to the identity. -/
def contractionHomotopy : Homotopy (𝟙 ((cech ι A).obj G)) (retraction G j ≫ augmentation G) where
  hom := contractHom G j
  zero n m h := if_neg h
  comm i := by
    erw [dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (i - 1) i by simp)]
    exact (contractHom_homotopy G j i).symm

/-- **If one index contracts, the augmentation is a homotopy equivalence.** -/
def contractionEquiv : HomotopyEquiv (G.obj ∅) ((cech ι A).obj G) where
  hom := augmentation G
  inv := retraction G j
  homotopyHomInvId := Homotopy.ofEq (augmentation_retraction G j)
  homotopyInvHomId := (contractionHomotopy G j).symm

end CategoryTheory.AlternatingCech
