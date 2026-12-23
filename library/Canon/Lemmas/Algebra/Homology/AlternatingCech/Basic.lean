import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.FinsetComplex
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Algebra.Ring.NegOnePow

/-!
# The total alternating complex of a system of complexes

Let `G` be a system of cochain complexes indexed by the finite subsets of a finite linear order
and `U` a family of subsets containing with every subset all the larger ones.  The total complex
has in degree `n` the product over `s ∈ U` of the part of `G s` in degree `n + 1 - #s`, and its
differential is the alternating sum of the restrictions plus the differential of `G s` with the
sign `(-1) ^ (1 - #s)`.  For `U` the non-empty subsets this is the Čech complex of a diagram of
complexes.

The projection `proj n s p` to the part of degree `p` at `s` is zero unless `s ∈ U` and
`p + #s = n + 1`, so that the formula `d_proj` holds without side conditions.

## Main definitions

* `CategoryTheory.AlternatingCech.totalFunctor`: the total complex of a family `U`.
* `CategoryTheory.AlternatingCech.cech`: the total complex of the non-empty subsets.
-/

universe w v u

open CategoryTheory Limits

noncomputable section

namespace CategoryTheory.AlternatingCech

variable {ι : Type w} {A : Type u} [Category.{v} A]

/-- A family of subsets that contains with every subset all the larger ones. -/
def IsUpperFamily (U : Finset (Finset ι)) : Prop :=
  ∀ ⦃s t : Finset ι⦄, s ∈ U → s ⊆ t → t ∈ U

/-- The sign `(-1) ^ (1 - #s)` of the differential of `G s` in the total complex. -/
def levelSign (s : Finset ι) : ℤ := ((1 - (s.card : ℤ)).negOnePow : ℤ)

lemma levelSign_mul_self (s : Finset ι) : levelSign s * levelSign s = 1 :=
  Int.units_coe_mul_self _

lemma levelSign_eq_neg {s t : Finset ι} (h : s.card = t.card + 1) :
    levelSign s = -levelSign t := by
  rw [levelSign, levelSign, h, show (1 : ℤ) - (t.card + 1 : ℕ) = (1 - (t.card : ℤ)) - 1 by omega,
    Int.negOnePow_sub, Int.negOnePow_one]
  simp

variable [LinearOrder ι] [Preadditive A] [HasFiniteProducts A]
  (G : Finset ι ⥤ CochainComplex A ℤ) (U : Finset (Finset ι))

/-- The object in degree `n`. -/
abbrev obj (n : ℤ) : A :=
  ∏ᶜ fun s : U ↦ (G.obj s.1).X (n + 1 - (s.1.card : ℤ))

/-- The projection to the part of degree `p` at `s`, zero unless `s ∈ U` and `p + #s = n + 1`. -/
def proj (n : ℤ) (s : Finset ι) (p : ℤ) : obj G U n ⟶ (G.obj s).X p :=
  if h : s ∈ U ∧ p + (s.card : ℤ) = n + 1 then
    Pi.π (fun s : U ↦ (G.obj s.1).X (n + 1 - (s.1.card : ℤ))) ⟨s, h.1⟩ ≫
      ((G.obj s).XIsoOfEq (show n + 1 - (s.card : ℤ) = p by omega)).hom
  else 0

variable {G U}

lemma proj_eq_zero {n : ℤ} {s : Finset ι} {p : ℤ} (h : ¬(s ∈ U ∧ p + (s.card : ℤ) = n + 1)) :
    proj G U n s p = 0 := dif_neg h

lemma proj_eq_zero_of_notMem (n : ℤ) {s : Finset ι} (p : ℤ) (hs : s ∉ U) :
    proj G U n s p = 0 := proj_eq_zero fun h ↦ hs h.1

lemma hom_ext {Z : A} {n : ℤ} {f g : Z ⟶ obj G U n}
    (h : ∀ s ∈ U, ∀ p : ℤ, p + (s.card : ℤ) = n + 1 → f ≫ proj G U n s p = g ≫ proj G U n s p) :
    f = g := by
  refine Pi.hom_ext _ _ fun s ↦ ?_
  simpa [proj, s.2] using h s.1 s.2 (n + 1 - (s.1.card : ℤ)) (by omega)

/-- A morphism into degree `n` from its components, which are only read at `s ∈ U` and
`p + #s = n + 1`. -/
def liftHom {Z : A} (n : ℤ) (f : ∀ (s : Finset ι) (p : ℤ), Z ⟶ (G.obj s).X p) : Z ⟶ obj G U n :=
  Pi.lift fun s ↦ f s.1 (n + 1 - (s.1.card : ℤ))

lemma liftHom_proj {Z : A} {n : ℤ} (f : ∀ (s : Finset ι) (p : ℤ), Z ⟶ (G.obj s).X p)
    {s : Finset ι} {p : ℤ} (hs : s ∈ U) (hp : p + (s.card : ℤ) = n + 1) :
    liftHom (U := U) n f ≫ proj G U n s p = f s p := by
  obtain rfl : p = n + 1 - (s.card : ℤ) := by omega
  simp [liftHom, proj, hs]

/-- Components that vanish where they are not read are the components of `liftHom`. -/
lemma liftHom_proj_of {Z : A} {n : ℤ} (f : ∀ (s : Finset ι) (p : ℤ), Z ⟶ (G.obj s).X p)
    (hf : ∀ s p, ¬(s ∈ U ∧ p + (s.card : ℤ) = n + 1) → f s p = 0) (s : Finset ι) (p : ℤ) :
    liftHom (U := U) n f ≫ proj G U n s p = f s p := by
  by_cases h : s ∈ U ∧ p + (s.card : ℤ) = n + 1
  · exact liftHom_proj f h.1 h.2
  · rw [proj_eq_zero h, comp_zero, hf s p h]

variable (G U)

/-- The component at `(s, p)` of the differential out of degree `n`. -/
def dComp (n : ℤ) (s : Finset ι) (p : ℤ) : obj G U n ⟶ (G.obj s).X p :=
  (∑ i ∈ s, FinsetComplex.sign i s •
      (proj G U n (s.erase i) p ≫ (FinsetComplex.trans G (Finset.erase_subset i s)).f p)) +
    levelSign s • (proj G U n s (p - 1) ≫ (G.obj s).d (p - 1) p)

/-- The differential. -/
def d (n m : ℤ) : obj G U n ⟶ obj G U m :=
  if n + 1 = m then liftHom m (dComp G U n) else 0

variable {G U}

/-- The components of the differential, without side conditions. -/
lemma d_proj (hU : IsUpperFamily U) (n : ℤ) (s : Finset ι) (p : ℤ) :
    d G U n (n + 1) ≫ proj G U (n + 1) s p = dComp G U n s p := by
  rw [d, if_pos rfl]
  refine liftHom_proj_of _ (fun s p h ↦ ?_) s p
  have h₁ : proj G U n s (p - 1) = 0 := proj_eq_zero fun ⟨a, b⟩ ↦ h ⟨a, by omega⟩
  have h₂ : ∀ i ∈ s, proj G U n (s.erase i) p = 0 := fun i hi ↦ proj_eq_zero fun ⟨a, b⟩ ↦ h
    ⟨hU a (Finset.erase_subset i s), by
      have := Finset.card_erase_add_one hi
      omega⟩
  rw [dComp, h₁, zero_comp, smul_zero, add_zero]
  exact Finset.sum_eq_zero fun i hi ↦ by rw [h₂ i hi, zero_comp, smul_zero]

lemma proj_trans_congr (n : ℤ) {s s' t : Finset ι} (e : s = s') (h : s ⊆ t) (p : ℤ) :
    proj G U n s p ≫ (FinsetComplex.trans G h).f p =
      proj G U n s' p ≫ (FinsetComplex.trans G (e ▸ h)).f p := by
  subst e; rfl

lemma d_comp_d (hU : IsUpperFamily U) (n : ℤ) :
    d G U n (n + 1) ≫ d G U (n + 1) (n + 1 + 1) = 0 := by
  refine hom_ext fun t _ p _ ↦ ?_
  rw [Category.assoc, d_proj hU, zero_comp, dComp, Preadditive.comp_add, Preadditive.comp_sum,
    Preadditive.comp_zsmul, ← Category.assoc, d_proj hU, dComp, Preadditive.add_comp,
    Preadditive.sum_comp, Preadditive.zsmul_comp, Category.assoc, HomologicalComplex.d_comp_d,
    comp_zero, smul_zero, add_zero, Finset.smul_sum]
  have hterm : ∀ i ∈ t, d G U n (n + 1) ≫ (FinsetComplex.sign i t •
      (proj G U (n + 1) (t.erase i) p ≫
      (FinsetComplex.trans G (Finset.erase_subset i t)).f p)) =
      (∑ j ∈ t.erase i, (FinsetComplex.sign i t * FinsetComplex.sign j (t.erase i)) •
        (proj G U n ((t.erase i).erase j) p ≫
          (FinsetComplex.trans G
            ((Finset.erase_subset j _).trans (Finset.erase_subset i t))).f p)) +
      (FinsetComplex.sign i t * levelSign (t.erase i)) • (proj G U n (t.erase i) (p - 1) ≫
        (G.obj (t.erase i)).d (p - 1) p ≫
          (FinsetComplex.trans G (Finset.erase_subset i t)).f p) := by
    intro i _
    rw [Preadditive.comp_zsmul, ← Category.assoc, d_proj hU, dComp, Preadditive.add_comp,
      Preadditive.sum_comp, smul_add, Finset.smul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Preadditive.zsmul_comp, Category.assoc, ← HomologicalComplex.comp_f,
        FinsetComplex.trans_comp,
        smul_smul]
    · rw [Preadditive.zsmul_comp, Category.assoc, smul_smul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sigma']
  rw [Finset.sum_involution (fun q _ ↦ ⟨q.2, q.1⟩) ?_ ?_ ?_ ?_, zero_add,
    ← Finset.sum_add_distrib]
  · refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hc := (FinsetComplex.trans G (Finset.erase_subset i t)).comm (p - 1) p
    rw [Preadditive.zsmul_comp, Category.assoc, hc, smul_smul, ← add_smul,
      levelSign_eq_neg (Finset.card_erase_add_one hi).symm]
    convert zero_smul ℤ _
    ring
  · rintro ⟨a, b⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_erase] at hq
    obtain ⟨ha, hne, hb⟩ := hq
    dsimp only
    rw [proj_trans_congr n (Finset.erase_right_comm (a := b) (b := a) (s := t)), ← add_smul]
    convert zero_smul ℤ _
    rcases lt_or_gt_of_ne hne with h | h
    · rw [FinsetComplex.sign_mul_sign_erase hb ha h, neg_add_cancel]
    · rw [FinsetComplex.sign_mul_sign_erase ha hb h, add_neg_cancel]
  · rintro ⟨a, b⟩ hq _ h
    simp only [Finset.mem_sigma, Finset.mem_erase] at hq
    simp only [Sigma.mk.injEq, heq_eq_eq] at h
    exact hq.2.1 h.1
  · rintro ⟨a, b⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_erase] at hq ⊢
    exact ⟨hq.2.2, hq.2.1.symm, hq.1⟩
  · intros; rfl

variable (G)

/-- The total complex of the family `U`. -/
def total (hU : IsUpperFamily U) : CochainComplex A ℤ where
  X := obj G U
  d := d G U
  shape n m h := if_neg h
  d_comp_d' n m k h h' := by
    obtain rfl : n + 1 = m := h
    obtain rfl : n + 1 + 1 = k := h'
    exact d_comp_d hU n

variable {G} {G' : Finset ι ⥤ CochainComplex A ℤ}

/-- The map in degree `n` induced by a map of systems. -/
abbrev mapObj (U : Finset (Finset ι)) (α : G ⟶ G') (n : ℤ) : obj G U n ⟶ obj G' U n :=
  Limits.Pi.map fun s ↦ (α.app s.1).f (n + 1 - (s.1.card : ℤ))

@[reassoc]
lemma mapObj_proj (α : G ⟶ G') (n : ℤ) (s : Finset ι) (p : ℤ) :
    mapObj U α n ≫ proj G' U n s p = proj G U n s p ≫ (α.app s).f p := by
  by_cases h : s ∈ U ∧ p + (s.card : ℤ) = n + 1
  · obtain rfl : p = n + 1 - (s.card : ℤ) := by omega
    simp [proj, h.1]
  · rw [proj_eq_zero h, proj_eq_zero h, comp_zero, zero_comp]

/-- The map of total complexes induced by a map of systems. -/
def mapTotal (hU : IsUpperFamily U) (α : G ⟶ G') : total G hU ⟶ total G' hU where
  f := mapObj U α
  comm' n m h := by
    obtain rfl : n + 1 = m := h
    refine hom_ext fun s _ p _ ↦ ?_
    change (mapObj U α n ≫ d G' U n (n + 1)) ≫ _ = (d G U n (n + 1) ≫ mapObj U α (n + 1)) ≫ _
    rw [Category.assoc, d_proj hU, Category.assoc, mapObj_proj, ← Category.assoc, d_proj hU,
      dComp, dComp, Preadditive.comp_add, Preadditive.comp_sum, Preadditive.add_comp,
      Preadditive.sum_comp]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Preadditive.comp_zsmul, mapObj_proj_assoc, Preadditive.zsmul_comp, Category.assoc,
        ← HomologicalComplex.comp_f, ← HomologicalComplex.comp_f, α.naturality]
    · rw [Preadditive.comp_zsmul, mapObj_proj_assoc, Preadditive.zsmul_comp, Category.assoc,
        (α.app s).comm]

/-- The total complex, as a functor of the system. -/
def totalFunctor (hU : IsUpperFamily U) :
    (Finset ι ⥤ CochainComplex A ℤ) ⥤ CochainComplex A ℤ where
  obj G := total G hU
  map α := mapTotal hU α
  map_id G := HomologicalComplex.hom_ext _ _ fun n ↦ hom_ext fun s _ p _ ↦ by
    simp only [mapTotal]
    erw [mapObj_proj, Category.id_comp, HomologicalComplex.id_f, Category.comp_id]
  map_comp α β := HomologicalComplex.hom_ext _ _ fun n ↦ hom_ext fun s _ p _ ↦ by
    simp only [mapTotal, HomologicalComplex.comp_f]
    erw [mapObj_proj, Category.assoc, mapObj_proj, mapObj_proj_assoc]
    rfl

variable (ι) [Fintype ι]

/-- The family of non-empty subsets. -/
abbrev nonemptyFamily : Finset (Finset ι) :=
  (Finset.univ : Finset (Finset ι)).filter fun s ↦ s.Nonempty

omit [LinearOrder ι] in
lemma isUpperFamily_nonemptyFamily : IsUpperFamily (nonemptyFamily ι) := fun s t hs hst ↦ by
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
  exact hs.mono hst

variable (A) in
/-- The alternating Čech complex of a diagram of complexes. -/
abbrev cech : (Finset ι ⥤ CochainComplex A ℤ) ⥤ CochainComplex A ℤ :=
  totalFunctor (isUpperFamily_nonemptyFamily ι)

end CategoryTheory.AlternatingCech
