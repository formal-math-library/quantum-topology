import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.Preadditive
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Homology.Additive
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Powerset

/-!
# The ordered complex of a system indexed by finite subsets

For a functor `G` on the finite subsets of a finite linear order `ι` with values in a preadditive
category, the complex has in degree `n` the product of `G s` over the subsets `s` with `n + 1`
elements, and the alternating differential. It is augmented by `G ∅`, and the augmented complex
is contractible as soon as, for one index `j`, all maps `G s ⟶ G (insert j s)` are invertible.
This is the ordered Čech complex when `G s` is a value on the intersection indexed by `s`.
-/

universe w v v' u u'

open CategoryTheory Limits

noncomputable section

namespace CategoryTheory.FinsetComplex

variable {ι : Type w} [LinearOrder ι] [Fintype ι]
  {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteProducts C]
  (G : Finset ι ⥤ C)

/-- The sign `(-1) ^ #{k ∈ s | k < i}` of the position of `i` in `s`. -/
def sign (i : ι) (s : Finset ι) : ℤ := (-1) ^ (s.filter (· < i)).card

omit [Fintype ι] in
lemma sign_mul_self (i : ι) (s : Finset ι) : sign i s * sign i s = 1 := by
  rw [sign, ← pow_add, ← two_mul, pow_mul]; simp

omit [Fintype ι] in
lemma sign_mul_sign_erase {a b : ι} {s : Finset ι} (ha : a ∈ s) (_hb : b ∈ s) (hab : a < b) :
    sign b s * sign a (s.erase b) = -(sign a s * sign b (s.erase a)) := by
  have h₁ : (s.erase b).filter (· < a) = s.filter (· < a) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨(h.2.trans hab).ne, h.1⟩, h.2⟩⟩
  have h₂ : (s.erase a).filter (· < b) = (s.filter (· < b)).erase a := by
    rw [Finset.filter_erase]
  have hmem : a ∈ s.filter (· < b) := by simp [ha, hab]
  rw [sign, sign, sign, sign, h₁, h₂, ← Finset.card_erase_add_one hmem, pow_succ]
  ring

/-- The subsets with `n + 1` elements. -/
abbrev Simplex (ι : Type w) (n : ℕ) : Type w := {s : Finset ι // s.card = n + 1}

/-- The object in degree `n`. -/
abbrev obj (n : ℕ) : C := ∏ᶜ fun s : Simplex ι n ↦ G.obj s.1

/-- The projection to the component of `s`, zero unless `s` has `n + 1` elements. -/
def proj (n : ℕ) (s : Finset ι) : obj G n ⟶ G.obj s :=
  if h : s.card = n + 1 then Pi.π (fun s : Simplex ι n ↦ G.obj s.1) ⟨s, h⟩ else 0

omit [LinearOrder ι] in
lemma hom_ext {Z : C} {n : ℕ} {f g : Z ⟶ obj G n}
    (h : ∀ s : Finset ι, s.card = n + 1 → f ≫ proj G n s = g ≫ proj G n s) : f = g :=
  Pi.hom_ext _ _ fun s ↦ by simpa [proj, s.2] using h s.1 s.2

/-- The transition map for `s ⊆ t`. -/
abbrev trans {s t : Finset ι} (h : s ⊆ t) : G.obj s ⟶ G.obj t := G.map (homOfLE h)

/-- The differential. -/
def d (n : ℕ) : obj G n ⟶ obj G (n + 1) :=
  Pi.lift fun t ↦ ∑ i ∈ t.1, sign i t.1 • (proj G n (t.1.erase i) ≫
    trans G (Finset.erase_subset i t.1))

lemma d_proj (n : ℕ) {t : Finset ι} (ht : t.card = n + 2) :
    d G n ≫ proj G (n + 1) t =
      ∑ i ∈ t, sign i t • (proj G n (t.erase i) ≫ trans G (Finset.erase_subset i t)) := by
  simp [d, proj, ht]

omit [LinearOrder ι] [Fintype ι] [Preadditive C] [HasFiniteProducts C] in
lemma trans_comp {s t u : Finset ι} (h : s ⊆ t) (h' : t ⊆ u) :
    trans G h ≫ trans G h' = trans G (h.trans h') := by
  rw [trans, trans, ← G.map_comp]; rfl

omit [LinearOrder ι] in
lemma proj_trans_congr (n : ℕ) {s s' t : Finset ι} (e : s = s') (h : s ⊆ t) :
    proj G n s ≫ trans G h = proj G n s' ≫ trans G (e ▸ h) := by
  subst e; rfl

lemma d_comp_d (n : ℕ) : d G n ≫ d G (n + 1) = 0 := by
  refine hom_ext G fun t ht ↦ ?_
  rw [Category.assoc, d_proj G (n + 1) ht, zero_comp, Preadditive.comp_sum]
  have hsum : ∀ i ∈ t, d G n ≫ (sign i t • (proj G (n + 1) (t.erase i) ≫
      trans G (Finset.erase_subset i t))) =
      ∑ j ∈ t.erase i, (sign i t * sign j (t.erase i)) •
        (proj G n ((t.erase i).erase j) ≫
          trans G ((Finset.erase_subset j _).trans (Finset.erase_subset i t))) := by
    intro i hi
    rw [Preadditive.comp_zsmul, ← Category.assoc,
      d_proj G n (by rw [Finset.card_erase_of_mem hi, ht]; omega), Preadditive.sum_comp,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Preadditive.zsmul_comp, Category.assoc, trans_comp, smul_smul]
  rw [Finset.sum_congr rfl hsum, Finset.sum_sigma']
  refine Finset.sum_involution (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_erase] at hp
    obtain ⟨ha, hne, hb⟩ := hp
    rw [proj_trans_congr G n (Finset.erase_right_comm (a := b) (b := a) (s := t)), ← add_smul]
    convert zero_smul ℤ _
    rcases lt_or_gt_of_ne hne with h | h
    · rw [sign_mul_sign_erase hb ha h, neg_add_cancel]
    · rw [sign_mul_sign_erase ha hb h, add_neg_cancel]
  · rintro ⟨a, b⟩ hp _ h
    simp only [Finset.mem_sigma, Finset.mem_erase] at hp
    simp only [Sigma.mk.injEq, heq_eq_eq] at h
    exact hp.2.1 h.1
  · rintro ⟨a, b⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_erase] at hp ⊢
    exact ⟨hp.2.2, hp.2.1.symm, hp.1⟩
  · intros; rfl

/-- The ordered complex. -/
def complex : CochainComplex C ℕ := CochainComplex.of (obj G) (d G) (d_comp_d G)

@[simp] lemma complex_X (n : ℕ) : (complex G).X n = obj G n := rfl

@[simp] lemma complex_d (n : ℕ) : (complex G).d n (n + 1) = d G n := CochainComplex.of_d ..

/-- The augmentation from the component of the empty set. -/
def augmentation : G.obj ∅ ⟶ obj G 0 := Pi.lift fun s ↦ trans G (Finset.empty_subset s.1)

omit [LinearOrder ι] in
lemma augmentation_proj {s : Finset ι} (hs : s.card = 1) :
    augmentation G ≫ proj G 0 s = trans G (Finset.empty_subset s) := by
  simp [augmentation, proj, hs]

lemma augmentation_comp_d : augmentation G ≫ d G 0 = 0 := by
  refine hom_ext G fun t ht ↦ ?_
  obtain ⟨a, b, hab, rfl⟩ : ∃ a b, a < b ∧ t = {a, b} := by
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp ht
    rcases lt_or_gt_of_ne hxy with h | h
    · exact ⟨x, y, h, rfl⟩
    · exact ⟨y, x, h, Finset.pair_comm x y⟩
  have ha : a ∈ ({a, b} : Finset ι) := by simp
  have hb : b ∈ ({a, b} : Finset ι) := by simp
  rw [Category.assoc, d_proj G 0 ht, zero_comp, Finset.sum_pair hab.ne, Preadditive.comp_add,
    Preadditive.comp_zsmul, Preadditive.comp_zsmul, ← Category.assoc, ← Category.assoc,
    augmentation_proj G (by rw [Finset.card_erase_of_mem ha, ht]),
    augmentation_proj G (by rw [Finset.card_erase_of_mem hb, ht]), trans_comp, trans_comp,
    ← add_smul]
  convert zero_smul ℤ _
  simp [sign, Finset.filter_insert, Finset.filter_singleton, hab, lt_asymm hab]

section Contraction

variable (j : ι) [∀ s, IsIso (trans G (Finset.subset_insert j s))]

/-- The contracting homotopy from an index all whose transition maps are invertible. -/
def contraction (n : ℕ) : obj G (n + 1) ⟶ obj G n :=
  Pi.lift fun s ↦ if j ∈ s.1 then 0 else sign j (insert j s.1) •
    (proj G (n + 1) (insert j s.1) ≫ inv (trans G (Finset.subset_insert j s.1)))

/-- The contracting homotopy in degree zero. -/
def contractionZero : obj G 0 ⟶ G.obj ∅ :=
  proj G 0 (insert j ∅) ≫ inv (trans G (Finset.subset_insert j ∅))

lemma contraction_proj (n : ℕ) {s : Finset ι} (hs : s.card = n + 1) :
    contraction G j n ≫ proj G n s = if j ∈ s then 0 else sign j (insert j s) •
      (proj G (n + 1) (insert j s) ≫ inv (trans G (Finset.subset_insert j s))) := by
  simp [contraction, proj, hs]

lemma augmentation_comp_contractionZero : augmentation G ≫ contractionZero G j = 𝟙 _ := by
  rw [contractionZero, ← Category.assoc, augmentation_proj G (by simp), IsIso.comp_inv_eq,
    Category.id_comp]

lemma proj_insert_erase {n : ℕ} {s : Finset ι} (hjs : j ∈ s) (h : s.erase j ⊆ s) :
    (proj G n (insert j (s.erase j)) ≫ inv (trans G (Finset.subset_insert j (s.erase j)))) ≫
      trans G h = proj G n s := by
  have e : insert j (s.erase j) = s := Finset.insert_erase hjs
  rw [show trans G h = trans G (Finset.subset_insert j (s.erase j)) ≫ trans G e.le from
    (trans_comp G _ _).symm, Category.assoc, IsIso.inv_hom_id_assoc,
    proj_trans_congr G n e e.le]
  exact (congrArg _ (G.map_id s)).trans (Category.comp_id _)

omit [Fintype ι] [Preadditive C] [HasFiniteProducts C] in
lemma inv_trans_comp {s t : Finset ι} (h : s ⊆ t) :
    inv (trans G (Finset.subset_insert j s)) ≫ trans G h =
      trans G (Finset.insert_subset_insert j h) ≫ inv (trans G (Finset.subset_insert j t)) := by
  rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv, trans_comp, trans_comp]

/-- The common part of the two composites that make up the homotopy identity. -/
lemma d_contraction_proj {n : ℕ} {s : Finset ι} (hs : s.card = n + 1) (hjs : j ∉ s) :
    (d G n ≫ contraction G j n) ≫ proj G n s = proj G n s +
      ∑ i ∈ s, -(sign i s * sign j (insert j (s.erase i))) •
        (proj G n (insert j (s.erase i)) ≫
          trans G (Finset.insert_subset_insert j (Finset.erase_subset i s)) ≫
            inv (trans G (Finset.subset_insert j s))) := by
  have hcard : (insert j s).card = n + 2 := by rw [Finset.card_insert_of_notMem hjs, hs]
  rw [Category.assoc, contraction_proj G j n hs, if_neg hjs, Preadditive.comp_zsmul,
    ← Category.assoc, d_proj G n hcard, Preadditive.sum_comp, Finset.smul_sum,
    Finset.sum_insert hjs]
  congr 1
  · rw [Preadditive.zsmul_comp, smul_smul, sign_mul_self, one_smul,
      proj_trans_congr G n (Finset.erase_insert hjs), Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hij : i ≠ j := fun h ↦ hjs (h ▸ hi)
    rw [Preadditive.zsmul_comp, smul_smul, Category.assoc]
    have he : (insert j s).erase i = insert j (s.erase i) :=
      Finset.erase_insert_of_ne hij.symm
    have hsign : sign j (insert j s) * sign i (insert j s) =
        -(sign i s * sign j (insert j (s.erase i))) := by
      have hi' : i ∈ insert j s := Finset.mem_insert_of_mem hi
      have hj' : j ∈ insert j s := Finset.mem_insert_self j s
      rw [← he]
      have key : sign i (insert j s) * sign j ((insert j s).erase i) =
          -(sign j (insert j s) * sign i s) := by
        conv_rhs => rw [show s = (insert j s).erase j from (Finset.erase_insert hjs).symm,
          Finset.insert_erase hj']
        rcases lt_or_gt_of_ne hij with h | h
        · rw [sign_mul_sign_erase hi' hj' h, neg_neg]
        · exact sign_mul_sign_erase hj' hi' h
      linear_combination (sign i (insert j s) * sign i s) * key +
        (-(sign j (insert j s) * sign i (insert j s))) * sign_mul_self i s +
        (-(sign i s * sign j ((insert j s).erase i))) * sign_mul_self i (insert j s)
    rw [hsign, ← Category.assoc, proj_trans_congr G n he, Category.assoc]

lemma contraction_homotopy_zero :
    contractionZero G j ≫ augmentation G + d G 0 ≫ contraction G j 0 = 𝟙 _ := by
  refine hom_ext G fun s hs ↦ ?_
  rw [Preadditive.add_comp, Category.id_comp, Category.assoc, augmentation_proj G hs,
    contractionZero]
  by_cases hjs : j ∈ s
  · rw [Category.assoc (d G 0), contraction_proj G j 0 hs, if_pos hjs, comp_zero, add_zero]
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hs
    obtain rfl := Finset.mem_singleton.mp hjs
    simp
  · rw [d_contraction_proj G j hs hjs]
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hs
    rw [Finset.sum_singleton]
    have he : insert j (({a} : Finset ι).erase a) = insert j ∅ := by simp
    have hsgn : sign a ({a} : Finset ι) * sign j (insert j (({a} : Finset ι).erase a)) = 1 := by
      simp [sign, Finset.filter_singleton]
    rw [hsgn, neg_one_zsmul, ← Category.assoc (proj G 0 _),
      proj_trans_congr G 0 he, Category.assoc, Category.assoc, inv_trans_comp]
    abel

lemma contraction_homotopy (n : ℕ) :
    contraction G j n ≫ d G n + d G (n + 1) ≫ contraction G j (n + 1) = 𝟙 _ := by
  refine hom_ext G fun s hs ↦ ?_
  have hcard (i : ι) (hi : i ∈ s) : (s.erase i).card = n + 1 := by
    rw [Finset.card_erase_of_mem hi, hs]; rfl
  rw [Preadditive.add_comp, Category.id_comp, Category.assoc, d_proj G n hs, Preadditive.comp_sum]
  have hterm (i : ι) (hi : i ∈ s) : contraction G j n ≫ (sign i s • (proj G n (s.erase i) ≫
      trans G (Finset.erase_subset i s))) =
      if j ∈ s.erase i then 0 else (sign i s * sign j (insert j (s.erase i))) •
        ((proj G (n + 1) (insert j (s.erase i)) ≫
          inv (trans G (Finset.subset_insert j (s.erase i)))) ≫
            trans G (Finset.erase_subset i s)) := by
    rw [Preadditive.comp_zsmul, ← Category.assoc, contraction_proj G j n (hcard i hi)]
    split_ifs
    · simp
    · rw [Preadditive.zsmul_comp, smul_smul]
  by_cases hjs : j ∈ s
  · rw [Category.assoc, contraction_proj G j (n + 1) hs, if_pos hjs, comp_zero, add_zero,
      Finset.sum_eq_single j]
    · rw [hterm j hjs, if_neg (Finset.notMem_erase j s), proj_insert_erase G j hjs,
        Finset.insert_erase hjs, sign_mul_self, one_smul]
    · intro i hi hij
      rw [hterm i hi, if_pos (Finset.mem_erase.mpr ⟨hij.symm, hjs⟩)]
    · exact fun h ↦ (h hjs).elim
  · rw [d_contraction_proj G j hs hjs, add_left_comm, ← Finset.sum_add_distrib,
      Finset.sum_eq_zero, add_zero]
    intro i hi
    rw [hterm i hi, if_neg (fun h ↦ hjs (Finset.mem_of_mem_erase h)), Category.assoc,
      inv_trans_comp, neg_smul, add_neg_cancel]

end Contraction

section Exact

variable {A : Type u} [Category.{v} A] [Abelian A] (H : Finset ι ⥤ A) (j : ι)
  [∀ s, IsIso (trans H (Finset.subset_insert j s))]

include j in
/-- If one index contracts, the augmented complex is exact in degree zero. -/
lemma exact_augmentation :
    (ShortComplex.mk (augmentation H) (d H 0) (augmentation_comp_d H)).Exact := by
  let S := ShortComplex.mk (augmentation H) (d H 0) (augmentation_comp_d H)
  let h : ShortComplex.Homotopy (𝟙 S) 0 :=
    { h₀ := 𝟙 _ - augmentation H ≫ contractionZero H j
      h₁ := contractionZero H j
      h₂ := contraction H j 0
      h₃ := 𝟙 _ - contraction H j 0 ≫ d H 0
      h₀_f := by simp [S, augmentation_comp_contractionZero]
      g_h₃ := by
        simp only [S, Preadditive.comp_sub, Category.comp_id]
        rw [← Category.assoc, sub_eq_zero]
        have := congr($(contraction_homotopy_zero H j) ≫ d H 0)
        simpa [augmentation_comp_d] using this.symm
      comm₁ := by simp [S]
      comm₂ := by
        simp only [S, ShortComplex.id_τ₂, ShortComplex.zero_τ₂, add_zero]
        rw [← contraction_homotopy_zero H j]
        abel
      comm₃ := by simp [S] }
  rw [ShortComplex.exact_iff_isZero_homology, IsZero.iff_id_eq_zero,
    ← ShortComplex.homologyMap_id, h.homologyMap_congr, ShortComplex.homologyMap_zero]

include j in
/-- If one index contracts, the complex is exact in positive degrees. -/
lemma exact_succ (n : ℕ) : (ShortComplex.mk (d H n) (d H (n + 1)) (d_comp_d H n)).Exact := by
  let S := ShortComplex.mk (d H n) (d H (n + 1)) (d_comp_d H n)
  let h : ShortComplex.Homotopy (𝟙 S) 0 :=
    { h₀ := 𝟙 _ - d H n ≫ contraction H j n
      h₁ := contraction H j n
      h₂ := contraction H j (n + 1)
      h₃ := 𝟙 _ - contraction H j (n + 1) ≫ d H (n + 1)
      h₀_f := by
        simp only [S, Preadditive.sub_comp, Category.id_comp, Category.assoc]
        rw [sub_eq_zero]
        have := congr(d H n ≫ $(contraction_homotopy H j n))
        simpa [reassoc_of% (d_comp_d H n)] using this.symm
      g_h₃ := by
        simp only [S, Preadditive.comp_sub, Category.comp_id]
        rw [← Category.assoc, sub_eq_zero]
        have := congr($(contraction_homotopy H j n) ≫ d H (n + 1))
        simpa [d_comp_d H n] using this.symm
      comm₁ := by simp [S]
      comm₂ := by
        simp only [S, ShortComplex.id_τ₂, ShortComplex.zero_τ₂, add_zero]
        rw [← contraction_homotopy H j n]
        abel
      comm₃ := by simp [S] }
  rw [ShortComplex.exact_iff_isZero_homology, IsZero.iff_id_eq_zero,
    ← ShortComplex.homologyMap_id, h.homologyMap_congr, ShortComplex.homologyMap_zero]

end Exact

section Functoriality

variable {G} {G' : Finset ι ⥤ C}

/-- The component in degree `n` of a map of systems. -/
abbrev mapObj (α : G ⟶ G') (n : ℕ) : obj G n ⟶ obj G' n :=
  Limits.Pi.map fun s ↦ α.app s.1

/-- The map of complexes induced by a map of systems. -/
def map (α : G ⟶ G') : complex G ⟶ complex G' :=
  CochainComplex.ofHom (fun n ↦ mapObj α n) fun n ↦ by
    refine hom_ext G' fun t ht ↦ ?_
    rw [complex_d, complex_d]
    change (mapObj α n ≫ d G' n) ≫ proj G' (n + 1) t =
      (d G n ≫ mapObj α (n + 1)) ≫ proj G' (n + 1) t
    have hπ (m : ℕ) (s : Finset ι) :
        mapObj α m ≫ proj G' m s = proj G m s ≫ α.app s := by
      by_cases hs : s.card = m + 1 <;> simp [mapObj, proj, hs]
    rw [Category.assoc, d_proj G' n ht, Preadditive.comp_sum, Category.assoc, hπ, ← Category.assoc,
      d_proj G n ht, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Preadditive.comp_zsmul, ← Category.assoc, hπ, Category.assoc, Preadditive.zsmul_comp,
      Category.assoc, ← α.naturality]

lemma map_f (α : G ⟶ G') (n : ℕ) : (map α).f n = mapObj α n := rfl

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [HasFiniteProducts D]
  (F : C ⥤ D) [F.Additive] [∀ n, PreservesLimit (Discrete.functor fun s : Simplex ι n ↦ G.obj s.1) F]

variable (G) in
/-- An additive functor preserving the products commutes with the complex. -/
def mapIso : (F.mapHomologicalComplex _).obj (complex G) ≅ complex (G ⋙ F) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ PreservesProduct.iso F fun s : Simplex ι n ↦ G.obj s.1) fun i k hik ↦ by
      obtain rfl : i + 1 = k := hik
      refine hom_ext (G ⋙ F) fun t ht ↦ ?_
      have hπ (m : ℕ) (s : Finset ι) :
          (PreservesProduct.iso F fun s : Simplex ι m ↦ G.obj s.1).hom ≫ proj (G ⋙ F) m s =
            F.map (proj G m s) := by
        by_cases hs : s.card = m + 1
        · simp only [proj, hs, ↓reduceDIte, PreservesProduct.iso_hom]
          exact piComparison_comp_π F _ _
        · simp [proj, hs]
      change ((PreservesProduct.iso F fun s : Simplex ι i ↦ G.obj s.1).hom ≫
          (complex (G ⋙ F)).d i (i + 1)) ≫ proj (G ⋙ F) (i + 1) t =
        (F.map ((complex G).d i (i + 1)) ≫
          (PreservesProduct.iso F fun s : Simplex ι (i + 1) ↦ G.obj s.1).hom) ≫
            proj (G ⋙ F) (i + 1) t
      rw [complex_d, complex_d]
      change ((PreservesProduct.iso F fun s : Simplex ι i ↦ G.obj s.1).hom ≫ d (G ⋙ F) i) ≫
          proj (G ⋙ F) (i + 1) t =
        (F.map (d G i) ≫ (PreservesProduct.iso F fun s : Simplex ι (i + 1) ↦ G.obj s.1).hom) ≫
          proj (G ⋙ F) (i + 1) t
      erw [Category.assoc, d_proj _ i ht, Preadditive.comp_sum, Category.assoc, hπ]
      rw [← F.map_comp, d_proj G i ht, F.map_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Preadditive.comp_zsmul, ← Category.assoc, hπ, F.map_zsmul, F.map_comp]
      rfl

end Functoriality

end CategoryTheory.FinsetComplex
