/-
The blob chains of the circle when the whole circle is admitted as a blob.
-/
import Canon.BlobComplex.Circle
import Canon.BlobComplex.SignedComplex

/-!
# The whole circle as a blob

If the circle itself, as a subset, is allowed as a blob, then it can be adjoined to every blob
diagram with at least one arc, and adjoining it is a contraction of the complex in positive
degrees.  So such a complex has no homology there, whatever the category: this is why the blobs
of `BlobComplex.Circle.blobComplex` are proper arcs.

## Main results

* `BlobComplex.Circle.WholeCircle.exists_boundary_eq`: with the whole circle as a blob, every
  cycle of positive degree bounds.
* `BlobComplex.Circle.WholeCircle.labels_some`: without it, the diagrams are those of the blob
  complex of the circle.
-/

open CategoryTheory Function DirectSum

universe u v w

noncomputable section

namespace BlobComplex.Circle.WholeCircle

open Classical

attribute [local instance] SignedComplex.instAddCommGroupDiagrams

local instance (priority := high) : DecidableEq (Option Arc) := fun _ _ => Classical.propDecidable _

/-- The arcs among the blobs, `none` standing for the whole circle. -/
def arcs {m : ℕ} (B : Fin m → Option Arc) : Set Arc := {a | ∃ i, B i = some a}

/-- Distinct blobs, of which any two arcs have disjoint interiors or are nested. -/
def IsConfiguration {m : ℕ} (B : Fin m → Option Arc) : Prop :=
  Injective B ∧ ∀ a ∈ arcs B, ∀ b ∈ arcs B, a ≠ b →
    Disjoint (interior a.toSet) (interior b.toSet) ∨ a.toSet ⊆ b.toSet ∨ b.toSet ⊆ a.toSet

variable (k : Type w) [CommRing k] (C : Type u) [Category.{v} C] [Preadditive C]
  [CategoryTheory.Linear k C]

/-- The fields that are sums of one-blob labels: the relations of degree zero. -/
def relations : Submodule k (Fields k C) :=
  ⨆ J : Arc, blobLabels k C ![J]

/-- The fields on marked arcs `A` that vanish along the innermost ones; if the only blob is the
whole circle they are relations. -/
def labelsOn (A : Set Arc) (m : ℕ) : Submodule k (Fields k C) :=
  (⨅ M : Marking C, ⨅ (_ : ∃ a ∈ A, ¬M.Avoids a), LinearMap.ker (DirectSum.component k _ _ M)) ⊓
    (⨅ a, ⨅ (_ : a ∈ A ∧ ∀ b ∈ A, b.toSet ⊆ a.toSet → b = a), LinearMap.ker (evaluateWithin k a)) ⊓
    if A = ∅ ∧ 0 < m then relations k C else ⊤

/-- The labels of a tuple of blobs, `none` standing for the whole circle. -/
def labels (m : ℕ) (B : Fin m → Option Arc) : Submodule k (Fields k C) :=
  if IsConfiguration B then labelsOn k C (arcs B) m else ⊥

variable {k C}

theorem mem_labelsOn {A : Set Arc} {m : ℕ} {x : Fields k C} :
    x ∈ labelsOn k C A m ↔
      (∀ M : Marking C, x M ≠ 0 → ∀ a ∈ A, M.Avoids a) ∧
      (∀ a ∈ A, (∀ b ∈ A, b.toSet ⊆ a.toSet → b = a) → evaluateWithin k a x = 0) ∧
      (A = ∅ → 0 < m → x ∈ relations k C) := by
  simp only [labelsOn, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, and_assoc]
  refine and_congr (forall_congr' fun M => ⟨fun h hx a ha => ?_, fun h ⟨a, ha, ha'⟩ => ?_⟩)
    (and_congr (forall_congr' fun a => by simp only [and_imp]) ?_)
  · by_contra h'
    exact hx (h ⟨a, ha, h'⟩)
  · by_contra hx
    exact ha' (h hx a ha)
  · by_cases h : A = ∅ ∧ 0 < m
    · simp [h]
    · simp only [if_neg h, Submodule.mem_top, true_iff]
      exact fun h₁ h₂ => absurd ⟨h₁, h₂⟩ h

theorem arcs_comp_perm {m : ℕ} (B : Fin m → Option Arc) (σ : Equiv.Perm (Fin m)) :
    arcs (B ∘ σ) = arcs B := by
  ext a
  exact σ.exists_congr_left.trans (by simp [arcs])

/-- Reordering keeps the labels. -/
theorem labels_comp_perm {m : ℕ} (B : Fin m → Option Arc) (σ : Equiv.Perm (Fin m)) :
    labels k C m (B ∘ σ) = labels k C m B := by
  have h : IsConfiguration (B ∘ σ) ↔ IsConfiguration B := by
    simp only [IsConfiguration, arcs_comp_perm, σ.injective_comp]
  by_cases hB : IsConfiguration B
  · rw [labels, labels, if_pos hB, if_pos (h.2 hB), arcs_comp_perm]
  · rw [labels, labels, if_neg hB, if_neg (mt h.1 hB)]

/-- Forgetting a blob keeps the labels. -/
theorem labels_le_succAbove {m : ℕ} (B : Fin (m + 1) → Option Arc) (i : Fin (m + 1)) :
    labels k C (m + 1) B ≤ labels k C m (B ∘ i.succAbove) := by
  by_cases hB : IsConfiguration B
  swap
  · simp [labels, hB]
  have hsub : arcs (B ∘ i.succAbove) ⊆ arcs B := fun a ⟨j, hj⟩ => ⟨_, hj⟩
  have hcover : ∀ a ∈ arcs B, a ∈ arcs (B ∘ i.succAbove) ∨ B i = some a := fun a ⟨j, hj⟩ => by
    rcases eq_or_ne j i with rfl | h
    · exact Or.inr hj
    · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq h
      exact Or.inl ⟨j', hj⟩
  have hB' : IsConfiguration (B ∘ i.succAbove) :=
    ⟨hB.1.comp Fin.succAbove_right_injective,
      fun a ha b hb h => hB.2 a (hsub ha) b (hsub hb) h⟩
  rw [labels, labels, if_pos hB, if_pos hB']
  intro x hx
  obtain ⟨hav, htw, hrel⟩ := mem_labelsOn.1 hx
  refine mem_labelsOn.2 ⟨fun M hM a ha => hav M hM a (hsub ha), fun a ha ht => ?_, fun he hm => ?_⟩
  · by_cases htB : ∀ b ∈ arcs B, b.toSet ⊆ a.toSet → b = a
    · exact htw a (hsub ha) htB
    push Not at htB
    obtain ⟨b, hb, hba, hne⟩ := htB
    have hbi : B i = some b := (hcover b hb).resolve_left fun h => hne (ht b h hba)
    have hbt : ∀ c ∈ arcs B, c.toSet ⊆ b.toSet → c = b := fun c hc hcb => by
      rcases hcover c hc with h | h
      · exfalso
        obtain rfl := ht c h (hcb.trans hba)
        exact hne (Arc.eq_of_toSet_eq (hba.antisymm hcb))
      · exact (Option.some_injective _ (hbi.symm.trans h)).symm
    rw [← evaluateWithin_evaluateWithin k hba fun M hM => ⟨hav M hM b hb, hav M hM a (hsub ha)⟩,
      htw b hb hbt, map_zero]
  · -- all that is left is the whole circle
    by_cases hall : arcs B = ∅
    · exact hrel hall m.succ_pos
    obtain ⟨a, ha⟩ := Set.nonempty_iff_ne_empty.2 hall
    have hai : B i = some a := (hcover a ha).resolve_left (by simp [he])
    have honly : ∀ c ∈ arcs B, c = a := fun c hc =>
      Option.some_injective _ (((hcover c hc).resolve_left (by simp [he])).symm.trans hai)
    refine Submodule.mem_iSup_of_mem a ((mem_blobLabels k).2 ⟨fun M hM _ => ?_, fun _ _ => ?_⟩)
    · simpa using hav M hM a ha
    · simpa using htw a ha fun c hc _ => honly c hc

/-- Without the whole circle the labels are those of the blob complex of the circle. -/
theorem labels_some {m : ℕ} {B : Fin m → Arc} (hB : Circle.IsConfiguration B) :
    labels k C m (some ∘ B) = blobLabels k C B := by
  have harcs : arcs (some ∘ B) = Set.range B := by ext a; simp [arcs]
  have hc : IsConfiguration (some ∘ B) :=
    ⟨(Option.some_injective _).comp hB.1, by
      rw [harcs]; rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h; exact hB.2 i j fun e => h (e ▸ rfl)⟩
  rw [labels, if_pos hc, harcs]
  ext x
  rw [mem_labelsOn, mem_blobLabels]
  refine ⟨fun h => ⟨fun M hM i => h.1 M hM _ ⟨i, rfl⟩, fun i hi => h.2.1 _ ⟨i, rfl⟩ ?_⟩,
    fun h => ⟨fun M hM => ?_, ?_, fun he hm => ?_⟩⟩
  · rintro _ ⟨j, rfl⟩ hj; rw [hi j hj]
  · rintro _ ⟨i, rfl⟩; exact h.1 M hM i
  · rintro _ ⟨i, rfl⟩ ht; exact h.2 i fun j hj => hB.1 (ht _ ⟨j, rfl⟩ hj)
  · exact absurd he (Set.Nonempty.ne_empty ⟨_, ⟨0, hm⟩, rfl⟩)

/-- A whole circle and a blob diagram avoiding it make a diagram: for no arcs this asks the field
to be a relation. -/
theorem labels_le_cons {m : ℕ} {B : Fin m → Option Arc} (h : ∀ i, B i ≠ none) (hm : 0 < m) :
    labels k C m B ≤ labels k C (m + 1) (Fin.cons none B) := by
  by_cases hB : IsConfiguration B
  swap
  · simp [labels, hB]
  have ha : arcs (Fin.cons none B) = arcs B := by
    ext a; simp [arcs, Fin.exists_fin_succ]
  have hc : IsConfiguration (Fin.cons none B) :=
    ⟨Fin.cons_injective_iff.2 ⟨fun ⟨i, hi⟩ => h i hi, hB.1⟩, by rw [ha]; exact hB.2⟩
  rw [labels, labels, if_pos hB, if_pos hc, ha]
  intro x hx
  obtain ⟨h₁, h₂, h₃⟩ := mem_labelsOn.1 hx
  exact mem_labelsOn.2 ⟨h₁, h₂, fun e _ => h₃ e hm⟩

/-- The whole circle alone carries exactly the relations. -/
theorem labels_none : labels k C 1 (Fin.cons none ![]) = relations k C := by
  have ha : arcs (Fin.cons none (![] : Fin 0 → Option Arc)) = ∅ := by
    ext a; simp [arcs]
  rw [labels, if_pos ⟨Function.injective_of_subsingleton _,
    fun a ha' => absurd (ha ▸ ha') (Set.notMem_empty a)⟩, ha]
  ext x
  simp [mem_labelsOn]

variable (k C)

/-- The blob chains with the whole circle admitted. -/
abbrev Chains (m : ℕ) : Type (max u v w) :=
  SignedComplex.Chains (labels k C) labels_comp_perm m

/-- The class of a tuple of blobs with a field. -/
abbrev gen {m : ℕ} (B : Fin m → Option Arc) (x : Fields k C) : Chains k C m :=
  SignedComplex.gen (labels k C) labels_comp_perm B x

/-- Forgetting one blob, with signs. -/
abbrev boundary (m : ℕ) : Chains k C (m + 1) →ₗ[k] Chains k C m :=
  SignedComplex.boundary (labels k C) labels_comp_perm labels_le_succAbove m

theorem gen_eq {m : ℕ} (B : Fin m → Option Arc) (x : ↥(labels k C m B)) :
    gen k C B x.1 = Submodule.Quotient.mk (SignedComplex.single (labels k C) B x) :=
  SignedComplex.gen_eq (labels k C) labels_comp_perm B x

theorem gen_comp_perm {m : ℕ} (B : Fin m → Option Arc) (σ : Equiv.Perm (Fin m)) (x : Fields k C) :
    gen k C (B ∘ σ) x = (Equiv.Perm.sign σ : ℤ) • gen k C B x :=
  SignedComplex.gen_comp_perm (labels k C) labels_comp_perm B σ x

theorem boundary_gen {m : ℕ} {B : Fin (m + 1) → Option Arc} {x : Fields k C}
    (hx : x ∈ labels k C (m + 1) B) :
    boundary k C m (gen k C B x) =
      ∑ i : Fin (m + 1), (-1 : k) ^ (i : ℕ) • gen k C (B ∘ i.succAbove) x :=
  SignedComplex.boundary_gen (labels k C) labels_comp_perm labels_le_succAbove hx

theorem gen_zero {m : ℕ} (B : Fin m → Option Arc) : gen k C B 0 = 0 := by
  show gen k C B ((0 : ↥(labels k C m B)) : Fields k C) = 0
  rw [gen_eq]
  simp

theorem gen_eq_zero_of_repeated {m : ℕ} {B : Fin m → Option Arc} (h : ∃ i, B i = none)
    (x : Fields k C) : gen k C (Fin.cons none B) x = 0 := by
  by_cases hx : x ∈ labels k C (m + 1) (Fin.cons none B)
  · rw [labels, if_neg fun hc => (Fin.cons_injective_iff.1 hc.1).1 h, Submodule.mem_bot] at hx
    rw [hx, gen_zero]
  · exact dif_neg hx

/-- Adjoining the whole circle, on one tuple. -/
def adjoinPre {m : ℕ} (B : Fin (m + 1) → Option Arc) :
    ↥(labels k C (m + 1) B) →ₗ[k] Chains k C (m + 2) :=
  if h : labels k C (m + 1) B ≤ labels k C (m + 2) (Fin.cons none B) then
    (SignedComplex.orderRelations (labels k C) labels_comp_perm (m + 2)).mkQ ∘ₗ
      DirectSum.lof k _ (fun B => ↥(labels k C (m + 2) B)) (Fin.cons none B) ∘ₗ
      Submodule.inclusion h
  else 0

theorem adjoinPre_apply {m : ℕ} (B : Fin (m + 1) → Option Arc) (x : ↥(labels k C (m + 1) B)) :
    adjoinPre k C B x = gen k C (Fin.cons none B) x.1 := by
  by_cases h : labels k C (m + 1) B ≤ labels k C (m + 2) (Fin.cons none B)
  · rw [adjoinPre, dif_pos h]
    show _ = gen k C (Fin.cons none B) (⟨x.1, h x.2⟩ : ↥(labels k C (m + 2) _)).1
    rw [gen_eq]
    rfl
  · rw [adjoinPre, dif_neg h, gen_eq_zero_of_repeated, LinearMap.zero_apply]
    by_contra hn
    exact h (labels_le_cons (not_exists.1 hn) m.succ_pos)

/-- Adjoining the whole circle in front. -/
def adjoin (m : ℕ) : Chains k C (m + 1) →ₗ[k] Chains k C (m + 2) :=
  (SignedComplex.orderRelations (labels k C) labels_comp_perm (m + 1)).liftQ
    (DirectSum.toModule k _ _ (adjoinPre k C)) (Submodule.span_le.2 (by
      rintro _ ⟨⟨B, σ, x⟩, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_zsmul]
      erw [DirectSum.toModule_lof, DirectSum.toModule_lof]
      rw [adjoinPre_apply, adjoinPre_apply, sub_eq_zero]
      have e : (Fin.cons none (B ∘ σ) : Fin (m + 2) → Option Arc) =
          Fin.cons none B ∘ Equiv.Perm.decomposeFin.symm (0, σ) := by
        funext j; refine Fin.cases ?_ (fun j => ?_) j <;> simp
      rw [e, gen_comp_perm, Equiv.Perm.decomposeFin.symm_sign, if_pos rfl, one_mul]))

theorem adjoin_gen {m : ℕ} {B : Fin (m + 1) → Option Arc} {x : Fields k C}
    (hx : x ∈ labels k C (m + 1) B) :
    adjoin k C m (gen k C B x) = gen k C (Fin.cons none B) x := by
  rw [show gen k C B x = _ from gen_eq k C B ⟨x, hx⟩]
  exact (DirectSum.toModule_lof k (φ := adjoinPre k C) B ⟨x, hx⟩).trans
    (adjoinPre_apply k C B ⟨x, hx⟩)

/-- Adjoining the whole circle contracts each diagram onto its boundary. -/
theorem boundary_adjoin_add {m : ℕ} {B : Fin (m + 1) → Option Arc} {x : Fields k C}
    (hx : x ∈ labels k C (m + 1) B) :
    boundary k C (m + 1) (gen k C (Fin.cons none B) x) +
      ∑ i : Fin (m + 1), (-1 : k) ^ (i : ℕ) • gen k C (Fin.cons none (B ∘ i.succAbove)) x =
      gen k C B x := by
  by_cases hn : ∃ i, B i = none
  · obtain ⟨i, hi⟩ := hn
    rw [gen_eq_zero_of_repeated k C ⟨i, hi⟩, map_zero, zero_add,
      Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hji => by
        obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq hji.symm
        rw [gen_eq_zero_of_repeated k C ⟨i', by simp [hi', hi]⟩, smul_zero]]
    have e : (Fin.cons none (B ∘ i.succAbove) : Fin (m + 1) → Option Arc) =
        B ∘ i.cycleRange.symm := by
      funext j
      refine Fin.cases ?_ (fun j => ?_) j <;> simp [hi]
    rw [e, gen_comp_perm, Equiv.Perm.sign_symm, Fin.sign_cycleRange,
      ← Int.cast_smul_eq_zsmul k, smul_smul]
    simp [← mul_pow]
  · push Not at hn
    rw [boundary_gen k C (labels_le_cons hn m.succ_pos hx), Fin.sum_univ_succ,
      Fin.val_zero, pow_zero, one_smul]
    have e0 : (Fin.cons none B : Fin (m + 2) → Option Arc) ∘ Fin.succAbove 0 = B := by
      funext j; simp
    have es : ∀ i : Fin (m + 1), (Fin.cons none B : Fin (m + 2) → Option Arc) ∘ i.succ.succAbove =
        Fin.cons none (B ∘ i.succAbove) := fun i => by
      funext j; refine Fin.cases ?_ (fun j => ?_) j <;> simp
    simp only [e0, es, Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul,
      Finset.sum_neg_distrib]
    abel

/-- The field of a chain of degree zero. -/
def field : Chains k C 0 →ₗ[k] Fields k C :=
  SignedComplex.chainsZeroLift (labels k C) labels_comp_perm fun B => (labels k C 0 B).subtype

theorem field_boundary_gen {B : Fin 1 → Option Arc} {x : Fields k C} (hx : x ∈ labels k C 1 B) :
    field k C (boundary k C 0 (gen k C B x)) = x := by
  rw [boundary_gen k C hx, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul, field]
  exact SignedComplex.chainsZeroLift_gen _ _ _ (labels_le_succAbove B 0 hx)

theorem field_boundary_mem (q : Chains k C 1) : field k C (boundary k C 0 q) ∈ relations k C := by
  induction q using Submodule.Quotient.induction_on with | _ z => ?_
  induction z using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => rw [Submodule.Quotient.mk_add, map_add, map_add]; exact add_mem ha hb
  | of B x =>
    rw [← DirectSum.lof_eq_of k, ← gen_eq k C B x, field_boundary_gen k C x.2]
    have hx := x.2
    cases hB : B 0 with
    | none =>
      have e : B = Fin.cons none ![] := funext fun j => by fin_cases j; simpa using hB
      exact (congrArg (labels k C 1) e).trans labels_none ▸ hx
    | some a =>
      have e : B = some ∘ ![a] := funext fun j => by fin_cases j; simpa using hB
      refine Submodule.mem_iSup_of_mem a ?_
      exact (congrArg (labels k C 1) e).trans (labels_some ⟨Function.injective_of_subsingleton _,
        fun i j h => absurd (Subsingleton.elim i j) h⟩) ▸ hx

/-- A relation as a label of the whole circle alone. -/
def ofRelation : relations k C →ₗ[k] Chains k C 1 :=
  (SignedComplex.orderRelations (labels k C) labels_comp_perm 1).mkQ ∘ₗ
    DirectSum.lof k _ (fun B => ↥(labels k C 1 B)) (Fin.cons none ![]) ∘ₗ
    Submodule.inclusion labels_none.ge

theorem ofRelation_apply (y : relations k C) :
    ofRelation k C y = gen k C (Fin.cons none ![]) y.1 :=
  (gen_eq k C _ ⟨y.1, labels_none.ge y.2⟩).symm

/-- In degree one the failure of the contraction is the whole circle with the field of the
boundary. -/
theorem boundary_adjoin_zero (q : Chains k C 1) :
    boundary k C 1 (adjoin k C 0 q) +
      ofRelation k C ⟨field k C (boundary k C 0 q), field_boundary_mem k C q⟩ = q := by
  suffices boundary k C 1 ∘ₗ adjoin k C 0 + ofRelation k C ∘ₗ
      LinearMap.codRestrict (relations k C) (field k C ∘ₗ boundary k C 0)
        (field_boundary_mem k C) = LinearMap.id from LinearMap.congr_fun this q
  refine Submodule.linearMap_qext _ (DirectSum.linearMap_ext k fun B => LinearMap.ext fun x => ?_)
  show boundary k C 1
      (adjoin k C 0 (Submodule.Quotient.mk (SignedComplex.single (labels k C) B x))) +
    ofRelation k C ⟨field k C (boundary k C 0
      (Submodule.Quotient.mk (SignedComplex.single (labels k C) B x))), _⟩ = _
  rw [ofRelation_apply]
  simp only [← gen_eq k C B x]
  rw [adjoin_gen k C x.2, field_boundary_gen k C x.2]
  have hb := boundary_adjoin_add k C (m := 0) x.2
  rw [Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul,
    show B ∘ Fin.succAbove 0 = (![] : Fin 0 → Option Arc) from funext fun j => j.elim0] at hb
  exact hb.trans (gen_eq k C B x)

/-- Above degree one adjoining the whole circle is a contraction. -/
theorem boundary_adjoin_succ (m : ℕ) (q : Chains k C (m + 2)) :
    boundary k C (m + 2) (adjoin k C (m + 1) q) + adjoin k C m (boundary k C (m + 1) q) = q := by
  suffices boundary k C (m + 2) ∘ₗ adjoin k C (m + 1) + adjoin k C m ∘ₗ boundary k C (m + 1) =
      LinearMap.id from LinearMap.congr_fun this q
  refine Submodule.linearMap_qext _ (DirectSum.linearMap_ext k fun B => LinearMap.ext fun x => ?_)
  show boundary k C (m + 2) (adjoin k C (m + 1)
      (Submodule.Quotient.mk (SignedComplex.single (labels k C) B x))) +
    adjoin k C m (boundary k C (m + 1)
      (Submodule.Quotient.mk (SignedComplex.single (labels k C) B x))) = _
  rw [← gen_eq k C B x, adjoin_gen k C x.2, boundary_gen k C x.2, map_sum]
  refine Eq.trans ?_ ((boundary_adjoin_add k C x.2).trans (gen_eq k C B x))
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, adjoin_gen k C (labels_le_succAbove B i x.2)]

/-- With the whole circle admitted as a blob, every cycle of positive degree bounds. -/
theorem exists_boundary_eq (m : ℕ) (q : Chains k C (m + 1))
    (hq : boundary k C m q = 0) : ∃ r, boundary k C (m + 1) r = q := by
  refine ⟨adjoin k C m q, ?_⟩
  cases m with
  | zero =>
    have h := boundary_adjoin_zero k C q
    rwa [show (⟨field k C (boundary k C 0 q), field_boundary_mem k C q⟩ : relations k C) = 0 from
      Subtype.ext (by simp [hq]), map_zero, add_zero] at h
  | succ m =>
    have h := boundary_adjoin_succ k C m q
    rwa [hq, map_zero, add_zero] at h

end BlobComplex.Circle.WholeCircle

end
