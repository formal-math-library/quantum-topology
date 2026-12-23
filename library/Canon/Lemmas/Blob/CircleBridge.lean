import Canon.BlobComplex.Circle
import Canon.Lemmas.Blob.Shrink
import Canon.Lemmas.Blob.Orientation

/-! # The blob complex of the circle as oriented chains

A blob diagram goes to the oriented chain on the set of its arcs, with its field seen in the module
of markings. This identifies the blob complex of the circle with the blob chains on arcs with
disjoint interiors or nested, so its homology is that of the blob chains without cut points.

## Main results

* `BlobComplex.exists_homologyEquiv_blobHomology`: the homology of the blob complex of the circle
  is the homology of the oriented blob chains.
-/

namespace BlobComplex

open CategoryTheory Finsupp

universe u v w

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C]
  [CategoryTheory.Linear k C]

/-- The fields avoiding a set are those supported on markings without points in it. -/
theorem fieldsEquiv_mem_avoidFields {A : Set UnitAddCircle} {x : Circle.Fields k C} :
    fieldsEquiv k C x ∈ avoidFields k C A ↔
      ∀ M : Circle.Marking C, x M ≠ 0 → ∀ p ∈ M.points, p ∉ A := by
  classical
  let keep : Circle.Fields k C →ₗ[k] Circle.Fields k C := DirectSum.toModule k _ _ fun M ↦
    if ∀ p ∈ M.points, p ∉ A then (DirectSum.lof k _ _ M : _ →ₗ[k] Circle.Fields k C) else 0
  have hkeep : ∀ (y : Circle.Fields k C) M, keep y M = if ∀ p ∈ M.points, p ∉ A then y M else 0 := by
    intro y M
    induction y using DirectSum.induction_on with
    | zero => simp
    | add a b ha hb =>
      rw [map_add, DirectSum.add_apply, ha, hb, DirectSum.add_apply]
      split_ifs <;> simp
    | of i t =>
      rw [← DirectSum.lof_eq_of k, DirectSum.toModule_lof]
      by_cases hi : i = M
      · subst hi
        by_cases hA : ∀ p ∈ i.points, p ∉ A
        · rw [if_pos hA, if_pos hA]
        · simp [if_neg hA]
      · have h0 : (DirectSum.lof k _ _ i t : Circle.Fields k C) M = 0 := by
          rw [DirectSum.lof_eq_of]
          exact DirectSum.of_eq_of_ne _ _ _ (Ne.symm hi)
        by_cases hA : ∀ p ∈ i.points, p ∉ A
        · rw [if_pos hA, h0, ite_self]
        · simp [if_neg hA, h0]
  have hcomm : (avoidMap k C A).comp (fieldsEquiv k C).toLinearMap =
      (fieldsEquiv k C).toLinearMap.comp keep := by
    refine DirectSum.linearMap_ext k fun M ↦ PiTensorProduct.ext (MultilinearMap.ext fun f ↦ ?_)
    change avoidMap k C A (fieldsEquiv k C (M.field k f)) =
      fieldsEquiv k C (keep (DirectSum.lof k _ _ M (PiTensorProduct.tprod k f)))
    rw [fieldsEquiv_field, avoidMap_field, DirectSum.toModule_lof]
    by_cases hA : ∀ p ∈ M.points, p ∉ A
    · rw [if_pos hA, if_pos (show ∀ p ∈ (ofLabels M f).pts, p ∉ A from hA)]
      exact fieldsEquiv_field.symm
    · rw [if_neg hA, if_neg (show ¬∀ p ∈ (ofLabels M f).pts, p ∉ A from hA), LinearMap.zero_apply,
        map_zero]
  have hx : avoidMap k C A (fieldsEquiv k C x) = fieldsEquiv k C (keep x) :=
    LinearMap.congr_fun hcomm x
  rw [mem_avoidFields, hx, (fieldsEquiv k C).injective.eq_iff]
  constructor
  · intro h M hM
    by_contra hA
    rw [← h, hkeep, if_neg hA] at hM
    exact hM rfl
  · intro h
    refine DFinsupp.ext fun M ↦ (hkeep x M).trans ?_
    by_cases hA : ∀ p ∈ M.points, p ∉ A
    · rw [if_pos hA]
    · rw [if_neg hA]
      by_contra hne
      exact hA (h M (Ne.symm hne))

variable [LinearOrder Circle.Arc]

omit [CommRing k] [Category.{v} C] [Preadditive C] in
/-- Distinct arcs form a configuration exactly when any two of them have disjoint interiors or are
nested. -/
theorem isTouching_image_iff {m : ℕ} {B : Fin m → Circle.Arc} (hB : Function.Injective B) :
    IsTouching (Finset.univ.image B) ↔ Circle.IsConfiguration B := by
  constructor
  · exact fun h ↦ ⟨hB, fun i j _ ↦ h _ (Finset.mem_image_of_mem B (Finset.mem_univ i)) _
      (Finset.mem_image_of_mem B (Finset.mem_univ j))⟩
  · intro h I hI J hJ
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hI
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hJ
    rcases eq_or_ne i j with rfl | hij
    · exact Or.inr (Or.inl subset_rfl)
    · exact h.2 i j hij

/-- The labels of a configuration are the fields allowed on its set of arcs. -/
theorem mem_blobLabels_iff {m : ℕ} {B : Fin m → Circle.Arc} (hB : Circle.IsConfiguration B)
    {x : Circle.Fields k C} :
    x ∈ Circle.blobLabels k C B ↔ fieldsEquiv k C x ∈ touchingFields k C (Finset.univ.image B) := by
  rw [touchingFields, if_pos ((isTouching_image_iff hB.1).2 hB), mem_arcLabels,
    Circle.mem_blobLabels,
    fieldsEquiv_mem_avoidFields]
  have hA : (∀ M : Circle.Marking C, x M ≠ 0 → ∀ p ∈ M.points,
      p ∉ {q | ∃ J ∈ Finset.univ.image B, q ∈ arcEnds J}) ↔
      ∀ M : Circle.Marking C, x M ≠ 0 → ∀ i, M.Avoids (B i) := by
    refine forall_congr' fun M ↦ forall_congr' fun _ ↦ ⟨fun h i ↦ ?_, ?_⟩
    · exact ⟨fun hp ↦ h _ hp ⟨B i, by simp, Or.inl rfl⟩,
        fun hp ↦ h _ hp ⟨B i, by simp, Or.inr rfl⟩⟩
    · rintro h p hp ⟨J, hJ, hpJ⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hJ
      rcases hpJ with rfl | rfl
      exacts [(h i).1 hp, (h i).2 hp]
  rw [hA]
  refine and_congr_right fun hav ↦ ⟨fun h J hJ ↦ ?_, fun h i hi ↦ ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hJ.1
    rw [mergeArc, ← fieldsEquiv_evaluateWithin _ fun M hM ↦ hav M hM i,
      h i fun j hj ↦ hB.1 (hJ.2 _ (Finset.mem_image_of_mem B (Finset.mem_univ j)) hj), map_zero]
  · refine (fieldsEquiv k C).injective ?_
    rw [map_zero, fieldsEquiv_evaluateWithin _ fun M hM ↦ hav M hM i]
    refine h (B i) ⟨Finset.mem_image_of_mem B (Finset.mem_univ i), fun I hI hIi ↦ ?_⟩
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hI
    rw [hi j hIi]

/-- The oriented chain of a blob diagram is a blob chain. -/
theorem orient_mem_blobChains {m : ℕ} {B : Fin m → Circle.Arc} (hB : Circle.IsConfiguration B)
    {x : Circle.Fields k C} (hx : x ∈ Circle.blobLabels k C B) :
    orient k (MarkingModule k C) B (fieldsEquiv k C x) ∈ touchingChains k C m := by
  obtain ⟨e, he⟩ := orient_eq_single k (M := MarkingModule k C) B
  rw [(he _).1]
  intro S
  have hcard : (Finset.univ.image B).card = m := by
    rw [Finset.card_image_of_injective _ hB.1, Finset.card_univ, Fintype.card_fin]
  by_cases hS : S = Finset.univ.image B
  · subst hS
    rw [Finsupp.single_eq_same]
    exact ⟨Submodule.smul_mem _ _ ((mem_blobLabels_iff k hB).1 hx), fun h ↦ absurd hcard h⟩
  · rw [Finsupp.single_eq_of_ne hS]
    exact ⟨zero_mem _, fun _ ↦ rfl⟩

variable (C) in
/-- A blob diagram as the oriented chain on its set of arcs. -/
noncomputable def orientedDiagram (m : ℕ) :
    Circle.Chains k C m →ₗ[k] (Finset Circle.Arc →₀ MarkingModule k C) :=
  letI : DecidableEq Circle.Arc := fun a b ↦ Classical.propDecidable (a = b)
  (Circle.orderRelations k C m).liftQ
    (DirectSum.toModule k _ _ fun B ↦
      (orient k (MarkingModule k C) B.1).comp
        ((fieldsEquiv k C).toLinearMap.comp (Circle.blobLabels k C B.1).subtype))
    (by
      rw [Circle.orderRelations, Submodule.span_le]
      rintro _ ⟨B, σ, x, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_zsmul, DirectSum.toModule_lof,
        DirectSum.toModule_lof, sub_eq_zero]
      exact orient_comp_perm k σ B.1 _)

/-- The oriented chain of a generator. -/
theorem orientedDiagram_gen {m : ℕ} {B : Fin m → Circle.Arc} (hB : Circle.IsConfiguration B)
    {x : Circle.Fields k C} (hx : x ∈ Circle.blobLabels k C B) :
    orientedDiagram k C m (Circle.gen k B x) =
      orient k (MarkingModule k C) B (fieldsEquiv k C x) := by
  rw [Circle.gen_eq k ⟨B, hB⟩ ⟨x, hx⟩, orientedDiagram, Submodule.liftQ_apply,
    DirectSum.toModule_lof]
  rfl

omit [LinearOrder Circle.Arc] in
/-- Statements about chains linear in the chain follow from those on generators. -/
theorem chains_induction {m : ℕ} {p : Circle.Chains k C m → Prop} (h0 : p 0)
    (hadd : ∀ a b, p a → p b → p (a + b))
    (hgen : ∀ (B : Fin m → Circle.Arc), Circle.IsConfiguration B →
      ∀ x ∈ Circle.blobLabels k C B, p (Circle.gen k B x))
    (q : Circle.Chains k C m) : p q := by
  let : DecidableEq Circle.Arc := fun a b ↦ Classical.propDecidable (a = b)
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ q
  induction z using DirectSum.induction_on with
  | zero => rw [map_zero]; exact h0
  | add a b ha hb => rw [map_add]; exact hadd _ _ ha hb
  | of B x =>
    have h := hgen B.1 B.2 x.1 x.2
    rw [Circle.gen_eq k B x, DirectSum.lof_eq_of] at h
    exact h

/-- Chains go to blob chains. -/
theorem orientedDiagram_mem {m : ℕ} (q : Circle.Chains k C m) :
    orientedDiagram k C m q ∈ touchingChains k C m := by
  induction q using chains_induction k with
  | h0 => rw [map_zero]; exact zero_mem _
  | hadd a b ha hb => rw [map_add]; exact add_mem ha hb
  | hgen B hB x hx => rw [orientedDiagram_gen k hB hx]; exact orient_mem_blobChains k hB hx

/-- The boundary of diagrams becomes the boundary of oriented chains. -/
theorem orientedDiagram_boundary {m : ℕ} (q : Circle.Chains k C (m + 1)) :
    orientedDiagram k C m (Circle.boundary k C m q) =
      boundary k Circle.Arc (MarkingModule k C) (orientedDiagram k C (m + 1) q) := by
  induction q using chains_induction k with
  | h0 => simp only [map_zero]
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hgen B hB x hx =>
    rw [orientedDiagram_gen k hB hx, Circle.boundary_gen k hB hx, map_sum, boundary_orient]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, orientedDiagram_gen k (hB.comp Fin.succAbove_right_injective)
      (Circle.blobLabels_le k hB.1 i hx)]

omit [LinearOrder Circle.Arc] in
/-- Generators are additive in allowed fields. -/
theorem gen_add {m : ℕ} {B : Fin m → Circle.Arc} (hB : Circle.IsConfiguration B)
    {x y : Circle.Fields k C} (hx : x ∈ Circle.blobLabels k C B)
    (hy : y ∈ Circle.blobLabels k C B) :
    Circle.gen k B (x + y) = Circle.gen k B x + Circle.gen k B y := by
  rw [Circle.gen_eq k ⟨B, hB⟩ ⟨x, hx⟩, Circle.gen_eq k ⟨B, hB⟩ ⟨y, hy⟩,
    ← Submodule.Quotient.mk_add, ← map_add]
  exact Circle.gen_eq k ⟨B, hB⟩ ⟨x + y, add_mem hx hy⟩

open Classical in
variable (C) in
/-- The chain of diagrams with the arcs of each set listed in increasing order. -/
noncomputable def sortedDiagram (m : ℕ) (c : Finset Circle.Arc →₀ MarkingModule k C) :
    Circle.Chains k C m :=
  ∑ S ∈ c.support, if h : S.card = m then
    Circle.gen k (S.orderEmbOfFin h) ((fieldsEquiv k C).symm (c S)) else 0

omit [LinearOrder Circle.Arc] in
/-- A diagram on a set of arcs with coefficient zero is zero. -/
theorem gen_zero {m : ℕ} (B : Fin m → Circle.Arc) : Circle.gen k B (0 : Circle.Fields k C) = 0 := by
  rw [Circle.gen]
  split_ifs with h
  · rw [show (⟨0, h.2⟩ : Circle.blobLabels k C B) = 0 from rfl, map_zero, Submodule.Quotient.mk_zero]
  · rfl

/-- Coefficients of blob chains over sets of the right size give allowed diagrams. -/
theorem isConfiguration_of_mem_touchingFields {m : ℕ} {S : Finset Circle.Arc} (h : S.card = m)
    {y : MarkingModule k C} (hy : y ∈ touchingFields k C S) (hne : y ≠ 0) :
    Circle.IsConfiguration (S.orderEmbOfFin h) ∧
      (fieldsEquiv k C).symm y ∈ Circle.blobLabels k C (S.orderEmbOfFin h) := by
  have hl : IsTouching S := by
    by_contra hn
    exact hne (by simpa [touchingFields, hn] using hy)
  have himg : Finset.univ.image (S.orderEmbOfFin h) = S := Finset.image_orderEmbOfFin_univ S h
  have hc : Circle.IsConfiguration (S.orderEmbOfFin h) :=
    (isTouching_image_iff (S.orderEmbOfFin h).injective).1 (by rwa [himg])
  refine ⟨hc, (mem_blobLabels_iff k hc).2 ?_⟩
  rw [himg, LinearEquiv.apply_symm_apply]
  exact hy

/-- The sorted diagram can be computed over any larger set of indices. -/
theorem sortedDiagram_eq_sum {m : ℕ} (c : Finset Circle.Arc →₀ MarkingModule k C)
    {T : Finset (Finset Circle.Arc)} (hT : c.support ⊆ T) :
    sortedDiagram k C m c = ∑ S ∈ T, if h : S.card = m then
      Circle.gen k (S.orderEmbOfFin h) ((fieldsEquiv k C).symm (c S)) else 0 := by
  classical
  refine Finset.sum_subset hT fun S _ hS ↦ ?_
  split_ifs
  · rw [Finsupp.notMem_support_iff.1 hS, map_zero, gen_zero]
  · rfl

/-- On blob chains the sorted diagram is additive. -/
theorem sortedDiagram_add {m : ℕ} {a b : Finset Circle.Arc →₀ MarkingModule k C}
    (ha : a ∈ touchingChains k C m) (hb : b ∈ touchingChains k C m) :
    sortedDiagram k C m (a + b) = sortedDiagram k C m a + sortedDiagram k C m b := by
  classical
  rw [sortedDiagram_eq_sum k (a + b) Finsupp.support_add,
    sortedDiagram_eq_sum k a Finset.subset_union_left,
    sortedDiagram_eq_sum k b Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  split_ifs with h
  · rw [Finsupp.add_apply]
    by_cases hA : a S = 0
    · simp [hA, gen_zero]
    by_cases hB : b S = 0
    · simp [hB, gen_zero]
    obtain ⟨hc, hx⟩ := isConfiguration_of_mem_touchingFields k h
      (ha S).1 hA
    obtain ⟨-, hy⟩ := isConfiguration_of_mem_touchingFields k h
      (hb S).1 hB
    rw [map_add, gen_add k hc hx hy]
  · rw [add_zero]

/-- Sorting the oriented chain of a chain gives the chain back. -/
theorem sortedDiagram_orientedDiagram {m : ℕ} (q : Circle.Chains k C m) :
    sortedDiagram k C m (orientedDiagram k C m q) = q := by
  classical
  induction q using chains_induction k with
  | h0 => simp [sortedDiagram]
  | hadd a b ha hb =>
    rw [map_add, sortedDiagram_add k (orientedDiagram_mem k a) (orientedDiagram_mem k b), ha, hb]
  | hgen B hB x hx =>
    have hcard : (Finset.univ.image B).card = m := by
      rw [Finset.card_image_of_injective _ hB.1, Finset.card_univ, Fintype.card_fin]
    let e := (Finset.univ.image B).orderEmbOfFin hcard
    have hmem : ∀ i, ∃ j, e j = B i := fun i ↦ by
      rw [← Set.mem_range, Finset.range_orderEmbOfFin]
      simp
    choose g hg using hmem
    have hginj : Function.Injective g := fun a b h ↦ hB.1 (by rw [← hg a, ← hg b, h])
    let σ : Equiv.Perm (Fin m) := Equiv.ofBijective g (Finite.injective_iff_bijective.1 hginj)
    have hBe : B = e ∘ σ := funext fun i ↦ (hg i).symm
    have hc : Circle.IsConfiguration e :=
      (isTouching_image_iff e.injective).1
        ((Finset.image_orderEmbOfFin_univ _ hcard).symm ▸ (isTouching_image_iff hB.1).2 hB)
    have hxe : x ∈ Circle.blobLabels k C e := by
      rw [← Circle.blobLabels_comp_perm k e σ, ← hBe]
      exact hx
    rw [orientedDiagram_gen k hB hx,
      show Circle.gen k B x = (Equiv.Perm.sign σ : ℤ) • Circle.gen k e x from
        (congrArg (Circle.gen k · x) hBe).trans (Circle.gen_comp_perm k e σ x),
      show orient k (MarkingModule k C) B (fieldsEquiv k C x) = Finsupp.single (Finset.univ.image B)
          ((Equiv.Perm.sign σ : ℤ) • fieldsEquiv k C x) from
        (congrArg (orient k (MarkingModule k C) · _) hBe).trans (by
          rw [orient_comp_perm, orient_orderEmbOfFin, Finsupp.smul_single])]
    rw [sortedDiagram_eq_sum k _ Finsupp.support_single_subset, Finset.sum_singleton,
      dif_pos hcard, Finsupp.single_eq_same, map_zsmul, LinearEquiv.symm_apply_apply]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · simp only [h, Units.val_one, one_smul]
      rfl
    · simp only [h, Units.val_neg, Units.val_one, neg_one_zsmul]
      refine eq_neg_of_add_eq_zero_left ?_
      rw [← gen_add k hc (neg_mem hxe) hxe, neg_add_cancel, gen_zero]

/-- Every blob chain comes from a chain of diagrams. -/
theorem exists_orientedDiagram_eq {m : ℕ} {c : Finset Circle.Arc →₀ MarkingModule k C}
    (hc : c ∈ touchingChains k C m) : ∃ q, orientedDiagram k C m q = c := by
  classical
  refine ⟨sortedDiagram k C m c, ?_⟩
  rw [sortedDiagram, map_sum]
  conv_rhs => rw [← Finsupp.sum_single c]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hne := Finsupp.mem_support_iff.1 hS
  have h : S.card = m := by
    by_contra h
    exact hne ((hc S).2 h)
  obtain ⟨hB, hx⟩ := isConfiguration_of_mem_touchingFields k h
    (hc S).1 hne
  rw [dif_pos h, orientedDiagram_gen k hB hx, orient_orderEmbOfFin, LinearEquiv.apply_symm_apply]

variable (C) in
/-- The homology of the blob complex of the circle is the homology of the blob chains without cut
points. -/
theorem exists_homologyEquiv_blobHomology
    (hlt : ∀ I J : Circle.Arc, I.length < J.length → I < J) (n : ℕ) :
    Nonempty (((Circle.blobComplex k C).homology n : Type (max u v w)) ≃ₗ[k]
      BlobHomology (cutFields k C) n) := by
  obtain ⟨e'⟩ := exists_homologyEquiv_touchingFields k (C := C) hlt n
  have hd (i : ℕ) : ((Circle.blobComplex k C).d (i + 1) i).hom = Circle.boundary k C i :=
    congrArg ModuleCat.Hom.hom (ChainComplex.of_d (fun m ↦ ModuleCat.of k (Circle.Chains k C m))
      (fun m ↦ ModuleCat.ofHom (Circle.boundary k C m)) i)
  obtain ⟨e⟩ := exists_homologyEquiv_blobHomology_of_range (A := touchingFamily k C)
    (Circle.blobComplex k C) (orientedDiagram k C)
    (fun m ↦ Function.LeftInverse.injective (sortedDiagram_orientedDiagram k))
    (fun m ↦ le_antisymm (by rintro _ ⟨q, rfl⟩; exact orientedDiagram_mem k q)
      fun c hc ↦ exists_orientedDiagram_eq k hc)
    (fun m q ↦ (congrArg (orientedDiagram k C m) (LinearMap.congr_fun (hd m) q)).trans
      (orientedDiagram_boundary k q)) n
  exact ⟨e.trans e'⟩

end BlobComplex
