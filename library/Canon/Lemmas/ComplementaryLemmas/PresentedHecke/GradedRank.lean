import Canon.Lemmas.ComplementaryLemmas.PresentedHecke.HomParts
import Canon.Lemmas.ComplementaryLemmas.PresentedHecke.OneColourGrading
import Canon.RepresentationTheory.Soergel.IntersectionForm

/-!
# Graded ranks of morphism spaces

The graded rank of a space of morphisms of a graded model of the Soergel calculus, modulo a
submodule spanned by homogeneous morphisms, is read off from homogeneous generators that are
independent modulo the polynomials of positive degree.

## Main results

* `ComplementaryLemmas.SoergelCalculus.gradedRank_eq_sum`
* `ComplementaryLemmas.SoergelCalculus.coeff_gradedRank`
-/

noncomputable section

universe u w

open Module CategoryTheory MonoidalCategory CoxeterMatrix.Realization LaurentPolynomial

namespace ComplementaryLemmas.SoergelCalculus

/-- The multiplicities of a finite family of integers give the sum of the powers of `T`. -/
theorem multiplicityPoly_card {ι : Type*} [Fintype ι] (d : ι → ℤ) :
    multiplicityPoly (fun i => Nat.card {j // d j = i}) = ∑ j, T (d j) := by
  classical
  have hf : (Function.support fun i => Nat.card {j // d j = i}).Finite := by
    refine (Set.finite_range d).subset fun i hi => ?_
    by_contra h
    have : IsEmpty {j // d j = i} := ⟨fun j => h ⟨j, j.2⟩⟩
    exact hi Nat.card_of_isEmpty
  unfold multiplicityPoly
  rw [dif_pos hf]
  refine AddMonoidAlgebra.ext (Finsupp.ext fun i => ?_)
  change Nat.card {j // d j = i} = (∑ j, AddMonoidAlgebra.single (d j) 1 : ℕ[T;T⁻¹]).coeff i
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.cast_id]

section Ring

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type u} [CommRing k] [AddCommGroup h] [Module k h]
  [Module.Free k h] [Module.Finite k h] {P : M.Realization k h} {W : Type*} [Group W]
  {cs : CoxeterSystem M W} {D : P.DiagrammaticHeckeModel.{_, w} cs} (G : D.Grading)

/-- The graded rank from homogeneous generators that are independent modulo the polynomials of
positive degree. -/
theorem gradedRank_eq_sum [Nontrivial k] {X Y : D.C} {N L : Submodule k (X ⟶ Y)}
    {ι : Type*} [Fintype ι] (e : ι → (X ⟶ Y)) (d : ι → ℤ) (heN : ∀ j, e j ∈ N)
    (hed : ∀ j, e j ∈ G.deg X Y (d j))
    (hK : HomGrading.IsGraded G.toLinearHomGrading (D.augmentationMultiples X Y ⊔ L))
    (hspan : N ≤ Submodule.span k (Set.range e) ⊔ (D.augmentationMultiples X Y ⊔ L))
    (hind : ∀ c : ι → k, ∑ j, c j • e j ∈ D.augmentationMultiples X Y ⊔ L → c = 0) :
    D.gradedRank G N L = ∑ j, T (d j) := by
  classical
  set K := D.augmentationMultiples X Y ⊔ L
  have hsum (i : ℤ) (c : ι → k) : ∑ j : {j // d j = i}, c j • e j =
      ∑ j, if d j = i then c j • e j else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter]
    exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  have key (i : ℤ) : finrank k (↥(N ⊓ G.deg X Y i) ⧸ K.comap (N ⊓ G.deg X Y i).subtype) =
      Nat.card {j // d j = i} := by
    let F : ({j // d j = i} → k) →ₗ[k] ↥(N ⊓ G.deg X Y i) :=
      Fintype.linearCombination k fun j =>
        ⟨e j, heN j, by have := hed j; rwa [j.2] at this⟩
    have hF (c : {j // d j = i} → k) : (F c : X ⟶ Y) = ∑ j, c j • e j := by
      simp [F, Fintype.linearCombination_apply]
    let f := (K.comap (N ⊓ G.deg X Y i).subtype).mkQ ∘ₗ F
    have hinj : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro c hc
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply, hF] at hc
      have h0 := hind (fun j => if hj : d j = i then c ⟨j, hj⟩ else 0) (by
        convert hc using 1
        have := hsum i fun j => if hj : d j = i then c ⟨j, hj⟩ else 0
        refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (this.symm.trans
          (Finset.sum_congr rfl fun j _ => by rw [dif_pos j.2]))
        split_ifs
        · rfl
        · exact zero_smul k _)
      funext j
      simpa [j.2] using congrFun h0 j
    have hsurj : Function.Surjective f := by
      intro q
      obtain ⟨⟨φ, hφ⟩, rfl⟩ := Submodule.mkQ_surjective _ q
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (hspan hφ.1)
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 ha
      refine ⟨fun j => c j, (Submodule.Quotient.eq _).2 ?_⟩
      have hpart : HomGrading.homPart G.toLinearHomGrading X Y i (∑ j, c j • e j) =
          ∑ j : {j // d j = i}, c j • e j := by
        rw [hsum, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul]
        split_ifs with hj
        · rw [HomGrading.homPart_of_mem _ (hj ▸ hed j)]
        · rw [HomGrading.homPart_of_mem_ne _ (hed j) hj, smul_zero]
      have hK' : ∑ j, c j • e j - φ ∈ K := by
        rw [← hab, sub_add_cancel_left]
        exact neg_mem hb
      have := hK.homPart_mem _ hK' i
      rwa [map_sub, hpart, HomGrading.homPart_of_mem _ hφ.2, ← hF] at this
    rw [← (LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_fintype_fun_eq_card,
      Nat.card_eq_fintype_card]
  unfold DiagrammaticHeckeModel.gradedRank
  rw [funext key, multiplicityPoly_card, map_sum]
  exact Finset.sum_congr rfl fun j _ =>
    (AddMonoidAlgebra.mapRingHom_single ..).trans (by rw [map_one]; rfl)

/-- The coefficients of a graded rank are the ranks of the homogeneous parts, if almost all of these
vanish. -/
theorem coeff_gradedRank [Nontrivial k] {X Y : D.C} {N L : Submodule k (X ⟶ Y)}
    (hf : {i | ¬N ⊓ G.deg X Y i ≤ D.augmentationMultiples X Y ⊔ L}.Finite) (i : ℤ) :
    (D.gradedRank G N L).coeff i = finrank k (↥(N ⊓ G.deg X Y i) ⧸
      (D.augmentationMultiples X Y ⊔ L).comap (N ⊓ G.deg X Y i).subtype) := by
  have hs : (Function.support fun i => finrank k (↥(N ⊓ G.deg X Y i) ⧸
      (D.augmentationMultiples X Y ⊔ L).comap (N ⊓ G.deg X Y i).subtype)).Finite := by
    refine hf.subset fun i hi h0 => hi ?_
    have h1 : (D.augmentationMultiples X Y ⊔ L).comap (N ⊓ G.deg X Y i).subtype = ⊤ :=
      eq_top_iff.2 fun x _ => h0 x.2
    change finrank k (↥(N ⊓ G.deg X Y i) ⧸
      (D.augmentationMultiples X Y ⊔ L).comap (N ⊓ G.deg X Y i).subtype) = 0
    rw [h1]
    exact finrank_zero_of_subsingleton
  unfold DiagrammaticHeckeModel.gradedRank multiplicityPoly
  rw [dif_pos hs, AddMonoidAlgebra.coeff_mapRingHom]
  rfl

/-- Morphisms that all vanish modulo lower ones and polynomials have graded rank zero. -/
theorem gradedRank_eq_zero [Nontrivial k] {X Y : D.C} {N L : Submodule k (X ⟶ Y)}
    (hN : N ≤ D.augmentationMultiples X Y ⊔ L) : D.gradedRank G N L = 0 := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun i => ?_)
  rw [coeff_gradedRank G (Set.Finite.subset Set.finite_empty fun i hi => hi (inf_le_left.trans hN))]
  have h1 : (D.augmentationMultiples X Y ⊔ L).comap (N ⊓ G.deg X Y i).subtype = ⊤ :=
    eq_top_iff.2 fun x _ => hN x.2.1
  rw [h1, finrank_zero_of_subsingleton]
  rfl

omit [Module.Free k h] [Module.Finite k h] in
/-- The augmentation kills polynomials of degree different from zero. -/
theorem algebraMapInv_of_mem {i : ℤ} {f : SymmetricAlgebra k (Dual k h)}
    (hf : f ∈ SymmetricAlgebra.doubledIntGrading k (Dual k h) i) (hi : i ≠ 0) :
    SymmetricAlgebra.algebraMapInv f = 0 := by
  refine (iSup₂_le fun n hn => ?_ : SymmetricAlgebra.doubledIntGrading k (Dual k h) i ≤
    LinearMap.ker (SymmetricAlgebra.algebraMapInv (R := k) (M := Dual k h)).toLinearMap) hf
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := n) (by
    rintro rfl; exact hi (by simp [← hn]))
  rw [pow_succ, Submodule.mul_le]
  rintro f - _ ⟨x, rfl⟩
  simp [LinearMap.mem_ker, SymmetricAlgebra.algebraMapInv, SymmetricAlgebra.lift_ι_apply]

/-- The polynomial multiples of positive degree are combinations of homogeneous ones. -/
theorem augmentationMultiples_le {X Y : D.C} {N : Submodule k (X ⟶ Y)}
    (hN : ∀ i j, 0 < i → ∀ r ∈ SymmetricAlgebra.doubledIntGrading k (Dual k h) i,
      ∀ f ∈ G.deg X Y j, D.gens.polyLeft r X ≫ f ∈ N) : D.augmentationMultiples X Y ≤ N := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨r, f, hr, rfl⟩
  have key : ∀ r : SymmetricAlgebra k (Dual k h), D.gens.polyLeft
      (r - algebraMap k _ (SymmetricAlgebra.algebraMapInv r)) X ≫ f ∈ N := by
    have h0 : D.gens.polyLeft 0 X = 0 := by simpa using polyLeft_algebraMap (D := D) 0 X
    intro r
    induction r using DirectSum.Decomposition.inductionOn
      (SymmetricAlgebra.doubledIntGrading k (Dual k h)) with
    | zero => simp [h0]
    | @homogeneous i r =>
      rcases eq_algebraMap_or_pos r.2 with hr | hi | ⟨rfl, c, hc⟩
      · simp [hr, h0]
      · rw [algebraMapInv_of_mem r.2 hi.ne', map_zero, sub_zero]
        exact HomGrading.mem_of_forall_deg G.toLinearHomGrading
          (N := N.comap (Linear.leftComp k _ (D.gens.polyLeft r X)))
          (fun j f hf => hN i j hi r r.2 f hf) f
      · rw [hc, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self, h0,
          Limits.zero_comp]
        exact N.zero_mem
    | add r r' hr hr' =>
      rw [map_add, map_add, add_sub_add_comm, polyLeft_add, Preadditive.add_comp]
      exact N.add_mem hr hr'
  have := key r
  rw [hr, map_zero, sub_zero] at this
  simpa [SoergelGenerators.polyLeft] using this

/-- The polynomial multiples of positive degree are spanned by homogeneous ones. -/
theorem isGraded_augmentationMultiples (X Y : D.C) :
    HomGrading.IsGraded G.toLinearHomGrading (D.augmentationMultiples X Y) :=
  augmentationMultiples_le G fun i j hi r hr f hf => Submodule.subset_span
    ⟨Submodule.subset_span ⟨r, f, algebraMapInv_of_mem hr hi.ne', by
      simp [SoergelGenerators.polyLeft]⟩, i + j, G.comp_mem (polyLeft_mem_deg G hr X) hf⟩

/-- The morphisms that factor through lower objects are spanned by homogeneous ones. -/
theorem isGraded_cellularIdeal (I : Set W) (hI : cs.IsBruhatIdeal I) (X Y : D.C) :
    HomGrading.IsGraded G.toLinearHomGrading (D.cellularIdeal I hI X Y) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨y, hy, hyI, a, b, rfl⟩
  refine HomGrading.comp_mem_of_forall_deg G.toLinearHomGrading (fun i j f hf g hg => ?_) a b
  exact Submodule.subset_span
    ⟨Submodule.subset_span ⟨y, hy, hyI, f, g, rfl⟩, i + j, G.comp_mem hf hg⟩

/-- Modulo the polynomials of positive degree, a polynomial acts by its constant term. -/
theorem polyLeft_comp_sub_mem (f : SymmetricAlgebra k (Dual k h)) {X Y : D.C} (φ : X ⟶ Y) :
    D.gens.polyLeft f X ≫ φ - SymmetricAlgebra.algebraMapInv f • φ ∈
      D.augmentationMultiples X Y := by
  have h1 : D.gens.polyLeft f X = D.gens.polyLeft (f - algebraMap k _
      (SymmetricAlgebra.algebraMapInv f)) X + SymmetricAlgebra.algebraMapInv f • 𝟙 X := by
    rw [← polyLeft_algebraMap, ← polyLeft_add, sub_add_cancel]
  rw [h1, Preadditive.add_comp, Linear.smul_comp, Category.id_comp, add_sub_cancel_right]
  refine Submodule.subset_span ⟨f - algebraMap k _ (SymmetricAlgebra.algebraMapInv f), φ, ?_, ?_⟩
  · rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  · simp only [SoergelGenerators.polyLeft, Category.assoc]

/-- If there are no morphisms of negative degree, and no composites of degree zero through lower
objects, then no morphism of degree zero vanishes modulo lower ones and polynomials. -/
theorem eq_zero_of_mem_lower {X Y : D.C} {I : Set W} {hI : cs.IsBruhatIdeal I}
    (h₁ : ∀ i < 0, G.deg X Y i = ⊥)
    (h₂ : ∀ y, cs.IsReduced y → cs.wordProd y ∈ I → ∀ i, ∀ a ∈ G.deg X (D.word y) i,
      ∀ b ∈ G.deg (D.word y) Y (-i), a ≫ b = 0) {φ : X ⟶ Y} (h₀ : φ ∈ G.deg X Y 0)
    (hφ : φ ∈ D.augmentationMultiples X Y ⊔ D.cellularIdeal I hI X Y) : φ = 0 := by
  have key : D.augmentationMultiples X Y ⊔ D.cellularIdeal I hI X Y ≤
      LinearMap.ker (HomGrading.homPart G.toLinearHomGrading X Y 0) := by
    refine sup_le (augmentationMultiples_le G fun i j hi r hr f hf => ?_) (Submodule.span_le.2 ?_)
    · by_cases hij : i + j = 0
      · rw [h₁ j (by omega), Submodule.mem_bot] at hf
        rw [hf, Limits.comp_zero]
        exact zero_mem _
      · exact HomGrading.homPart_of_mem_ne _ (G.comp_mem (polyLeft_mem_deg G hr X) hf) hij
    · rintro _ ⟨y, hy, hyI, a, b, rfl⟩
      refine HomGrading.comp_mem_of_forall_deg G.toLinearHomGrading (fun i j a ha b hb => ?_) a b
      by_cases hij : i + j = 0
      · obtain rfl : j = -i := by omega
        exact Set.mem_of_eq_of_mem (h₂ y hy hyI i a ha b hb) (zero_mem _)
      · exact HomGrading.homPart_of_mem_ne _ (G.comp_mem ha hb) hij
  rw [← HomGrading.homPart_of_mem G.toLinearHomGrading h₀]
  exact key hφ

end Ring

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type u} [Field k] [AddCommGroup h] [Module k h]
  [Module.Finite k h] {P : M.Realization k h} {W : Type*} [Group W]
  {cs : CoxeterSystem M W} {D : P.DiagrammaticHeckeModel.{_, w} cs} (G : D.Grading)

/-- The constant coefficient of a graded rank, if the morphisms of degree zero are the multiples of
one morphism. -/
theorem coeff_gradedRank_zero {X Y : D.C} {L : Submodule k (X ⟶ Y)}
    (hf : {i | ¬G.deg X Y i ≤ D.augmentationMultiples X Y ⊔ L}.Finite) {a : X ⟶ Y} (ha : a ≠ 0)
    (h₀ : G.deg X Y 0 = Submodule.span k {a}) (h₁ : ∀ φ ∈ G.deg X Y 0,
      φ ∈ D.augmentationMultiples X Y ⊔ L → φ = 0) : (D.gradedRank G ⊤ L).coeff 0 = 1 := by
  have h₂ : (D.augmentationMultiples X Y ⊔ L).comap (⊤ ⊓ G.deg X Y 0).subtype = ⊥ :=
    (Submodule.eq_bot_iff _).2 fun x hx => Subtype.ext (h₁ _ x.2.2 hx)
  rw [coeff_gradedRank G (by simpa only [top_inf_eq] using hf),
    ((Submodule.quotEquivOfEqBot _ h₂).finrank_eq), top_inf_eq, h₀, finrank_span_singleton ha]
  rfl

end ComplementaryLemmas.SoergelCalculus
