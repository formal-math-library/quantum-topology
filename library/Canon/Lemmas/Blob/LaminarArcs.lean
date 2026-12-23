import Canon.Lemmas.Blob.CircleHomology
import Canon.Lemmas.Blob.HochschildLoop
import Canon.Lemmas.Blob.VectorComplex

/-!
# The blob complex on disjoint or nested arcs

The blobs of the blob complex of the circle may touch. The blob diagrams whose arcs, with their
ends, are disjoint or nested form a complex as well, and over a field it too computes Hochschild
homology.

## Main definitions

* `BlobComplex.Circle.laminarComplex k C`: the blob complex on arcs that are disjoint or nested.

## Main results

* `BlobComplex.exists_quasiIso_laminarComplex`: it computes Hochschild homology.
-/

open CategoryTheory DirectSum

universe u v w

noncomputable section

namespace BlobComplex

namespace Circle

attribute [local instance low] Classical.propDecidable

/-- Distinct arcs, any two of which are disjoint or nested. -/
def IsLaminarConfiguration {m : ℕ} (B : Fin m → Arc) : Prop :=
  Function.Injective B ∧ ∀ i j, i ≠ j → Disjoint (B i).toSet (B j).toSet ∨
    (B i).toSet ⊆ (B j).toSet ∨ (B j).toSet ⊆ (B i).toSet

namespace IsLaminarConfiguration

variable {m n : ℕ} {B : Fin m → Arc}

theorem isConfiguration (h : IsLaminarConfiguration B) : IsConfiguration B :=
  ⟨h.1, fun i j hij => (h.2 i j hij).imp_left fun hd => hd.mono interior_subset interior_subset⟩

theorem comp (h : IsLaminarConfiguration B) {f : Fin n → Fin m} (hf : Function.Injective f) :
    IsLaminarConfiguration (B ∘ f) :=
  ⟨h.1.comp hf, fun i j hij => h.2 (f i) (f j) (hf.ne hij)⟩

theorem comp_perm_iff (σ : Equiv.Perm (Fin m)) :
    IsLaminarConfiguration (B ∘ σ) ↔ IsLaminarConfiguration B :=
  ⟨fun h => by simpa [Function.comp_assoc] using h.comp σ.symm.injective,
    fun h => h.comp σ.injective⟩

end IsLaminarConfiguration

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C]
  [CategoryTheory.Linear k C]

/-- The configurations of `m` arcs that are disjoint or nested. -/
abbrev LaminarConfig (m : ℕ) : Type := {B : Fin m → Arc // IsLaminarConfiguration B}

variable (C) in
/-- The sum, over these configurations, of their allowed fields. -/
abbrev LaminarDiagrams (m : ℕ) : Type (max u v w) :=
  ⨁ B : LaminarConfig m, ↥(blobLabels k C B.1)

instance (m : ℕ) : AddCommGroup (LaminarDiagrams k C m) :=
  @DirectSum.instAddCommGroup (LaminarConfig m) (fun B => ↥(blobLabels k C B.1))
    fun B => (blobLabels k C B.1).addCommGroup

variable (C) in
/-- The relations making two orders of the arcs differ by the sign of the permutation. -/
def laminarRelations (m : ℕ) : Submodule k (LaminarDiagrams k C m) :=
  Submodule.span k {r | ∃ (B : LaminarConfig m) (σ : Equiv.Perm (Fin m))
      (x : ↥(blobLabels k C B.1)),
    r = DirectSum.lof k _ (fun B : LaminarConfig m => ↥(blobLabels k C B.1))
          ⟨B.1 ∘ σ, B.2.comp σ.injective⟩
          ⟨x.1, by rw [blobLabels_comp_perm]; exact x.2⟩ -
      (Equiv.Perm.sign σ : ℤ) •
        DirectSum.lof k _ (fun B : LaminarConfig m => ↥(blobLabels k C B.1)) B x}

variable (C) in
/-- The chains of degree `m` on arcs that are disjoint or nested. -/
abbrev LaminarChains (m : ℕ) : Type (max u v w) :=
  LaminarDiagrams k C m ⧸ laminarRelations k C m

/-- The class of the arcs `B` with the field `x`. -/
def laminarGen {m : ℕ} (B : LaminarConfig m) : ↥(blobLabels k C B.1) →ₗ[k] LaminarChains k C m :=
  (laminarRelations k C m).mkQ ∘ₗ
    DirectSum.lof k _ (fun B : LaminarConfig m => ↥(blobLabels k C B.1)) B

variable (C) in
/-- The chains on disjoint or nested arcs as chains of the blob complex. -/
def laminarInclusion (m : ℕ) : LaminarChains k C m →ₗ[k] Chains k C m :=
  (laminarRelations k C m).liftQ (DirectSum.toModule k _ _ fun B =>
    (orderRelations k C m).mkQ ∘ₗ DirectSum.lof k _ (fun B : Config m => ↥(blobLabels k C B.1))
      ⟨B.1, B.2.isConfiguration⟩) (by
    rw [laminarRelations, Submodule.span_le]
    rintro _ ⟨B, σ, x, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_zsmul, DirectSum.toModule_lof,
      DirectSum.toModule_lof, LinearMap.comp_apply, LinearMap.comp_apply, ← map_zsmul, ← map_sub,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span ⟨⟨B.1, B.2.isConfiguration⟩, σ, x, rfl⟩)

theorem laminarInclusion_gen {m : ℕ} (B : LaminarConfig m) (x : ↥(blobLabels k C B.1)) :
    laminarInclusion k C m (laminarGen k B x) = gen k B.1 x.1 := by
  refine Eq.trans ?_ (gen_eq k ⟨B.1, B.2.isConfiguration⟩ x).symm
  exact (Submodule.liftQ_apply _ _ _).trans (DirectSum.toModule_lof ..)

variable (C) in
/-- The part of a chain of the blob complex on disjoint or nested arcs. -/
def laminarPart (m : ℕ) : Chains k C m →ₗ[k] LaminarChains k C m :=
  (orderRelations k C m).liftQ (DirectSum.toModule k _ _ fun B =>
    if h : IsLaminarConfiguration B.1 then laminarGen k ⟨B.1, h⟩ else 0) (by
    rw [orderRelations, Submodule.span_le]
    rintro _ ⟨B, σ, x, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_zsmul, DirectSum.toModule_lof,
      DirectSum.toModule_lof]
    by_cases h : IsLaminarConfiguration B.1
    · rw [dif_pos h, dif_pos (h.comp σ.injective), laminarGen, laminarGen, LinearMap.comp_apply,
        LinearMap.comp_apply, ← map_zsmul, ← map_sub, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact Submodule.subset_span ⟨⟨B.1, h⟩, σ, x, rfl⟩
    · rw [dif_neg h, dif_neg fun h' => h ((IsLaminarConfiguration.comp_perm_iff σ).1 h'),
        LinearMap.zero_apply, LinearMap.zero_apply, smul_zero, sub_zero])

theorem laminarPart_gen {m : ℕ} (B : LaminarConfig m) (x : ↥(blobLabels k C B.1)) :
    laminarPart k C m (gen k B.1 x.1) = laminarGen k B x := by
  rw [gen_eq k ⟨B.1, B.2.isConfiguration⟩ x]
  refine (Submodule.liftQ_apply _ _ _).trans
    ((DirectSum.toModule_lof ..).trans ?_)
  rw [dif_pos B.2]

/-- Linear maps on the chains agree if they agree on the diagrams. -/
theorem laminarChains_hom_ext {m : ℕ} {M : Type*} [AddCommGroup M] [Module k M]
    {f g : LaminarChains k C m →ₗ[k] M}
    (h : ∀ (B : LaminarConfig m) (x : ↥(blobLabels k C B.1)),
      f (laminarGen k B x) = g (laminarGen k B x)) : f = g :=
  Submodule.linearMap_qext _ (DirectSum.linearMap_ext k fun B => LinearMap.ext fun x => h B x)

theorem laminarPart_inclusion (m : ℕ) (z : LaminarChains k C m) :
    laminarPart k C m (laminarInclusion k C m z) = z :=
  LinearMap.congr_fun (laminarChains_hom_ext k (f := laminarPart k C m ∘ₗ laminarInclusion k C m)
    (g := LinearMap.id) fun B x => (congrArg _ (laminarInclusion_gen k B x)).trans
      (laminarPart_gen k B x)) z

variable (C) in
/-- The boundary: the alternating sum of forgetting one arc. -/
def laminarBoundary (m : ℕ) : LaminarChains k C (m + 1) →ₗ[k] LaminarChains k C m :=
  laminarPart k C m ∘ₗ boundary k C m ∘ₗ laminarInclusion k C (m + 1)

theorem laminarBoundary_gen {m : ℕ} (B : LaminarConfig (m + 1)) (x : ↥(blobLabels k C B.1)) :
    laminarBoundary k C m (laminarGen k B x) = ∑ i : Fin (m + 1), (-1 : k) ^ (i : ℕ) •
      laminarGen k ⟨B.1 ∘ i.succAbove, B.2.comp Fin.succAbove_right_injective⟩
        ⟨x.1, blobLabels_le k B.2.1 i x.2⟩ := by
  rw [laminarBoundary, LinearMap.comp_apply, LinearMap.comp_apply, laminarInclusion_gen,
    boundary_gen k B.2.isConfiguration x.2, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  exact congrArg _ (laminarPart_gen k ⟨B.1 ∘ i.succAbove, B.2.comp Fin.succAbove_right_injective⟩
    ⟨x.1, blobLabels_le k B.2.1 i x.2⟩)

theorem laminarInclusion_boundary (m : ℕ) (z : LaminarChains k C (m + 1)) :
    laminarInclusion k C m (laminarBoundary k C m z) =
      boundary k C m (laminarInclusion k C (m + 1) z) := by
  refine LinearMap.congr_fun (laminarChains_hom_ext k
    (f := laminarInclusion k C m ∘ₗ laminarBoundary k C m)
    (g := boundary k C m ∘ₗ laminarInclusion k C (m + 1)) fun B x => ?_) z
  rw [LinearMap.comp_apply, LinearMap.comp_apply, laminarInclusion_gen,
    boundary_gen k B.2.isConfiguration x.2, laminarBoundary_gen, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  exact congrArg _ (laminarInclusion_gen k _ _)

variable (C) in
/-- **The blob complex on disjoint or nested arcs.** In degree `m` it has the configurations of `m`
distinct arcs, any two disjoint or nested, with their fields, two orders of the arcs differing by
the sign of the permutation; the differential is the alternating sum of forgetting one arc. -/
def laminarComplex : ChainComplex (ModuleCat.{max u v w} k) ℕ :=
  ChainComplex.of (fun m => ModuleCat.of k (LaminarChains k C m))
    (fun m => ModuleCat.ofHom (laminarBoundary k C m)) fun m => ModuleCat.hom_ext <|
      LinearMap.ext fun z => by
        have hinj := Function.LeftInverse.injective (laminarPart_inclusion (C := C) k m)
        refine hinj (((laminarInclusion_boundary k m _).trans
          (congrArg _ (laminarInclusion_boundary k (m + 1) z))).trans ?_)
        exact (LinearMap.congr_fun (boundary_comp k C m) _).trans (map_zero _).symm

end Circle

open Circle

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C]
  [CategoryTheory.Linear k C]

/-- The blob chains on disjoint or nested arcs are those blob chains whose sets of arcs are so. -/
theorem mem_blobChains_cutFields_iff {m : ℕ} {c : Finset Arc →₀ MarkingModule k C} :
    c ∈ blobChains (cutFields k C) m ↔ c ∈ touchingChains k C m ∧ ∀ S, c S ≠ 0 → IsLaminar S := by
  have h (S : Finset Arc) : c S ∈ cutFields k C S ∅ ↔
      c S ∈ touchingFields k C S ∧ (c S ≠ 0 → IsLaminar S) := by
    rw [cutFields_empty]
    by_cases hS : IsLaminar S
    · rw [arcFields, if_pos hS, touchingFields, if_pos hS.isTouching]
      exact ⟨fun h => ⟨h, fun _ => hS⟩, And.left⟩
    · rw [arcFields, if_neg hS, Submodule.mem_bot]
      exact ⟨fun h => ⟨h ▸ zero_mem _, fun h' => absurd h h'⟩,
        fun h => by_contra fun h' => hS (h.2 h')⟩
  exact ⟨fun hc => ⟨fun S => ⟨((h S).1 (hc S).1).1, (hc S).2⟩, fun S => ((h S).1 (hc S).1).2⟩,
    fun hc S => ⟨(h S).2 ⟨(hc.1 S).1, hc.2 S⟩, (hc.1 S).2⟩⟩

section Order

variable [LinearOrder Arc]

theorem isLaminar_image_iff {m : ℕ} {B : Fin m → Arc} (hB : Function.Injective B) :
    IsLaminar (Finset.univ.image B) ↔ IsLaminarConfiguration B := by
  refine ⟨fun h => ⟨hB, fun i j _ => h _ (Finset.mem_image_of_mem B (Finset.mem_univ i)) _
    (Finset.mem_image_of_mem B (Finset.mem_univ j))⟩, fun h I hI J hJ => ?_⟩
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hI
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hJ
  rcases eq_or_ne i j with rfl | hij
  · exact Or.inr (Or.inl subset_rfl)
  · exact h.2 i j hij

/-- The oriented chains of the diagrams on disjoint or nested arcs. -/
theorem range_orientedDiagram_laminarInclusion (m : ℕ) :
    LinearMap.range (orientedDiagram k C m ∘ₗ laminarInclusion k C m) =
      blobChains (cutFields k C) m := by
  refine le_antisymm ?_ fun c hc => ?_
  · rintro _ ⟨z, rfl⟩
    suffices h : (blobChains (cutFields k C) m).mkQ ∘ₗ orientedDiagram k C m ∘ₗ
        laminarInclusion k C m = 0 from
      (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.congr_fun h z)
    refine laminarChains_hom_ext k fun B x => (Submodule.Quotient.mk_eq_zero _).2 ?_
    have e : (orientedDiagram k C m ∘ₗ laminarInclusion k C m) (laminarGen k B x) =
        orient k (MarkingModule k C) B.1 (fieldsEquiv k C x.1) :=
      (congrArg _ (laminarInclusion_gen k B x)).trans
        (orientedDiagram_gen k B.2.isConfiguration x.2)
    rw [e]
    refine (mem_blobChains_cutFields_iff k).2
      ⟨orient_mem_blobChains k B.2.isConfiguration x.2, fun S hS => ?_⟩
    obtain ⟨a, ha⟩ := orient_eq_single k (M := MarkingModule k C) B.1
    rw [(ha _).1] at hS
    obtain rfl : S = Finset.univ.image B.1 := by
      by_contra h
      exact hS (Finsupp.single_eq_of_ne h)
    exact (isLaminar_image_iff B.2.1).2 B.2
  · obtain ⟨ht, hl⟩ := (mem_blobChains_cutFields_iff k).1 hc
    rw [← Finsupp.sum_single c]
    refine Submodule.sum_mem _ fun S hS => ?_
    have hne := Finsupp.mem_support_iff.1 hS
    have h : S.card = m := by_contra fun h => hne ((hc S).2 h)
    obtain ⟨hB, hx⟩ := isConfiguration_of_mem_touchingFields k h (ht S).1 hne
    have hB' : IsLaminarConfiguration (S.orderEmbOfFin h) :=
      (isLaminar_image_iff (S.orderEmbOfFin h).injective).1
        ((Finset.image_orderEmbOfFin_univ S h).symm ▸ hl S hne)
    refine ⟨laminarGen k ⟨_, hB'⟩ ⟨_, hx⟩, ?_⟩
    refine (congrArg (orientedDiagram k C m) (laminarInclusion_gen k ⟨_, hB'⟩ ⟨_, hx⟩)).trans
      ((orientedDiagram_gen k hB hx).trans ?_)
    rw [LinearEquiv.apply_symm_apply, orient_orderEmbOfFin]

end Order

variable (C) in
/-- The blob complex has the same homology on touching arcs and on disjoint or nested ones. -/
theorem exists_homologyEquiv_laminarComplex (n : ℕ) :
    Nonempty (((laminarComplex k C).homology n : Type (max u v w)) ≃ₗ[k]
      ((blobComplex k C).homology n : Type (max u v w))) := by
  classical
  let o : LinearOrder Arc := linearOrderOfSTO WellOrderingRel
  -- longer arcs are later, so that shrinking can proceed from the inside
  let key : Arc → Lex (ℝ × Arc) := fun J => toLex (J.length, J)
  let _ : LinearOrder Arc := @LinearOrder.lift' _ _ (@Prod.Lex.instLinearOrder ℝ _ _ o) key
    fun _ _ h => congrArg (fun p => (ofLex p).2) h
  obtain ⟨e⟩ := exists_homologyEquiv_blobHomology k C (fun _ _ h => Prod.Lex.left _ _ h) n
  have hd (i : ℕ) : ((laminarComplex k C).d (i + 1) i).hom = laminarBoundary k C i :=
    congrArg ModuleCat.Hom.hom (ChainComplex.of_d (fun m => ModuleCat.of k (LaminarChains k C m))
      (fun m => ModuleCat.ofHom (laminarBoundary k C m)) i)
  obtain ⟨e'⟩ := exists_homologyEquiv_blobHomology_of_range (A := cutFields k C)
    (laminarComplex k C) (fun m => orientedDiagram k C m ∘ₗ laminarInclusion k C m)
    (fun m => (Function.LeftInverse.injective (sortedDiagram_orientedDiagram k)).comp
      (Function.LeftInverse.injective (laminarPart_inclusion k m)))
    (range_orientedDiagram_laminarInclusion k) (fun m x => by
      rw [hd]
      exact (congrArg _ (laminarInclusion_boundary k m x)).trans (orientedDiagram_boundary k _)) n
  exact ⟨e'.trans e.symm⟩

/-- **The blob complex on disjoint or nested arcs computes Hochschild homology.** -/
theorem exists_quasiIso_laminarComplex (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [CategoryTheory.Linear k C] :
    (∃ φ : laminarComplex k C ⟶ CategoryTheory.Linear.hochschildComplex k C, QuasiIso φ) ∧
      ∀ m : ℕ, Nonempty ((laminarComplex k C).homology m ≅
        (CategoryTheory.Linear.hochschildComplex k C).homology m) := by
  have h (m : ℕ) : Nonempty ((laminarComplex k C).homology m ≅
      (CategoryTheory.Linear.hochschildComplex k C).homology m) := by
    obtain ⟨e⟩ := exists_homologyEquiv_laminarComplex k C m
    obtain ⟨e₁⟩ := exists_homologyEquiv_bar k C m
    obtain ⟨e₂⟩ := Blob.CyclicBar.exists_homologyEquiv_hochschildComplex k (C := C) m
    exact ⟨((e.trans e₁).trans e₂).toModuleIso⟩
  exact ⟨Blob.exists_quasiIso_of_homology_iso fun m => (h m).some, h⟩

end BlobComplex

end
