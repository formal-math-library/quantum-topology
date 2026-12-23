import Canon.CategoryTheory.Monoidal.Fusion.FrobeniusPerron
import Canon.Lemmas.CategoryTheory.Monoidal.GroupGradingDual
import Canon.Lemmas.KazhdanWenzl.DihedralPlane
import Canon.Lemmas.TensorCat.CyclicThreeRep
import Canon.Lemmas.TensorCat.SignRep
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Action.Monoidal
import Mathlib.RepresentationTheory.FDRep

universe w v v' u u'

open CategoryTheory MonoidalCategory Limits TensorProduct

namespace CategoryTheory

section FusionAlgebra

variable {D : Type u} [Category.{v} D] [Preadditive D] [MonoidalCategory D]

/-- Agreement: `K(A)` is additive on direct sums, `[X ⊕ Y] = [X] + [Y]` (the class of a split
short exact sequence), so it is a Grothendieck ring and not the span of isomorphism classes.
Catalogue: qt-con-fusion-ring-of-a-module-category. -/
theorem FusionAlgebra.tmul_cls_biprod [HasBinaryBiproducts D] [HasZeroObject D] (X Y : D) :
    ((1 : ℂ) ⊗ₜ GrothendieckRing.cls (X ⊞ Y) : FusionAlgebra D) =
      (1 : ℂ) ⊗ₜ GrothendieckRing.cls X + (1 : ℂ) ⊗ₜ GrothendieckRing.cls Y := by
  have h : GrothendieckRing.cls (X ⊞ Y) = GrothendieckRing.cls X + GrothendieckRing.cls Y := by
    unfold GrothendieckRing.cls
    rw [← map_add]
    exact RingQuot.mkRingHom_rel
      ⟨_, (ShortComplex.Splitting.ofHasBinaryBiproduct X Y).shortExact, rfl, rfl⟩
  rw [h, tmul_add]

/-- Degenerate case: if `Rep⁰ A` has no objects then `K'(A) = 0`.
Catalogue: qt-con-fusion-ring-of-a-module-category. -/
theorem FusionAlgebra.simpleSpan_bot : FusionAlgebra.simpleSpan (⊥ : ObjectProperty D) = ⊥ := by
  rw [FusionAlgebra.simpleSpan, Submodule.span_eq_bot]
  rintro _ ⟨i, ⟨_, hY, _⟩, rfl⟩
  exact hY.elim

/-- Characterisation: if `Rep⁰ A = Rep A` then `K'(A)` contains the class of every simple object.
Catalogue: qt-con-fusion-ring-of-a-module-category. -/
theorem FusionAlgebra.tmul_cls_mem_simpleSpan_top (i : SimpleClass D) :
    ((1 : ℂ) ⊗ₜ GrothendieckRing.cls i.1.out : FusionAlgebra D) ∈
      FusionAlgebra.simpleSpan (⊤ : ObjectProperty D) :=
  Submodule.subset_span ⟨i, (⊤ : ObjectProperty D).le_isoClosure _ trivial, rfl⟩

/-- Characterisation: `K(A)` is a ring whose product is the tensor product of objects,
`(1 ⊗ [X]) (1 ⊗ [Y]) = 1 ⊗ [X ⊗ Y]`.
Catalogue: qt-con-fusion-ring-of-a-module-category. -/
theorem FusionAlgebra.tmul_cls_mul_tmul_cls (X Y : D) :
    ((1 : ℂ) ⊗ₜ GrothendieckRing.cls X : FusionAlgebra D) * (1 : ℂ) ⊗ₜ GrothendieckRing.cls Y =
      (1 : ℂ) ⊗ₜ GrothendieckRing.cls (X ⊗ Y) := by
  have h : GrothendieckRing.cls (X ⊗ Y) = GrothendieckRing.cls X * GrothendieckRing.cls Y := by
    simp only [GrothendieckRing.cls, Skeleton.toSkeleton_tensorObj, map_mul]
  rw [h]
  exact (Algebra.TensorProduct.tmul_mul_tmul (R := ℤ) (1 : ℂ) 1 _ _).trans (by rw [one_mul])

end FusionAlgebra

section Map

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [MonoidalCategory D]

/-- Characterisation: the induced map sends `[X]` to `[F X]`, for every (not necessarily
faithful) monoidal functor preserving short exact sequences.
Catalogue: qt-not-induced-grothendieck-ring-homomorphism-f-k-z-c-k-c. -/
theorem GrothendieckRing.map_cls (F : C ⥤ D) [F.Monoidal] [F.PreservesZeroMorphisms]
    (hF : ∀ S : ShortComplex C, S.ShortExact → (S.map F).ShortExact) (X : C) :
    GrothendieckRing.map F hF (GrothendieckRing.cls X) = GrothendieckRing.cls (F.obj X) := by
  rw [GrothendieckRing.map, GrothendieckRing.cls, GrothendieckRing.cls,
    RingQuot.lift_mkRingHom_apply, RingHom.comp_apply, MonoidAlgebra.mapDomainRingHom_apply,
    MonoidAlgebra.of_apply, MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single]
  exact congrArg (fun x => RingQuot.mkRingHom _ (MonoidAlgebra.single x 1))
    (F.mapSkeleton_obj_toSkeleton X)

/-- `F : K(Z(C)) → K(C)` sends the class of `(X, β)` to the class of `X`, and
`[X][Y] ↦ [X][Y]`.
Catalogue: qt-not-induced-grothendieck-ring-homomorphism-f-k-z-c-k-c. -/
theorem GrothendieckRing.map_forget_cls_mul [Preadditive (Center C)]
    [(Center.forget C).PreservesZeroMorphisms]
    (hF : ∀ S : ShortComplex (Center C), S.ShortExact → (S.map (Center.forget C)).ShortExact)
    (X Y : Center C) :
    GrothendieckRing.map (Center.forget C) hF
        (GrothendieckRing.cls X * GrothendieckRing.cls Y) =
      GrothendieckRing.cls X.1 * GrothendieckRing.cls Y.1 := by
  rw [map_mul, GrothendieckRing.map_cls, GrothendieckRing.map_cls]
  rfl

end Map

section ForgetCenter

variable (C : Type u) [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]

/-- `F : K(Z(C)) → K(C)` sends the class of `(X, β)` to the class of `X`.
Catalogue: qt-not-induced-grothendieck-ring-homomorphism-f-k-z-c-k-c. -/
theorem GrothendieckRing.forgetCenter_cls
    (h : ∀ S : ShortComplex (Center C), S.ShortExact → (S.map (Center.forget C)).ShortExact)
    (Z : Center C) :
    GrothendieckRing.forgetCenter C h (GrothendieckRing.cls Z) = GrothendieckRing.cls Z.1 :=
  GrothendieckRing.map_cls (Center.forget C) h Z

/-- Characterisation on generators: `F [(X, β)]` commutes with every class `[Y]` of `K(C)`, by the
half-braiding `β_Y : X ⊗ Y ≅ Y ⊗ X`.
Catalogue: qt-not-induced-grothendieck-ring-homomorphism-f-k-z-c-k-c. -/
theorem GrothendieckRing.forgetCenter_cls_comm
    (h : ∀ S : ShortComplex (Center C), S.ShortExact → (S.map (Center.forget C)).ShortExact)
    (Z : Center C) (Y : C) :
    GrothendieckRing.forgetCenter C h (GrothendieckRing.cls Z) * GrothendieckRing.cls Y =
      GrothendieckRing.cls Y * GrothendieckRing.forgetCenter C h (GrothendieckRing.cls Z) := by
  rw [GrothendieckRing.forgetCenter_cls]
  simp only [GrothendieckRing.cls, ← map_mul]
  rw [← Skeleton.toSkeleton_tensorObj, ← Skeleton.toSkeleton_tensorObj]
  congr 2
  exact congr_toSkeleton_of_iso (Z.2.β Y)

/-- Characterisation: the image of the ring homomorphism `GrothendieckRing.forgetCenter C h`,
induced by the forgetful functor `Center C ⥤ C`, lies in the centre of `K(C)`: every `F x`
commutes with every `y ∈ K(C)`.
Catalogue: qt-not-induced-grothendieck-ring-homomorphism-f-k-z-c-k-c. -/
theorem GrothendieckRing.forgetCenter_commute
    (h : ∀ S : ShortComplex (Center C), S.ShortExact → (S.map (Center.forget C)).ShortExact)
    (x : GrothendieckRing (Center C)) (y : GrothendieckRing C) :
    Commute (GrothendieckRing.forgetCenter C h x) y := by
  obtain ⟨a, rfl⟩ := RingQuot.mkRingHom_surjective _ x
  obtain ⟨b, rfl⟩ := RingQuot.mkRingHom_surjective _ y
  induction a using MonoidAlgebra.induction_on with
  | of z =>
    induction b using MonoidAlgebra.induction_on with
    | of w =>
      obtain ⟨Z, rfl⟩ := Quotient.exists_rep z
      obtain ⟨Y, rfl⟩ := Quotient.exists_rep w
      exact GrothendieckRing.forgetCenter_cls_comm C h Z Y
    | add b₁ b₂ h₁ h₂ => rw [map_add]; exact h₁.add_right h₂
    | smul r b ih => rw [map_zsmul, zsmul_eq_mul]; exact Commute.intCast_right.mul_right ih
  | add a₁ a₂ h₁ h₂ => rw [map_add, map_add]; exact h₁.add_left h₂
  | smul r a ih => rw [map_zsmul, map_zsmul, zsmul_eq_mul]; exact Commute.intCast_left.mul_left ih

end ForgetCenter

namespace MonoidalCategory

section Grading

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RightRigidCategory C]

omit [RightRigidCategory C] in
theorem isZero_tensor_left {X : C} (Y : C) (h : IsZero X) : IsZero (X ⊗ Y) :=
  (IsZero.iff_id_eq_zero _).2 (by
    rw [← id_tensorHom_id, h.eq_of_src (𝟙 X) 0, MonoidalPreadditive.zero_tensor])

omit [RightRigidCategory C] in
theorem isZero_tensor_right (X : C) {Y : C} (h : IsZero Y) : IsZero (X ⊗ Y) :=
  (IsZero.iff_id_eq_zero _).2 (by
    rw [← id_tensorHom_id, h.eq_of_src (𝟙 Y) 0, MonoidalPreadditive.tensor_zero])

theorem isZero_rightDual {X : C} (h : IsZero X) : IsZero Xᘁ :=
  (IsZero.iff_id_eq_zero _).2 (by
    rw [← rightAdjointMate_id, h.eq_of_src (𝟙 X) 0]
    simp [rightAdjointMate])

variable [HasFiniteBiproducts C] (G : Type w) [Group G]

open ZeroObject in
/-- Test (first half): the trivial grading `C_e = C`, `C_g = 0` for `g ≠ e`, is a `G`-grading
of `C` for every group `G`.
Catalogue: qt-def-graded-tensor-category. -/
theorem exists_trivial_tensorGrading :
    ∃ γ : TensorGrading C G, ∀ g X, γ.component g X ↔ g = 1 ∨ IsZero X :=
  ⟨{ component := fun g X => g = 1 ∨ IsZero X
     isClosedUnderIsomorphisms := fun _ => ⟨fun e h => h.imp id fun hX => hX.of_iso e.symm⟩
     containsZero := fun _ => ⟨⟨0, isZero_zero C, Or.inr (isZero_zero C)⟩⟩
     hom_eq_zero := fun {g h} hgh {X Y} hX hY f => by
       rcases hX with rfl | hX
       · rcases hY with rfl | hY
         · exact absurd rfl hgh
         · exact hY.eq_of_tgt _ _
       · exact hX.eq_of_src _ _
     exists_iso_biproduct := fun X => ⟨{1}, fun _ => X,
       fun i => Or.inl (Finset.mem_singleton.1 i.2),
       ⟨{ hom := biproduct.lift fun _ => 𝟙 X
          inv := biproduct.π _ ⟨1, Finset.mem_singleton_self 1⟩
          hom_inv_id := biproduct.lift_π _ _
          inv_hom_id := biproduct.hom_ext _ _ fun j => by
            obtain rfl : j = ⟨1, Finset.mem_singleton_self 1⟩ :=
              Subtype.ext (Finset.mem_singleton.1 j.2)
            simp }⟩⟩
     tensor_mem := fun {g h} {X Y} hX hY => by
       rcases hX with rfl | hX
       · rcases hY with rfl | hY
         · exact Or.inl (one_mul 1)
         · exact Or.inr (isZero_tensor_right _ hY)
       · exact Or.inr (isZero_tensor_left _ hX)
     unit_mem := Or.inl rfl
     dual_mem := fun hX => hX.imp (fun h => by rw [h, inv_one]) isZero_rightDual },
    fun _ _ => Iff.rfl⟩

/-- Test (second half): the trivial grading is faithful only when `G` is trivial.
Catalogue: qt-def-graded-tensor-category. -/
theorem TensorGrading.eq_one_of_isFaithful_trivial (γ : TensorGrading C G)
    (hγ : ∀ g X, γ.component g X ↔ g = 1 ∨ IsZero X) (hf : γ.IsFaithful) (g : G) : g = 1 := by
  obtain ⟨X, hX, hnz⟩ := hf g
  exact ((hγ g X).1 hX).resolve_right hnz

/-- Test (converse): for the trivial group, the trivial grading of a category whose unit is
nonzero is faithful.
Catalogue: qt-def-graded-tensor-category. -/
theorem TensorGrading.isFaithful_trivial_of_subsingleton (γ : TensorGrading C G)
    (hγ : ∀ g X, γ.component g X ↔ g = 1 ∨ IsZero X) (hG : ∀ g : G, g = 1)
    (h1 : ¬ IsZero (𝟙_ C)) : γ.IsFaithful :=
  fun g => ⟨𝟙_ C, (hγ g _).2 (Or.inl (hG g)), h1⟩

end Grading

section Adjoint

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  [HasBinaryBiproducts C]

/-- Characterisation: `X ⊗ X* ∈ C_ad` for every simple `X`.
Catalogue: qt-def-adjoint-subcategory-2. -/
theorem adjointSubcategory_tensor_rightDual (X : C) [Simple X] :
    adjointSubcategory C (X ⊗ Xᘁ) :=
  fun _ _ _ _ _ _ _ hgen => hgen X inferInstance

/-- Characterisation: `C_ad` is closed under tensor products.
Catalogue: qt-def-adjoint-subcategory-2. -/
theorem adjointSubcategory_tensor {X Y : C} (hX : adjointSubcategory C X)
    (hY : adjointSubcategory C Y) : adjointSubcategory C (X ⊗ Y) :=
  fun P h₁ h₂ h₃ h₄ h₅ h₆ h₇ => h₂ (hX P h₁ h₂ h₃ h₄ h₅ h₆ h₇) (hY P h₁ h₂ h₃ h₄ h₅ h₆ h₇)

/-- A finite sum of endomorphisms of `X`, each factoring through an object `Y` of `C_ad`, factors
through one object of `C_ad`: a direct sum of copies of `Y`. -/
theorem exists_adjointSubcategory_comp_eq_sum {X Y : C} (hY : adjointSubcategory C Y) :
    ∀ (n : ℕ) (p : Fin n → (X ⟶ Y)) (i : Fin n → (Y ⟶ X)),
      ∃ (S : C) (m : X ⟶ S) (r : S ⟶ X), adjointSubcategory C S ∧ m ≫ r = ∑ j, p j ≫ i j
  | 0, _, _ => ⟨Y, 0, 0, hY, by simp⟩
  | n + 1, p, i => by
    obtain ⟨S, m, r, hS, h⟩ :=
      exists_adjointSubcategory_comp_eq_sum hY n (fun j => p j.succ) (fun j => i j.succ)
    exact ⟨Y ⊞ S, biprod.lift (p 0) m, biprod.desc (i 0) r,
      fun P h₁ h₂ h₃ h₄ h₅ h₆ h₇ => h₆ (hY P h₁ h₂ h₃ h₄ h₅ h₆ h₇) (hS P h₁ h₂ h₃ h₄ h₅ h₆ h₇),
      by rw [biprod.lift_desc, h, Fin.sum_univ_succ]⟩

/-- Lower bound: a retract of a finite direct sum of copies of an object of `C_ad` is in `C_ad`.
If the identity of `X` is a sum `∑ j, p j ≫ i j` of maps through `Y ∈ C_ad` then `X ∈ C_ad`;
the proof needs the closure of `C_ad` under direct sums and under subobjects. -/
theorem adjointSubcategory_of_sum_comp_eq_id {X Y : C} (hY : adjointSubcategory C Y) {n : ℕ}
    (p : Fin n → (X ⟶ Y)) (i : Fin n → (Y ⟶ X)) (h : ∑ j, p j ≫ i j = 𝟙 X) :
    adjointSubcategory C X := by
  obtain ⟨S, m, r, hS, hmr⟩ := exists_adjointSubcategory_comp_eq_sum hY n p i
  have : Mono (m ≫ r) := by rw [hmr, h]; infer_instance
  have := mono_of_mono m r
  exact fun P h₁ h₂ h₃ h₄ h₅ h₆ h₇ => h₄ m (hS P h₁ h₂ h₃ h₄ h₅ h₆ h₇)

end Adjoint

section GradingAdjoint

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RightRigidCategory C] [HasFiniteBiproducts C] {G : Type w} [Group G]

omit [MonoidalCategory C] [MonoidalPreadditive C] [RightRigidCategory C] [Group G] in
theorem isZero_of_ι_eq_zero {s : Finset G} {Y : s → C} (i : s)
    (h : biproduct.ι Y i = 0) : IsZero (Y i) :=
  (IsZero.iff_id_eq_zero _).2 (by rw [← biproduct.ι_π_self Y i, h, zero_comp])

omit [MonoidalCategory C] [MonoidalPreadditive C] [RightRigidCategory C] [Group G] in
theorem isZero_of_π_eq_zero {s : Finset G} {Y : s → C} (i : s)
    (h : biproduct.π Y i = 0) : IsZero (Y i) :=
  (IsZero.iff_id_eq_zero _).2 (by rw [← biproduct.ι_π_self Y i, h, comp_zero])

/-- An object whose homogeneous summands off degree `1` vanish lies in `C_1`. -/
theorem TensorGrading.mem_one_of_isZero (γ : TensorGrading C G) {X : C} {s : Finset G}
    {Y : s → C} (hY : ∀ i : s, γ.component i (Y i)) (e : X ≅ ⨁ Y)
    (hz : ∀ i : s, (i : G) ≠ 1 → IsZero (Y i)) : γ.component 1 X := by
  have := γ.isClosedUnderIsomorphisms 1
  have := γ.containsZero 1
  by_cases h1 : (1 : G) ∈ s
  · let j : s := ⟨1, h1⟩
    have hπ : IsIso (biproduct.π Y j) := ⟨⟨biproduct.ι Y j, biproduct.hom_ext _ _ fun i => by
        by_cases hij : i = j
        · subst hij; simp
        · exact (hz i fun h => hij (Subtype.ext h)).eq_of_tgt _ _, biproduct.ι_π_self _ _⟩⟩
    exact (γ.component 1).prop_of_iso (e ≪≫ asIso (biproduct.π Y j)).symm (hY j)
  · refine (γ.component 1).prop_of_isZero (IsZero.of_iso ?_ e)
    refine (IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext _ _ fun i => ?_)
    exact (hz i fun h => h1 (h ▸ i.2)).eq_of_tgt _ _

/-- An object receiving no nonzero morphism from `C_g`, `g ≠ 1`, lies in `C_1`. -/
theorem TensorGrading.mem_one_of_hom_to (γ : TensorGrading C G) {X : C}
    (h : ∀ g : G, g ≠ 1 → ∀ W : C, γ.component g W → ∀ u : W ⟶ X, u = 0) :
    γ.component 1 X := by
  obtain ⟨s, Y, hY, ⟨e⟩⟩ := γ.exists_iso_biproduct X
  refine γ.mem_one_of_isZero hY e fun i hi => isZero_of_ι_eq_zero i ?_
  simpa using h i hi (Y i) (hY i) (biproduct.ι Y i ≫ e.inv) =≫ e.hom

/-- An object admitting no nonzero morphism to `C_g`, `g ≠ 1`, lies in `C_1`. -/
theorem TensorGrading.mem_one_of_hom_from (γ : TensorGrading C G) {X : C}
    (h : ∀ g : G, g ≠ 1 → ∀ W : C, γ.component g W → ∀ u : X ⟶ W, u = 0) :
    γ.component 1 X := by
  obtain ⟨s, Y, hY, ⟨e⟩⟩ := γ.exists_iso_biproduct X
  refine γ.mem_one_of_isZero hY e fun i hi => isZero_of_π_eq_zero i ?_
  simpa using e.inv ≫= h i hi (Y i) (hY i) (e.hom ≫ biproduct.π Y i)

/-- A simple object is homogeneous. -/
theorem TensorGrading.exists_mem_of_simple (γ : TensorGrading C G) (X : C) [Simple X] :
    ∃ g, γ.component g X := by
  obtain ⟨s, Y, hY, ⟨e⟩⟩ := γ.exists_iso_biproduct X
  by_contra hne
  simp only [not_exists] at hne
  have hz : ∀ i : s, IsZero (Y i) := fun i => by
    by_contra hi
    have hf : biproduct.ι Y i ≫ e.inv ≠ 0 := fun h0 =>
      hi (isZero_of_ι_eq_zero i (by simpa using h0 =≫ e.hom))
    have := isIso_of_mono_of_nonzero hf
    have := γ.isClosedUnderIsomorphisms i
    exact hne i ((γ.component i).prop_of_iso (asIso (biproduct.ι Y i ≫ e.inv)) (hY i))
  exact Simple.not_isZero X (IsZero.of_iso ((IsZero.iff_id_eq_zero _).2
    (biproduct.hom_ext _ _ fun i => (hz i).eq_of_tgt _ _)) e)

/-- Exclusion: `C_ad` lies in the trivial component `C_e` of every grading (ENO Proposition 8.19,
one direction), so an object of a nontrivial component, nonzero, is not in `C_ad`.
Catalogue: qt-def-adjoint-subcategory-2. -/
theorem adjointSubcategory_le_component_one [HasBinaryBiproducts C] (γ : TensorGrading C G) :
    adjointSubcategory C ≤ γ.component 1 := fun X hX => by
  refine hX (γ.component 1) γ.unit_mem (fun hY hZ => ?_) (fun hY => ?_) (fun f _ hZ => ?_)
    (fun f _ hY => ?_) (fun hY hZ => ?_) (fun Y _ => ?_)
  · simpa using γ.tensor_mem hY hZ
  · simpa using γ.dual_mem hY
  · exact γ.mem_one_of_hom_to fun g hg W hW u =>
      (cancel_mono f).1 (by rw [zero_comp]; exact γ.hom_eq_zero hg hW hZ _)
  · exact γ.mem_one_of_hom_from fun g hg W hW u =>
      (cancel_epi f).1 (by rw [comp_zero]; exact γ.hom_eq_zero (Ne.symm hg) hY hW _)
  · exact γ.mem_one_of_hom_to fun g hg W hW u => biprod.hom_ext _ _
      (by rw [zero_comp]; exact γ.hom_eq_zero hg hW hY _)
      (by rw [zero_comp]; exact γ.hom_eq_zero hg hW hZ _)
  · obtain ⟨g, hg⟩ := γ.exists_mem_of_simple Y
    simpa using γ.tensor_mem hg (γ.dual_mem hg)

end GradingAdjoint

section TrivialAction

variable {k : Type u} [Field k] {G : Type u} [Group G]

/-- Lower bound: a finite-dimensional representation on which the group acts trivially lies in
`Rep(G)_ad`, for every group `G` and every field. The coordinates of a basis exhibit it as a
direct sum of copies of the unit object (`adjointSubcategory_of_sum_comp_eq_id`). -/
theorem adjointSubcategory_of_ρ_eq_id {X : FDRep k G} (h : ∀ g, Action.ρ X g = 𝟙 X.V) :
    adjointSubcategory (FDRep k G) X := by
  let b := Module.finBasis k X.V
  let p : Fin (Module.finrank k X.V) → (X ⟶ 𝟙_ (FDRep k G)) := fun j =>
    { hom := FGModuleCat.ofHom (b.coord j)
      comm := fun g => by
        rw [h g, Category.id_comp]
        exact (Category.comp_id _).symm }
  let i : Fin (Module.finrank k X.V) → (𝟙_ (FDRep k G) ⟶ X) := fun j =>
    { hom := FGModuleCat.ofHom (LinearMap.toSpanSingleton k X.V (b j))
      comm := fun g => by
        rw [h g, Category.comp_id]
        exact Category.id_comp _ }
  refine adjointSubcategory_of_sum_comp_eq_id (fun _ h₁ _ _ _ _ _ _ => h₁) p i ?_
  apply Action.Hom.ext
  rw [Action.sum_hom]
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  have key : ∀ s : Finset (Fin (Module.finrank k X.V)),
      (ModuleCat.Hom.hom (∑ j ∈ s, (p j ≫ i j).hom).hom) v = ∑ j ∈ s, b.coord j v • b j := by
    intro s
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      rfl
  rw [key]
  exact b.sum_repr v

end TrivialAction

section CommGroupRep

variable {k : Type u} [Field k] {G : Type u} [CommGroup G]

/-- The transpose of a scalar endomorphism of a finite-dimensional vector space is the same
scalar. -/
theorem rightAdjointMate_smul_id (X : FGModuleCat k) (r : k) :
    rightAdjointMate (r • 𝟙 X) = r • 𝟙 Xᘁ := by
  unfold rightAdjointMate
  rw [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
    Linear.comp_smul, Linear.comp_smul]
  congr 1
  exact rightAdjointMate_id

/-- An element of a commutative group acts on a representation by an endomorphism of the
representation. -/
def rhoEnd (X : FDRep k G) (g : G) : X ⟶ X where
  hom := Action.ρ X g
  comm h := by rw [← End.mul_def, ← End.mul_def, ← map_mul, ← map_mul, mul_comm]

theorem rhoEnd_comp {X Y : FDRep k G} (f : X ⟶ Y) (g : G) : rhoEnd X g ≫ f = f ≫ rhoEnd Y g :=
  Action.Hom.ext (f.comm g)

/-- Exclusion: a commutative group acts trivially on the objects of `Rep(G)_ad`, over an
algebraically closed field. By Schur's lemma `G` acts on a simple representation `Y` by
scalars, so it acts trivially on `Y ⊗ Y*`; and the representations with trivial action contain
the unit object and are closed under tensor products, duals, subobjects, quotients and direct
sums. -/
theorem adjointSubcategory_ρ_eq_id [IsAlgClosed k] {X : FDRep k G}
    (h : adjointSubcategory (FDRep k G) X) (g : G) : Action.ρ X g = 𝟙 X.V := by
  suffices key : ∀ g, rhoEnd X g = 𝟙 X from congrArg Action.Hom.hom (key g)
  refine h (fun X => ∀ g, rhoEnd X g = 𝟙 X) (fun g => Action.Hom.ext rfl) ?_ ?_ ?_ ?_ ?_ ?_
  · intro Y Z hY hZ g
    have h1 : Action.ρ Y g = 𝟙 Y.V := congrArg Action.Hom.hom (hY g)
    have h2 : Action.ρ Z g = 𝟙 Z.V := congrArg Action.Hom.hom (hZ g)
    apply Action.Hom.ext
    change Action.ρ (Y ⊗ Z) g = 𝟙 (Y.V ⊗ Z.V)
    rw [Action.tensor_ρ, h1, h2, id_tensorHom_id]
  · intro Y hY g
    have h1 : Action.ρ Y g⁻¹ = 𝟙 Y.V := congrArg Action.Hom.hom (hY g⁻¹)
    apply Action.Hom.ext
    change Action.ρ Yᘁ g = 𝟙 (Yᘁ).V
    rw [Action.rightDual_ρ, h1, rightAdjointMate_id]
    rfl
  · intro Y Z f _ hZ g
    rw [← cancel_mono f, rhoEnd_comp, hZ g, Category.comp_id, Category.id_comp]
  · intro Y Z f _ hY g
    rw [← cancel_epi f, ← rhoEnd_comp, hY g, Category.comp_id, Category.id_comp]
  · intro Y Z hY hZ g
    apply biprod.hom_ext'
    · rw [← rhoEnd_comp, hY g, Category.comp_id, Category.id_comp]
    · rw [← rhoEnd_comp, hZ g, Category.comp_id, Category.id_comp]
  · intro Y hY g
    obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k (rhoEnd Y g)
    obtain ⟨c', hc'⟩ := endomorphism_simple_eq_smul_id k (rhoEnd Y g⁻¹)
    have h1 : Action.ρ Y g = c • 𝟙 Y.V := (congrArg Action.Hom.hom hc).symm
    have h2 : Action.ρ Y g⁻¹ = c' • 𝟙 Y.V := (congrArg Action.Hom.hom hc').symm
    have h3 : (c * c') • 𝟙 Y.V = 𝟙 Y.V := by
      have h4 : Action.ρ Y g ≫ Action.ρ Y g⁻¹ = 𝟙 Y.V := by
        rw [← End.mul_def, ← map_mul, inv_mul_cancel, map_one]; rfl
      rwa [h1, h2, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul] at h4
    have hd : Action.ρ Yᘁ g = c' • 𝟙 (Yᘁ).V := by
      rw [Action.rightDual_ρ, h2, rightAdjointMate_smul_id]; rfl
    apply Action.Hom.ext
    change Action.ρ (Y ⊗ Yᘁ) g = 𝟙 (Y.V ⊗ (Yᘁ).V)
    rw [Action.tensor_ρ, h1, hd, MonoidalCategory.tensorHom_def,
      MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, ← Linear.smul_comp,
      ← MonoidalLinear.smul_whiskerRight, smul_smul, mul_comm, h3,
      ← MonoidalCategory.tensorHom_def, id_tensorHom_id]

/-- Value of `C_ad` for the representations of a commutative group over an algebraically closed
field: `Rep(G)_ad` consists of the representations on which `G` acts trivially, in line with
`Rep(G)_ad = Rep(G/Z(G))`. -/
theorem adjointSubcategory_iff_ρ_eq_id [IsAlgClosed k] (X : FDRep k G) :
    adjointSubcategory (FDRep k G) X ↔ ∀ g, Action.ρ X g = 𝟙 X.V :=
  ⟨fun h g => adjointSubcategory_ρ_eq_id h g, adjointSubcategory_of_ρ_eq_id⟩

/-- Exclusion test of `C_ad`, telling `Y ⊗ Y*` from `Y ⊗ Y`: the units of `ℂ` act on `ℂ` by
multiplication, and this representation `Y` is simple (`TensorCat.unitsLine_simple`), but
`Y ⊗ Y` is not in `Rep(ℂˣ)_ad`, because `2` acts on it by `4`. -/
theorem tensor_unitsLine_not_mem_adjointSubcategory :
    ¬ adjointSubcategory (FDRep ℂ ℂˣ) (TensorCat.unitsLine ℂ ⊗ TensorCat.unitsLine ℂ) := by
  intro h
  have hρ : Action.ρ (TensorCat.unitsLine ℂ) (Units.mk0 2 two_ne_zero) =
      (2 : ℂ) • 𝟙 (TensorCat.unitsLine ℂ).V :=
    FGModuleCat.hom_ext (LinearMap.ext_ring (by
      change (2 : ℂ) * 1 = (2 : ℂ) • (1 : ℂ)
      rw [smul_eq_mul]))
  have h1 := adjointSubcategory_ρ_eq_id h (Units.mk0 2 two_ne_zero)
  rw [Action.tensor_ρ, hρ, MonoidalCategory.tensorHom_def,
    MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, MonoidalLinear.smul_whiskerRight,
    Linear.smul_comp, smul_smul, ← MonoidalCategory.tensorHom_def, id_tensorHom_id] at h1
  have h2 : TensorProduct.lid ℂ ℂ (((2 : ℂ) * 2) • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ))) =
      TensorProduct.lid ℂ ℂ ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) :=
    congrArg (fun f => TensorProduct.lid ℂ ℂ (f.hom.hom ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)))) h1
  rw [map_smul, TensorProduct.lid_tmul] at h2
  norm_num at h2

end CommGroupRep

section DihedralSix

open TubaWenzl TensorCat

/-- A simple representation `L` of the dihedral group of order six with a non-zero morphism to
the tensor square of the plane representation `V` lies in `Rep(G)_ad`. The plane is simple of
dimension two and its own dual, so `L` is a subobject of `V ⊗ V*`; here the closure of `C_ad`
under subobjects is used, in a category that is not pointed. -/
theorem adjointSubcategory_of_hom_dihedralPlane_tensor_ne_zero {L : FDRep ℂ (DihedralGroup 3)}
    [Simple L] (f : L ⟶ dihedralPlane ⊗ dihedralPlane) (hf : f ≠ 0) :
    adjointSubcategory (FDRep ℂ (DihedralGroup 3)) L := by
  obtain ⟨p, -⟩ := exists_exactPairing_dihedralPlane
  have hs : Simple dihedralPlane := simple_dihedralPlane
  let e : dihedralPlane ≅ (dihedralPlaneᘁ : FDRep ℂ (DihedralGroup 3)) :=
    rightDualIso p inferInstance
  have hne : f ≫ dihedralPlane ◁ e.hom ≠ 0 := fun h => hf (by
    have h1 := congrArg (· ≫ dihedralPlane ◁ e.inv) h
    simpa using h1)
  have := mono_of_nonzero_from_simple hne
  exact fun P _ _ _ h₄ _ _ h₇ => h₄ (f ≫ dihedralPlane ◁ e.hom) (h₇ dihedralPlane hs)

/-- Lower bound through subobjects: the determinant representation of the dihedral group of
order six, the sign of a permutation of three letters, lies in `Rep(G)_ad`. The antisymmetric
tensor spans a copy of it in `V ⊗ V* ≅ V ⊗ V`. -/
theorem adjointSubcategory_dihedralSign :
    adjointSubcategory (FDRep ℂ (DihedralGroup 3)) dihedralSign :=
  have : Simple dihedralSign := characterLine_simple _
  adjointSubcategory_of_hom_dihedralPlane_tensor_ne_zero wedgeHom wedgeHom_ne_zero

/-- The reflections act by `-1` on the determinant representation: `Rep(G)_ad` holds an object
on which `G` does not act trivially, unlike the case of a commutative group
(`adjointSubcategory_iff_ρ_eq_id`). -/
theorem dihedralSign_ρ_sr_zero_ne_id :
    Action.ρ dihedralSign (DihedralGroup.sr 0) ≠ 𝟙 dihedralSign.V := by
  intro h
  have h1 : characterRep dihedralDet (DihedralGroup.sr 0) (1 : ℂ) = 1 :=
    congrArg (fun f : dihedralSign.V ⟶ dihedralSign.V => f.hom.hom (1 : ℂ)) h
  rw [characterRep_apply, dihedralDet_sr_zero] at h1
  norm_num at h1

/-- The plane representation of the dihedral group of order six lies in `Rep(G)_ad`: it is
simple and occurs in its own tensor square. -/
theorem adjointSubcategory_dihedralPlane :
    adjointSubcategory (FDRep ℂ (DihedralGroup 3)) dihedralPlane := by
  have := simple_dihedralPlane
  obtain ⟨f, hf⟩ := exists_plane_hom_ne_zero
  exact adjointSubcategory_of_hom_dihedralPlane_tensor_ne_zero f hf

end DihedralSix

end MonoidalCategory

section GroupTheoretical

variable {k : Type u} [Field k]

/-- Characterisation: `ψ(1, h) = ψ(1, 1)` for every datum (from `dψ = ω|_H` and normalisation),
so that `ψ(1,1)⁻¹ e₁` is a unit of `k_ψ[H]`.
Catalogue: qt-con-group-theoretical-construction-c-g-h. -/
theorem GroupTheoreticalDatum.psi_one_left {G : Type w} [Group G] (d : GroupTheoreticalDatum k G)
    (h : d.H) : d.ψ 1 h = d.ψ 1 1 := by
  have := d.coboundary 1 1 h
  simp only [one_mul, OneMemClass.coe_one, (d.normalised 1 h).1] at this
  exact (mul_right_cancel this).symm

/-- Non-instance: there is no datum on the infinite group `ℤ` (written multiplicatively); the group
`G` of a datum is finite.
Catalogue: qt-con-group-theoretical-construction-c-g-h. -/
theorem GroupTheoreticalDatum.isEmpty_multiplicative_int :
    IsEmpty (GroupTheoreticalDatum ℚ (Multiplicative ℤ)) :=
  ⟨fun d => (Infinite.not_finite (α := Multiplicative ℤ)) d.finite⟩

/-- The normalisation of `ω` loses no pair up to coboundaries: for every 3-cocycle `ω` and
2-cochain `ψ` with `dψ = ω|_H` there is `η` with `ω' = ω · dη` a normalised 3-cocycle and
`dψ' = ω'|_H`, `ψ' = ψ · η|_H` (ENO, Remark 8.39, with `χ = 1`).
Catalogue: qt-con-group-theoretical-construction-c-g-h. -/
theorem GroupTheoreticalDatum.exists_normalised_cohomologous {G : Type w} [Group G]
    (H : Subgroup G) (ω : G → G → G → kˣ)
    (hω : ∀ a b c e : G, ω (a * b) c e * ω a b (c * e) = ω a b c * ω a (b * c) e * ω b c e)
    (ψ : H → H → kˣ) (hψ : ∀ a b c : H, ω a b c * ψ a b * ψ (a * b) c = ψ b c * ψ a (b * c)) :
    ∃ η : G → G → kˣ, ∃ ω' : G → G → G → kˣ, ∃ ψ' : H → H → kˣ,
      (∀ a b c, ω' a b c = ω a b c * (η b c * η a (b * c) * (η a b)⁻¹ * (η (a * b) c)⁻¹)) ∧
      (∀ a b : H, ψ' a b = ψ a b * η a b) ∧
      (∀ a b c e : G, ω' (a * b) c e * ω' a b (c * e) = ω' a b c * ω' a (b * c) e * ω' b c e) ∧
      (∀ a b : G, ω' 1 a b = 1 ∧ ω' a 1 b = 1 ∧ ω' a b 1 = 1) ∧
      ∀ a b c : H, ω' a b c * ψ' a b * ψ' (a * b) c = ψ' b c * ψ' a (b * c) := by
  have hA (b c : G) : ω 1 1 (b * c) = ω 1 1 b * ω 1 b c := by
    have h := hω 1 1 b c
    simp only [one_mul] at h
    exact mul_left_cancel (a := ω 1 b c) (h.trans (by ac_rfl))
  have hB (a b : G) : ω (a * b) 1 1 = ω a b 1 * ω b 1 1 := by
    have h := hω a b 1 1
    simp only [mul_one] at h
    exact mul_right_cancel (b := ω a b 1) (h.trans (by ac_rfl))
  have hC (a c : G) : ω a 1 c = ω a 1 1 * ω 1 1 c := by
    have h := hω a 1 1 c
    simp only [mul_one, one_mul] at h
    exact mul_right_cancel (b := ω a 1 c) (h.trans (by ac_rfl))
  have h1 : ω 1 1 1 = 1 := by
    have h := hA 1 1
    rw [mul_one] at h
    exact (mul_eq_left.1 h.symm)
  refine ⟨fun a b => (ω 1 1 b)⁻¹ * ω a 1 1,
    fun a b c => ω a b c * (((ω 1 1 c)⁻¹ * ω b 1 1) * ((ω 1 1 (b * c))⁻¹ * ω a 1 1) *
      ((ω 1 1 b)⁻¹ * ω a 1 1)⁻¹ * ((ω 1 1 c)⁻¹ * ω (a * b) 1 1)⁻¹),
    fun a b => ψ a b * ((ω 1 1 b)⁻¹ * ω a 1 1),
    fun _ _ _ => rfl, fun _ _ => rfl, fun a b c e => ?_, fun a b => ⟨?_, ?_, ?_⟩, fun a b c => ?_⟩
  · beta_reduce
    rw [eq_mul_inv_of_mul_eq (hω a b c e)]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv, mul_assoc]
    abel
  · beta_reduce
    simp only [one_mul, mul_one, h1]
    rw [hA a b]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv, ofMul_one]
    abel
  · beta_reduce
    simp only [one_mul, mul_one, h1, inv_one]
    rw [hC a b]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv, ofMul_one]
    abel
  · beta_reduce
    simp only [one_mul, mul_one, h1, inv_one]
    rw [hB a b]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv, ofMul_one]
    abel
  · beta_reduce
    have h := eq_inv_mul_of_mul_eq (hψ a b c)
    simp only [Subgroup.coe_mul] at h ⊢
    rw [h]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel

/-- `C(G, 1, 1, 1) = Vec_G` (objects): for `H = 1` and `ψ(1,1) = 1` the bimodule structure of
every object is trivial, `L_h = R_h = id`.
Catalogue: qt-con-group-theoretical-construction-c-g-h. -/
theorem GroupTheoreticalDatum.Bimodule.left_right_eq_of_bot {G : Type w} [Group G]
    [DecidableEq G] {d : GroupTheoreticalDatum k G} (hH : d.H = ⊥) (hψ : d.ψ 1 1 = 1)
    (X : d.Bimodule) (a : d.H) (v : X.V) : X.left a v = v ∧ X.right a v = v := by
  obtain rfl : a = 1 := Subtype.ext (by simpa [hH] using a.2)
  rw [X.left_one, X.right_one, hψ, Units.val_one, one_smul]
  exact ⟨rfl, rfl⟩

/-- `C(G, 1, 1, 1) = Vec_G` (morphisms): for `H = 1` and `ψ(1,1) = 1` the morphisms
`X ⟶ Y` are exactly the degree-preserving linear maps.
Catalogue: qt-con-group-theoretical-construction-c-g-h. -/
theorem GroupTheoreticalDatum.Bimodule.exists_hom_iff_of_bot {G : Type w} [Group G]
    [DecidableEq G] {d : GroupTheoreticalDatum k G} (hH : d.H = ⊥) (hψ : d.ψ 1 1 = 1)
    {X Y : d.Bimodule} (f : X.V →ₗ[k] Y.V) :
    (∃ φ : X ⟶ Y, Bimodule.Hom.toLinearMap φ = f) ↔
      ∀ g (v : X.V), v ∈ X.grade g → f v ∈ Y.grade g := by
  constructor
  · rintro ⟨φ, rfl⟩ g v hv
    exact Bimodule.Hom.map_grade φ g hv
  · intro hf
    refine ⟨⟨f, hf, fun a v => ?_, fun a v => ?_⟩, rfl⟩
    · rw [(left_right_eq_of_bot hH hψ X a v).1, (left_right_eq_of_bot hH hψ Y a (f v)).1]
    · rw [(left_right_eq_of_bot hH hψ X a v).2, (left_right_eq_of_bot hH hψ Y a (f v)).2]

/-- Non-instance: for `G = H = ℤ/2` and `ψ = 1`, a nonzero graded space concentrated in degree
`e` carries no `k[H]`-bimodule structure (`L_g` would have to be invertible of degree `g`).
Catalogue: qt-con-group-theoretical-construction-c-g-h. -/
theorem GroupTheoreticalDatum.Bimodule.eq_zero_of_mem_grade_one
    {d : GroupTheoreticalDatum k (Multiplicative (ZMod 2))} (hH : d.H = ⊤)
    (hψ : ∀ a b, d.ψ a b = 1) (X : d.Bimodule) (hX : ∀ v : X.V, v ∈ X.grade 1) (v : X.V) :
    v = 0 := by
  let g : d.H := ⟨Multiplicative.ofAdd 1, by rw [hH]; trivial⟩
  have hg : (g : Multiplicative (ZMod 2)) ≠ 1 := by
    show Multiplicative.ofAdd (1 : ZMod 2) ≠ 1; decide
  have hgg : g * g = 1 := Subtype.ext (by
    show Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1; decide)
  have h0 : X.left g v = 0 := by
    have hmem : X.left g v ∈ X.grade g := by simpa using X.left_mem g (hX v)
    exact (Submodule.disjoint_def.1
      (X.isInternal.submodule_iSupIndep.pairwiseDisjoint hg)) _ hmem (hX _)
  have key := X.left_mul g g (hX v)
  rw [h0, map_zero, hgg, X.left_one, hψ, hψ, (d.normalised g g).2.2] at key
  simpa using key.symm

end GroupTheoretical

end CategoryTheory

noncomputable section

open CategoryTheory MonoidalCategory Limits ZeroObject

namespace QT.Witnesses.CategoryTheory.Monoidal.Fusion.FrobeniusPerron

/-- The group `ℤ/2`, written multiplicatively. -/
abbrev Z2 : Type := Multiplicative (ZMod 2)

/-- The generator of `ℤ/2`. -/
def gen : Z2 := Multiplicative.ofAdd 1

theorem Z2_cases (g : Z2) : g = 1 ∨ g = gen := by revert g; decide

theorem gen_ne_one : gen ≠ 1 := by decide

theorem gen_mul_gen : gen * gen = 1 := by decide

/-- The pairing `ℤ/2 × ℤ/2 → {±1}`, as an integer. -/
def sgnZ (a g : Z2) : ℤ := if a = 1 ∨ g = 1 then 1 else -1

/-- The pairing `ℤ/2 × ℤ/2 → {±1} ⊆ ℚ`: `sgn a` is the character of `ℤ/2` indexed by `a`. -/
def sgn (a g : Z2) : ℚ := sgnZ a g

theorem sgn_one_right (a : Z2) : sgn a 1 = 1 := by simp [sgn, sgnZ]

theorem sgn_one_left (g : Z2) : sgn 1 g = 1 := by simp [sgn, sgnZ]

theorem sgn_mul_left (a b g : Z2) : sgn (a * b) g = sgn a g * sgn b g := by
  have : sgnZ (a * b) g = sgnZ a g * sgnZ b g := by revert a b g; decide
  simp only [sgn, this, Int.cast_mul]

theorem sgn_inv_left (a g : Z2) : sgn a⁻¹ g = sgn a g := by
  have : sgnZ a⁻¹ g = sgnZ a g := by revert a g; decide
  simp only [sgn, this]

theorem sgn_inv_right (a g : Z2) : sgn a g⁻¹ = sgn a g := by
  have : sgnZ a g⁻¹ = sgnZ a g := by revert a g; decide
  simp only [sgn, this]

theorem sgn_mul_self (a g : Z2) : sgn a g * sgn a g = 1 := by
  have : sgnZ a g * sgnZ a g = 1 := by revert a g; decide
  rw [sgn, ← Int.cast_mul, this, Int.cast_one]

theorem sgn_gen_ne {a b : Z2} (h : a ≠ b) : sgn a gen ≠ sgn b gen := by
  have : sgnZ a gen ≠ sgnZ b gen := by revert a b h; decide
  exact fun e => this (Int.cast_injective e)

/-- `Rep(ℤ/2)` over `ℚ`. -/
abbrev RepZ2 : Type 1 := FDRep ℚ Z2

/-- The component `C_a` of the grading: `ℤ/2` acts on `X` through the character `sgn a`. -/
def component (a : Z2) : ObjectProperty RepZ2 := fun X => ∀ g, Action.ρ X g = sgn a g • 𝟙 X.V

instance : HasFiniteBiproducts RepZ2 := Abelian.hasFiniteBiproducts

theorem component_iff (a : Z2) (X : RepZ2) :
    component a X ↔ ∀ g, FDRep.ρ X g = sgn a g • LinearMap.id := by
  refine forall_congr' fun g => ⟨fun h => ?_, fun h => FGModuleCat.hom_ext ?_⟩
  · rw [← FDRep.hom_hom_action_ρ, h]; rfl
  · rw [FDRep.hom_hom_action_ρ, h]; rfl

theorem rho_comm (X : RepZ2) (g h : Z2) :
    FDRep.ρ X g ∘ₗ FDRep.ρ X h = FDRep.ρ X h ∘ₗ FDRep.ρ X g := by
  rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← map_mul, ← map_mul, mul_comm]

theorem rho_gen_gen (X : RepZ2) (v : X) : FDRep.ρ X gen (FDRep.ρ X gen v) = v := by
  rw [← Module.End.mul_apply, ← map_mul, gen_mul_gen, map_one, Module.End.one_apply]

/-- The `sgn a`-eigenspace `X_a` of the generator. -/
def eig (a : Z2) (X : RepZ2) : Submodule ℚ X :=
  LinearMap.ker (FDRep.ρ X gen - sgn a gen • LinearMap.id)

theorem mem_eig {a : Z2} {X : RepZ2} {v : X} : v ∈ eig a X ↔ FDRep.ρ X gen v = sgn a gen • v := by
  simp [eig, sub_eq_zero]

theorem rho_mem_eig {a : Z2} {X : RepZ2} (g : Z2) {v : X} (hv : v ∈ eig a X) :
    FDRep.ρ X g v ∈ eig a X := by
  rw [mem_eig] at hv ⊢
  rw [← LinearMap.comp_apply, rho_comm, LinearMap.comp_apply, hv, map_smul]

/-- The action of `ℤ/2` on `X_a`. -/
def eigRep (a : Z2) (X : RepZ2) : Representation ℚ Z2 (eig a X) where
  toFun g := (FDRep.ρ X g).restrict fun _ hv => rho_mem_eig g hv
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp

/-- The homogeneous summand `X_a` of `X`, as a representation. -/
abbrev piece (a : Z2) (X : RepZ2) : RepZ2 := FDRep.of (eigRep a X)

theorem piece_mem (a : Z2) (X : RepZ2) : component a (piece a X) := by
  rw [component_iff]
  intro g
  ext ⟨v, hv⟩
  rcases Z2_cases g with rfl | rfl
  · simp [sgn_one_right, eigRep]
  · simp [eigRep, (mem_eig.1 hv)]

/-- The projector `(1 + sgn a gen • T) / 2` onto `X_a`. -/
def proj (a : Z2) (X : RepZ2) : X →ₗ[ℚ] X :=
  (1 / 2 : ℚ) • (LinearMap.id + sgn a gen • FDRep.ρ X gen)

theorem proj_mem (a : Z2) (X : RepZ2) (v : X) : proj a X v ∈ eig a X := by
  rw [mem_eig]
  have hc := sgn_mul_self a gen
  simp only [proj, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, map_smul,
    map_add, rho_gen_gen, smul_add, smul_smul]
  rw [mul_left_comm, hc, mul_one, mul_comm, add_comm]

theorem proj_rho (a : Z2) (X : RepZ2) (g : Z2) (v : X) :
    proj a X (FDRep.ρ X g v) = FDRep.ρ X g (proj a X v) := by
  simp only [proj, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, map_smul,
    map_add]
  rw [← LinearMap.comp_apply (FDRep.ρ X gen), rho_comm, LinearMap.comp_apply]

theorem sgn_mul_of_ne {a b : Z2} (h : a ≠ b) : sgn a gen * sgn b gen = -1 := by
  have : sgnZ a gen * sgnZ b gen = -1 := by revert a b h; decide
  rw [sgn, sgn, ← Int.cast_mul, this]; norm_num

theorem proj_of_mem {a b : Z2} {X : RepZ2} {v : X} (hv : v ∈ eig a X) :
    proj b X v = if a = b then v else 0 := by
  rw [mem_eig] at hv
  simp only [proj, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, hv, smul_smul]
  split_ifs with h
  · subst h; rw [sgn_mul_self, one_smul, ← two_smul ℚ v, smul_smul]; norm_num
  · rw [sgn_mul_of_ne (Ne.symm h), neg_one_smul, add_neg_cancel, smul_zero]

theorem proj_add (X : RepZ2) (v : X) : proj 1 X v + proj gen X v = v := by
  have h1 : sgn 1 gen = 1 := sgn_one_left _
  have h2 : sgn gen gen = -1 := by simp [sgn, sgnZ, gen_ne_one]
  simp only [proj, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, h1, h2,
    one_smul, neg_one_smul, ← smul_add]
  rw [LinearMap.neg_apply, add_add_add_comm, add_neg_cancel, add_zero, ← two_smul ℚ v, smul_smul]
  norm_num

/-- The projection `X ⟶ X_a`. -/
def projHom (a : Z2) (X : RepZ2) : X ⟶ piece a X where
  hom := FGModuleCat.ofHom (LinearMap.codRestrict _ (proj a X) (proj_mem a X))
  comm g := FGModuleCat.hom_ext <| LinearMap.ext fun v => Subtype.ext (proj_rho a X g v)

/-- The inclusion `X_a ⟶ X`. -/
def inclHom (a : Z2) (X : RepZ2) : piece a X ⟶ X where
  hom := FGModuleCat.ofHom (eig a X).subtype
  comm _ := FGModuleCat.hom_ext <| LinearMap.ext fun _ => rfl

theorem inclHom_projHom (a b : Z2) (X : RepZ2) :
    inclHom a X ≫ projHom b X = if h : a = b then eqToHom (by rw [h]) else 0 := by
  split_ifs with h
  · subst h
    refine Action.Hom.ext (FGModuleCat.hom_ext (LinearMap.ext fun ⟨v, hv⟩ => Subtype.ext ?_))
    exact (proj_of_mem hv).trans (if_pos rfl)
  · refine Action.Hom.ext (FGModuleCat.hom_ext (LinearMap.ext fun ⟨v, hv⟩ => Subtype.ext ?_))
    exact (proj_of_mem hv).trans (if_neg h)

theorem univ_eq : (Finset.univ : Finset Z2) = {1, gen} := by decide

/-- `X ≅ X₁ ⊕ X_gen`: every representation of `ℤ/2` over `ℚ` splits into eigenspaces. -/
def decompIso (X : RepZ2) : X ≅ ⨁ fun i : (Finset.univ : Finset Z2) => piece i.1 X where
  hom := biproduct.lift fun i => projHom i.1 X
  inv := biproduct.desc fun i => inclHom i.1 X
  hom_inv_id := by
    rw [biproduct.lift_desc, Finset.sum_coe_sort Finset.univ fun a => projHom a X ≫ inclHom a X,
      univ_eq, Finset.sum_pair gen_ne_one.symm]
    exact Action.Hom.ext (FGModuleCat.hom_ext (LinearMap.ext fun v => proj_add X v))
  inv_hom_id := by
    refine biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun j => ?_
    simp only [biproduct.ι_desc_assoc, Category.assoc, biproduct.lift_π, Category.comp_id,
      biproduct.ι_π, inclHom_projHom]
    rcases eq_or_ne i j with rfl | h
    · simp
    · simp [h, Subtype.coe_ne_coe.2 h]

/-- The faithful `ℤ/2`-grading of `Rep(ℤ/2)` over `ℚ` by the eigenvalue of the generator:
`C_1` = representations on which the generator acts by `1`, `C_gen` = by `-1`.
See more: Etingof–Nikshych–Ostrik, On fusion categories, Definition 5.9. -/
def grading : TensorGrading RepZ2 Z2 where
  component := component
  isClosedUnderIsomorphisms a := ⟨fun {X Y} e hX g => by
    have h := e.inv.comm g
    calc Action.ρ Y g = Action.ρ Y g ≫ e.inv.hom ≫ e.hom.hom := by
          rw [← Action.comp_hom, e.inv_hom_id, Action.id_hom, Category.comp_id]
      _ = sgn a g • 𝟙 Y.V := by
          rw [← Category.assoc, h, hX, Category.assoc, Linear.smul_comp, Category.id_comp,
            Linear.comp_smul, ← Action.comp_hom, e.inv_hom_id, Action.id_hom]⟩
  containsZero _ :=
    ⟨⟨0, isZero_zero _, fun _ => ((Action.forget _ _).map_isZero (isZero_zero _)).eq_of_src _ _⟩⟩
  hom_eq_zero {a b} hab {X Y} hX hY f := by
    have h := f.comm gen
    rw [hX, hY, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id] at h
    have h' : (sgn a gen - sgn b gen) • f.hom = 0 := by rw [sub_smul, h, sub_self]
    exact Action.Hom.ext (((smul_eq_zero.1 h').resolve_left
      (sub_ne_zero.2 (sgn_gen_ne hab))).trans Action.zero_hom.symm)
  exists_iso_biproduct X :=
    ⟨Finset.univ, fun i => piece i.1 X, fun i => piece_mem i.1 X, ⟨decompIso X⟩⟩
  tensor_mem {a b X Y} hX hY g := by
    rw [Action.tensor_ρ, hX, hY, MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight,
      MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_smul,
      ← MonoidalCategory.tensorHom_def, id_tensorHom_id, sgn_mul_left, mul_comm]
    rfl
  unit_mem g := by rw [Action.tensorUnit_ρ, sgn_one_left, one_smul]; rfl
  dual_mem {a X} hX g := by
    rw [Action.rightDual_ρ, hX, rightAdjointMate_smul_id, sgn_inv_left, sgn_inv_right]; rfl

theorem sgn_mul_right (a g h : Z2) : sgn a (g * h) = sgn a g * sgn a h := by
  have : sgnZ a (g * h) = sgnZ a g * sgnZ a h := by revert a g h; decide
  simp only [sgn, this, Int.cast_mul]

/-- The one-dimensional representation of `ℤ/2` on `ℚ` with character `sgn a`. -/
def charRep (a : Z2) : Representation ℚ Z2 ℚ where
  toFun g := sgn a g • LinearMap.id
  map_one' := by rw [sgn_one_right, one_smul]; rfl
  map_mul' g h := by ext; simp [sgn_mul_right, mul_comm]

/-- The grading of `Rep(ℤ/2)` is faithful: `C_a` contains the character `sgn a`. -/
theorem grading_isFaithful : grading.IsFaithful := fun a =>
  ⟨FDRep.of (charRep a), (component_iff _ _).2 fun _ => rfl, fun h => by
    have h' := (IsZero.iff_id_eq_zero _).1 ((Action.forget _ _).map_isZero h)
    exact one_ne_zero (α := ℚ) (congrArg (fun f => f.hom.hom (1 : ℚ)) h')⟩

/-- Exclusion test of `C_ad`: the sign representation of `ℤ/2` lies in the component `C_gen` of
the grading, so it is not in `Rep(ℤ/2)_ad` (`MonoidalCategory.adjointSubcategory_le_component_one`).
Catalogue: qt-def-adjoint-subcategory-2. -/
theorem sign_not_mem_adjointSubcategory : ¬ adjointSubcategory RepZ2 (FDRep.of (charRep gen)) :=
  fun h => by
    have h1 := (component_iff 1 _).1 (adjointSubcategory_le_component_one grading _ h) gen
    have h2 := congrArg (fun f : ℚ →ₗ[ℚ] ℚ => f 1) h1
    simp [charRep, sgn, sgnZ, gen_ne_one] at h2
    norm_num at h2

/-- The normalised 3-cocycle `(a, b, c) ↦ (-1)^{abc}` of `ℤ/2`, with values in `ℤˣ`. -/
def omegaZ (a b c : Z2) : ℤˣ := if a = gen ∧ b = gen ∧ c = gen then -1 else 1

theorem omegaZ_cocycle (a b c e : Z2) :
    omegaZ (a * b) c e * omegaZ a b (c * e) = omegaZ a b c * omegaZ a (b * c) e * omegaZ b c e := by
  revert a b c e; decide

theorem omegaZ_normalised (a b : Z2) :
    omegaZ 1 a b = 1 ∧ omegaZ a 1 b = 1 ∧ omegaZ a b 1 = 1 := by
  revert a b; decide

/-- The datum `(ℤ/2, 1, ω, 1)`, `ω(a, b, c) = (-1)^{abc}`: `C(ℤ/2, 1, ω, 1) = Vec^ω_{ℤ/2}`.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §8.8, unnumbered. -/
def vecOmegaDatum : GroupTheoreticalDatum ℚ Z2 where
  H := ⊥
  ω a b c := Units.map (Int.castRingHom ℚ).toMonoidHom (omegaZ a b c)
  cocycle a b c e := by simp only [← map_mul, omegaZ_cocycle]
  normalised a b := by simp only [omegaZ_normalised, map_one, and_self]
  ψ _ _ := 1
  coboundary a b c := by
    obtain ⟨a, ha⟩ := a; obtain ⟨b, hb⟩ := b; obtain ⟨c, hc⟩ := c
    rw [Subgroup.mem_bot] at ha hb hc
    subst ha hb hc
    simp [(omegaZ_normalised 1 1).1]

/-- The datum `(ℤ/2, ℤ/2, 1, 1)`: `C(ℤ/2, ℤ/2, 1, 1)` is the category of `ℚ[ℤ/2]`-bimodules in
`Vec_{ℤ/2}`. -/
def regDatum : GroupTheoreticalDatum ℚ Z2 where
  H := ⊤
  ω _ _ _ := 1
  cocycle _ _ _ _ := by simp
  normalised _ _ := ⟨rfl, rfl, rfl⟩
  ψ _ _ := 1
  coboundary _ _ _ := by simp

theorem isInternal_range_lsingle :
    DirectSum.IsInternal fun g : Z2 => LinearMap.range (Finsupp.lsingle (R := ℚ) (M := ℚ) g) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ Finsupp.iSup_lsingle_range
  refine iSupIndep_def.2 fun i => ?_
  simpa [Set.mem_compl_singleton_iff] using
    Finsupp.disjoint_lsingle_lsingle (R := ℚ) (M := ℚ) {i} {i}ᶜ disjoint_compl_right

/-- The regular bimodule `ℚ[ℤ/2]` of `C(ℤ/2, ℤ/2, 1, 1)`: `V = ℚ[ℤ/2]`, `V_g = ℚ e_g`,
`L_h e_g = e_{hg}`, `R_h e_g = e_{gh}`.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §8.8, unnumbered. -/
def regularBimodule : regDatum.Bimodule where
  V := Z2 →₀ ℚ
  grade g := LinearMap.range (Finsupp.lsingle g)
  isInternal := isInternal_range_lsingle
  left a := Finsupp.lmapDomain ℚ ℚ ((a : Z2) * ·)
  right a := Finsupp.lmapDomain ℚ ℚ (· * (a : Z2))
  left_mem a g v := by
    rintro ⟨r, rfl⟩
    exact ⟨r, by simp⟩
  right_mem a g v := by
    rintro ⟨r, rfl⟩
    exact ⟨r, by simp⟩
  left_one v := by
    show Finsupp.mapDomain ((1 : Z2) * ·) v = ((1 : ℚˣ) : ℚ) • v
    rw [Units.val_one, one_smul]
    exact (congrArg (Finsupp.mapDomain · v) (funext one_mul)).trans Finsupp.mapDomain_id
  right_one v := by
    show Finsupp.mapDomain (· * (1 : Z2)) v = ((1 : ℚˣ) : ℚ) • v
    rw [Units.val_one, one_smul]
    exact (congrArg (Finsupp.mapDomain · v) (funext mul_one)).trans Finsupp.mapDomain_id
  left_mul a b g v _ := by
    show Finsupp.mapDomain ((a : Z2) * ·) (Finsupp.mapDomain ((b : Z2) * ·) v) =
      ((1 * 1 : ℚˣ) : ℚ) • Finsupp.mapDomain ((a : Z2) * b * ·) v
    rw [mul_one, Units.val_one, one_smul, ← Finsupp.mapDomain_comp]
    exact congrArg (Finsupp.mapDomain · v) (funext fun x => (mul_assoc _ _ x).symm)
  right_mul a b g v _ := by
    show Finsupp.mapDomain (· * (b : Z2)) (Finsupp.mapDomain (· * (a : Z2)) v) =
      (((1 : ℚˣ)⁻¹ * 1 : ℚˣ) : ℚ) • Finsupp.mapDomain (· * ((a : Z2) * b)) v
    rw [inv_one, mul_one, Units.val_one, one_smul, ← Finsupp.mapDomain_comp]
    exact congrArg (Finsupp.mapDomain · v) (funext fun x => mul_assoc x _ _)
  left_right a b g v _ := by
    show Finsupp.mapDomain (· * (b : Z2)) (Finsupp.mapDomain ((a : Z2) * ·) v) =
      (((1 : ℚˣ)⁻¹ : ℚˣ) : ℚ) •
        Finsupp.mapDomain ((a : Z2) * ·) (Finsupp.mapDomain (· * (b : Z2)) v)
    rw [inv_one, Units.val_one, one_smul, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    exact congrArg (Finsupp.mapDomain · v) (funext fun x => mul_assoc _ x _)

/-- The datum `(ℤ/2, 1, 1, 1)`: `C(ℤ/2, 1, 1, 1)` is the category of `ℤ/2`-graded spaces. -/
def vecDatum : GroupTheoreticalDatum ℚ Z2 where
  H := ⊥
  ω _ _ _ := 1
  cocycle _ _ _ _ := by simp
  normalised _ _ := ⟨rfl, rfl, rfl⟩
  ψ _ _ := 1
  coboundary _ _ _ := by simp

/-- The graded space `ℚ[ℤ/2]` (`V_g = ℚ e_g`) as an object of `C(ℤ/2, 1, 1, 1)`: `L_1 = R_1 = id`.
-/
def gradedRegular : vecDatum.Bimodule where
  V := Z2 →₀ ℚ
  grade g := LinearMap.range (Finsupp.lsingle g)
  isInternal := isInternal_range_lsingle
  left _ := LinearMap.id
  right _ := LinearMap.id
  left_mem a g v hv := by
    rw [Subgroup.mem_bot.1 a.2, one_mul]
    exact hv
  right_mem a g v hv := by
    rw [Subgroup.mem_bot.1 a.2, mul_one]
    exact hv
  left_one v := by
    show v = ((1 : ℚˣ) : ℚ) • v
    rw [Units.val_one, one_smul]
  right_one v := by
    show v = ((1 : ℚˣ) : ℚ) • v
    rw [Units.val_one, one_smul]
  left_mul _ _ _ v _ := by
    show v = ((1 * 1 : ℚˣ) : ℚ) • v
    rw [mul_one, Units.val_one, one_smul]
  right_mul _ _ _ v _ := by
    show v = (((1 : ℚˣ)⁻¹ * 1 : ℚˣ) : ℚ) • v
    rw [inv_one, mul_one, Units.val_one, one_smul]
  left_right _ _ _ v _ := by
    show v = (((1 : ℚˣ)⁻¹ : ℚˣ) : ℚ) • v
    rw [inv_one, Units.val_one, one_smul]

/-- The projection `ℚ[ℤ/2] → ℚ e₁ ⊆ ℚ[ℤ/2]` onto degree `1`, `e₁ ↦ e₁`, `e_gen ↦ 0`: a
degree-preserving non-scalar endomorphism of `gradedRegular` in `C(ℤ/2, 1, 1, 1)`.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §8.8, unnumbered. -/
def projOne : GroupTheoreticalDatum.Bimodule.Hom gradedRegular gradedRegular where
  toLinearMap := Finsupp.lsingle (R := ℚ) (M := ℚ) (1 : Z2) ∘ₗ Finsupp.lapply 1
  map_grade g v := by
    rintro ⟨r, rfl⟩
    rcases eq_or_ne g 1 with rfl | hg
    · exact ⟨_, rfl⟩
    · have h0 : (Finsupp.lsingle (R := ℚ) (M := ℚ) (1 : Z2) ∘ₗ Finsupp.lapply 1)
          (Finsupp.lsingle (R := ℚ) (M := ℚ) g r) = 0 := by
        simp [hg]
      exact h0 ▸ Submodule.zero_mem _
  map_left _ _ := rfl
  map_right _ _ := rfl

/-- `projOne` is not the identity morphism: it kills `e_gen`. -/
theorem projOne_ne_id : projOne.toLinearMap ≠ LinearMap.id := fun h => by
  have h1 := congrArg (fun v : Z2 →₀ ℚ => v gen)
    (LinearMap.congr_fun h (Finsupp.single gen 1 : Z2 →₀ ℚ))
  change Finsupp.single 1 ((Finsupp.single gen 1 : Z2 →₀ ℚ) 1) gen =
    (Finsupp.single gen 1 : Z2 →₀ ℚ) gen at h1
  simp [gen_ne_one] at h1

/-- `projOne` is not the zero morphism: it fixes `e₁`. -/
theorem projOne_ne_zero : projOne.toLinearMap ≠ 0 := fun h => by
  have h1 := congrArg (fun v : Z2 →₀ ℚ => v 1)
    (LinearMap.congr_fun h (Finsupp.single 1 1 : Z2 →₀ ℚ))
  change Finsupp.single 1 ((Finsupp.single 1 1 : Z2 →₀ ℚ) 1) 1 = (0 : Z2 →₀ ℚ) 1 at h1
  simp at h1

end QT.Witnesses.CategoryTheory.Monoidal.Fusion.FrobeniusPerron

namespace QT.Witnesses.CategoryTheory.Monoidal.Fusion.FrobeniusPerron

/-- Non-example: shifting the degrees of the grading of `Rep(ℤ/2)` by the generator,
`C'_a = C_{a · gen}`, gives again a decomposition of the category into two subcategories, but
not a `ℤ/2`-grading: the unit object lies in `C'_gen`, not in `C'_1`. -/
theorem not_exists_tensorGrading_shift :
    ¬ ∃ γ : TensorGrading RepZ2 Z2, ∀ a X, γ.component a X ↔ component (a * gen) X := by
  rintro ⟨γ, hγ⟩
  have h1 := (hγ 1 _).1 γ.unit_mem gen
  rw [Action.tensorUnit_ρ] at h1
  have h2 : (1 : ℚ) = sgn (1 * gen) gen • (1 : ℚ) := congrArg (fun f => f.hom.hom (1 : ℚ)) h1
  simp [sgn, sgnZ, gen_ne_one] at h2
  norm_num at h2

end QT.Witnesses.CategoryTheory.Monoidal.Fusion.FrobeniusPerron

namespace CategoryTheory.MonoidalCategory

section UnitAndDuals

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RightRigidCategory C] [HasFiniteBiproducts C] {G : Type w} [Group G]

/-- The requirements on the unit object and on the duals follow from the one on the tensor
product: a decomposition `C = ⊕_g C_g` with `C_g ⊗ C_h ⊆ C_{gh}` is a `G`-grading, in exactly one
way. So no assignment of components meets the other requirements and fails one of these two. -/
theorem TensorGrading.existsUnique_toGroupGrading_eq (γ : GroupGrading G C) :
    ∃! τ : TensorGrading C G, τ.toGroupGrading = γ :=
  ⟨⟨γ, γ.unit_mem, fun hX => γ.rightDual_mem hX⟩, rfl, fun τ hτ => by cases τ; cases hτ; rfl⟩

/-- The degree of the unit object is forced: a nonzero unit object lies in no component other
than `C_1`. -/
theorem TensorGrading.eq_one_of_unit_mem (γ : TensorGrading C G) (h1 : ¬ IsZero (𝟙_ C)) {g : G}
    (hg : γ.component g (𝟙_ C)) : g = 1 := by
  by_contra hne
  exact h1 ((IsZero.iff_id_eq_zero _).2 (γ.hom_eq_zero hne hg γ.unit_mem _))

/-- The degree of a dual is forced: if the dual of a nonzero object of `C_g` lies in `C_h`, then
`h = g⁻¹`. In particular it lies in `C_g` only if `g` is an involution. -/
theorem TensorGrading.eq_inv_of_rightDual_mem (γ : TensorGrading C G) {g h : G} {X : C}
    (hX : γ.component g X) (hne : ¬ IsZero X) (hd : γ.component h Xᘁ) : h = g⁻¹ := by
  by_contra hgh
  exact hne (isZero_of_isZero_rightDual
    ((IsZero.iff_id_eq_zero _).2 (γ.hom_eq_zero hgh hd (γ.dual_mem hX) _)))

/-- Components of different degrees are orthogonal: if the unit object has a nonzero morphism to
every nonzero object, then only the trivial group grades the category faithfully, since the unit
object, of degree `1`, maps nontrivially to the nonzero object that a faithful grading has in each
degree. -/
theorem TensorGrading.subsingleton_of_isFaithful (γ : TensorGrading C G) (hγ : γ.IsFaithful)
    (h : ∀ X : C, ¬ IsZero X → ∃ f : 𝟙_ C ⟶ X, f ≠ 0) : Subsingleton G := by
  have key : ∀ g : G, g = 1 := fun g => by
    obtain ⟨X, hX, hne⟩ := hγ g
    obtain ⟨f, hf⟩ := h X hne
    by_contra hg
    exact hf (γ.hom_eq_zero (Ne.symm hg) γ.unit_mem hX f)
  exact ⟨fun a b => (key a).trans (key b).symm⟩

/-- Every object is a sum of homogeneous objects: a grading by the trivial group has the whole
category for its one component, so two such gradings are equal. -/
theorem TensorGrading.eq_of_subsingleton [Subsingleton G] (γ γ' : TensorGrading C G) :
    γ = γ' := by
  have key : ∀ (τ : TensorGrading C G) (g : G) (X : C), τ.component g X := fun τ g X => by
    obtain ⟨s, Y, hY, ⟨e⟩⟩ := τ.exists_iso_biproduct X
    rw [Subsingleton.elim g 1]
    exact τ.mem_one_of_isZero hY e fun i hi => absurd (Subsingleton.elim _ _) hi
  have hc : γ.component = γ'.component := by
    funext g X
    exact propext ⟨fun _ => key γ' g X, fun _ => key γ g X⟩
  rcases γ with ⟨⟨c, _, _, _, _, _⟩, _, _⟩
  rcases γ' with ⟨⟨c', _, _, _, _, _⟩, _, _⟩
  obtain rfl : c = c' := hc
  rfl

end UnitAndDuals

/-- Example with elements of order three: over a field `k` with a primitive cube root of unity
`ζ`, the finite-dimensional representations of the group of order three have a faithful grading
by that group, whose component `C_a` consists of the representations on which the generator acts
by `ζ ^ a`. (The finite biproducts of this abelian category are a hypothesis, for want of an
instance in Mathlib.) By `TensorGrading.eq_inv_of_rightDual_mem`, the dual of a nonzero object
of `C_a`, `a ≠ 0`, lies in `C_{-a}` and not in `C_a`. -/
theorem exists_isFaithful_tensorGrading_cyclicThree {k : Type} [Field k] (ζ : k)
    (hζ : ζ ^ 2 + ζ + 1 = 0) (h3 : (3 : k) ≠ 0)
    [HasFiniteBiproducts (FDRep k (Multiplicative (ZMod 3)))] :
    ∃ γ : TensorGrading (FDRep k (Multiplicative (ZMod 3))) (Multiplicative (ZMod 3)),
      γ.IsFaithful ∧ ∀ a X, γ.component a X ↔
        Action.ρ X (Multiplicative.ofAdd 1) = ζ ^ (Multiplicative.toAdd a).val • 𝟙 X.V :=
  ⟨⟨TensorCat.CyclicThree.eigenGrading hζ h3, GroupGrading.unit_mem _,
      fun hX => GroupGrading.rightDual_mem _ hX⟩,
    fun a => TensorCat.CyclicThree.exists_mem_eigenComponent_not_isZero hζ a, fun _ _ => Iff.rfl⟩

end CategoryTheory.MonoidalCategory
