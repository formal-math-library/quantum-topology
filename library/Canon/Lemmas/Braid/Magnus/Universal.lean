import Canon.ChordDiagram.OfSingularBraid
import Canon.Lemmas.Braid.DiagramClass
import Canon.Lemmas.Braid.Magnus.Canonical
import Canon.Lemmas.Braid.VassilievExamples
import Canon.Lemmas.GroupAlgebra.Augmentation

/-!
# The Magnus expansion of pure braids as a universal Vassiliev invariant

The Magnus expansion of pure braids on `m` strands is injective on the graded pieces of the
filtration of the group algebra by the powers of the augmentation ideal
(`Braid.mem_augPow_succ_of_leading_eq_zero`).  Consequences:

* an element whose expansion has no terms of degree less than `n` lies in the `n`-th power of
  the augmentation ideal (`Braid.mem_augPow_of_magnusLin_mem_degreeGE`);
* in characteristic zero the Magnus expansion is injective on pure braids
  (`Braid.magnus_injective`);
* in characteristic zero two distinct pure braids are told apart by a Vassiliev invariant with
  values in the ring of coefficients (`Braid.exists_isVassilievOn_intCast_ne`);
* taking the term of degree `n` induces a linear isomorphism from the `n`-th graded piece of the
  group algebra onto the span of the diagrams with `n` chords, whose inverse is the canonical
  map `Braid.diagramClass` (`Braid.exists_gradedEquiv_magnus`).
-/

open MonoidAlgebra GroupAlgebra ChordDiagram GradedCompletion

namespace Braid

open SingularBraidMonoid

section CommRing

variable (R : Type*) [CommRing R] (m : ℕ)

/-- The linear extension over `R` of a function on braids, on the desingularization of a
singular braid, is the extension of the function by the Vassiliev skein relation. -/
lemma lin_desingularize {V : Type*} [AddCommGroup V] [Module R V] (v : BraidGroup m → V)
    (s : SingularBraidMonoid m) : lin R v (desingularize R m s) = skeinExtension v s := by
  rw [← mapRingHom_desingularize, lin_mapRingHom_intCast, skeinExtension_eq_linExt]

/-- The linear extension of a Vassiliev invariant of pure braids of order at most `n` kills the
`(n + 1)`-st power of the augmentation ideal of the group algebra over `R`. -/
theorem lin_eq_zero_of_isVassilievOn {V : Type*} [AddCommGroup V] [Module R V] {n : ℕ}
    {v : BraidGroup m → V} (hv : IsVassilievOn (1 : Equiv.Perm (Fin m)) n v)
    {x : MonoidAlgebra R ↥(PureBraidGroup m)} (hx : x ∈ augPow R ↥(PureBraidGroup m) (n + 1)) :
    lin R (fun p : ↥(PureBraidGroup m) => v p) x = 0 := by
  rw [← span_singular_eq_augPow] at hx
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro y ⟨s, hs, hd, hy⟩
    rw [lin_comp_mapDomain R Subtype.val v, hy, lin_desingularize]
    exact hv s hs (by omega)
  · exact map_zero _
  · intro a b _ _ ha hb
    rw [map_add, ha, hb, add_zero]
  · intro c a _ ha
    rw [map_smul, ha, smul_zero]

variable {R m}

/-- An element of the group algebra of the pure braid group whose Magnus expansion has no terms
of degree less than `n` lies in the `n`-th power of the augmentation ideal. -/
theorem mem_augPow_of_magnusLin_mem_degreeGE {n : ℕ} {x : MonoidAlgebra R ↥(PureBraidGroup m)}
    (hx : magnusLin R m x ∈ degreeGE (HorizontalAlgebra.gradedPart R m) n) :
    x ∈ augPow R ↥(PureBraidGroup m) n := by
  induction n with
  | zero => exact Submodule.mem_top
  | succ n ih =>
    exact mem_augPow_succ_of_leading_eq_zero (ih (degreeGE_antitone _ (Nat.le_succ n) hx))
      (mem_degreeGE.1 hx n (Nat.lt_succ_self n))

variable (R m)

/-- The Magnus expansion is injective on pure braids, over a ring of coefficients of
characteristic zero. -/
theorem magnus_injective [CharZero R] : Function.Injective (magnus R m) := by
  intro β γ h
  by_contra hne
  have hg : γ⁻¹ * β ≠ 1 := fun h1 => hne (inv_mul_eq_one.1 h1).symm
  obtain ⟨k, v, hv, hvne⟩ := dimSeparated_pureBraidGroup m (γ⁻¹ * β) hg
  have h1 : single β (1 : R) - single γ 1 ∈ augPow R ↥(PureBraidGroup m) k := by
    refine mem_augPow_of_magnusLin_mem_degreeGE ?_
    rw [map_sub, magnusLin_single, magnusLin_single, one_smul, one_smul, h, sub_self]
    exact zero_mem _
  have h2 : single (γ⁻¹ * β) (1 : R) - 1 ∈ augPow R ↥(PureBraidGroup m) k := by
    have h3 := mul_mem_augPow_left (single γ⁻¹ (1 : R)) h1
    rwa [mul_sub, single_mul_single, single_mul_single, inv_mul_cancel, mul_one, ← one_def]
      at h3
  have h4 := lin_intCast_eq_zero R hv h2
  rw [map_sub, lin_single, one_def, lin_single, one_smul, one_smul, sub_eq_zero] at h4
  exact hvne (Int.cast_injective h4)

/-- Over a ring of coefficients of characteristic zero, two distinct pure braids take different
values under a Vassiliev invariant of pure braids with values in the ring: an integer-valued
one, read in the ring. -/
theorem exists_isVassilievOn_intCast_ne [CharZero R] {β γ : ↥(PureBraidGroup m)} (h : β ≠ γ) :
    ∃ (n : ℕ) (v : BraidGroup m → R),
      IsVassilievOn (1 : Equiv.Perm (Fin m)) n v ∧ v β ≠ v γ := by
  have hne : (β : BraidGroup m) ≠ γ := fun h' => h (Subtype.ext h')
  have hperm : BraidGroup.toPerm m β = BraidGroup.toPerm m γ := by
    rw [PureBraidGroup.mem_iff.1 β.2, PureBraidGroup.mem_iff.1 γ.2]
  obtain ⟨n, v, hv, hvne⟩ :=
    exists_isVassilievOn_ne_of_dimSeparated (dimSeparated_pureBraidGroup m) hne hperm
  rw [PureBraidGroup.mem_iff.1 β.2] at hv
  refine ⟨n, fun b => (v b : R), ?_, fun h' => hvne (Int.cast_injective h')⟩
  intro x hx hk
  rw [skeinExtension_eq_linExt]
  have h1 := linExt_comp_addMonoidHom (Int.castAddHom R) v (desingularize ℤ m x)
  simp only [Int.coe_castAddHom] at h1
  rw [h1, ← skeinExtension_eq_linExt, hv x hx hk, Int.cast_zero]

end CommRing

section Graded

variable (K : Type*) [CommRing K] (m n : ℕ)

/-- The term of degree `n` of the Magnus expansion, on the `n`-th power of the augmentation
ideal, as a linear map to the span of the diagrams with `n` chords. -/
noncomputable def magnusGraded :
    ↥((augmentationIdealB K ↥(PureBraidGroup m) ^ n).restrictScalars K) →ₗ[K]
      ↥(HorizontalAlgebra.gradedPart K m n) :=
  LinearMap.codRestrict (HorizontalAlgebra.gradedPart K m n)
    ((component (HorizontalAlgebra.gradedPart K m) n ∘ₗ magnusLin K m) ∘ₗ
      ((augmentationIdealB K ↥(PureBraidGroup m) ^ n).restrictScalars K).subtype)
    fun _ => component_mem n _

/-- The value of `Braid.magnusGraded`. -/
lemma coe_magnusGraded
    (x : ↥((augmentationIdealB K ↥(PureBraidGroup m) ^ n).restrictScalars K)) :
    (magnusGraded K m n x : HorizontalAlgebra K m) =
      component (HorizontalAlgebra.gradedPart K m) n (magnusLin K m x.val) :=
  rfl

/-- A surjective linear map induces a linear isomorphism from the quotient by its kernel, given
as any submodule equal to the kernel. -/
lemma exists_quotEquiv_of_ker_eq {F M W : Type*} [Ring F] [AddCommGroup M] [Module F M]
    [AddCommGroup W] [Module F W] {N' : Submodule F M} (L : M →ₗ[F] W)
    (hker : N' = LinearMap.ker L) (hsurj : Function.Surjective L) :
    ∃ e : (M ⧸ N') ≃ₗ[F] W, ∀ x : M, e (Submodule.Quotient.mk x) = L x :=
  ⟨(Submodule.quotEquivOfEq _ _ hker).trans (L.quotKerEquivOfSurjective hsurj), fun x => by
    rw [LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
      LinearMap.quotKerEquivOfSurjective_apply_mk]⟩

/-- The kernel of the term of degree `n` of the Magnus expansion on the `n`-th power of the
augmentation ideal is the `(n + 1)`-st power. -/
lemma ker_magnusGraded :
    ((augmentationIdealB K ↥(PureBraidGroup m) ^ (n + 1)).restrictScalars K).submoduleOf
        ((augmentationIdealB K ↥(PureBraidGroup m) ^ n).restrictScalars K) =
      LinearMap.ker (magnusGraded K m n) := by
  ext x
  have h1 : x ∈ ((augmentationIdealB K ↥(PureBraidGroup m) ^ (n + 1)).restrictScalars K).submoduleOf
      ((augmentationIdealB K ↥(PureBraidGroup m) ^ n).restrictScalars K) ↔
      x.val ∈ augPow K ↥(PureBraidGroup m) (n + 1) := by
    rw [← augmentationIdeal_pow_restrictScalars]
    exact Iff.rfl
  rw [h1, LinearMap.mem_ker, ← Submodule.coe_eq_zero, coe_magnusGraded]
  constructor
  · intro hx
    exact mem_degreeGE.1 (magnusLin_mem_degreeGE K m hx) n (Nat.lt_succ_self n)
  · intro hx
    have hx' : x.val ∈ augPow K ↥(PureBraidGroup m) n := by
      rw [← augmentationIdeal_pow_restrictScalars]
      exact x.2
    exact mem_augPow_succ_of_leading_eq_zero hx' hx

/-- The term of degree `n` of the Magnus expansion reaches every combination of diagrams with
`n` chords on the `n`-th power of the augmentation ideal. -/
lemma magnusGraded_surjective : Function.Surjective (magnusGraded K m n) := by
  intro D
  obtain ⟨x, hx, hxD⟩ := exists_leading_eq (k := K) D.2
  have hx' : x ∈ (augmentationIdealB K ↥(PureBraidGroup m) ^ n).restrictScalars K := by
    rw [augmentationIdeal_pow_restrictScalars]
    exact hx
  exact ⟨⟨x, hx'⟩, Subtype.ext hxD⟩

/-- Taking the term of degree `n` of the Magnus expansion induces a linear isomorphism from the
`n`-th graded piece of the group algebra of the pure braid group onto the span of the diagrams
with `n` chords.  The inverse isomorphism is the canonical map `Braid.diagramClass`. -/
theorem exists_gradedEquiv_magnus :
    ∃ e : (↥((augmentationIdealB K ↥(PureBraidGroup m) ^ n).restrictScalars K) ⧸
          ((augmentationIdealB K ↥(PureBraidGroup m) ^ (n + 1)).restrictScalars K).submoduleOf
            ((augmentationIdealB K ↥(PureBraidGroup m) ^ n).restrictScalars K))
        ≃ₗ[K] ↥(HorizontalAlgebra.gradedPart K m n),
      (∀ x : ↥((augmentationIdealB K ↥(PureBraidGroup m) ^ n).restrictScalars K),
        (e (Submodule.Quotient.mk x) : HorizontalAlgebra K m) =
          component (HorizontalAlgebra.gradedPart K m) n
            (Finsupp.linearCombination K (magnus K m) x.val.coeff)) ∧
      ∀ D : ↥(HorizontalAlgebra.gradedPart K m n), e.symm D = diagramClass K m n D := by
  obtain ⟨e, he⟩ := exists_quotEquiv_of_ker_eq (magnusGraded K m n) (ker_magnusGraded K m n)
    (magnusGraded_surjective K m n)
  refine ⟨e, fun x => ?_, fun D => ?_⟩
  · rw [he, coe_magnusGraded, magnusLin_apply]
  · obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (diagramClass K m n D)
    rw [← hx, LinearEquiv.symm_apply_eq, he]
    apply Subtype.ext
    rw [coe_magnusGraded]
    exact (leading_eq_of_diagramClass_eq hx.symm).symm

end Graded

end Braid
