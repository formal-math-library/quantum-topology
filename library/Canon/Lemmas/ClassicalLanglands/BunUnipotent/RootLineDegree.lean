import Canon.ClassicalLanglands.CoherentCohomology
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.CharacterFrame
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Places.Lines
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Degree

/-!
# The degree of the line of a character of a torus torsor on a curve

All non-zero rational sections of a line bundle on a smooth projective connected curve have the
same degree. For a torsor of a split torus with sections on two affine charts and transition `τ`
the line of a character `χ` has frames with transition `χ(τ)`, so this degree gives the dimensions
of the kernel and cokernel of `(a, b) ↦ a - χ(τ) b`.

## Main results

* `ClassicalLanglands.CurveBridge.sectionDegree_eq_of_frames`: independence of the section.
* `AlgebraicGeometry.SplitTorus.exists_characterDegree`: the degree of the line of a character.
-/

universe w₁ w₂ u

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry TopologicalSpace AlgebraicSet Module
open scoped MonObj

noncomputable section

namespace ClassicalLanglands.CurveBridge

variable {X : Scheme.{u}} {L : X.Modules}

/-- A trivialising section is a frame with one member. -/
theorem isFrame_single_of_isTrivializingSection {V : X.Opens} {t : Γ(L, V)}
    (ht : L.IsTrivializingSection t) : IsFrame L fun _ : Fin 1 ↦ t := fun W h ↦ by
  convert! (ht W h).comp (Equiv.funUnique (Fin 1) Γ(X, W)).bijective using 1
  funext a
  simp [frameMap]

/-- A module with trivialising sections on two opens covering the space has frames. -/
theorem hasFrames_of_isTrivializingSection {U₀ U₁ : X.Opens} (hcov : U₀ ⊔ U₁ = ⊤)
    {e₀ : Γ(L, U₀)} {e₁ : Γ(L, U₁)} (he₀ : L.IsTrivializingSection e₀)
    (he₁ : L.IsTrivializingSection e₁) : HasFrames L := fun x ↦ by
  rcases (show x ∈ U₀ ⊔ U₁ from hcov ▸ trivial) with h | h
  · exact ⟨U₀, h, 1, _, isFrame_single_of_isTrivializingSection he₀⟩
  · exact ⟨U₁, h, 1, _, isFrame_single_of_isTrivializingSection he₁⟩

/-- A trivialising section over a non-empty open is not zero. -/
theorem isTrivializingSection_ne_zero {V : X.Opens} [Nonempty V] {t : Γ(L, V)}
    (ht : L.IsTrivializingSection t) : t ≠ 0 := fun h ↦
  one_ne_zero (α := Γ(X, V)) ((ht V le_rfl).1 (show
    (1 : Γ(X, V)) • L.presheaf.map (homOfLE le_rfl).op t =
      (0 : Γ(X, V)) • L.presheaf.map (homOfLE le_rfl).op t by rw [h, map_zero, smul_zero, smul_zero]))

variable {k : Type u} [Field k] [IsAlgClosed k] [AlgebraicGeometry.IsIntegral X]
  [IsLocallyNoetherian X] (f : X ⟶ Spec (.of k)) [IsSmoothProjectiveCurve f]

/-- **All non-zero sections of a line bundle on a curve have the degree of a frame.** -/
theorem sectionDegree_eq_of_frames {U₀ U₁ : X.Opens} [Nonempty U₀] [Nonempty U₁]
    (hcov : U₀ ⊔ U₁ = ⊤) {e₀ : Γ(L, U₀)} {e₁ : Γ(L, U₁)} (he₀ : L.IsTrivializingSection e₀)
    (he₁ : L.IsTrivializingSection e₁) {U : X.Opens} (s : Γ(L, U)) (hs : s ≠ 0) :
    L.sectionDegree f s = L.sectionDegree f e₀ := by
  let _ := functionFieldAlgebra f
  have := isCurveField f
  have hL := hasFrames_of_isTrivializingSection hcov he₀ he₁
  have : Nonempty U := by
    by_contra h
    exact hs (TopCat.Presheaf.section_ext ⟨L.presheaf, L.isSheaf⟩ U s 0
      fun x hx ↦ (h ⟨⟨x, hx⟩⟩).elim)
  have hcoord : ∀ {V : X.Opens} [Nonempty V] {t : Γ(L, V)}, L.IsTrivializingSection t →
      ∀ {W : X.Opens} [Nonempty W] (r : Γ(L, W)), r ≠ 0 →
        ∃ c : X.functionField, c ≠ 0 ∧ toFibre L W r = c • toFibre L V t := by
    intro V _ t ht W _ r hr
    let b := (isFrame_single_of_isTrivializingSection ht).fibreBasis
    have h : toFibre L W r = b.repr (toFibre L W r) 0 • toFibre L V t := by
      conv_lhs => rw [← b.sum_repr (toFibre L W r)]
      rw [Fin.sum_univ_one, IsFrame.fibreBasis_apply]
    exact ⟨_, fun h0 ↦ hr (toFibre_injective hL W (by rw [h, h0, zero_smul, map_zero])), h⟩
  have hne := isTrivializingSection_ne_zero he₀
  obtain ⟨c, hc, hsc⟩ := hcoord he₀ s hs
  obtain ⟨c₁, hc₁, h₀₁⟩ := hcoord he₁ e₀ hne
  have hmem : ∀ {y : closedPoints X}, (y : X) ∈ U₀ → L.orderAt e₀ (y : X) = 0 := fun {y} hy ↦ by
    rw [orderAt_eq_ord hL he₀ hy one_ne_zero (one_smul _ _).symm, ord_toPlace f y,
      CurveField.ord_one]
  have hord : ∀ P : Place k X.functionField,
      L.orderAt s ((placeEquiv f).symm P : X) =
        CurveField.ord P c + L.orderAt e₀ ((placeEquiv f).symm P : X) := by
    intro P
    obtain ⟨y, rfl⟩ := (placeEquiv f).surjective P
    rw [Equiv.symm_apply_apply]
    by_cases hy : (y : X) ∈ U₀
    · rw [hmem hy, add_zero, orderAt_eq_ord hL he₀ hy hc hsc, ord_toPlace f y]
      rfl
    · have hy₁ : (y : X) ∈ U₁ :=
        ((show (y : X) ∈ U₀ ⊔ U₁ from hcov ▸ trivial).resolve_left hy)
      rw [orderAt_eq_ord hL he₁ hy₁ (mul_ne_zero hc hc₁) (by rw [hsc, h₀₁, smul_smul]),
        orderAt_eq_ord hL he₁ hy₁ hc₁ h₀₁, ord_toPlace f y, ord_toPlace f y,
        CurveField.ord_mul _ hc hc₁]
      rfl
  have hfin : (Function.support fun P : Place k X.functionField ↦
      L.orderAt e₀ ((placeEquiv f).symm P : X)).Finite := by
    refine (((finite_compl_of_nonempty f U₀ (Set.nonempty_coe_sort.1 ‹_›)).preimage
      (f := (Subtype.val : closedPoints X → X)) Subtype.val_injective.injOn).image
        (placeEquiv f)).subset fun P hP ↦ ?_
    exact ⟨_, ⟨trivial, fun hy ↦ hP (hmem hy)⟩, Equiv.apply_symm_apply _ _⟩
  rw [sectionDegree_eq_finsum_place f, sectionDegree_eq_finsum_place f, finsum_congr hord,
    finsum_add_distrib (CurveField.finite_setOf_ord_ne_zero c) hfin,
    CurveField.finsum_ord_eq_zero k c, zero_add]

end ClassicalLanglands.CurveBridge

namespace AlgebraicGeometry.SplitTorus

open ClassicalLanglands ClassicalLanglands.CurveBridge BunUnipotent

variable {k : Type u} [Field k] [IsAlgClosed k] {M : Type u} [AddCommGroup M]
  {C : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve C.hom] [IsIntegral C.left]
  [IsLocallyNoetherian C.left] (F : SchemeTorsor (scheme k M) C)

/-- **The degree of the line of a character** of a torsor with sections on two affine charts: it
is the degree of each non-zero rational section, and it gives the dimension of the cokernel of
`(a, b) ↦ a - χ(τ) b` minus that of its kernel. -/
theorem exists_characterDegree [HasDerivedCategory.{w₁} C.left.Modules]
    [HasDerivedCategory.{w₂} (ModuleCat.{u} (CommRingCat.of k))] {U₀ U₁ : C.left.Opens}
    [Nonempty ↑(U₀ ⊓ U₁)] (h₀ : IsAffineOpen U₀) (h₁ : IsAffineOpen U₁)
    (h₀₁ : IsAffineOpen (U₀ ⊓ U₁)) (hcov : U₀ ⊔ U₁ = ⊤) {σ₀ : openOver U₀ ⟶ F.tot}
    {σ₁ : openOver U₁ ⟶ F.tot} (hσ₀ : σ₀ ≫ F.proj = openι U₀) (hσ₁ : σ₁ ≫ F.proj = openι U₁)
    (τ : openOver (U₀ ⊓ U₁) ⟶ scheme k M)
    (hτ : openRes (inf_le_right : U₀ ⊓ U₁ ≤ U₁) ≫ σ₁ =
      lift (openRes (inf_le_left : U₀ ⊓ U₁ ≤ U₀) ≫ σ₀) τ ≫ F.act) :
    ∃ d : M → ℤ, ∀ χ : M,
      let L := F.associatedBundle (FDComod.character k χ)
      let D := lineDifference (R₀ := chartAlg C.hom U₀) (R₁ := chartAlg C.hom U₁)
        (R := chartAlg C.hom (U₀ ⊓ U₁)) (chartAlgRes C.hom inf_le_left)
        (chartAlgRes C.hom inf_le_right) (charFun _ τ (Multiplicative.ofAdd χ))
      (∃ (U : C.left.Opens) (s : Γ(L, U)), s ≠ 0) ∧
        (∀ (U : C.left.Opens) (s : Γ(L, U)), s ≠ 0 → L.sectionDegree C.hom s = d χ) ∧
        FiniteDimensional k (LinearMap.ker D) ∧
        FiniteDimensional k (chartAlg C.hom (U₀ ⊓ U₁) ⧸ LinearMap.range D) ∧
        (finrank k (chartAlg C.hom (U₀ ⊓ U₁) ⧸ LinearMap.range D) : ℤ) -
            finrank k (LinearMap.ker D) =
          (finrank k (Scheme.Modules.cohomologyModule C.hom
            (SheafOfModules.unit C.left.ringCatSheaf) 1) : ℤ) - 1 - d χ := by
  obtain ⟨⟨x, hx⟩⟩ := ‹Nonempty ↑(U₀ ⊓ U₁)›
  have : Nonempty U₀ := ⟨⟨x, hx.1⟩⟩
  have : Nonempty U₁ := ⟨⟨x, hx.2⟩⟩
  have := SmoothOfRelativeDimension.smooth (n := 1) C.hom
  have : CompactSpace C.left := QuasiCompact.compactSpace_of_compactSpace C.hom
  have : AlgebraicGeometry.IsNoetherian C.left := ⟨⟩
  choose e₀ e₁ he₀ he₁ ht using exists_characterFrames F σ₀ σ₁ hσ₀ hσ₁ τ hτ
  refine ⟨fun χ ↦ Scheme.Modules.sectionDegree _ C.hom (e₀ χ), fun χ ↦ ?_⟩
  intro L D
  obtain ⟨hk, hq, he⟩ :=
    finrank_lineDifference_frames C.hom L h₀ h₁ h₀₁ hcov (he₀ χ) (he₁ χ) (ht χ)
  refine ⟨⟨U₀, e₀ χ, isTrivializingSection_ne_zero (he₀ χ)⟩,
    fun U s hs ↦ sectionDegree_eq_of_frames C.hom hcov (he₀ χ) (he₁ χ) s hs, hk, hq, ?_⟩
  rw [he, ← finrank_cohomology_unit_one C.hom]

end AlgebraicGeometry.SplitTorus
