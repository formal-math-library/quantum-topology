import Canon.Lemmas.AlgebraicGeometry.PointwiseEquivariance.PointAction
import Canon.Lemmas.ClassicalLanglands.Coherent.Projective.Product
import Canon.Lemmas.MatrixFactorization.RegularValues

/-!
# Sections over a product are regular maps on the points of an affine factor

Let `Y` be an affine scheme over `ℂ` whose functions are determined by their values at points
`pt t`. For a quasi-coherent module `E` on `X`, the sections over `Y × V` of its inverse image are
then the regular maps from the points to the sections of `E` over the affine open set `V`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.hasValues_valueAtSection`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MatrixFactorization ComplementaryLemmas
open scoped TensorProduct

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {Y X : Over (Spec (CommRingCat.of ℂ))}

/-- The value of a function at a point. -/
def pointValue (y : 𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ Y) : Γ(Y.left, ⊤) →+* ℂ :=
  (y.left.appTop ≫ (ΓSpecIso (CommRingCat.of ℂ)).hom).hom

/-- The constant functions. -/
def constants (V : X.left.Opens) : ℂ →+* Γ(X.left, V) :=
  ((ΓSpecIso (CommRingCat.of ℂ)).inv ≫ X.hom.appLE ⊤ V le_top).hom

/-- Constants pull back to constants. -/
theorem appLE_constants (f : Y ⟶ X) {U : X.left.Opens} {V : Y.left.Opens} (h : V ≤ f.left ⁻¹ᵁ U)
    (c : ℂ) : f.left.appLE U V h (constants U c) = constants V c := by
  have e : X.hom.appLE ⊤ U le_top ≫ f.left.appLE U V h = Y.hom.appLE ⊤ V le_top := by
    rw [Scheme.Hom.appLE_comp_appLE]
    simp only [Over.w]
  exact ConcreteCategory.congr_hom e ((ΓSpecIso (CommRingCat.of ℂ)).inv c)

theorem pointValue_constants (y : 𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ Y) (c : ℂ) :
    pointValue y (constants ⊤ c) = c := by
  have e : Y.hom.appLE ⊤ ⊤ le_top ≫ y.left.appTop = 𝟙 _ := by
    have h : Y.hom.appTop ≫ y.left.appTop = 𝟙 _ := by
      rw [← Scheme.Hom.comp_appTop, Over.w]
      rfl
    exact (congrArg (· ≫ y.left.appTop) (Scheme.Hom.app_eq_appLE Y.hom).symm).trans h
  have e' : ((ΓSpecIso (CommRingCat.of ℂ)).inv ≫ Y.hom.appLE ⊤ ⊤ le_top) ≫ y.left.appTop ≫
      (ΓSpecIso (CommRingCat.of ℂ)).hom = 𝟙 _ := by
    rw [Category.assoc, reassoc_of% e, Iso.inv_hom_id]
  exact ConcreteCategory.congr_hom e' c

variable (E : X.left.Modules) {V : X.left.Opens}

/-- The product of a function on `Y` and a section of `E`. -/
def smulSection (Y : Over (Spec (CommRingCat.of ℂ))) (V : X.left.Opens) (h : Γ(Y.left, ⊤))
    (m : Γ(E, V)) : Γ((pullback (snd Y X).left).obj E, (snd Y X).left ⁻¹ᵁ V) :=
  (fst Y X).left.appLE ⊤ ((snd Y X).left ⁻¹ᵁ V) le_top h •
    pullbackSectionHom (snd Y X).left E le_rfl m

/-- The functions on `Y × V` come from those on `Y` and on `V`. -/
theorem closure_range_appLE_fst_snd [IsAffine Y.left] (hV : IsAffineOpen V) :
    IsAffineOpen ((snd Y X).left ⁻¹ᵁ V) ∧ Subring.closure
      (Set.range ((fst Y X).left.appLE ⊤ ((snd Y X).left ⁻¹ᵁ V) le_top) ∪
        Set.range ((snd Y X).left.appLE V ((snd Y X).left ⁻¹ᵁ V) le_rfl)) = ⊤ :=
  closure_range_appLE_union_range_appLE (isAffineOpen_top Y.left) hV (isPullback_fst_snd X)
    (T := (snd Y X).left ⁻¹ᵁ V) (by simp)

/-- The products of functions on an affine `Y` and sections of `E` over an affine open `V` generate
the sections over `Y × V`. -/
theorem closure_range_smulSection [IsAffine Y.left] [E.IsQuasicoherent] (hV : IsAffineOpen V) :
    AddSubgroup.closure (Set.range fun p : Γ(Y.left, ⊤) × Γ(E, V) => smulSection E Y V p.1 p.2) =
      ⊤ := by
  obtain ⟨hW, hgen⟩ := closure_range_appLE_fst_snd (Y := Y) hV
  let A := AddSubgroup.closure
    (Set.range fun p : Γ(Y.left, ⊤) × Γ(E, V) => smulSection E Y V p.1 p.2)
  have key : ∀ b : Γ((Y ⊗ X).left, (snd Y X).left ⁻¹ᵁ V), ∀ z ∈ A, b • z ∈ A := fun b => by
    have hb := hgen ▸ Subring.mem_top b
    induction hb using Subring.closure_induction with
    | mem b hb =>
      intro z hz
      induction hz using AddSubgroup.closure_induction with
      | mem z hz =>
        obtain ⟨⟨h, m⟩, rfl⟩ := hz
        refine AddSubgroup.subset_closure ?_
        rcases hb with ⟨g, rfl⟩ | ⟨a, rfl⟩
        · exact ⟨(g * h, m), (congrArg (· • _) (map_mul _ g h)).trans (mul_smul _ _ _)⟩
        · exact ⟨(h, a • m), (congrArg (_ • ·) (pullbackSection_smul E _ a m)).trans
            (smul_comm _ _ _)⟩
      | zero => rw [smul_zero]; exact A.zero_mem
      | add x y _ _ hx hy => rw [smul_add]; exact A.add_mem hx hy
      | neg x _ hx => rw [smul_neg]; exact A.neg_mem hx
    | zero => intro z _; rw [zero_smul]; exact A.zero_mem
    | one => intro z hz; rwa [one_smul]
    | add x y _ _ hx hy => intro z hz; rw [add_smul]; exact A.add_mem (hx z hz) (hy z hz)
    | neg x _ hx => intro z hz; rw [neg_smul]; exact A.neg_mem (hx z hz)
    | mul x y _ _ hx hy => intro z hz; rw [mul_smul]; exact hx _ (hy z hz)
  refine (AddSubgroup.eq_top_iff' _).2 fun z => ?_
  have hz := (isBaseChangeMap_pullbackSection (snd Y X).left E hV hW le_rfl).span_range ▸
    Submodule.mem_top (x := z)
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨m, rfl⟩ := hz
    refine AddSubgroup.subset_closure ⟨(1, m), ?_⟩
    exact (congrArg (· • _) (map_one _)).trans (one_smul _ _)
  | zero => exact A.zero_mem
  | add x y _ _ hx hy => exact A.add_mem hx hy
  | smul b z _ hz => exact key b z hz

theorem appLE_pointSection_fst (y : 𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ Y) (V : X.left.Opens)
    (h : Γ(Y.left, ⊤)) :
    (pointSection X y).left.appLE _ V (le_preimage_pointSection y V)
      ((fst Y X).left.appLE ⊤ ((snd Y X).left ⁻¹ᵁ V) le_top h) = constants V (pointValue y h) := by
  have e : (pointSection X y).left ≫ (fst Y X).left = X.hom ≫ y.left := by
    rw [← Over.comp_left, pointSection_fst]
    rfl
  have e₁ : (fst Y X).left.appLE ⊤ ((snd Y X).left ⁻¹ᵁ V) le_top ≫
      (pointSection X y).left.appLE _ V (le_preimage_pointSection y V) =
        y.left.appTop ≫ X.hom.appLE ⊤ V le_top := by
    rw [Scheme.Hom.appLE_comp_appLE]
    simp only [e]
    exact Scheme.Hom.comp_appLE _ _ _ _ _
  have e₂ : y.left.appTop ≫ X.hom.appLE ⊤ V le_top = (y.left.appTop ≫
      (ΓSpecIso (CommRingCat.of ℂ)).hom) ≫ (ΓSpecIso (CommRingCat.of ℂ)).inv ≫
        X.hom.appLE ⊤ V le_top := by
    rw [Category.assoc, Iso.hom_inv_id_assoc]
  exact ConcreteCategory.congr_hom (e₁.trans e₂) h

theorem valueAtSection_smulSection (y : 𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ Y) (h : Γ(Y.left, ⊤))
    (m : Γ(E, V)) :
    valueAtSection E (pointSection_left_snd X y) (le_preimage_pointSection y V)
      (smulSection E Y V h m) = constants V (pointValue y h) • m := by
  rw [smulSection, valueAtSection_smul, appLE_pointSection_fst,
    valueAtSection_pullbackSection _ _ _ _ le_rfl, res_self]

theorem smulSection_smul [Module ℂ Γ(E, V)]
    (hc : ∀ (c : ℂ) (m : Γ(E, V)), c • m = constants V c • m) (c : ℂ) (h : Γ(Y.left, ⊤))
    (m : Γ(E, V)) : smulSection E Y V h (c • m) = smulSection E Y V (constants ⊤ c * h) m := by
  rw [hc, smulSection, smulSection, pullbackSection_smul, map_mul, appLE_constants, appLE_constants,
    mul_comm, mul_smul]

theorem smulSection_add (h h' : Γ(Y.left, ⊤)) (m : Γ(E, V)) :
    smulSection E Y V (h + h') m = smulSection E Y V h m + smulSection E Y V h' m :=
  (congrArg (· • _) (map_add _ h h')).trans (add_smul _ _ _)

theorem smulSection_add_right (h : Γ(Y.left, ⊤)) (m m' : Γ(E, V)) :
    smulSection E Y V h (m + m') = smulSection E Y V h m + smulSection E Y V h m' :=
  (congrArg (_ • ·) (map_add _ m m')).trans (smul_add _ _ _)

variable {T : Type} {pt : T → (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ Y)}
  {R : Subalgebra ℂ (T → ℂ)} (e : Γ(Y.left, ⊤) ≃+* R) (he : ∀ h t, (e h).1 t = pointValue (pt t) h)
  [Module ℂ Γ(E, V)] (hc : ∀ (c : ℂ) (m : Γ(E, V)), c • m = constants V c • m)

include he in
theorem constants_mul_symm (c : ℂ) (a : R) : constants ⊤ c * e.symm a = e.symm (c • a) := by
  refine e.injective (Subtype.ext (funext fun t => ?_))
  rw [map_mul, e.apply_symm_apply, e.apply_symm_apply]
  change (e _).1 t * a.1 t = c * a.1 t
  rw [he, pointValue_constants]

variable (V) in
/-- The products of functions on the points of `Y` and sections of `E`. -/
def smulSectionHom : R →+ Γ(E, V) →+ Γ((pullback (snd Y X).left).obj E, (snd Y X).left ⁻¹ᵁ V) :=
  AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (smulSection E Y V (e.symm a))
    (smulSection_add_right E _)) fun a a' => AddMonoidHom.ext fun m =>
      (congrArg (smulSection E Y V · m) (map_add e.symm a a')).trans (smulSection_add E _ _ m)

include he hc in
/-- The sections over `Y × V` are the regular maps on the points of `Y` to the sections over `V`. -/
theorem hasValues_valueAtSection [IsAffine Y.left] [E.IsQuasicoherent] (hV : IsAffineOpen V) :
    HasValues (smulSectionHom E V e) fun t =>
      valueAtSection E (pointSection_left_snd X (pt t)) (le_preimage_pointSection (pt t) V) where
  smul c a m := (congrArg (smulSection E Y V · m) (constants_mul_symm e he c a)).symm.trans
    (smulSection_smul E hc c _ m).symm
  ev_apply t a m := by
    refine (valueAtSection_smulSection E (pt t) _ m).trans ?_
    rw [← hc, ← he, e.apply_symm_apply]
  closure := by
    rw [← closure_range_smulSection E hV]
    refine congrArg _ (Set.ext fun z => ⟨?_, ?_⟩)
    · rintro ⟨p, rfl⟩
      exact ⟨(e.symm p.1, p.2), rfl⟩
    · rintro ⟨p, rfl⟩
      exact ⟨(e p.1, p.2), congrArg (smulSection E Y V · p.2) (e.symm_apply_apply p.1)⟩

end AlgebraicGeometry.Scheme.Modules
