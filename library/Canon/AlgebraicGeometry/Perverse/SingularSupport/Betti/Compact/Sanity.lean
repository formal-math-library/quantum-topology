import Canon.AlgebraicGeometry.Perverse.SingularSupport.Betti.Compact
import Canon.AlgebraicGeometry.Perverse.SingularSupport.SheafFamily.Sanity
import Canon.AlgebraicTopology.Quasicategory.Coalgebra
import Canon.Lemmas.ComplementaryLemmas.CotangentVector.Along
import Canon.Lemmas.ComplementaryLemmas.SheafFamily.Presentation
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.Data.DFinsupp.BigOperators
import Mathlib.Data.Fintype.EquivFin

noncomputable section

universe w v u

open ComplementaryLemmas CategoryTheory Limits DirectSum AlgebraicGeometry MicrolocalSheafTheory

namespace SingularSupportBettiCompactSanity

/-- Bijectivity of `⨁ᵢ Aᵢ → M` is transported along compatible additive equivalences. -/
theorem bijective_toAddMonoid_of_addEquiv {ι : Type*} [DecidableEq ι] {A B : ι → Type*}
    [∀ i, AddCommMonoid (A i)] [∀ i, AddCommMonoid (B i)] {M N : Type*} [AddCommMonoid M]
    [AddCommMonoid N] (α : ∀ i, A i ≃+ B i) (β : M ≃+ N) (φ : ∀ i, A i →+ M)
    (ψ : ∀ i, B i →+ N) (h : ∀ i a, β (φ i a) = ψ i (α i a))
    (hψ : Function.Bijective (toAddMonoid ψ)) : Function.Bijective (toAddMonoid φ) := by
  have key : (toAddMonoid ψ).comp (DFinsupp.mapRange.addEquiv α).toAddMonoidHom =
      β.toAddMonoidHom.comp (toAddMonoid φ) := by
    refine DirectSum.addHom_ext fun i a => ?_
    have e : (DFinsupp.mapRange.addEquiv α) (DirectSum.of A i a) = DirectSum.of B i (α i a) :=
      DFinsupp.mapRange_single (hf := fun i => (α i).map_zero)
    simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, e, toAddMonoid_of, h]
  have hc : ⇑(toAddMonoid φ) = β.symm ∘ toAddMonoid ψ ∘ DFinsupp.mapRange.addEquiv α := by
    funext x
    have := DFunLike.congr_fun key x
    simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom] at this
    show _ = β.symm ((toAddMonoid ψ) ((DFinsupp.mapRange.addEquiv α) x))
    rw [this, AddEquiv.symm_apply_apply]
  rw [hc]
  exact β.symm.bijective.comp (hψ.comp (DFinsupp.mapRange.addEquiv α).bijective)

/-- Degenerate case: a zero object is compact (both `⨁ᵢ (0 ⟶ Yᵢ)` and `(0 ⟶ ∐ Y)` are zero).
Catches a comparison map that is not the canonical one, or a notion that no object satisfies.
Catalogue: rt-con-compact-generators-shv-explicit-description-algebraic-stacks. -/
theorem isHomCoproductCompact_of_isZero {C : Type u} [Category.{v} C] [Preadditive C] {X : C}
    (hX : IsZero X) : IsHomCoproductCompact X := by
  intro ι _ Y _
  exact ⟨fun a b _ => DFinsupp.ext fun i => hX.eq_of_src _ _, fun y => ⟨0, hX.eq_of_src _ _⟩⟩

/-- The constant family `ℕ → ℚ-mod` with value `ℚ`. -/
abbrev ratFamily : ℕ → ModuleCat.{0} ℚ := fun _ => ModuleCat.of ℚ ℚ

/-- Non-instance: in `ℚ`-modules `∐_{n : ℕ} ℚ` is not compact, since `𝟙` does not factor through
a finite subsum (the map `⨁ₙ (∐ ℚ ⟶ ℚ) → (∐ ℚ ⟶ ∐ ℚ)` is injective, not surjective). Catches
compactness asking only injectivity, or a notion every object satisfies.
Catalogue: rt-con-compact-generators-shv-explicit-description-algebraic-stacks. -/
theorem not_isHomCoproductCompact_sigma_ratFamily : ¬ IsHomCoproductCompact (∐ ratFamily) := by
  classical
  intro h
  obtain ⟨x, hx⟩ := (h ℕ ratFamily).2 (𝟙 _)
  obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset x.support
  let p : ∐ ratFamily ⟶ ratFamily j := Sigma.desc fun i => if i = j then 𝟙 _ else 0
  have h1 : (toAddMonoid fun i => Preadditive.rightComp (∐ ratFamily) (Sigma.ι ratFamily i) :
      (⨁ i, (∐ ratFamily ⟶ ratFamily i)) →+ _) x =
      ∑ i ∈ x.support, x i ≫ Sigma.ι ratFamily i := by
    show DFinsupp.sumAddHom _ x = _
    rw [DFinsupp.sumAddHom_apply]
    rfl
  have hx' := hx
  rw [h1] at hx'
  have hsum : Sigma.ι ratFamily j ≫ (∑ i ∈ x.support, x i ≫ Sigma.ι ratFamily i) ≫ p = 0 := by
    rw [Preadditive.sum_comp, Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hij : i ≠ j := fun e => hj (e ▸ hi)
    simp only [Category.assoc, colimit.ι_desc, Cofan.mk_pt, Cofan.mk_ι_app, hij, ↓reduceIte,
      comp_zero, p]
  have hid : Sigma.ι ratFamily j ≫ 𝟙 (∐ ratFamily) ≫ p = 𝟙 (ratFamily j) := by
    simp only [Category.id_comp, colimit.ι_desc, Cofan.mk_pt, Cofan.mk_ι_app, ↓reduceIte, p]
  rw [← hx', hsum] at hid
  have := congrArg (fun g : ratFamily j ⟶ ratFamily j => g.hom (1 : ℚ)) hid
  simp only [ModuleCat.hom_zero, LinearMap.zero_apply, ModuleCat.hom_id, LinearMap.id_coe, id_eq,
    zero_ne_one] at this

/-- `Hom(ℚ, M) ≃+ M`, evaluation at `1`. -/
def evalOne (M : ModuleCat.{0} ℚ) : (ModuleCat.of ℚ ℚ ⟶ M) ≃+ M where
  toFun f := f.hom 1
  invFun m := ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ M m)
  left_inv f := ModuleCat.hom_ext (LinearMap.ext_ring (by
    simp only [ModuleCat.of_coe, ConcreteCategory.hom_ofHom, LinearMap.toSpanSingleton_apply,
      one_smul]))
  right_inv m := by
    simp only [ConcreteCategory.hom_ofHom, LinearMap.toSpanSingleton_apply, one_smul]
  map_add' _ _ := rfl

/-- `ℚ` is compact in `ℚ`-modules (`Hom(ℚ, -)` is the forgetful functor and `∐ = ⨁`).
Catches a notion that no nonzero object satisfies, such as the contravariant reading
(`Hom(∐ ℚ, ℚ) = ∏ ℚ ≠ ⨁ ℚ`).
Catalogue: rt-con-compact-generators-shv-explicit-description-algebraic-stacks. -/
theorem isHomCoproductCompact_rat : IsHomCoproductCompact (ModuleCat.of ℚ ℚ) := by
  intro ι _ Y _
  have hψ : toAddMonoid (fun i => DirectSum.of (fun i => Y i) i) =
      AddMonoidHom.id (⨁ i, Y i) := DirectSum.addHom_ext fun _ _ => by
        simp only [toAddMonoid_of, AddMonoidHom.id_apply]
  refine bijective_toAddMonoid_of_addEquiv (fun i => evalOne (Y i))
    ((evalOne (∐ Y)).trans (ModuleCat.coprodIsoDirectSum Y).toLinearEquiv.toAddEquiv) _
    (fun i => DirectSum.of (fun i => Y i) i) (fun i g => ?_)
    (by rw [hψ]; exact Function.bijective_id)
  simp only [evalOne, Preadditive.rightComp]
  exact congrArg (fun h => h.hom (g.hom 1)) (ModuleCat.ι_coprodIsoDirectSum_hom Y i)

/-- The `j`-th component of `∑ᵢ xᵢ ≫ ιᵢ` is `xⱼ` (compose with the projection `Sigma.π`). -/
theorem toAddMonoid_rightComp_comp_sigmaπ {C : Type u} [Category.{v} C] [Preadditive C] {X : C}
    {ι : Type v} [DecidableEq ι] (Y : ι → C) [HasCoproduct Y] (x : ⨁ i, (X ⟶ Y i)) (j : ι) :
    (toAddMonoid fun i => Preadditive.rightComp X (Sigma.ι Y i) :
      (⨁ i, (X ⟶ Y i)) →+ _) x ≫ Sigma.π Y j = x j := by
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero, zero_comp, DirectSum.zero_apply]
  | of i a =>
    rw [toAddMonoid_of]
    show (a ≫ Sigma.ι Y i) ≫ Sigma.π Y j = _
    by_cases h : i = j
    · subst h
      rw [Category.assoc, Sigma.ι_π_eq_id, Category.comp_id, DirectSum.of_eq_same]
    · rw [Category.assoc, Sigma.ι_π_of_ne Y h, comp_zero, DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)]
  | add a b ha hb => rw [map_add, Preadditive.add_comp, ha, hb, DirectSum.add_apply]

/-- Characterisation (agreement): in a preadditive category `IsHomCoproductCompact` is the ht
component's `CategoryTheory.IsCoproductCompact` (every map to a coproduct is a finite sum of maps
through the summands): surjectivity is the same statement, and injectivity is automatic, as the
projections `∐ Y → Yⱼ` recover each component. Catches a third, inequivalent copy of compactness.
Catalogue: rt-con-compact-generators-shv-explicit-description-algebraic-stacks. -/
theorem isHomCoproductCompact_iff_isCoproductCompact {C : Type u} [Category.{v} C]
    [Preadditive C] (X : C) :
    IsHomCoproductCompact X ↔ CategoryTheory.IsCoproductCompact.{v} X := by
  classical
  constructor
  · intro h J f _ φ
    obtain ⟨x, hx⟩ := (h J f).2 φ
    refine ⟨x.support, fun j => x j, ?_⟩
    rw [← hx]
    show DFinsupp.sumAddHom _ x = _
    rw [DFinsupp.sumAddHom_apply]
    rfl
  · intro h ι _ Y _
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => DFinsupp.ext fun j => ?_, fun φ => ?_⟩
    · rw [← toAddMonoid_rightComp_comp_sigmaπ Y x j, hx, zero_comp]
      rfl
    · obtain ⟨T, g, hg⟩ := h ι Y φ
      refine ⟨∑ j ∈ T, DirectSum.of (fun i => X ⟶ Y i) j (g j), ?_⟩
      rw [map_sum, hg]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [toAddMonoid_of]
      rfl

/-- A map from a compact object to a coproduct is a finite sum of maps to the summands. -/
theorem exists_eq_sum_of_isHomCoproductCompact {C : Type*} [Category.{max u v} C] [Preadditive C]
    {F : C} (hF : IsHomCoproductCompact F) {J : Type u} {Y : J → C} {c : Cofan Y}
    (hc : IsColimit c) (φ : F ⟶ c.pt) :
    ∃ (T : Finset J) (g : ∀ j, F ⟶ Y j), φ = ∑ j ∈ T, g j ≫ c.inj j := by
  classical
  let Y' : ULift.{v} J → C := fun j => Y j.down
  have hc' : IsColimit (Cofan.mk c.pt fun j : ULift.{v} J => c.inj j.down : Cofan Y') :=
    Cofan.IsColimit.mk _ (fun s => Cofan.IsColimit.desc hc fun j => s.inj ⟨j⟩)
      (fun s j => Cofan.IsColimit.fac hc _ j.down)
      fun s m h => Cofan.IsColimit.hom_ext hc _ _ fun j => by
        rw [Cofan.IsColimit.fac]; exact h ⟨j⟩
  have : HasCoproduct Y' := ⟨⟨⟨_, hc'⟩⟩⟩
  let e : ∐ Y' ≅ c.pt := (coproductIsCoproduct Y').coconePointUniqueUpToIso hc'
  obtain ⟨T, g, h⟩ := (isHomCoproductCompact_iff_isCoproductCompact F).1 hF _ Y' (φ ≫ e.inv)
  refine ⟨T.map Equiv.ulift.toEmbedding, fun j => g ⟨j⟩, ?_⟩
  rw [← Category.comp_id φ, ← e.inv_hom_id, ← Category.assoc, h, Preadditive.sum_comp,
    Finset.sum_map]
  exact Finset.sum_congr rfl fun j _ => (Category.assoc _ _ _).trans (congrArg (g j ≫ ·)
    ((coproductIsCoproduct Y').comp_coconePointUniqueUpToIso_hom hc' ⟨j⟩))

section Stack

variable {k : Type u} [Field k] {P : MicrolocalSheafTheory.{w, v, u} k} [SheafFamily P]
  {𝒳 : ArtinStack (Spec (.of k))}

open SheavesOnStack

/-- `Shv(Y)` has small coproducts.
Catalogue: rt-con-compact-generators-shv-explicit-description-algebraic-stacks. -/
theorem hasCoproducts_sheavesOnStack : HasCoproducts.{u} (P.SheavesOnStack 𝒳) :=
  inferInstance

/-- The `!`-pullback to an affine chart is exact.
Catalogue: rt-con-compact-generators-shv-explicit-description-algebraic-stacks. -/
theorem exists_isTriangulated_upperShriek {S : Over (Spec (.of k))} [IsAffine S.left]
    (f : S ⟶ ArtinStack.atlas 𝒳) :
    ∃ _ : (upperShriek (P := P) f).CommShift ℤ, (upperShriek (P := P) f).IsTriangulated :=
  ComplementaryLemmas.exists_isTriangulated_upperShriek P f

/-- The `!`-pullback to an affine chart is continuous.
Catalogue: rt-con-compact-generators-shv-explicit-description-algebraic-stacks. -/
theorem preservesCoproducts_upperShriek {S : Over (Spec (.of k))} [IsAffine S.left]
    (f : S ⟶ ArtinStack.atlas 𝒳) (J : Type u) :
    PreservesColimitsOfShape (Discrete J) (upperShriek (P := P) f) :=
  ComplementaryLemmas.preservesCoproducts_upperShriek P f J

/-- A sheaf on a stack is zero exactly if its pullbacks to all affine charts are.
Catalogue: rt-con-compact-generators-shv-explicit-description-algebraic-stacks. -/
theorem isZero_iff_forall_isZero_upperShriek {F : P.SheavesOnStack 𝒳} :
    IsZero F ↔ ∀ (S : Over (Spec (.of k))) [IsAffine S.left] (f : S ⟶ ArtinStack.atlas 𝒳),
      IsZero ((upperShriek f).obj F) := by
  refine ⟨fun h S _ f => ?_, isZero_of_forall_isZero_upperShriek⟩
  obtain ⟨_, _⟩ := exists_isTriangulated_upperShriek (P := P) f
  exact (upperShriek f).map_isZero h

/-- A sheaf on a stack is zero if it is zero on a covering by smooth affine charts `S → U → [U/R]`:
every point of the atlas `U` is isomorphic to one in the image of some `S`.
Catalogue: rt-con-compact-generators-shv-explicit-description-algebraic-stacks. -/
theorem isZero_of_isZero_on_covering {F : P.SheavesOnStack 𝒳}
    (h : ∀ u : 𝒳.obj, ∃ (r : 𝒳.arr) (S : Over (Spec (.of k))) (_ : IsAffine S.left)
      (f : S ⟶ ArtinStack.atlas 𝒳), Smooth f.left ∧ 𝒳.src r = u ∧
        𝒳.tgt r ∈ Set.range f.left ∧ IsZero ((upperShriek f).obj F)) : IsZero F :=
  isZero_of_smooth_cover h

/-- The sheaves on a stack do not depend on the presentation: two presentations of the same stack
have equivalent categories of sheaves.
Catalogue: rt-con-compact-generators-shv-explicit-description-algebraic-stacks. -/
theorem nonempty_equivalence_of_moritaEquiv {𝒴 : ArtinStack (Spec (.of k))} (h : 𝒳.MoritaEquiv 𝒴) :
    Nonempty (P.SheavesOnStack 𝒳 ≌ P.SheavesOnStack 𝒴) := by
  obtain ⟨_, f, g, hf, hg⟩ := h
  have := isEquivalence_pullback_of_isWeakEquivalence P hf
  have := isEquivalence_pullback_of_isWeakEquivalence P hg
  exact ⟨(SheavesOnStack.pullback f).asEquivalence.trans
    (SheavesOnStack.pullback g).asEquivalence.symm⟩

/-- Zero objects are constructible.
Catalogue: rt-def-accessible-singular-support-category-quasi-compact-stack. -/
theorem constructible_of_isZero {F : P.SheavesOnStack 𝒳} (hF : IsZero F) : constructible F :=
  fun S _ f _ => isHomCoproductCompact_of_isZero (isZero_iff_forall_isZero_upperShriek.1 hF S f)

section SingSupp

variable (N : ArtinStack.ConicalSubset 𝒳)

/-- `Shv_N(Y)` is closed under isomorphisms. -/
instance : (withSingSupp (P := P) N).IsClosedUnderIsomorphisms where
  of_iso e h S _ f hf :=
    (P.singSupp_eq_of_iso ((upperShriek f).mapIso e)).symm.subset.trans (h S f hf)

/-- `Shv_N(Y)` is stable under the shifts.
Catalogue: rt-def-accessible-singular-support-category-quasi-compact-stack. -/
instance withSingSupp_isStableUnderShift : (withSingSupp (P := P) N).IsStableUnderShift ℤ where
  isStableUnderShiftBy n := ⟨fun F hF S _ f hf => by
    obtain ⟨_, _⟩ := exists_isTriangulated_upperShriek (P := P) f
    have h := P.singSupp_eq_of_iso (((upperShriek (P := P) f).commShiftIso n).app F)
    exact (h.trans (P.singSupp_shift _ n)).subset.trans (hF S f hf)⟩

/-- `Shv_N(Y)` is closed under extensions.
Catalogue: rt-def-accessible-singular-support-category-quasi-compact-stack. -/
instance withSingSupp_isTriangulatedClosed₂ : (withSingSupp (P := P) N).IsTriangulatedClosed₂ where
  ext₂' T hT h₁ h₃ := (withSingSupp (P := P) N).le_isoClosure _ fun S _ f hf => by
    obtain ⟨_, _⟩ := exists_isTriangulated_upperShriek (P := P) f
    exact (P.singSupp_subset_union_of_distinguished _
      ((upperShriek f).map_distinguished T hT)).trans (Set.union_subset (h₁ S f hf) (h₃ S f hf))

/-- Zero objects lie in `Shv_N(Y)`. -/
theorem withSingSupp_of_isZero {F : P.SheavesOnStack 𝒳} (hF : IsZero F) : withSingSupp N F :=
  fun S _ f _ => by
    rw [P.singSupp_eq_empty (isZero_iff_forall_isZero_upperShriek.1 hF S f)]
    exact Set.empty_subset _

open ZeroObject in
/-- `Shv_N(Y)` is a triangulated subcategory of `Shv(Y)`.
Catalogue: rt-def-accessible-singular-support-category-quasi-compact-stack. -/
instance withSingSupp_isTriangulated : (withSingSupp (P := P) N).IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, withSingSupp_of_isZero N (isZero_zero _)⟩

variable (hY : 𝒳.IsQuasiCompact)

/-- `Shv_N(Y)^access` lies in `Shv_N(Y)`.
Catalogue: rt-def-accessible-singular-support-category-quasi-compact-stack. -/
theorem accessible_le_withSingSupp : accessible (P := P) hY N ≤ withSingSupp N :=
  inf_le_left

/-- `Shv_N(Y)^access` contains `Shv_N(Y)^constr`.
Catalogue: rt-def-accessible-singular-support-category-quasi-compact-stack. -/
theorem constructible_inf_le_accessible :
    constructible (P := P) ⊓ withSingSupp N ≤ accessible hY N :=
  le_inf inf_le_right (le_sInf fun _ hQ => hQ.1)

/-- Membership in an infimum of object properties. -/
theorem prop_sInf_iff {C : Type*} [Category C] (Qs : Set (ObjectProperty C)) (X : C) :
    sInf Qs X ↔ ∀ Q ∈ Qs, Q X :=
  ⟨fun h _ hQ => sInf_le hQ X h,
    fun h => (le_sInf fun Q hQ Z (hZ : Z = X) => hZ ▸ h Q hQ : (· = X) ≤ sInf Qs) X rfl⟩

/-- `Shv_N(Y)^access` is the smallest localizing subcategory that contains `Shv_N(Y)^constr`.
Catalogue: rt-def-accessible-singular-support-category-quasi-compact-stack. -/
theorem accessible_le_iff (Q : ObjectProperty (P.SheavesOnStack 𝒳)) [Q.IsClosedUnderIsomorphisms]
    [Q.IsTriangulated] [∀ J : Type u, Q.IsClosedUnderColimitsOfShape (Discrete J)] :
    accessible hY N ≤ Q ↔ constructible ⊓ withSingSupp N ≤ Q :=
  ⟨(constructible_inf_le_accessible N hY).trans, fun h F hF =>
    (prop_sInf_iff _ F).1 hF.2 Q ⟨h, inferInstance, inferInstance, fun _ => inferInstance⟩⟩

/-- `Shv_N(Y)^access` is closed under the coproducts that lie in `Shv_N(Y)`.
Catalogue: rt-def-accessible-singular-support-category-quasi-compact-stack. -/
theorem accessible_sigma {ι : Type u} (F : ι → P.SheavesOnStack 𝒳)
    (hF : ∀ i, accessible hY N (F i)) (hN : withSingSupp N (∐ F)) : accessible hY N (∐ F) :=
  ⟨hN, (prop_sInf_iff _ _).2 fun Q hQ =>
    have := hQ.2.2.2 ι
    ObjectProperty.prop_colimit Q _ fun j => (prop_sInf_iff _ _).1 (hF j.as).2 Q hQ⟩

/-- `Shv_N(Y)^access` is closed under isomorphisms. -/
instance : (accessible (P := P) hY N).IsClosedUnderIsomorphisms where
  of_iso e h := ⟨(withSingSupp N).prop_of_iso e h.1, (prop_sInf_iff _ _).2 fun Q hQ =>
    have := hQ.2.1
    Q.prop_of_iso e ((prop_sInf_iff _ _).1 h.2 Q hQ)⟩

open ZeroObject in
/-- `Shv_N(Y)^access` is a triangulated subcategory of `Shv(Y)`.
Catalogue: rt-def-accessible-singular-support-category-quasi-compact-stack. -/
instance accessible_isTriangulated : (accessible (P := P) hY N).IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, constructible_inf_le_accessible N hY _
    ⟨constructible_of_isZero (isZero_zero _), withSingSupp_of_isZero N (isZero_zero _)⟩⟩
  isStableUnderShiftBy n := ⟨fun F hF =>
    ⟨(withSingSupp N).le_shift n F hF.1, (prop_sInf_iff _ _).2 fun Q hQ =>
      have := hQ.2.2.1
      Q.le_shift n F ((prop_sInf_iff _ _).1 hF.2 Q hQ)⟩⟩
  ext₂' T hT h₁ h₃ := (accessible hY N).le_isoClosure _
    ⟨(withSingSupp N).ext_of_isTriangulatedClosed₂ T hT h₁.1 h₃.1, (prop_sInf_iff _ _).2 fun Q hQ =>
      have := hQ.2.1
      have := hQ.2.2.1
      Q.ext_of_isTriangulatedClosed₂ T hT ((prop_sInf_iff _ _).1 h₁.2 Q hQ)
        ((prop_sInf_iff _ _).1 h₃.2 Q hQ)⟩

end SingSupp

/-- The compact generators are closed under isomorphisms.
Catalogue: rt-con-compact-generators-shv-explicit-description-algebraic-stacks. -/
theorem compactGenerators_of_iso {G G' : P.SheavesOnStack 𝒳} (e : G ≅ G')
    (hG : compactGenerators G) : compactGenerators G' := by
  obtain ⟨S, _, f, F, hf, hF, ⟨h⟩⟩ := hG
  exact ⟨S, _, f, F, hf, hF, ⟨h.ofIsoObj e.symm⟩⟩

/-- The compact generators generate: if the categories `Shv(S)` are generated by their compact
objects, and the pullbacks `f^!` have left adjoints `f_!`, then a sheaf on `Y` that receives no
nonzero map from an object `f_!(F_S)` is zero.
Catalogue: rt-con-compact-generators-shv-explicit-description-algebraic-stacks. -/
theorem isZero_of_forall_compactGenerators
    (hgen : ∀ (S : Over (Spec (.of k))) [IsAffine S.left] (X : P.Shv S),
      (∀ K, IsHomCoproductCompact K → ∀ f : K ⟶ X, f = 0) → IsZero X)
    (hadj : ∀ (S : Over (Spec (.of k))) [IsAffine S.left] (f : S ⟶ ArtinStack.atlas 𝒳),
      (upperShriek (P := P) f).IsRightAdjoint)
    {F : P.SheavesOnStack 𝒳} (h : ∀ G, compactGenerators G → ∀ g : G ⟶ F, g = 0) : IsZero F :=
  isZero_of_forall_smooth fun S _ f hf => hgen S _ fun K hK g => by
    have := hadj S f
    let a := Adjunction.ofIsRightAdjoint (upperShriek (P := P) f)
    obtain ⟨_, _⟩ := exists_isTriangulated_upperShriek (P := P) f
    refine ((a.homEquiv K F).apply_symm_apply g).symm.trans ?_
    rw [h _ ⟨S, _, f, K, hf, hK, ⟨⟨a.homEquiv K _, fun g φ => a.homEquiv_naturality_right φ g⟩⟩⟩
      ((a.homEquiv K F).symm g), a.homEquiv_unit, Functor.map_zero, comp_zero]

/-- A scheme `X` over `S` as the trivial groupoid `X ⇉ X`. -/
def ofScheme {S X : Scheme.{u}} (p : X ⟶ S) : ArtinStack S where
  obj := X
  arr := X
  toBase := p
  src := 𝟙 X
  tgt := 𝟙 X
  unit := 𝟙 X
  inv := 𝟙 X
  comp := pullback.fst (𝟙 X) (𝟙 X)
  src_toBase := rfl
  unit_src := Category.id_comp _
  unit_tgt := Category.id_comp _
  inv_src := Category.id_comp _
  inv_tgt := Category.id_comp _
  comp_src := pullback.condition
  comp_tgt := rfl
  unit_comp := (pullback.lift_fst _ _ _).trans (Category.id_comp _)
  comp_unit := pullback.lift_fst _ _ _
  inv_comp := (pullback.lift_fst _ _ _).trans (Category.id_comp _).symm
  comp_inv := (pullback.lift_fst _ _ _).trans (Category.id_comp _).symm
  assoc := (pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm
  smooth_src := inferInstance
  smooth_tgt := inferInstance

/-- Every affine chart of an affine scheme `T`, as a stack, maps uniquely to `T`. -/
def isTerminalChart (T : Over (Spec (.of k))) [hT : IsAffine T.left] :
    IsTerminal (⟨⟨T, hT⟩, 𝟙 _⟩ : AffineChart (ofScheme T.hom)) :=
  IsTerminal.ofUniqueHom (fun S => ⟨ObjectProperty.homMk S.map, S.map.left, Category.comp_id _,
    Category.comp_id _⟩) fun S f => by
      have h : f.arrow = S.map.left := (Category.comp_id _).symm.trans f.source
      have h' : f.base.hom.left = S.map.left := (Category.comp_id _).symm.trans
        (f.target.symm.trans ((Category.comp_id _).trans h))
      exact AffineChart.Hom.ext (ObjectProperty.hom_ext _ (Over.OverMorphism.ext h')) h

/-- **An affine scheme as a stack.** For an affine scheme `T`, regarded as a stack, `Shv` is the
category `Shv(T)` of the sheaf theory.
Catalogue: rt-con-compact-generators-shv-explicit-description-algebraic-stacks. -/
theorem isEquivalence_upperShriek_id (T : Over (Spec (.of k))) [IsAffine T.left] :
    (upperShriek (P := P) (𝒳 := ofScheme T.hom) (𝟙 T)).IsEquivalence :=
  isEquivalence_upperShriek P (𝒳 := ofScheme T.hom) (𝟙 T) (isTerminalChart T)

/-- On an affine scheme `T` as a stack, a constructible sheaf is a compact object of `Shv(T)`.
Catalogue: rt-def-accessible-singular-support-category-quasi-compact-stack. -/
theorem isHomCoproductCompact_of_constructible (T : Over (Spec (.of k))) [IsAffine T.left]
    {F : P.SheavesOnStack (ofScheme T.hom)} (hF : constructible F) :
    IsHomCoproductCompact ((upperShriek (𝒳 := ofScheme T.hom) (𝟙 T)).obj F) :=
  hF T _ (inferInstanceAs (Smooth (𝟙 T.left)))

/-- On an affine scheme `T` as a stack, a sheaf in `Shv_N(T)` has singular support in `N`.
Catalogue: rt-def-accessible-singular-support-category-quasi-compact-stack. -/
theorem singSupp_subset_of_withSingSupp (T : Over (Spec (.of k))) [IsAffine T.left]
    (N : ArtinStack.ConicalSubset (ofScheme T.hom)) {F : P.SheavesOnStack (ofScheme T.hom)}
    (hF : withSingSupp N F) :
    P.singSupp ((upperShriek (𝒳 := ofScheme T.hom) (𝟙 T)).obj F) ⊆ N.1 := fun _ hv => by
  obtain ⟨ξ, hξ, rfl⟩ := hF T (𝟙 T) (inferInstanceAs (Smooth (𝟙 T.left))) hv
  exact Set.mem_of_eq_of_mem (CotangentVectorAlong.pullback_id ξ) hξ

/-- On an affine scheme `T` as a stack, the objects `f_!(F_S)` include the compact objects of
`Shv(T)`.
Catalogue: rt-con-compact-generators-shv-explicit-description-algebraic-stacks. -/
theorem compactGenerators_of_isHomCoproductCompact (T : Over (Spec (.of k))) [IsAffine T.left]
    {G : P.SheavesOnStack (ofScheme T.hom)}
    (hG : IsHomCoproductCompact ((upperShriek (𝒳 := ofScheme T.hom) (𝟙 T)).obj G)) :
    compactGenerators G := by
  have := isEquivalence_upperShriek_id (P := P) T
  let f : T ⟶ ArtinStack.atlas (ofScheme T.hom) := 𝟙 T
  have h : (upperShriek (P := P) f).FullyFaithful := .ofFullyFaithful _
  exact ⟨T, _, f, _, inferInstanceAs (Smooth (𝟙 T.left)), hG,
    ⟨⟨h.homEquiv, fun g φ => (upperShriek f).map_comp φ g⟩⟩⟩

end Stack

section Compact

variable {k : Type u} [Field k] {P : MicrolocalSheafTheory.{w, max u v, u} k} [SheafFamily P]
  {𝒳 : ArtinStack (Spec (.of k))}

open SheavesOnStack

/-- The objects `f_!(F_S)` are compact.
Catalogue: rt-con-compact-generators-shv-explicit-description-algebraic-stacks. -/
theorem isCoproductCompact_of_compactGenerators {G : P.SheavesOnStack 𝒳}
    (hG : compactGenerators G) : IsCoproductCompact.{u} G := by
  obtain ⟨S, _, f, F, -, hF, ⟨h⟩⟩ := hG
  intro J Y _ φ
  obtain ⟨_, _⟩ := exists_isTriangulated_upperShriek (P := P) f
  have := preservesCoproducts_upperShriek (P := P) f J
  let e (Z : P.SheavesOnStack 𝒳) : (G ⟶ Z) ≃ (F ⟶ (upperShriek f).obj Z) := h.homEquiv
  have he {Z : P.SheavesOnStack 𝒳} (ψ : G ⟶ Z) : e Z ψ = e G (𝟙 G) ≫ (upperShriek f).map ψ :=
    h.homEquiv_eq ψ
  obtain ⟨T, g, hg⟩ := exists_eq_sum_of_isHomCoproductCompact.{v} hF
    (isColimitOfHasCoproductOfPreservesColimit (upperShriek (P := P) f) Y) (e _ φ)
  refine ⟨T, fun j => (e _).symm (g j), (e _).injective ?_⟩
  rw [hg, he, Functor.map_sum, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Functor.map_comp, ← Category.assoc, ← he, Equiv.apply_symm_apply]
  rfl

end Compact

section Point

variable {k : Type u} [Field k]

/-- The map of an algebraic stack over a field to the point. -/
def toPoint (𝒳 : ArtinStack (Spec (.of k))) : 𝒳.Hom (ofScheme (𝟙 (Spec (.of k)))) where
  obj := 𝒳.toBase
  arr := 𝒳.src ≫ 𝒳.toBase
  obj_toBase := Category.comp_id _
  src_obj := (Category.comp_id _).symm
  tgt_obj := 𝒳.src_toBase.symm.trans (Category.comp_id _).symm
  unit_arr := (reassoc_of% 𝒳.unit_src) _ |>.trans (Category.comp_id _).symm
  comp_arr := by
    refine Eq.trans ?_ (pullback.lift_fst _ _ _).symm
    change 𝒳.comp ≫ 𝒳.src ≫ 𝒳.toBase = pullback.fst 𝒳.src 𝒳.tgt ≫ 𝒳.src ≫ 𝒳.toBase
    rw [reassoc_of% 𝒳.comp_src, pullback.condition_assoc, 𝒳.src_toBase]

variable {P : MicrolocalSheafTheory.{w, v, u} k} [SheafFamily P]
  {𝒳 : ArtinStack (Spec (.of k))}

open SheavesOnStack

/-- The pullback of a nonzero sheaf on the point to a stack with a rational point is not zero. -/
theorem isZero_of_isZero_pullback_toPoint (y : RationalPoint (ArtinStack.atlas 𝒳))
    {F : P.SheavesOnStack (ofScheme (𝟙 (Spec (.of k))))} 
    (hF : IsZero ((SheavesOnStack.pullback (toPoint 𝒳)).obj F)) :
    IsZero F := by
  let T : Over (Spec (.of k)) := Over.mk (𝟙 _)
  have : IsAffine T.left := inferInstanceAs (IsAffine (Spec _))
  have := isEquivalence_upperShriek_id (P := P) T
  have h := isZero_iff_forall_isZero_upperShriek.1 hF T y
  have h' := congrArg (fun G => IsZero (G.obj F))
    (pullback_comp_upperShriek (P := P) (S := T) y (toPoint 𝒳))
  have e : y ≫ ArtinStack.atlasMap (toPoint 𝒳) = 𝟙 T := Over.mkIdTerminal.hom_ext _ _
  rw [e] at h'
  exact IsZero.of_full_of_faithful_of_isZero (upperShriek (𝒳 := ofScheme T.hom) (𝟙 T)) F (h'.mp h)

end Point

section Skyscraper

open SheavesOnStack SingularSupportSanity ComplementaryLemmas.PointFamilies

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- Sums of skyscraper sheaves on an affine scheme `T`, as sheaves on `T` as a stack. -/
theorem exists_iso_skyscraperSum (T : Over (Spec (.of k))) [IsAffine T.left]
    (S : Set (RationalPoint T)) : ∃ F : (skyscraperTheory k).SheavesOnStack (ofScheme T.hom),
      Nonempty ((upperShriek (𝒳 := ofScheme T.hom) (𝟙 T)).obj F ≅ skyscraperSum S) :=
  have := isEquivalence_upperShriek_id (P := skyscraperTheory k) T
  ⟨_, ⟨(upperShriek (𝒳 := ofScheme T.hom) (𝟙 T)).objObjPreimageIso _⟩⟩

/-- A real example: for the theory of sums of skyscraper sheaves over an algebraically closed field
there is a nonzero sheaf on every algebraic stack that has a rational point.
Catalogue: rt-con-compact-generators-shv-explicit-description-algebraic-stacks. -/
theorem exists_not_isZero_skyscraperTheory {𝒳 : ArtinStack (Spec (.of k))}
    (y : RationalPoint (ArtinStack.atlas 𝒳)) :
    ∃ F : (skyscraperTheory k).SheavesOnStack 𝒳, ¬ IsZero F := by
  let T : Over (Spec (.of k)) := Over.mk (𝟙 _)
  have : IsAffine T.left := inferInstanceAs (IsAffine (Spec _))
  obtain ⟨F, ⟨e⟩⟩ := exists_iso_skyscraperSum T Set.univ
  refine ⟨(SheavesOnStack.pullback (toPoint 𝒳)).obj F, fun h => ?_⟩
  have h₁ := isZero_iff_forall_isZero_upperShriek.1 (isZero_of_isZero_pullback_toPoint y h) T (𝟙 T)
  have h₂ := (singSupp_skyscraperSum Set.univ).symm.trans
    ((skyscraperTheory k).singSupp_eq_empty (h₁.of_iso e.symm))
  exact Set.notMem_empty (⟨𝟙 _, 0⟩ : CotangentVector T) (h₂.subset trivial)

/-- On the affine line, a skyscraper sheaf does not have its singular support in the zero section.
Catalogue: rt-def-accessible-singular-support-category-quasi-compact-stack. -/
theorem not_withSingSupp_skyscraper (y : RationalPoint (line k))
    {F : (skyscraperTheory k).SheavesOnStack (ofScheme (line k).hom)}
    (e : (upperShriek (𝒳 := ofScheme (line k).hom) (𝟙 (line k))).obj F ≅ skyscraperSum {y})
    (N : ArtinStack.ConicalSubset (ofScheme (line k).hom))
    (hN : N.1 = CotangentVector.zeroSection (line k)) : ¬ withSingSupp N F := fun h => by
  have h₁ := singSupp_subset_of_withSingSupp (line k) N h
  rw [(skyscraperTheory k).singSupp_eq_of_iso e, singSupp_skyscraperSum, hN] at h₁
  exact one_ne_zero ((smul_differential_coordinate_eq_zero_iff y (1 : k)).1
    ((one_smul _ _).trans (h₁ (show CotangentVector.differential (coordinate k) y ∈ _ from rfl))))

end Skyscraper

end SingularSupportBettiCompactSanity

end
