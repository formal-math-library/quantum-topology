import Canon.AlgebraicGeometry.Perverse.SingularSupport.Betti.Compact.Sanity
import Canon.AlgebraicGeometry.Perverse.SingularSupport.Sanity
import Canon.AlgebraicGeometry.Perverse.Stack
import Canon.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Shift.ShiftedHom

noncomputable section

universe w v u

open ComplementaryLemmas CategoryTheory Limits AlgebraicGeometry MicrolocalSheafTheory
  SingularSupportBettiCompactSanity SingularSupportSanity

namespace PerverseStackSanity

section Stack

open SheavesOnStack

variable {k : Type u} [Field k] {P : MicrolocalSheafTheory.{w, v, u} k} [SheafFamily P]
  {𝒳 : ArtinStack (Spec (.of k))}

/-- Agreement: `Shv(Y)_constr` lies in the smooth-chart constructible objects of AGKRRV §F.7.1
(`SheavesOnStack.constructible`). Catches a test on SOME chart instead of every chart.
Catalogue: rt-def-constructible-subcategory-shv-constr-algebraic-stack. -/
theorem constr_le_constructible : constr (P := P) (𝒳 := 𝒳) ≤ constructible :=
  fun _ hF S _ f hf => hF S f (by have := hf; infer_instance)

/-- Characterisation: the test covers every affine scheme of finite type over `Y`, not only the
smooth ones: `F ∈ Shv(Y)_constr` pulls back to a compact object along `g ≫ f` for charts `f` and
any finite-type `g : S' → S` (e.g. a closed point). Catches a smooth-only test.
Catalogue: rt-def-constructible-subcategory-shv-constr-algebraic-stack. -/
theorem constr_upperShriek_comp {F : P.SheavesOnStack 𝒳} (hF : constr F)
    {S S' : Over (Spec (.of k))} [IsAffine S'.left] (g : S' ⟶ S) (f : S ⟶ ArtinStack.atlas 𝒳)
    [LocallyOfFiniteType g.left] [LocallyOfFiniteType f.left] :
    IsHomCoproductCompact ((upperShriek (g ≫ f)).obj F) :=
  hF S' (g ≫ f) (inferInstanceAs (LocallyOfFiniteType (g.left ≫ f.left)))

/-- Degenerate case: zero objects are constructible. Catches a test that zero fails.
Catalogue: rt-def-constructible-subcategory-shv-constr-algebraic-stack. -/
theorem constr_of_isZero {F : P.SheavesOnStack 𝒳} (hF : IsZero F) : constr F :=
  fun S _ f _ => isHomCoproductCompact_of_isZero (isZero_iff_forall_isZero_upperShriek.1 hF S f)

/-- Agreement: `Perv(Y) ∩ Shv_N(Y) = Perv_N(Y) ∩ Shv(Y)_constr` (AGKRRV §F.6.4, FGKV §1.7).
Catches a wrong shift, a test on some chart only, and the degenerate `perverse := IsZero`.
Catalogue: rt-def-perverse-sheaf-7. -/
theorem perverse_inf_withSingSupp_eq (N : ArtinStack.ConicalSubset 𝒳) :
    perverse (P := P) ⊓ withSingSupp N = perverseWithSingSupp N ⊓ constr :=
  le_antisymm (fun _ h => ⟨⟨⟨h.2, constr_le_constructible _ h.1.1⟩, h.1.2⟩, h.1.1⟩)
    fun _ h => ⟨⟨h.2, h.1.2⟩, h.1.1.1⟩

/-- Characterisation: perverse sheaves on a stack are constructible (FGKV's perverse sheaves live
in `D^b_c`). Catches a definition that lets in ind-constructible objects.
Catalogue: rt-def-perverse-sheaf-7. -/
theorem perverse_le_constr : perverse (P := P) (𝒳 := 𝒳) ≤ constr :=
  inf_le_left

/-- Degenerate case: the zero object is perverse. Catches perversity conditions that `0` fails.
Catalogue: rt-def-perverse-sheaf-7. -/
theorem perverse_of_isZero {F : P.SheavesOnStack 𝒳} (hF : IsZero F) : perverse F :=
  ⟨constr_of_isZero hF, fun S _ f d _ _ =>
    have hZ := (shiftFunctor _ (-(d : ℤ))).map_isZero
      (isZero_iff_forall_isZero_upperShriek.1 hF S f)
    ⟨fun _ _ _ => hZ.eq_of_src _ _, fun _ _ _ _ => hZ.eq_of_tgt _ _⟩⟩

omit [SheafFamily P] in
/-- The perverse sheaves of a sheaf theory are closed under isomorphisms. -/
theorem heart_of_iso {X : Over (Spec (.of k))} {K K' : P.Shv X} (e : K ≅ K')
    (h : (P.perverseLE X 0 ⊓ P.perverseGE X 0) K') : (P.perverseLE X 0 ⊓ P.perverseGE X 0) K :=
  ⟨fun _ hG g => by simpa using congrArg (e.hom ≫ ·) (h.1 hG (e.inv ≫ g)),
    fun _ hc hG g => by simpa using congrArg (· ≫ e.inv) (h.2 hc hG (g ≫ e.hom))⟩

/-- On an affine scheme `T` as a stack, a perverse sheaf is a perverse sheaf on `T`, not shifted.
Catalogue: rt-def-perverse-sheaf-7. -/
theorem heart_of_perverse (T : Over (Spec (.of k))) [IsAffine T.left]
    {F : P.SheavesOnStack (ofScheme T.hom)} (hF : perverse F) :
    (P.perverseLE T 0 ⊓ P.perverseGE T 0)
      ((upperShriek (𝒳 := ofScheme T.hom) (𝟙 T)).obj F) := by
  have h : SmoothOfRelativeDimension 0
      (pullback.snd (𝟙 T : T ⟶ T).left (ofScheme T.hom).tgt ≫ (ofScheme T.hom).src) :=
    inferInstanceAs (SmoothOfRelativeDimension 0 (pullback.snd (𝟙 T.left) (𝟙 T.left) ≫ 𝟙 _))
  exact heart_of_iso ((shiftFunctorZero' _ _ (by simp)).app _).symm
    (hF.2 T (𝟙 T) 0 (inferInstanceAs (Smooth (𝟙 T.left))) h)

end Stack

section Lisse

variable {k : Type u} [Field k] (P : MicrolocalSheafTheory.{w, v, u} k)

/-- Characterisation: `Perv^lisse(X) ⊆ Perv(X)`, the constructible perverse objects. Catches a
definition by the singular-support condition alone.
Catalogue: rt-def-lisse-perverse-sheaf. -/
theorem perverseLisse_le (X : Over (Spec (.of k))) {F : P.Shv X} (hF : P.perverseLisse X F) :
    IsHomCoproductCompact F ∧ P.perverseLE X 0 F ∧ P.perverseGE X 0 F := by
  obtain ⟨h₁, h₂, h₃, -⟩ := hF
  exact ⟨h₁, h₂, h₃⟩

/-- Degenerate case: the zero sheaf is lisse. Catches `SingSupp(F) = {0}` read as an equality.
Catalogue: rt-def-lisse-perverse-sheaf. -/
theorem perverseLisse_of_isZero {X : Over (Spec (.of k))} {F : P.Shv X} (hF : IsZero F) :
    P.perverseLisse X F :=
  ⟨isHomCoproductCompact_of_isZero hF, fun _ _ _ => hF.eq_of_src _ _,
    fun _ _ _ _ => hF.eq_of_tgt _ _, (P.singSupp_eq_empty hF).trans_subset (Set.empty_subset _)⟩

attribute [local instance] HasDerivedCategory.standard

/-- `V[n] = 0` in `D(ℚ-mod)` only for `V = 0` (`singleFunctor` is faithful). -/
theorem isZero_of_isZero_singleFunctor_obj (n : ℤ) {V : ModuleCat.{0} ℚ}
    (h : IsZero ((DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) n).obj V)) : IsZero V :=
  (IsZero.iff_id_eq_zero V).2 ((DerivedCategory.singleFunctor _ n).map_injective
    (by rw [CategoryTheory.Functor.map_id, Functor.map_zero]; exact h.eq_of_src _ _))

/-- On a smooth scheme `X` over `ℚ`, the constant complex `V[0]` of the constant theory is lisse
perverse exactly if it is constructible. Catches the zero section read as empty and a shifted heart.
Catalogue: rt-def-lisse-perverse-sheaf. -/
theorem perverseLisse_constantTheory_iff (X : Over (Spec (.of ℚ))) [Smooth X.hom]
    (V : ModuleCat.{0} ℚ) :
    constantTheory.perverseLisse X ((DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj V) ↔
      IsHomCoproductCompact ((DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj V) := by
  refine ⟨fun h => h.1, fun hc => ⟨hc, fun G hG g => hG hc ?_ g, fun G _ hG g => ?_,
    fun _ hv => CotangentVector.isClosed_zeroSection.closure_subset hv.1⟩⟩
  · rw [add_sub_cancel_right]
    exact DerivedCategory.TStructure.t.le_of_isLE _ _
  · have : DerivedCategory.TStructure.t.IsLE G (0 - 1) := ⟨hG⟩
    exact DerivedCategory.TStructure.t.zero g (0 - 1) 0

/-- The constant complex `V ≠ 0` in degree `1` is not lisse perverse (it is not perverse-`≤ 0`).
Catches a definition without the `perverseLE` clause.
Catalogue: rt-def-lisse-perverse-sheaf. -/
theorem not_perverseLisse_single_one (X : Over (Spec (.of ℚ))) (V : ModuleCat.{0} ℚ)
    (hV : ¬ IsZero V) : ¬ constantTheory.perverseLisse X
      ((DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 1).obj V) := by
  rintro ⟨-, hLE, -, -⟩
  refine hV (isZero_of_isZero_singleFunctor_obj 1 ((IsZero.iff_id_eq_zero _).2
    (hLE (fun G _ hG g => ?_) (𝟙 _))))
  have : DerivedCategory.TStructure.t.IsLE G (0 + 1 - 1) := ⟨hG⟩
  exact DerivedCategory.TStructure.t.zero g (0 + 1 - 1) 1

/-- The constant complex `V ≠ 0` in degree `-1` is not lisse perverse (it is not perverse-`≥ 0`).
Catches a definition without the `perverseGE` clause.
Catalogue: rt-def-lisse-perverse-sheaf. -/
theorem not_perverseLisse_shift_one (X : Over (Spec (.of ℚ))) (V : ModuleCat.{0} ℚ)
    (hV : ¬ IsZero V) : ¬ constantTheory.perverseLisse X
      (((DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj V)⟦(1 : ℤ)⟧) := by
  rintro ⟨hc, -, hGE, -⟩
  let K := (DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj V
  have hle : DerivedCategory.TStructure.t.le (0 - 1) (K⟦(1 : ℤ)⟧) :=
    (DerivedCategory.TStructure.t.isLE_shift K 0 1 (0 - 1)).le
  have h1 : IsZero (K⟦(1 : ℤ)⟧) := (IsZero.iff_id_eq_zero _).2 (hGE hc hle (𝟙 _))
  exact hV (isZero_of_isZero_singleFunctor_obj 0 (((shiftFunctor _ (-1 : ℤ)).map_isZero h1).of_iso
    ((shiftFunctorCompIsoId _ (1 : ℤ) (-1) (add_neg_cancel 1)).app K).symm))

/-- A skyscraper sheaf on the affine line is not lisse: its singular support is a fibre of the
cotangent bundle. Catches a definition without the singular-support clause.
Catalogue: rt-def-lisse-perverse-sheaf. -/
theorem not_perverseLisse_skyscraper (y : RationalPoint (line k)) :
    ¬ (skyscraperTheory k).perverseLisse (line k) (skyscraperSum {y}) := fun h => by
  have h' := h.2.2.2 ((singSupp_skyscraperSum {y}).symm.subset
    (show CotangentVector.differential (coordinate k) y ∈ _ from rfl))
  exact one_ne_zero ((smul_differential_coordinate_eq_zero_iff y (1 : k)).1
    ((one_smul _ _).trans h'))

end Lisse

section WeakGenerator

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]

omit [HasShift C ℤ] in
/-- An adjunction between zero-preserving functors matches zero maps with zero maps. -/
theorem homEquiv_eq_zero_iff {F G : C ⥤ C} [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    (adj : F ⊣ G) {A B : C} (f : F.obj A ⟶ B) : adj.homEquiv A B f = 0 ↔ f = 0 := by
  constructor
  · intro h
    rw [← (adj.homEquiv A B).symm_apply_apply f, h, Adjunction.homEquiv_counit, Functor.map_zero,
      zero_comp]
  · rintro rfl
    rw [Adjunction.homEquiv_unit, Functor.map_zero, comp_zero]

/-- Agreement: `X` is a weak generator in the source's form, `X^⊥ = 0` (`Hom(X, S[i]) = 0` for all
`i : ℤ` forces `S = 0`), iff `{X}` is a class of weak generators (`ObjectProperty.IsWeakGenerator`,
`Hom(X[k], S) = 0` for all `k`). Catches the dual condition `Hom^•(S, X) = 0` and a test in
degree `0` only.
Catalogue: rt-def-weak-generator-triangulated-category. -/
theorem isWeakGenerator_singleton_iff [∀ n : ℤ, (shiftFunctor C n).Additive] (X : C) :
    (ObjectProperty.singleton X).IsWeakGenerator ↔
      ∀ S : C, (∀ (i : ℤ) (f : ShiftedHom X S i), f = 0) → IsZero S := by
  constructor
  · intro h S hS
    refine h S fun G hG k f => ?_
    obtain ⟨⟨⟩⟩ := hG
    have e : shiftFunctor C k ⊣ shiftFunctor C (-k) :=
      (shiftEquiv' C k (-k) (add_neg_cancel k)).toAdjunction
    exact (homEquiv_eq_zero_iff e f).1 (hS (-k) _)
  · intro h S hS
    refine h S fun i f => ?_
    have e : shiftFunctor C (-i) ⊣ shiftFunctor C i :=
      (shiftEquiv' C (-i) i (neg_add_cancel i)).toAdjunction
    exact ((e.homEquiv X S).apply_symm_apply f).symm.trans
      ((homEquiv_eq_zero_iff e _).2 (hS X ⟨()⟩ (-i) _))

/-- Characterisation: shifts of a weak generator are weak generators. Catches a test in degree
`0` only (`Hom(X, S) = 0 ⇒ S = 0`), for which `X[1]` need not generate.
Catalogue: rt-def-weak-generator-triangulated-category. -/
theorem isWeakGenerator_singleton_shift {X : C}
    (h : (ObjectProperty.singleton X).IsWeakGenerator) (n : ℤ) :
    (ObjectProperty.singleton (X⟦n⟧)).IsWeakGenerator := by
  intro S hS
  refine h S fun G hG k f => ?_
  obtain ⟨⟨⟩⟩ := hG
  have h0 := hS _ ⟨()⟩ (k - n) ((shiftFunctorAdd' C n (k - n) k (by lia)).inv.app X ≫ f)
  simpa using congrArg ((shiftFunctorAdd' C n (k - n) k (by lia)).hom.app X ≫ ·) h0

/-- Degenerate case: a zero object is a weak generator exactly when every object is zero.
Catches the dual condition (maps into `X`) and a vacuous definition.
Catalogue: rt-def-weak-generator-triangulated-category. -/
theorem isWeakGenerator_singleton_iff_of_isZero [∀ n : ℤ, (shiftFunctor C n).Additive] {X : C}
    (hX : IsZero X) : (ObjectProperty.singleton X).IsWeakGenerator ↔ ∀ S : C, IsZero S := by
  rw [isWeakGenerator_singleton_iff]
  exact ⟨fun h S => h S fun _ _ => hX.eq_of_src _ _, fun h S _ => h S⟩

end WeakGenerator

end PerverseStackSanity

end
