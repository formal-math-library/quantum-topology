import Canon.AlgebraicGeometry.Hitchin.Support.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.DiscreteValuationRing.Basic

universe w v u

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace CategoryTheory

namespace Pseudofunctor

variable (D : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{v, w}) {S : Scheme.{u}}

/-- The support of any `K` is closed. -/
theorem isClosed_support (K : D.obj ⟨op S⟩) : IsClosed (D.support K) :=
  (isOpen_iUnion fun U : S.Opens => isOpen_iUnion fun _ => U.isOpen).isClosed_compl

/-- If `K|_U = 0` then `U` does not meet the support of `K`. -/
theorem disjoint_support_of_isZero (K : D.obj ⟨op S⟩) (U : S.Opens)
    (hU : IsZero ((D.map U.ι.op.toLoc).toFunctor.obj K)) : Disjoint (U : Set S) (D.support K) :=
  Set.disjoint_compl_right_iff_subset.2 (Set.subset_iUnion₂_of_subset U hU subset_rfl)

/-- If `Z` is closed and `K|_{S ∖ Z} = 0`, then the support of `K` is contained in `Z`. -/
theorem support_subset_of_isZero (K : D.obj ⟨op S⟩) {Z : Set S} (hZ : IsClosed Z)
    (h : IsZero ((D.map (Scheme.Opens.ι ⟨Zᶜ, hZ.isOpen_compl⟩).op.toLoc).toFunctor.obj K)) :
    D.support K ⊆ Z :=
  Set.compl_subset_comm.1 (Set.subset_iUnion₂_of_subset (⟨Zᶜ, hZ.isOpen_compl⟩ : S.Opens) h
    subset_rfl)

/-- Degenerate case: the zero object has empty support (restriction to the open `⊤` is an
equivalence `D(S) ≌ D(⊤)`). -/
theorem support_eq_empty_of_isZero {K : D.obj ⟨op S⟩} (hK : IsZero K) : D.support K = ∅ := by
  have h1 : (⊤ : S.Opens).ι.op.toLoc ≫ S.topIso.inv.op.toLoc =
      𝟙 (LocallyDiscrete.mk (op S)) := by
    rw [← Quiver.Hom.comp_toLoc, ← op_comp, Scheme.toIso_inv_ι, op_id, Quiver.Hom.id_toLoc]
  have h2 : S.topIso.inv.op.toLoc ≫ (⊤ : S.Opens).ι.op.toLoc =
      𝟙 (LocallyDiscrete.mk (op (⊤ : S.Opens).toScheme)) := by
    rw [← Quiver.Hom.comp_toLoc, ← op_comp, Scheme.ι_toIso_inv, op_id, Quiver.Hom.id_toLoc]
  let e : D.obj ⟨op S⟩ ≌ D.obj ⟨op (⊤ : S.Opens).toScheme⟩ :=
    Equivalence.mk (D.map (⊤ : S.Opens).ι.op.toLoc).toFunctor
      (D.map S.topIso.inv.op.toLoc).toFunctor
      (Cat.Hom.toNatIso ((D.mapId _).symm ≪≫ eqToIso (congrArg D.map h1.symm) ≪≫
        D.mapComp _ _))
      (Cat.Hom.toNatIso ((D.mapComp _ _).symm ≪≫ eqToIso (congrArg D.map h2) ≪≫ D.mapId _))
  have hz : IsZero ((D.map (⊤ : S.Opens).ι.op.toLoc).toFunctor.obj K) :=
    IsZero.of_full_of_faithful_of_isZero e.inverse _ (hK.of_iso (e.unitIso.app K).symm)
  rw [support, Set.compl_empty_iff]
  exact Set.eq_univ_of_forall fun x => Set.mem_iUnion₂.mpr ⟨⊤, hz, trivial⟩

variable [Preadditive (D.obj ⟨op S⟩)] [HasZeroObject (D.obj ⟨op S⟩)]
  [HasShift (D.obj ⟨op S⟩) ℤ] [∀ n : ℤ, (shiftFunctor (D.obj ⟨op S⟩) n).Additive]
  [Pretriangulated (D.obj ⟨op S⟩)] [IsTriangulated (D.obj ⟨op S⟩)]
  (t : Triangulated.TStructure (D.obj ⟨op S⟩))

/-- Degenerate case: no support occurs in the zero object, `occ(Z) = ∅`. -/
theorem occurrenceDegrees_eq_empty_of_isZero {K : D.obj ⟨op S⟩} (hK : IsZero K) (Z : Set S) :
    D.occurrenceDegrees t K Z = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun n ⟨B, i, hB, hi, _⟩ => ?_
  have : (t.homology n).PreservesZeroMorphisms := by
    unfold Triangulated.TStructure.homology; infer_instance
  exact Simple.not_isZero B (IsZero.of_mono i ((t.homology n).map_isZero hK))

/-- Shift: `n ∈ occ_{K[a]}(Z)` iff `a + n ∈ occ_K(Z)`, i.e. `occ(K[a]) = occ(K) − a`. -/
theorem mem_occurrenceDegrees_shift_iff (K : D.obj ⟨op S⟩) (Z : Set S) (a n : ℤ) :
    n ∈ D.occurrenceDegrees t (K⟦a⟧) Z ↔ a + n ∈ D.occurrenceDegrees t K Z := by
  let e : (t.homology n).obj (K⟦a⟧) ≅ (t.homology (a + n)).obj K :=
    t.heart.fullyFaithfulι.preimageIso (X := (t.homology n).obj (K⟦a⟧))
      (Y := (t.homology (a + n)).obj K)
      ((t.truncGELE 0 0).mapIso ((shiftFunctorAdd' _ a n (a + n) rfl).app K).symm)
  constructor
  · rintro ⟨B, i, hB, hi, hs⟩
    exact ⟨B, i ≫ e.hom, hB, inferInstance, hs⟩
  · rintro ⟨B, i, hB, hi, hs⟩
    exact ⟨B, i ≫ e.inv, hB, inferInstance, hs⟩

/-- Only closed sets occur: if `occ(Z) ≠ ∅` then `Z` is closed. -/
theorem isClosed_of_occurrenceDegrees_nonempty {K : D.obj ⟨op S⟩} {Z : Set S}
    (h : (D.occurrenceDegrees t K Z).Nonempty) : IsClosed Z := by
  obtain ⟨_, B, _, _, _, hs⟩ := h
  exact hs ▸ D.isClosed_support B.obj

/-- `amp(Z) = b − a` when `occ(Z) = {a, b}` with `a ≤ b`. -/
theorem occurrenceAmplitude_of_eq_pair {K : D.obj ⟨op S⟩} {Z : Set S} {a b : ℤ} (hab : a ≤ b)
    (h : D.occurrenceDegrees t K Z = {a, b}) : D.occurrenceAmplitude t K Z = b - a := by
  have hs : sSup ({a, b} : Set ℤ) = b :=
    IsGreatest.csSup_eq ⟨by simp, by rintro x (rfl | rfl) <;> simp [hab]⟩
  have hi : sInf ({a, b} : Set ℤ) = a :=
    IsLeast.csInf_eq ⟨by simp, by rintro x (rfl | rfl) <;> simp [hab]⟩
  rw [occurrenceAmplitude, h, hs, hi]

/-- Degenerate case: `amp(Z) = 0` when `Z` does not occur. -/
theorem occurrenceAmplitude_of_eq_empty {K : D.obj ⟨op S⟩} {Z : Set S}
    (h : D.occurrenceDegrees t K Z = ∅) : D.occurrenceAmplitude t K Z = 0 := by
  rw [occurrenceAmplitude, h, Int.csSup_empty, Int.csInf_empty, sub_zero]

namespace SupportDecomposition

variable {D t} {K : D.obj ⟨op S⟩} (A : D.SupportDecomposition t K)

/-- `K^n_α[-n]` lies in perverse degree exactly `n`. -/
theorem isLE_isGE_shiftedPiece (α : A.ι) (n : ℤ) :
    t.IsLE (A.shiftedPiece α n) n ∧ t.IsGE (A.shiftedPiece α n) n := by
  obtain ⟨hle, hge⟩ := (t.mem_heart_iff _).1 (A.piece α n).property
  exact ⟨t.isLE_shift _ 0 (-n) n, t.isGE_shift _ 0 (-n) n⟩

/-- Each `Z_α` is closed. -/
theorem isClosed_supp (α : A.ι) : IsClosed (A.supp α) :=
  isClosed_of_occurrenceDegrees_nonempty D t ((A.mem_range_supp_iff _).1 ⟨α, rfl⟩)

/-- Degenerate case: `K = 0` has the decomposition by support with `A = ∅`, every
`ᵖH^n(0) = 0` being the empty biproduct. -/
noncomputable def ofIsZero (hK : IsZero K) : D.SupportDecomposition t K where
  ι := Empty
  supp := Empty.elim
  supp_injective a := a.elim
  mem_range_supp_iff Z := by simp [occurrenceDegrees_eq_empty_of_isZero D t hK Z]
  piece a := a.elim
  bicone n :=
    { pt := (t.homology n).obj K
      π := fun a => a.elim
      ι := fun a => a.elim
      ι_π := fun a => a.elim }
  isBilimit n :=
    have : (t.homology n).PreservesZeroMorphisms := by
      unfold Triangulated.TStructure.homology; infer_instance
    have hz : IsZero ((t.homology n).obj K) := (t.homology n).map_isZero hK
    { isLimit := (isLimitEquivIsTerminalOfIsEmpty _ _).symm hz.isTerminal
      isColimit := (isColimitEquivIsInitialOfIsEmpty _ _).symm hz.isInitial }
  ptIso _ := Iso.refl _
  support_eq a := a.elim
  lo := 0
  hi := 0
  isZero_piece a := a.elim
  exists_not_isZero a := a.elim

end SupportDecomposition

end Pseudofunctor

namespace Triangulated.TStructure

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (t : TStructure C)
  {A : Type*} [Category* A] [Abelian A] (H : C ⥤ A) [H.ShiftSequence ℤ]

/-- If `K ∈ ᵖD^{≤0}` then `F^m H^r(S, K) = H^r(S, K)` for `m ≤ r`. -/
theorem perverseFiltrationBaseDegree_eq_top (K : C) [t.IsLE K 0] {m r : ℤ} (h : m ≤ r) :
    t.perverseFiltrationBaseDegree H K m r = ⊤ := by
  have := t.isLE_of_le K 0 (-(m - r)) (by omega)
  rw [perverseFiltrationBaseDegree, perverseFiltration, imageSubobject_mono]
  exact Subobject.mk_eq_top_of_isIso _

/-- If `K ∈ ᵖD^{≥0}` then `F^m H^r(S, K) = 0` for `m > r`. -/
theorem perverseFiltrationBaseDegree_eq_bot [H.PreservesZeroMorphisms] (K : C) [t.IsGE K 0]
    {m r : ℤ} (h : r < m) : t.perverseFiltrationBaseDegree H K m r = ⊥ := by
  have := t.isGE_of_ge K (-(m - r) + 1) 0 (by omega)
  have hz := t.isZero_truncLE_obj_of_isGE (-(m - r)) (-(m - r) + 1) rfl K
  have h0 : (H.shift r).map ((t.truncLEι (-(m - r))).app K) = 0 := by
    rw [hz.eq_of_src ((t.truncLEι (-(m - r))).app K) 0, Functor.map_zero]
  simp only [perverseFiltrationBaseDegree, perverseFiltration, h0, imageSubobject_zero]

end Triangulated.TStructure

end CategoryTheory

namespace HitchinSupportSanity

open ZeroObject

attribute [local instance] HasDerivedCategory.standard

/-- The derived category of `ℚ`-vector spaces. -/
abbrev DQ : Type 1 := DerivedCategory (ModuleCat.{0} ℚ)

/-- The constant pseudofunctor `X ↦ D(ℚ-Mod)`, `f ↦ 𝟭` (a helper, not a sheaf formalism). -/
noncomputable def constD : Pseudofunctor (LocallyDiscrete Scheme.{0}ᵒᵖ) Cat :=
  ((Functor.const Scheme.{0}ᵒᵖ).obj (Cat.of DQ)).toPseudofunctor'

variable (X : LocallyDiscrete Scheme.{0}ᵒᵖ)

noncomputable instance : Preadditive (constD.obj X) := inferInstanceAs (Preadditive DQ)
noncomputable instance : HasZeroObject (constD.obj X) := inferInstanceAs (HasZeroObject DQ)
noncomputable instance : HasShift (constD.obj X) ℤ := inferInstanceAs (HasShift DQ ℤ)
instance (n : ℤ) : (shiftFunctor (constD.obj X) n).Additive :=
  inferInstanceAs (shiftFunctor DQ n).Additive
noncomputable instance : Pretriangulated (constD.obj X) := inferInstanceAs (Pretriangulated DQ)
instance : IsTriangulated (constD.obj X) := inferInstanceAs (IsTriangulated DQ)

/-- The canonical t-structure of `D(ℚ-Mod)` on `constD.obj X`. -/
noncomputable def tQ : Triangulated.TStructure (constD.obj X) := DerivedCategory.TStructure.t

/-- Degenerate witness: the decomposition by support of `K = 0 ∈ D(Spec ℚ)` (for the constant
pseudofunctor `D(ℚ-Mod)` with its canonical t-structure), with `A = ∅`. It shows the fields
are jointly satisfiable; it is not Ngô's decomposition of `f_*Q̄` (§7.4.5). -/
noncomputable def degenerateDecomposition :
    constD.SupportDecomposition (tQ ⟨op (Spec (.of ℚ))⟩) 0 :=
  Pseudofunctor.SupportDecomposition.ofIsZero (isZero_zero _)

/-- The geometric point `S = Spec ℚ̄`. -/
noncomputable abbrev S₀ : Scheme.{0} := Spec (.of (AlgebraicClosure ℚ))

/-- The object `S₀` of the indexing bicategory. -/
noncomputable abbrev X₀ : LocallyDiscrete Scheme.{0}ᵒᵖ := ⟨op S₀⟩

/-- The canonical t-structure on `D(S₀) = D(ℚ-Mod)`. -/
noncomputable abbrev t₀ : Triangulated.TStructure (constD.obj X₀) := tQ X₀

/-- The constant sheaf `ℚ` on `S₀`, i.e. `ℚ` placed in degree `0`. -/
noncomputable def K₀ : constD.obj X₀ :=
  (DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)

/-- For the constant pseudofunctor every nonzero object has support all of `S`. -/
theorem support_eq_univ {S : Scheme.{0}} (B : constD.obj ⟨op S⟩) (hB : ¬IsZero B) :
    constD.support B = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  simp only [Pseudofunctor.support, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
  intro U hU _
  exact hB hU

/-- A simple object of the heart is nonzero in `D(S)`. -/
theorem not_isZero_obj_of_simple (B : t₀.heart.FullSubcategory) [Simple B] : ¬IsZero B.obj :=
  fun h => Simple.not_isZero B (IsZero.of_full_of_faithful_of_isZero t₀.heart.ι B h)

/-- The inclusion `ℚ-Mod ⥤ heart`, `M ↦ M[0]`. -/
noncomputable def singleHeart : ModuleCat.{0} ℚ ⥤ t₀.heart.FullSubcategory :=
  t₀.heart.lift (DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0) fun _ =>
    ((DerivedCategory.TStructure.t (C := ModuleCat.{0} ℚ)).mem_heart_iff _).2
      ⟨inferInstance, inferInstance⟩

instance : singleHeart.EssSurj where
  mem_essImage Y := by
    obtain ⟨hle, hge⟩ := (t₀.mem_heart_iff _).1 Y.property
    have : Y.obj.IsLE 0 := hle
    have : Y.obj.IsGE 0 := hge
    obtain ⟨M, ⟨e⟩⟩ := Y.obj.exists_iso_singleFunctor_obj_of_isGE_of_isLE 0
    exact ⟨M, ⟨ObjectProperty.isoMk _ e.symm⟩⟩

instance : singleHeart.IsEquivalence where
  faithful := ⟨fun h =>
    (DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).map_injective (congrArg (·.hom) h)⟩
  full := ⟨fun f => ⟨(DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).preimage f.hom, by
    ext; exact (DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).map_preimage f.hom⟩⟩

/-- `ᵖH^0(K) ≅ K` for `K` in the heart. -/
noncomputable def homologyZeroIso (Y : t₀.heart.FullSubcategory) :
    (t₀.homology 0).obj Y.obj ≅ Y := by
  obtain ⟨hle, hge⟩ := (t₀.mem_heart_iff _).1 Y.property
  refine ObjectProperty.isoMk _ ?_
  exact (t₀.truncGELE 0 0).mapIso ((shiftFunctorZero _ ℤ).app Y.obj) ≪≫
    asIso ((t₀.truncGE 0).map ((t₀.truncLEι 0).app Y.obj)) ≪≫
    (asIso ((t₀.truncGEπ 0).app Y.obj)).symm

/-- `ᵖH^0(ℚ) = ℚ` is a simple object of the heart. -/
instance simple_homology_zero : Simple ((t₀.homology 0).obj K₀) :=
  have : Simple (singleHeart.obj (ModuleCat.of ℚ ℚ)) := simple_obj _ _
  Simple.of_iso (homologyZeroIso (singleHeart.obj (ModuleCat.of ℚ ℚ)))

/-- `ᵖH^n(ℚ) = 0` for `n ≠ 0`. -/
theorem isZero_homology_obj {n : ℤ} (hn : n ≠ 0) : IsZero ((t₀.homology n).obj K₀) := by
  obtain ⟨hle, hge⟩ := (t₀.mem_heart_iff _).1 (singleHeart.obj (ModuleCat.of ℚ ℚ)).property
  change t₀.IsLE K₀ 0 at hle
  change t₀.IsGE K₀ 0 at hge
  refine IsZero.of_full_of_faithful_of_isZero t₀.heart.ι _ ?_
  change IsZero ((t₀.truncGE 0).obj ((t₀.truncLE 0).obj (K₀⟦n⟧)))
  rcases lt_or_gt_of_ne hn with h | h
  · have : t₀.IsGE (K₀⟦n⟧) (-n) := t₀.isGE_shift K₀ 0 n (-n)
    have : t₀.IsGE (K₀⟦n⟧) 1 := t₀.isGE_of_ge _ 1 (-n) (by omega)
    exact (t₀.truncGE 0).map_isZero (t₀.isZero_truncLE_obj_of_isGE 0 1 rfl _)
  · have : t₀.IsLE (K₀⟦n⟧) (-n) := t₀.isLE_shift K₀ 0 n (-n)
    have : t₀.IsLE (K₀⟦n⟧) (-1) := t₀.isLE_of_le _ (-n) (-1) (by omega)
    exact t₀.isZero_truncGE_obj_of_isLE (-1) 0 rfl _

/-- The decomposition by support of the constant sheaf `K = ℚ` on the geometric point
`S = Spec ℚ̄` (sheaf formalism `D(S) = D(ℚ-Mod)`, canonical t-structure): one support
`Z = S`, with `K^0 = ᵖH^0(K) = ℚ` simple and `K^n = 0` for `n ≠ 0`. This is the point case
of Ngô, §7.4.5 (`f_*Q̄` for `f = id`). -/
noncomputable def pointDecomposition : constD.SupportDecomposition t₀ K₀ where
  ι := Unit
  supp _ := Set.univ
  supp_injective _ _ _ := rfl
  mem_range_supp_iff Z := by
    constructor
    · rintro ⟨_, rfl⟩
      exact ⟨0, (t₀.homology 0).obj K₀, 𝟙 _, inferInstance, inferInstance,
        support_eq_univ _ (not_isZero_obj_of_simple _)⟩
    · rintro ⟨n, B, i, hB, _, hs⟩
      exact ⟨(), by rw [← hs, support_eq_univ _ (not_isZero_obj_of_simple B)]⟩
  piece _ n := (t₀.homology n).obj K₀
  bicone n := (limitBiconeOfUnique fun _ : Unit => (t₀.homology n).obj K₀).bicone
  isBilimit n := (limitBiconeOfUnique fun _ : Unit => (t₀.homology n).obj K₀).isBilimit
  ptIso _ := Iso.refl _
  support_eq _ _ B _ hB _ := support_eq_univ _ (not_isZero_obj_of_simple B)
  lo := 0
  hi := 0
  isZero_piece _ n hn := isZero_homology_obj (by simpa using hn)
  exists_not_isZero _ := ⟨0, Simple.not_isZero _⟩

namespace PiFormalism

variable (I : Type*) (C : Type*) [Category* C]

instance [Preadditive C] : Preadditive (I → C) where
  homGroup X Y := inferInstanceAs (AddCommGroup (∀ i, X i ⟶ Y i))
  add_comp _ _ _ f f' g := funext fun i => Preadditive.add_comp _ _ _ (f i) (f' i) (g i)
  comp_add _ _ _ f g g' := funext fun i => Preadditive.comp_add _ _ _ (f i) (g i) (g' i)

variable {I C} in
lemma isZero_pi_iff [Preadditive C] {X : I → C} : IsZero X ↔ ∀ i, IsZero (X i) := by
  simp only [IsZero.iff_id_eq_zero]
  exact ⟨fun h i => congrFun h i, fun h => funext h⟩

open ZeroObject in
instance [Preadditive C] [HasZeroObject C] : HasZeroObject (I → C) :=
  ⟨⟨fun _ => 0, isZero_pi_iff.2 fun _ => isZero_zero C⟩⟩

variable [HasShift C ℤ]

/-- The pointwise shift on `I → C`. -/
noncomputable def shiftCore : ShiftMkCore (I → C) ℤ where
  F n := Functor.pi fun _ => shiftFunctor C n
  zero := NatIso.pi fun _ => shiftFunctorZero C ℤ
  add a b := NatIso.pi fun _ => shiftFunctorAdd C a b
  assoc_hom_app a b c X := funext fun i => by
    have := shiftFunctorAdd_assoc_hom_app a b c (X i)
    simp only [shiftFunctorAdd', Iso.trans_hom, eqToIso.hom, NatTrans.comp_app,
      eqToHom_app, Category.assoc] at this
    simp only [NatIso.pi, Pi.comp_apply, Functor.eqToHom_proj, NatTrans.pi_app, Functor.pi_map]
    exact this
  zero_add_hom_app n X := funext fun i => by
    simp only [NatIso.pi, Pi.comp_apply, Functor.eqToHom_proj, NatTrans.pi_app, Functor.pi_map]
    exact shiftFunctorAdd_zero_add_hom_app n (X i)
  add_zero_hom_app n X := funext fun i => by
    simp only [NatIso.pi, Pi.comp_apply, Functor.eqToHom_proj, NatTrans.pi_app]
    exact shiftFunctorAdd_add_zero_hom_app n (X i)

noncomputable instance : HasShift (I → C) ℤ := hasShiftMk _ _ (shiftCore I C)

variable {I C}

@[simp] lemma shift_obj_apply (X : I → C) (n : ℤ) (i : I) : (X⟦n⟧) i = (X i)⟦n⟧ := rfl

@[simp] lemma shift_map_apply {X Y : I → C} (f : X ⟶ Y) (n : ℤ) (i : I) :
    (f⟦n⟧') i = (f i)⟦n⟧' := rfl

instance [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] (n : ℤ) :
    (shiftFunctor (I → C) n).Additive where
  map_add {_ _ f g} := funext fun i => (shiftFunctor C n).map_add (f := f i) (g := g i)

section Triangulated

open Pretriangulated

variable [Preadditive C] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]

/-- The `i`-th component of a triangle in `I → C`. -/
def evalTriangle (T : Triangle (I → C)) (i : I) : Triangle C :=
  Triangle.mk (T.mor₁ i) (T.mor₂ i) (T.mor₃ i)

open ZeroObject in
noncomputable instance : Pretriangulated (I → C) where
  distinguishedTriangles := {T | ∀ i, evalTriangle T i ∈ distTriang C}
  isomorphic_distinguished T₁ h T₂ e i :=
    isomorphic_distinguished _ (h i) _
      (Triangle.isoMk _ _ (Pi.isoApp (Triangle.π₁.mapIso e) i)
        (Pi.isoApp (Triangle.π₂.mapIso e) i) (Pi.isoApp (Triangle.π₃.mapIso e) i)
        (congrFun e.hom.comm₁ i) (congrFun e.hom.comm₂ i) (congrFun e.hom.comm₃ i))
  contractible_distinguished X i := by
    have hz : IsZero ((contractibleTriangle X).obj₃ i) := isZero_pi_iff.1 (isZero_zero _) i
    refine isomorphic_distinguished _ (contractible_distinguished (X i)) _
      (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (IsZero.iso hz (isZero_zero C)) ?_
        ((isZero_zero C).eq_of_tgt _ _) (hz.eq_of_src _ _))
    simp only [Iso.refl_hom]
    rfl
  distinguished_cocone_triangle f := by
    choose Z g h hT using fun i => distinguished_cocone_triangle (f i)
    exact ⟨Z, g, h, hT⟩
  rotate_distinguished_triangle T :=
    forall_congr' fun i => rotate_distinguished_triangle (evalTriangle T i)
  complete_distinguished_triangle_morphism T₁ T₂ h₁ h₂ a b comm := by
    choose c hc₁ hc₂ using fun i => complete_distinguished_triangle_morphism _ _ (h₁ i) (h₂ i)
      (a i) (b i) (congrFun comm i)
    exact ⟨c, funext hc₁, funext hc₂⟩

instance [IsTriangulated C] : IsTriangulated (I → C) where
  octahedron_axiom {X₁ X₂ X₃ Z₁₂ Z₂₃ Z₁₃ u₁₂ u₂₃ u₁₃} comm {v₁₂ w₁₂} h₁₂ {v₂₃ w₂₃} h₂₃
      {v₁₃ w₁₃} h₁₃ := by
    have o := fun i => (IsTriangulated.octahedron_axiom
      (show u₁₂ i ≫ u₂₃ i = u₁₃ i from congrFun comm i) (h₁₂ i) (h₂₃ i) (h₁₃ i)).some
    exact ⟨{ m₁ := fun i => (o i).m₁
             m₃ := fun i => (o i).m₃
             comm₁ := funext fun i => (o i).comm₁
             comm₂ := funext fun i => (o i).comm₂
             comm₃ := funext fun i => (o i).comm₃
             comm₄ := funext fun i => (o i).comm₄
             mem := fun i => (o i).mem }⟩

/-- The pointwise t-structure on `I → C`. -/
def tStructure (t : Triangulated.TStructure C) : Triangulated.TStructure (I → C) where
  le n X := ∀ i, t.le n (X i)
  ge n X := ∀ i, t.ge n (X i)
  le_isClosedUnderIsomorphisms n := ⟨fun e h i => (t.le n).prop_of_iso (Pi.isoApp e i) (h i)⟩
  ge_isClosedUnderIsomorphisms n := ⟨fun e h i => (t.ge n).prop_of_iso (Pi.isoApp e i) (h i)⟩
  le_shift n a n' h X hX i := t.le_shift n a n' h (X i) (hX i)
  ge_shift n a n' h X hX i := t.ge_shift n a n' h (X i) (hX i)
  zero' _ _ f hX hY := funext fun i => t.zero' (f i) (hX i) (hY i)
  le_zero_le _ hX i := t.le_zero_le _ (hX i)
  ge_one_le _ hX i := t.ge_one_le _ (hX i)
  exists_triangle_zero_one A := by
    choose X Y hX hY f g h hT using fun i => t.exists_triangle_zero_one (A i)
    exact ⟨X, Y, hX, hY, f, g, h, show ∀ i, _ from hT⟩

end Triangulated

end PiFormalism

/-- The pointwise formalism: `X ↦ D(ℚ-Mod)^X` (a `D(ℚ-Mod)`-valued function on the points of
`X`), with `f^*` the precomposition with `f`. -/
noncomputable def pointwiseFunctor : Scheme.{0}ᵒᵖ ⥤ Cat where
  obj X := Cat.of (X.unop → DQ)
  map f := (Pi.comap (fun _ => DQ) f.unop.base).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The pointwise formalism as a pseudofunctor. -/
noncomputable def pointwiseD : Pseudofunctor (LocallyDiscrete Scheme.{0}ᵒᵖ) Cat :=
  pointwiseFunctor.toPseudofunctor'

variable (X : LocallyDiscrete Scheme.{0}ᵒᵖ)

noncomputable instance : Preadditive (pointwiseD.obj X) :=
  inferInstanceAs (Preadditive (X.as.unop → DQ))
noncomputable instance : HasZeroObject (pointwiseD.obj X) :=
  inferInstanceAs (HasZeroObject (X.as.unop → DQ))
noncomputable instance : HasShift (pointwiseD.obj X) ℤ :=
  inferInstanceAs (HasShift (X.as.unop → DQ) ℤ)
instance (n : ℤ) : (shiftFunctor (pointwiseD.obj X) n).Additive :=
  inferInstanceAs (shiftFunctor (X.as.unop → DQ) n).Additive
noncomputable instance : Pretriangulated (pointwiseD.obj X) :=
  inferInstanceAs (Pretriangulated (X.as.unop → DQ))
instance : IsTriangulated (pointwiseD.obj X) := inferInstanceAs (IsTriangulated (X.as.unop → DQ))

/-- The pointwise canonical t-structure on `D(X) = D(ℚ-Mod)^X`. -/
noncomputable def tPt : Triangulated.TStructure (pointwiseD.obj X) :=
  PiFormalism.tStructure DerivedCategory.TStructure.t

/-- In the pointwise formalism the support of `B` is the closure of the set of points `x` at
which the stalk `B x` is nonzero. -/
theorem support_pointwiseD {T : Scheme.{0}} (B : pointwiseD.obj ⟨op T⟩) :
    pointwiseD.support B = closure {x | ¬IsZero (B x)} := by
  have key (U : T.Opens) : IsZero ((pointwiseD.map U.ι.op.toLoc).toFunctor.obj B) ↔
      ∀ x ∈ U, IsZero (B x) :=
    PiFormalism.isZero_pi_iff.trans ⟨fun h x hx => h ⟨x, hx⟩, fun h y => h y.1 y.2⟩
  ext x
  simp only [Pseudofunctor.support, Set.mem_compl_iff, Set.mem_iUnion, key, not_exists,
    mem_closure_iff]
  constructor
  · intro h o ho hx
    by_contra hne
    exact h ⟨o, ho⟩ (fun y hy => by_contra fun hy' => hne ⟨y, hy, hy'⟩) hx
  · intro h U hU hx
    obtain ⟨y, hy, hy'⟩ := h U U.isOpen hx
    exact hy' (hU y hy)

section HeartLemmas

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  (t : Triangulated.TStructure C)

instance homology_additive (n : ℤ) : (t.homology n).Additive where
  map_add {_ _ f g} := t.heart.ι.map_injective (by
    rw [t.heart.ι.map_add]
    exact (shiftFunctor C n ⋙ t.truncGELE 0 0).map_add (f := f) (g := g))

/-- `ᵖH^n(Y) = 0` for `n ≠ a` when `Y` is concentrated in degree `a`. -/
theorem isZero_homology_of_ne (Y : C) (a : ℤ) [t.IsLE Y a] [t.IsGE Y a] {n : ℤ} (hn : n ≠ a) :
    IsZero ((t.homology n).obj Y) := by
  refine IsZero.of_full_of_faithful_of_isZero t.heart.ι _ ?_
  change IsZero ((t.truncGE 0).obj ((t.truncLE 0).obj (Y⟦n⟧)))
  rcases lt_or_gt_of_ne hn with h | h
  · have : t.IsGE (Y⟦n⟧) (a - n) := t.isGE_shift Y a n (a - n)
    have : t.IsGE (Y⟦n⟧) 1 := t.isGE_of_ge _ 1 (a - n) (by omega)
    exact (t.truncGE 0).map_isZero (t.isZero_truncLE_obj_of_isGE 0 1 rfl _)
  · have : t.IsLE (Y⟦n⟧) (a - n) := t.isLE_shift Y a n (a - n)
    have : t.IsLE (Y⟦n⟧) (-1) := t.isLE_of_le _ (a - n) (-1) (by omega)
    exact t.isZero_truncGE_obj_of_isLE (-1) 0 rfl _

/-- `Y⟦a⟧` as an object of the heart, for `Y` concentrated in degree `a`. -/
def heartObj (Y : C) (a : ℤ) [t.IsLE Y a] [t.IsGE Y a] : t.heart.FullSubcategory :=
  ⟨Y⟦a⟧, (t.mem_heart_iff _).2 ⟨t.isLE_shift Y a a 0, t.isGE_shift Y a a 0⟩⟩

/-- `ᵖH^a(Y) ≅ Y⟦a⟧` when `Y` is concentrated in degree `a`. -/
noncomputable def homologyIsoHeartObj (Y : C) (a : ℤ) [t.IsLE Y a] [t.IsGE Y a] :
    (t.homology a).obj Y ≅ heartObj t Y a := by
  have : t.IsLE (Y⟦a⟧) 0 := t.isLE_shift Y a a 0
  have : t.IsGE (Y⟦a⟧) 0 := t.isGE_shift Y a a 0
  have h₂ : IsIso ((t.truncGEπ 0).app (Y⟦a⟧)) := inferInstance
  have h₁ : IsIso ((t.truncGE 0).map ((t.truncLEι 0).app (Y⟦a⟧))) := Functor.map_isIso _ _
  exact ObjectProperty.isoMk _ (@asIso _ _ _ _ _ h₁ ≪≫ (@asIso _ _ _ _ _ h₂).symm)

end HeartLemmas

section PiHeart

variable {I : Type*} {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (t : Triangulated.TStructure C)

omit [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] in
/-- A split monomorphism in `I → C` is zero at every point where its target is zero. -/
theorem isZero_apply_of_retraction {B P : I → C} (i : B ⟶ P) (r : P ⟶ B) (h : i ≫ r = 𝟙 B)
    (x : I) (hP : IsZero (P x)) : IsZero (B x) := by
  rw [IsZero.iff_id_eq_zero, ← show i x ≫ r x = 𝟙 (B x) from congrFun h x,
    hP.eq_of_tgt (i x) 0, zero_comp]

/-- A heart object of the pointwise t-structure that vanishes away from `p` and is simple at `p`
is simple. -/
theorem simple_of_isZero_apply (Y : (PiFormalism.tStructure (I := I) t).heart.FullSubcategory)
    (p : I) (hY : ∀ x, x ≠ p → IsZero (Y.obj x))
    (hp : Simple (⟨Y.obj p, Y.property.1 p, Y.property.2 p⟩ : t.heart.FullSubcategory)) :
    Simple Y where
  mono_isIso_iff_nonzero {Z} f _ := by
    classical
    have h0 {A B : (PiFormalism.tStructure (I := I) t).heart.FullSubcategory} :
        (0 : A ⟶ B).hom = 0 := (PiFormalism.tStructure (I := I) t).heart.ι.map_zero A B
    have h0' {A B : t.heart.FullSubcategory} : (0 : A ⟶ B).hom = 0 := t.heart.ι.map_zero A B
    have hZ (x : I) (hx : x ≠ p) : IsZero (Z.obj x) := by
      let e : Z ⟶ Z := ObjectProperty.homMk fun y => if y = x then 𝟙 _ else 0
      have he : e ≫ f = 0 := by
        ext1
        rw [h0]
        funext y
        change (if y = x then 𝟙 _ else 0) ≫ f.hom y = 0
        split_ifs with hyx
        · subst hyx; exact (hY y hx).eq_of_tgt _ _
        · exact zero_comp
      have := congrFun (congrArg (·.hom) (zero_of_comp_mono f he)) x
      rw [h0] at this
      change (if x = x then 𝟙 _ else 0) = 0 at this
      rwa [if_pos rfl, ← IsZero.iff_id_eq_zero] at this
    let fp : (⟨Z.obj p, Z.property.1 p, Z.property.2 p⟩ : t.heart.FullSubcategory) ⟶
        ⟨Y.obj p, Y.property.1 p, Y.property.2 p⟩ := ObjectProperty.homMk (f.hom p)
    have : Mono fp := Preadditive.mono_of_cancel_zero _ fun {W} g hg => by
      let W' : (PiFormalism.tStructure (I := I) t).heart.FullSubcategory :=
        ⟨fun _ => W.obj, fun _ => W.property.1, fun _ => W.property.2⟩
      let g' : W' ⟶ Z := ObjectProperty.homMk fun y =>
        if h : y = p then g.hom ≫ eqToHom (by rw [h]) else 0
      have hg' : g' ≫ f = 0 := by
        ext1
        rw [h0]
        funext y
        change (if h : y = p then g.hom ≫ eqToHom (by rw [h]) else 0) ≫ f.hom y = 0
        split_ifs with hyp
        · subst hyp
          simpa [fp] using congrArg (·.hom) hg
        · exact zero_comp
      have := congrFun (congrArg (·.hom) (zero_of_comp_mono f hg')) p
      rw [h0] at this
      change (if h : p = p then g.hom ≫ eqToHom (by rw [h]) else 0) = 0 at this
      ext1
      rw [h0']
      simpa using this
    constructor
    · intro hf hf0
      subst hf0
      have : IsZero Y := by
        rw [IsZero.iff_id_eq_zero, ← IsIso.inv_hom_id (0 : Z ⟶ Y), comp_zero]
      have hY0 : IsZero Y.obj := (PiFormalism.tStructure (I := I) t).heart.ι.map_isZero this
      exact Simple.not_isZero _ (IsZero.of_full_of_faithful_of_isZero t.heart.ι
        (⟨Y.obj p, Y.property.1 p, Y.property.2 p⟩ : t.heart.FullSubcategory)
        (PiFormalism.isZero_pi_iff.1 hY0 p))
    · intro hf0
      have hfp : fp ≠ 0 := fun h => hf0 (by
        ext1
        rw [h0]
        funext y
        by_cases hy : y = p
        · subst hy
          have := congrArg (·.hom) h
          simp only [fp, ObjectProperty.homMk_hom, h0'] at this
          exact this
        · exact (hY y hy).eq_of_tgt _ _)
      have : IsIso fp := (Simple.mono_isIso_iff_nonzero fp).2 hfp
      have hiso (y : I) : IsIso (f.hom y) := by
        by_cases hy : y = p
        · subst hy; exact (inferInstance : IsIso (t.heart.ι.map fp))
        · exact ⟨⟨(hY y hy).to_ _, (hZ y hy).eq_of_src _ _, (hY y hy).eq_of_src _ _⟩⟩
      have : IsIso f.hom := ⟨⟨fun y => inv (f.hom y), funext fun y => IsIso.hom_inv_id _,
        funext fun y => IsIso.inv_hom_id _⟩⟩
      have : IsIso ((PiFormalism.tStructure (I := I) t).heart.ι.map f) := this
      exact isIso_of_fully_faithful (PiFormalism.tStructure (I := I) t).heart.ι f

end PiHeart

section DVR

variable (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- `S = Spec R` for a discrete valuation ring `R`. -/
noncomputable abbrev SR : Scheme.{0} := Spec (.of R)

/-- The generic point `η` of `Spec R`. -/
noncomputable def genericPt : SR R := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R)

/-- The closed point `s` of `Spec R`. -/
noncomputable def closedPt : SR R := (IsLocalRing.closedPoint R : PrimeSpectrum R)

theorem genericPt_ne_closedPt : genericPt R ≠ closedPt R := fun h =>
  IsDiscreteValuationRing.not_a_field R (congrArg PrimeSpectrum.asIdeal h).symm

theorem eq_genericPt_or_eq_closedPt (x : SR R) : x = genericPt R ∨ x = closedPt R := by
  let y : PrimeSpectrum R := x
  by_cases h : y.asIdeal = ⊥
  · exact Or.inl (PrimeSpectrum.ext h)
  · have : y.asIdeal.IsMaximal := IsPrime.to_maximal_ideal h
    exact Or.inr (PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal this))

theorem closure_genericPt : closure {genericPt R} = Set.univ := by
  change closure ({(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R)} : Set (PrimeSpectrum R)) = _
  rw [PrimeSpectrum.closure_singleton]
  exact PrimeSpectrum.zeroLocus_bot

theorem closure_closedPt : closure {closedPt R} = {closedPt R} :=
  ((PrimeSpectrum.isClosed_singleton_iff_isMaximal (IsLocalRing.closedPoint R)).2
    (IsLocalRing.maximalIdeal.isMaximal R)).closure_eq

variable {R}

theorem support_eq_univ_of_not_isZero (B : pointwiseD.obj ⟨op (SR R)⟩)
    (hη : ¬IsZero (B (genericPt R))) : pointwiseD.support B = Set.univ := by
  rw [support_pointwiseD, Set.eq_univ_iff_forall]
  intro x
  refine closure_mono (s := {genericPt R}) ?_ (by rw [closure_genericPt R]; trivial)
  rintro _ rfl
  exact hη

theorem support_eq_closedPt_of_isZero_genericPt (B : pointwiseD.obj ⟨op (SR R)⟩)
    (hB : ¬IsZero B) (hη : IsZero (B (genericPt R))) :
    pointwiseD.support B = {closedPt R} := by
  have hs : ¬IsZero (B (closedPt R)) := fun hs => hB (PiFormalism.isZero_pi_iff.2 fun y => by
    rcases eq_genericPt_or_eq_closedPt R y with rfl | rfl
    exacts [hη, hs])
  rw [support_pointwiseD, ← closure_closedPt R]
  congr 1
  ext y
  rcases eq_genericPt_or_eq_closedPt R y with rfl | rfl
  · simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hη, not_true_eq_false, false_iff]
    exact genericPt_ne_closedPt R
  · simpa using hs

/-- The canonical t-structure on `D(ℚ-Mod)`. -/
noncomputable abbrev tD : Triangulated.TStructure DQ := DerivedCategory.TStructure.t

/-- `ℚ` in degree `0`. -/
noncomputable def Q0 : DQ :=
  (DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)

instance : tD.IsLE Q0 0 := by unfold Q0; infer_instance
instance : tD.IsGE Q0 0 := by unfold Q0; infer_instance

open Classical in
/-- `δ_η`: `ℚ` in degree `0` at the generic point and `0` at the closed point. -/
noncomputable def deltaGeneric : pointwiseD.obj ⟨op (SR R)⟩ :=
  (fun x => if x = genericPt R then Q0 else 0 : SR R → DQ)

open Classical in
/-- `δ_s[-1]`: `ℚ` in degree `1` at the closed point and `0` at the generic point (a
helper). -/
noncomputable def deltaClosed : pointwiseD.obj ⟨op (SR R)⟩ :=
  (fun x => if x = closedPt R then Q0⟦(-1 : ℤ)⟧ else 0 : SR R → DQ)

/-- The pointwise canonical t-structure on `D(Spec R)`. -/
noncomputable abbrev tR : Triangulated.TStructure (pointwiseD.obj ⟨op (SR R)⟩) :=
  tPt ⟨op (SR R)⟩

lemma le_zero_obj (n : ℤ) : tD.le n (0 : DQ) :=
  (tD.le n).prop_of_iso (((tD.truncLE n).map_isZero (isZero_zero _)).iso (isZero_zero _))
    (tD.le_of_isLE _ n)
lemma ge_zero_obj (n : ℤ) : tD.ge n (0 : DQ) :=
  (tD.ge n).prop_of_iso (((tD.truncGE n).map_isZero (isZero_zero _)).iso (isZero_zero _))
    (tD.ge_of_isGE _ n)

instance : (tR (R := R)).IsLE deltaGeneric 0 := ⟨fun x => by
  unfold deltaGeneric; split_ifs
  exacts [tD.le_of_isLE Q0 0, le_zero_obj 0]⟩
instance : (tR (R := R)).IsGE deltaGeneric 0 := ⟨fun x => by
  unfold deltaGeneric; split_ifs
  exacts [tD.ge_of_isGE Q0 0, ge_zero_obj 0]⟩
instance : (tR (R := R)).IsLE deltaClosed 1 := ⟨fun x => by
  unfold deltaClosed; split_ifs
  exacts [(tD.isLE_shift Q0 0 (-1) 1).le, le_zero_obj 1]⟩
instance : (tR (R := R)).IsGE deltaClosed 1 := ⟨fun x => by
  unfold deltaClosed; split_ifs
  exacts [(tD.isGE_shift Q0 0 (-1) 1).ge, ge_zero_obj 1]⟩

/-- The inclusion `ℚ-Mod ⥤ heart`, `M ↦ M[0]`. -/
noncomputable def singleHeartD : ModuleCat.{0} ℚ ⥤ tD.heart.FullSubcategory :=
  tD.heart.lift (DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0) fun _ =>
    (tD.mem_heart_iff _).2 ⟨inferInstance, inferInstance⟩

instance : singleHeartD.EssSurj where
  mem_essImage Y := by
    obtain ⟨hle, hge⟩ := (tD.mem_heart_iff _).1 Y.property
    have : Y.obj.IsLE 0 := hle
    have : Y.obj.IsGE 0 := hge
    obtain ⟨M, ⟨e⟩⟩ := Y.obj.exists_iso_singleFunctor_obj_of_isGE_of_isLE 0
    exact ⟨M, ⟨ObjectProperty.isoMk _ e.symm⟩⟩

instance : singleHeartD.IsEquivalence where
  faithful := ⟨fun h =>
    (DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).map_injective (congrArg (·.hom) h)⟩
  full := ⟨fun f => ⟨(DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).preimage f.hom, by
    ext; exact (DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).map_preimage f.hom⟩⟩

/-- A heart object isomorphic to `ℚ[0]` is simple. -/
theorem simple_of_iso_Q0 (Y : tD.heart.FullSubcategory) (e : Y.obj ≅ Q0) : Simple Y :=
  have : Simple (singleHeartD.obj (ModuleCat.of ℚ ℚ)) := simple_obj _ _
  Simple.of_iso (ObjectProperty.isoMk _ e : Y ≅ singleHeartD.obj (ModuleCat.of ℚ ℚ))

/-- `K = δ_η ⊕ δ_s[-1]` on `Spec R`. -/
noncomputable abbrev Kdvr : pointwiseD.obj ⟨op (SR R)⟩ := deltaGeneric (R := R) ⊞ deltaClosed

open Classical in
lemma deltaGeneric_closedPt : IsZero (deltaGeneric (R := R) (closedPt R)) := by
  change IsZero (if closedPt R = genericPt R then Q0 else 0)
  rw [if_neg (genericPt_ne_closedPt R).symm]
  exact isZero_zero _

open Classical in
lemma deltaClosed_genericPt : IsZero (deltaClosed (R := R) (genericPt R)) := by
  change IsZero (if genericPt R = closedPt R then Q0⟦(-1 : ℤ)⟧ else 0)
  rw [if_neg (genericPt_ne_closedPt R)]
  exact isZero_zero _

omit [IsDomain R] [IsDiscreteValuationRing R] in
/-- For `Y` concentrated in degree `a` and zero at `x`, every `ᵖH^n(Y)` is zero at `x`. -/
theorem isZero_homology_apply (Y : pointwiseD.obj ⟨op (SR R)⟩) (a : ℤ) [tR.IsLE Y a]
    [tR.IsGE Y a] (x : SR R) (hx : IsZero (Y x)) (n : ℤ) :
    IsZero (((tR.homology n).obj Y).obj x) := by
  by_cases h : n = a
  · subst h
    exact IsZero.of_iso ((shiftFunctor DQ n).map_isZero hx)
      (Pi.isoApp (C := fun _ : SR R => DQ) (tR.heart.ι.mapIso (homologyIsoHeartObj tR Y n)) x)
  · exact PiFormalism.isZero_pi_iff.1 (tR.heart.ι.map_isZero (isZero_homology_of_ne tR Y a h)) x

open Classical in
instance simple_homology_deltaGeneric : Simple ((tR.homology 0).obj (deltaGeneric (R := R))) :=
  have : Simple (heartObj tR (deltaGeneric (R := R)) 0) :=
    simple_of_isZero_apply (I := SR R) tD (heartObj tR deltaGeneric 0) (genericPt R)
      (fun x hx => by
        change IsZero ((if x = genericPt R then Q0 else 0)⟦(0 : ℤ)⟧)
        rw [if_neg hx]
        exact (shiftFunctor DQ (0 : ℤ)).map_isZero (isZero_zero _))
      (simple_of_iso_Q0 _ ((shiftFunctorZero DQ ℤ).app _ ≪≫ eqToIso (if_pos rfl)))
  Simple.of_iso (homologyIsoHeartObj tR deltaGeneric 0)

open Classical in
instance simple_homology_deltaClosed : Simple ((tR.homology 1).obj (deltaClosed (R := R))) :=
  have : Simple (heartObj tR (deltaClosed (R := R)) 1) :=
    simple_of_isZero_apply (I := SR R) tD (heartObj tR deltaClosed 1) (closedPt R)
      (fun x hx => by
        change IsZero ((if x = closedPt R then Q0⟦(-1 : ℤ)⟧ else 0)⟦(1 : ℤ)⟧)
        rw [if_neg hx]
        exact (shiftFunctor DQ (1 : ℤ)).map_isZero (isZero_zero _))
      (simple_of_iso_Q0 _ ((shiftFunctor DQ (1 : ℤ)).mapIso (eqToIso (if_pos rfl)) ≪≫
        (shiftFunctorCompIsoId DQ (-1 : ℤ) 1 (by omega)).app Q0))
  Simple.of_iso (homologyIsoHeartObj tR deltaClosed 1)

omit [IsDomain R] [IsDiscreteValuationRing R] in
/-- A split summand of an object of the heart vanishes where the object does. -/
lemma isZero_obj_apply_of_isSplitMono {B P : (tR (R := R)).heart.FullSubcategory} (i : B ⟶ P)
    [IsSplitMono i] (x : SR R) (hP : IsZero (P.obj x)) : IsZero (B.obj x) :=
  isZero_apply_of_retraction (I := SR R) (C := DQ) i.hom (retraction i).hom
    (congrArg (·.hom) (IsSplitMono.id i)) x hP

omit [IsDomain R] [IsDiscreteValuationRing R] in
lemma not_isZero_obj_of_simple_tR (B : (tR (R := R)).heart.FullSubcategory) [Simple B] :
    ¬IsZero B.obj :=
  fun h => Simple.not_isZero B (IsZero.of_full_of_faithful_of_isZero tR.heart.ι B h)

lemma not_isZero_genericPt_of_isZero_closedPt (B : pointwiseD.obj ⟨op (SR R)⟩) (hB : ¬IsZero B)
    (hs : IsZero (B (closedPt R))) : ¬IsZero (B (genericPt R)) := fun hη =>
  hB (PiFormalism.isZero_pi_iff.2 fun y => by
    rcases eq_genericPt_or_eq_closedPt R y with rfl | rfl
    exacts [hη, hs])

/-- The decomposition by support of `K = δ_η ⊕ δ_s[-1]` over `S = Spec R`, `R` a discrete
valuation ring with generic point `η` and closed point `s`, for the pointwise formalism
`D(X) = D(ℚ-Mod)^X` (`f^*` = precomposition, so `D(∅) = 0`) with the pointwise canonical
t-structure: `A = {α, β}`, `Z_α = S` (`K^0_α = ᵖH^0(δ_η)`, `ℚ` at `η`) and `Z_β = {s}`
(`K^1_β = ᵖH^1(δ_s[-1])`, `ℚ` at `s`), so `occ(S) = {0}` and `occ({s}) = {1}`. This is the
shape of Ngô, §7.4.5, with two distinct supports. -/
noncomputable def dvrDecomposition : pointwiseD.SupportDecomposition tR (Kdvr (R := R)) where
  ι := WalkingPair
  supp α := WalkingPair.casesOn α Set.univ {closedPt R}
  supp_injective := by
    have h : (Set.univ : Set (SR R)) ≠ {closedPt R} := fun h =>
      genericPt_ne_closedPt R (h ▸ Set.mem_univ (genericPt R) : genericPt R ∈ {closedPt R})
    rintro (_ | _) (_ | _) hαβ
    exacts [rfl, absurd hαβ h, absurd hαβ.symm h, rfl]
  mem_range_supp_iff Z := by
    constructor
    · rintro ⟨(_ | _), rfl⟩
      · refine ⟨0, (tR.homology 0).obj deltaGeneric,
          (tR.homology 0).map biprod.inl, inferInstance, ?_, ?_⟩
        · exact IsSplitMono.mk' ⟨(tR.homology 0).map biprod.fst, by
            rw [← CategoryTheory.Functor.map_comp, biprod.inl_fst,
              CategoryTheory.Functor.map_id]⟩
        · exact support_eq_univ_of_not_isZero _ (not_isZero_genericPt_of_isZero_closedPt _
            (not_isZero_obj_of_simple_tR _)
            (isZero_homology_apply _ 0 _ deltaGeneric_closedPt 0))
      · refine ⟨1, (tR.homology 1).obj deltaClosed,
          (tR.homology 1).map biprod.inr, inferInstance, ?_, ?_⟩
        · exact IsSplitMono.mk' ⟨(tR.homology 1).map biprod.snd, by
            rw [← CategoryTheory.Functor.map_comp, biprod.inr_snd,
              CategoryTheory.Functor.map_id]⟩
        · exact support_eq_closedPt_of_isZero_genericPt _ (not_isZero_obj_of_simple_tR _)
            (isZero_homology_apply _ 1 _ deltaClosed_genericPt 1)
    · rintro ⟨n, B, i, hB, hi, rfl⟩
      by_cases hη : IsZero (B.obj (genericPt R))
      · exact ⟨.right, (support_eq_closedPt_of_isZero_genericPt _
          (not_isZero_obj_of_simple_tR B) hη).symm⟩
      · exact ⟨.left, (support_eq_univ_of_not_isZero _ hη).symm⟩
  piece α n := pairFunction ((tR.homology n).obj deltaGeneric) ((tR.homology n).obj deltaClosed) α
  bicone n :=
    ((tR.homology n).mapBinaryBicone (BinaryBiproduct.bicone deltaGeneric deltaClosed)).toBicone
  isBilimit n := (BinaryBicone.toBiconeIsBilimit _).symm
    (isBinaryBilimitOfTotal _ (by
      have := congrArg (tR.homology n).map (biprod.total (X := deltaGeneric (R := R))
        (Y := deltaClosed))
      rw [(tR.homology n).map_add, CategoryTheory.Functor.map_comp,
        CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at this
      exact this))
  ptIso _ := Iso.refl _
  support_eq α n B i hB hi := by
    cases α
    · exact support_eq_univ_of_not_isZero _ (not_isZero_genericPt_of_isZero_closedPt _
        (not_isZero_obj_of_simple_tR B) (isZero_obj_apply_of_isSplitMono i _
          (isZero_homology_apply _ 0 _ deltaGeneric_closedPt n)))
    · exact support_eq_closedPt_of_isZero_genericPt _ (not_isZero_obj_of_simple_tR B)
        (isZero_obj_apply_of_isSplitMono i _ (isZero_homology_apply _ 1 _ deltaClosed_genericPt n))
  lo := 0
  hi := 1
  isZero_piece α n hn := by
    cases α
    · exact isZero_homology_of_ne tR deltaGeneric 0 fun h => hn (by subst h; simp)
    · exact isZero_homology_of_ne tR deltaClosed 1 fun h => hn (by subst h; simp)
  exists_not_isZero α := by
    cases α
    · exact ⟨0, Simple.not_isZero ((tR.homology 0).obj deltaGeneric)⟩
    · exact ⟨1, Simple.not_isZero ((tR.homology 1).obj deltaClosed)⟩

end DVR

end HitchinSupportSanity
