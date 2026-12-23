import Canon.Lemmas.CategoryTheory.RightDualMap
import Canon.Lemmas.CategoryTheory.TensorInverse
import Canon.Lemmas.CategoryTheory.Triangulated.EndomorphismFibres
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Fibres of classes

In a monoidal triangulated category a class of degree `n` is a map from the unit to its translate by
`n`.  Let a conservative monoidal exact functor kill the class.  Then the dual of its fibre is the
fibre of an endomorphism of a translate of the unit, and the same holds for tensor products of such
fibres.

## Main definitions

* `CategoryTheory.Triangulated.IsClassFibre`: tensor products with the fibre of a class.

## Main results

* `CategoryTheory.Triangulated.isEndFibre_of_exactPairing`: the dual of the fibre of a class.
* `CategoryTheory.Triangulated.exists_exactPairing_of_isClassFibre`: tensor products of fibres.
-/

namespace CategoryTheory

open Category Limits Pretriangulated MonoidalCategory ExactPairing

namespace ExactPairing

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- The translates of the unit are invertible. -/
theorem nonempty_shift_unit [HasShift C ℤ] [∀ M : C, (tensorRight M).CommShift ℤ] {a b : ℤ}
    (h : a + b = 0) : Nonempty (ExactPairing ((𝟙_ C)⟦a⟧) ((𝟙_ C)⟦b⟧)) := by
  have e {a b : ℤ} (h : b + a = 0) : (𝟙_ C)⟦a⟧ ⊗ (𝟙_ C)⟦b⟧ ≅ 𝟙_ C :=
    ((tensorRight ((𝟙_ C)⟦b⟧)).commShiftIso a).app (𝟙_ C) ≪≫ (shiftFunctor C a).mapIso (λ_ _) ≪≫
      (shiftFunctorCompIsoId C b a h).app (𝟙_ C)
  exact ⟨(exists_of_tensorIso (e (by rw [add_comm, h])).symm (e h)).choose⟩

variable {X₁ Y₁ X₂ Y₂ : C} [ExactPairing X₁ Y₁] [ExactPairing X₂ Y₂]

/-- Each morphism has a mate. -/
theorem exists_areMates (f : X₁ ⟶ X₂) : ∃ g : Y₂ ⟶ Y₁, AreMates f g :=
  ⟨_, @areMates_rightAdjointMate C _ _ X₁ X₂ ⟨Y₁⟩ ⟨Y₂⟩ f⟩

theorem areMates_id : AreMates (𝟙 X₁) (𝟙 Y₁) := by
  simp [AreMates]

variable [Preadditive C] [MonoidalPreadditive C]

theorem areMates_zero : AreMates (0 : X₁ ⟶ X₂) (0 : Y₂ ⟶ Y₁) := by
  simp [AreMates]

/-- The mate of a sum. -/
theorem AreMates.add {f f' : X₁ ⟶ X₂} {g g' : Y₂ ⟶ Y₁} (h : AreMates f g) (h' : AreMates f' g') :
    AreMates (f + f') (g + g') := by
  unfold AreMates at *
  rw [MonoidalPreadditive.whiskerLeft_add, MonoidalPreadditive.add_whiskerRight,
    Preadditive.add_comp, Preadditive.add_comp, h, h']

end ExactPairing

namespace Triangulated

variable {C V : Type*} [Category* C] [Category* V] [Preadditive C] [Preadditive V]
  [HasZeroObject C] [HasZeroObject V] [HasShift C ℤ] [HasShift V ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor V n).Additive]
  [Pretriangulated C] [Pretriangulated V]

/-- Triangles without connecting map split. -/
theorem exists_splitting {T : Triangle C} (hT : T ∈ distTriang C) (h : T.mor₃ = 0) :
    ∃ (r : T.obj₂ ⟶ T.obj₁) (s : T.obj₃ ⟶ T.obj₂), T.mor₁ ≫ r = 𝟙 _ ∧ s ≫ T.mor₂ = 𝟙 _ ∧
      r ≫ T.mor₁ + T.mor₂ ≫ s = 𝟙 _ := by
  obtain ⟨e, h₁, h₂⟩ := exists_iso_binaryBiproduct_of_distTriang T hT h
  refine ⟨e.hom ≫ biprod.fst, biprod.inr ≫ e.inv, ?_, ?_, ?_⟩
  · rw [← assoc, h₁, biprod.inl_fst]
  · rw [h₂, assoc, e.inv_hom_id_assoc, biprod.inr_snd]
  · have h₃ : T.mor₁ = biprod.inl ≫ e.inv := by rw [← h₁, assoc, e.hom_inv_id, comp_id]
    have h₄ : e.hom ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫ e.inv = 𝟙 _ := by
      rw [biprod.total, id_comp, e.hom_inv_id]
    simpa only [h₂, h₃, Preadditive.comp_add, Preadditive.add_comp, assoc] using h₄

/-- Isomorphic objects have the same fibres of endomorphisms. -/
theorem IsEndFibre.of_iso {X X' Y : C} (h : IsEndFibre X Y) (e : X ≅ X') : IsEndFibre X' Y := by
  obtain ⟨m, φ, f, h, hm, hT⟩ := h
  refine ⟨m, e.inv ≫ φ ≫ e.hom⟦m⟧' , f ≫ e.hom, e.inv⟦m⟧' ≫ h, hm, isomorphic_distinguished _ hT _
    (Triangle.isoMk _ _ (Iso.refl _) e.symm ((shiftFunctor C m).mapIso e.symm) ?_ ?_ ?_)⟩
  · exact (assoc _ _ _).trans ((congrArg (f ≫ ·) e.hom_inv_id).trans
      ((comp_id f).trans (id_comp f).symm))
  · refine (assoc _ _ _).trans (congrArg (e.inv ≫ ·) ((assoc _ _ _).trans ?_))
    exact (congrArg (φ ≫ ·) ((shiftFunctor C m).mapIso e).hom_inv_id).trans (comp_id φ)
  · exact (congrArg (_ ≫ ·) (Functor.map_id _ _)).trans (comp_id _)

variable [MonoidalCategory C] [MonoidalCategory V]

/-- `Y` is the tensor product of `X` with the fibre of a class of nonzero degree which `Φ` kills. -/
def IsClassFibre (Φ : C ⥤ V) (X Y : C) : Prop :=
  ∃ (n : ℤ) (ξ : 𝟙_ C ⟶ (𝟙_ C)⟦n⟧) (K : C) (p : K ⟶ 𝟙_ C) (h : (𝟙_ C)⟦n⟧ ⟶ K⟦(1 : ℤ)⟧),
    n ≠ 0 ∧ Φ.map ξ = 0 ∧ Triangle.mk p ξ h ∈ distTriang C ∧ Nonempty (Y ≅ K ⊗ X)

variable [MonoidalPreadditive C] [MonoidalPreadditive V] [∀ M : C, (tensorRight M).CommShift ℤ]
  {Φ : C ⥤ V} [Φ.Monoidal] [Φ.CommShift ℤ] [Φ.IsTriangulated] [Φ.ReflectsIsomorphisms]

/-- **The dual of the fibre of a class** which a conservative functor kills is the fibre of an
endomorphism of a translate of the unit. -/
theorem isEndFibre_of_exactPairing {n : ℤ} (hn : n ≠ 0) {ξ : 𝟙_ C ⟶ (𝟙_ C)⟦n⟧}
    (hξ : Φ.map ξ = 0) {K D : C} {p : K ⟶ 𝟙_ C} {h : (𝟙_ C)⟦n⟧ ⟶ K⟦(1 : ℤ)⟧}
    (hT : Triangle.mk p ξ h ∈ distTriang C) [ExactPairing K D] :
    IsEndFibre ((𝟙_ C)⟦1 - n⟧) D := by
  let M : C := (𝟙_ C)⟦n - 1⟧
  let M' : C := (𝟙_ C)⟦1 - n⟧
  obtain ⟨i, η, hη, hT'⟩ : ∃ (i : M ⟶ K) (η : 𝟙_ C ⟶ M⟦(1 : ℤ)⟧),
      Φ.map η = 0 ∧ Triangle.mk i p η ∈ distTriang C := by
    let T := (Triangle.mk p ξ h).invRotate
    let a : M ≅ T.obj₁ := (shiftFunctorAdd' C n (-1) (n - 1) (by ring)).app _
    refine ⟨a.hom ≫ T.mor₁, T.mor₃ ≫ a.inv⟦1⟧' , ?_, isomorphic_distinguished _
      (inv_rot_of_distTriang _ hT) _ (Triangle.isoMk _ _ a (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)⟩
    · have h : Φ.map T.mor₃ = 0 := (Φ.map_comp _ _).trans ((congrArg (· ≫ _) hξ).trans zero_comp)
      exact (Φ.map_comp _ _).trans ((congrArg (· ≫ _) h).trans zero_comp)
    · exact comp_id _
    · exact (comp_id _).trans (id_comp _).symm
    · refine (assoc _ _ _).trans (Eq.trans ?_ (id_comp _).symm)
      exact (congrArg (T.mor₃ ≫ ·) ((shiftFunctor C (1 : ℤ)).mapIso a).inv_hom_id).trans (comp_id _)
  obtain ⟨P⟩ : Nonempty (ExactPairing M M') := nonempty_shift_unit (by ring)
  obtain ⟨i', hi⟩ := exists_areMates (Y₁ := M') (Y₂ := D) i
  obtain ⟨p', hp⟩ := exists_areMates (Y₁ := D) (Y₂ := 𝟙_ C) p
  obtain ⟨G, d, δ, hG⟩ := distinguished_cocone_triangle p'
  obtain ⟨g, hg⟩ : ∃ g : G ⟶ M', i' = d ≫ g := Triangle.yoneda_exact₂ _ hG i'
    ((hi.comp hp).ext_right areMates_zero (comp_distTriang_mor_zero₁₂ _ hT'))
  have hg' : IsIso (Φ.map g) := by
    obtain ⟨r, s, h₁, h₂, h₃⟩ : ∃ (r : Φ.obj K ⟶ Φ.obj M) (s : Φ.obj (𝟙_ C) ⟶ Φ.obj K),
        Φ.map i ≫ r = 𝟙 _ ∧ s ≫ Φ.map p = 𝟙 _ ∧ r ≫ Φ.map i + Φ.map p ≫ s = 𝟙 _ :=
      exists_splitting (Φ.map_distinguished _ hT') ((congrArg (· ≫ _) hη).trans zero_comp)
    let _ := Functor.Monoidal.mapExactPairing Φ K D
    let _ := Functor.Monoidal.mapExactPairing Φ M M'
    let _ := Functor.Monoidal.mapExactPairing Φ (𝟙_ C) (𝟙_ C)
    obtain ⟨r', hr⟩ := exists_areMates (Y₁ := Φ.obj D) (Y₂ := Φ.obj M') r
    obtain ⟨s', hs⟩ := exists_areMates (Y₁ := Φ.obj (𝟙_ C)) (Y₂ := Φ.obj D) s
    have h₁' : r' ≫ Φ.map i' = 𝟙 _ := ((hi.map Φ).comp hr).ext_right areMates_id h₁
    have h₂' : Φ.map p' ≫ s' = 𝟙 _ := (hs.comp (hp.map Φ)).ext_right areMates_id h₂
    have h₃' : Φ.map i' ≫ r' + s' ≫ Φ.map p' = 𝟙 _ :=
      ((hr.comp (hi.map Φ)).add ((hp.map Φ).comp hs)).ext_right areMates_id h₃
    have hG' := Φ.map_distinguished _ hG
    have : Epi (Φ.map d) := (Triangle.mor₃_eq_zero_iff_epi₂ _ hG').1
      ((Triangle.mor₃_eq_zero_iff_mono₁ _ hG').2 (mono_of_mono_fac h₂' : Mono (Φ.map p')))
    refine ⟨r' ≫ Φ.map d, (cancel_epi (Φ.map d)).1 ?_, by rw [assoc, ← Φ.map_comp, ← hg, h₁']⟩
    rw [← Φ.map_comp_assoc, ← hg, ← assoc, eq_sub_of_add_eq h₃', Preadditive.sub_comp, assoc,
      ← Φ.map_comp, show p' ≫ d = 0 from comp_distTriang_mor_zero₁₂ _ hG, Φ.map_zero, comp_zero,
      sub_zero, id_comp, comp_id]
  have := isIso_of_reflects_iso g Φ
  let b : (𝟙_ C)⟦(1 : ℤ)⟧ ≅ M'⟦n⟧ := (shiftFunctorAdd' C (1 - n) n 1 (by ring)).app _
  refine ⟨n, inv g ≫ δ ≫ b.hom, i', b.inv ≫ (-p'⟦(1 : ℤ)⟧' ), hn, isomorphic_distinguished _
    (rot_of_distTriang _ hG) _ (Triangle.isoMk _ _ (Iso.refl _) (asIso g).symm b.symm ?_ ?_ ?_)⟩
  · exact ((IsIso.comp_inv_eq g).2 hg).trans (id_comp _).symm
  · refine (assoc (inv g) (δ ≫ b.hom) b.inv).trans (congrArg (inv g ≫ ·) ?_)
    rw [assoc, b.hom_inv_id, comp_id]
    rfl
  · exact (congrArg (_ ≫ ·) (Functor.map_id _ _)).trans (comp_id _)

variable [∀ M : C, (tensorRight M).IsTriangulated] [∀ M : C, (tensorLeft M).CommShift ℤ]
  [∀ M : C, (tensorLeft M).IsTriangulated]

/-- **Tensor products of fibres of classes** have duals, which arise from a translate of the unit by
fibres of endomorphisms. -/
theorem exists_exactPairing_of_isClassFibre
    (hdual : ∀ {n : ℤ} {ξ : 𝟙_ C ⟶ (𝟙_ C)⟦n⟧} {K : C} {p : K ⟶ 𝟙_ C}
      {h : (𝟙_ C)⟦n⟧ ⟶ K⟦(1 : ℤ)⟧}, Triangle.mk p ξ h ∈ distTriang C →
        ∃ D, Nonempty (ExactPairing K D)) {a : ℤ} {A : C}
    (hA : Relation.ReflTransGen (IsClassFibre Φ) ((𝟙_ C)⟦a⟧) A) :
    ∃ (b : ℤ) (D : C), Nonempty (ExactPairing A D) ∧
      Relation.ReflTransGen IsEndFibre ((𝟙_ C)⟦b⟧) D := by
  induction hA with
  | refl => exact ⟨-a, _, nonempty_shift_unit (add_neg_cancel a), .refl⟩
  | tail _ h ih =>
    obtain ⟨b, D, ⟨P⟩, hD⟩ := ih
    obtain ⟨n, ξ, K, p, h, hn, hξ, hT, ⟨e⟩⟩ := h
    obtain ⟨D', ⟨P'⟩⟩ := hdual hT
    let M : C := (𝟙_ C)⟦1 - n⟧
    obtain ⟨Y, hY, hY'⟩ := Relation.TransGen.head'_iff.1 (.tail'
      (hD.lift (· ⊗ M) fun _ _ h => h.map (tensorRight M))
      ((isEndFibre_of_exactPairing hn hξ hT (D := D')).map (tensorLeft D)))
    let i : (𝟙_ C)⟦b⟧ ⊗ M ≅ (𝟙_ C)⟦1 - n + b⟧ := ((tensorRight M).commShiftIso b).app (𝟙_ C) ≪≫
      (shiftFunctor C b).mapIso (λ_ M) ≪≫ ((shiftFunctorAdd C (1 - n) b).app (𝟙_ C)).symm
    exact ⟨1 - n + b, D ⊗ D', ⟨exactPairingCongrLeft e⟩, .head (hY.of_iso i) hY'⟩

end Triangulated

end CategoryTheory
