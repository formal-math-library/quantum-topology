import Canon.Lemmas.CategoryTheory.ShiftedHomPow
import Canon.Lemmas.DerivedGeometry.SingularSupport.NilpotentCone
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

/-!
# Fibres of endomorphisms of nonzero degree

In a triangulated category let `Y` be the fibre of an endomorphism `X ⟶ X⟦m⟧` with `m ≠ 0`.  If a
power of the endomorphism vanishes, then `X` is built from `Y` by shifts, extensions and retracts:
in the quotient by what `Y` generates the endomorphism is invertible and nilpotent.  The same holds
for repeated fibres, if all endomorphisms of nonzero degree are nilpotent.

## Main results

* `CategoryTheory.Triangulated.prop_of_isEndFibre`: objects are built from repeated fibres.
* `CategoryTheory.Triangulated.exists_bounds_of_isEndFibre`: a functor which arises from a shift by
  repeated fibres of coefficients changes degrees by a bounded amount.
-/

universe v v' u u'

namespace CategoryTheory.Triangulated

open Category Limits Pretriangulated

variable {B : Type u'} [Category.{v'} B] [Preadditive B] [HasZeroObject B] [HasShift B ℤ]
  [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B]
  {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- `Y` is the fibre of an endomorphism of `X` of nonzero degree. -/
def IsEndFibre (X Y : B) : Prop :=
  ∃ (m : ℤ) (φ : ShiftedHom X X m) (f : Y ⟶ X) (h : X⟦m⟧ ⟶ Y⟦(1 : ℤ)⟧),
    m ≠ 0 ∧ Triangle.mk f φ h ∈ distTriang B

/-- An exact functor sends the fibre of an endomorphism of some degree to that of its image. -/
theorem exists_map_mem_distTriang {X Y : B} {m : ℤ} {φ : ShiftedHom X X m} {f : Y ⟶ X}
    {h : X⟦m⟧ ⟶ Y⟦(1 : ℤ)⟧} (hT : Triangle.mk f φ h ∈ distTriang B) (F : B ⥤ C) [F.CommShift ℤ]
    [F.IsTriangulated] :
    ∃ h' : (F.obj X)⟦m⟧ ⟶ (F.obj Y)⟦(1 : ℤ)⟧,
      Triangle.mk (F.map f) (φ.map F) h' ∈ distTriang C := by
  refine ⟨(F.commShiftIso m).inv.app X ≫ F.map h ≫ (F.commShiftIso (1 : ℤ)).hom.app Y,
    isomorphic_distinguished _ (F.map_distinguished _ hT) _ ?_⟩
  refine Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) ((F.commShiftIso m).symm.app X)
    ((comp_id _).trans (id_comp _).symm) ?_ ?_
  · change (F.map φ ≫ (F.commShiftIso m).hom.app X) ≫ (F.commShiftIso m).inv.app X =
      𝟙 _ ≫ F.map φ
    refine (assoc _ _ _).trans ?_
    rw [Iso.hom_inv_id_app, id_comp]
    exact comp_id _
  · exact (congrArg (_ ≫ ·) (Functor.map_id _ _)).trans (comp_id _)

/-- Exact functors keep fibres of endomorphisms. -/
theorem IsEndFibre.map {X Y : B} (h : IsEndFibre X Y) (F : B ⥤ C) [F.CommShift ℤ]
    [F.IsTriangulated] : IsEndFibre (F.obj X) (F.obj Y) := by
  obtain ⟨m, φ, f, h, hm, hT⟩ := h
  obtain ⟨h', hT'⟩ := exists_map_mem_distTriang hT F
  exact ⟨m, φ.map F, F.map f, h', hm, hT'⟩

/-- Repeated fibres of endomorphisms of an object of a triangulated subcategory belong to it. -/
theorem prop_of_reflTransGen {X Y : B} (h : Relation.ReflTransGen IsEndFibre X Y)
    (Φ : ObjectProperty B) [Φ.IsTriangulated] [Φ.IsClosedUnderIsomorphisms] (hX : Φ X) : Φ Y := by
  induction h with
  | refl => exact hX
  | tail _ h ih =>
    obtain ⟨m, φ, f, h, -, hT⟩ := h
    exact Φ.ext_of_isTriangulatedClosed₁ _ hT ih (Φ.le_shift m _ ih)

/-- **An object is built from the fibre of a nilpotent endomorphism.** -/
theorem prop_of_pow_eq_zero [IsTriangulated B] (Φ : ObjectProperty B) [Φ.IsTriangulated]
    [Φ.IsStableUnderRetracts] {X Y : B} {m : ℤ} {φ : ShiftedHom X X m} {f : Y ⟶ X}
    {h : X⟦m⟧ ⟶ Y⟦(1 : ℤ)⟧} (hT : Triangle.mk f φ h ∈ distTriang B) {n : ℕ} (hn : φ.pow n = 0)
    (hY : Φ Y) : Φ X := by
  have hφ : Φ.trW φ := ObjectProperty.trW.mk' Φ hT hY
  have hpow : ∀ n, Φ.trW (φ.pow n) := fun n => by
    induction n with
    | zero => exact Φ.trW.comp_mem _ _ (Φ.trW_of_isIso _) (Φ.trW_of_isIso _)
    | succ n ih => exact Φ.trW_shiftedHom_comp ih hφ _
  exact Φ.prop_of_trW_zero (hn ▸ hpow n)

/-- **Objects are built from repeated fibres of endomorphisms**, where these are nilpotent. -/
theorem prop_of_isEndFibre [IsTriangulated B] {N : ObjectProperty B} [N.IsTriangulated]
    [N.IsClosedUnderIsomorphisms]
    (hN : ∀ X, N X → ∀ m ≠ 0, ∀ φ : ShiftedHom X X m, ∃ n, φ.pow n = 0) {X Y : B} (hX : N X)
    (h : Relation.ReflTransGen IsEndFibre X Y) (Φ : ObjectProperty B) [Φ.IsTriangulated]
    [Φ.IsStableUnderRetracts] (hY : Φ Y) : Φ X := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact hY
  | head h _ ih =>
    obtain ⟨m, φ, f, h, hm, hT⟩ := h
    obtain ⟨n, hn⟩ := hN _ hX m hm φ
    exact prop_of_pow_eq_zero Φ hT hn
      (ih (N.ext_of_isTriangulatedClosed₁ _ hT hX (N.le_shift m _ hX)))

omit [HasZeroObject C] [Pretriangulated C] in
/-- If there are no maps from an object to `F⟦j⟧`, there are none after a shift. -/
theorem eq_zero_of_forall_hom_shift {X F : C} {a i j : ℤ} (hij : j + a = i)
    (h : ∀ u : X ⟶ F⟦j⟧, u = 0) (u : X⟦a⟧ ⟶ F⟦i⟧) : u = 0 := by
  obtain ⟨v, hv⟩ := (shiftFunctor C a).map_surjective
    (u ≫ (shiftFunctorAdd' C j a i hij).hom.app F)
  rw [h v, Functor.map_zero] at hv
  exact (cancel_mono ((shiftFunctorAdd' C j a i hij).hom.app F)).1 (hv.symm.trans zero_comp.symm)

/-- **Bounds for repeated fibres**: `act.obj A` arises from a shift by fibres of endomorphisms of
coefficients in `B`. -/
theorem exists_bounds_of_isEndFibre {act : B ⥤ C ⥤ C} [∀ F, (act.flip.obj F).CommShift ℤ]
    [∀ F, (act.flip.obj F).IsTriangulated] {U A : B} {b : ℤ}
    (e : ∀ F, Nonempty ((act.obj U).obj F ≅ F⟦b⟧)) (h : Relation.ReflTransGen IsEndFibre U A)
    (s : TStructure C) :
    (∃ b₂ : ℤ, ∀ F, s.ge 0 F → s.ge (-b₂) ((act.obj A).obj F)) ∧
    ∃ b₃ : ℤ, ∀ (N F : C) (i₀ : ℤ), (∀ i ≥ i₀, ∀ u : N ⟶ F⟦i⟧, u = 0) →
      ∀ i ≥ i₀ + b₃, ∀ u : (act.obj A).obj N ⟶ F⟦i⟧, u = 0 := by
  induction h with
  | refl =>
    refine ⟨⟨b, fun F hF => ?_⟩, b, fun N F i₀ h i hi u => ?_⟩
    · exact (s.ge _).prop_of_iso (e F).some.symm (s.ge_shift 0 b _ (by ring) _ hF)
    · exact (cancel_epi (e N).some.inv).1 ((eq_zero_of_forall_hom_shift (sub_add_cancel i b)
        (h _ (by omega)) _).trans comp_zero.symm)
  | tail _ h ih =>
    obtain ⟨m, φ, f, h, -, hT⟩ := h
    obtain ⟨⟨b₂, h₂⟩, b₃, h₃⟩ := ih
    refine ⟨⟨max b₂ (b₂ + m - 1), fun F hF => ?_⟩,
      max b₃ (b₃ + m - 1), fun N F i₀ h i hi u => ?_⟩
    · obtain ⟨h', hT'⟩ := exists_map_mem_distTriang hT (act.flip.obj F)
      refine (s.isGE₂ _ (inv_rot_of_distTriang _ hT') _ ⟨s.ge_antitone ?_ _ (s.ge_shift (-b₂ - m)
        (-1) (-b₂ - m + 1) (by ring) _ (s.ge_shift (-b₂) m _ (by ring) _ (h₂ F hF)))⟩
        ⟨s.ge_antitone ?_ _ (h₂ F hF)⟩).ge <;> omega
    · obtain ⟨h', hT'⟩ := exists_map_mem_distTriang hT (act.flip.obj N)
      obtain ⟨v, rfl⟩ := Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang _ hT') u
        (eq_zero_of_forall_hom_shift (sub_add_cancel i (-1)) (eq_zero_of_forall_hom_shift
          (sub_add_cancel _ m) fun v => h₃ N F i₀ h _ (by omega) v) _)
      exact (congrArg (_ ≫ ·) (h₃ N F i₀ h i (by omega) v)).trans comp_zero

end CategoryTheory.Triangulated
