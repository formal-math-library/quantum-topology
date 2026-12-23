import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-!
# Maps that functors make zero

Lemmas on maps between values of a functor `p : 𝒳 ⥤ 𝒜`: how functors out of `𝒜` that agree on the
values of `p` act on them, and how they lift through an equivalence out of `𝒜`.
-/

open CategoryTheory Limits

namespace CategoryTheory.Functor

variable {𝒳 𝒜 𝒟 ℰ : Type*} [Category* 𝒳] [Category* 𝒜] [Category* 𝒟] [Category* ℰ]

/-- Maps of a square of functors. -/
theorem map_comp_eqToHom_comp {p : 𝒳 ⥤ 𝒜} {U V : 𝒜 ⥤ 𝒟} (h : p ⋙ V = p ⋙ U) {F G : 𝒳} {D W : 𝒜}
    (κ : D ⟶ p.obj F) (φ : F ⟶ G) (ε : p.obj G ⟶ W) :
    V.map (κ ≫ p.map φ) ≫ eqToHom (congr_obj h G) ≫ U.map ε =
      V.map κ ≫ eqToHom (congr_obj h F) ≫ U.map (p.map φ ≫ ε) := by
  have h' := congr_hom h φ
  rw [V.map_comp, U.map_comp, Category.assoc, show V.map (p.map φ) = _ from h']
  simp

/-- Two functors `U`, `V` that agree on the values of `p` carry maps with composite zero to maps
with composite zero after a functor `e`, if this makes the values of the second map compatible. -/
theorem map_comp_eqToHom_comp_eq_zero [HasZeroMorphisms 𝒜] [HasZeroMorphisms ℰ] {p : 𝒳 ⥤ 𝒜}
    {U V : 𝒜 ⥤ 𝒟} {e : 𝒟 ⥤ ℰ} {U' V' : 𝒜 ⥤ ℰ} [V'.PreservesZeroMorphisms] (h : p ⋙ V = p ⋙ U)
    (hV : V ⋙ e = V') (hU : U ⋙ e = U') (h' : p ⋙ V' = p ⋙ U') {F : 𝒳} {D W : 𝒜} {κ : D ⟶ p.obj F}
    {f : p.obj F ⟶ W} (hκ : κ ≫ f = 0) {θ : V'.obj W ⟶ U'.obj W}
    (hθ : V'.map f ≫ θ = eqToHom (congr_obj h' F) ≫ U'.map f) :
    e.map (V.map κ ≫ eqToHom (congr_obj h F) ≫ U.map f) = 0 := by
  subst hV hU
  rw [e.map_comp, e.map_comp, eqToHom_map]
  refine (congrArg ((V ⋙ e).map κ ≫ ·) hθ.symm).trans ?_
  rw [← Category.assoc, ← map_comp, hκ, Functor.map_zero, zero_comp]

/-- Maps that a functor makes zero in modules, and maps that factor through them. -/
theorem map_apply_eq_zero {R : Type*} [Ring R] (H : 𝒟 ⥤ ModuleCat R) {A B D : 𝒟} {a : A ⟶ B}
    {g : B ⟶ D} {f : A ⟶ D} (h : a ≫ g = f) {x : H.obj A} (hx : (H.map a).hom x = 0) :
    (H.map f).hom x = 0 := by
  rw [← h, H.map_comp, ModuleCat.comp_apply, hx, map_zero]

/-- A map out of a value of an equivalence lifts, with the same kernel in modules. -/
theorem exists_lift_map (T : 𝒜 ⥤ 𝒟) [T.IsEquivalence] {R : Type*} [Ring R] (H : 𝒟 ⥤ ModuleCat R)
    {A : 𝒜} {M : 𝒟} (f : T.obj A ⟶ M) :
    ∃ (W : 𝒜) (_ : T.obj W ≅ M) (f' : A ⟶ W), ∀ x,
      ((T ⋙ H).map f').hom x = 0 ↔ (H.map f).hom x = 0 := by
  let j := T.objObjPreimageIso M
  obtain ⟨f', hf'⟩ := T.map_surjective (f ≫ j.inv)
  have h : (T ⋙ H).map f' = H.map f ≫ (H.mapIso j.symm).hom :=
    (congrArg H.map hf').trans (H.map_comp _ _)
  refine ⟨_, j, f', fun x => ?_⟩
  rw [h]
  exact _root_.map_eq_zero_iff _ (H.mapIso j.symm).toLinearEquiv.injective

variable [HasZeroMorphisms 𝒟]

/-- If one of two isomorphic functors makes a map zero, so does the other. -/
theorem map_eq_zero_of_iso {F G : 𝒜 ⥤ 𝒟} (e : F ≅ G) {x y : 𝒜} {f : x ⟶ y} (h : G.map f = 0) :
    F.map f = 0 := by
  have := e.hom.naturality f
  rw [h, comp_zero] at this
  exact zero_of_comp_mono _ this

/-- Maps with composite zero, in modules. -/
theorem map_map_apply_eq_zero {R : Type*} [Ring R] (H : 𝒟 ⥤ ModuleCat R)
    [H.PreservesZeroMorphisms] {A B D : 𝒟} {a : A ⟶ B} {g : B ⟶ D} (h : a ≫ g = 0) (x : H.obj A) :
    (H.map g).hom ((H.map a).hom x) = 0 := by
  rw [← ModuleCat.comp_apply, ← H.map_comp, h, H.map_zero]
  rfl

/-- A map onto the kernel of another in modules lifts through an equivalence. -/
theorem exists_lift [HasZeroMorphisms 𝒜] (T : 𝒜 ⥤ 𝒟) [T.IsEquivalence] {R : Type*} [Ring R]
    (H : 𝒟 ⥤ ModuleCat R) {A W : 𝒜} {P M : 𝒟} {f : A ⟶ W} {j : T.obj W ≅ M} {κ : P ⟶ T.obj A}
    (h : κ ≫ T.map f ≫ j.hom = 0)
    (hκ : ∀ x, (H.map (T.map f ≫ j.hom)).hom x = 0 → ∃ y, (H.map κ).hom y = x) :
    ∃ (D : 𝒜) (_ : T.obj D ≅ P) (κ' : D ⟶ A), κ' ≫ f = 0 ∧
      ∀ x, ((T ⋙ H).map f).hom x = 0 → ∃ y, ((T ⋙ H).map κ').hom y = x := by
  have : T.PreservesZeroMorphisms := preservesZeroMorphisms_of_isLeftAdjoint _
  let i : T.obj (T.objPreimage P) ≅ P := T.objObjPreimageIso P
  obtain ⟨κ', hκ'⟩ := T.map_surjective (i.hom ≫ κ)
  refine ⟨_, i, κ', T.map_eq_zero_iff.1 (zero_of_comp_mono j.hom ?_), fun x hx => ?_⟩
  · rw [T.map_comp, hκ', Category.assoc, Category.assoc, h, comp_zero]
  · obtain ⟨y, rfl⟩ := hκ x (map_apply_eq_zero H rfl hx)
    refine ⟨(H.map i.inv).hom y, ?_⟩
    change ((H.map i.inv) ≫ H.map (T.map κ')).hom y = _
    rw [hκ', ← H.map_comp, Iso.inv_hom_id_assoc]

/-- Maps to an object are zero if they are after an equivalence. -/
theorem eq_zero_of_forall_eq_zero [HasZeroMorphisms 𝒜] (T : 𝒜 ⥤ 𝒟) [T.IsEquivalence] {N W : 𝒜}
    {L M : 𝒟} (i : T.obj N ≅ L) (j : T.obj W ≅ M) (h : ∀ v : L ⟶ M, v = 0) (u : N ⟶ W) : u = 0 := by
  have : T.PreservesZeroMorphisms := preservesZeroMorphisms_of_isLeftAdjoint _
  have h' := zero_of_epi_comp _ (h (i.inv ≫ T.map u ≫ j.hom))
  exact T.map_eq_zero_iff.1 (zero_of_comp_mono _ h')

end CategoryTheory.Functor
