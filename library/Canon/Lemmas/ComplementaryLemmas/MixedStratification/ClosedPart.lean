import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.Yoneda

/-!
# The closed part of a triangulated category

Let `js : D ⥤ S` be a functor of triangulated categories (the restriction to an open part) with a
right adjoint `jr`, and let `i : Z ⥤ D` be a functor with `js (i V) = 0` (the extension from a
closed part). If there are distinguished triangles `i V ⟶ q V ⟶ jr W` for a functor `q` with a left
adjoint `e` that recovers `V` from `i V`, then `i` is fully faithful, and its image consists of the
objects killed by `js`.
-/

namespace ComplementaryLemmas

open CategoryTheory Limits Pretriangulated

variable {D S Z : Type*} [Category* D] [Category* S] [Category* Z] [Preadditive D]

/-- There are no maps from an object killed by a left adjoint to the image of the right adjoint. -/
theorem hom_eq_zero_of_isZero {js : D ⥤ S} {jr : S ⥤ D} (adj : js ⊣ jr) {X : D}
    (hX : IsZero (js.obj X)) {V : S} (f : X ⟶ jr.obj V) : f = 0 :=
  (adj.homEquiv _ _).symm.injective (hX.eq_of_src _ _)

/-- There are no maps from the image of a left adjoint to an object killed by the right adjoint. -/
theorem hom_eq_zero_of_isZero' {js : D ⥤ S} {jl : S ⥤ D} (adj : jl ⊣ js) {X : D}
    (hX : IsZero (js.obj X)) {V : S} (f : jl.obj V ⟶ X) : f = 0 :=
  (adj.homEquiv _ _).injective (hX.eq_of_tgt _ _)

variable [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- If there are no maps from `X` to the third object of a distinguished triangle and to its shift
by `-1`, the maps from `X` to the first two objects agree. -/
theorem bijective_comp_mor₁ {T : Triangle D} (hT : T ∈ distTriang D) {X : D}
    (h : ∀ f : X ⟶ T.obj₃, f = 0) (h' : ∀ f : X ⟶ T.obj₃⟦(-1 : ℤ)⟧, f = 0) :
    Function.Bijective fun f : X ⟶ T.obj₁ => f ≫ T.mor₁ := by
  refine ⟨fun f g hfg => ?_, fun g => ?_⟩
  · obtain ⟨a, ha⟩ := Triangle.coyoneda_exact₂ T.invRotate (inv_rot_of_distTriang T hT) (f - g)
      ((Preadditive.sub_comp _ _ _).trans (sub_eq_zero.2 hfg))
    exact sub_eq_zero.1 (ha.trans ((h' a =≫ _).trans zero_comp))
  · obtain ⟨f, hf⟩ := Triangle.coyoneda_exact₂ T hT g (h _)
    exact ⟨f, hf.symm⟩

/-- If there are no maps from the first object of a distinguished triangle and from its shift by `1`
to `X`, the maps from the last two objects to `X` agree. -/
theorem bijective_mor₂_comp {T : Triangle D} (hT : T ∈ distTriang D) {X : D}
    (h : ∀ f : T.obj₁ ⟶ X, f = 0) (h' : ∀ f : T.obj₁⟦(1 : ℤ)⟧ ⟶ X, f = 0) :
    Function.Bijective fun f : T.obj₃ ⟶ X => T.mor₂ ≫ f := by
  refine ⟨fun f g hfg => ?_, fun g => ?_⟩
  · obtain ⟨a, ha⟩ := Triangle.yoneda_exact₃ T hT (f - g)
      ((Preadditive.comp_sub _ _ _).trans (sub_eq_zero.2 hfg))
    exact sub_eq_zero.1 (ha.trans ((_ ≫= h' a).trans comp_zero))
  · obtain ⟨f, hf⟩ := Triangle.yoneda_exact₂ T hT g (h _)
    exact ⟨f, hf.symm⟩

section

variable [HasShift S ℤ] {js : D ⥤ S} {jr : S ⥤ D} [jr.CommShift ℤ] (adj : js ⊣ jr)
  {i q : Z ⥤ D} {e : D ⥤ Z} (adj' : e ⊣ q) (α : i ⟶ q)
  (hα : ∀ V, ∃ (W : S) (β : q.obj V ⟶ jr.obj W) (δ : jr.obj W ⟶ (i.obj V)⟦(1 : ℤ)⟧),
    Triangle.mk (α.app V) β δ ∈ distTriang D)

include adj adj' hα in
/-- For an object `X` killed by `js`, the maps from `X` to `i V` are the maps from `e X` to `V`. -/
theorem bijective_closed {X : D} (hX : IsZero (js.obj X)) (V : Z) :
    Function.Bijective fun f : X ⟶ i.obj V => e.map (f ≫ α.app V) ≫ adj'.counit.app V := by
  obtain ⟨W, β, δ, hT⟩ := hα V
  have h := bijective_comp_mor₁ hT (X := X) (hom_eq_zero_of_isZero adj hX) fun f => by
    refine (cancel_mono ((jr.commShiftIso (-1 : ℤ)).inv.app W)).1 (Eq.trans ?_ zero_comp.symm)
    exact hom_eq_zero_of_isZero adj hX _
  have := (adj'.homEquiv X V).symm.bijective.comp h
  refine (congrArg Function.Bijective (funext fun f => ?_)).mp this
  exact adj'.homEquiv_counit X V _

variable (hc : ∀ V, IsIso (e.map (α.app V) ≫ adj'.counit.app V))
  (hi : ∀ V, IsZero (js.obj (i.obj V)))

include adj hα hc hi in
/-- The extension `i` from the closed part is fully faithful. -/
theorem bijective_map_closed (V W : Z) : Function.Bijective (i.map : (V ⟶ W) → _) := by
  refine (Function.Bijective.of_comp_iff' (bijective_closed adj adj' α hα (hi V) W) _).1 ?_
  have := hc V
  have h : (fun f : i.obj V ⟶ i.obj W => e.map (f ≫ α.app W) ≫ adj'.counit.app W) ∘ i.map =
      fun f => (e.map (α.app V) ≫ adj'.counit.app V) ≫ f := funext fun f => by
    simp only [Function.comp_apply, Category.assoc]
    rw [α.naturality, Functor.map_comp_assoc]
    exact congrArg (e.map (α.app V) ≫ ·) (adj'.counit_naturality f)
  rw [h]
  exact ⟨fun f g hfg => (cancel_epi _).1 hfg, fun g => ⟨inv _ ≫ g, IsIso.hom_inv_id_assoc _ _⟩⟩

variable [HasZeroObject Z] [Preadditive Z] [HasShift Z ℤ] [∀ n : ℤ, (shiftFunctor Z n).Additive]
  [Pretriangulated Z] [e.CommShift ℤ] [e.IsTriangulated] [HasZeroObject S] [Preadditive S]
  [∀ n : ℤ, (shiftFunctor S n).Additive] [Pretriangulated S] [js.CommShift ℤ] [js.IsTriangulated]
  (hd : ∀ X, IsZero (e.obj X) → IsZero (js.obj X) → IsZero X)

include adj hα hc hi hd in
/-- The objects killed by `js` come from the closed part. -/
theorem nonempty_iso_closed {X : D} (hX : IsZero (js.obj X)) : Nonempty (i.obj (e.obj X) ≅ X) := by
  obtain ⟨f, hf⟩ := (bijective_closed adj adj' α hα hX (e.obj X)).2 (𝟙 _)
  have h : IsIso (e.map f) := by
    have := hc (e.obj X)
    have h : e.map f ≫ (e.map (α.app (e.obj X)) ≫ adj'.counit.app (e.obj X)) = 𝟙 _ := by
      rw [← Functor.map_comp_assoc]
      exact hf
    exact IsIso.of_isIso_fac_right h
  obtain ⟨C, g, δ, hT⟩ := distinguished_cocone_triangle f
  have hC : IsZero C := hd C ((Triangle.isZero₃_iff_isIso₁ _ (e.map_distinguished _ hT)).2 h)
    ((Triangle.isZero₃_iff_isIso₁ _ (js.map_distinguished _ hT)).2
      (isIso_of_source_target_iso_zero _ hX.isoZero (hi _).isoZero))
  have : IsIso f := (Triangle.isZero₃_iff_isIso₁ _ hT).1 hC
  exact ⟨(asIso f).symm⟩

end

end ComplementaryLemmas
