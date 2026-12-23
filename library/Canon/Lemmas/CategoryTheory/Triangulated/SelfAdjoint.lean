import Canon.Lemmas.CategoryTheory.Triangulated.OpExact

/-!
# Contravariant functors that are adjoint to themselves

Let `D` be a contravariant functor on a triangulated category that is adjoint to itself: the
morphisms `K ⟶ D L` are the morphisms `L ⟶ D K`. So there are natural morphisms `K ⟶ D (D K)`. They
are isomorphisms, if some objects are not isomorphic to their sums with nonzero objects.

## Main results

* `CategoryTheory.Functor.isIso_unit_of_iso`: the case of an object `K` that is isomorphic to
  `D (D K)`.
* `CategoryTheory.Functor.isIso_counit_of_biprod`: the case of a triangulated subcategory.
-/

open CategoryTheory Limits Pretriangulated Opposite

namespace CategoryTheory.Functor

variable {𝒯 : Type*} [Category* 𝒯] [Preadditive 𝒯] [HasZeroObject 𝒯] [HasShift 𝒯 ℤ]
  [∀ n : ℤ, (shiftFunctor 𝒯 n).Additive] [Pretriangulated 𝒯] {D : 𝒯ᵒᵖ ⥤ 𝒯}
  (adj : D.rightOp ⊣ D)

/-- The object `D K` is a direct summand of `D (D (D K))`. -/
theorem exists_distinguished_unit (K : 𝒯) : ∃ (C : 𝒯) (f : _ ⟶ C),
    Triangle.mk (adj.unit.app (D.obj (op K))) f 0 ∈ distTriang 𝒯 := by
  obtain ⟨C, f, g, hT⟩ := distinguished_cocone_triangle (adj.unit.app (D.obj (op K)))
  have : Mono (adj.unit.app (D.obj (op K))) :=
    (SplitMono.mk _ (adj.right_triangle_components (op K))).mono
  obtain rfl : g = 0 := (Triangle.mor₃_eq_zero_iff_mono₁ _ hT).2 this
  exact ⟨C, f, hT⟩

/-- If `K` is isomorphic to `D (D K)`, and not isomorphic to its sum with a nonzero object, then the
natural morphism `K ⟶ D (D K)` is an isomorphism. -/
theorem isIso_unit_of_iso {K : 𝒯} (e : K ≅ D.obj (op (D.obj (op K))))
    (hK : ∀ C, Nonempty (K ≅ K ⊞ C) → IsZero C) : IsIso (adj.unit.app K) := by
  obtain ⟨C, f, hT⟩ := exists_distinguished_unit adj (D.obj (op K))
  obtain ⟨u, -, -⟩ := exists_iso_binaryBiproduct_of_distTriang _ hT rfl
  have := (Triangle.isZero₃_iff_isIso₁ _ hT).1 (hK C
    ⟨e ≪≫ D.mapIso (D.mapIso e.op).op ≪≫ u ≪≫ biprod.mapIso e.symm (Iso.refl C)⟩)
  exact (NatTrans.isIso_app_iff_of_iso adj.unit e).2 this

variable [D.IsOpExact] {P : ObjectProperty 𝒯} [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]

/-- Let `D` preserve a triangulated subcategory, and detect zero there. If `D K` is isomorphic to
`D (D (D K))` up to direct summands that are zero, the natural morphisms are isomorphisms. -/
theorem isIso_counit_of_biprod (hP : ∀ K, P K → P (D.obj (op K)))
    (h₁ : ∀ K C, P K → P C →
      Nonempty (D.obj (op (D.obj (op (D.obj (op K))))) ≅ D.obj (op K) ⊞ C) → IsZero C)
    (h₂ : ∀ C, P C → IsZero (D.obj (op C)) → IsZero C) {K : 𝒯} (hK : P K) :
    IsIso (adj.counit.app (op K)) := by
  have hu : IsIso (adj.unit.app (D.obj (op K))) := by
    obtain ⟨C, f, hT⟩ := exists_distinguished_unit adj K
    obtain ⟨u, -, -⟩ := exists_iso_binaryBiproduct_of_distTriang _ hT rfl
    exact (Triangle.isZero₃_iff_isIso₁ _ hT).1 (h₁ K C hK
      (P.ext_of_isTriangulatedClosed₃ _ hT (hP _ hK) (hP _ (hP _ (hP _ hK)))) ⟨u⟩)
  have hc : IsIso (D.map (adj.counit.app (op K))) := by
    have h : adj.unit.app (D.obj (op K)) ≫ D.map (adj.counit.app (op K)) = 𝟙 _ :=
      adj.right_triangle_components (op K)
    have : IsIso (adj.unit.app (D.obj (op K)) ≫ D.map (adj.counit.app (op K))) :=
      h.symm ▸ inferInstance
    exact .of_isIso_comp_left (adj.unit.app (D.obj (op K))) _
  obtain ⟨C, f, g, hT⟩ := distinguished_cocone_triangle (adj.counit.app (op K)).unop
  exact (isIso_unop_iff _).1 ((Triangle.isZero₃_iff_isIso₁ _ hT).1 (h₂ C
    (P.ext_of_isTriangulatedClosed₃ _ hT hK (hP _ (hP _ hK)))
      ((D.isZero_obj₃_iff_isIso_map hT).2 hc)))

end CategoryTheory.Functor
