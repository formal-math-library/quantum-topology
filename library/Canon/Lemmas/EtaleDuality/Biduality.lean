import Canon.Lemmas.CategoryTheory.Triangulated.OpExact

/-!
# Descent of biduality along a functor

Let `D` be an exact functor from `𝒯ᵒᵖ` to `𝒯` with natural morphisms `K ⟶ D (D K)`, a duality,
and let `R` be a functor to a triangulated category `𝒮` with a duality `E`, such that `R (D K)` is
isomorphic to a shift of `E (R K)`. If the objects of `𝒮` are reflexive, then so are the objects `K`
of `𝒯`, as long as `R` detects zero among the cones of the morphisms `K ⟶ D (D K)`. The isomorphisms
between `R (D K)` and the shift of `E (R K)` need not be natural. Instead no object of `𝒮` may be
isomorphic to its sum with a nonzero object.

## Main results

* `EtaleDuality.isIso_of_dual`: the theorem.
-/

open CategoryTheory Limits Pretriangulated Opposite

namespace EtaleDuality

variable {𝒯 𝒮 : Type*} [Category* 𝒯] [Category* 𝒮] [Preadditive 𝒯] [Preadditive 𝒮]
  [HasZeroObject 𝒯] [HasZeroObject 𝒮] [HasShift 𝒯 ℤ] [HasShift 𝒮 ℤ]
  [∀ n : ℤ, (shiftFunctor 𝒯 n).Additive] [∀ n : ℤ, (shiftFunctor 𝒮 n).Additive]
  [Pretriangulated 𝒯] [Pretriangulated 𝒮] {D : 𝒯ᵒᵖ ⥤ 𝒯} [D.IsOpExact] {E : 𝒮ᵒᵖ ⥤ 𝒮}
  [E.IsOpExact] (R : 𝒯 ⥤ 𝒮) [R.CommShift ℤ] [R.IsTriangulated] (m : ℤ)

/-- **Descent of biduality**: an object `K` of `𝒯` is reflexive for a duality `D` if the objects of
`𝒮` are for a duality `E`, the functor `R` from `𝒯` to `𝒮` takes duals to duals up to a shift, and
it detects zero among the cones of the morphisms `K ⟶ D (D K)`. -/
theorem isIso_of_dual (η : 𝟭 𝒯 ⟶ D.rightOp ⋙ D)
    (hη : ∀ K, η.app (D.obj (op K)) ≫ D.map (η.app K).op = 𝟙 _)
    (e : ∀ K, Nonempty (R.obj (D.obj (op K)) ≅ (E.obj (op (R.obj K)))⟦m⟧))
    (hE : ∀ N, Nonempty (N ≅ E.obj (op (E.obj (op N)))))
    (hS : ∀ A C : 𝒮, Nonempty (A ≅ A ⊞ C) → IsZero C)
    (hR : ∀ {K C : 𝒯} (f : D.obj (op (D.obj (op K))) ⟶ C) (g : C ⟶ K⟦(1 : ℤ)⟧),
      Triangle.mk (η.app K) f g ∈ distTriang 𝒯 → IsZero (R.obj C) → IsZero C) (K : 𝒯) :
    IsIso (η.app K) := by
  have h₁ : IsIso (η.app (D.obj (op K))) := by
    obtain ⟨C, f, g, hT⟩ := distinguished_cocone_triangle (η.app (D.obj (op K)))
    have : Mono (η.app (D.obj (op K))) := (SplitMono.mk _ (hη K)).mono
    have hg : g = 0 := (Triangle.mor₃_eq_zero_iff_mono₁ _ hT).2 this
    refine (Triangle.isZero₃_iff_isIso₁ _ hT).1 (hR f g hT (hS (R.obj (D.obj (op K))) _ ?_))
    obtain ⟨a⟩ := e K
    obtain ⟨b⟩ := e (D.obj (op K))
    obtain ⟨c⟩ := e (D.obj (op (D.obj (op K))))
    obtain ⟨d⟩ := hE (R.obj (D.obj (op K)))
    obtain ⟨u, -, -⟩ := exists_iso_binaryBiproduct_of_distTriang _ (R.map_distinguished _ hT) (by
      subst hg
      exact (congrArg (· ≫ _) (R.map_zero _ _)).trans zero_comp)
    obtain ⟨v⟩ := E.nonempty_obj_shift_iso (E.obj (op (R.obj (D.obj (op K))))) m (-m) (by lia)
    exact ⟨d ≪≫ ((shiftFunctorCompIsoId 𝒮 (-m) m (neg_add_cancel m)).symm.app _ ≪≫
      (shiftFunctor 𝒮 m).mapIso (v.symm ≪≫ E.mapIso b.op)) ≪≫ c.symm ≪≫ u⟩
  have h₂ : IsIso (D.map (η.app K).op) := by
    have : IsIso (η.app (D.obj (op K)) ≫ D.map (η.app K).op) := (hη K).symm ▸ inferInstance
    exact .of_isIso_comp_left (η.app (D.obj (op K))) _
  obtain ⟨C, f, g, hT⟩ := distinguished_cocone_triangle (η.app K)
  have h₃ : IsZero (D.obj (op C)) := (D.isZero_obj₃_iff_isIso_map hT).2 h₂
  refine (Triangle.isZero₃_iff_isIso₁ _ hT).1 (hR f g hT ?_)
  obtain ⟨a⟩ := e C
  obtain ⟨d⟩ := hE (R.obj C)
  have h₄ : IsZero (E.obj (op (R.obj C))) := by
    have := (R.map_isZero h₃).of_iso a.symm
    exact ((shiftFunctor 𝒮 (-m)).map_isZero this).of_iso
      ((shiftFunctorCompIsoId 𝒮 m (-m) (add_neg_cancel m)).symm.app _)
  exact (E.map_isZero h₄.op).of_iso d

end EtaleDuality
