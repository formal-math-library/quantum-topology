/-
The graph functor that lives on the cobordisms without points.
-/
import Canon.DGGPR.GraphFunctor
import Canon.Lemmas.DGGPR.EmptyCobordism
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# The theory of the cobordisms without points

A line for a surface without points and zero for the other surfaces; a decorated cobordism without
points is the identity of lines and every other cobordism is zero.  It is a symmetric monoidal
functor on decorated cobordisms in which the vectors of cobordisms span and only zero is killed by
all cobordisms, and it sees no manifold.

## Main results

* `DGGPR.EmptyTheory.isGraphFunctor`, `DGGPR.EmptyTheory.span_eq_top`,
  `DGGPR.EmptyTheory.eq_zero_of_forall`, `DGGPR.EmptyTheory.map_eq_zero`.
-/

open scoped Manifold ContDiff TensorProduct
open BordismB CategoryTheory MonoidalCategory

noncomputable section

universe v u

namespace DGGPR.EmptyTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' S'' : DecoratedSurface C}

/-- The functions on the proofs that a surface has no point: a line or zero. -/
abbrev Space (S : DecoratedSurface C) : Type := PLift (IsEmpty S.surface.carrier) → ℂ

/-- A cobordism without points starts at a surface without points. -/
theorem isEmpty_in (M : DecoratedCobordism S S') (h : IsEmpty M.toBordismB.carrier) :
    IsEmpty S.surface.carrier :=
  ⟨fun s => h.false (M.toBordismB.inEnd s)⟩

/-- A cobordism without points ends at a surface without points. -/
theorem isEmpty_out (M : DecoratedCobordism S S') (h : IsEmpty M.toBordismB.carrier) :
    IsEmpty S'.surface.carrier :=
  ⟨fun s => h.false (M.toBordismB.outEnd s)⟩

open Classical in
/-- The linear map of a cobordism. -/
def linMap (M : DecoratedCobordism S S') : Space S →ₗ[ℂ] Space S' where
  toFun f _ := if h : IsEmpty M.toBordismB.carrier then f ⟨isEmpty_in M h⟩ else 0
  map_add' f g := by funext _; dsimp; split_ifs <;> simp
  map_smul' c f := by funext _; dsimp; split_ifs <;> simp

/-- The map of a cobordism without points transports the value. -/
theorem linMap_of_isEmpty (M : DecoratedCobordism S S') (h : IsEmpty M.toBordismB.carrier)
    (f : Space S) (hS : PLift (IsEmpty S.surface.carrier))
    (hS' : PLift (IsEmpty S'.surface.carrier)) : linMap M f hS' = f hS := by
  simp [linMap, dif_pos h]

/-- The map of a cobordism with a point is zero. -/
theorem linMap_of_not_isEmpty (M : DecoratedCobordism S S')
    (h : ¬ IsEmpty M.toBordismB.carrier) (f : Space S) : linMap M f = 0 := by
  funext hS'
  simp [linMap, dif_neg h]

/-- On a mapping cylinder the map transports the value. -/
theorem linMap_of_isMappingCylinder {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier}
    {M : DecoratedCobordism S S'} (h : M.IsMappingCylinder f) (x : Space S)
    (hS : PLift (IsEmpty S.surface.carrier)) (hS' : PLift (IsEmpty S'.surface.carrier)) :
    linMap M x hS' = x hS := by
  obtain ⟨ψ, -⟩ := h
  exact linMap_of_isEmpty M ⟨fun w => hS'.down.false (ψ w).2⟩ x hS hS'

open Classical in
/-- The product of the values of two functions, with its inverse. -/
def tensor (S S' : DecoratedSurface C) : Space S ⊗[ℂ] Space S' ≃ₗ[ℂ] Space (S.sum S') :=
  LinearEquiv.ofLinearMap
    (TensorProduct.lift (LinearMap.mk₂ ℂ
      (fun (f : Space S) (g : Space S') (h : PLift (IsEmpty (S.sum S').surface.carrier)) =>
        f ⟨⟨fun s => h.down.false (Sum.inl s)⟩⟩ * g ⟨⟨fun s => h.down.false (Sum.inr s)⟩⟩)
      (fun f f' g => by funext h; simp [add_mul])
      (fun c f g => by funext h; simp [mul_assoc])
      (fun f g g' => by funext h; simp [mul_add])
      (fun c f g => by funext h; simp [mul_left_comm])))
    { toFun := fun φ =>
        if h : IsEmpty (S.sum S').surface.carrier then
          φ ⟨h⟩ • ((fun _ => 1) ⊗ₜ[ℂ] (fun _ => 1))
        else 0
      map_add' := fun φ ψ => by split_ifs <;> simp [add_smul]
      map_smul' := fun c φ => by split_ifs <;> simp [mul_smul] }
    (by
      refine LinearMap.ext fun φ => ?_
      funext ⟨h⟩
      simp [dif_pos h])
    (by
      refine TensorProduct.ext' fun f g => ?_
      by_cases h : IsEmpty (S.sum S').surface.carrier
      · have h₁ : IsEmpty S.surface.carrier := ⟨fun s => h.false (Sum.inl s)⟩
        have h₂ : IsEmpty S'.surface.carrier := ⟨fun s => h.false (Sum.inr s)⟩
        have hf : f = f ⟨h₁⟩ • fun _ => (1 : ℂ) := by funext _; simp
        have hg : g = g ⟨h₂⟩ • fun _ => (1 : ℂ) := by funext _; simp
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
          TensorProduct.lift.tmul, LinearMap.mk₂_apply, dif_pos h, LinearMap.id_coe, id_eq]
        conv_rhs => rw [hf, hg]
        rw [TensorProduct.smul_tmul_smul]
      · have h0 : f ⊗ₜ[ℂ] g = 0 := by
          by_cases h₁ : IsEmpty S.surface.carrier
          · have hg : g = 0 := funext fun h₂ =>
              absurd (⟨fun x => x.elim h₁.false h₂.down.false⟩ :
                IsEmpty (S.sum S').surface.carrier) h
            rw [hg, TensorProduct.tmul_zero]
          · have hf : f = 0 := funext fun h₁' => absurd h₁'.down h₁
            rw [hf, TensorProduct.zero_tmul]
        simp [dif_neg h, h0])

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A pure tensor goes to the product of the values. -/
theorem tensor_tmul (S S' : DecoratedSurface C) (f : Space S) (g : Space S')
    (h : PLift (IsEmpty (S.sum S').surface.carrier)) (h₁ : PLift (IsEmpty S.surface.carrier))
    (h₂ : PLift (IsEmpty S'.surface.carrier)) : tensor S S' (f ⊗ₜ[ℂ] g) h = f h₁ * g h₂ := by
  simp [tensor]

/-- Diffeomorphic cobordisms have the same map. -/
theorem linMap_congr (M M' : DecoratedCobordism S S')
    (ψ : M.toBordismB.carrier → M'.toBordismB.carrier)
    (hψ : Function.Surjective ψ) (f : Space S) : linMap M f = linMap M' f := by
  by_cases hM : IsEmpty M.toBordismB.carrier
  · have hM' : IsEmpty M'.toBordismB.carrier :=
      ⟨fun x => let ⟨w, _⟩ := hψ x; hM.false w⟩
    funext h
    rw [linMap_of_isEmpty M hM f ⟨isEmpty_in M hM⟩ h,
      linMap_of_isEmpty M' hM' f ⟨isEmpty_in M hM⟩ h]
  · rw [linMap_of_not_isEmpty M hM, linMap_of_not_isEmpty M' fun h =>
      hM ⟨fun x => h.false (ψ x)⟩]

/-- Gluings compose the maps. -/
theorem linMap_gluing {M₁ : DecoratedCobordism S S'} {M₂ : DecoratedCobordism S' S''}
    {X : DecoratedCobordism S S''} (h : M₁.IsGluing M₂ X) (f : Space S) :
    linMap X f = linMap M₂ (linMap M₁ f) := by
  obtain ⟨j₁, j₂, hg, -⟩ := h
  by_cases h₁ : IsEmpty M₁.toBordismB.carrier
  · by_cases h₂ : IsEmpty M₂.toBordismB.carrier
    · have hX : IsEmpty X.toBordismB.carrier := ⟨fun x => by
        rcases (hg.2.2.1.1 ▸ Set.mem_univ x :
          x ∈ Set.range j₁ ∪ Set.range j₂) with ⟨w, -⟩ | ⟨w, -⟩
        · exact h₁.false w
        · exact h₂.false w⟩
      funext h''
      rw [linMap_of_isEmpty X hX f ⟨isEmpty_in M₁ h₁⟩,
        linMap_of_isEmpty M₂ h₂ _ ⟨isEmpty_in M₂ h₂⟩,
        linMap_of_isEmpty M₁ h₁ f ⟨isEmpty_in M₁ h₁⟩]
    · rw [linMap_of_not_isEmpty X (fun h => h₂ ⟨fun w => h.false (j₂ w)⟩),
        linMap_of_not_isEmpty M₂ h₂]
  · rw [linMap_of_not_isEmpty X (fun h => h₁ ⟨fun w => h.false (j₁ w)⟩),
      linMap_of_not_isEmpty M₁ h₁, map_zero]

/-- Disjoint unions tensor the maps. -/
theorem linMap_sum {T T' : DecoratedSurface C} {M : DecoratedCobordism S T}
    {M' : DecoratedCobordism S' T'} {X : DecoratedCobordism (S.sum S') (T.sum T')}
    (h : M.IsDisjointUnion M' X) (x : Space S) (y : Space S') :
    tensor T T' (linMap M x ⊗ₜ[ℂ] linMap M' y) = linMap X (tensor S S' (x ⊗ₜ[ℂ] y)) := by
  obtain ⟨ψ, -⟩ := h
  funext h
  have h₁ : IsEmpty T.surface.carrier := ⟨fun s => h.down.false (Sum.inl s)⟩
  have h₂ : IsEmpty T'.surface.carrier := ⟨fun s => h.down.false (Sum.inr s)⟩
  rw [tensor_tmul _ _ _ _ h ⟨h₁⟩ ⟨h₂⟩]
  by_cases hM : IsEmpty M.toBordismB.carrier
  · by_cases hM' : IsEmpty M'.toBordismB.carrier
    · have hX : IsEmpty X.toBordismB.carrier :=
        ⟨fun w => Sum.elim hM.false hM'.false (ψ.symm w)⟩
      rw [linMap_of_isEmpty X hX _ ⟨isEmpty_in X hX⟩,
        tensor_tmul _ _ _ _ _ ⟨isEmpty_in M hM⟩ ⟨isEmpty_in M' hM'⟩,
        linMap_of_isEmpty M hM x ⟨isEmpty_in M hM⟩, linMap_of_isEmpty M' hM' y ⟨isEmpty_in M' hM'⟩]
    · rw [linMap_of_not_isEmpty X (fun h => hM' ⟨fun w => h.false (ψ (Sum.inr w))⟩),
        linMap_of_not_isEmpty M' hM']
      simp
  · rw [linMap_of_not_isEmpty X (fun h => hM ⟨fun w => h.false (ψ (Sum.inl w))⟩),
      linMap_of_not_isEmpty M hM]
    simp

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The products are associative. -/
theorem tensor_assoc (S S' S'' : DecoratedSurface C) (x : Space S) (y : Space S') (z : Space S'')
    (hin : IsEmpty ((S.sum S').sum S'').surface.carrier)
    (h : PLift (IsEmpty (S.sum (S'.sum S'')).surface.carrier)) :
    tensor (S.sum S') S'' (tensor S S' (x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z) ⟨hin⟩ =
      tensor S (S'.sum S'') (x ⊗ₜ[ℂ] tensor S' S'' (y ⊗ₜ[ℂ] z)) h := by
  have h₁ : IsEmpty S.surface.carrier := ⟨fun s => h.down.false (Sum.inl s)⟩
  have h₂ : IsEmpty S'.surface.carrier := ⟨fun s => h.down.false (Sum.inr (Sum.inl s))⟩
  have h₃ : IsEmpty S''.surface.carrier := ⟨fun s => h.down.false (Sum.inr (Sum.inr s))⟩
  have h₁₂ : IsEmpty (S.sum S').surface.carrier := ⟨fun x => x.elim h₁.false h₂.false⟩
  have h₂₃ : IsEmpty (S'.sum S'').surface.carrier := ⟨fun x => x.elim h₂.false h₃.false⟩
  rw [tensor_tmul _ _ _ _ ⟨hin⟩ ⟨h₁₂⟩ ⟨h₃⟩, tensor_tmul _ _ _ _ ⟨h₁₂⟩ ⟨h₁⟩ ⟨h₂⟩,
    tensor_tmul _ _ _ _ h ⟨h₁⟩ ⟨h₂₃⟩, tensor_tmul _ _ _ _ ⟨h₂₃⟩ ⟨h₂⟩ ⟨h₃⟩, mul_assoc]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The products are commutative. -/
theorem tensor_comm (S S' : DecoratedSurface C) (x : Space S) (y : Space S')
    (hin : IsEmpty (S.sum S').surface.carrier)
    (h : PLift (IsEmpty (S'.sum S).surface.carrier)) :
    tensor S S' (x ⊗ₜ[ℂ] y) ⟨hin⟩ = tensor S' S (y ⊗ₜ[ℂ] x) h := by
  have h₁ : IsEmpty S.surface.carrier := ⟨fun s => h.down.false (Sum.inr s)⟩
  have h₂ : IsEmpty S'.surface.carrier := ⟨fun s => h.down.false (Sum.inl s)⟩
  rw [tensor_tmul _ _ _ _ ⟨hin⟩ ⟨h₁⟩ ⟨h₂⟩, tensor_tmul _ _ _ _ h ⟨h₂⟩ ⟨h₁⟩, mul_comm]

/-- The space of a surface. -/
def obj (S : DecoratedSurface C) : ModuleCat.{0} ℂ := ModuleCat.of ℂ (Space S)

/-- The map of a cobordism. -/
def map (M : DecoratedCobordism S S') : obj S ⟶ obj S' := ModuleCat.ofHom (linMap M)

/-- The isomorphism of a disjoint union. -/
def mul (S S' : DecoratedSurface C) : obj S ⊗ obj S' ≅ obj (S.sum S') :=
  (tensor S S').toModuleIso

/-- The isomorphism of the empty surface. -/
def unit : 𝟙_ (ModuleCat.{0} ℂ) ≅ obj (DecoratedSurface.empty : DecoratedSurface C) :=
  LinearEquiv.toModuleIso
    { toFun := fun z _ => z
      invFun := fun f => f ⟨inferInstance⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The theory of the cobordisms without points is a symmetric monoidal functor. -/
theorem isGraphFunctor : IsGraphFunctor (C := C) obj map mul unit where
  map_congr := by
    rintro S T M M' ⟨ψ, -⟩
    exact ModuleCat.hom_ext (LinearMap.ext fun f => linMap_congr M M' ψ ψ.surjective f)
  map_id S I hI := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    funext h
    exact linMap_of_isMappingCylinder hI x h h
  map_comp M₁ M₂ X hX := ModuleCat.hom_ext (LinearMap.ext fun f => linMap_gluing hX f)
  μ_natural M M' X hX := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro x y
    exact linMap_sum hX x y
  associativity S T U A hA := by
    apply ModuleCat.MonoidalCategory.tensor_ext₃'
    intro x y z
    funext h
    have hin : IsEmpty ((S.sum T).sum U).surface.carrier :=
      ⟨fun w => by rcases w with (w | w) | w
                   exacts [h.down.false (Sum.inl w), h.down.false (Sum.inr (Sum.inl w)),
                     h.down.false (Sum.inr (Sum.inr w))]⟩
    exact (linMap_of_isMappingCylinder hA _ ⟨hin⟩ h).trans (tensor_assoc S T U x y z hin h)
  left_unitality S L hL := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro v x
    funext h
    have hin : IsEmpty (DecoratedSurface.empty.sum S).surface.carrier :=
      ⟨fun w => Sum.elim isEmptyElim h.down.false w⟩
    refine Eq.trans ?_ (linMap_of_isMappingCylinder hL _ ⟨hin⟩ h).symm
    exact (tensor_tmul DecoratedSurface.empty S (fun _ => v) x ⟨hin⟩ ⟨inferInstance⟩ h).symm
  right_unitality S R hR := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro x v
    funext h
    have hin : IsEmpty (S.sum DecoratedSurface.empty).surface.carrier :=
      ⟨fun w => Sum.elim h.down.false isEmptyElim w⟩
    refine Eq.trans ?_ (linMap_of_isMappingCylinder hR _ ⟨hin⟩ h).symm
    exact (mul_comm _ _).trans
      (tensor_tmul S DecoratedSurface.empty x (fun _ => v) ⟨hin⟩ h ⟨inferInstance⟩).symm
  braided S T B hB := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro x y
    funext h
    have hin : IsEmpty (S.sum T).surface.carrier :=
      ⟨fun w => Sum.elim (fun s => h.down.false (Sum.inr s)) (fun t => h.down.false (Sum.inl t)) w⟩
    exact (linMap_of_isMappingCylinder hB _ ⟨hin⟩ h).trans (tensor_comm S T x y hin h)

/-- The vectors of the cobordisms out of the empty surface span. -/
theorem span_eq_top (S : DecoratedSurface C) : Submodule.span ℂ (Set.range fun
    M : DecoratedCobordism DecoratedSurface.empty S => (unit.hom ≫ map M).hom (1 : ℂ)) = ⊤ := by
  refine eq_top_iff.2 fun f _ => ?_
  by_cases hS : IsEmpty S.surface.carrier
  · let M := DecoratedCobordism.ofIsEmpty (DecoratedSurface.empty : DecoratedSurface C) S 0
    have hf : f = f ⟨hS⟩ • (unit.hom ≫ map M).hom (1 : ℂ) := by
      funext h
      exact ((congrArg (f ⟨hS⟩ * ·) (linMap_of_isEmpty M inferInstance (fun _ => (1 : ℂ))
        ⟨inferInstance⟩ h)).trans (mul_one _)).symm
    rw [hf]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨M, rfl⟩)
  · rw [show f = 0 from funext fun h => absurd h.down hS]
    exact Submodule.zero_mem _

/-- Only zero is killed by all cobordisms into the empty surface. -/
theorem eq_zero_of_forall (S : DecoratedSurface C) (x : obj S)
    (h : ∀ N : DecoratedCobordism S DecoratedSurface.empty, (map N).hom x = 0) : x = 0 := by
  funext hS
  have := hS.down
  exact (linMap_of_isEmpty (DecoratedCobordism.ofIsEmpty S DecoratedSurface.empty 0) inferInstance
    x hS ⟨inferInstance⟩).symm.trans
      (congrFun (h (DecoratedCobordism.ofIsEmpty S DecoratedSurface.empty 0)) ⟨inferInstance⟩)

/-- A cobordism with a point has the map zero. -/
theorem map_eq_zero (M : DecoratedCobordism S S') [Nonempty M.toBordismB.carrier] : map M = 0 :=
  ModuleCat.hom_ext (LinearMap.ext fun f =>
    linMap_of_not_isEmpty M (not_isEmpty_iff.2 ‹Nonempty M.toBordismB.carrier›) f)

end DGGPR.EmptyTheory

end
