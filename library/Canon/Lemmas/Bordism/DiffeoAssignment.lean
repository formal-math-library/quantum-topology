/-
Symmetric monoidal functors of bordisms with given values on manifolds and diffeomorphisms.
-/
import Canon.Lemmas.Bordism.ComparisonData
import Canon.Lemmas.Bordism.DiffeoFunctor

/-!
# Assignments of morphisms to bordisms

Let `P` be a symmetric monoidal functor of closed oriented one-manifolds and diffeomorphisms.  An
assignment of morphisms between its values to the classes of bordisms is a symmetric monoidal
functor as soon as it respects gluing, disjoint unions and diffeomorphisms and its values on the
cylinder over the circle and on the empty bordism are identities.  Every symmetric monoidal functor
with the value of `P` on the circle is of this form, up to isomorphism.

## Main definitions

* `BordismB.DiffeoFunctor.IsFunctorial P v`: the laws of an assignment.
* `BordismB.DiffeoFunctor.IsFunctorial.functor`: the functor.

## Main results

* `BordismB.DiffeoFunctor.isFunctorial_iff_exists_braided`: an assignment has the laws exactly when
  it is a symmetric monoidal functor.
* `BordismB.DiffeoFunctor.exists_isFunctorial`: every symmetric monoidal functor arises in this way.
-/

noncomputable section

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace BordismB.DiffeoFunctor

open ClosedOrientedManifold

variable {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C] (P : DiffeoFunctor C)

/-- An assignment of morphisms between the values of `P` to classes of bordisms respects gluing,
disjoint unions and diffeomorphisms of the incoming end, and sends the cylinder over the circle and
the empty bordism to identities. -/
structure IsFunctorial
    (v : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) → (P.obj M ⟶ P.obj N)) : Prop where
  map_circle : v (𝟙 circle) = 𝟙 _
  map_empty : v (𝟙 (ClosedOrientedManifold.empty 1)) = 𝟙 _
  map_comp : ∀ {M N L : ClosedOrientedManifold 1} (f : M ⟶ N) (g : N ⟶ L), v (f ≫ g) = v f ≫ v g
  map_sum : ∀ {M N M' N' : ClosedOrientedManifold 1} (f : M ⟶ N) (g : M' ⟶ N'),
    (v f ⊗ₘ v g) ≫ (P.sum N N').hom = (P.sum M M').hom ≫ v (Hom.tensor f g)
  map_diffeo : ∀ {M M' N : ClosedOrientedManifold 1} (d : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ M'.carrier)
    (hd : M.orientation.Preserves M'.orientation d) (g : M' ⟶ N),
    v (Hom.ofDiffeo d hd ≫ g) = P.map d hd ≫ v g

namespace IsFunctorial

variable {P} {v : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) → (P.obj M ⟶ P.obj N)}
  (h : P.IsFunctorial v)

include h

/-- Cylinders go to identities. -/
theorem map_id (M : ClosedOrientedManifold 1) : v (𝟙 M) = 𝟙 _ := by
  have : ConnectedSpace circle.carrier := connectedSpace_circle
  refine induction_on_circles circle (P := fun M ↦ v (𝟙 M) = 𝟙 _) (fun M N d hd hM ↦ ?_)
    h.map_empty (fun N hN ↦ ?_) M
  · have h₁ := h.map_diffeo d.symm (preserves_symm d hd) (𝟙 M)
    rw [hM, Category.comp_id, Category.comp_id] at h₁
    have h₂ := h.map_comp (𝟙 N) (Hom.ofDiffeo d.symm (preserves_symm d hd))
    rw [Category.id_comp, h₁] at h₂
    exact (cancel_mono (P.mapIso d hd).inv).1 (h₂.symm.trans (Category.id_comp _).symm)
  · have h₁ := h.map_sum (𝟙 circle) (𝟙 N)
    rw [h.map_circle, hN, id_tensorHom_id, Category.id_comp] at h₁
    exact (cancel_epi _).1 ((congrArg _ (congrArg v (Hom.id_tensor_id circle N).symm)).trans
      (h₁.symm.trans (Category.comp_id _).symm))

/-- The values on diffeomorphisms are those of `P`. -/
theorem map_ofDiffeo {M N : ClosedOrientedManifold 1} (d : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier)
    (hd : M.orientation.Preserves N.orientation d) : v (Hom.ofDiffeo d hd) = P.map d hd := by
  have h₁ := h.map_diffeo d hd (𝟙 N)
  rwa [h.map_id, Category.comp_id, Category.comp_id] at h₁

/-- The functor. -/
@[simps]
def functor : ClosedOrientedManifold 1 ⥤ C where
  obj := P.obj
  map := v
  map_id := h.map_id
  map_comp := h.map_comp

/-- The functor is symmetric monoidal, with the comparison maps of `P`. -/
theorem exists_braided : ∃ _ : h.functor.Braided,
    (∀ M N, Functor.Monoidal.μIso h.functor M N = P.sum M N) ∧
      Functor.Monoidal.εIso h.functor = P.empty := by
  refine exists_braided_of_comparison h.functor P.sum P.empty (fun f g ↦ h.map_sum f g)
    (fun M N L ↦ ?_) (fun M ↦ ?_) fun M N ↦ ?_
  · exact (congrArg (CategoryStruct.comp _) (congrArg (CategoryStruct.comp _)
      (h.map_ofDiffeo _ _))).trans (P.sum_assoc M N L)
  · exact (congrArg (CategoryStruct.comp _) (congrArg (CategoryStruct.comp _)
      (h.map_ofDiffeo _ _))).trans (P.sum_empty M)
  · exact (congrArg (CategoryStruct.comp _) (h.map_ofDiffeo _ _)).trans (P.sum_comm M N)

end IsFunctorial

variable {P}

/-- Comparisons of a symmetric monoidal functor of bordisms with `P` that respect diffeomorphisms
and disjoint unions make it an assignment of morphisms between the values of `P`. -/
theorem isFunctorial_of_comparison {F : ClosedOrientedManifold 1 ⥤ C} [F.Braided]
    {φ : ∀ M, F.obj M ≅ P.obj M}
    (hφ : ∀ {M N : ClosedOrientedManifold 1} (d : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier)
      (hd : M.orientation.Preserves N.orientation d),
      F.map (Hom.ofDiffeo d hd : M ⟶ N) ≫ (φ N).hom = (φ M).hom ≫ P.map d hd)
    (hμ : ∀ M N, μ F M N ≫ (φ (M.sum N)).hom = ((φ M).hom ⊗ₘ (φ N).hom) ≫ (P.sum M N).hom)
    {v : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) → (P.obj M ⟶ P.obj N)}
    (hv : ∀ {M N : ClosedOrientedManifold 1} (f : M ⟶ N), F.map f ≫ (φ N).hom = (φ M).hom ≫ v f) :
    P.IsFunctorial v := by
  have hid : ∀ M, v (𝟙 M) = 𝟙 _ := fun M ↦ by
    rw [← cancel_epi (φ M).hom, ← hv, F.map_id, Category.id_comp, Category.comp_id]
  have hcomp : ∀ {M N L : ClosedOrientedManifold 1} (f : M ⟶ N) (g : N ⟶ L),
      v (f ≫ g) = v f ≫ v g := fun {M N L} f g ↦ by
    rw [← cancel_epi (φ M).hom, ← hv, ← reassoc_of% hv f, ← hv, F.map_comp, Category.assoc]
  exact
    { map_circle := hid circle
      map_empty := hid (ClosedOrientedManifold.empty 1)
      map_comp := hcomp
      map_sum := fun {M N M' N'} f g ↦ by
        rw [← cancel_epi ((φ M).hom ⊗ₘ (φ M').hom), tensorHom_comp_tensorHom_assoc, ← hv, ← hv,
          ← tensorHom_comp_tensorHom_assoc, ← hμ, μ_natural_assoc, ← reassoc_of% hμ M M']
        exact congrArg _ (hv (Hom.tensor f g))
      map_diffeo := fun {M M' N} d hd g ↦ by
        refine (hcomp _ _).trans (congrArg (· ≫ v g) ((cancel_epi (φ M).hom).1 ?_))
        exact (hv _).symm.trans (hφ d hd) }

/-- **Assignments are symmetric monoidal functors.**  An assignment of morphisms between the values
of `P` has the laws exactly when it is a symmetric monoidal functor up to isomorphisms that respect
diffeomorphisms and disjoint unions. -/
theorem isFunctorial_iff_exists_braided
    {v : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) → (P.obj M ⟶ P.obj N)} : P.IsFunctorial v ↔
      ∃ (F : ClosedOrientedManifold 1 ⥤ C) (_ : F.Braided) (φ : ∀ M, F.obj M ≅ P.obj M),
        (∀ {M N : ClosedOrientedManifold 1} (d : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier)
          (hd : M.orientation.Preserves N.orientation d),
          F.map (Hom.ofDiffeo d hd : M ⟶ N) ≫ (φ N).hom = (φ M).hom ≫ P.map d hd) ∧
        (∀ M N, μ F M N ≫ (φ (M.sum N)).hom = ((φ M).hom ⊗ₘ (φ N).hom) ≫ (P.sum M N).hom) ∧
        ε F ≫ (φ (ClosedOrientedManifold.empty 1)).hom = P.empty.hom ∧
        ∀ {M N : ClosedOrientedManifold 1} (f : M ⟶ N),
          F.map f ≫ (φ N).hom = (φ M).hom ≫ v f := by
  refine ⟨fun h ↦ ?_, fun ⟨F, _, φ, h₁, h₂, _, h₃⟩ ↦ isFunctorial_of_comparison h₁ h₂ h₃⟩
  obtain ⟨_, hμ, hε⟩ := h.exists_braided
  refine ⟨h.functor, inferInstance, fun M ↦ Iso.refl (P.obj M), fun d hd ↦ ?_, fun M N ↦ ?_, ?_,
    fun f ↦ (Category.comp_id _).trans (Category.id_comp _).symm⟩
  · exact (Category.comp_id _).trans ((h.map_ofDiffeo d hd).trans (Category.id_comp _).symm)
  · refine (Category.comp_id _).trans ((congrArg Iso.hom (hμ M N)).trans ?_)
    exact ((congrArg (· ≫ (P.sum M N).hom) (id_tensorHom_id _ _)).trans (Category.id_comp _)).symm
  · exact (Category.comp_id _).trans (congrArg Iso.hom hε)

/-- Comparisons that respect disjoint unions respect pairings. -/
theorem μ_comp_map_comp_η_eq_iff {F : ClosedOrientedManifold 1 ⥤ C} [F.Braided]
    {φ : ∀ M, F.obj M ≅ P.obj M} {M N : ClosedOrientedManifold 1}
    (hμ : μ F M N ≫ (φ (M.sum N)).hom = ((φ M).hom ⊗ₘ (φ N).hom) ≫ (P.sum M N).hom)
    (hε : ε F ≫ (φ (ClosedOrientedManifold.empty 1)).hom = P.empty.hom)
    {f : M.sum N ⟶ ClosedOrientedManifold.empty 1} {g : P.obj (M.sum N) ⟶ P.obj _}
    (hf : F.map f ≫ (φ _).hom = (φ _).hom ≫ g) {p : P.obj M ⊗ P.obj N ⟶ 𝟙_ C} :
    μ F M N ≫ F.map f ≫ η F = ((φ M).hom ⊗ₘ (φ N).hom) ≫ p ↔
      (P.sum M N).hom ≫ g ≫ P.empty.inv = p := by
  have hη : η F = (φ (ClosedOrientedManifold.empty 1)).hom ≫ P.empty.inv := by
    rw [Iso.eq_comp_inv, ← hε]
    exact Functor.Monoidal.η_ε_assoc F _
  have h : μ F M N ≫ F.map f ≫ η F =
      ((φ M).hom ⊗ₘ (φ N).hom) ≫ (P.sum M N).hom ≫ g ≫ P.empty.inv := by
    rw [hη, reassoc_of% hf, reassoc_of% hμ]
  rw [h, cancel_epi]

variable (P) in
/-- **Symmetric monoidal functors are assignments.**  A symmetric monoidal functor of bordisms with
the value of `P` on the circle is isomorphic, as a symmetric monoidal functor, to the one given by
an assignment of morphisms between the values of `P`. -/
theorem exists_isFunctorial (F : ClosedOrientedManifold 1 ⥤ C) [F.Braided]
    (i : F.obj circle ≅ P.obj circle) :
    ∃ (v : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) → (P.obj M ⟶ P.obj N))
      (h : P.IsFunctorial v) (φ : F ≅ h.functor), φ.app circle = i ∧
        ε F ≫ φ.hom.app (ClosedOrientedManifold.empty 1) = P.empty.hom ∧
        ∀ M N, μ F M N ≫ φ.hom.app (M.sum N) = (φ.hom.app M ⊗ₘ φ.hom.app N) ≫ (P.sum M N).hom := by
  obtain ⟨φ, hφ, h₁, h₀, hμ⟩ := exists_comparison (P := P) i
  have hμ' : ∀ M N, μ F M N ≫ (φ (M.sum N)).hom = ((φ M).hom ⊗ₘ (φ N).hom) ≫ (P.sum M N).hom :=
    fun M N ↦ by
      rw [hμ]
      exact μ_union (φ M) (φ N)
  have hv : ∀ {M N : ClosedOrientedManifold 1} (f : M ⟶ N),
      F.map f ≫ (φ N).hom = (φ M).hom ≫ (φ M).inv ≫ F.map f ≫ (φ N).hom :=
    fun f ↦ (Iso.hom_inv_id_assoc _ _).symm
  refine ⟨_, isFunctorial_of_comparison hφ hμ' hv, NatIso.ofComponents φ hv, h₁, ?_, hμ'⟩
  exact (congrArg (fun i ↦ ε F ≫ Iso.hom i) h₀).trans (Functor.Monoidal.ε_η_assoc F P.empty.hom)

end BordismB.DiffeoFunctor
