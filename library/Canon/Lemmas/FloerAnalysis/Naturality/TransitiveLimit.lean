/-
Transitive systems of modules as functors, and their modules as limits.
-/
import Canon.FloerAnalysis.Naturality.System
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.CodiscreteCategory

/-!
# Transitive systems and their limits

A transitive system of modules is a functor from the category with the indices as objects and one
morphism between any two of them.  The module of the system, its compatible families, is isomorphic
to each of the modules by the projection.  It is the inverse limit of the system and also its direct
limit (Juhász, Thurston and Zemke, p. 5).

## Main results

* `FloerAnalysis.isTransitiveSystem_iff_functor`: transitive systems are functors.
* `FloerAnalysis.IsTransitiveSystem.bijective_compatibleFamilies_apply`: the projections.
* `FloerAnalysis.existsUnique_compatibleFamilies_lift`: the inverse limit.
* `FloerAnalysis.IsTransitiveSystem.existsUnique_compatibleFamilies_desc`: the direct limit.
-/

open CategoryTheory

universe u v w

namespace FloerAnalysis

/-- **A transitive system is a functor** from the category with exactly one morphism between any two
indices: isomorphisms `π α β` form a transitive system exactly if they are the values of one. -/
theorem isTransitiveSystem_iff_functor {R : Type u} [Ring R] {ι : Type w} {G : ι → Type v}
    [∀ α, AddCommGroup (G α)] [∀ α, Module R (G α)] (π : ∀ α β, G α ≃ₗ[R] G β) :
    IsTransitiveSystem π ↔ ∃ (F : Codiscrete ι ⥤ ModuleCat.{v} R)
      (e : ∀ α, F.obj ⟨α⟩ ≅ ModuleCat.of R (G α)), ∀ α β (f : Codiscrete.mk α ⟶ Codiscrete.mk β),
        F.map f ≫ (e β).hom = (e α).hom ≫ (π α β).toModuleIso.hom := by
  constructor
  · intro h
    refine ⟨{
      obj α := ModuleCat.of R (G α.as)
      map {α β} _ := (π α.as β.as).toModuleIso.hom
      map_id α := ?_
      map_comp {α β γ} _ _ := ?_ }, fun α => Iso.refl _, fun α β f => ?_⟩
    · exact congrArg (fun e => e.toModuleIso.hom) (h.1 α.as)
    · exact congrArg (fun e => e.toModuleIso.hom) (h.2 α.as β.as γ.as).symm
    · rfl
  · rintro ⟨F, e, he⟩
    have hπ : ∀ α β, (π α β).toModuleIso.hom = (e α).inv ≫ F.map default ≫ (e β).hom :=
      fun α β => ((Iso.inv_comp_eq _).2 (he α β default)).symm
    refine ⟨fun α => ?_, fun α β γ => ?_⟩
    · refine LinearEquiv.toLinearMap_injective (congrArg ModuleCat.Hom.hom (?_ :
        (π α α).toModuleIso.hom = 𝟙 _))
      rw [hπ α α, Codiscrete.eq_id default, F.map_id, Category.id_comp, Iso.inv_hom_id]
    · refine LinearEquiv.toLinearMap_injective (congrArg ModuleCat.Hom.hom (?_ :
        (π α β).toModuleIso.hom ≫ (π β γ).toModuleIso.hom = (π α γ).toModuleIso.hom))
      rw [hπ α β, hπ β γ, hπ α γ, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
        ← F.map_comp_assoc]
      rfl

variable {R : Type*} [Semiring R] {ι : Type*} {G : ι → Type*} [∀ α, AddCommMonoid (G α)]
  [∀ α, Module R (G α)] {π : ∀ α β, G α ≃ₗ[R] G β} {M : Type*} [AddCommMonoid M] [Module R M]

/-- **The module of a transitive system is isomorphic to each member** by the projection. -/
theorem IsTransitiveSystem.bijective_compatibleFamilies_apply (h : IsTransitiveSystem π) (α : ι) :
    Function.Bijective fun x : compatibleFamilies π => x.1 α := by
  refine ⟨fun x y hxy => Subtype.ext (funext fun β => ?_), fun v =>
    ⟨⟨fun β => π α β v, fun β γ => LinearEquiv.congr_fun (h.2 α β γ) v⟩,
      LinearEquiv.congr_fun (h.1 α) v⟩⟩
  exact (x.2 α β).symm.trans ((congrArg (π α β) hxy).trans (y.2 α β))

/-- **The module of a system is the inverse limit**: linear maps into the members that agree along
the isomorphisms come from exactly one linear map into it. -/
theorem existsUnique_compatibleFamilies_lift (g : ∀ α, M →ₗ[R] G α)
    (hg : ∀ α β v, π α β (g α v) = g β v) :
    ∃! L : M →ₗ[R] compatibleFamilies π, ∀ v α, (L v).1 α = g α v := by
  refine ⟨(LinearMap.pi g).codRestrict _ fun v α β => hg α β v, fun _ _ => rfl, fun L hL => ?_⟩
  exact LinearMap.ext fun v => Subtype.ext (funext fun α => hL v α)

/-- **The module of a transitive system is the direct limit**, with the inverses `i α` of the
projections: linear maps out of the members that agree along the isomorphisms come from exactly one
linear map out of it. -/
theorem IsTransitiveSystem.existsUnique_compatibleFamilies_desc [Nonempty ι]
    (h : IsTransitiveSystem π) (g : ∀ α, G α →ₗ[R] M) (hg : ∀ α β v, g β (π α β v) = g α v) :
    ∃ i : ∀ α, G α →ₗ[R] compatibleFamilies π, (∀ α v, (i α v).1 α = v) ∧
      ∃! L : compatibleFamilies π →ₗ[R] M, ∀ α v, L (i α v) = g α v := by
  let i : ∀ α, G α →ₗ[R] compatibleFamilies π := fun α =>
    (LinearMap.pi fun β => (π α β).toLinearMap).codRestrict _
      fun v β γ => LinearEquiv.congr_fun (h.2 α β γ) v
  obtain ⟨α₀⟩ := ‹Nonempty ι›
  refine ⟨i, fun α v => LinearEquiv.congr_fun (h.1 α) v,
    g α₀ ∘ₗ LinearMap.proj α₀ ∘ₗ (compatibleFamilies π).subtype, fun α v => hg α α₀ v,
    fun L hL => LinearMap.ext fun x => ?_⟩
  have hx : i α₀ (x.1 α₀) = x := Subtype.ext (funext fun β => x.2 α₀ β)
  exact (congrArg L hx).symm.trans (hL α₀ _)

end FloerAnalysis
