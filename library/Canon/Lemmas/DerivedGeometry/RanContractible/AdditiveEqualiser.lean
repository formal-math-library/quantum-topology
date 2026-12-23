import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Additive functors of vector spaces keep injections and kernels

Over a field every linear injection splits and every linear map is split onto its image, so an
additive functor to abelian groups keeps jointly injective finite families and kernels.  This is
what lets natural families of elements of an additive functor be compared on test algebras.

## Main results

* `RanContractible.map_injective`: a linear injection stays injective.
* `RanContractible.exists_map_kerSubtype_eq`: an element killed by the image of a linear map comes
  from the kernel.
* `RanContractible.map_eq_of_forall`: finitely many jointly injective maps stay jointly injective.
-/

universe w v u

open CategoryTheory

namespace DerivedGeometry.RanContractible

variable {k : Type u} [Field k] (F : ModuleCat.{v} k ⥤ AddCommGrpCat.{w}) [F.Additive]
  {V V' : Type v} [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']

omit [F.Additive] in
/-- An additive functor of vector spaces keeps a linear injection injective. -/
theorem map_injective {f : V →ₗ[k] V'} (hf : Function.Injective f) :
    Function.Injective (F.map (ModuleCat.ofHom f)) := by
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hf)
  intro x y h
  have := congrArg (fun z => F.map (ModuleCat.ofHom g) z) h
  simpa only [← ConcreteCategory.comp_apply, ← F.map_comp, ← ModuleCat.ofHom_comp, hg,
    ModuleCat.ofHom_id, F.map_id, ConcreteCategory.id_apply] using this

/-- An element killed by the image of a linear map comes from the kernel of that map. -/
theorem exists_map_kerSubtype_eq (D : V →ₗ[k] V') {e : F.obj (ModuleCat.of k V)}
    (he : F.map (ModuleCat.ofHom D) e = 0) :
    ∃ c, F.map (ModuleCat.ofHom (LinearMap.ker D).subtype) c = e := by
  obtain ⟨g, hg⟩ := Module.projective_lifting_property D.rangeRestrict (LinearMap.id : LinearMap.range D →ₗ[k] LinearMap.range D)
    D.surjective_rangeRestrict
  obtain ⟨q, hq⟩ := (LinearMap.range D).subtype.exists_leftInverse_of_injective
    (Submodule.ker_subtype _)
  let s : V' →ₗ[k] V := g ∘ₗ q
  have hs : ∀ v, D (s (D v)) = D v := fun v => by
    have h1 : q (D v) = D.rangeRestrict v := LinearMap.congr_fun hq (D.rangeRestrict v)
    simpa [s, h1] using congrArg Subtype.val (LinearMap.congr_fun hg (D.rangeRestrict v))
  let π : V →ₗ[k] LinearMap.ker D :=
    (LinearMap.id - s ∘ₗ D).codRestrict _ fun v => by simp [hs]
  have hid : ModuleCat.ofHom π ≫ ModuleCat.ofHom (LinearMap.ker D).subtype +
      ModuleCat.ofHom D ≫ ModuleCat.ofHom s = 𝟙 (ModuleCat.of k V) := by
    ext v
    simp [π]
  refine ⟨F.map (ModuleCat.ofHom π) e, ?_⟩
  have := congrArg (fun φ => F.map φ e) hid
  simpa [F.map_add, he] using this

/-- An additive functor keeps finitely many jointly injective linear maps jointly injective. -/
theorem map_eq_of_forall {ι : Type v} [Finite ι] {W : ι → Type v} [∀ i, AddCommGroup (W i)]
    [∀ i, Module k (W i)] (f : ∀ i, V →ₗ[k] W i)
    (hf : ∀ v, (∀ i, f i v = 0) → v = 0) {x y : F.obj (ModuleCat.of k V)}
    (h : ∀ i, F.map (ModuleCat.ofHom (f i)) x = F.map (ModuleCat.ofHom (f i)) y) : x = y := by
  classical
  cases nonempty_fintype ι
  have hinj : Function.Injective (LinearMap.pi f) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => hf v fun i => congrFun hv i
  apply map_injective F hinj
  have hsum : ModuleCat.ofHom (LinearMap.pi f) =
      ∑ i, ModuleCat.ofHom (f i) ≫ ModuleCat.ofHom (LinearMap.single k W i) := by
    ext v j
    simp
  let ev : ∀ z : F.obj (ModuleCat.of k V),
      (ModuleCat.of k V ⟶ ModuleCat.of k (∀ i, W i)) →+ F.obj (ModuleCat.of k (∀ i, W i)) :=
    fun z => AddMonoidHom.mk' (fun φ => F.map φ z) fun φ ψ => by simp [F.map_add]
  change ev x (ModuleCat.ofHom (LinearMap.pi f)) = ev y (ModuleCat.ofHom (LinearMap.pi f))
  simp only [hsum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by simp [ev, h i]

end DerivedGeometry.RanContractible
