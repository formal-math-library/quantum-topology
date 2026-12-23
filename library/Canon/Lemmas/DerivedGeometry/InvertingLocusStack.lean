import Canon.Lemmas.DerivedGeometry.AnimatedDG.ProductDiagrams
import Canon.Lemmas.DerivedGeometry.VanishingLocus
import Canon.Lemmas.DerivedGeometry.ZeroLocus
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-!
# The open subscheme where an element of the ground ring is invertible

The animated algebras in whose components an element `c` of the ground ring is a unit span a
derived stack, the open affine `Spec k[1/c]` of `Spec k`.  An element is a unit in a finite
product once it is one in every factor, and units are reflected by faithfully flat maps.

## Main results

* `DerivedGeometry.isDerivedStack_invertingLocus`: the locus is a derived stack.
* `DerivedGeometry.nonempty_hom_algebraLocus_iff`: maps into a locus of algebras.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

section Locus

variable {P : CommAlgCat.{u} k → Prop} {hP : ∀ ⦃R S : CommAlgCat.{u} k⦄, (R ⟶ S) → P R → P S}

/-- A simplicial set over animated algebras maps to a locus of algebras exactly when the
components of the algebras under its vertices have the property. -/
theorem nonempty_hom_algebraLocus_iff {T : Over (animatedAlgebras k)} :
    Nonempty (T ⟶ (algebraLocus P hP).obj) ↔
      ∀ v : T.left _⦋0⦌, P (piZeroObj (T.hom.app (op ⦋0⦌) v)) := by
  refine ⟨fun ⟨φ⟩ v => ?_, fun h => ⟨Over.homMk (Subcomplex.lift T.hom ?_) (Subcomplex.lift_ι _ _)⟩⟩
  · rw [← Over.w φ]
    exact (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 (φ.left.app (op ⦋0⦌) v).2
  · rintro d _ ⟨x, rfl⟩ v
    rw [← NatTrans.naturality_apply]
    exact h _

instance mono_algebraLocus : Mono (algebraLocus P hP).obj.hom := inferInstanceAs (Mono (Subfunctor.ι _))

end Locus

/-- An element is a unit as soon as its image under a faithfully flat map is one. -/
theorem isUnit_of_isUnit_map_of_faithfullyFlat {R S : Type u} [CommRing R] [CommRing S]
    {f : R →+* S} (hf : f.FaithfullyFlat) {r : R} (h : IsUnit (f r)) : IsUnit r := by
  algebraize [f]
  rw [← Ideal.span_singleton_eq_top, ← Ideal.comap_map_eq_self_of_faithfullyFlat (B := S)
    (Ideal.span {r}), Ideal.map_span, Set.image_singleton]
  rw [Ideal.span_singleton_eq_top.2 (show IsUnit (algebraMap R S r) from h), Ideal.comap_top]

/-- An element of the ground ring is a unit in a product once it is one in every factor. -/
theorem isUnit_algebraMap_of_bijective {ι : Type*} {A : CommAlgCat.{u} k}
    {B : ι → CommAlgCat.{u} k} (g : ∀ i, A ⟶ B i)
    (hb : Function.Bijective fun (a : A) i => (g i).hom a) {c : k}
    (h : ∀ i, IsUnit (algebraMap k (B i) c)) : IsUnit (algebraMap k A c) := by
  obtain ⟨b, hb'⟩ := hb.2 fun i => ((h i).unit⁻¹ : _ˣ).val
  refine IsUnit.of_mul_eq_one b (hb.1 (funext fun i => ?_))
  have hbi := congrFun hb' i
  dsimp only at hbi ⊢
  rw [map_mul, AlgHom.commutes, map_one, hbi]
  exact IsUnit.mul_val_inv (h i)

/-- Isomorphic algebras have the same invertible elements of the ground ring. -/
theorem isUnit_algebraMap_iff_of_iso {A R : CommAlgCat.{u} k} (e : A ≅ R) (c : k) :
    IsUnit (algebraMap k A c) ↔ IsUnit (algebraMap k R c) :=
  ⟨fun h => (congrArg IsUnit (e.hom.hom.commutes c)).mp (h.map e.hom.hom),
    fun h => (congrArg IsUnit (e.inv.hom.commutes c)).mp (h.map e.inv.hom)⟩

variable (c : k)

/-- The locus where `c` is a unit takes finite products to products. -/
theorem preservesFiniteProductsOfPoints_invertingLocus :
    PreservesFiniteProductsOfPoints (invertingLocus c).obj := by
  intro n F hF
  refine isLocalAlong_of_mono _ (invertingLocus c).property fun φ =>
    nonempty_hom_algebraLocus_iff.2 ?_
  have hφ := nonempty_hom_algebraLocus_iff.1 ⟨φ⟩
  have hfactor : ∀ i : ULift.{u + 1} (Fin n), IsUnit (algebraMap k (piZeroObj
      (F.app (op ⦋0⦌) (nerveEquiv.symm (op (WithTerminal.incl.obj (Discrete.mk i) :
        ProductShape.{u} n))))) c) := fun i =>
    (congrArg (fun t => IsUnit (algebraMap k (piZeroObj (F.app (op ⦋0⦌) t)) c))
      (ComposableArrows.ext₀ rfl)).mp (hφ (nerveEquiv.symm (op (Discrete.mk i))))
  intro v
  obtain ⟨⟨a⟩, rfl⟩ := nerveEquiv.symm.surjective v
  obtain ⟨⟨i⟩⟩ | _ := a
  · exact hfactor i
  exact isUnit_algebraMap_of_bijective
    (fun i : Fin n => nerve.homEquiv ((productLeg F ⟨i⟩).map (animatedAlgebras.piZero k)))
    (animatedAlgebras.bijective_piZero_productLeg hF) fun i => hfactor ⟨i⟩

/-- The locus where `c` is a unit has étale descent. -/
theorem hasEtaleDescent_invertingLocus : HasEtaleDescent (invertingLocus c).obj := by
  intro A B f _ hff X hX
  refine isLocalAlong_of_mono _ (invertingLocus c).property fun φ =>
    nonempty_hom_algebraLocus_iff.2 ?_
  refine hX.forall_vertex (P := fun C => IsUnit (algebraMap k (piZeroObj C) c))
    (fun e h => (nonempty_hom_piZero e).elim fun g => g.hom.commutes c ▸ h.map g.hom) (fun h => ?_)
    fun a => ?_
  · obtain ⟨e₀, e₁⟩ := InfinityCat.obj_app_edge (animatedAlgebras.piZero k) f
    have h₁ : IsUnit (algebraMap k ((animatedAlgebras.piZeroChain f.edge).obj (1 : Fin 2)) c) :=
      (congrArg (fun R : CommAlgCat.{u} k => IsUnit (algebraMap k R c)) e₁).mpr h
    exact (congrArg (fun R : CommAlgCat.{u} k => IsUnit (algebraMap k R c)) e₀).mp
      (isUnit_of_isUnit_map_of_faithfullyFlat hff.2 (by
        rwa [animatedAlgebras.piZeroMap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]))
  · exact (congrArg (fun t => IsUnit (algebraMap k (piZeroObj (X.app (op ⦋0⦌) t)) c))
      (ComposableArrows.ext₀ rfl)).mp
      (nonempty_hom_algebraLocus_iff.1 ⟨φ⟩ (nerveEquiv.symm (AsSmall.up.obj a)))

/-- The animated algebras in which `c` is a unit span a derived stack. -/
theorem isDerivedStack_invertingLocus : IsDerivedStack (invertingLocus c).obj :=
  ⟨(invertingLocus c).property, preservesFiniteProductsOfPoints_invertingLocus c,
    hasEtaleDescent_invertingLocus c⟩

/-- The locus where `c` is a unit has a point over an algebra exactly when `c` is a unit in it. -/
theorem nonempty_hom_invertingLocus_iff (R : CommAlgCat.{u} k) :
    Nonempty (Over.mk (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (algebraNerveVertex R)) : Δ[0] ⟶ animatedAlgebras k) ⟶ (invertingLocus c).obj) ↔
      IsUnit (algebraMap k R c) := by
  rw [nonempty_hom_algebraLocus_iff, ← isUnit_algebraMap_iff_of_iso (piZeroOfAlgebraIso R)]
  have h : ∀ v : (Δ[0] : SSet.{u + 1}) _⦋0⦌, (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app
      (op ⦋0⦌) (algebraNerveVertex R)) : Δ[0] ⟶ animatedAlgebras k).app _ v = _ :=
    fun v => SSet.const_app_vertex _ v
  exact ⟨fun hv => (congrArg (fun A => IsUnit (algebraMap k (piZeroObj A) c))
      (h (stdSimplex.obj₀Equiv.symm 0))).mp (hv _),
    fun hc v => (congrArg (fun A => IsUnit (algebraMap k (piZeroObj A) c)) (h v)).mpr hc⟩

end DerivedGeometry

end
