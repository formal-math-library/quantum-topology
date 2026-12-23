import Canon.Lemmas.DerivedGeometry.DGModule.HeartFunctor
import Mathlib.Algebra.Category.ModuleCat.Simple

/-!
# The modules with homology in degree zero alone

The functor from modules over `H₀(R)` to dg modules is fully faithful, and its values are the dg
modules with homology in degree zero alone.  Over a field such a dg module is simple among them when
one class that is not zero generates its homology.

## Main results

* `DerivedGeometry.full_heartFunctor`, `DerivedGeometry.faithful_heartFunctor`;
* `DerivedGeometry.nonempty_iso_heartFunctor`: the values;
* `DerivedGeometry.exists_generator_iff`, `IsField.isSimpleModule_iff`: generators.
-/

universe u

open CategoryTheory

noncomputable section

namespace DerivedGeometry

open DGModule

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- It is faithful. -/
theorem faithful_heartFunctor : (heartFunctor R).Faithful where
  map_injective {_ _} _ _ h := ModuleCat.hom_ext
    ((heartHomEquiv R _ _).symm.injective (hoClass_bijective.1 h))

/-- It is full. -/
theorem full_heartFunctor : (heartFunctor R).Full where
  map_surjective {V W} f := by
    obtain ⟨x, rfl⟩ := hoClass_bijective.2 f
    exact ⟨ModuleCat.ofHom (heartHomEquiv R V W x), congrArg hoClass (Equiv.symm_apply_apply _ x)⟩

/-- A module with homology in degree zero alone comes from this homology. -/
theorem nonempty_iso_heartFunctor {M : SemifreeModule R.1.obj}
    (hM : ∀ i : ℤ, i ≠ 0 → M.toDGModule.HomologyVanishes i) :
    Nonempty (SSet.hoObj (moduleObject R M) ≅
      (heartFunctor R).obj (ModuleCat.of _ (M.toDGModule.homology 0))) := by
  let V : ModuleCat.{u} (CommDGAlgCat.zeroHomology R.1) := ModuleCat.of _ (M.toDGModule.homology 0)
  let N := heartModule R V
  have hN : ∀ i : ℤ, i ≠ 0 → N.toDGModule.HomologyVanishes i := fun i =>
    homologyVanishes_heartModule R V
  let e : N.toDGModule.homology 0 ≃ₗ[CommDGAlgCat.zeroHomology R.1] M.toDGModule.homology 0 :=
    heartModuleEquiv R V
  have bij : ∀ {P Q : SemifreeModule R.1.obj},
      (∀ i : ℤ, i ≠ 0 → P.toDGModule.HomologyVanishes i) →
      (∀ i : ℤ, i ≠ 0 → Q.toDGModule.HomologyVanishes i) →
        Function.Bijective (homologyZeroMap (M := P.toDGModule) (N := Q.toDGModule)) :=
    fun hP hQ => SemifreeModule.homologyZeroMap_bijective R.2.deg_eq_bot (fun _ hm => hP _ hm.ne)
      fun _ hm => hQ _ hm.ne'
  obtain ⟨f, hf⟩ := (bij hM hN).2 e.symm.toLinearMap
  obtain ⟨g, hg⟩ := (bij hN hM).2 e.toLinearMap
  refine ⟨⟨hoClass f, hoClass g, ?_, ?_⟩⟩
  · refine (hoClass_homComp g f).symm.trans
      ((congrArg hoClass ((bij hM hM).1 ?_)).trans hoClass_homId)
    rw [homologyZeroMap_homComp, homologyZeroMap_homId, hf, hg]
    exact LinearEquiv.comp_symm e
  · refine (hoClass_homComp f g).symm.trans
      ((congrArg hoClass ((bij hN hN).1 ?_)).trans hoClass_homId)
    rw [homologyZeroMap_homComp, homologyZeroMap_homId, hf, hg]
    exact LinearEquiv.symm_comp e

end DerivedGeometry

/-- Over a field a module is simple exactly when one vector that is not zero generates it. -/
theorem IsField.isSimpleModule_iff {S M : Type*} [CommRing S] (hS : IsField S) [AddCommGroup M]
    [Module S M] : IsSimpleModule S M ↔ ∃ x : M, x ≠ 0 ∧ Submodule.span S {x} = ⊤ := by
  rw [isSimpleModule_iff_toSpanSingleton_surjective]
  refine ⟨fun ⟨_, h⟩ => ?_, fun ⟨x, hx, h⟩ => ⟨⟨x, 0, hx⟩, fun y hy z => ?_⟩⟩
  · obtain ⟨x, hx⟩ := exists_ne (0 : M)
    exact ⟨x, hx, eq_top_iff.2 fun y _ => Submodule.mem_span_singleton.2 (h x hx y)⟩
  · have hspan : ∀ z, ∃ a : S, a • x = z := fun z => Submodule.mem_span_singleton.1
      (h ▸ Submodule.mem_top : z ∈ Submodule.span S {x})
    obtain ⟨a, rfl⟩ := hspan y
    obtain ⟨b, rfl⟩ := hspan z
    obtain ⟨c, hc⟩ := hS.mul_inv_cancel (a := a) fun h0 => hy (by rw [h0, zero_smul])
    exact ⟨b * c, by
      rw [LinearMap.toSpanSingleton_apply, smul_smul, mul_assoc, _root_.mul_comm c, hc, mul_one]⟩

namespace DerivedGeometry

/-- One class that is not zero generates the homology in degree zero over the cycles of the algebra
exactly when it does so over the homology of the algebra. -/
theorem exists_generator_iff {k : Type u} [CommRing k] {A : CommDGAlgCat.{u} k}
    (M : DGModule A.obj) :
    (∃ x ∈ M.cycles 0, x ∉ M.boundaries 0 ∧ M.cycles 0 ≤
      AddSubgroup.closure {z | ∃ r ∈ A.obj.deg 0, A.obj.d r = 0 ∧ r • x = z} ⊔ M.boundaries 0) ↔
      ∃ ξ : M.homology 0, ξ ≠ 0 ∧ Submodule.span A.zeroHomology {ξ} = ⊤ := by
  have mk_eq_zero : ∀ x : M.cycles 0, (QuotientAddGroup.mk x : M.homology 0) = 0 ↔
      x.1 ∈ M.boundaries 0 := fun x => QuotientAddGroup.eq_zero_iff x
  constructor
  · rintro ⟨x, hx, hx0, h⟩
    refine ⟨QuotientAddGroup.mk ⟨x, hx⟩, fun h0 => hx0 ((mk_eq_zero _).1 h0),
      eq_top_iff.2 fun ζ _ => ?_⟩
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective ζ
    obtain ⟨c, hc, b, hb, e⟩ := AddSubgroup.mem_sup.1 (h z.2)
    obtain ⟨r, hr⟩ : ∃ r : CommDGAlgCat.zeroCycles A, r.1 • x = c := by
      refine AddSubgroup.closure_induction (fun y hy => ?_) ⟨0, zero_smul _ _⟩
        (fun _ _ _ _ hp hq => ?_) (fun _ _ hp => ?_) hc
      · obtain ⟨r, hr, hd, rfl⟩ := hy
        exact ⟨⟨r, hr, hd⟩, rfl⟩
      · obtain ⟨r, rfl⟩ := hp
        obtain ⟨s, rfl⟩ := hq
        exact ⟨r + s, add_smul r.1 s.1 x⟩
      · obtain ⟨r, rfl⟩ := hp
        exact ⟨-r, neg_smul r.1 x⟩
    refine Submodule.mem_span_singleton.2 ⟨CommDGAlgCat.toZeroHomology A r,
      QuotientAddGroup.eq.2 ?_⟩
    change -(r.1 • x) + z.1 ∈ M.boundaries 0
    rwa [hr, ← e, neg_add_cancel_left]
  · rintro ⟨ξ, h0, h⟩
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective ξ
    refine ⟨x.1, x.2, fun hx => h0 ((mk_eq_zero x).2 hx), fun z hz => ?_⟩
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (h ▸ Submodule.mem_top :
      (QuotientAddGroup.mk ⟨z, hz⟩ : M.homology 0) ∈ Submodule.span A.zeroHomology {_})
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
    have hb : -(r.1 • x.1) + z ∈ M.boundaries 0 := AddSubgroup.mem_addSubgroupOf.1
      (QuotientAddGroup.eq.1 (show
        (QuotientAddGroup.mk (⟨r.1 • x.1, _⟩ : M.cycles 0) : M.homology 0) = _ from ha))
    exact AddSubgroup.mem_sup.2 ⟨r.1 • x.1, AddSubgroup.subset_closure ⟨r.1, r.2.1, r.2.2, rfl⟩, _,
      hb, add_neg_cancel_left _ _⟩

end DerivedGeometry

end
