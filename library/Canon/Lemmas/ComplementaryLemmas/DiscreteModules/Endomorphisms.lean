import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.Data.DFinsupp.Module
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.LinearTopology
import Mathlib.Topology.UniformSpace.Cauchy

/-!
# Endomorphisms of the forgetful functor of discrete modules

Let `A` be a complete separated topological ring with a basis of neighbourhoods of `0` of open left
ideals.  A module over `A` is discrete when the annihilator of every vector is open.  The ring `A`
is the ring of endomorphisms of the forgetful functor of discrete modules, and its topology is that
of pointwise convergence: a net of endomorphisms converges when it is constant in the end on every
vector of every discrete module.
-/

universe u v

open CategoryTheory Topology Filter

namespace ComplementaryLemmas

section Quotient

variable {A : Type v} [Ring A] [TopologicalSpace A] [IsTopologicalRing A]

/-- The quotient of `A` by an open left ideal is a discrete module. -/
theorem isOpen_smul_quotient_eq_zero {I : Submodule A A} (hI : IsOpen (I : Set A)) (x : A ⧸ I) :
    IsOpen {a : A | a • x = 0} := by
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective I x
  have : {a : A | a • (Submodule.Quotient.mk b : A ⧸ I) = 0} = (· * b) ⁻¹' (I : Set A) := by
    ext a
    rw [Set.mem_ofPred_eq, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    rfl
  rw [this]
  exact hI.preimage (continuous_mul_const b)

end Quotient

section Complete

variable {A : Type v} [Ring A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [IsLinearTopology A A]

/-- In a complete ring a compatible family of classes modulo the open left ideals comes from one
element. -/
theorem exists_sub_mem_of_compatible [CompleteSpace A] (z : Submodule A A → A)
    (hz : ∀ I J : Submodule A A, IsOpen (I : Set A) → IsOpen (J : Set A) → I ≤ J → z I - z J ∈ J) :
    ∃ a, ∀ I : Submodule A A, IsOpen (I : Set A) → a - z I ∈ I := by
  have hinf : ∀ I J : Submodule A A, IsOpen (I : Set A) → IsOpen (J : Set A) →
      IsOpen ((I ⊓ J : Submodule A A) : Set A) := fun I J hI hJ => hI.inter hJ
  have hb := hasBasis_biInf_principal' (p := fun I : Submodule A A => IsOpen (I : Set A))
    (s := fun I => {x | x - z I ∈ I}) (fun I hI J hJ => ⟨I ⊓ J, hinf I J hI hJ, fun x hx => ?_,
      fun x hx => ?_⟩) ⟨⊤, isOpen_univ⟩
  · set F := ⨅ (I : Submodule A A) (_ : IsOpen (I : Set A)), 𝓟 {x | x - z I ∈ I}
    have hF : Cauchy F := by
      refine ⟨hb.neBot_iff.2 fun {I} _ => ⟨z I, ?_⟩, ?_⟩
      · rw [Set.mem_ofPred_eq, sub_self]
        exact I.zero_mem
      · rw [uniformity_eq_comap_nhds_zero]
        refine tendsto_iff_comap.1 ((hb.prod_self.tendsto_iff
          (IsLinearTopology.hasBasis_open_submodule A)).2 fun I hI => ⟨I, hI, fun x hx => ?_⟩)
        have h := I.sub_mem hx.2 hx.1
        rwa [sub_sub_sub_cancel_right] at h
    obtain ⟨a, ha⟩ := CompleteSpace.complete hF
    refine ⟨a, fun I hI => ?_⟩
    have h1 : {x | x - a ∈ I} ∈ 𝓝 a := by
      have : Tendsto (fun x => x - a) (𝓝 a) (𝓝 0) := by
        have h := (continuous_sub_right a).tendsto a
        rwa [sub_self] at h
      exact this (hI.mem_nhds I.zero_mem)
    obtain ⟨J, hJ, hJI⟩ := hb.mem_iff.1 (ha h1)
    have h2 := hJI (hz _ _ (hinf I J hI hJ) hJ inf_le_right)
    have h3 := hz _ _ (hinf I J hI hJ) hI inf_le_left
    have h4 := I.sub_mem h3 h2
    rwa [sub_sub_sub_cancel_left] at h4
  · have h := I.add_mem hx.1 (hz _ _ (hinf I J hI hJ) hI inf_le_left)
    rwa [sub_add_sub_cancel] at h
  · have h := J.add_mem hx.2 (hz _ _ (hinf I J hI hJ) hJ inf_le_right)
    rwa [sub_add_sub_cancel] at h

end Complete

section Action

variable (k : Type u) [CommRing k] (A : Type v) [Ring A] [Algebra k A] [TopologicalSpace A]

/-- The forgetful functor from the discrete modules over `A`, those in which the annihilator of
every vector is open, to the modules over `k`. -/
noncomputable abbrev forgetDiscrete :
    (ObjectProperty.FullSubcategory
      fun X : ModuleCat.{v} A => ∀ x : X, IsOpen {a : A | a • x = 0}) ⥤ ModuleCat.{v} k :=
  ObjectProperty.ι _ ⋙ ModuleCat.restrictScalars (algebraMap k A)

variable {A} in
/-- The action of an element of `A` on a module over `A`, as a map of modules over `k`. -/
noncomputable def actionHom (a : A) (X : ModuleCat.{v} A) :
    (ModuleCat.restrictScalars (algebraMap k A)).obj X ⟶
      (ModuleCat.restrictScalars (algebraMap k A)).obj X :=
  let _ : Module k X := Module.compHom X (algebraMap k A)
  ModuleCat.ofHom
    { toFun (x : X) := a • x
      map_add' := smul_add a
      map_smul' c x := by
        change a • (algebraMap k A c • x) = algebraMap k A c • (a • x)
        rw [smul_smul, smul_smul, Algebra.commutes] }

/-- The ring `A` acts by endomorphisms of the forgetful functor. -/
noncomputable def actionEnd : A →+* End (forgetDiscrete k A) where
  toFun a :=
    { app X := actionHom k a X.obj
      naturality X Y f := by
        ext x
        exact (f.hom.hom.map_smul a x).symm }
  map_one' := by
    refine NatTrans.ext (funext fun X => ?_)
    ext x
    exact one_smul A (show X.obj from x)
  map_mul' a b := by
    refine NatTrans.ext (funext fun X => ?_)
    ext x
    exact mul_smul a b (show X.obj from x)
  map_zero' := by
    refine NatTrans.ext (funext fun X => ?_)
    ext x
    exact zero_smul A (show X.obj from x)
  map_add' a b := by
    refine NatTrans.ext (funext fun X => ?_)
    ext x
    exact add_smul a b (show X.obj from x)

end Action

section Main

variable (k : Type u) [CommRing k] {A : Type v} [Ring A] [Algebra k A] [UniformSpace A]
  [IsUniformAddGroup A] [IsTopologicalRing A] [IsLinearTopology A A]

/-- Every endomorphism of the forgetful functor of the discrete modules over a complete ring `A` is
the action of an element of `A`. -/
theorem surjective_actionEnd [CompleteSpace A] : Function.Surjective (actionEnd k A) := by
  classical
  intro η
  let Q (I : Submodule A A) (hI : IsOpen (I : Set A)) : ObjectProperty.FullSubcategory
      fun X : ModuleCat.{v} A => ∀ x : X, IsOpen {a : A | a • x = 0} :=
    ⟨ModuleCat.of A (A ⧸ I), isOpen_smul_quotient_eq_zero hI⟩
  let w (I : Submodule A A) (hI : IsOpen (I : Set A)) : A ⧸ I :=
    (η.app (Q I hI)).hom (Submodule.Quotient.mk (1 : A) : A ⧸ I)
  -- the value of `η` at any vector
  have hw : ∀ (I : Submodule A A) (hI : IsOpen (I : Set A)) (X : ObjectProperty.FullSubcategory
      fun X : ModuleCat.{v} A => ∀ x : X, IsOpen {a : A | a • x = 0}) (f : (A ⧸ I) →ₗ[A] X.obj),
      (η.app X).hom (f (Submodule.Quotient.mk (1 : A))) = f (w I hI) := fun I hI X f => by
    have h := η.naturality (ObjectProperty.homMk (ModuleCat.ofHom f) : Q I hI ⟶ X)
    exact congrArg (fun g => g.hom (Submodule.Quotient.mk (1 : A) : A ⧸ I)) h
  have hz : ∀ I : Submodule A A, ∃ z : A, ∀ hI : IsOpen (I : Set A),
      Submodule.Quotient.mk z = w I hI := fun I => by
    by_cases hI : IsOpen (I : Set A)
    · exact (Submodule.Quotient.mk_surjective I (w I hI)).imp fun z hz _ => hz
    · exact ⟨0, fun h => (hI h).elim⟩
  choose z hz using hz
  obtain ⟨a, ha⟩ := exists_sub_mem_of_compatible z fun I J hI hJ hIJ => by
    have h := hw I hI (Q J hJ) (Submodule.factor hIJ)
    change w J hJ = _ at h
    rw [← hz I hI, ← hz J hJ] at h
    exact (Submodule.Quotient.eq J).1 h.symm
  refine ⟨a, NatTrans.ext (funext fun X => ModuleCat.hom_ext (LinearMap.ext fun (x : X.obj) => ?_))⟩
  let I : Submodule A A := LinearMap.ker (LinearMap.toSpanSingleton A X.obj x)
  have hI : IsOpen (I : Set A) := X.property x
  have h := hw I hI X (I.liftQ (LinearMap.toSpanSingleton A X.obj x) le_rfl)
  have h1 : a • x = z I • x := sub_eq_zero.1 ((sub_smul a (z I) x).symm.trans (ha I hI))
  rw [← hz I hI] at h
  have h2 : (η.app X).hom ((1 : A) • x) = z I • x := h
  rw [one_smul] at h2
  exact h1.trans h2.symm

omit [IsUniformAddGroup A] in
/-- An element of a separated ring `A` is known by its action on the discrete modules. -/
theorem injective_actionEnd [T2Space A] : Function.Injective (actionEnd k A) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  by_contra h0
  obtain ⟨I, hI, h⟩ := (IsLinearTopology.hasBasis_open_submodule A).mem_iff.1
    (isOpen_compl_singleton.mem_nhds (Ne.symm h0 : (0 : A) ∈ ({a}ᶜ : Set A)))
  refine h ?_ rfl
  have h1 := congrArg (fun η : End (forgetDiscrete k A) => (η.app ⟨ModuleCat.of A (A ⧸ I),
    isOpen_smul_quotient_eq_zero hI⟩).hom (Submodule.Quotient.mk (1 : A) : A ⧸ I)) ha
  have h2 : (Submodule.Quotient.mk (a • 1) : A ⧸ I) = 0 := h1
  rwa [smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero] at h2

omit [IsUniformAddGroup A] in
/-- The topology of `A` is that of pointwise convergence of its action on the discrete modules. -/
theorem isInducing_actionEnd : @Topology.IsInducing A (End (forgetDiscrete k A)) _
    (.induced (fun η (p : Σ X, (forgetDiscrete k A).obj X) => (η.app p.1).hom p.2)
      (@Pi.topologicalSpace _ _ fun _ => ⊥)) (actionEnd k A) := by
  let _ (p : Σ X, (forgetDiscrete k A).obj X) : TopologicalSpace ((forgetDiscrete k A).obj p.1) := ⊥
  have (p : Σ X, (forgetDiscrete k A).obj X) : DiscreteTopology ((forgetDiscrete k A).obj p.1) :=
    ⟨rfl⟩
  let _ : TopologicalSpace (End (forgetDiscrete k A)) :=
    .induced (fun η (p : Σ X, (forgetDiscrete k A).obj X) => (η.app p.1).hom p.2)
      Pi.topologicalSpace
  refine ⟨le_antisymm (continuous_iff_le_induced.1 (continuous_induced_rng.2
    (continuous_pi fun ⟨X, (x : X.obj)⟩ => continuous_discrete_rng.2 fun (y : X.obj) => ?_)))
      fun U hU => ?_⟩
  · change IsOpen {a : A | a • x = y}
    obtain h | ⟨b, hb⟩ := Set.eq_empty_or_nonempty {a : A | a • x = y}
    · rw [h]
      exact isOpen_empty
    · have h : {a : A | a • x = y} = (· - b) ⁻¹' {a : A | a • x = 0} := by
        ext a
        rw [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_ofPred_eq, sub_smul, hb, sub_eq_zero]
      rw [h]
      exact (X.property x).preimage (continuous_sub_right b)
  · refine (@isOpen_iff_forall_mem_open A (.induced (actionEnd k A) _) U).2 fun a ha => ?_
    have h0 : (· + a) ⁻¹' U ∈ 𝓝 (0 : A) :=
      (hU.preimage (continuous_add_const a)).mem_nhds (by rwa [Set.mem_preimage, zero_add])
    obtain ⟨I, hI, h⟩ := (IsLinearTopology.hasBasis_open_submodule A).mem_iff.1 h0
    let p : Σ X, (forgetDiscrete k A).obj X := ⟨⟨ModuleCat.of A (A ⧸ I),
      isOpen_smul_quotient_eq_zero hI⟩, (Submodule.Quotient.mk (1 : A) : A ⧸ I)⟩
    have he : Continuous fun (η : End (forgetDiscrete k A)) (p : Σ X, (forgetDiscrete k A).obj X) =>
        (η.app p.1).hom p.2 := continuous_induced_dom
    have hp : Continuous fun η : End (forgetDiscrete k A) => (η.app p.1).hom p.2 :=
      (continuous_apply p).comp he
    have ho := (isOpen_discrete {((actionEnd k A a).app p.1).hom p.2}).preimage hp
    refine ⟨_, fun b hb => ?_, isOpen_induced ho, rfl⟩
    have h1 : (Submodule.Quotient.mk (b • 1) : A ⧸ I) = Submodule.Quotient.mk (a • 1) := hb
    rw [smul_eq_mul, smul_eq_mul, mul_one, mul_one, Submodule.Quotient.eq] at h1
    have h2 := h h1
    rwa [Set.mem_preimage, sub_add_cancel] at h2

/-- **A complete separated ring is the ring of endomorphisms of the forgetful functor of its
discrete modules, topology included.** -/
theorem isHomeomorph_actionEnd [CompleteSpace A] [T2Space A] :
    @IsHomeomorph A (End (forgetDiscrete k A)) _
      (.induced (fun η (p : Σ X, (forgetDiscrete k A).obj X) => (η.app p.1).hom p.2)
        (@Pi.topologicalSpace _ _ fun _ => ⊥)) (actionEnd k A) :=
  let _ : TopologicalSpace (End (forgetDiscrete k A)) :=
    .induced (fun η (p : Σ X, (forgetDiscrete k A).obj X) => (η.app p.1).hom p.2)
      (@Pi.topologicalSpace _ _ fun _ => ⊥)
  isHomeomorph_iff_isEmbedding_surjective.2
    ⟨⟨isInducing_actionEnd k, injective_actionEnd k⟩, surjective_actionEnd k⟩

omit [IsUniformAddGroup A] in
variable (A) in
/-- A separated ring has a discrete module on which only `0` acts by zero.  So two elements that act
alike on every vector of one well chosen discrete module are equal, and agreement on whole modules
would give `A` the discrete topology. -/
theorem exists_discrete_faithful [T2Space A] : ∃ X : ModuleCat.{v} A,
    (∀ x : X, IsOpen {a : A | a • x = 0}) ∧ ∀ a : A, (∀ x : X, a • x = 0) → a = 0 := by
  classical
  refine ⟨ModuleCat.of A (Π₀ I : {I : Submodule A A // IsOpen (I : Set A)}, A ⧸ I.1),
    fun (x : Π₀ I : {I : Submodule A A // IsOpen (I : Set A)}, A ⧸ I.1) => ?_, fun a ha => ?_⟩
  · have h : {a : A | a • x = 0} = ⋂ I ∈ x.support, {a : A | a • x I = 0} := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, DFinsupp.ext_iff, DFinsupp.smul_apply,
        DFinsupp.zero_apply, DFinsupp.mem_support_iff]
      refine forall_congr' fun I => ⟨fun h _ => h, fun h => ?_⟩
      by_cases h0 : x I = 0
      · rw [h0, smul_zero]
      · exact h h0
    exact h ▸ isOpen_biInter_finset fun I _ => isOpen_smul_quotient_eq_zero I.2 (x I)
  · by_contra h0
    obtain ⟨I, hI, h⟩ := (IsLinearTopology.hasBasis_open_submodule A).mem_iff.1
      (isOpen_compl_singleton.mem_nhds (Ne.symm h0 : (0 : A) ∈ ({a}ᶜ : Set A)))
    refine h ?_ rfl
    have h1 := congrArg (fun x : Π₀ I : {I : Submodule A A // IsOpen (I : Set A)}, A ⧸ I.1 =>
      x ⟨I, hI⟩) (ha (DFinsupp.single ⟨I, hI⟩ (Submodule.Quotient.mk 1)))
    have h2 : a • DFinsupp.single
      (β := fun I : {I : Submodule A A // IsOpen (I : Set A)} => A ⧸ I.1)
        ⟨I, hI⟩ (Submodule.Quotient.mk 1) ⟨I, hI⟩ = 0 := h1
    rwa [DFinsupp.single_eq_same, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
      Submodule.Quotient.mk_eq_zero] at h2

end Main

end ComplementaryLemmas
