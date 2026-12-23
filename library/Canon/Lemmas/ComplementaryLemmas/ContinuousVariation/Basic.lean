/-
Continuous maps to finite-dimensional subspaces, and local systems of restricted variation.
-/
import Canon.RepresentationTheory.GeometricLanglands.LocSys.ContinuousVariation
import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# Continuous local systems of restricted variation

## Main results

* `ComplementaryLemmas.mem_finiteContinuousMaps_iff`: the maps of `finiteContinuousMaps` are the
  continuous maps to finite-dimensional subspaces, with their module topology.
* `ComplementaryLemmas.mem_finiteContinuousMaps_iff_fg`: on a discrete space they are the maps with values
  in a finite-dimensional subspace.
* `ComplementaryLemmas.isContinuousVariation_iff`: for discrete groups of loops, restricted variation is
  the Betti notion.
-/

universe w x u

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

noncomputable section

namespace ComplementaryLemmas

section Maps

variable {k T M N : Type*} [Field k] [TopologicalSpace k] [TopologicalSpace T] [AddCommGroup M]
  [Module k M] [AddCommGroup N] [Module k N]

/-- A continuous multiple of a vector is a continuous map to a line. -/
lemma smul_mem_finiteContinuousMaps {c : T → k} (hc : Continuous c) (m : M) :
    (fun t => c t • m) ∈ finiteContinuousMaps k T M :=
  Submodule.subset_span ⟨⟨c, hc⟩, m, rfl⟩

/-- A map of `finiteContinuousMaps` followed by a linear map. -/
lemma linearMap_comp_mem_finiteContinuousMaps (f : M →ₗ[k] N) {o : T → M}
    (ho : o ∈ finiteContinuousMaps k T M) : f ∘ o ∈ finiteContinuousMaps k T N := by
  refine (Submodule.span_le (p := (finiteContinuousMaps k T N).comap (f.compLeft T))).2 ?_ ho
  rintro _ ⟨c, m, rfl⟩
  exact Submodule.subset_span ⟨c, f m, funext fun t => f.map_smul (c t) m⟩

/-- The maps of `finiteContinuousMaps` are the continuous maps to finite-dimensional subspaces, with
their module topology. -/
theorem mem_finiteContinuousMaps_iff [IsTopologicalRing k] {o : T → M} :
    o ∈ finiteContinuousMaps k T M ↔ ∃ (W : Submodule k M) (_ : Module.Finite k W)
      (h : ∀ t, o t ∈ W), @Continuous _ _ _ (moduleTopology k W) fun t => (⟨o t, h t⟩ : W) := by
  constructor
  · intro ho
    obtain ⟨n, a, g, rfl⟩ := Submodule.mem_span_set'.1 ho
    choose c m hg using fun i => (g i).2
    let W := Submodule.span k (Set.range m)
    let e (i : Fin n) : W := ⟨m i, Submodule.subset_span ⟨i, rfl⟩⟩
    have he (t : T) : (∑ i, a i • (g i : T → M)) t = (∑ i, (a i * c i t) • e i : W) := by
      simp [hg, e, mul_smul, Finset.sum_apply]
    refine ⟨W, Module.Finite.span_of_finite k (Set.finite_range m),
      fun t => he t ▸ Subtype.prop _, ?_⟩
    let _ : TopologicalSpace W := moduleTopology k W
    have : IsModuleTopology k W := ⟨rfl⟩
    have := IsModuleTopology.toContinuousAdd k W
    have h2 : (fun t => (⟨(∑ i, a i • (g i : T → M)) t, he t ▸ Subtype.prop _⟩ : W)) =
        fun t => ∑ i, (a i * c i t) • e i := funext fun t => Subtype.ext (he t)
    rw [h2]
    exact continuous_finsetSum _ fun i _ =>
      (continuous_const.mul (c i).continuous).smul continuous_const
  · rintro ⟨W, hW, h, hc⟩
    let _ : TopologicalSpace W := moduleTopology k W
    have : IsModuleTopology k W := ⟨rfl⟩
    let b := Module.finBasis k W
    have ho : o = ∑ i, fun t => b.coord i ⟨o t, h t⟩ • (b i : M) := by
      funext t
      have := congrArg Subtype.val (b.sum_repr ⟨o t, h t⟩)
      simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul] at this
      simp only [Finset.sum_apply, Module.Basis.coord_apply, this]
    rw [ho]
    exact Submodule.sum_mem _ fun i _ => smul_mem_finiteContinuousMaps
      ((IsModuleTopology.continuous_of_linearMap (b.coord i)).comp hc) _

/-- On a discrete space, the maps of `finiteContinuousMaps` are the maps with values in a
finite-dimensional subspace. -/
theorem mem_finiteContinuousMaps_iff_fg [DiscreteTopology T] {o : T → M} :
    o ∈ finiteContinuousMaps k T M ↔ (Submodule.span k (Set.range o)).FG := by
  constructor
  · intro ho
    obtain ⟨n, a, g, rfl⟩ := Submodule.mem_span_set'.1 ho
    choose c m hg using fun i => (g i).2
    refine (Submodule.fg_span (Set.finite_range m)).of_le (Submodule.span_le.2 ?_)
    rintro _ ⟨t, rfl⟩
    simp only [hg, Finset.sum_apply, Pi.smul_apply]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  · intro h
    let W := Submodule.span k (Set.range o)
    have : Module.Finite k W := Module.Finite.iff_fg.2 h
    let b := Module.finBasis k W
    have hW (t : T) : o t ∈ W := Submodule.subset_span ⟨t, rfl⟩
    have ho : o = ∑ i, fun t => b.coord i ⟨o t, hW t⟩ • (b i : M) := by
      funext t
      have := congrArg Subtype.val (b.sum_repr ⟨o t, hW t⟩)
      simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul] at this
      simp only [Finset.sum_apply, Module.Basis.coord_apply, this]
    rw [ho]
    exact Submodule.sum_mem _ fun i _ =>
      smul_mem_finiteContinuousMaps continuous_of_discreteTopology _

end Maps

variable {k : Type u} [Field k] [TopologicalSpace k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}
  {Γ : Type x} [Groupoid.{w} Γ] [∀ x : Γ, TopologicalSpace (x ⟶ x)] {R : CommAlgCat.{u} k}

omit [TopologicalSpace k] in
/-- The base change of an endomorphism of `R ⊗ V` on a pure tensor. -/
lemma baseChangeAlgHom_tmul {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    {V : Type u} [AddCommGroup V] [Module k V] (φ : R →ₐ[k] S) (f : Module.End R (R ⊗[k] V)) (s : S)
    (v : V) : Module.End.baseChangeAlgHom φ f (s ⊗ₜ v) =
      s • φ.toLinearMap.rTensor V (f (1 ⊗ₜ v)) := by
  simp [Module.End.baseChangeAlgHom, LinearMap.liftBaseChange_tmul]

/-- The products of continuous maps to finite-dimensional subspaces of an algebra are such maps. -/
lemma mul_mem_finiteContinuousMaps [ContinuousMul k] {T R : Type*} [TopologicalSpace T] [CommRing R]
    [Algebra k R] {o o' : T → R} (ho : o ∈ finiteContinuousMaps k T R)
    (ho' : o' ∈ finiteContinuousMaps k T R) : o * o' ∈ finiteContinuousMaps k T R := by
  have h := Submodule.mul_mem_mul ho ho'
  rw [finiteContinuousMaps, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨c, m, rfl⟩, _, ⟨c', m', rfl⟩, rfl⟩
  exact ⟨c * c', m * m', funext fun t => smul_mul_smul_comm _ _ _ _⟩

/-- A criterion for restricted variation, for an affine group `Ǧ` with coordinate ring `A`: the
coordinates of the monodromy given by generators of `A` are continuous maps to finite-dimensional
subspaces of `R`. -/
theorem isContinuousVariation_of_adjoin_eq_top [ContinuousMul k] {A : CommAlgCat.{u} k}
    (e : (G ⋙ forget GrpCat).CorepresentableBy A) {s : Set A} (hs : Algebra.adjoin k s = ⊤)
    {F : Γ ⥤ ActionCategory (G.obj R) PUnit.{u + 1}}
    (h : ∀ (x : Γ), ∀ a ∈ s, (fun γ : x ⟶ x => (e.homEquiv.symm (F.map γ).val).hom a) ∈
      finiteContinuousMaps k (x ⟶ x) R) : IsContinuousVariation F := by
  intro V _ _ _ ρ x v
  let ev (γ : x ⟶ x) : A →ₐ[k] R := (e.homEquiv.symm (F.map γ).val).hom
  have hev (a : A) : (fun γ => ev γ a) ∈ finiteContinuousMaps k (x ⟶ x) R := by
    induction (hs ▸ Algebra.mem_top : a ∈ Algebra.adjoin k s) using Algebra.adjoin_induction with
    | mem a ha => exact h x a ha
    | algebraMap c =>
      have : (fun γ => ev γ (algebraMap k A c)) = fun _ => c • (1 : R) := by
        funext γ
        rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
      rw [this]
      exact smul_mem_finiteContinuousMaps continuous_const _
    | add a b _ _ ha hb => simp only [map_add]; exact Submodule.add_mem _ ha hb
    | mul a b _ _ ha hb => simp only [map_mul]; exact mul_mem_finiteContinuousMaps ha hb
  let u : G.obj A := e.homEquiv (𝟙 A)
  have hu (γ : x ⟶ x) : monodromy F ρ γ = Module.End.baseChangeAlgHom (ev γ)
      (show LinearMap.GeneralLinearGroup A (A ⊗[k] V) from (ρ.app A).hom u).val := by
    have h1 : (F.map γ).val = (G.map (e.homEquiv.symm (F.map γ).val)).hom u :=
      (e.homEquiv.apply_symm_apply _).symm.trans (e.homEquiv_eq _)
    have h2 := congr($(ρ.naturality (e.homEquiv.symm (F.map γ).val)).hom u)
    exact congrArg Units.val ((congrArg (ρ.app R).hom h1).trans h2)
  induction v using TensorProduct.induction_on with
  | zero => simp only [map_zero]; exact Submodule.zero_mem _
  | add v w hv hw => simp only [map_add]; exact Submodule.add_mem _ hv hw
  | tmul r v =>
    simp only [hu, baseChangeAlgHom_tmul]
    generalize (show LinearMap.GeneralLinearGroup A (A ⊗[k] V) from
      (ρ.app A).hom u).val (1 ⊗ₜ v) = w
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero, smul_zero]; exact Submodule.zero_mem _
    | add w w' hw hw' => simp only [map_add, smul_add]; exact Submodule.add_mem _ hw hw'
    | tmul a w =>
      exact linearMap_comp_mem_finiteContinuousMaps
        ((TensorProduct.mk k R V).flip w ∘ₗ LinearMap.mulLeft k r) (hev a)

/-- For discrete groups of loops, restricted variation is the Betti notion: every vector lies in a
finite-dimensional subrepresentation. -/
theorem isContinuousVariation_iff [∀ x : Γ, DiscreteTopology (x ⟶ x)]
    {F : Γ ⥤ ActionCategory (G.obj R) PUnit.{u + 1}} :
    IsContinuousVariation F ↔ IsRestrictedVariation G F :=
  forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
      mem_finiteContinuousMaps_iff_fg

/-! ### Local systems on the classifying groupoid of a group -/

variable (π : Type w) [Group π]

/-- The groupoid with one object and the group of loops `π`. -/
def LoopGroupoid (_ : Type w) : Type :=
  Unit

/-- The object of the groupoid. -/
def LoopGroupoid.base : LoopGroupoid π :=
  ()

/-- Loops compose in `π`, in the order of `SingleObj π`. -/
instance : Groupoid.{w} (LoopGroupoid π) :=
  inferInstanceAs (Groupoid (SingleObj π))

/-- The loops carry the topology of `π`. -/
instance [TopologicalSpace π] (x : LoopGroupoid π) : TopologicalSpace (x ⟶ x) :=
  inferInstanceAs (TopologicalSpace π)

/-- The loops of a discrete group are discrete. -/
instance [TopologicalSpace π] [DiscreteTopology π] (x : LoopGroupoid π) :
    DiscreteTopology (x ⟶ x) :=
  inferInstanceAs (DiscreteTopology π)

variable {π}

/-- The local system given by a homomorphism `π → H`. -/
def localSystemOfHom {H : Type u} [Group H] (r : π →* H) :
    LoopGroupoid π ⥤ ActionCategory H PUnit.{u + 1} where
  obj _ := ActionCategory.objEquiv _ _ PUnit.unit
  map γ := ⟨r γ, rfl⟩
  map_id _ := Subtype.ext (map_one r)
  map_comp γ δ := Subtype.ext (map_mul r (show π from δ) (show π from γ))

/-- A local system is determined by its values on morphisms. -/
lemma localSystem_ext {H : Type u} [Group H] {Γ : Type x} [Groupoid.{w} Γ]
    {F F' : Γ ⥤ ActionCategory H PUnit.{u + 1}}
    (h : ∀ {x y : Γ} (γ : x ⟶ y), @Eq H (F.map γ).val (F'.map γ).val) : F = F' := by
  have key {p q : ActionCategory H PUnit.{u + 1}} (h : p = q) : @Eq H (eqToHom h).val 1 := by
    subst h
    rfl
  refine CategoryTheory.Functor.ext (fun x => (ActionCategory.objEquiv H
    PUnit.{u + 1}).symm.injective (Subsingleton.elim _ _)) fun x y γ => Subtype.ext ?_
  rw [ActionCategory.comp_val, ActionCategory.comp_val, key, key]
  exact (h γ).trans ((mul_one _).trans (one_mul _)).symm

/-- The functor given by an endomorphism of the group of loops. -/
def LoopGroupoid.map (f : π →* π) : LoopGroupoid π ⥤ LoopGroupoid π :=
  SingleObj.mapHom π π f

/-- The functor given by a continuous endomorphism is continuous on loops. -/
lemma LoopGroupoid.continuous_map [TopologicalSpace π] {f : π →* π} (hf : Continuous f)
    (x : LoopGroupoid π) : Continuous fun γ : x ⟶ x => (LoopGroupoid.map f).map γ :=
  hf

end ComplementaryLemmas
