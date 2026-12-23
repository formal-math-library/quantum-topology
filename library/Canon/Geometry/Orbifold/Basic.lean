import Canon.Geometry.Manifold.GeometricStructure.Pseudogroup
import Canon.Topology.Covering.Deck
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.Geometry.Manifold.Instances.Real


open Set TopologicalSpace
universe u v w

variable {H : Type w} [TopologicalSpace H]

structure OrbifoldChart (P : StructureGroupoid H) (X : Type u) [TopologicalSpace X] where
  source : Opens H
  group : Subgroup (source ≃ₜ source)
  finite_group : Finite group
  group_mem : ∀ g ∈ group, ∃ e ∈ P, e.source = source ∧ ∀ x : source, e x = g x
  interior_fixedPoints : ∀ g ∈ group, g ≠ 1 → interior {x | g x = x} = ∅
  proj : source → X
  continuous_proj : Continuous proj
  isOpenMap_proj : IsOpenMap proj
  proj_eq_proj_iff : ∀ x y, proj x = proj y ↔ ∃ g ∈ group, g x = y

variable {P : StructureGroupoid H} {X : Type u} {Y : Type v} [TopologicalSpace X]
  [TopologicalSpace Y]

structure OrbifoldChart.Hom (p : Y → X) (c : OrbifoldChart P Y) (d : OrbifoldChart P X) where
  toFun : c.source → d.source
  mem : ∃ e ∈ P, e.source = c.source ∧ ∀ x : c.source, e x = toFun x
  hom : c.group →* d.group
  map_apply : ∀ (g : c.group) x,
    toFun ((g : c.source ≃ₜ c.source) x) = (hom g : d.source ≃ₜ d.source) (toFun x)
  proj_apply : ∀ x, d.proj (toFun x) = p (c.proj x)

def OrbifoldChart.Compatible (S : Set (OrbifoldChart P X)) (c d : OrbifoldChart P X) : Prop :=
  ∀ x ∈ range c.proj ∩ range d.proj,
    ∃ e ∈ S, x ∈ range e.proj ∧ Nonempty (e.Hom id c) ∧ Nonempty (e.Hom id d)

structure OrbifoldAtlas (P : StructureGroupoid H) (X : Type u) [TopologicalSpace X] where
  atlas : Set (OrbifoldChart P X)
  t2Space : T2Space X
  covers : ∀ x, ∃ c ∈ atlas, x ∈ range c.proj
  compatible : ∀ c ∈ atlas, ∀ d ∈ atlas, OrbifoldChart.Compatible atlas c d

abbrev Orbifold (n : ℕ) (X : Type u) [TopologicalSpace X] :=
  OrbifoldAtlas (continuousGroupoid (EuclideanSpace ℝ (Fin n))) X

abbrev OrbifoldWithBoundary (n : ℕ) [NeZero n] (X : Type u) [TopologicalSpace X] :=
  OrbifoldAtlas (continuousGroupoid (EuclideanHalfSpace n)) X

def OrbifoldChart.isotropy (c : OrbifoldChart P X) (x : c.source) :
    Subgroup (c.source ≃ₜ c.source) where
  carrier := {g | g ∈ c.group ∧ g x = x}
  one_mem' := ⟨c.group.one_mem, rfl⟩
  mul_mem' ha hb := ⟨c.group.mul_mem ha.1 hb.1, by rw [Homeomorph.mul_apply, hb.2, ha.2]⟩
  inv_mem' ha := ⟨c.group.inv_mem ha.1,
    by rw [Homeomorph.inv_apply, Homeomorph.symm_apply_eq, ha.2]⟩

namespace OrbifoldAtlas

noncomputable def isotropyGroup (A : OrbifoldAtlas P X) (x : X) :
    Subgroup ((A.covers x).choose.source ≃ₜ (A.covers x).choose.source) :=
  (A.covers x).choose.isotropy (A.covers x).choose_spec.2.choose

def singularLocus (A : OrbifoldAtlas P X) : Set X := {x | A.isotropyGroup x ≠ ⊥}

def IsManifold (A : OrbifoldAtlas P X) : Prop := A.singularLocus = ∅

def IsChart (A : OrbifoldAtlas P X) (c : OrbifoldChart P X) : Prop :=
  ∀ d ∈ A.atlas, c.Compatible Set.univ d

def IsCovering (A : OrbifoldAtlas P Y) (B : OrbifoldAtlas P X) (p : Y → X) : Prop :=
  Function.Surjective p ∧ ∀ x, ∃ c, B.IsChart c ∧ x ∈ range c.proj ∧ ∀ y ∈ p ⁻¹' range c.proj,
    ∃ d, A.IsChart d ∧ range d.proj = connectedComponentIn (p ⁻¹' range c.proj) y ∧
      ∃ f : d.Hom p c, Function.Surjective f.toFun

def IsGood (B : OrbifoldAtlas P X) : Prop :=
  ∃ (Y : Type u) (_ : TopologicalSpace Y) (A : OrbifoldAtlas P Y) (p : Y → X),
    A.IsCovering B p ∧ A.IsManifold

def IsBad (B : OrbifoldAtlas P X) : Prop := ¬ B.IsGood

def IsUniversalCovering [ConnectedSpace Y] (A : OrbifoldAtlas P Y) (B : OrbifoldAtlas P X)
    (p : Y → X) : Prop :=
  A.IsCovering B p ∧ ∀ (Z : Type v) (_ : TopologicalSpace Z) (_ : ConnectedSpace Z)
    (C : OrbifoldAtlas P Z) (q : Z → X), C.IsCovering B q → ∀ y z, p y = q z →
      p y ∉ B.singularLocus → ∃ f : Y → Z, A.IsCovering C f ∧ q ∘ f = p ∧ f y = z

def fundamentalGroup [ConnectedSpace X] [ConnectedSpace Y] {A : OrbifoldAtlas P Y}
    {B : OrbifoldAtlas P X} {p : Y → X} (_ : A.IsUniversalCovering B p) : Subgroup (Y ≃ₜ Y) :=
  deckTransformations p

end OrbifoldAtlas

abbrev OrbifoldChart.localQuotient (c : OrbifoldChart P X) (K : Subgroup c.group) : Type w :=
  Quot fun x y : c.source => ∃ g ∈ K, (g : c.source ≃ₜ c.source) x = y

def OrbifoldChart.localQuotient.mk (c : OrbifoldChart P X) (K : Subgroup c.group) :
    c.source → c.localQuotient K :=
  Quot.mk _

def OrbifoldChart.localQuotient.toX (c : OrbifoldChart P X) (K : Subgroup c.group) :
    c.localQuotient K → X :=
  Quot.lift c.proj fun x y ⟨g, _, h⟩ => (c.proj_eq_proj_iff x y).2 ⟨g, g.2, h⟩

def OrbifoldChart.localQuotientChart (c : OrbifoldChart P X) (K : Subgroup c.group) :
    OrbifoldChart P (c.localQuotient K) :=
  have mk_eq_mk_iff : ∀ x y : c.source, localQuotient.mk c K x = localQuotient.mk c K y ↔
      ∃ g ∈ K, (g : c.source ≃ₜ c.source) x = y := fun x y => by
    have eqv : Equivalence fun x y : c.source => ∃ g ∈ K, (g : c.source ≃ₜ c.source) x = y :=
      ⟨fun _ => ⟨1, K.one_mem, rfl⟩,
        fun ⟨g, hg, h⟩ => ⟨g⁻¹, K.inv_mem hg, by
          rw [← h, Subgroup.coe_inv, Homeomorph.inv_apply, Homeomorph.symm_apply_apply]⟩,
        fun ⟨g, hg, h⟩ ⟨g', hg', h'⟩ => ⟨g' * g, K.mul_mem hg' hg, by
          rw [Subgroup.coe_mul, Homeomorph.mul_apply, h, h']⟩⟩
    exact ⟨fun h => eqv.eqvGen_iff.1 (Quot.eqvGen_exact h), fun h => Quot.sound h⟩
  { source := c.source
    group := K.map c.group.subtype
    finite_group := by
      have := c.finite_group
      exact Finite.Set.subset (c.group : Set (c.source ≃ₜ c.source))
        (by rintro _ ⟨k, -, rfl⟩; exact k.2)
    group_mem := fun g hg => c.group_mem g (by obtain ⟨k, -, rfl⟩ := hg; exact k.2)
    interior_fixedPoints := fun g hg =>
      c.interior_fixedPoints g (by obtain ⟨k, -, rfl⟩ := hg; exact k.2)
    proj := localQuotient.mk c K
    continuous_proj := continuous_quot_mk
    isOpenMap_proj := fun U hU => by
      refine isQuotientMap_quot_mk.isOpen_preimage.1
        (show IsOpen (localQuotient.mk c K ⁻¹' _) from ?_)
      have : localQuotient.mk c K ⁻¹' (localQuotient.mk c K '' U) =
          ⋃ g : K, ((g : c.group) : c.source ≃ₜ c.source) '' U := by
        ext y
        simp only [mem_preimage, mem_image, mem_iUnion]
        constructor
        · rintro ⟨x, hx, h⟩
          obtain ⟨g, hg, rfl⟩ := (mk_eq_mk_iff x y).1 h
          exact ⟨⟨g, hg⟩, x, hx, rfl⟩
        · rintro ⟨g, x, hx, rfl⟩
          exact ⟨x, hx, (mk_eq_mk_iff _ _).2 ⟨g, g.2, rfl⟩⟩
      rw [this]
      exact isOpen_iUnion fun g => (Homeomorph.isOpenMap _) U hU
    proj_eq_proj_iff := fun x y => by
      rw [mk_eq_mk_iff]
      constructor
      · rintro ⟨g, hg, h⟩
        exact ⟨g, ⟨g, hg, rfl⟩, h⟩
      · rintro ⟨_, ⟨g, hg, rfl⟩, h⟩
        exact ⟨g, hg, h⟩ }

abbrev OrbifoldChart.fiberProduct (c : OrbifoldChart P X) (Γ₁ Γ₂ : Subgroup c.group) : Type w :=
  Σ q : DoubleCoset.Quotient (Γ₂ : Set c.group) Γ₁,
    c.localQuotient (Γ₁ ⊓ Γ₂.comap (MulAut.conj q.out).toMonoidHom)

noncomputable def OrbifoldChart.fiberProductChart (c : OrbifoldChart P X) (Γ₁ Γ₂ : Subgroup c.group)
    (q : DoubleCoset.Quotient (Γ₂ : Set c.group) Γ₁) : OrbifoldChart P (c.fiberProduct Γ₁ Γ₂) :=
  let d := c.localQuotientChart (Γ₁ ⊓ Γ₂.comap (MulAut.conj q.out).toMonoidHom)
  { source := d.source
    group := d.group
    finite_group := d.finite_group
    group_mem := d.group_mem
    interior_fixedPoints := d.interior_fixedPoints
    proj := fun x => ⟨q, d.proj x⟩
    continuous_proj := continuous_sigmaMk.comp d.continuous_proj
    isOpenMap_proj := isOpenMap_sigmaMk.comp d.isOpenMap_proj
    proj_eq_proj_iff := fun x y => by
      rw [← d.proj_eq_proj_iff]
      exact sigma_mk_injective.eq_iff }

noncomputable def OrbifoldChart.fiberProductMap (c : OrbifoldChart P X)
    (Γ₁ Γ₂ : Subgroup c.group) :
    c.fiberProduct Γ₁ Γ₂ → c.localQuotient Γ₁ × c.localQuotient Γ₂ := fun z =>
  (Quot.lift (Quot.mk _) (fun _ _ ⟨g, hg, h⟩ => Quot.sound ⟨g, hg.1, h⟩) z.2,
    Quot.lift (fun x => Quot.mk _ ((z.1.out : c.source ≃ₜ c.source) x))
      (fun _ _ ⟨g, hg, h⟩ => Quot.sound ⟨_, hg.2, by
        simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply,
          Subgroup.coe_mul, InvMemClass.coe_inv, Homeomorph.mul_apply, Homeomorph.inv_apply,
          Homeomorph.symm_apply_apply, ← h]⟩) z.2)

def Orbifold.IsSuborbifold {n : ℕ} (A : Orbifold n X) (d : ℕ) (S : Set X) : Prop :=
  d ≤ n ∧ ∀ x ∈ S, ∃ c, A.IsChart c ∧ x ∈ range c.proj ∧
    c.proj ⁻¹' S =
      {y : c.source | ∀ i : Fin n, d ≤ i.val → (y : EuclideanSpace ℝ (Fin n)) i = 0}

noncomputable def EuclideanHalfSpace.fold (n : ℕ) [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanHalfSpace n :=
  ⟨x + (|x 0| - x 0) • EuclideanSpace.single 0 1, by
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul, mul_one,
      add_sub_cancel, abs_nonneg]⟩

structure MirrorOrbifold (n : ℕ) [NeZero n] (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] extends Orbifold n M where
  double : ∀ x : M, ∃ c ∈ atlas, x ∈ range c.proj ∧
    (∀ y : c.source, EuclideanHalfSpace.fold n y ∈ (chartAt (EuclideanHalfSpace n) x).target ∧
      c.proj y = (chartAt (EuclideanHalfSpace n) x).symm (EuclideanHalfSpace.fold n y)) ∧
    ∀ g : c.source ≃ₜ c.source, g ∈ c.group ↔ g = 1 ∨ ∀ y, (g y : EuclideanSpace ℝ (Fin n)) =
      (y : EuclideanSpace ℝ (Fin n)) -
        (2 * (y : EuclideanSpace ℝ (Fin n)) 0) • EuclideanSpace.single 0 1
