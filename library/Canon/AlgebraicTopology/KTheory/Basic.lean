import Canon.AlgebraicTopology.CharacteristicClass.Universal
import Canon.Topology.VectorBundle.Constructions
import Canon.CategoryTheory.Limits.Basic
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
/-!
# Complex K-theory of spaces

Complex vector bundles on a topological space, their isomorphism classes and Whitney sums, stable
equivalence, the Grothendieck ring of their classes, and the space `BU`.
-/

open Topology

namespace Algebra.GrothendieckAddGroup

variable {M : Type*} [CommSemiring M]

/-- The multiplication of the Grothendieck ring `G(M)`: the product of `M`, extended bilinearly
(`lift` in each variable), so that `of a * of b = of (a * b)`.
See more: May, A concise course in algebraic topology, §1, unnumbered, prose (p. 203).
Catalogue: ht-con-grothendieck-group-construction. -/
noncomputable def mulHom :
    GrothendieckAddGroup M →+ GrothendieckAddGroup M →+ GrothendieckAddGroup M :=
  lift
    { toFun := fun a => lift (of.comp (AddMonoidHom.mulLeft a))
      map_zero' := lift.symm.injective (AddMonoidHom.ext fun b => by
        simp only [Equiv.symm_apply_apply, AddMonoidHom.coe_comp, AddMonoidHom.coe_mk,
          AddHom.toFun_eq_coe, ZeroHom.coe_mk, AddMonoidHom.coe_mulLeft, Function.comp_apply,
          zero_mul, map_zero, lift_symm_apply, AddMonoidHom.zero_comp, AddMonoidHom.zero_apply])
      map_add' := fun a a' => lift.symm.injective (AddMonoidHom.ext fun b => by
        have h := fun (f : M →+ GrothendieckAddGroup M) =>
          DFunLike.congr_fun (lift.symm_apply_apply f) b
        simp only [lift_symm_apply, AddMonoidHom.comp_apply, AddMonoidHom.add_apply] at h ⊢
        rw [h, h, h]
        simp only [AddMonoidHom.coe_comp, AddMonoidHom.coe_mk, AddHom.toFun_eq_coe,
          ZeroHom.coe_mk, AddMonoidHom.coe_mulLeft, Function.comp_apply, add_mul, map_add]) }

/-- The *Grothendieck ring* of a commutative semiring `M`: Mathlib's group `G(M)` with the
multiplication `mulHom` and unit `of 1`; it is commutative.
See more: May, A concise course in algebraic topology, §1, unnumbered, prose (p. 203).
Catalogue: ht-con-grothendieck-group-construction. -/
noncomputable instance instCommRing : CommRing (GrothendieckAddGroup M) :=
  have lift_of : ∀ {G : Type _} [AddCommGroup G] (f : M →+ G) (m : M), lift f (of m) = f m :=
    fun f m => DFunLike.congr_fun (lift.symm_apply_apply f) m
  have ext : ∀ {G : Type _} [AddCommGroup G] {f g : GrothendieckAddGroup M →+ G},
      (∀ m, f (of m) = g (of m)) → f = g := fun h =>
    lift.symm.injective (AddMonoidHom.ext fun m => h m)
  have mul_of : ∀ a b : M, mulHom (of a) (of b) = of (a * b) := fun a b => by
    rw [mulHom, lift_of]; exact lift_of _ b
  have comm : ∀ x y : GrothendieckAddGroup M, mulHom x y = mulHom y x := fun x y =>
    DFunLike.congr_fun (ext (f := mulHom.flip y) (g := mulHom y) fun a =>
      DFunLike.congr_fun (ext (f := mulHom (of a)) (g := mulHom.flip (of a)) fun b =>
        (mul_of a b).trans ((congrArg of (mul_comm a b)).trans (mul_of b a).symm)) y) x
  { (inferInstance : AddCommGroup (GrothendieckAddGroup M)) with
    mul := fun x y => mulHom x y
    one := of 1
    left_distrib := fun x y z => map_add (mulHom x) y z
    right_distrib := fun x y z => by
      show mulHom (x + y) z = mulHom x z + mulHom y z
      rw [map_add, AddMonoidHom.add_apply]
    zero_mul := fun x => by
      show mulHom 0 x = 0
      rw [map_zero, AddMonoidHom.zero_apply]
    mul_zero := fun x => map_zero (mulHom x)
    mul_assoc := fun x y z => DFunLike.congr_fun
      (ext (f := (mulHom.flip z).comp (mulHom.flip y)) (g := mulHom.flip (mulHom y z)) fun a =>
        DFunLike.congr_fun (ext (f := (mulHom.flip z).comp (mulHom (of a)))
          (g := (mulHom (of a)).comp (mulHom.flip z)) fun b =>
          DFunLike.congr_fun (ext (f := mulHom (mulHom (of a) (of b)))
            (g := (mulHom (of a)).comp (mulHom (of b))) fun c => by
            simp only [AddMonoidHom.comp_apply, mul_of, mul_assoc]) z) y) x
    one_mul := fun x => DFunLike.congr_fun
      (ext (f := mulHom (of 1)) (g := AddMonoidHom.id _) fun a => by
        rw [mul_of, one_mul]; rfl) x
    mul_one := fun x => (comm x (of 1)).trans (DFunLike.congr_fun
      (ext (f := mulHom (of 1)) (g := AddMonoidHom.id _) fun a => by
        rw [mul_of, one_mul]; rfl) x)
    mul_comm := comm }

/-- The map `of : M → G(M)` as a ring homomorphism into the Grothendieck ring.
See more: May, A concise course in algebraic topology, §1, unnumbered, prose (p. 203).
Catalogue: ht-con-grothendieck-group-construction. -/
noncomputable def ofRingHom : M →+* GrothendieckAddGroup M where
  toFun := of
  map_one' := rfl
  map_mul' a b := by
    have h₁ : ∀ f : M →+ GrothendieckAddGroup M →+ GrothendieckAddGroup M, lift f (of a) = f a :=
      fun f => DFunLike.congr_fun (lift.symm_apply_apply f) a
    have h₂ : ∀ f : M →+ GrothendieckAddGroup M, lift f (of b) = f b :=
      fun f => DFunLike.congr_fun (lift.symm_apply_apply f) b
    show of (a * b) = mulHom (of a) (of b)
    rw [mulHom, h₁]
    exact (h₂ (of.comp (AddMonoidHom.mulLeft a))).symm
  map_zero' := map_zero of
  map_add' := map_add of

end Algebra.GrothendieckAddGroup

namespace Bundle

variable (X : Type*) [TopologicalSpace X]

/-- A *complex vector bundle* over `X`: complex vector spaces `E x` and a topology on the total
space `TotalSpace ℂ E = {(x, v) | v ∈ E x}` (the `ℂ` in `TotalSpace ℂ E` is only Mathlib's tag)
with continuous projection, locally trivial: every `x` has an open neighbourhood `U` and fibrewise
linear maps `φ_y : E y → F`, `ψ_y : F → E y`, mutually inverse for `y ∈ U`, onto a
finite-dimensional `F`, with `⟨y, v⟩ ↦ (y, φ_y v)` and `(y, w) ↦ ⟨y, ψ_y w⟩` continuous over `U`.
The model `F` may change from one neighbourhood to another, so the rank is locally constant, not
constant. The fibres all have dimension `n` exactly when the bundle is isomorphic to a vector bundle
of Mathlib with fibre `ℂⁿ` (`Bundle.ComplexVectorBundle.exists_ofVectorBundle_isomorphic_iff`).
See more: May, A concise course in algebraic topology, §1, unnumbered, prose (p. 203).
Catalogue: ht-def-vect-x-the-semi-ring-of-vector-bundles-over-x. -/
structure ComplexVectorBundle where
  /-- The fibre `E x` over `x`. -/
  E : X → Type
  [addCommGroup : ∀ x, AddCommGroup (E x)]
  [module : ∀ x, Module ℂ (E x)]
  /-- The topology of the total space. -/
  [totalSpace : TopologicalSpace (TotalSpace ℂ E)]
  continuous_proj : Continuous (TotalSpace.proj : TotalSpace ℂ E → X)
  /-- Local triviality over an open `U ∋ x` with a finite-dimensional model fibre `F`. -/
  locallyTrivial : ∀ x : X, ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : NormedSpace ℂ F)
    (_ : FiniteDimensional ℂ F) (U : Set X) (φ : ∀ y, E y →ₗ[ℂ] F) (ψ : ∀ y, F →ₗ[ℂ] E y),
    IsOpen U ∧ x ∈ U ∧ (∀ y ∈ U, ∀ v, ψ y (φ y v) = v) ∧ (∀ y ∈ U, ∀ w, φ y (ψ y w) = w) ∧
    ContinuousOn (fun p : TotalSpace ℂ E => (p.proj, φ p.proj p.snd)) (TotalSpace.proj ⁻¹' U) ∧
    ContinuousOn (fun q : X × F => (⟨q.1, ψ q.1 q.2⟩ : TotalSpace ℂ E)) (U ×ˢ Set.univ)

variable {X}

namespace ComplexVectorBundle

attribute [instance] addCommGroup ComplexVectorBundle.module totalSpace

/-- A Mathlib vector bundle `E` with finite-dimensional model fibre `F` (`FiberBundle F E`,
`VectorBundle ℂ F E`, constant rank `finrank ℂ F`) as a complex vector bundle; `TotalSpace ℂ E`
carries the topology of `TotalSpace F E`.
See more: May, A concise course in algebraic topology, §1, unnumbered, prose (p. 203).
Catalogue: ht-def-vect-x-the-semi-ring-of-vector-bundles-over-x. -/
noncomputable def ofVectorBundle (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] (E : X → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    [VectorBundle ℂ F E] : ComplexVectorBundle X :=
  letI : TopologicalSpace (TotalSpace ℂ E) :=
    TopologicalSpace.induced (fun p => (⟨p.1, p.2⟩ : TotalSpace F E)) inferInstance
  have hc : IsInducing fun p : TotalSpace ℂ E => (⟨p.1, p.2⟩ : TotalSpace F E) :=
    Topology.IsInducing.induced _
  { E := E
    continuous_proj := (FiberBundle.continuous_proj F E).comp hc.continuous
    locallyTrivial := fun x => by
      let e := trivializationAt F E x
      refine ⟨F, inferInstance, inferInstance, inferInstance, e.baseSet,
        fun y => e.linearMapAt ℂ y, fun y => e.symmₗ ℂ y, e.open_baseSet,
        FiberBundle.mem_baseSet_trivializationAt' x, fun y hy v => e.symmₗ_linearMapAt hy v,
        fun y hy w => e.linearMapAt_symmₗ hy w, ?_, ?_⟩
      · refine ContinuousOn.congr (e.continuousOn.comp hc.continuous.continuousOn
          fun p hp =>
          e.mem_source.2 (show (⟨p.1, p.2⟩ : TotalSpace F E).proj ∈ e.baseSet from hp))
          fun p hp => ?_
        have hp' : (⟨p.1, p.2⟩ : TotalSpace F E).proj ∈ e.baseSet := hp
        exact Prod.ext (e.coe_fst' hp').symm (congrFun (e.coe_linearMapAt_of_mem hp') p.2)
      · refine hc.continuousOn_iff.2 (e.continuousOn_symm.congr fun q hq => ?_)
        show (⟨q.1, e.symmₗ ℂ q.1 q.2⟩ : TotalSpace F E) = ⟨q.1, e.symm q.1 q.2⟩
        rw [e.symmₗ_apply hq.1] }

/-- `ξ ≅ η`: fibrewise linear isomorphisms `h_x` with `⟨x, v⟩ ↦ ⟨x, h_x v⟩` a homeomorphism.
See more: May, A concise course in algebraic topology, §1, unnumbered, prose (p. 203).
Catalogue: ht-def-vect-x-the-semi-ring-of-vector-bundles-over-x. -/
def Isomorphic (ξ η : ComplexVectorBundle X) : Prop :=
  ∃ h : ∀ x, ξ.E x ≃ₗ[ℂ] η.E x,
    Continuous (fun p : TotalSpace ℂ ξ.E => (⟨p.proj, h p.proj p.snd⟩ : TotalSpace ℂ η.E)) ∧
    Continuous fun p : TotalSpace ℂ η.E =>
      (⟨p.proj, (h p.proj).symm p.snd⟩ : TotalSpace ℂ ξ.E)

variable (X) in
/-- Isomorphism of complex vector bundles over `X` is an equivalence relation.
See more: May, A concise course in algebraic topology, §1, unnumbered, prose (p. 203).
Catalogue: ht-def-vect-x-the-semi-ring-of-vector-bundles-over-x. -/
def isoSetoid : Setoid (ComplexVectorBundle X) where
  r := Isomorphic
  iseqv :=
    { refl := fun ξ => ⟨fun x => LinearEquiv.refl ℂ (ξ.E x), continuous_id, continuous_id⟩
      symm := fun ⟨h, h₁, h₂⟩ =>
        ⟨fun x => (h x).symm, h₂, by simpa only [LinearEquiv.symm_symm] using h₁⟩
      trans := fun ⟨h, h₁, h₂⟩ ⟨k, k₁, k₂⟩ =>
        ⟨fun x => (h x).trans (k x), k₁.comp h₁, h₂.comp k₂⟩ }

/-- The topology of the total space of the Whitney sum `ξ ⊕ η`, induced by the diagonal
`⟨x, (v, w)⟩ ↦ (⟨x, v⟩, ⟨x, w⟩)` into `E(ξ) × E(η)`.
See more: May, A concise course in algebraic topology, §1, unnumbered, prose (p. 203).
Catalogue: ht-def-vect-x-the-semi-ring-of-vector-bundles-over-x. -/
noncomputable instance whitneySumTopology (ξ η : ComplexVectorBundle X) :
    TopologicalSpace (TotalSpace ℂ fun x => ξ.E x × η.E x) :=
  TopologicalSpace.induced
    (fun p => ((⟨p.1, p.2.1⟩ : TotalSpace ℂ ξ.E), (⟨p.1, p.2.2⟩ : TotalSpace ℂ η.E)))
    inferInstance

/-- The *Whitney sum* `ξ ⊕ η`: fibres `E_ξ x × E_η x`, total space
`{(v, w) | π v = π w} ⊆ E(ξ) × E(η)`.
See more: May, A concise course in algebraic topology, §1, unnumbered, prose (p. 203).
Catalogue: ht-def-vect-x-the-semi-ring-of-vector-bundles-over-x. -/
noncomputable def whitneySum (ξ η : ComplexVectorBundle X) : ComplexVectorBundle X where
  E x := ξ.E x × η.E x
  continuous_proj := (ξ.continuous_proj.comp continuous_fst).comp (IsInducing.induced
    fun p : TotalSpace ℂ (fun x => ξ.E x × η.E x) =>
      ((⟨p.1, p.2.1⟩ : TotalSpace ℂ ξ.E), (⟨p.1, p.2.2⟩ : TotalSpace ℂ η.E))).continuous
  locallyTrivial x := by
    have d : IsInducing fun p : TotalSpace ℂ (fun x => ξ.E x × η.E x) =>
        ((⟨p.1, p.2.1⟩ : TotalSpace ℂ ξ.E), (⟨p.1, p.2.2⟩ : TotalSpace ℂ η.E)) :=
      IsInducing.induced _
    obtain ⟨F₁, _, _, _, U₁, φ₁, ψ₁, hU₁, hx₁, h₁, h₁', c₁, c₁'⟩ := ξ.locallyTrivial x
    obtain ⟨F₂, _, _, _, U₂, φ₂, ψ₂, hU₂, hx₂, h₂, h₂', c₂, c₂'⟩ := η.locallyTrivial x
    refine ⟨F₁ × F₂, inferInstance, inferInstance, inferInstance, U₁ ∩ U₂,
      fun y => (φ₁ y).prodMap (φ₂ y), fun y => (ψ₁ y).prodMap (ψ₂ y), hU₁.inter hU₂,
      ⟨hx₁, hx₂⟩, fun y hy v => Prod.ext (h₁ y hy.1 v.1) (h₂ y hy.2 v.2),
      fun y hy w => Prod.ext (h₁' y hy.1 w.1) (h₂' y hy.2 w.2), ?_, ?_⟩
    · have k₁ : ContinuousOn
          (fun p : TotalSpace ℂ (fun x => ξ.E x × η.E x) => (p.proj, φ₁ p.proj p.snd.1))
          (TotalSpace.proj ⁻¹' (U₁ ∩ U₂)) :=
        c₁.comp (continuous_fst.comp d.continuous).continuousOn
          fun p (hp : p.proj ∈ U₁ ∩ U₂) => hp.1
      have k₂ : ContinuousOn
          (fun p : TotalSpace ℂ (fun x => ξ.E x × η.E x) => (p.proj, φ₂ p.proj p.snd.2))
          (TotalSpace.proj ⁻¹' (U₁ ∩ U₂)) :=
        c₂.comp (continuous_snd.comp d.continuous).continuousOn
          fun p (hp : p.proj ∈ U₁ ∩ U₂) => hp.2
      exact (continuous_fst.comp_continuousOn k₁).prodMk
        ((continuous_snd.comp_continuousOn k₁).prodMk (continuous_snd.comp_continuousOn k₂))
    · refine d.continuousOn_iff.2 ?_
      exact ContinuousOn.prodMk
        (c₁'.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
          fun q hq => ⟨hq.1.1, trivial⟩)
        (c₂'.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
          fun q hq => ⟨hq.1.2, trivial⟩)

/-- The trivial bundle `εⁿ = X × ℂⁿ`; `ε⁰` is the zero bundle.
See more: May, A concise course in algebraic topology, §1, unnumbered, prose (p. 203).
Catalogue: ht-def-vect-x-the-semi-ring-of-vector-bundles-over-x. -/
noncomputable def trivial (n : ℕ) : ComplexVectorBundle X :=
  ofVectorBundle (Fin n → ℂ) (Trivial X (Fin n → ℂ))

/-- *Stable equivalence*: `ζ ⊕ ε^a ≅ ξ ⊕ ε^b` with `m + a = n + b = q`, `m`, `n` the dimensions
(at every point, the dimensions being locally constant).
See more: May, A concise course in algebraic topology, §1, unnumbered, prose (p. 204).
Catalogue: ht-con-bu. -/
def StablyEquivalent (ζ ξ : ComplexVectorBundle X) : Prop :=
  ∃ a b : ℕ, (∀ x, Module.finrank ℂ (ζ.E x) + a = Module.finrank ℂ (ξ.E x) + b) ∧
    (ζ.whitneySum (trivial a)).Isomorphic (ξ.whitneySum (trivial b))

end ComplexVectorBundle

open ComplexVectorBundle

variable (X) in
/-- `Vect(X)`: the isomorphism classes of complex vector bundles over `X`.
May assumes `X` compact unless otherwise specified; here `X` is any topological space, and a
statement that needs compactness (a complement `ξ ⊕ η ≅ εᵠ`, `EU(X) ≅ K̃(X)`,
`K(X) ≅ [X₊, BU × ℤ]`) must assume it. This module gives `Vect(X)` with its Whitney-sum monoid
only. Not claimed: the semi-ring product of `Vect(X)` (the internal tensor product of bundles, unit
`[ε¹]`), which is not constructed here.
See more: May, A concise course in algebraic topology, §1, unnumbered, prose (p. 203).
Catalogue: ht-def-vect-x-the-semi-ring-of-vector-bundles-over-x. -/
def Vect : Type _ := Quotient (isoSetoid X)

/-- The class `[ξ] ∈ Vect(X)` of a bundle.
See more: May, A concise course in algebraic topology, §1, unnumbered, prose (p. 203).
Catalogue: ht-def-vect-x-the-semi-ring-of-vector-bundles-over-x. -/
def Vect.mk (ξ : ComplexVectorBundle X) : Vect X := Quotient.mk _ ξ

/-- The zero of `Vect(X)`: the class of the zero bundle `ε⁰`.
See more: May, A concise course in algebraic topology, §1, unnumbered, prose (p. 203).
Catalogue: ht-def-vect-x-the-semi-ring-of-vector-bundles-over-x. -/
noncomputable instance : Zero (Vect X) := ⟨Vect.mk (trivial 0)⟩

/-- The sum of `Vect(X)`: `[ξ] + [η] = [ξ ⊕ η]`.
See more: May, A concise course in algebraic topology, §1, unnumbered, prose (p. 203).
Catalogue: ht-def-vect-x-the-semi-ring-of-vector-bundles-over-x. -/
noncomputable instance : Add (Vect X) :=
  ⟨Quotient.map₂ whitneySum fun ξ ξ' ⟨h, h₁, h₂⟩ η η' ⟨k, k₁, k₂⟩ =>
    have d := fun (α β : ComplexVectorBundle X) => (IsInducing.induced _ :
      IsInducing fun p : TotalSpace ℂ (fun x => α.E x × β.E x) =>
        ((⟨p.1, p.2.1⟩ : TotalSpace ℂ α.E), (⟨p.1, p.2.2⟩ : TotalSpace ℂ β.E)))
    ⟨fun x => (h x).prodCongr (k x),
      (d ξ' η').continuous_iff.2 ((h₁.comp (continuous_fst.comp (d ξ η).continuous)).prodMk
        (k₁.comp (continuous_snd.comp (d ξ η).continuous))),
      (d ξ η).continuous_iff.2 ((h₂.comp (continuous_fst.comp (d ξ' η').continuous)).prodMk
        (k₂.comp (continuous_snd.comp (d ξ' η').continuous)))⟩⟩

/-- `Vect(X)` is an abelian monoid under Whitney sum.
See more: May, A concise course in algebraic topology, §1, unnumbered, prose (p. 203).
Catalogue: ht-def-vect-x-the-semi-ring-of-vector-bundles-over-x. -/
noncomputable instance : AddCommMonoid (Vect X) :=
  have d := fun (α β : ComplexVectorBundle X) => (IsInducing.induced _ :
    IsInducing fun p : TotalSpace ℂ (fun x => α.E x × β.E x) =>
      ((⟨p.1, p.2.1⟩ : TotalSpace ℂ α.E), (⟨p.1, p.2.2⟩ : TotalSpace ℂ β.E)))
  have t₀ : IsInducing fun p : TotalSpace ℂ (trivial 0 : ComplexVectorBundle X).E =>
      (p.proj, (p.snd : Fin 0 → ℂ)) :=
    (Trivial.isInducing_toProd X (Fin 0 → ℂ)).comp (IsInducing.induced
      fun p : TotalSpace ℂ (trivial 0 : ComplexVectorBundle X).E =>
        (⟨p.1, p.2⟩ : TotalSpace (Fin 0 → ℂ) (Trivial X (Fin 0 → ℂ))))
  have comm : ∀ a b : Vect X, a + b = b + a := fun a b => Quotient.inductionOn₂ a b fun ξ η =>
    Quotient.sound ⟨fun x => LinearEquiv.prodComm ℂ _ _,
      (d η ξ).continuous_iff.2 (continuous_swap.comp (d ξ η).continuous),
      (d ξ η).continuous_iff.2 (continuous_swap.comp (d η ξ).continuous)⟩
  have zero_add : ∀ a : Vect X, 0 + a = a := fun a => Quotient.inductionOn a fun ξ =>
    haveI (x : X) : Unique ((trivial 0 : ComplexVectorBundle X).E x) :=
      inferInstanceAs (Unique (Fin 0 → ℂ))
    Quotient.sound ⟨fun x => LinearEquiv.uniqueProd,
      continuous_snd.comp (d (trivial 0) ξ).continuous,
      (d (trivial 0) ξ).continuous_iff.2 ((t₀.continuous_iff.2 (ξ.continuous_proj.prodMk
        (continuous_of_const fun _ _ => Subsingleton.elim (α := Fin 0 → ℂ) _ _))).prodMk
        continuous_id)⟩
  { add_assoc := fun a b c => Quotient.inductionOn₃ a b c fun ξ η ζ =>
      Quotient.sound ⟨fun x => LinearEquiv.prodAssoc ℂ _ _ _,
        (d ξ (η.whitneySum ζ)).continuous_iff.2
          ((continuous_fst.comp ((d ξ η).continuous.comp
            (continuous_fst.comp (d (ξ.whitneySum η) ζ).continuous))).prodMk
          ((d η ζ).continuous_iff.2 ((continuous_snd.comp ((d ξ η).continuous.comp
            (continuous_fst.comp (d (ξ.whitneySum η) ζ).continuous))).prodMk
            (continuous_snd.comp (d (ξ.whitneySum η) ζ).continuous)))),
        (d (ξ.whitneySum η) ζ).continuous_iff.2
          (((d ξ η).continuous_iff.2
            ((continuous_fst.comp (d ξ (η.whitneySum ζ)).continuous).prodMk
            (continuous_fst.comp ((d η ζ).continuous.comp
              (continuous_snd.comp (d ξ (η.whitneySum ζ)).continuous))))).prodMk
          (continuous_snd.comp ((d η ζ).continuous.comp
            (continuous_snd.comp (d ξ (η.whitneySum ζ)).continuous))))⟩
    zero_add, add_comm := comm
    add_zero := fun a => (comm a 0).trans (zero_add a)
    nsmul := nsmulRec }

variable (X) in
/-- Complex K-theory `K(X) = G(Vect(X))`, of virtual bundles; `[ξ]` is `of (Vect.mk ξ)`.
`X` is any topological space (May's standing assumption `X` compact is not imposed). For non-compact
`X` May (p. 205) defines `K(X)` as `[X₊, BU × ℤ]` instead; agreement of this group with that one is
not claimed. Here `K(X)` is
the Grothendieck group of the Whitney-sum monoid `Vect(X)`. Not claimed: the ring structure of
`K(X)`, which needs the semi-ring product of `Vect(X)` (tensor product), not constructed here.
See more: May, A concise course in algebraic topology, Definition, §1, unnumbered (p. 203).
See more: Lurie, Higher algebra, p. 8, prose, unnumbered (p. 8).
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Randal-Williams, Characteristic classes and K-theory, Definition 3.1.1; May, A Concise
Course in Algebraic Topology; Cohen, Bundles, Homotopy, and Manifolds, Definition 3.14.
Original citation: Hatcher, Vector Bundles and K-Theory, §2.1.
See more: Randal-Williams, Characteristic classes and K-theory, Definition 3.1.1; May, A Concise
Course in Algebraic Topology; Cohen, Bundles, Homotopy, and Manifolds, Definition 3.14.
Original citation: Hatcher, Vector Bundles and K-Theory, Ch. 2.
See more: Randal-Williams, Characteristic classes and K-theory, Definition 3.1.1; May, A Concise
Course in Algebraic Topology; Cohen, Bundles, Homotopy, and Manifolds, Definition 3.14.
See more: Lurie, A survey of elliptic cohomology, §1.1, unnumbered (p. 2).
Catalogue: ht-def-complex-k-theory-2. -/
abbrev ComplexKTheory : Type _ := Algebra.GrothendieckAddGroup (Vect X)

variable (X) in
/-- `EU(X)`: the stable equivalence classes of complex vector bundles over `X`.
`X` is any topological space (May's standing assumption `X` compact is not imposed); that `EU(X)` is
a group, `EU(X) ≅ K̃(X)`, needs compactness and is not claimed here.
See more: May, A concise course in algebraic topology, §1, unnumbered, prose (p. 204).
Catalogue: ht-con-bu. -/
def StableVect : Type _ := Quot (StablyEquivalent (X := X))

end Bundle

namespace BU

/-- The inclusion `iₙ : BU(n) → BU(n+1)`, `W ↦ ℂe₀ ⊕ σW`, `σ` the shift `eⱼ ↦ eⱼ₊₁` of `ℂ^∞`.
See more: May, A concise course in algebraic topology, §1, unnumbered, prose (p. 204).
Catalogue: ht-con-bu. -/
noncomputable def inclusion {n : ℕ} (W : BU n) : BU (n + 1) :=
  haveI := FiniteDimensional.of_rank_eq_nat W.2
  let b := Module.finBasisOfFinrankEq ℂ W.1 (Module.finrank_eq_of_rank_eq W.2)
  let σ : ComplexInfinity →ₗ[ℂ] ComplexInfinity := Finsupp.lmapDomain ℂ ℂ Nat.succ
  have hσ : Function.Injective σ := Finsupp.mapDomain_injective Nat.succ_injective
  StiefelManifold.span ⟨Fin.cons (Finsupp.single 0 1 : ComplexInfinity) fun j => σ (b j), by
    refine linearIndependent_finCons.2 ⟨(b.linearIndependent.map' W.1.subtype
      (Submodule.ker_subtype _)).map' σ (LinearMap.ker_eq_bot.2 hσ), fun h => ?_⟩
    obtain ⟨f, hf⟩ := LinearMap.mem_range.1 (Submodule.span_le.2 (by
      rintro _ ⟨j, rfl⟩; exact LinearMap.mem_range_self σ _) h)
    have h0 : @DFunLike.coe (ℕ →₀ ℂ) ℕ (fun _ => ℂ) _ (σ f) 0 = 0 :=
      Finsupp.mapDomain_of_notMem_range (f : ℕ →₀ ℂ) 0
        (by rintro ⟨k, hk⟩; exact Nat.succ_ne_zero k hk)
    rw [hf] at h0
    exact one_ne_zero (Finsupp.single_eq_same.symm.trans h0)⟩

/-- `BU = colim BU(n)` along the `iₙ`: `∐ₙ BU(n)` modulo `W ∼ iₙ W` (the union's topology).
See more: May, A concise course in algebraic topology, §1, unnumbered, prose (p. 204).
Catalogue: ht-con-bu. -/
def Colimit : Type := Quot fun a b : Σ n, BU n => b = ⟨a.1 + 1, inclusion a.2⟩

/-- The topology of `BU`: the quotient topology of `∐ₙ BU(n) → BU`.
See more: May, A concise course in algebraic topology, §1, unnumbered, prose (p. 204).
Catalogue: ht-con-bu. -/
instance : TopologicalSpace Colimit := inferInstanceAs (TopologicalSpace (Quot _))

/-- The canonical map `BU(n) → BU` of the colimit, `W ↦ [W]`.
See more: May, A concise course in algebraic topology, §1, unnumbered, prose (p. 204).
Catalogue: ht-con-bu. -/
def Colimit.ι (n : ℕ) : C(BU n, Colimit) :=
  ⟨fun W => Quot.mk _ ⟨n, W⟩, continuous_quot_mk.comp continuous_sigmaMk⟩

end BU
