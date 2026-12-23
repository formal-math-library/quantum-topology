/-
Induced modules over affine Kac-Moody algebras as spaces.
-/
import Canon.Lemmas.ComplementaryLemmas.KacMoodyModules.Polar

/-!
# The size of the induced modules

The module over the affine algebra `ĝ_κ` induced from a representation `V` of `g` is, as a space,
the tensor product of the enveloping algebra of `t⁻¹ g[t⁻¹]` with `V`.  In particular `V` lies in
it, so the induced module is not zero unless `V` is.

## Main definitions

* `ComplementaryLemmas.KacMoodyModules.polarHom`: the enveloping algebra of `t⁻¹ g[t⁻¹]` in that of the
  affine algebra.

## Main results

* `ComplementaryLemmas.KacMoodyModules.bijective_polarTensor`: the induced module as a space.
* `ComplementaryLemmas.KacMoodyModules.toInduced_injective`: a representation lies in its induced module.
* `ComplementaryLemmas.KacMoodyModules.vacuum_ne_zero`: the vacuum module is not zero.
-/

universe u v w

open scoped TensorProduct
open LieAlgebra FormalAffineKacMoody LieModule.Cohomology ComplementaryLemmas.Sugawara

noncomputable section

namespace ComplementaryLemmas.KacMoodyModules

attribute [local instance 100] LieRing.ofAssociativeRing

section Span

open UniversalEnvelopingAlgebra

variable {k L A M : Type*} [Field k] [LieRing L] [LieAlgebra k L] [Ring A] [Algebra k A]
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
  (φ : L →ₗ⁅k⁆ A) {u p : LieSubalgebra k L}

/-- Let a Lie algebra be the sum of subalgebras `u` and `p`, and let `p` keep a set `X` of vectors
of a module.  Then the span of `U(u) X` is stable under the whole Lie algebra. -/
theorem smul_mem_span_of_sup_eq_top (hc : u.toSubmodule ⊔ p.toSubmodule = ⊤) {X : Set M}
    (hX : ∀ z ∈ p, ∀ x ∈ X, φ z • x ∈ X) (z : L) {y : M}
    (hy : y ∈ Submodule.span k {y | ∃ w, ∃ x ∈ X, y = lift k (φ.comp u.incl) w • x}) :
    φ z • y ∈ Submodule.span k {y | ∃ w, ∃ x ∈ X, y = lift k (φ.comp u.incl) w • x} := by
  set ψ := lift k (φ.comp u.incl)
  set S := Submodule.span k {y | ∃ w, ∃ x ∈ X, y = ψ w • x}
  have hι (y : u) : ψ (ι k y) = φ y := lift_ι_apply k _ y
  have hu {z : L} (hz : z ∈ u) {y : M} (hy : y ∈ S) : φ z • y ∈ S := by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, x, hx, rfl⟩ := hy
      exact Submodule.subset_span ⟨ι k ⟨z, hz⟩ * w, x, hx, by rw [map_mul, hι, mul_smul]⟩
    | zero => rw [smul_zero]; exact zero_mem _
    | add y y' _ _ hy hy' => rw [smul_add]; exact add_mem hy hy'
    | smul c y _ hy => rw [← algebraMap_smul A c y, ← mul_smul, ← Algebra.commutes, mul_smul,
        algebraMap_smul]; exact S.smul_mem c hy
  have key (w) : ∀ z, ∀ x ∈ X, φ z • ψ w • x ∈ S := by
    induction w using induction_left with
    | one =>
      intro z x hx
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (hc ▸ Submodule.mem_top : z ∈ _)
      rw [map_one, one_smul, map_add, add_smul]
      exact add_mem (Submodule.subset_span ⟨ι k ⟨y, hy⟩, x, hx, by rw [hι]⟩)
        (Submodule.subset_span ⟨1, _, hX z hz x hx, by rw [map_one, one_smul]⟩)
    | add a b ha hb =>
      intro z x hx
      rw [map_add, add_smul, smul_add]
      exact add_mem (ha z x hx) (hb z x hx)
    | smul c a ha =>
      intro z x hx
      rw [map_smul, smul_assoc, ← algebraMap_smul A c (ψ a • x), ← mul_smul, ← Algebra.commutes,
        mul_smul, algebraMap_smul]
      exact S.smul_mem c (ha z x hx)
    | ι_mul y a ha =>
      intro z x hx
      have h : φ z • ψ (ι k y * a) • x = φ y • φ z • ψ a • x + φ ⁅z, (y : L)⁆ • ψ a • x := by
        rw [map_mul, hι, mul_smul, LieHom.map_lie, Ring.lie_def, sub_smul, mul_smul, mul_smul]
        abel
      rw [h]
      exact add_mem (hu y.2 (ha z x hx)) (ha _ x hx)
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, x, hx, rfl⟩ := hy
    exact key w z x hx
  | zero => rw [smul_zero]; exact zero_mem _
  | add y y' _ _ hy hy' => rw [smul_add]; exact add_mem hy hy'
  | smul c y _ hy => rw [← algebraMap_smul A c y, ← mul_smul, ← Algebra.commutes, mul_smul,
      algebraMap_smul]; exact S.smul_mem c hy

end Span

/-- A homomorphism from a central extension to an algebra that sends the central element to the unit
extends to the normalized enveloping algebra. -/
def normalizedLift {k : Type*} [Field k] {L : Type*} [LieRing L] [LieAlgebra k L]
    (one : LieAlgebra.center k L) {A : Type*} [Ring A] [Algebra k A] (ρ : L →ₗ⁅k⁆ A)
    (h : ρ (one : L) = 1) : NormalizedEnvelopingAlgebra k one →ₐ[k] A :=
  RingQuot.liftAlgHom k ⟨UniversalEnvelopingAlgebra.lift k ρ, by
    rintro _ _ ⟨rfl, rfl⟩
    rw [UniversalEnvelopingAlgebra.lift_ι_apply, h, map_one]⟩

/-- The extension to the normalized enveloping algebra on the elements of the Lie algebra. -/
theorem normalizedLift_mk {k : Type*} [Field k] {L : Type*} [LieRing L] [LieAlgebra k L]
    (one : LieAlgebra.center k L) {A : Type*} [Ring A] [Algebra k A] (ρ : L →ₗ⁅k⁆ A)
    (h : ρ (one : L) = 1) (x : L) :
    normalizedLift one ρ h (NormalizedEnvelopingAlgebra.mk k one (UniversalEnvelopingAlgebra.ι k x))
      = ρ x := by
  rw [normalizedLift, NormalizedEnvelopingAlgebra.mk, RingQuot.liftAlgHom_mkAlgHom_apply,
    UniversalEnvelopingAlgebra.lift_ι_apply]

/-- On an induced module a central element that fixes the representation fixes everything. -/
theorem induced_center {K L X : Type*} [Field K] [LieRing L] [LieAlgebra K L] [AddCommGroup X]
    [Module K X] (u : LieSubalgebra K L)
    (ρ : L →ₗ⁅K⁆ Module.End K (UniversalEnvelopingAlgebra K u ⊗[K] X))
    (hu : ∀ (y : u) t, ρ (y : L) t = UniversalEnvelopingAlgebra.ι K y • t)
    (c : LieAlgebra.center K L) (hc : ∀ x : X, ρ (c : L) (1 ⊗ₜ[K] x) = 1 ⊗ₜ[K] x) :
    ρ (c : L) = 1 := by
  refine LinearMap.ext fun t => ?_
  rw [Module.End.one_apply]
  induction t using FurtherTheory.GinzburgKazhdan.Generation.induction_tensor with
  | one_tmul x => exact hc x
  | add a b ha hb => rw [map_add, ha, hb]
  | ι_smul y a ha =>
    have h0 : ⁅(y : L), (c : L)⁆ = 0 := (LieModule.mem_maxTrivSubmodule ..).1 c.2 _
    have h := LinearMap.congr_fun (ρ.map_lie (y : L) (c : L)) a
    rw [h0, map_zero, Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply,
      Module.End.mul_apply, ha, LinearMap.zero_apply] at h
    rw [← hu]
    exact (sub_eq_zero.1 h.symm).symm

variable {k : Type u} [Field k] [CharZero k] {g : Type v} [LieRing g] [LieAlgebra k g]
  (κ : LinearMap.BilinForm k g) (hκ : κ.lieInvariant g) (hκs : κ.IsSymm)

/-- **The induced module as a space.**  The affine algebra acts on `U(t⁻¹ g[t⁻¹]) ⊗ V`: the polar
loops by multiplication on the left, and the loops without a pole on `1 ⊗ V` through their value
at `t = 0`. -/
theorem exists_algHom_polar (V : Type w) [AddCommGroup V] [Module k V]
    [Module (UniversalEnvelopingAlgebra k g) V]
    [IsScalarTower k (UniversalEnvelopingAlgebra k g) V] :
    ∃ ρ : Enveloping k g κ hκ hκs →ₐ[k]
        Module.End k (UniversalEnvelopingAlgebra k (polarLoops κ hκ hκs) ⊗[k] V),
      (∀ (y : polarLoops κ hκ hκs) t,
        ρ (ofLie k g κ hκ hκs y) t = UniversalEnvelopingAlgebra.ι k y • t) ∧
      ∀ u ∈ FormalLoopAlgebra.congruence k g 0, ∀ v : V,
        ρ (loop k g κ hκ hκs u) (1 ⊗ₜ[k] v) =
          1 ⊗ₜ[k] (UniversalEnvelopingAlgebra.ι k (FormalLoopAlgebra.evalZero k g u) • v) := by
  obtain ⟨ρ, h1, h2⟩ := FurtherTheory.GinzburgKazhdan.Generation.exists_lieHom_induced
    (polarLoops κ hκ hκs) (regularLoops κ hκ hκs) (isCompl_polarLoops κ hκ hκs)
    (((Algebra.lsmul k k V : UniversalEnvelopingAlgebra k g →ₐ[k] Module.End k V).toLieHom).comp
      (evalHom κ hκ hκs))
  have hy (y : polarLoops κ hκ hκs) t : ρ y t = UniversalEnvelopingAlgebra.ι k y • t := by
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, smul_zero]
    | add s t hs ht => rw [map_add, smul_add, hs, ht]
    | tmul w v => rw [h1, TensorProduct.smul_tmul', smul_eq_mul]
  have h3 (u : formalLoopAlgebra k g) (c : TrivialLieModule k (formalLoopAlgebra k g) k)
      (hu : u ∈ FormalLoopAlgebra.congruence k g 0) (v : V) :
      ρ (ofProd _ (u, c)) (1 ⊗ₜ[k] v) =
        1 ⊗ₜ[k] ((UniversalEnvelopingAlgebra.ι k (FormalLoopAlgebra.evalZero k g u) +
          algebraMap k _ (TrivialLieModule.equiv k _ k c)) • v) :=
    h2 ⟨_, mem_regularLoops.2 hu⟩ v
  have hone : ρ (one k g κ hκ hκs : FormalAffineKacMoody k g κ hκ hκs) = 1 :=
    induced_center (polarLoops κ hκ hκs) ρ hy (one k g κ hκ hκs) fun v =>
      (h3 0 _ (zero_mem _) v).trans (by simp)
  refine ⟨normalizedLift (one k g κ hκ hκs) ρ hone, fun y t => ?_, fun u hu v => ?_⟩
  · exact (LinearMap.congr_fun (normalizedLift_mk (one k g κ hκ hκs) ρ hone _) t).trans (hy y t)
  · refine (LinearMap.congr_fun (normalizedLift_mk (one k g κ hκ hκs) ρ hone _) _).trans
      ((h3 u 0 hu v).trans ?_)
    rw [map_zero, map_zero, add_zero]

/-- The enveloping algebra of the polar loops in that of the affine algebra. -/
def polarHom : UniversalEnvelopingAlgebra k (polarLoops κ hκ hκs) →ₐ[k] Enveloping k g κ hκ hκs :=
  UniversalEnvelopingAlgebra.lift k ((ofLie k g κ hκ hκs).comp (polarLoops κ hκ hκs).incl)

/-- The inclusion of enveloping algebras on a polar loop. -/
theorem polarHom_ι (y : polarLoops κ hκ hκs) :
    polarHom κ hκ hκs (UniversalEnvelopingAlgebra.ι k y) = ofLie k g κ hκ hκs y :=
  UniversalEnvelopingAlgebra.lift_ι_apply k _ y

section Injective

variable (V : Type w) [AddCommGroup V] [Module (UniversalEnvelopingAlgebra k g) V]

/-- There is a linear map from the induced module to `U(t⁻¹ g[t⁻¹]) ⊗ V` that commutes with the
polar loops and sends the image of `v` to `1 ⊗ v`. -/
theorem exists_coordinates [Module k V] [IsScalarTower k (UniversalEnvelopingAlgebra k g) V] :
    ∃ F : Induced k g κ hκ hκs V →ₗ[k] UniversalEnvelopingAlgebra k (polarLoops κ hκ hκs) ⊗[k] V,
      ∀ w v, F (polarHom κ hκ hκs w • toInduced κ hκ hκs V v) = w ⊗ₜ[k] v := by
  obtain ⟨ρ, h1, h2⟩ := exists_algHom_polar κ hκ hκs V
  have h3 : ρ.comp (polarHom κ hκ hκs) = Algebra.lsmul k k _ :=
    UniversalEnvelopingAlgebra.hom_ext k <| LieHom.ext fun y => LinearMap.ext fun t =>
      (congrArg (ρ · t) (polarHom_ι κ hκ hκs y)).trans (h1 y t)
  let N := UniversalEnvelopingAlgebra k (polarLoops κ hκ hκs) ⊗[k] V
  let _ : Module (Enveloping k g κ hκ hκs) N := Module.compHom N ρ.toRingHom
  let f : V →+ N := (TensorProduct.mk k (UniversalEnvelopingAlgebra k _) V 1).toAddMonoidHom
  let F := inducedLift (κ := κ) (hκ := hκ) (hκs := hκs) f (fun u hu v => h2 u hu v)
    (fun c v => by
      change ρ (algebraMap k _ c) (1 ⊗ₜ[k] v) = 1 ⊗ₜ[k] (algebraMap k _ c • v)
      rw [AlgHom.commutes, Module.algebraMap_end_apply, algebraMap_smul, TensorProduct.tmul_smul])
  have hF (v) : F (toInduced κ hκ hκs V v) = 1 ⊗ₜ[k] v := by
    change (1 : Enveloping k g κ hκ hκs) • f v = _
    rw [one_smul]
    rfl
  have _ : IsScalarTower k (Enveloping k g κ hκ hκs) N :=
    ⟨fun c a t => (LinearMap.congr_fun (map_smul ρ c a) t).trans rfl⟩
  refine ⟨F.restrictScalars k, fun w v => ?_⟩
  rw [LinearMap.restrictScalars_apply, map_smul, hF]
  refine (LinearMap.congr_fun (AlgHom.congr_fun h3 w) (1 ⊗ₜ[k] v)).trans ?_
  change w • ((1 : UniversalEnvelopingAlgebra k (polarLoops κ hκ hκs)) ⊗ₜ[k] v) = _
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- The map from a representation of `g` to the induced module is injective. -/
theorem toInduced_injective : Function.Injective (toInduced κ hκ hκs V) := by
  let _ : Module k V := Module.compHom V (algebraMap k (UniversalEnvelopingAlgebra k g))
  have _ : IsScalarTower k (UniversalEnvelopingAlgebra k g) V :=
    ⟨fun c a v => by rw [Algebra.smul_def, mul_smul]; rfl⟩
  obtain ⟨F, hF⟩ := exists_coordinates κ hκ hκs V
  intro v v' h
  have h' : (1 : UniversalEnvelopingAlgebra k (polarLoops κ hκ hκs)) ⊗ₜ[k] v = 1 ⊗ₜ[k] v' := by
    rw [← hF, ← hF, h]
  let ε : UniversalEnvelopingAlgebra k (polarLoops κ hκ hκs) →ₐ[k] k :=
    UniversalEnvelopingAlgebra.lift k 0
  simpa using congrArg (fun t => TensorProduct.lid k V (ε.toLinearMap.rTensor V t)) h'

variable {V} in
/-- Scalars pass through the map to the induced module. -/
theorem algebraMap_smul_toInduced (c : k) (v : V) :
    algebraMap k (Enveloping k g κ hκ hκs) c • toInduced κ hκ hκs V v =
      toInduced κ hκ hκs V (algebraMap k (UniversalEnvelopingAlgebra k g) c • v) := by
  rw [smul_toInduced]
  exact (Submodule.Quotient.eq _).2 (Submodule.subset_span (Or.inr ⟨c, v, rfl⟩))

/-- An element of the affine algebra is the sum of a loop and a scalar in the enveloping algebra. -/
theorem ofLie_ofProd (u : formalLoopAlgebra k g)
    (c : TrivialLieModule k (formalLoopAlgebra k g) k) :
    ofLie k g κ hκ hκs (ofProd _ (u, c)) =
      loop k g κ hκ hκs u + algebraMap k _ (TrivialLieModule.equiv k _ k c) := by
  have e : ofProd (kacMoodyCocycle k g κ hκ hκs) (u, c) = ofProd _ (u, 0) +
      TrivialLieModule.equiv k _ k c •
        (one k g κ hκ hκs : FormalAffineKacMoody k g κ hκ hκs) := by
    change _ = _ + _ • ofProd _ _
    rw [← of_smul, ← of_add, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, zero_add,
      ← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]
  rw [e, map_add, map_smul, ofLie_one, ← Algebra.algebraMap_eq_smul_one]
  rfl

variable {V} in
/-- The subalgebra `g[[t]] ⊕ k` keeps the image of a representation of `g` in the induced module. -/
theorem ofLie_smul_toInduced {u : formalLoopAlgebra k g}
    (hu : u ∈ FormalLoopAlgebra.congruence k g 0)
    (c : TrivialLieModule k (formalLoopAlgebra k g) k) (v : V) :
    ofLie k g κ hκ hκs (ofProd _ (u, c)) • toInduced κ hκ hκs V v ∈
      Set.range (toInduced κ hκ hκs V) := by
  rw [ofLie_ofProd, add_smul, loop_smul_toInduced hu, algebraMap_smul_toInduced,
    ← (toInduced κ hκ hκs V).map_add]
  exact ⟨_, rfl⟩

/-- The induced module is spanned by the products of elements of `U(t⁻¹ g[t⁻¹])` with the image of
the representation of `g`. -/
theorem span_polarHom_smul : Submodule.span k {x : Induced k g κ hκ hκs V |
    ∃ w, ∃ y ∈ Set.range (toInduced κ hκ hκs V), x = polarHom κ hκ hκs w • y} = ⊤ := by
  set S := Submodule.span k {x : Induced k g κ hκ hκs V |
    ∃ w, ∃ y ∈ Set.range (toInduced κ hκ hκs V), x = polarHom κ hκ hκs w • y}
  have h (z : FormalAffineKacMoody k g κ hκ hκs) (x : Induced k g κ hκ hκs V) (hx : x ∈ S) :
      ofLie k g κ hκ hκs z • x ∈ S := by
    refine smul_mem_span_of_sup_eq_top (ofLie k g κ hκ hκs)
      (isCompl_polarLoops κ hκ hκs).sup_eq_top ?_ z hx
    rintro z hz _ ⟨v, rfl⟩
    obtain ⟨⟨u, c⟩, rfl⟩ := (ofProd (kacMoodyCocycle k g κ hκ hκs)).surjective z
    exact ofLie_smul_toInduced κ hκ hκs (mem_regularLoops.1 hz) c v
  let T : Subalgebra k (Enveloping k g κ hκ hκs) :=
    { carrier := {a | ∀ x ∈ S, a • x ∈ S}
      mul_mem' := fun {a b} ha hb x hx => by rw [mul_smul]; exact ha _ (hb x hx)
      add_mem' := fun {a b} ha hb x hx => by rw [add_smul]; exact add_mem (ha x hx) (hb x hx)
      algebraMap_mem' := fun c x hx => by rw [algebraMap_smul]; exact S.smul_mem c hx }
  have hT : T = ⊤ := eq_top_of_loop_mem κ hκ hκs T fun u x hx => h (ofProd _ (u, 0)) x hx
  let S' : Submodule (Enveloping k g κ hκ hκs) (Induced k g κ hκ hκs V) :=
    { S with smul_mem' := fun a x hx => (hT ▸ Algebra.mem_top : a ∈ T) x hx }
  have hS' : (⊤ : Submodule (Enveloping k g κ hκ hκs) (Induced k g κ hκ hκs V)) ≤ S' := by
    rw [← span_range_toInduced κ hκ hκs V]
    exact Submodule.span_le.2 fun y hy => Submodule.subset_span
      ⟨1, y, hy, by rw [map_one (polarHom κ hκ hκs), one_smul]⟩
  exact eq_top_iff.2 fun x _ => hS' trivial

section Linear

variable [Module k V] [IsScalarTower k (UniversalEnvelopingAlgebra k g) V]

/-- The map from a representation of `g` to the induced module as a linear map. -/
def toInducedLinear : V →ₗ[k] Induced k g κ hκ hκs V where
  toFun := toInduced κ hκ hκs V
  map_add' := (toInduced κ hκ hκs V).map_add
  map_smul' c v := by
    rw [← algebraMap_smul (UniversalEnvelopingAlgebra k g) c v, ← algebraMap_smul_toInduced,
      algebraMap_smul, RingHom.id_apply]

/-- The map from `U(t⁻¹ g[t⁻¹]) ⊗ V` to the induced module that sends `w ⊗ v` to `w v`. -/
def polarTensor : UniversalEnvelopingAlgebra k (polarLoops κ hκ hκs) ⊗[k] V →ₗ[k]
    Induced k g κ hκ hκs V :=
  TensorProduct.lift (((Algebra.lsmul k k (Induced k g κ hκ hκs V)).toLinearMap ∘ₗ
    (polarHom κ hκ hκs).toLinearMap).compl₂ (toInducedLinear κ hκ hκs V))

/-- **The induced module as a space**: it is `U(t⁻¹ g[t⁻¹]) ⊗ V`. -/
theorem bijective_polarTensor : Function.Bijective (polarTensor κ hκ hκs V) := by
  obtain ⟨F, hF⟩ := exists_coordinates κ hκ hκs V
  have h : F ∘ₗ polarTensor κ hκ hκs V = LinearMap.id := TensorProduct.ext' fun w v => hF w v
  refine ⟨fun x y hxy => ?_, fun x => ?_⟩
  · rw [← LinearMap.id_apply (R := k) x, ← LinearMap.id_apply (R := k) y, ← h,
      LinearMap.comp_apply, hxy, LinearMap.comp_apply]
  · have hx : x ∈ LinearMap.range (polarTensor κ hκ hκs V) := by
      refine Submodule.span_le.2 ?_ (span_polarHom_smul κ hκ hκs V ▸ Submodule.mem_top : x ∈ _)
      rintro _ ⟨w, _, ⟨v, rfl⟩, rfl⟩
      exact ⟨w ⊗ₜ[k] v, rfl⟩
    exact hx

end Linear

end Injective

/-- The vacuum vector is not zero. -/
theorem vacuum_ne_zero : vacuum k g κ hκ hκs ≠ 0 := by
  let ε : UniversalEnvelopingAlgebra k g →ₐ[k] k := UniversalEnvelopingAlgebra.lift k 0
  let _ : Module (UniversalEnvelopingAlgebra k g) k := Module.compHom k ε.toRingHom
  have _ : IsScalarTower k (UniversalEnvelopingAlgebra k g) k :=
    ⟨fun c a r => by change ε (c • a) * r = c * (ε a * r); rw [map_smul, smul_eq_mul, mul_assoc]⟩
  obtain ⟨ρ, -, h2⟩ := exists_algHom_polar κ hκ hκs k
  have hker {a : Enveloping k g κ hκ hκs} (ha : a ∈ Submodule.span (Enveloping k g κ hκ hκs)
      (loop k g κ hκ hκs '' FormalLoopAlgebra.congruence k g 0)) : ρ a (1 ⊗ₜ[k] 1) = 0 := by
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨u, hu, rfl⟩ := ha
      have h0 :
          UniversalEnvelopingAlgebra.ι k (FormalLoopAlgebra.evalZero k g u) • (1 : k) = 0 := by
        change ε (UniversalEnvelopingAlgebra.ι k (FormalLoopAlgebra.evalZero k g u)) * 1 = 0
        rw [UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.zero_apply, zero_mul]
      rw [h2 u hu, h0, TensorProduct.tmul_zero]
    | zero => rw [map_zero ρ, LinearMap.zero_apply]
    | add a b _ _ ha hb => rw [map_add ρ, LinearMap.add_apply, ha, hb, add_zero]
    | smul b a _ ha =>
      rw [smul_eq_mul, map_mul ρ, Module.End.mul_apply, ha, map_zero]
  intro h
  have h1 := hker ((Submodule.Quotient.mk_eq_zero _).1 h)
  rw [map_one ρ, Module.End.one_apply] at h1
  let ε' : UniversalEnvelopingAlgebra k (polarLoops κ hκ hκs) →ₐ[k] k :=
    UniversalEnvelopingAlgebra.lift k 0
  simpa using congrArg (fun t => TensorProduct.lid k k (ε'.toLinearMap.rTensor k t)) h1

end ComplementaryLemmas.KacMoodyModules
