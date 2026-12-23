/-
Singular chains of regular coverings as extensions of scalars.
-/
import Canon.Lemmas.CWComplex.SingularComparison
import Canon.Lemmas.Algebra.ExtendScalars
import Canon.Lemmas.GroupAlgebra.Augmentation
import Canon.Lemmas.SingularHomology.Basic
import Canon.Lemmas.SingularHomology.PointClass
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-!
# Singular chains of regular coverings

Let `q : F → A` be a covering whose fibres are the orbits of a free action of a group `G`.  The
singular `n`-chains of `F` are free over `ℤ[G]` on any choice of lifts of the singular
`n`-simplices of `A`.  So, for a map `L : E → F` of such coverings of `A`, equivariant along
`θ : π → G`, the chains of `F` are the extension of scalars of those of `E` along `θ`: a free
complex quasi-isomorphic to the chains of `E` gives one for `F`.  If `E` is contractible, every
free resolution of `ℤ` over `ℤ[π]` will do.

## Main results

* `Topology.RelCWComplex.exists_basis_equivariantSingularComplex`: the basis of lifts.
* `Topology.RelCWComplex.exists_quasiIso_extendScalars`: free models push forward along maps of
  coverings.
* `Topology.RelCWComplex.exists_quasiIso_extendScalars_of_contractibleSpace`: resolutions give
  models of every covering of a space with a contractible covering.
-/

open CategoryTheory AlgebraicTopology Simplicial Opposite

universe u v w

namespace ChainComplex

variable {R : Type v} [Ring R] {P C : ChainComplex (ModuleCat.{w} R) ℕ}

/-- A chain map with a homotopy inverse is bijective on homology. -/
theorem bijectiveOnHomology_of_homotopy_inverse (h : P ⟶ C) (h' : C ⟶ P)
    (t : ∀ n, P.X n →ₗ[R] P.X (n + 1)) (t' : ∀ n, C.X n →ₗ[R] C.X (n + 1))
    (ht₀ : ∀ x, (h'.f 0).hom ((h.f 0).hom x) = x + (P.d 1 0).hom (t 0 x))
    (ht : ∀ n x, (h'.f (n + 1)).hom ((h.f (n + 1)).hom x) =
      x + (P.d (n + 2) (n + 1)).hom (t (n + 1) x) + t n ((P.d (n + 1) n).hom x))
    (ht₀' : ∀ x, (h.f 0).hom ((h'.f 0).hom x) = x + (C.d 1 0).hom (t' 0 x))
    (ht' : ∀ n x, (h.f (n + 1)).hom ((h'.f (n + 1)).hom x) =
      x + (C.d (n + 2) (n + 1)).hom (t' (n + 1) x) + t' n ((C.d (n + 1) n).hom x)) :
    InjectiveOnHomology h ∧ SurjectiveOnHomology h := by
  refine ⟨fun n c hc ⟨w, hw⟩ => ⟨(h'.f (n + 1)).hom w - t n c, ?_⟩,
    fun n r hr => ⟨(h'.f n).hom r, -t' n r, hr.map h', ?_⟩⟩
  · have e : (h'.f n).hom ((h.f n).hom c) = c + (P.d (n + 1) n).hom (t n c) := by
      cases n with
      | zero => exact ht₀ c
      | succ k => rw [ht k c, show (P.d (k + 1) k).hom c = 0 from hc, map_zero, add_zero]
    rw [hw, map_d_apply h'] at e
    rw [map_sub, e, add_sub_cancel_right]
  · have e : (h.f n).hom ((h'.f n).hom r) = r + (C.d (n + 1) n).hom (t' n r) := by
      cases n with
      | zero => exact ht₀' r
      | succ k => rw [ht' k r, show (C.d (k + 1) k).hom r = 0 from hr, map_zero, add_zero]
    rw [e, map_neg, add_neg_cancel_right]

end ChainComplex

namespace ExtendScalars

variable {R : Type w} [Ring R] {R' : Type u} [Ring R'] (ψ : R →+* R')
  {P C : ChainComplex (ModuleCat.{v} R) ℕ}

/-- Extension of scalars keeps maps with homotopy inverses bijective on homology. -/
theorem bijectiveOnHomology_map_of_homotopy_inverse (h : P ⟶ C) (h' : C ⟶ P)
    (t : ∀ n, P.X n →ₗ[R] P.X (n + 1)) (t' : ∀ n, C.X n →ₗ[R] C.X (n + 1))
    (ht₀ : ∀ x, (h'.f 0).hom ((h.f 0).hom x) = x + (P.d 1 0).hom (t 0 x))
    (ht : ∀ n x, (h'.f (n + 1)).hom ((h.f (n + 1)).hom x) =
      x + (P.d (n + 2) (n + 1)).hom (t (n + 1) x) + t n ((P.d (n + 1) n).hom x))
    (ht₀' : ∀ x, (h.f 0).hom ((h'.f 0).hom x) = x + (C.d 1 0).hom (t' 0 x))
    (ht' : ∀ n x, (h.f (n + 1)).hom ((h'.f (n + 1)).hom x) =
      x + (C.d (n + 2) (n + 1)).hom (t' (n + 1) x) + t' n ((C.d (n + 1) n).hom x)) :
    ∃ hψ : complex ψ P ⟶ complex ψ C,
      ChainComplex.InjectiveOnHomology hψ ∧ ChainComplex.SurjectiveOnHomology hψ := by
  have l₀ : ∀ {P C : ChainComplex (ModuleCat.{v} R) ℕ} (h : P ⟶ C) (h' : C ⟶ P)
      (t : P.X 0 →ₗ[R] P.X 1),
      (∀ x, (h'.f 0).hom ((h.f 0).hom x) = x + (P.d 1 0).hom (t x)) →
      map ψ (h'.f 0).hom ∘ₗ map ψ (h.f 0).hom =
        LinearMap.id + map ψ (P.d 1 0).hom ∘ₗ map ψ t := fun h h' t e =>
    hom_ext ψ fun m => by
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply, map_mk, e,
        _root_.map_add]
  have l₁ : ∀ {P C : ChainComplex (ModuleCat.{v} R) ℕ} (h : P ⟶ C) (h' : C ⟶ P)
      (t : ∀ n, P.X n →ₗ[R] P.X (n + 1)) (n : ℕ),
      (∀ x, (h'.f (n + 1)).hom ((h.f (n + 1)).hom x) =
        x + (P.d (n + 2) (n + 1)).hom (t (n + 1) x) + t n ((P.d (n + 1) n).hom x)) →
      map ψ (h'.f (n + 1)).hom ∘ₗ map ψ (h.f (n + 1)).hom =
        LinearMap.id + map ψ (P.d (n + 2) (n + 1)).hom ∘ₗ map ψ (t (n + 1)) +
          map ψ (t n) ∘ₗ map ψ (P.d (n + 1) n).hom := fun h h' t n e =>
    hom_ext ψ fun m => by
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply, map_mk, e,
        _root_.map_add]
  exact ⟨_, ChainComplex.bijectiveOnHomology_of_homotopy_inverse
    (((functor.{u, v} ψ).mapHomologicalComplex _).map h)
    (((functor.{u, v} ψ).mapHomologicalComplex _).map h')
    (fun n => map ψ (t n)) (fun n => map ψ (t' n))
    (LinearMap.congr_fun (l₀ h h' (t 0) ht₀))
    (fun n => LinearMap.congr_fun (l₁ h h' t n (ht n)))
    (LinearMap.congr_fun (l₀ h' h (t' 0) ht₀'))
    (fun n => LinearMap.congr_fun (l₁ h' h t' n (ht' n)))⟩

end ExtendScalars

namespace Topology.RelCWComplex

/-! ### The basis of lifts -/

section Basis

variable {A F : Type u} [TopologicalSpace A] [TopologicalSpace F] {q : F → A}
  {G : Type w} [Group G] [MulAction G F]

/-- An element of the equivariant complex is a singular chain, additively. -/
theorem exists_addEquiv_singularChainOf (R : Type v) [CommRing R] [ContinuousConstSMul G F]
    (n : ℕ) :
    ∃ e : (equivariantSingularComplex R F G).X n ≃+ (singularChainComplexB R F).X n,
      ∀ x, e x = singularChainOf x :=
  ⟨(singularRepresentation R F G n).asModuleEquiv.toAddEquiv, fun _ => rfl⟩

/-- Singular simplices lift to coverings. -/
theorem exists_simplex_lift (hq : IsQuotientCoveringMap q G) {n : ℕ}
    (σ : C(stdSimplex ℝ (Fin (n + 1)), A)) :
    ∃ τ : C(stdSimplex ℝ (Fin (n + 1)), F), ∀ z, q (τ z) = σ z := by
  have : ContractibleSpace (stdSimplex ℝ (Fin (n + 1))) :=
    (convex_stdSimplex ℝ (Fin (n + 1))).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩
  have : LocallyPathConnectedSpace (stdSimplex ℝ (Fin (n + 1))) :=
    (convex_stdSimplex ℝ (Fin (n + 1))).locallyPathConnectedSpace
  obtain ⟨e₀, he₀⟩ := hq.surjective (σ (stdSimplex.vertex 0))
  obtain ⟨τ, ⟨-, hτ⟩, -⟩ :=
    hq.isCoveringMap.existsUnique_continuousMap_lifts σ (stdSimplex.vertex 0) e₀ he₀
  exact ⟨τ, congrFun hτ⟩

/-- Two lifts of one map of a connected space differ by one deck transformation. -/
theorem exists_smul_eq_of_comp_eq (hq : IsQuotientCoveringMap q G) {Z : Type*}
    [TopologicalSpace Z] [PreconnectedSpace Z] [Nonempty Z] (f f' : C(Z, F))
    (h : ∀ z, q (f z) = q (f' z)) : ∃ g : G, ∀ z, g • f z = f' z := by
  have := hq.toContinuousConstSMul
  obtain ⟨z₀⟩ := ‹Nonempty Z›
  obtain ⟨g, hg⟩ := hq.apply_eq_iff_mem_orbit.1 (h z₀).symm
  refine ⟨g, congrFun ?_⟩
  exact hq.isCoveringMap.eq_of_comp_eq ((continuous_const_smul g).comp f.continuous) f'.continuous
    (funext fun z => (hq.map_smul g).trans (h z)) z₀ hg

/-- **The singular chains of a regular covering are free** over the group ring, on the chosen
lifts of the simplices of the base. -/
theorem exists_basis_equivariantSingularComplex [ContinuousConstSMul G F]
    (hq : IsQuotientCoveringMap q G) (n : ℕ)
    (lift : C(stdSimplex ℝ (Fin (n + 1)), A) → C(stdSimplex ℝ (Fin (n + 1)), F))
    (hlift : ∀ σ z, q (lift σ z) = σ z) :
    ∃ B : Module.Basis C(stdSimplex ℝ (Fin (n + 1)), A) (MonoidAlgebra ℤ G)
        ((equivariantSingularComplex ℤ F G).X n),
      ∀ σ, singularChainOf (B σ) = singularChainComplexB.ofSimplex ℤ n (lift σ) := by
  have : ContractibleSpace (stdSimplex ℝ (Fin (n + 1))) :=
    (convex_stdSimplex ℝ (Fin (n + 1))).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩
  let e : C(stdSimplex ℝ (Fin (n + 1)), A) × G → C(stdSimplex ℝ (Fin (n + 1)), F) :=
    fun x => (smulMap G x.2 : C(F, F)).comp (lift x.1)
  have he : Function.Bijective e := by
    refine ⟨fun ⟨σ, g⟩ ⟨σ', g'⟩ h => ?_, fun τ => ?_⟩
    · obtain rfl : σ = σ' := ContinuousMap.ext fun z => by
        rw [← hlift σ z, ← hlift σ' z, ← hq.map_smul g, ← hq.map_smul g' (e := lift σ' z)]
        exact congrArg q (ContinuousMap.congr_fun h z)
      have := hq.isCancelSMul
      exact Prod.ext rfl (IsCancelSMul.right_cancel g g' (lift σ (stdSimplex.vertex 0))
        (ContinuousMap.congr_fun h (stdSimplex.vertex 0)))
    · let σ : C(stdSimplex ℝ (Fin (n + 1)), A) :=
        ⟨fun z => q (τ z), hq.isCoveringMap.continuous.comp τ.continuous⟩
      obtain ⟨g, hg⟩ := exists_smul_eq_of_comp_eq hq (lift σ) τ (hlift σ)
      exact ⟨(σ, g), ContinuousMap.ext hg⟩
  let b : Module.Basis C(stdSimplex ℝ (Fin (n + 1)), F) ℤ ((singularChainComplexB ℤ F).X n) :=
    Module.Basis.ofRepr ((singularChainLinearEquivFinsupp ℤ F n).trans
      (Finsupp.domLCongr (R := ℤ) (M := ℤ) (TopCat.toSSetObjEquiv (TopCat.of F) (op ⦋n⦌))))
  have hb : ∀ τ, b τ = singularChainComplexB.ofSimplex ℤ n τ := fun τ => by
    apply b.repr.injective
    rw [b.repr_self]
    show _ = Finsupp.domLCongr (R := ℤ) (M := ℤ) _ (singularChainLinearEquivFinsupp ℤ F n _)
    rw [singularChainComplexB.ofSimplex_eq_singularSimplexChain,
      singularChainLinearEquivFinsupp_singularSimplexChain, Finsupp.domLCongr_single,
      Equiv.apply_symm_apply]
  obtain ⟨B, hB⟩ := Representation.exists_basis_asModule (singularRepresentation ℤ F G n)
    (b.reindex (Equiv.ofBijective e he).symm)
    (fun σ => singularChainComplexB.ofSimplex ℤ n (lift σ)) (fun σ g => by
      rw [Module.Basis.reindex_apply, Equiv.symm_symm, Equiv.ofBijective_apply, hb]
      exact (singularChainComplexB.map_ofSimplex ℤ (smulMap G g : C(F, F)) (lift σ)).symm)
  refine ⟨B, fun σ => ?_⟩
  exact (congrArg singularChainOf (hB σ)).trans (LinearEquiv.apply_symm_apply _ _)

end Basis

/-! ### Extension of scalars along a map of coverings -/

section BaseChange

variable {A E F : Type u} [TopologicalSpace A] [TopologicalSpace E] [TopologicalSpace F]
  {p : E → A} {q : F → A} {π G : Type u} [CommGroup π] [CommGroup G] [MulAction π E]
  [MulAction G F] [ContinuousConstSMul π E] [ContinuousConstSMul G F]

/-- **The chains of a covering are those of a covering above it with scalars extended.** -/
theorem exists_chainMap_extendScalars_bijective (hp : IsQuotientCoveringMap p π)
    (hq : IsQuotientCoveringMap q G) (θ : π →* G) (L : C(E, F)) (hL : ∀ x, q (L x) = p x)
    (hθ : ∀ (g : π) (x : E), L (g • x) = θ g • L x) :
    ∃ Λ : ExtendScalars.complex (MonoidAlgebra.mapDomainRingHom ℤ θ)
        (equivariantSingularComplex ℤ E π) ⟶ equivariantSingularComplex ℤ F G,
      ∀ n, Function.Bijective (Λ.f n).hom := by
  classical
  set ψ : MonoidAlgebra ℤ π →+* MonoidAlgebra ℤ G := MonoidAlgebra.mapDomainRingHom ℤ θ
  -- the semilinear map on chains
  choose eE heE using exists_addEquiv_singularChainOf (F := E) (G := π) ℤ
  choose eF heF using exists_addEquiv_singularChainOf (F := F) (G := G) ℤ
  let push : ∀ n, (equivariantSingularComplex ℤ E π).X n →+
      (equivariantSingularComplex ℤ F G).X n := fun n =>
    (eF n).symm.toAddMonoidHom.comp
      (((singularChainMap ℤ L).f n).hom.toAddMonoidHom.comp (eE n).toAddMonoidHom)
  have hpush : ∀ n x, singularChainOf (push n x) =
      ((singularChainMap ℤ L).f n).hom (singularChainOf x) := fun n x =>
    ((heF n _).symm.trans ((eF n).apply_symm_apply _)).trans (congrArg _ (heE n x))
  have hinj : ∀ (n) {y y' : (equivariantSingularComplex ℤ F G).X n},
      singularChainOf y = singularChainOf y' → y = y' :=
    fun n _ _ h => (singularRepresentation ℤ F G n).asModuleEquiv.injective h
  have hsemi : ∀ n (r : MonoidAlgebra ℤ π) (x : (equivariantSingularComplex ℤ E π).X n),
      push n (r • x) = ψ r • push n x := by
    intro n r
    induction r using MonoidAlgebra.induction_on with
    | of g =>
      intro x
      refine hinj n ?_
      have hψ : ψ (MonoidAlgebra.of ℤ π g) = MonoidAlgebra.of ℤ G (θ g) := by
        simp [ψ, MonoidAlgebra.of_apply]
      have e₁ : singularChainOf (MonoidAlgebra.of ℤ π g • x) =
          singularRepresentation ℤ E π n g (singularChainOf x) :=
        (Representation.asModuleEquiv_map_smul _ _ _).trans
          (LinearMap.congr_fun (Representation.asAlgebraHom_of _ g) _)
      have e₂ : singularChainOf (MonoidAlgebra.of ℤ G (θ g) • push n x) =
          singularRepresentation ℤ F G n (θ g) (singularChainOf (push n x)) :=
        (Representation.asModuleEquiv_map_smul _ _ _).trans
          (LinearMap.congr_fun (Representation.asAlgebraHom_of _ (θ g)) _)
      rw [hψ, hpush, e₁, e₂, hpush]
      have hc : singularChainMap ℤ (smulMap π g : C(E, E)) ≫ singularChainMap ℤ L =
          singularChainMap ℤ L ≫ singularChainMap ℤ (smulMap G (θ g) : C(F, F)) := by
        rw [← singularChainMap_comp, ← singularChainMap_comp]
        congr 1
        exact ContinuousMap.ext (hθ g)
      exact congrArg (fun f => (f.f n).hom (singularChainOf x)) hc
    | add r r' hr hr' =>
      intro x
      rw [add_smul, map_add, hr, hr', map_add, add_smul]
    | smul t r hr =>
      intro x
      rw [zsmul_eq_mul, map_mul, map_intCast, mul_smul, mul_smul, Int.cast_smul_eq_zsmul,
        Int.cast_smul_eq_zsmul, map_zsmul, hr]
  let Λ : ∀ n, (ExtendScalars.complex ψ (equivariantSingularComplex ℤ E π)).X n →ₗ[
      MonoidAlgebra ℤ G] (equivariantSingularComplex ℤ F G).X n :=
    fun n => ExtendScalars.lift ψ (push n) (hsemi n)
  refine ⟨{ f := fun n => ModuleCat.ofHom (Λ n), comm' := ?_ }, fun n => ?_⟩
  · intro i j hij
    obtain rfl : j + 1 = i := hij
    refine ModuleCat.hom_ext (ExtendScalars.hom_ext ψ fun x => hinj j ?_)
    show singularChainOf (((equivariantSingularComplex ℤ F G).d (j + 1) j).hom
        (ExtendScalars.lift ψ (push (j + 1)) (hsemi (j + 1)) (ExtendScalars.mk ψ x))) =
      singularChainOf (ExtendScalars.lift ψ (push j) (hsemi j)
        (ExtendScalars.map ψ ((equivariantSingularComplex ℤ E π).d (j + 1) j).hom
          (ExtendScalars.mk ψ x)))
    rw [ExtendScalars.map_mk, ExtendScalars.lift_mk, ExtendScalars.lift_mk, singularChainOf_d,
      hpush, hpush, singularChainOf_d]
    exact congrArg (fun f => f.hom (singularChainOf x)) ((singularChainMap ℤ L).comm (j + 1) j)
  · -- bases of lifts go to bases of lifts
    choose lift hlift using fun σ : C(stdSimplex ℝ (Fin (n + 1)), A) => exists_simplex_lift hp σ
    obtain ⟨B, hB⟩ := exists_basis_equivariantSingularComplex hp n lift hlift
    obtain ⟨B', hB'⟩ := exists_basis_equivariantSingularComplex hq n (fun σ => L.comp (lift σ))
      fun σ z => (hL _).trans (hlift σ z)
    have h : Λ n = ((ExtendScalars.basis ψ B).equiv B' (Equiv.refl _)).toLinearMap := by
      refine (ExtendScalars.basis ψ B).ext fun σ => ?_
      rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, Equiv.refl_apply,
        ExtendScalars.basis_apply]
      refine (ExtendScalars.lift_mk ψ (push n) (hsemi n) _).trans (hinj n ?_)
      rw [hpush, hB, hB', singularChainComplexB.map_ofSimplex]
    show Function.Bijective (Λ n)
    rw [h]
    exact LinearEquiv.bijective _

/-- **Free models of the chains push forward along maps of coverings.** -/
theorem exists_quasiIso_extendScalars (hp : IsQuotientCoveringMap p π)
    (hq : IsQuotientCoveringMap q G) (θ : π →* G) (L : C(E, F)) (hL : ∀ x, q (L x) = p x)
    (hθ : ∀ (g : π) (x : E), L (g • x) = θ g • L x)
    {P : ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ π)) ℕ} {ι : ℕ → Type*}
    (b : ∀ n, Module.Basis (ι n) (MonoidAlgebra ℤ π) (P.X n))
    {S : ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ π)) ℕ} {f : P ⟶ S}
    (hfi : ChainComplex.InjectiveOnHomology f) (hfs : ChainComplex.SurjectiveOnHomology f)
    {g : equivariantSingularComplex ℤ E π ⟶ S}
    (hgi : ChainComplex.InjectiveOnHomology g) (hgs : ChainComplex.SurjectiveOnHomology g) :
    ∃ g' : ExtendScalars.complex (MonoidAlgebra.mapDomainRingHom ℤ θ) P ⟶
        equivariantSingularComplex ℤ F G,
      ChainComplex.InjectiveOnHomology g' ∧ ChainComplex.SurjectiveOnHomology g' := by
  classical
  obtain ⟨Λ, hΛ⟩ := exists_chainMap_extendScalars_bijective hp hq θ L hL hθ
  choose lift hlift using
    fun n (σ : C(stdSimplex ℝ (Fin (n + 1)), A)) => exists_simplex_lift hp σ
  choose B _ using fun n => exists_basis_equivariantSingularComplex hp n (lift n) (hlift n)
  obtain ⟨h, h', t, t', ht₀, ht, ht₀', ht'⟩ :=
    ChainComplex.exists_homotopy_inverse B b hfi hfs hgi hgs
  obtain ⟨hψ, hΦi, hΦs⟩ := ExtendScalars.bijectiveOnHomology_map_of_homotopy_inverse
    (MonoidAlgebra.mapDomainRingHom ℤ θ) h h' t t' ht₀ ht ht₀' ht'
  refine ⟨hψ ≫ Λ, hΦi.comp fun n c _ ⟨w, hw⟩ => ?_, hΦs.comp fun n r hr => ?_⟩
  · obtain ⟨v, rfl⟩ := (hΛ (n + 1)).2 w
    exact ⟨v, (hΛ n).1 (hw.trans (ChainComplex.map_d_apply Λ n v).symm)⟩
  · obtain ⟨c, rfl⟩ := (hΛ n).2 r
    refine ⟨c, 0, ?_, by rw [map_zero, add_zero]⟩
    cases n with
    | zero => trivial
    | succ k =>
      refine (hΛ k).1 ?_
      rw [ChainComplex.map_d_apply Λ, map_zero]
      exact hr

omit [ContinuousConstSMul π E] [ContinuousConstSMul G F] in
/-- Equivariant maps from coverings with simply connected total space exist. -/
theorem exists_equivariant_lift (hp : IsQuotientCoveringMap p π)
    (hq : IsQuotientCoveringMap q G) [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] :
    ∃ (θ : π →* G) (L : C(E, F)),
      (∀ x, q (L x) = p x) ∧ ∀ (g : π) (x : E), L (g • x) = θ g • L x := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty E)
  obtain ⟨y₀, hy₀⟩ := hq.surjective (p x₀)
  obtain ⟨L, ⟨-, hL⟩, -⟩ :=
    hq.isCoveringMap.existsUnique_continuousMap_lifts ⟨p, hp.isCoveringMap.continuous⟩ x₀ y₀ hy₀
  have hL' : ∀ x, q (L x) = p x := congrFun hL
  have := hp.toContinuousConstSMul
  choose θ hθ using fun g : π => exists_smul_eq_of_comp_eq hq L (L.comp (smulMap π g : C(E, E)))
    fun x => by rw [hL']; exact ((hL' _).trans (hp.map_smul g)).symm
  have hθ' : ∀ (g : π) (x : E), L (g • x) = θ g • L x := fun g x => (hθ g x).symm
  have := hq.isCancelSMul
  refine ⟨MonoidHom.mk' θ fun g g' => IsCancelSMul.right_cancel _ _ (L x₀) ?_, L, hL', hθ'⟩
  rw [← hθ', mul_smul, hθ', hθ', mul_smul]

/-- Over a contractible space every zero-chain is a multiple of a point modulo boundaries. -/
theorem exists_d_eq_of_zeroChainFunctional_eq_zero [ContractibleSpace E]
    (x : (singularChainComplexB ℤ E).X 0)
    (hx : zeroChainFunctional ℤ (fun _ : E => (ULift.up 1 : ULift.{u} ℤ)) x = 0) :
    ∃ w, ((singularChainComplexB ℤ E).d 1 0).hom w = x := by
  obtain ⟨Φ, hΦ⟩ := exists_linearMap_pointClass ℤ (X := E) (M := ULift.{u} ℤ)
    (fun _ => ULift.up 1) (fun _ _ _ => rfl)
  let e : (singularChainComplexB ℤ E).homology 0 ≃ₗ[ℤ] ULift.{u} ℤ :=
    singularHomologyZeroLinearEquivOfPathConnected (ModuleCat.of ℤ (ULift.{u} ℤ)) E
  have key : zeroChainFunctional ℤ (fun _ : E => (ULift.up 1 : ULift.{u} ℤ)) =
      Φ ∘ₗ zeroChainClass ℤ := by
    refine singularChain_linearMap_ext ℤ fun σ => ?_
    rw [LinearMap.comp_apply, zeroChainClass_singularSimplexChain, hΦ,
      singularSimplexChain_eq_ofSimplex, zeroChainFunctional_ofSimplex]
  have hinj : Function.Injective Φ := by
    refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    obtain ⟨x₀⟩ := (inferInstance : Nonempty E)
    -- on `ℤ` a linear map taking the value `1` has trivial kernel
    obtain ⟨m, hm⟩ : ∃ m : ℤ, ∀ y, (Φ (e.symm y)).down = y.down * m :=
      ⟨(Φ (e.symm ⟨1⟩)).down, fun y => by
        have : y = y.down • (⟨1⟩ : ULift.{u} ℤ) := by ext; simp
        conv_lhs => rw [this, map_zsmul, map_zsmul]
        simp⟩
    have h1 : (e (pointClass ℤ x₀)).down * m = 1 := by
      rw [← hm, e.symm_apply_apply, hΦ]
    have hm0 : m ≠ 0 := fun h0 => by simp [h0] at h1
    have h2 : (e z).down * m = 0 := by rw [← hm, e.symm_apply_apply, hz]; rfl
    refine e.injective ?_
    rw [map_zero]
    exact ULift.ext _ _ ((mul_eq_zero.1 h2).resolve_right hm0)
  have hcls : cycleClass ℤ (singularChainComplexB ℤ E) 0 x = 0 :=
    hinj ((LinearMap.congr_fun key x).symm.trans (hx.trans (map_zero Φ).symm))
  exact (cycleClass_eq_zero_iff ℤ 0 x (isCycle_zero ℤ x)).1 hcls

/-- **Resolutions give models of coverings.**  If `A` has a covering with contractible total
space and group `π`, mapped to a covering `F` with commutative group `G` equivariantly along `θ`,
then for every free resolution `P` of the trivial module `ℤ[G] ⊗ P` is a model of the singular
chains of `F`. -/
theorem exists_quasiIso_extendScalars_of_contractibleSpace [ContractibleSpace E]
    (hp : IsQuotientCoveringMap p π) (hq : IsQuotientCoveringMap q G) (θ : π →* G) (L : C(E, F))
    (hL : ∀ x, q (L x) = p x) (hθ : ∀ (g : π) (x : E), L (g • x) = θ g • L x)
    {P : ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ π)) ℕ} {ι : ℕ → Type*}
    (b : ∀ n, Module.Basis (ι n) (MonoidAlgebra ℤ π) (P.X n))
    (ε : P.X 0 →+ ℤ) (hε : ∀ r x, ε (r • x) = GroupAlgebra.aug ℤ π r * ε x)
    (hεd : ∀ x, ε ((P.d 1 0).hom x) = 0) (hεk : ∀ x, ε x = 0 → ∃ w, (P.d 1 0).hom w = x)
    (hεs : ∃ x, ε x = 1)
    (hex : ∀ n z, (P.d (n + 1) n).hom z = 0 → ∃ w, (P.d (n + 2) (n + 1)).hom w = z) :
    ∃ g : ExtendScalars.complex (MonoidAlgebra.mapDomainRingHom ℤ θ) P ⟶
        equivariantSingularComplex ℤ F G,
      ChainComplex.InjectiveOnHomology g ∧ ChainComplex.SurjectiveOnHomology g := by
  -- the trivial module, in degree zero
  let triv : Module (MonoidAlgebra ℤ π) (ULift.{u} ℤ) :=
    Module.compHom _ (GroupAlgebra.aug ℤ π).toRingHom
  have triv_smul : ∀ (r : MonoidAlgebra ℤ π) (y : ULift.{u} ℤ),
      (r • y).down = GroupAlgebra.aug ℤ π r * y.down := fun _ _ => rfl
  let S : ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ π)) ℕ :=
    (ChainComplex.single₀ _).obj (ModuleCat.of (MonoidAlgebra ℤ π) (ULift.{u} ℤ))
  have hS : ∀ n, Subsingleton (S.X (n + 1)) := fun n =>
    ModuleCat.subsingleton_of_isZero
      (HomologicalComplex.isZero_single_obj_X _ _ _ _ (Nat.succ_ne_zero n))
  have hSd : ∀ n (w : S.X (n + 1)), (S.d (n + 1) n).hom w = 0 := fun n w => by
    have := hS n
    rw [Subsingleton.elim w 0, map_zero]
  -- a complex with an augmentation, exact above, is a model of the trivial module
  have model : ∀ (K : ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ π)) ℕ)
      (η : K.X 0 →ₗ[MonoidAlgebra ℤ π] ULift.{u} ℤ),
      (∀ x, η ((K.d 1 0).hom x) = 0) → (∀ x, η x = 0 → ∃ w, (K.d 1 0).hom w = x) →
      (∃ x, η x = ⟨1⟩) →
      (∀ n z, (K.d (n + 1) n).hom z = 0 → ∃ w, (K.d (n + 2) (n + 1)).hom w = z) →
      ∃ g : K ⟶ S, ChainComplex.InjectiveOnHomology g ∧ ChainComplex.SurjectiveOnHomology g := by
    intro K η hd hk ⟨x₁, hx₁⟩ hK
    refine ⟨(ChainComplex.toSingle₀Equiv K _).symm
      ⟨ModuleCat.ofHom η, ModuleCat.hom_ext (LinearMap.ext hd)⟩, fun n c hc ⟨w, hw⟩ => ?_,
      fun n r hr => ?_⟩
    · cases n with
      | zero =>
        rw [hSd] at hw
        obtain ⟨v, hv⟩ := hk c ((by simpa using hw) :)
        exact ⟨v, hv.symm⟩
      | succ k =>
        obtain ⟨v, hv⟩ := hK k c hc
        exact ⟨v, hv.symm⟩
    · cases n with
      | zero =>
        let r' : ULift.{u} ℤ := r
        refine ⟨MonoidAlgebra.single (1 : π) r'.down • x₁, 0, trivial, ?_⟩
        rw [map_zero, add_zero]
        have e : η (MonoidAlgebra.single (1 : π) r'.down • x₁) = r' := by
          refine ULift.ext _ _ ?_
          rw [map_smul, triv_smul, hx₁, GroupAlgebra.aug_single]
          exact mul_one _
        exact e.symm
      | succ k =>
        have := hS k
        exact ⟨0, 0, map_zero _, Subsingleton.elim _ _⟩
  obtain ⟨f, hfi, hfs⟩ := model P
    { toFun := fun x => ⟨ε x⟩
      map_add' := fun x y => ULift.ext _ _ (map_add ε x y)
      map_smul' := fun r x => ULift.ext _ _ (hε r x) }
    (fun x => ULift.ext _ _ (hεd x)) (fun x hx => hεk x (congrArg ULift.down hx))
    (hεs.imp fun x hx => ULift.ext _ _ hx) hex
  let α : (singularChainComplexB ℤ E).X 0 →ₗ[ℤ] ULift.{u} ℤ :=
    zeroChainFunctional ℤ fun _ : E => ULift.up 1
  have hα : ∀ (g : π) y, α (singularRepresentation ℤ E π 0 g y) = α y := by
    intro g
    refine LinearMap.congr_fun (f := α ∘ₗ singularRepresentation ℤ E π 0 g) (g := α)
      (singularChain_linearMap_ext ℤ fun σ => ?_)
    rw [LinearMap.comp_apply, singularSimplexChain_eq_ofSimplex]
    refine (congrArg α (singularChainComplexB.map_ofSimplex ℤ (smulMap π g : C(E, E)) _)).trans ?_
    rw [zeroChainFunctional_ofSimplex, zeroChainFunctional_ofSimplex]
  obtain ⟨g, hgi, hgs⟩ := model (equivariantSingularComplex ℤ E π)
    { toFun := fun x => α (singularChainOf x)
      map_add' := fun x y => (congrArg α (map_add _ x y)).trans (map_add α _ _)
      map_smul' := fun r => by
        induction r using MonoidAlgebra.induction_on with
        | of g =>
          intro x
          refine ULift.ext _ _ ?_
          rw [RingHom.id_apply, triv_smul,
            show singularChainOf (MonoidAlgebra.of ℤ π g • x) =
              singularRepresentation ℤ E π 0 g (singularChainOf x) from
              (Representation.asModuleEquiv_map_smul _ _ _).trans
                (LinearMap.congr_fun (Representation.asAlgebraHom_of _ g) _), hα,
            MonoidAlgebra.of_apply, GroupAlgebra.aug_single, one_mul]
        | add r r' hr hr' =>
          intro x
          rw [add_smul, RingHom.id_apply, add_smul]
          exact ((congrArg α (map_add _ _ _)).trans (map_add α _ _)).trans
            (congrArg₂ (· + ·) (hr x) (hr' x))
        | smul t r hr =>
          intro x
          rw [RingHom.id_apply, smul_assoc, smul_assoc]
          exact ((congrArg α (map_zsmul _ _ _)).trans (map_zsmul α _ _)).trans
            (congrArg (t • ·) (hr x)) }
    (fun x => (congrArg α (singularChainOf_d x)).trans (LinearMap.congr_fun (congrArg
        ModuleCat.Hom.hom (d_comp_zeroChainFunctional ℤ (fun _ : E => (ULift.up 1 : ULift.{u} ℤ))
          fun _ _ _ => rfl)) (singularChainOf x)))
    (fun x hx => by
      obtain ⟨w, hw⟩ := exists_d_eq_of_zeroChainFunctional_eq_zero _ hx
      refine ⟨((singularRepresentation ℤ E π 1).asModuleEquiv.symm w :),
        (singularRepresentation ℤ E π 0).asModuleEquiv.injective ?_⟩
      exact (singularChainOf_d _).trans
        ((congrArg _ (LinearEquiv.apply_symm_apply _ w)).trans hw))
    (by
      obtain ⟨x₀⟩ := (inferInstance : Nonempty E)
      refine ⟨((singularRepresentation ℤ E π 0).asModuleEquiv.symm
        (singularChainComplexB.ofSimplex ℤ 0 (ContinuousMap.const _ x₀)) :), ?_⟩
      show α _ = _
      exact (congrArg α (LinearEquiv.apply_symm_apply _ _)).trans
        (zeroChainFunctional_ofSimplex ℤ _ _))
    (fun n z hz => by
      have hz' : IsCycle ℤ (singularChainComplexB ℤ E) (n + 1) (singularChainOf z) := by
        refine (isCycle_succ_iff ℤ n _).2 ?_
        rw [← singularChainOf_d, hz]
        exact map_zero _
      have : Subsingleton ((singularChainComplexB ℤ E).homology (n + 1)) :=
        subsingleton_singularHomology_of_contractibleSpace (ModuleCat.of ℤ (ULift.{u} ℤ))
          n.succ_ne_zero E
      obtain ⟨w, hw⟩ := (cycleClass_eq_zero_iff ℤ (n + 1) _ hz').1 (Subsingleton.elim _ _)
      refine ⟨((singularRepresentation ℤ E π (n + 2)).asModuleEquiv.symm w :),
        (singularRepresentation ℤ E π (n + 1)).asModuleEquiv.injective ?_⟩
      exact (singularChainOf_d _).trans
        ((congrArg _ (LinearEquiv.apply_symm_apply _ w)).trans hw))
  exact exists_quasiIso_extendScalars hp hq θ L hL hθ b hfi hfs hgi hgs

end BaseChange

end Topology.RelCWComplex
