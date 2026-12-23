import Canon.Algebra.Lie.ChevalleyEilenberg
import Canon.AlgebraicGeometry.RanSpace.FactorizationAlgebra
import Canon.AlgebraicGeometry.RanSpace.ChiralModule
import Canon.AlgebraicTopology.FactorizationHomology.DiskAlgebra
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import Mathlib.RingTheory.PowerSeries.Basic

universe u v

noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped TensorProduct

/-- The product `∏ᵢ Lᵢ` of Lie rings, bracket componentwise (Mathlib has binary products only).
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §12.6.3, unnumbered.
Catalogue: rt-def-commutative-factorization-algebra-associated-chevalley-compl. -/
instance Pi.instLieRingForall {ι : Type*} {L : ι → Type*} [∀ i, LieRing (L i)] :
    LieRing (∀ i, L i) where
  bracket x y i := ⁅x i, y i⁆
  add_lie _ _ _ := funext fun _ => add_lie _ _ _
  lie_add _ _ _ := funext fun _ => lie_add _ _ _
  lie_self _ := funext fun _ => lie_self _
  leibniz_lie _ _ _ := funext fun _ => leibniz_lie _ _ _

/-- The product `∏ᵢ Lᵢ` of Lie algebras over `R`.
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §12.6.3, unnumbered.
Catalogue: rt-def-commutative-factorization-algebra-associated-chevalley-compl. -/
instance Pi.instLieAlgebraForall {R ι : Type*} [CommRing R] {L : ι → Type*} [∀ i, LieRing (L i)]
    [∀ i, LieAlgebra R (L i)] : LieAlgebra R (∀ i, L i) where
  lie_smul _ _ _ := funext fun _ => lie_smul _ _ _

/-- A Lie ring with a topology in which the bracket is jointly continuous; with
`IsTopologicalAddGroup`, a topological Lie ring.
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §12.6.3, unnumbered.
Catalogue: rt-def-commutative-factorization-algebra-associated-chevalley-compl. -/
class ContinuousLieBracket (L : Type*) [LieRing L] [TopologicalSpace L] : Prop where
  continuous_lie : Continuous fun p : L × L => ⁅p.1, p.2⁆

/-- A discrete Lie ring has a continuous bracket.
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §12.6.3, unnumbered.
Catalogue: rt-def-commutative-factorization-algebra-associated-chevalley-compl. -/
instance ContinuousLieBracket.of_discreteTopology (L : Type*) [LieRing L] [TopologicalSpace L]
    [DiscreteTopology L] : ContinuousLieBracket L :=
  ⟨continuous_of_discreteTopology⟩

/-- The componentwise bracket of `∏ᵢ Lᵢ` is continuous.
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §12.6.3, unnumbered.
Catalogue: rt-def-commutative-factorization-algebra-associated-chevalley-compl. -/
instance Pi.continuousLieBracket {ι : Type*} {L : ι → Type*} [∀ i, LieRing (L i)]
    [∀ i, TopologicalSpace (L i)] [∀ i, ContinuousLieBracket (L i)] :
    ContinuousLieBracket (∀ i, L i) :=
  ⟨continuous_pi fun i => (ContinuousLieBracket.continuous_lie (L := L i)).comp
    (((continuous_apply i).comp continuous_fst).prodMk ((continuous_apply i).comp continuous_snd))⟩

namespace AlgebraicGeometry

variable (k : Type u) [CommRing k] {P : Type u} (𝔩 : P → Type u) [∀ x, LieRing (𝔩 x)]
  [∀ x, LieAlgebra k (𝔩 x)] [∀ x, TopologicalSpace (𝔩 x)] [∀ x, IsTopologicalAddGroup (𝔩 x)]
  [∀ x, ContinuousLieBracket (𝔩 x)]

/-- `C^m_cont(∏_{x ∈ S} 𝔩_x)`: continuous `m`-cochains of the product of the fibres over `S`.
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §12.6.3, unnumbered.
Catalogue: rt-def-commutative-factorization-algebra-associated-chevalley-compl. -/
abbrev chevalleyCochains (S : Finset P) (m : ℕ) :=
  LieModule.Cohomology.continuousCochains k (∀ x : ↥S, 𝔩 x) k m

/-- Pull-back of cochains along the projection `∏_{x ∈ T} 𝔩_x → ∏_{x ∈ S} 𝔩_x`, `S ⊆ T`.
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §12.6.3, unnumbered.
Catalogue: rt-def-commutative-factorization-algebra-associated-chevalley-compl. -/
def chevalleyPullback {S T : Finset P} (h : S ⊆ T) (m : ℕ) :
    chevalleyCochains k 𝔩 S m →ₗ[k] chevalleyCochains k 𝔩 T m where
  toFun c := ⟨c.1.compLinearMap
      { toFun := fun v x => v ⟨x, h x.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl },
    (show IsLocallyConstant (⇑c.1) from c.2).comp_continuous
      (f := fun (v : Fin m → ∀ x : ↥T, 𝔩 x) i (x : ↥S) => v i ⟨x, h x.2⟩) (by fun_prop)⟩
  map_add' _ _ := Subtype.ext (AlternatingMap.ext fun _ => rfl)
  map_smul' _ _ := Subtype.ext (AlternatingMap.ext fun _ => rfl)

/-- The Chevalley differential `d : C^m_cont → C^{m+1}_cont` of `∏_{x ∈ S} 𝔩_x`: upstream
`alternatingDifferential` (trivial coefficients `k`) restricted to continuous cochains; it
preserves local constancy as the bracket is continuous.
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §12.6.3, unnumbered.
Catalogue: rt-def-commutative-factorization-algebra-associated-chevalley-compl. -/
def chevalleyDifferential (S : Finset P) (m : ℕ) :
    chevalleyCochains k 𝔩 S m →ₗ[k] chevalleyCochains k 𝔩 S (m + 1) where
  toFun c := ⟨LieModule.Cohomology.alternatingDifferential k (∀ x : ↥S, 𝔩 x)
      (TrivialLieModule k (∀ x : ↥S, 𝔩 x) k) m c.1, by
    obtain ⟨c, hc⟩ := c
    change IsLocallyConstant (⇑(LieModule.Cohomology.alternatingDifferential k (∀ x : ↥S, 𝔩 x)
      (TrivialLieModule k (∀ x : ↥S, 𝔩 x) k) m c))
    cases m with
    | zero =>
      have h0' : ∀ c : (∀ x : ↥S, 𝔩 x) [⋀^Fin 0]→ₗ[k] TrivialLieModule k (∀ x : ↥S, 𝔩 x) k,
          LieModule.Cohomology.alternatingDifferential k (∀ x : ↥S, 𝔩 x)
            (TrivialLieModule k (∀ x : ↥S, 𝔩 x) k) 0 c = 0 := by
        intro c
        ext v
        simp only [Nat.reduceAdd, LieModule.Cohomology.alternatingDifferential, add_zero,
          LinearMap.coe_comp, Function.comp_apply, AlternatingMap.alternatizeUncurryFinLM_apply,
          AlternatingMap.alternatizeUncurryFin_apply, Finset.univ_unique, Fin.default_eq_zero,
          Fin.isValue, Int.reduceNeg, Fin.val_eq_zero, pow_zero, LinearMap.mk₂_apply,
          LinearMap.compAlternatingMap_apply, LieModule.toEnd_apply_apply, trivial_lie_zero,
          smul_zero, Finset.sum_const_zero, AlternatingMap.zero_apply]
      have h0 : ∀ c : (∀ x : ↥S, 𝔩 x) [⋀^Fin 0]→ₗ[k] k,
          LieModule.Cohomology.alternatingDifferential k (∀ x : ↥S, 𝔩 x)
            (TrivialLieModule k (∀ x : ↥S, 𝔩 x) k) 0 c = 0 := fun c => h0' c
      rw [h0]
      exact IsLocallyConstant.const 0
    | succ m =>
      have hd' : ∀ (c : (∀ x : ↥S, 𝔩 x) [⋀^Fin (m + 1)]→ₗ[k] TrivialLieModule k (∀ x : ↥S, 𝔩 x) k)
          (v : Fin (m + 2) → ∀ x : ↥S, 𝔩 x),
          LieModule.Cohomology.alternatingDifferential k (∀ x : ↥S, 𝔩 x)
            (TrivialLieModule k (∀ x : ↥S, 𝔩 x) k) (m + 1) c v =
          -∑ σ : Equiv.Perm.ModSumCongr (Fin m) (Fin 2), Equiv.Perm.sign σ.out •
            c (Matrix.vecCons ⁅v (@finSumFinEquiv m 2 (σ.out (.inr 0))),
              v (@finSumFinEquiv m 2 (σ.out (.inr 1)))⁆
                fun i => v (@finSumFinEquiv m 2 (σ.out (.inl i)))) := by
        intro c v
        have h0 : (LinearMap.mk₂ k (fun (c : (∀ x : ↥S, 𝔩 x) [⋀^Fin (m + 1)]→ₗ[k]
              TrivialLieModule k (∀ x : ↥S, 𝔩 x) k) x =>
            (LieModule.toEnd k (∀ x : ↥S, 𝔩 x) (TrivialLieModule k (∀ x : ↥S, 𝔩 x) k)
              x).compAlternatingMap c)
            (fun _ _ _ => by
              ext
              simp only [LinearMap.compAlternatingMap_add, AlternatingMap.add_apply,
                LinearMap.compAlternatingMap_apply, LieModule.toEnd_apply_apply])
            (fun _ _ _ => by
              ext
              simp only [LinearMap.compAlternatingMap_smul, AlternatingMap.smul_apply,
                LinearMap.compAlternatingMap_apply, LieModule.toEnd_apply_apply])
            (fun _ _ _ => by
              ext
              simp only [map_add, LinearMap.add_compAlternatingMap, AlternatingMap.add_apply,
                LinearMap.compAlternatingMap_apply, LieModule.toEnd_apply_apply])
            (fun _ _ _ => by
              ext
              simp only [map_smul, LinearMap.smul_compAlternatingMap, AlternatingMap.smul_apply,
                LinearMap.compAlternatingMap_apply, LieModule.toEnd_apply_apply])) = 0 := by
          ext c x w
          simp only [LinearMap.mk₂_apply, LinearMap.compAlternatingMap_apply,
            LieModule.toEnd_apply_apply, trivial_lie_zero, LinearMap.zero_apply,
            AlternatingMap.zero_apply]
        simp only [LieModule.Cohomology.alternatingDifferential, h0, LinearMap.comp_zero,
          LinearMap.coe_mk, AddHom.coe_mk, zero_add, AlternatingMap.neg_apply,
          AlternatingMap.domDomCongr_apply, LinearMap.compAlternatingMap_apply,
          AlternatingMap.domCoprod_apply, FunLike.coe_sum, Finset.sum_apply, map_sum]
        refine congrArg _ (Finset.sum_congr rfl fun σ _ => ?_)
        conv_lhs => rw [← Quotient.out_eq' σ]
        rw [AlternatingMap.domCoprod.summand_mk'', FunLike.coe_smul, Pi.smul_apply]
        simp only [MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply,
          AlternatingMap.coe_multilinearMap, Function.comp_apply, LinearMap.comp_apply,
          LinearEquiv.coe_coe]
        rw [Units.smul_def, TensorProduct.smul_tmul', TensorProduct.comm_tmul,
          TensorProduct.uncurry_apply, LinearMap.map_smul_of_tower, LinearMap.comp_apply,
          LinearEquiv.coe_coe, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
          AlternatingMap.curryLeft_apply_apply]
        rfl
      have hd : ∀ v : Fin (m + 2) → ∀ x : ↥S, 𝔩 x,
          LieModule.Cohomology.alternatingDifferential k (∀ x : ↥S, 𝔩 x)
            (TrivialLieModule k (∀ x : ↥S, 𝔩 x) k) (m + 1) c v =
          -∑ σ : Equiv.Perm.ModSumCongr (Fin m) (Fin 2), Equiv.Perm.sign σ.out •
            c (Matrix.vecCons ⁅v (@finSumFinEquiv m 2 (σ.out (.inr 0))),
              v (@finSumFinEquiv m 2 (σ.out (.inr 1)))⁆
                fun i => v (@finSumFinEquiv m 2 (σ.out (.inl i)))) := fun v => hd' c v
      have hf : ⇑(LieModule.Cohomology.alternatingDifferential k (∀ x : ↥S, 𝔩 x)
          (TrivialLieModule k (∀ x : ↥S, 𝔩 x) k) (m + 1) c) =
          -∑ σ : Equiv.Perm.ModSumCongr (Fin m) (Fin 2), fun v => Equiv.Perm.sign σ.out •
            c (Matrix.vecCons ⁅v (@finSumFinEquiv m 2 (σ.out (.inr 0))),
              v (@finSumFinEquiv m 2 (σ.out (.inr 1)))⁆
                fun i => v (@finSumFinEquiv m 2 (σ.out (.inl i)))) :=
        funext fun v => by rw [hd, Pi.neg_apply, Finset.sum_apply]
      rw [hf]
      refine IsLocallyConstant.comp (Finset.sum_induction _ IsLocallyConstant
        (fun _ _ ha hb => ha.add hb) (IsLocallyConstant.const 0) fun σ _ => ?_) Neg.neg
      refine IsLocallyConstant.comp (IsLocallyConstant.comp_continuous (show IsLocallyConstant
        (⇑c) from hc) (continuous_pi fun j => ?_)) _
      refine Fin.cases ?_ (fun i => ?_) j
      · simp only [Matrix.cons_val_zero]
        exact (ContinuousLieBracket.continuous_lie (L := ∀ x : ↥S, 𝔩 x)).comp
            (f := fun v : Fin (m + 1 + 1) → ∀ x : ↥S, 𝔩 x =>
              (v (@finSumFinEquiv m 2 (σ.out (.inr 0))),
              v (@finSumFinEquiv m 2 (σ.out (.inr 1)))))
            ((continuous_apply (@finSumFinEquiv m 2 (σ.out (.inr 0)))).prodMk
              (continuous_apply (@finSumFinEquiv m 2 (σ.out (.inr 1)))))
      · simpa only [Matrix.cons_val_succ] using continuous_apply _⟩
  map_add' a b := Subtype.ext (map_add (LieModule.Cohomology.alternatingDifferential k
    (∀ x : ↥S, 𝔩 x) (TrivialLieModule k (∀ x : ↥S, 𝔩 x) k) m) a.1 b.1)
  map_smul' r a := Subtype.ext (map_smul (LieModule.Cohomology.alternatingDifferential k
    (∀ x : ↥S, 𝔩 x) (TrivialLieModule k (∀ x : ↥S, 𝔩 x) k) m) r a.1)

/-- The cup product `C^p_cont × C^q_cont → C^{p+q}_cont` of `∏_{x ∈ S} 𝔩_x`: upstream `cup`
restricted to continuous cochains (a product of locally constant functions).
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §12.6.3, unnumbered.
Catalogue: rt-def-commutative-factorization-algebra-associated-chevalley-compl. -/
def chevalleyCup (S : Finset P) (p q : ℕ) :
    chevalleyCochains k 𝔩 S p →ₗ[k] chevalleyCochains k 𝔩 S q →ₗ[k]
      chevalleyCochains k 𝔩 S (p + q) :=
  have hcup : ∀ (a : (∀ x : ↥S, 𝔩 x) [⋀^Fin p]→ₗ[k] k) (b : (∀ x : ↥S, 𝔩 x) [⋀^Fin q]→ₗ[k] k)
      (v : Fin (p + q) → ∀ x : ↥S, 𝔩 x),
      LieModule.Cohomology.cup k _ a b v =
        ∑ σ : Equiv.Perm.ModSumCongr (Fin p) (Fin q), Equiv.Perm.sign σ.out •
          (a (fun i => v (finSumFinEquiv (σ.out (.inl i)))) *
            b (fun i => v (finSumFinEquiv (σ.out (.inr i))))) := by
    intro a b v
    simp only [LieModule.Cohomology.cup, AlternatingMap.domDomCongr_apply,
      LinearMap.compAlternatingMap_apply, AlternatingMap.domCoprod_apply, FunLike.coe_sum,
      Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    conv_lhs => rw [← Quotient.out_eq' σ]
    rw [AlternatingMap.domCoprod.summand_mk'', FunLike.coe_smul, Pi.smul_apply]
    simp only [MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply,
      AlternatingMap.coe_multilinearMap, Function.comp_apply]
    rw [Units.smul_def, LinearMap.map_smul_of_tower, LinearMap.mul'_apply, Units.smul_def]
  LinearMap.mk₂ k (fun a b => ⟨LieModule.Cohomology.cup k _ a.1 b.1, by
      change IsLocallyConstant ⇑(LieModule.Cohomology.cup k _ a.1 b.1)
      have hf : ⇑(LieModule.Cohomology.cup k _ a.1 b.1) =
          ∑ σ : Equiv.Perm.ModSumCongr (Fin p) (Fin q), fun v => Equiv.Perm.sign σ.out •
            (a.1 (fun i => v (finSumFinEquiv (σ.out (.inl i)))) *
              b.1 (fun i => v (finSumFinEquiv (σ.out (.inr i))))) :=
        funext fun v => by rw [hcup, Finset.sum_apply]
      rw [hf]
      refine Finset.sum_induction _ IsLocallyConstant (fun _ _ ha hb => ha.add hb)
        (IsLocallyConstant.const 0) fun σ _ => ?_
      refine IsLocallyConstant.comp (IsLocallyConstant.mul ?_ ?_) _
      · exact (show IsLocallyConstant ⇑a.1 from a.2).comp_continuous
          (continuous_pi fun _ => continuous_apply _)
      · exact (show IsLocallyConstant ⇑b.1 from b.2).comp_continuous
          (continuous_pi fun _ => continuous_apply _)⟩)
    (fun _ _ _ => Subtype.ext (AlternatingMap.ext fun v => by
      simp only [Submodule.coe_add, hcup,
        AlternatingMap.add_apply, add_mul, smul_add, Finset.sum_add_distrib]))
    (fun _ _ _ => Subtype.ext (AlternatingMap.ext fun v => by
      simp only [Submodule.coe_smul, hcup,
        AlternatingMap.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum, mul_smul_comm]))
    (fun _ _ _ => Subtype.ext (AlternatingMap.ext fun v => by
      simp only [Submodule.coe_add, hcup,
        AlternatingMap.add_apply, mul_add, smul_add, Finset.sum_add_distrib]))
    (fun _ _ _ => Subtype.ext (AlternatingMap.ext fun v => by
      simp only [Submodule.coe_smul, hcup,
        AlternatingMap.smul_apply, smul_eq_mul, mul_left_comm _ (_ : k), Finset.mul_sum,
        mul_smul_comm]))

/-- A graded Ran-diagram with a degree-one map and a product: graded pieces `S ↦ A^m_S` on the
finite subsets of `P` with their unital maps, maps `d : A^m → A^{m+1}` and products
`A^p_S ⊗ A^q_S → A^{p+q}_S`, natural in `S`. It is the carrier of `Ω(L)`
(`chevalleyFactorizationAlgebra`), not a factorization algebra: no law is a field.
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §12.6.3, unnumbered.
Catalogue: rt-def-commutative-factorization-algebra-associated-chevalley-compl. -/
structure GradedRanDiagram (k : Type u) [CommRing k] (P : Type u) where
  /-- The degree-`m` part `S ↦ A^m_S`, with its unital maps. -/
  piece : ℕ → Finset P ⥤ ModuleCat.{u} k
  /-- The degree-one map `A^m → A^{m+1}`, compatible with the unital maps. -/
  d : ∀ m, piece m ⟶ piece (m + 1)
  /-- The product `A^p ⊗ A^q → A^{p+q}`, compatible with the unital maps. -/
  mul : ∀ p q, piece p ⊗ piece q ⟶ piece (p + q)

/-- The degree-`m` part `S ↦ C^m_cont(∏_{x ∈ S} 𝔩_x)` of `Ω(L)`, unital maps the pull-backs.
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §12.6.3, unnumbered.
Catalogue: rt-def-commutative-factorization-algebra-associated-chevalley-compl. -/
def chevalleyCochainFunctor (m : ℕ) : Finset P ⥤ ModuleCat.{u} k where
  obj S := ModuleCat.of k (chevalleyCochains k 𝔩 S m)
  map f := ModuleCat.ofHom (chevalleyPullback k 𝔩 (leOfHom f) m)
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  map_comp _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

/-- The commutative factorization algebra `Ω(L) = Fact(C^·_chev(L))` of a Lie-* algebra with
topological fibres `𝔩_x`: `Ω(L)^m_S = C^m_cont(∏_{x ∈ S} 𝔩_x)` (Künneth), unital maps the
pull-backs, the Chevalley differential and the cup product; `Ω(L)_∅ = k`. Bundled as a
`GradedRanDiagram`: the unit, factorization, `d ∘ d = 0` and Leibniz laws are not carried.
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §12.6.3, unnumbered.
Catalogue: rt-def-commutative-factorization-algebra-associated-chevalley-compl. -/
def chevalleyFactorizationAlgebra : GradedRanDiagram k P where
  piece := chevalleyCochainFunctor k 𝔩
  d m :=
    { app S := ModuleCat.ofHom (chevalleyDifferential k 𝔩 S m)
      naturality S T f := ModuleCat.hom_ext (LinearMap.ext fun c => by
        have h : S ⊆ T := leOfHom f
        change chevalleyDifferential k 𝔩 T m (chevalleyPullback k 𝔩 h m c) =
          chevalleyPullback k 𝔩 h (m + 1) (chevalleyDifferential k 𝔩 S m c)
        refine Eq.symm (Subtype.ext (AlternatingMap.ext fun v => ?_))
        cases m with
        | zero =>
          have h0' : ∀ (L : Type u) [LieRing L] [LieAlgebra k L]
              (c : L [⋀^Fin 0]→ₗ[k] TrivialLieModule k L k),
              LieModule.Cohomology.alternatingDifferential k L (TrivialLieModule k L k) 0 c =
                0 := by
            intro L _ _ c
            ext v
            simp only [Nat.reduceAdd, LieModule.Cohomology.alternatingDifferential, add_zero,
              LinearMap.coe_comp, Function.comp_apply,
              AlternatingMap.alternatizeUncurryFinLM_apply,
              AlternatingMap.alternatizeUncurryFin_apply, Finset.univ_unique,
              Fin.default_eq_zero, Fin.isValue, Int.reduceNeg, Fin.val_eq_zero, pow_zero,
              LinearMap.mk₂_apply, LinearMap.compAlternatingMap_apply,
              LieModule.toEnd_apply_apply, trivial_lie_zero, smul_zero, Finset.sum_const_zero,
              AlternatingMap.zero_apply]
          have h0 : ∀ (L : Type u) [LieRing L] [LieAlgebra k L] (c : L [⋀^Fin 0]→ₗ[k] k),
              LieModule.Cohomology.alternatingDifferential k L (TrivialLieModule k L k) 0 c =
                0 := fun L _ _ c => h0' L c
          change LieModule.Cohomology.alternatingDifferential k (∀ x : ↥S, 𝔩 x)
              (TrivialLieModule k (∀ x : ↥S, 𝔩 x) k) 0 c.1 (fun i x => v i ⟨x, h x.2⟩) =
            LieModule.Cohomology.alternatingDifferential k (∀ x : ↥T, 𝔩 x)
              (TrivialLieModule k (∀ x : ↥T, 𝔩 x) k) 0 (chevalleyPullback k 𝔩 h 0 c).1 v
          rw [h0, h0]
          rfl
        | succ m =>
          have hd' : ∀ (L : Type u) [LieRing L] [LieAlgebra k L]
              (c : L [⋀^Fin (m + 1)]→ₗ[k] TrivialLieModule k L k)
              (v : Fin (m + 2) → L),
              LieModule.Cohomology.alternatingDifferential k L (TrivialLieModule k L k) (m + 1) c
                  v =
                -∑ σ : Equiv.Perm.ModSumCongr (Fin m) (Fin 2), Equiv.Perm.sign σ.out •
                  c (Matrix.vecCons ⁅v (finSumFinEquiv (σ.out (.inr 0))),
                    v (finSumFinEquiv (σ.out (.inr 1)))⁆
                      fun i => v (finSumFinEquiv (σ.out (.inl i)))) := by
            intro L _ _ c v
            have h0 : (LinearMap.mk₂ k (fun (c : L [⋀^Fin (m + 1)]→ₗ[k] TrivialLieModule k L k) x =>
                (LieModule.toEnd k L (TrivialLieModule k L k) x).compAlternatingMap c)
                (fun _ _ _ => by
                  ext
                  simp only [LinearMap.compAlternatingMap_add, AlternatingMap.add_apply,
                    LinearMap.compAlternatingMap_apply, LieModule.toEnd_apply_apply])
                (fun _ _ _ => by
                  ext
                  simp only [LinearMap.compAlternatingMap_smul, AlternatingMap.smul_apply,
                    LinearMap.compAlternatingMap_apply, LieModule.toEnd_apply_apply])
                (fun _ _ _ => by
                  ext
                  simp only [map_add, LinearMap.add_compAlternatingMap, AlternatingMap.add_apply,
                    LinearMap.compAlternatingMap_apply, LieModule.toEnd_apply_apply])
                (fun _ _ _ => by
                  ext
                  simp only [map_smul, LinearMap.smul_compAlternatingMap, AlternatingMap.smul_apply,
                    LinearMap.compAlternatingMap_apply, LieModule.toEnd_apply_apply])) = 0 := by
              ext c x w
              simp only [LinearMap.mk₂_apply, LinearMap.compAlternatingMap_apply,
                LieModule.toEnd_apply_apply, trivial_lie_zero, LinearMap.zero_apply,
                AlternatingMap.zero_apply]
            simp only [LieModule.Cohomology.alternatingDifferential, h0, LinearMap.comp_zero,
              LinearMap.coe_mk, AddHom.coe_mk, zero_add, AlternatingMap.neg_apply,
              AlternatingMap.domDomCongr_apply, LinearMap.compAlternatingMap_apply,
              AlternatingMap.domCoprod_apply, FunLike.coe_sum, Finset.sum_apply, map_sum]
            refine congrArg _ (Finset.sum_congr rfl fun σ _ => ?_)
            conv_lhs => rw [← Quotient.out_eq' σ]
            rw [AlternatingMap.domCoprod.summand_mk'', FunLike.coe_smul, Pi.smul_apply]
            simp only [MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply,
              AlternatingMap.coe_multilinearMap, Function.comp_apply, LinearMap.comp_apply,
              LinearEquiv.coe_coe]
            rw [Units.smul_def, TensorProduct.smul_tmul', TensorProduct.comm_tmul,
              TensorProduct.uncurry_apply, LinearMap.map_smul_of_tower, LinearMap.comp_apply,
              LinearEquiv.coe_coe, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
              AlternatingMap.curryLeft_apply_apply]
            rfl
          have hd : ∀ (L : Type u) [LieRing L] [LieAlgebra k L] (c : L [⋀^Fin (m + 1)]→ₗ[k] k)
              (v : Fin (m + 2) → L),
              LieModule.Cohomology.alternatingDifferential k L (TrivialLieModule k L k) (m + 1) c
                  v =
                -∑ σ : Equiv.Perm.ModSumCongr (Fin m) (Fin 2), Equiv.Perm.sign σ.out •
                  c (Matrix.vecCons ⁅v (finSumFinEquiv (σ.out (.inr 0))),
                    v (finSumFinEquiv (σ.out (.inr 1)))⁆
                      fun i => v (finSumFinEquiv (σ.out (.inl i)))) := fun L _ _ c v => hd' L c v
          change LieModule.Cohomology.alternatingDifferential k (∀ x : ↥S, 𝔩 x)
              (TrivialLieModule k (∀ x : ↥S, 𝔩 x) k) (m + 1) c.1 (fun i x => v i ⟨x, h x.2⟩) =
            LieModule.Cohomology.alternatingDifferential k (∀ x : ↥T, 𝔩 x)
              (TrivialLieModule k (∀ x : ↥T, 𝔩 x) k) (m + 1) (chevalleyPullback k 𝔩 h (m + 1) c).1 v
          rw [hd, hd]
          refine congrArg _ (Finset.sum_congr rfl fun σ _ => congrArg _ (congrArg c.1 ?_))
          funext j
          exact Fin.cases rfl (fun i => rfl) j) }
  mul p q :=
    { app S := ModuleCat.ofHom (TensorProduct.lift (chevalleyCup k 𝔩 S p q))
      naturality _ _ f := ModuleCat.hom_ext (TensorProduct.ext' fun a b =>
        Subtype.ext (AlternatingMap.ext fun v => by
          have hcup : ∀ (L : Type u) [LieRing L] [LieAlgebra k L] (a : L [⋀^Fin p]→ₗ[k] k)
              (b : L [⋀^Fin q]→ₗ[k] k) (v : Fin (p + q) → L),
              LieModule.Cohomology.cup k L a b v =
                ∑ σ : Equiv.Perm.ModSumCongr (Fin p) (Fin q), Equiv.Perm.sign σ.out •
                  (a (fun i => v (finSumFinEquiv (σ.out (.inl i)))) *
                    b (fun i => v (finSumFinEquiv (σ.out (.inr i))))) := by
            intro L _ _ a b v
            simp only [LieModule.Cohomology.cup, AlternatingMap.domDomCongr_apply,
              LinearMap.compAlternatingMap_apply, AlternatingMap.domCoprod_apply,
              FunLike.coe_sum, Finset.sum_apply, map_sum]
            refine Finset.sum_congr rfl fun σ _ => ?_
            conv_lhs => rw [← Quotient.out_eq' σ]
            rw [AlternatingMap.domCoprod.summand_mk'', FunLike.coe_smul, Pi.smul_apply]
            simp only [MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply,
              AlternatingMap.coe_multilinearMap, Function.comp_apply]
            rw [Units.smul_def, LinearMap.map_smul_of_tower, LinearMap.mul'_apply,
              Units.smul_def]
          change LieModule.Cohomology.cup k _ _ _ v = LieModule.Cohomology.cup k _ _ _ _
          rw [hcup, hcup]
          rfl)) }

/-- The arc algebra `L⁺(n') = k[[t]] ⊗ n'` of a Lie algebra `n'` (Mathlib's `ExtendScalars`).
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §12.5.4, unnumbered.
Catalogue: rt-def-factorization-algebra-6. -/
abbrev ArcAlgebra (n' : Type u) [LieRing n'] [LieAlgebra k n'] : Type u :=
  PowerSeries k ⊗[k] n'

namespace ArcAlgebra

variable (n' : Type u) [LieRing n'] [LieAlgebra k n']

/-- The coefficients `f ⊗ y ↦ (fᵢ y)ᵢ : L⁺(n') → ∏_ℕ n'`.
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §12.5.4, unnumbered.
Catalogue: rt-def-factorization-algebra-6. -/
def coeffs : ArcAlgebra k n' →ₗ[k] ℕ → n' :=
  LinearMap.pi fun i => TensorProduct.lift ((LinearMap.lsmul k n').comp (PowerSeries.coeff i))

variable [TopologicalSpace n']

/-- The `t`-adic topology of `L⁺(n')` (for discrete `n'`): induced by the coefficients from the
product topology of `∏_ℕ n'`.
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §12.5.4, unnumbered.
Catalogue: rt-def-factorization-algebra-6. -/
instance : TopologicalSpace (ArcAlgebra k n') :=
  TopologicalSpace.induced (coeffs k n') inferInstance

/-- `L⁺(n')` is a topological additive group.
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §12.5.4, unnumbered.
Catalogue: rt-def-factorization-algebra-6. -/
instance [IsTopologicalAddGroup n'] : IsTopologicalAddGroup (ArcAlgebra k n') :=
  topologicalAddGroup_induced (coeffs k n')

/-- The bracket of `L⁺(n')` is `t`-adically continuous.
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §12.5.4, unnumbered.
Catalogue: rt-def-factorization-algebra-6. -/
instance [IsTopologicalAddGroup n'] [ContinuousLieBracket n'] :
    ContinuousLieBracket (ArcAlgebra k n') := by
  have coeffs_lie : ∀ (a b : ArcAlgebra k n') (i : ℕ), coeffs k n' ⁅a, b⁆ i =
      ∑ p ∈ Finset.antidiagonal i, ⁅coeffs k n' a p.1, coeffs k n' b p.2⁆ := by
    intro a b i
    induction a using TensorProduct.induction_on with
    | zero =>
      rw [show ⁅(0 : ArcAlgebra k n'), b⁆ = 0 from zero_lie b]
      simp only [map_zero, Pi.zero_apply, zero_lie, Finset.sum_const_zero]
    | add a a' ha ha' =>
      rw [show ⁅(a + a' : ArcAlgebra k n'), b⁆ =
          ⁅(a : ArcAlgebra k n'), b⁆ + ⁅(a' : ArcAlgebra k n'), b⁆
        from add_lie a a' b]
      simp only [map_add, Pi.add_apply, ha, ha', add_lie, Finset.sum_add_distrib]
    | tmul f y =>
      induction b using TensorProduct.induction_on with
      | zero =>
        rw [show ⁅(f ⊗ₜ y : ArcAlgebra k n'), (0 : ArcAlgebra k n')⁆ = 0
          from lie_zero (f ⊗ₜ[k] y : ArcAlgebra k n')]
        simp only [map_zero, Pi.zero_apply, lie_zero, Finset.sum_const_zero]
      | add b b' hb hb' =>
        rw [show ⁅(f ⊗ₜ y : ArcAlgebra k n'), (b + b' : ArcAlgebra k n')⁆ =
          ⁅(f ⊗ₜ y : ArcAlgebra k n'), (b : ArcAlgebra k n')⁆ +
            ⁅(f ⊗ₜ y : ArcAlgebra k n'), (b' : ArcAlgebra k n')⁆
          from lie_add (f ⊗ₜ[k] y : ArcAlgebra k n') b b']
        simp only [map_add, Pi.add_apply, hb, hb', lie_add, Finset.sum_add_distrib]
      | tmul g z =>
        change coeffs k n' ((f * g) ⊗ₜ ⁅y, z⁆) i = _
        simp only [coeffs, LinearMap.pi_apply, TensorProduct.lift.tmul, LinearMap.comp_apply,
          LinearMap.lsmul_apply, PowerSeries.coeff_mul, Finset.sum_smul, smul_lie, lie_smul,
          smul_smul]
        exact Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
  refine ⟨continuous_induced_rng.2 (continuous_pi fun i => ?_)⟩
  have hc : ∀ j, Continuous fun a : ArcAlgebra k n' => coeffs k n' a j :=
    fun j => (continuous_apply j).comp continuous_induced_dom
  simp only [Function.comp_def, coeffs_lie]
  exact continuous_finsetSum _ fun p _ => ContinuousLieBracket.continuous_lie.comp
    (((hc p.1).comp continuous_fst).prodMk ((hc p.2).comp continuous_snd))

end ArcAlgebra

/-- `Ω(n') = C^·(L⁺(n'))`: the Chevalley factorization algebra `Ω(L)` at the arc fibres
`L⁺(n')_x = k[[t]] ⊗ n'_x` with the `t`-adic topology (`n'_x` discrete).
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §12.5.4, unnumbered.
Catalogue: rt-def-factorization-algebra-6. -/
def arcChevalleyFactorizationAlgebra (n' : P → Type u) [∀ x, LieRing (n' x)]
    [∀ x, LieAlgebra k (n' x)] [∀ x, TopologicalSpace (n' x)] [∀ x, DiscreteTopology (n' x)] :
    GradedRanDiagram k P :=
  chevalleyFactorizationAlgebra k fun x => ArcAlgebra k (n' x)

/-- `N`-bounded tuples: `w : Fin m → ∏_{x ∈ S} 𝔩_x`, each `w i` supported at one point, at most
`N` of them nonzero at each point; `C^·(∏_S 𝔩_x)` restricted to them is `⨂_{x ∈ S} C(𝔩_x)/C^{>N}`.
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §12.6.5, unnumbered.
Catalogue: rt-con-commutative-factorization-algebra-n. -/
def chevalleyBoundedTuples (N : ℕ) (S : Finset P) (m : ℕ) : Type u :=
  {w : Fin m → ∀ x : ↥S, 𝔩 x // (∀ i (y z : ↥S), w i y ≠ 0 → w i z ≠ 0 → y = z) ∧
    ∀ y : ↥S, Nat.card {i // w i y ≠ 0} ≤ N}

/-- A tuple dominated by an `N`-bounded one along an injection is `N`-bounded.
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §12.6.5, unnumbered.
Catalogue: rt-con-commutative-factorization-algebra-n. -/
def chevalleyBoundedTuples.ofLE {N : ℕ} {S : Finset P} {m m' : ℕ}
    (t : chevalleyBoundedTuples 𝔩 N S m) (u : Fin m' → ∀ x : ↥S, 𝔩 x) (g : Fin m' → Fin m)
    (hg : Function.Injective g) (hu : ∀ i y, u i y ≠ 0 → t.1 (g i) y ≠ 0) :
    chevalleyBoundedTuples 𝔩 N S m' :=
  ⟨u, fun i y z hy hz => t.2.1 (g i) y z (hu i y hy) (hu i z hz), fun y =>
    (Nat.card_le_card_of_injective (fun i : {i // u i y ≠ 0} => (⟨g i.1, hu i.1 y i.2⟩ :
      {j // t.1 j y ≠ 0})) fun _ _ h => Subtype.ext (hg (congrArg Subtype.val h))).trans
      (t.2.2 y)⟩

/-- Restriction of continuous cochains of `∏_{x ∈ S} 𝔩_x` to `N`-bounded tuples.
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §12.6.5, unnumbered.
Catalogue: rt-con-commutative-factorization-algebra-n. -/
def chevalleyRestrict (N : ℕ) (S : Finset P) (m : ℕ) :
    chevalleyCochains k 𝔩 S m →ₗ[k] chevalleyBoundedTuples 𝔩 N S m → k where
  toFun c t := c.1 t.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `Ω(L)_N,S` in degree `m`: continuous cochains of `∏_{x ∈ S} 𝔩_x` restricted to `N`-bounded
tuples (`≅ C / C^{>N}`-factorwise: the kernel is the cochains killed by the truncation).
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §12.6.5, unnumbered.
Catalogue: rt-con-commutative-factorization-algebra-n. -/
abbrev chevalleyTruncation (N : ℕ) (S : Finset P) (m : ℕ) :
    Submodule k (chevalleyBoundedTuples 𝔩 N S m → k) :=
  LinearMap.range (chevalleyRestrict k 𝔩 N S m)

/-- The restriction map `Ω(L)^m_S → Ω(L)^m_{N,S}`, the quotient by `C^{>N}`.
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §12.6.5, unnumbered.
Catalogue: rt-con-commutative-factorization-algebra-n. -/
def chevalleyTruncationMap (N : ℕ) (S : Finset P) (m : ℕ) :
    chevalleyCochains k 𝔩 S m →ₗ[k] chevalleyTruncation k 𝔩 N S m :=
  (chevalleyRestrict k 𝔩 N S m).rangeRestrict

/-- The inverse system `N ↦ Ω(L)_N = Fact(C^chev(L)_N)` of truncated Chevalley factorization
algebras in degree `m`, as a functor of `(N, S)`; the maps in `N` are the quotient maps.
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §12.6.5, unnumbered.
Catalogue: rt-con-commutative-factorization-algebra-n. -/
def truncatedChevalleyFactorizationAlgebra (m : ℕ) : ℕᵒᵖ × Finset P ⥤ ModuleCat.{u} k where
  obj p := ModuleCat.of k (chevalleyTruncation k 𝔩 p.1.unop p.2 m)
  map {p q} f := ModuleCat.ofHom <| (LinearMap.funLeft k k fun t : chevalleyBoundedTuples 𝔩
      q.1.unop q.2 m => (⟨fun i x => t.1 i ⟨x, leOfHom f.2 x.2⟩,
        fun i y z hy hz => Subtype.ext (Subtype.mk.inj (t.2.1 i _ _ hy hz)),
        fun y => (t.2.2 ⟨y, leOfHom f.2 y.2⟩).trans (leOfHom f.1.unop)⟩ :
          chevalleyBoundedTuples 𝔩 p.1.unop p.2 m)).restrict
    (by rintro _ ⟨c, rfl⟩; exact ⟨chevalleyPullback k 𝔩 (leOfHom f.2) m c, rfl⟩)
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  map_comp _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

/-- The restriction `Ω(L) → Ω(L)_N` in degree `m`, natural in `S`.
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §12.6.5, unnumbered.
Catalogue: rt-con-commutative-factorization-algebra-n. -/
def chevalleyTruncationπ (m N : ℕ) : (chevalleyFactorizationAlgebra k 𝔩).piece m ⟶
    (Functor.curry.obj (truncatedChevalleyFactorizationAlgebra k 𝔩 m)).obj (Opposite.op N) where
  app S := ModuleCat.ofHom (chevalleyTruncationMap k 𝔩 N S m)
  naturality _ _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

/-- The map `range f → range g` induced by `h` when `h` maps `ker f` into `ker g`.
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §12.6.5, unnumbered.
Catalogue: rt-con-commutative-factorization-algebra-n. -/
def rangeInduced {R M M' X Y : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    (f : M →ₗ[R] X) (g : M' →ₗ[R] Y) (h : M →ₗ[R] M') (hk : ∀ c, f c = 0 → g (h c) = 0) :
    LinearMap.range f →ₗ[R] LinearMap.range g :=
  (LinearMap.ker f).liftQ (g.rangeRestrict ∘ₗ h)
      (fun c hc => LinearMap.mem_ker.2 (Subtype.ext (hk c (LinearMap.mem_ker.1 hc)))) ∘ₗ
    f.quotKerEquivRange.symm.toLinearMap

/-- `rangeInduced` on a restriction: `f c ↦ g (h c)`.
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §12.6.5, unnumbered.
Catalogue: rt-con-commutative-factorization-algebra-n. -/
theorem rangeInduced_apply {R M M' X Y : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    (f : M →ₗ[R] X) (g : M' →ₗ[R] Y) (h : M →ₗ[R] M') (hk : ∀ c, f c = 0 → g (h c) = 0)
    (c : M) : rangeInduced f g h hk (f.rangeRestrict c) = g.rangeRestrict (h c) := by
  show rangeInduced f g h hk ⟨f c, LinearMap.mem_range_self f c⟩ = _
  simp only [rangeInduced, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearMap.quotKerEquivRange_symm_apply_image]
  rfl

/-- The bilinear map `range f × range f' → range g` induced by `B` when `B` maps `ker f × M'` and
`M × ker f'` into `ker g`.
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §12.6.5, unnumbered.
Catalogue: rt-con-commutative-factorization-algebra-n. -/
def rangeInduced₂ {R M M' M'' X X' Y : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] [AddCommGroup M''] [Module R M''] [AddCommGroup X]
    [Module R X] [AddCommGroup X'] [Module R X'] [AddCommGroup Y] [Module R Y]
    (f : M →ₗ[R] X) (f' : M' →ₗ[R] X') (g : M'' →ₗ[R] Y) (B : M →ₗ[R] M' →ₗ[R] M'')
    (hk₁ : ∀ a b, f a = 0 → g (B a b) = 0) (hk₂ : ∀ a b, f' b = 0 → g (B a b) = 0) :
    LinearMap.range f →ₗ[R] LinearMap.range f' →ₗ[R] LinearMap.range g :=
  (((LinearMap.ker f).liftQ ((LinearMap.ker f').liftQ (B.compr₂ g.rangeRestrict).flip
      (fun b hb => LinearMap.mem_ker.2 (LinearMap.ext fun a =>
        Subtype.ext (hk₂ a b (LinearMap.mem_ker.1 hb))))).flip
      (fun a ha => LinearMap.mem_ker.2 (Submodule.linearMap_qext _ (LinearMap.ext fun b =>
        Subtype.ext (hk₁ a b (LinearMap.mem_ker.1 ha)))))) ∘ₗ
    f.quotKerEquivRange.symm.toLinearMap).compl₂ f'.quotKerEquivRange.symm.toLinearMap

/-- `d` on `Ω(L)_N,S`: the differential is induced on restrictions to `N`-bounded tuples, as each
term `c(⁅w_a, w_b⁆, w_…)` of `dc(w)` is `c` at an `N`-bounded tuple.
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §12.6.5, unnumbered.
Catalogue: rt-con-commutative-factorization-algebra-n. -/
def truncatedChevalleyDifferential (N : ℕ) (S : Finset P) (m : ℕ) :
    chevalleyTruncation k 𝔩 N S m →ₗ[k] chevalleyTruncation k 𝔩 N S (m + 1) :=
  rangeInduced (R := k) (M := chevalleyCochains k 𝔩 S m) (M' := chevalleyCochains k 𝔩 S (m + 1))
    (X := chevalleyBoundedTuples 𝔩 N S m → k) (Y := chevalleyBoundedTuples 𝔩 N S (m + 1) → k)
    (chevalleyRestrict k 𝔩 N S m) (chevalleyRestrict k 𝔩 N S (m + 1))
    (chevalleyDifferential k 𝔩 S m) fun c hc => by
      funext t
      change LieModule.Cohomology.alternatingDifferential k (∀ x : ↥S, 𝔩 x)
        (TrivialLieModule k (∀ x : ↥S, 𝔩 x) k) m c.1 t.1 = 0
      cases m with
      | zero =>
        have h0' : ∀ c : (∀ x : ↥S, 𝔩 x) [⋀^Fin 0]→ₗ[k] TrivialLieModule k (∀ x : ↥S, 𝔩 x) k,
            LieModule.Cohomology.alternatingDifferential k (∀ x : ↥S, 𝔩 x)
              (TrivialLieModule k (∀ x : ↥S, 𝔩 x) k) 0 c = 0 := by
          intro c
          ext v
          simp only [Nat.reduceAdd, LieModule.Cohomology.alternatingDifferential, add_zero,
            LinearMap.coe_comp, Function.comp_apply, AlternatingMap.alternatizeUncurryFinLM_apply,
            AlternatingMap.alternatizeUncurryFin_apply, Finset.univ_unique, Fin.default_eq_zero,
            Fin.isValue, Int.reduceNeg, Fin.val_eq_zero, pow_zero, LinearMap.mk₂_apply,
            LinearMap.compAlternatingMap_apply, LieModule.toEnd_apply_apply, trivial_lie_zero,
            smul_zero, Finset.sum_const_zero, AlternatingMap.zero_apply]
        have h0 : ∀ c : (∀ x : ↥S, 𝔩 x) [⋀^Fin 0]→ₗ[k] k,
            LieModule.Cohomology.alternatingDifferential k (∀ x : ↥S, 𝔩 x)
              (TrivialLieModule k (∀ x : ↥S, 𝔩 x) k) 0 c = 0 := fun c => h0' c
        rw [h0]
        rfl
      | succ m =>
        have hd' : ∀ (c : (∀ x : ↥S, 𝔩 x) [⋀^Fin (m + 1)]→ₗ[k] TrivialLieModule k (∀ x : ↥S, 𝔩 x) k)
            (v : Fin (m + 2) → ∀ x : ↥S, 𝔩 x),
            LieModule.Cohomology.alternatingDifferential k (∀ x : ↥S, 𝔩 x)
              (TrivialLieModule k (∀ x : ↥S, 𝔩 x) k) (m + 1) c v =
            -∑ σ : Equiv.Perm.ModSumCongr (Fin m) (Fin 2), Equiv.Perm.sign σ.out •
              c (Matrix.vecCons ⁅v (@finSumFinEquiv m 2 (σ.out (.inr 0))),
                v (@finSumFinEquiv m 2 (σ.out (.inr 1)))⁆
                  fun i => v (@finSumFinEquiv m 2 (σ.out (.inl i)))) := by
          intro c v
          have h0 : (LinearMap.mk₂ k (fun (c : (∀ x : ↥S, 𝔩 x) [⋀^Fin (m + 1)]→ₗ[k]
                TrivialLieModule k (∀ x : ↥S, 𝔩 x) k) x =>
              (LieModule.toEnd k (∀ x : ↥S, 𝔩 x) (TrivialLieModule k (∀ x : ↥S, 𝔩 x) k)
                x).compAlternatingMap c)
              (fun _ _ _ => by
                ext
                simp only [LinearMap.compAlternatingMap_add, AlternatingMap.add_apply,
                  LinearMap.compAlternatingMap_apply, LieModule.toEnd_apply_apply])
              (fun _ _ _ => by
                ext
                simp only [LinearMap.compAlternatingMap_smul, AlternatingMap.smul_apply,
                  LinearMap.compAlternatingMap_apply, LieModule.toEnd_apply_apply])
              (fun _ _ _ => by
                ext
                simp only [map_add, LinearMap.add_compAlternatingMap, AlternatingMap.add_apply,
                  LinearMap.compAlternatingMap_apply, LieModule.toEnd_apply_apply])
              (fun _ _ _ => by
                ext
                simp only [map_smul, LinearMap.smul_compAlternatingMap, AlternatingMap.smul_apply,
                  LinearMap.compAlternatingMap_apply, LieModule.toEnd_apply_apply])) = 0 := by
            ext c x w
            simp only [LinearMap.mk₂_apply, LinearMap.compAlternatingMap_apply,
              LieModule.toEnd_apply_apply, trivial_lie_zero, LinearMap.zero_apply,
              AlternatingMap.zero_apply]
          simp only [LieModule.Cohomology.alternatingDifferential, h0, LinearMap.comp_zero,
            LinearMap.coe_mk, AddHom.coe_mk, zero_add, AlternatingMap.neg_apply,
            AlternatingMap.domDomCongr_apply, LinearMap.compAlternatingMap_apply,
            AlternatingMap.domCoprod_apply, FunLike.coe_sum, Finset.sum_apply, map_sum]
          refine congrArg _ (Finset.sum_congr rfl fun σ _ => ?_)
          conv_lhs => rw [← Quotient.out_eq' σ]
          rw [AlternatingMap.domCoprod.summand_mk'', FunLike.coe_smul, Pi.smul_apply]
          simp only [MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply,
            AlternatingMap.coe_multilinearMap, Function.comp_apply, LinearMap.comp_apply,
            LinearEquiv.coe_coe]
          rw [Units.smul_def, TensorProduct.smul_tmul', TensorProduct.comm_tmul,
            TensorProduct.uncurry_apply, LinearMap.map_smul_of_tower, LinearMap.comp_apply,
            LinearEquiv.coe_coe, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
            AlternatingMap.curryLeft_apply_apply]
          rfl
        have hd : ∀ v : Fin (m + 2) → ∀ x : ↥S, 𝔩 x,
            LieModule.Cohomology.alternatingDifferential k (∀ x : ↥S, 𝔩 x)
              (TrivialLieModule k (∀ x : ↥S, 𝔩 x) k) (m + 1) c.1 v =
            -∑ σ : Equiv.Perm.ModSumCongr (Fin m) (Fin 2), Equiv.Perm.sign σ.out •
              c.1 (Matrix.vecCons ⁅v (@finSumFinEquiv m 2 (σ.out (.inr 0))),
                v (@finSumFinEquiv m 2 (σ.out (.inr 1)))⁆
                  fun i => v (@finSumFinEquiv m 2 (σ.out (.inl i)))) := fun v => hd' c.1 v
        rw [hd]
        refine neg_eq_zero.2 (Finset.sum_eq_zero fun σ _ => ?_)
        have he : Function.Injective fun j => @finSumFinEquiv m 2 (σ.out j) :=
          finSumFinEquiv.injective.comp σ.out.injective
        let t' := chevalleyBoundedTuples.ofLE 𝔩 t
          (Matrix.vecCons ⁅t.1 (@finSumFinEquiv m 2 (σ.out (.inr 0))),
            t.1 (@finSumFinEquiv m 2 (σ.out (.inr 1)))⁆
              fun i => t.1 (@finSumFinEquiv m 2 (σ.out (.inl i))))
          (Fin.cons (@finSumFinEquiv m 2 (σ.out (.inr 0)))
            fun i => @finSumFinEquiv m 2 (σ.out (.inl i)))
          (Fin.cons_injective_iff.2 ⟨fun ⟨i, hi⟩ => Sum.inl_ne_inr (he hi),
            fun _ _ h => Sum.inl_injective (he h)⟩) fun j y => by
            revert j
            refine Fin.cases (fun hy h0 => hy ?_) (fun i hy => ?_)
            · simp only [Fin.cons_zero] at h0
              change ⁅t.1 _ y, t.1 _ y⁆ = 0
              rw [h0, zero_lie]
            · simpa only [Matrix.cons_val_succ, Fin.cons_succ] using hy
        have h' : c.1 t'.1 = 0 := congrFun hc t'
        simp only [t', chevalleyBoundedTuples.ofLE] at h'
        simp only [h', smul_zero]
        rfl

/-- The product on `Ω(L)_N,S`, induced by the cup product (restrictions of the factors of a
shuffle of an `N`-bounded tuple are `N`-bounded).
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §12.6.5, unnumbered.
Catalogue: rt-con-commutative-factorization-algebra-n. -/
def truncatedChevalleyProduct (N : ℕ) (S : Finset P) (p q : ℕ) :
    chevalleyTruncation k 𝔩 N S p →ₗ[k] chevalleyTruncation k 𝔩 N S q →ₗ[k]
      chevalleyTruncation k 𝔩 N S (p + q) :=
  have hcup : ∀ (a : (∀ x : ↥S, 𝔩 x) [⋀^Fin p]→ₗ[k] k) (b : (∀ x : ↥S, 𝔩 x) [⋀^Fin q]→ₗ[k] k)
      (v : Fin (p + q) → ∀ x : ↥S, 𝔩 x),
      LieModule.Cohomology.cup k _ a b v =
        ∑ σ : Equiv.Perm.ModSumCongr (Fin p) (Fin q), Equiv.Perm.sign σ.out •
          (a (fun i => v (finSumFinEquiv (σ.out (.inl i)))) *
            b (fun i => v (finSumFinEquiv (σ.out (.inr i))))) := by
    intro a b v
    simp only [LieModule.Cohomology.cup, AlternatingMap.domDomCongr_apply,
      LinearMap.compAlternatingMap_apply, AlternatingMap.domCoprod_apply, FunLike.coe_sum,
      Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    conv_lhs => rw [← Quotient.out_eq' σ]
    rw [AlternatingMap.domCoprod.summand_mk'', FunLike.coe_smul, Pi.smul_apply]
    simp only [MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply,
      AlternatingMap.coe_multilinearMap, Function.comp_apply]
    rw [Units.smul_def, LinearMap.map_smul_of_tower, LinearMap.mul'_apply, Units.smul_def]
  rangeInduced₂ (R := k) (M := chevalleyCochains k 𝔩 S p) (M' := chevalleyCochains k 𝔩 S q)
    (M'' := chevalleyCochains k 𝔩 S (p + q)) (X := chevalleyBoundedTuples 𝔩 N S p → k)
    (X' := chevalleyBoundedTuples 𝔩 N S q → k) (Y := chevalleyBoundedTuples 𝔩 N S (p + q) → k)
    (chevalleyRestrict k 𝔩 N S p) (chevalleyRestrict k 𝔩 N S q)
    (chevalleyRestrict k 𝔩 N S (p + q)) (chevalleyCup k 𝔩 S p q)
    (fun a b ha => funext fun t => by
      change LieModule.Cohomology.cup k _ a.1 b.1 t.1 = 0
      rw [hcup]
      refine Finset.sum_eq_zero fun σ _ => ?_
      have he : Function.Injective fun j => @finSumFinEquiv p q (σ.out j) :=
        finSumFinEquiv.injective.comp σ.out.injective
      have h' : a.1 (fun i => t.1 (@finSumFinEquiv p q (σ.out (.inl i)))) = 0 :=
        congrFun ha (chevalleyBoundedTuples.ofLE 𝔩 t _ _ (he.comp Sum.inl_injective)
          fun _ _ h => h)
      simp only [h', zero_mul, smul_zero])
    (fun a b hb => funext fun t => by
      change LieModule.Cohomology.cup k _ a.1 b.1 t.1 = 0
      rw [hcup]
      refine Finset.sum_eq_zero fun σ _ => ?_
      have he : Function.Injective fun j => @finSumFinEquiv p q (σ.out j) :=
        finSumFinEquiv.injective.comp σ.out.injective
      have h' : b.1 (fun i => t.1 (@finSumFinEquiv p q (σ.out (.inr i)))) = 0 :=
        congrFun hb (chevalleyBoundedTuples.ofLE 𝔩 t _ _ (he.comp Sum.inr_injective)
          fun _ _ h => h)
      simp only [h', mul_zero, smul_zero])

/-- `d : Ω(L)^m_N → Ω(L)^{m+1}_N`, natural in `(N, S)`.
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §12.6.5, unnumbered.
Catalogue: rt-con-commutative-factorization-algebra-n. -/
def truncatedChevalleyFactorizationAlgebraD (m : ℕ) :
    truncatedChevalleyFactorizationAlgebra k 𝔩 m ⟶
      truncatedChevalleyFactorizationAlgebra k 𝔩 (m + 1) where
  app p := ModuleCat.ofHom (truncatedChevalleyDifferential k 𝔩 p.1.unop p.2 m)
  naturality p q f := ModuleCat.hom_ext (LinearMap.ext fun x => by
    obtain ⟨_, c, rfl⟩ := x
    change truncatedChevalleyDifferential k 𝔩 _ _ m (chevalleyTruncationMap k 𝔩 _ _ m
        (chevalleyPullback k 𝔩 (leOfHom f.2) m c)) =
      ((truncatedChevalleyFactorizationAlgebra k 𝔩 (m + 1)).map f).hom
        (truncatedChevalleyDifferential k 𝔩 _ _ m (chevalleyTruncationMap k 𝔩 _ _ m c))
    have hnat : chevalleyPullback k 𝔩 (leOfHom f.2) (m + 1) (chevalleyDifferential k 𝔩 _ m c) =
        chevalleyDifferential k 𝔩 _ m (chevalleyPullback k 𝔩 (leOfHom f.2) m c) :=
      (congrArg (fun φ => φ.hom c) (((chevalleyFactorizationAlgebra k 𝔩).d m).naturality f.2)).symm
    rw [truncatedChevalleyDifferential, truncatedChevalleyDifferential, chevalleyTruncationMap,
      chevalleyTruncationMap, rangeInduced_apply, rangeInduced_apply, ← hnat]
    rfl)

end AlgebraicGeometry

namespace ChiralAlgebra

/-- The ambient of the chiral bracket `j_*j^*(A ⊠ A) → Δ_!A` on a curve `X`: `D`-modules on `X`
(`𝒟`) and on `X²` (`𝒟₂`), `⊠`, `j_*j^*` with its unit, and `Δ_!`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§3.7.6, unnumbered.
Catalogue: rt-def-commutative-chiral-algebra. -/
structure BracketAmbient (𝒟 𝒟₂ : Type*) [Category 𝒟] [Category 𝒟₂] where
  /-- External tensor product `⊠`. -/
  boxtimes : 𝒟 ⥤ 𝒟 ⥤ 𝒟₂
  /-- `j_*j^*`, `j : X² − Δ ↪ X²`. -/
  jj : 𝒟₂ ⥤ 𝒟₂
  /-- The unit `M → j_*j^*M`. -/
  unit : 𝟭 𝒟₂ ⟶ jj
  /-- `Δ_!`, `Δ : X → X²` the diagonal. -/
  diag : 𝒟 ⥤ 𝒟₂

/-- A chiral algebra `(A, μ)` is *commutative* if its bracket `μ : j_*j^*(A ⊠ A) → Δ_!A` maps
`A ⊠ A` to `0`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke
eigensheaves, §3.7.6, unnumbered.
Catalogue: rt-def-commutative-chiral-algebra. -/
def IsCommutative {𝒟 𝒟₂ : Type*} [Category 𝒟] [Category 𝒟₂] [HasZeroMorphisms 𝒟₂]
    (E : BracketAmbient 𝒟 𝒟₂) {A : 𝒟} (μ : E.jj.obj ((E.boxtimes.obj A).obj A) ⟶ E.diag.obj A) :
    Prop :=
  E.unit.app ((E.boxtimes.obj A).obj A) ≫ μ = 0

end ChiralAlgebra

namespace LieStarAlgebra

variable {ℒ 𝒰 : Type u} [Category.{v} ℒ] [Category.{v} 𝒰] (j : ℒ ⥤ 𝒰) {L : ℒ}

/-- `(L', α') ↦ L'` on a full subcategory `P` of `Modif(L)` (for `Modif^{cl,flat}(L)`).
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §D.4.1, unnumbered.
Catalogue: rt-con-category-classical-flat-modifications-compatible-given-exten. -/
abbrev modifForget (P : ObjectProperty (Modif j L)) : P.FullSubcategory ⥤ ℒ :=
  P.ι ⋙ (ChiralAlgebra.isModification j L).ι ⋙ CostructuredArrow.proj j (j.obj L)

/-- `(L', α' : L' → L̃)` is in `C_{L̃}` when `α'` restricts to `α : j^*L → j^*L̃` on `X - x`.
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §D.4.1, unnumbered.
Catalogue: rt-con-category-classical-flat-modifications-compatible-given-exten. -/
def isModifCompatible (P : ObjectProperty (Modif j L)) {L' : ℒ} (α : j.obj L ⟶ j.obj L') :
    ObjectProperty (CostructuredArrow (modifForget j P) L') :=
  fun M => j.map M.hom = M.left.obj.obj.hom ≫ α

/-- `C_{L̃}`: modifications `L' ∈ P` (`= Modif^{cl,flat}(L)`) with `α' : L' → L̃` restricting
to `α` on `X - x`.
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §D.4.1, unnumbered.
Catalogue: rt-con-category-classical-flat-modifications-compatible-given-exten. -/
abbrev ModifCompatible (P : ObjectProperty (Modif j L)) {L' : ℒ} (α : j.obj L ⟶ j.obj L') :=
  (isModifCompatible j P α).FullSubcategory

end LieStarAlgebra

end
