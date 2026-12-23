/-
Lemmas only: torsions of coverings along homeomorphisms of spaces of two universes.
-/
import Canon.Lemmas.CWComplex.CoveringBaseChange
import Canon.Lemmas.CWComplex.TorsionModel
import Canon.Lemmas.Manifold3.SurgeryTransfer
import Canon.Lemmas.Manifold3.SurgeryTransfer.Basic
import Canon.Lemmas.Torsion.BasisMatrix
import Canon.Lemmas.Torsion.FieldMap

/-!
# Torsions of coverings along homeomorphisms between universes

A homeomorphism of a space in one universe with a space in another, equivariant along an
isomorphism of the groups, identifies the equivariant singular chains.  So a based model of the
one gives a based model of the other with the same matrices, and a torsion goes to its image
under any compatible homomorphism of fields.

## Main results

* `AlgebraicTopology.singularChainCongr_singularChainMap`: naturality of the chains.
* `Topology.RelCWComplex.IsModelTorsion.congr_universe`: the transfer.
-/

open CategoryTheory AlgebraicTopology ChainComplex Simplicial Opposite

universe u v

noncomputable section

namespace ChainComplex

variable {A : Type u} [Ring A] {B : Type v} [Ring B]
  {P S : ChainComplex (ModuleCat.{u} A) ℕ} {P' S' : ChainComplex (ModuleCat.{v} B) ℕ}

/-- Additive identifications of two maps of complexes keep bijectivity on homology, whatever the
rings and universes. -/
theorem injective_surjective_onHomology_of_addEquiv {g : P ⟶ S} {g' : P' ⟶ S'}
    (e : ∀ n, P.X n ≃+ P'.X n) (ψ : ∀ n, S.X n ≃+ S'.X n)
    (he : ∀ n x, e n ((P.d (n + 1) n).hom x) = (P'.d (n + 1) n).hom (e (n + 1) x))
    (hψ : ∀ n x, ψ n ((S.d (n + 1) n).hom x) = (S'.d (n + 1) n).hom (ψ (n + 1) x))
    (hg : ∀ n x, (g'.f n).hom (e n x) = ψ n ((g.f n).hom x))
    (hi : InjectiveOnHomology g) (hs : SurjectiveOnHomology g) :
    InjectiveOnHomology g' ∧ SurjectiveOnHomology g' := by
  have hcyc : ∀ n (x : P.X n), IsChainCycle P' n (e n x) ↔ IsChainCycle P n x := by
    rintro (_ | n) x
    · exact Iff.rfl
    · show (P'.d (n + 1) n).hom _ = 0 ↔ (P.d (n + 1) n).hom x = 0
      rw [← he, map_eq_zero_iff _ (e n).injective]
  have hcyc' : ∀ n (x : S.X n), IsChainCycle S' n (ψ n x) ↔ IsChainCycle S n x := by
    rintro (_ | n) x
    · exact Iff.rfl
    · show (S'.d (n + 1) n).hom _ = 0 ↔ (S.d (n + 1) n).hom x = 0
      rw [← hψ, map_eq_zero_iff _ (ψ n).injective]
  refine ⟨fun n c' hc' => ?_, fun n r' hr' => ?_⟩
  · rintro ⟨w', hw'⟩
    obtain ⟨c, rfl⟩ := (e n).surjective c'
    obtain ⟨w, rfl⟩ := (ψ (n + 1)).surjective w'
    rw [hg, ← hψ] at hw'
    obtain ⟨v, rfl⟩ := hi n c ((hcyc n c).1 hc') ⟨w, (ψ n).injective hw'⟩
    exact ⟨e (n + 1) v, he n v⟩
  · obtain ⟨r, rfl⟩ := (ψ n).surjective r'
    obtain ⟨c, w, hc, rfl⟩ := hs n r ((hcyc' n r).1 hr')
    exact ⟨e n c, ψ (n + 1) w, (hcyc n c).2 hc, by rw [map_add, hg, hψ]⟩

/-- A based model goes along an isomorphism of rings and a semilinear identification of the
targets: the matrices are the images. -/
theorem exists_based_model_congr {A : Type u} [CommRing A] {B : Type v} [CommRing B] (ε : A ≃+* B)
    {P S : ChainComplex (ModuleCat.{u} A) ℕ} {S' : ChainComplex (ModuleCat.{v} B) ℕ}
    (ψ : ∀ n, S.X n ≃+ S'.X n) (hψsmul : ∀ n (r : A) x, ψ n (r • x) = ε r • ψ n x)
    (hψd : ∀ n x, ψ n ((S.d (n + 1) n).hom x) = (S'.d (n + 1) n).hom (ψ (n + 1) x))
    {N : ℕ → ℕ} (b : ∀ n, Module.Basis (Fin (N n)) A (P.X n)) {g : P ⟶ S}
    (hi : InjectiveOnHomology g) (hs : SurjectiveOnHomology g) :
    ∃ (P' : ChainComplex (ModuleCat.{v} B) ℕ) (b' : ∀ n, Module.Basis (Fin (N n)) B (P'.X n))
      (g' : P' ⟶ S'), InjectiveOnHomology g' ∧ SurjectiveOnHomology g' ∧
      ∀ n, Torsion.basisMatrix P' b' n = (Torsion.basisMatrix P b n).map ε := by
  let M : ∀ n, Matrix (Fin (N n)) (Fin (N (n + 1))) B := fun n =>
    (Torsion.basisMatrix P b n).map ε
  have hM : ∀ n, M n * M (n + 1) = 0 := fun n => by
    simp only [M, ← Matrix.map_mul, Torsion.basisMatrix_mul P b n,
      Matrix.map_zero _ (map_zero ε)]
  let P' : ChainComplex (ModuleCat.{v} B) ℕ :=
    ChainComplex.of (fun n => ModuleCat.of B (Fin (N n) → B))
      (fun n => ModuleCat.ofHom (Matrix.mulVecLin (M n))) fun n => by
      rw [← ModuleCat.ofHom_comp, ← Matrix.mulVecLin_mul, hM n, Matrix.mulVecLin_zero]
      rfl
  let b' : ∀ n, Module.Basis (Fin (N n)) B (P'.X n) := fun n => Pi.basisFun B (Fin (N n))
  let E : ∀ n, P.X n ≃+ P'.X n := fun n =>
    (b n).equivFun.toAddEquiv.trans (AddEquiv.piCongrRight fun _ => ε.toAddEquiv)
  have hE₀ : ∀ n x, (b' n).equivFun (E n x) = fun j => ε ((b n).equivFun x j) := fun n x => by
    funext j
    simp [b', E, Module.Basis.equivFun_apply]
    rfl
  have hd : ∀ n (y : P'.X (n + 1)), (P'.d (n + 1) n).hom y = (M n).mulVec y := fun n y => by
    simp only [P']
    rw [ChainComplex.of_d]
    rfl
  have hE : ∀ n x, E n ((P.d (n + 1) n).hom x) = (P'.d (n + 1) n).hom (E (n + 1) x) := by
    intro n x
    rw [hd]
    funext j
    show ε ((b n).equivFun ((P.d (n + 1) n).hom x) j) =
      ((Torsion.basisMatrix P b n).map ε).mulVec (ε ∘ (b (n + 1)).equivFun x) j
    rw [← Torsion.basisMatrix_mulVec_equivFun]
    exact RingHom.map_mulVec ε.toRingHom _ _ j
  let f : ∀ n, P'.X n →ₗ[B] S'.X n := fun n =>
    (b' n).constr ℕ fun j => ψ n ((g.f n).hom (b n j))
  have hf : ∀ n x, f n (E n x) = ψ n ((g.f n).hom x) := fun n x => by
    conv_rhs => rw [← (b n).sum_equivFun x]
    rw [Module.Basis.constr_apply_fintype, hE₀]
    simp only [map_sum, map_smul, hψsmul]
  let g' : P' ⟶ S' :=
    { f := fun n => ModuleCat.ofHom (f n)
      comm' := by
        intro i j hij
        obtain rfl : j + 1 = i := hij
        refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
        obtain ⟨x, rfl⟩ := (E (j + 1)).surjective y
        show (S'.d (j + 1) j).hom (f (j + 1) (E (j + 1) x)) =
          f j ((P'.d (j + 1) j).hom (E (j + 1) x))
        rw [← hE, hf, hf, ← hψd, ChainComplex.map_d_apply] }
  obtain ⟨hi', hs'⟩ := injective_surjective_onHomology_of_addEquiv (g' := g')
    E ψ hE hψd hf hi hs
  refine ⟨P', b', g', hi', hs', fun n => Matrix.ext fun a c => ?_⟩
  show LinearMap.toMatrix (b' (n + 1)) (b' n) (P'.d (n + 1) n).hom a c = M n a c
  rw [LinearMap.toMatrix_apply, hd]
  simp only [b']
  erw [Pi.basisFun_repr, Pi.basisFun_apply, Matrix.mulVec_single_one]
  rfl

end ChainComplex

namespace AlgebraicTopology

/-- The identification of chains by a homeomorphism commutes with the maps of chains. -/
theorem singularChainCongr_singularChainMap {X X' : Type u} [TopologicalSpace X]
    [TopologicalSpace X'] {Y Y' : Type v} [TopologicalSpace Y] [TopologicalSpace Y']
    (e : X ≃ₜ Y) (e' : X' ≃ₜ Y') (f : C(X, X')) (f' : C(Y, Y'))
    (h : ∀ x, e' (f x) = f' (e x)) (n : ℕ) (c : (singularChainComplexB ℤ X).X n) :
    singularChainCongr ℤ e' n (((singularChainMap ℤ f).f n).hom c) =
      ((singularChainMap ℤ f').f n).hom (singularChainCongr ℤ e n c) := by
  have key : (singularChainCongr ℤ e' n).toLinearMap.comp ((singularChainMap ℤ f).f n).hom =
      ((singularChainMap ℤ f').f n).hom.comp (singularChainCongr ℤ e n).toLinearMap := by
    refine singularChain_linearMap_ext ℤ fun σ => ?_
    have hσ : singularSimplexChain ℤ σ =
        simplexChain (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n⦌) σ) := by
      rw [simplexChain, Equiv.symm_apply_apply]
      rfl
    rw [hσ, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe]
    erw [map_simplexChain, singularChainCongr_simplexChain, singularChainCongr_simplexChain,
      map_simplexChain]
    exact congrArg simplexChain (ContinuousMap.ext fun z => h _)
  exact congrArg (fun k => k c) key

end AlgebraicTopology

namespace Topology.RelCWComplex

variable {F₁ G₁ : Type u} [TopologicalSpace F₁] [CommGroup G₁] [MulAction G₁ F₁]
  [ContinuousConstSMul G₁ F₁] {F G : Type v} [TopologicalSpace F] [CommGroup G] [MulAction G F]
  [ContinuousConstSMul G F]

/-- An intertwiner of two representations commutes with the actions of the group rings. -/
theorem linearEquiv_asAlgebraHom {R : Type*} [CommRing R] {H₁ H : Type*} [Monoid H₁] [Monoid H]
    {V W : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (ρ₁ : Representation R H₁ V) (ρ : Representation R H W) (θ : H₁ ≃* H) (L : V ≃ₗ[R] W)
    (h : ∀ g c, L (ρ₁ g c) = ρ (θ g) (L c)) (r : MonoidAlgebra R H₁) (c : V) :
    L (ρ₁.asAlgebraHom r c) =
      ρ.asAlgebraHom (MonoidAlgebra.mapDomainRingEquiv R θ r) (L c) := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add r r' hr hr' => simp only [map_add, LinearMap.add_apply, hr, hr']
  | single d k =>
    rw [MonoidAlgebra.mapDomainRingEquiv_single, Representation.asAlgebraHom_single,
      Representation.asAlgebraHom_single, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, h]

/-- Scalars act on equivariant chains through the representation. -/
theorem singularChainOf_smul {E : Type u} [TopologicalSpace E] {H : Type*} [Group H]
    [MulAction H E] [ContinuousConstSMul H E] {R : Type*} [CommRing R] {n : ℕ}
    (r : MonoidAlgebra R H) (x : (equivariantSingularComplex R E H).X n) :
    singularChainOf (r • x) =
      (singularRepresentation R E H n).asAlgebraHom r (singularChainOf x) :=
  (singularRepresentation R E H n).asModuleEquiv_map_smul r x

/-- An equivariant homeomorphism between universes identifies the equivariant chains. -/
theorem exists_addEquiv_equivariantSingularComplex (e : F₁ ≃ₜ F) (θ : G₁ ≃* G)
    (he : ∀ (g : G₁) x, e (g • x) = θ g • e x) :
    ∃ ψ : ∀ n, (equivariantSingularComplex ℤ F₁ G₁).X n ≃+
        (equivariantSingularComplex ℤ F G).X n,
      (∀ n (r : MonoidAlgebra ℤ G₁) x,
        ψ n (r • x) = MonoidAlgebra.mapDomainRingEquiv ℤ θ r • ψ n x) ∧
      ∀ n x, ψ n (((equivariantSingularComplex ℤ F₁ G₁).d (n + 1) n).hom x) =
        ((equivariantSingularComplex ℤ F G).d (n + 1) n).hom (ψ (n + 1) x) := by
  choose a₁ ha₁ using fun n => exists_addEquiv_singularChainOf (F := F₁) (G := G₁) ℤ n
  choose a ha using fun n => exists_addEquiv_singularChainOf (F := F) (G := G) ℤ n
  refine ⟨fun n => (a₁ n).trans ((singularChainCongr ℤ e n).toAddEquiv.trans (a n).symm),
    fun n r x => ?_, fun n x => ?_⟩
  · refine (a n).injective ?_
    simp only [AddEquiv.trans_apply, AddEquiv.apply_symm_apply, LinearEquiv.coe_toAddEquiv]
    rw [ha₁, singularChainOf_smul, ha, singularChainOf_smul, ← ha n ((a n).symm _), AddEquiv.apply_symm_apply, ha₁]
    exact linearEquiv_asAlgebraHom (singularRepresentation ℤ F₁ G₁ n)
      (singularRepresentation ℤ F G n) θ (singularChainCongr ℤ e n)
      (fun d c => singularChainCongr_singularChainMap e e
        (smulMap G₁ d : C(F₁, F₁)) (smulMap G (θ d) : C(F, F)) (he d) n c) r (singularChainOf x)
  · refine (a n).injective ?_
    simp only [AddEquiv.trans_apply, AddEquiv.apply_symm_apply, LinearEquiv.coe_toAddEquiv]
    rw [ha₁, singularChainOf_d, ha, singularChainOf_d, ← ha (n + 1) ((a (n + 1)).symm _),
      AddEquiv.apply_symm_apply, ha₁]
    exact singularChainCongr_d ℤ e (n + 1) n _

namespace IsModelTorsion

variable {K₁ : Type u} [Field K₁] {φ₁ : MonoidAlgebra ℤ G₁ →+* K₁}
  {K : Type v} [Field K] {φ : MonoidAlgebra ℤ G →+* K}

/-- **Along an equivariant homeomorphism between universes** a torsion goes to its image under a
compatible homomorphism of fields. -/
theorem congr_universe (e : F₁ ≃ₜ F) (θ : G₁ ≃* G) (he : ∀ (g : G₁) x, e (g • x) = θ g • e x)
    (σ : K₁ →+* K) (hσ : ∀ r, σ (φ₁ r) = φ (MonoidAlgebra.mapDomainRingEquiv ℤ θ r)) {τ : K₁}
    (h : IsModelTorsion F₁ φ₁ τ) : IsModelTorsion F φ (σ τ) := by
  obtain ⟨P, N, b, g, δ, hi, hs, ⟨m, hm⟩, rfl⟩ := h
  obtain ⟨ψ, hψ, hψd⟩ := exists_addEquiv_equivariantSingularComplex e θ he
  obtain ⟨P', b', g', hi', hs', hP'⟩ :=
    ChainComplex.exists_based_model_congr _ ψ hψ hψd b hi hs
  refine ⟨P', N, b', g', δ, hi', hs', ⟨m, hm⟩, ?_⟩
  rw [map_mul, map_intCast,
    (Torsion.acyclicTorsion_extendScalars_eq_matrixComplex φ₁ P b m hm).2,
    (Torsion.acyclicTorsion_extendScalars_eq_matrixComplex φ P' b' m hm).2,
    ← Torsion.acyclicTorsion_matrixComplex_map' σ _ _ _ m hm]
  have hcongr : ∀ M M' : ∀ i, Matrix (Fin (N i)) (Fin (N (i + 1))) K, M = M' → ∀ hM hM',
      Torsion.acyclicTorsion (Torsion.matrixComplex M hM)
          (Torsion.matrixBasis M hM fun _ => Equiv.refl _) =
        Torsion.acyclicTorsion (Torsion.matrixComplex M' hM')
          (Torsion.matrixBasis M' hM' fun _ => Equiv.refl _) := by
    rintro M _ rfl hM hM'
    rfl
  refine congrArg _ (hcongr _ _ (funext fun i => Matrix.ext fun a c => ?_) _ _)
  rw [hP' i]
  exact hσ _

end IsModelTorsion

end Topology.RelCWComplex
