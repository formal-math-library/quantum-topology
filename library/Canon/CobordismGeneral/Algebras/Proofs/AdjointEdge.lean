import Canon.CobordismGeneral.Algebras.Proofs.ChainOfBimodule
import Canon.CobordismGeneral.Algebras.Proofs.GluedAdjunction
import Canon.CobordismGeneral.Algebras.Proofs.PairingTransport
import Canon.CobordismGeneral.Algebras.Proofs.SeparableBimodule
import Canon.CobordismGeneral.Algebras.Proofs.SeparableStrings
import Canon.CobordismGeneral.Algebras.Proofs.Model

/-!
# Finite separable strings have adjoints

An adjoint pairing of two bimodules becomes, once chains glue, an adjoint pair of chains with one
step.  So a finite separable string has a left and a right adjoint, again finite separable.

## Main results

* `CobordismGeneral.Algebras.Chain.isAdjointPair_of_pairing`
* `CobordismGeneral.Algebras.Chain.exists_isAdjointPair_right`
* `CobordismGeneral.Algebras.Chain.exists_isAdjointPair_left`
-/

open CategoryTheory Simplicial Opposite HigherCat MulOpposite Morita

noncomputable section

namespace CobordismGeneral.Algebras

variable {k : Type} [Field k]

namespace Chain

/-- Maps that agree up to an equality of their sources agree on equal vectors. -/
theorem app_eq_of_heq {p : ℕ} {C C' D : Chain k p} (h : C = C') {f : C ⟶ D} {g : C' ⟶ D}
    (hfg : HEq f g) {i j : Fin (p + 1)} (hij : i ≤ j) (x : C.car i j hij) (y : C'.car i j hij)
    (hxy : (x : CountableSpace k) = y) : Hom.app f hij x = Hom.app g hij y := by
  subst h
  obtain rfl := eq_of_heq hfg
  exact congrArg _ (Subtype.ext hxy)

/-- A string with finite carrier between finite separable algebras is finite separable. -/
theorem isFiniteSeparable_of_edge (C : Chain k 1) {A B : Alg2.{0} k} {M : A ⟶ B}
    (eA : (C.vertexAlg 0).carrier ≃ₐ[k] A.carrier) (eB : (C.vertexAlg 1).carrier ≃ₐ[k] B.carrier)
    (eM : C.car 0 1 (Fin.zero_le _) ≃ₗ[k] M.carrier) [Module.Finite k A.carrier]
    [Module.Finite k B.carrier] [Module.Finite k M.carrier]
    (hA : Frobenius.IsSeparableAlgebra k A.carrier)
    (hB : Frobenius.IsSeparableAlgebra k B.carrier) :
    C.IsFiniteSeparable := by
  have h0 : Module.Finite k (C.car 0 0 le_rfl) := Module.Finite.equiv eA.symm.toLinearEquiv
  have h1 : Module.Finite k (C.car 1 1 le_rfl) := Module.Finite.equiv eB.symm.toLinearEquiv
  have h2 : Module.Finite k (C.car 0 1 (Fin.zero_le _)) := Module.Finite.equiv eM.symm
  refine ⟨fun {i j} hij => ?_, fun i => ?_⟩
  · match i, j, hij with
    | 0, 0, _ => exact h0
    | 0, 1, _ => exact h2
    | 1, 1, _ => exact h1
    | 1, 0, hij => exact absurd hij (by decide)
  · match i with
    | 0 => exact isSeparableAlgebra_of_algEquiv eA.symm hA
    | 1 => exact isSeparableAlgebra_of_algEquiv eB.symm hB

section Glue

variable (hglue : ∀ (a b : ℕ) (x : Chain k a) (y : Chain k b)
  (φ : (chainVertexAt k (Fin.last a)).obj x ≅ (chainVertexAt k (0 : Fin (b + 1))).obj y),
  ∃ (z : Chain k (a + b)) (e₁ : (chainHead k a b).obj z ≅ x) (e₂ : (chainTail k a b).obj z ≅ y),
    HEq ((chainVertexAt k (Fin.last a)).map e₁.hom ≫ φ.hom)
      ((chainVertexAt k (0 : Fin (b + 1))).map e₂.hom))

include hglue

/-- An adjoint pairing of bimodules that are those of two strings of one step makes the first
string left adjoint to the second, when chains glue. -/
theorem isAdjointPair_of_pairing {A B : Alg2.{0} k} {M : A ⟶ B} {N : B ⟶ A}
    (P : AdjointPairing M N) (l r : Chain k 1)
    (lA : (l.vertexAlg 0).carrier ≃ₐ[k] A.carrier) (lB : (l.vertexAlg 1).carrier ≃ₐ[k] B.carrier)
    (eM : l.car 0 1 (Fin.zero_le _) ≃ₗ[k] M.carrier)
    (hM₀ : ∀ a x, eM (l.comp le_rfl (Fin.zero_le _) a x) = M.str.lsmul (lA a) (eM x))
    (hM₁ : ∀ x b, eM (l.comp (Fin.zero_le _) le_rfl x b) = M.str.rsmul (op (lB b)) (eM x))
    (rB : (r.vertexAlg 0).carrier ≃ₐ[k] B.carrier) (rA : (r.vertexAlg 1).carrier ≃ₐ[k] A.carrier)
    (eN : r.car 0 1 (Fin.zero_le _) ≃ₗ[k] N.carrier)
    (hN₀ : ∀ b y, eN (r.comp le_rfl (Fin.zero_le _) b y) = N.str.lsmul (rB b) (eN y))
    (hN₁ : ∀ y a, eN (r.comp (Fin.zero_le _) le_rfl y a) = N.str.rsmul (op (rA a)) (eN y)) :
    AdmitsAdjoints.IsAdjointPair (levelNerves (chainFunctor k))
      (isoNervePoint (l : (chainFunctor k).obj (op ⦋1⦌)))
      (isoNervePoint (r : (chainFunctor k).obj (op ⦋1⦌))) := by
  obtain ⟨t, g₁, g₂, hg⟩ := hglue 1 1 r l
    (pointIso (C := (chainVertexAt k (Fin.last 1)).obj r)
      (D := (chainVertexAt k (0 : Fin (1 + 1))).obj l) (rA.trans lA.symm))
  have h01 : (0 : Fin 3) ≤ 1 := by decide
  have h12 : (1 : Fin 3) ≤ 2 := by decide
  have hjun : ∀ a : t.car 1 1 le_rfl,
      lA (Hom.app g₂.hom (le_refl (0 : Fin 2)) a) =
        rA (Hom.app g₁.hom (le_refl (1 : Fin 2)) a) := by
    intro a
    have h : lA.symm (rA (Hom.app g₁.hom (le_refl (1 : Fin 2)) a)) =
        Hom.app g₂.hom (le_refl (0 : Fin 2)) a :=
      app_eq_of_heq (Functor.congr_obj (chainJunction k 1 1) t) hg (le_refl (0 : Fin 1)) a a rfl
    exact (congrArg lA h.symm).trans (lA.apply_symm_apply _)
  let a₀ : (t.vertexAlg 0).carrier ≃ₐ[k] B.carrier := AlgEquiv.trans (Hom.vertexEquiv g₁.hom 0) rB
  let a₁ : (t.vertexAlg 1).carrier ≃ₐ[k] A.carrier := AlgEquiv.trans (Hom.vertexEquiv g₁.hom 1) rA
  let a₂ : (t.vertexAlg 2).carrier ≃ₐ[k] B.carrier := AlgEquiv.trans (Hom.vertexEquiv g₂.hom 1) lB
  let fN : t.car 0 1 h01 ≃ₗ[k] N.carrier := LinearEquiv.trans (isoApp g₁ (Fin.zero_le 1)) eN
  let fM : t.car 1 2 h12 ≃ₗ[k] M.carrier := LinearEquiv.trans (isoApp g₂ (Fin.zero_le 1)) eM
  obtain ⟨φ, hφ, ⟨D⟩⟩ := nonempty_pairingData P t a₀ a₁ a₂ fN fM
    (fun a n => (congrArg eN (g₁.hom.map_comp (le_refl (0 : Fin 2)) (Fin.zero_le 1) a n)).trans
      (hN₀ _ _))
    (fun n a => (congrArg eN (g₁.hom.map_comp (Fin.zero_le (1 : Fin 2)) le_rfl n a)).trans
      (hN₁ _ _))
    (fun a m => ((congrArg eM (g₂.hom.map_comp (le_refl (0 : Fin 2)) (Fin.zero_le 1) a m)).trans
      (hM₀ _ _)).trans (congrArg (fun u => M.str.lsmul u (eM _)) (hjun a)))
    (fun m b => (congrArg eM (g₂.hom.map_comp (Fin.zero_le (1 : Fin 2)) le_rfl m b)).trans
      (hM₁ _ _))
  obtain ⟨ω, f₁, f₂, hf⟩ := hglue 2 2 t t
    (pointIso (C := (chainVertexAt k (Fin.last 2)).obj t)
      (D := (chainVertexAt k (0 : Fin (2 + 1))).obj t) (a₂.trans a₀.symm))
  have q₁ : firstSteps ω = (chainHead k 2 2).obj ω := by
    refine congrArg (fun θ => (Chain.restrict θ).obj ω) (OrderHom.ext _ _ (funext fun i => ?_))
    fin_cases i <;> rfl
  have q₂ : lastSteps ω = (chainTail k 2 2).obj ω := by
    refine congrArg (fun θ => (Chain.restrict θ).obj ω) (OrderHom.ext _ _ (funext fun i => ?_))
    fin_cases i <;> rfl
  have p₀ : (chainTail k 1 1).obj t =
      (chainPull (chainFunctor k) (SimplexCategory.δ (0 : Fin 3))).obj t := by
    refine congrArg (fun θ => (Chain.restrict θ).obj t) (OrderHom.ext _ _ (funext fun i => ?_))
    fin_cases i <;> rfl
  have p₂ : (chainHead k 1 1).obj t =
      (chainPull (chainFunctor k) (SimplexCategory.δ (2 : Fin 3))).obj t := by
    refine congrArg (fun θ => (Chain.restrict θ).obj t) (OrderHom.ext _ _ (funext fun i => ?_))
    fin_cases i <;> rfl
  refine D.isAdjointPair (eqToIso q₁ ≪≫ f₁) (eqToIso q₂ ≪≫ f₂) (fun a => ?_)
    (g₂.symm ≪≫ eqToIso p₀) (g₁.symm ≪≫ eqToIso p₂)
  have key : ∀ (u : ((chainHead k 2 2).obj ω).car 2 2 le_rfl)
      (v : ((chainTail k 2 2).obj ω).car 0 0 le_rfl), (u : CountableSpace k) = v →
      a₀.symm (a₂ (Hom.app f₁.hom (le_refl (2 : Fin 3)) u)) =
        Hom.app f₂.hom (le_refl (0 : Fin 3)) v :=
    fun u v huv => app_eq_of_heq (Functor.congr_obj (chainJunction k 2 2) ω) hf
      (le_refl (0 : Fin 1)) u v huv
  refine ((key _ _ ?_).symm).trans (hφ _).symm
  exact (eqToHom_app_coe q₁ (le_refl (2 : Fin 3)) a).trans
    (eqToHom_app_coe q₂ (le_refl (0 : Fin 3)) a).symm

/-- The right adjoint of a finite separable string, when chains glue. -/
theorem exists_isAdjointPair_right (C : Chain k 1) (h : C.IsFiniteSeparable) :
    ∃ R : Chain k 1, R.IsFiniteSeparable ∧
      AdmitsAdjoints.IsAdjointPair (levelNerves (chainFunctor k))
        (isoNervePoint (C : (chainFunctor k).obj (op ⦋1⦌)))
        (isoNervePoint (R : (chainFunctor k).obj (op ⦋1⦌))) := by
  have : Module.Finite k (C.vertexAlg 0).carrier := h.1 (le_refl 0)
  have : Module.Finite k (C.vertexAlg 1).carrier := h.1 (le_refl 1)
  have : Module.Finite k (BimoduleCat.carrier (C.edgeBimodule (Fin.zero_le 1))) :=
    h.1 (Fin.zero_le 1)
  obtain ⟨N, ⟨hN, -⟩, ⟨adj⟩⟩ := (exists_adjoints_of_isSeparableAlgebra (h.2 0) (h.2 1)
    (C.edgeBimodule (Fin.zero_le 1))).2
  obtain ⟨P⟩ := nonempty_adjointPairing adj
  obtain ⟨R, rB, rA, eN, h₀, h₁⟩ := exists_edgeChain _ _ N (C.rank_vertexAlg_le 1)
    (C.rank_vertexAlg_le 0) rank_le_aleph0_of_finite
  exact ⟨R, isFiniteSeparable_of_edge R rB rA eN (h.2 1) (h.2 0),
    isAdjointPair_of_pairing hglue P C R AlgEquiv.refl AlgEquiv.refl (LinearEquiv.refl k _)
      (fun _ _ => rfl) (fun _ _ => rfl) rB rA eN h₀ h₁⟩

/-- The left adjoint of a finite separable string, when chains glue. -/
theorem exists_isAdjointPair_left (C : Chain k 1) (h : C.IsFiniteSeparable) :
    ∃ L : Chain k 1, L.IsFiniteSeparable ∧
      AdmitsAdjoints.IsAdjointPair (levelNerves (chainFunctor k))
        (isoNervePoint (L : (chainFunctor k).obj (op ⦋1⦌)))
        (isoNervePoint (C : (chainFunctor k).obj (op ⦋1⦌))) := by
  have : Module.Finite k (C.vertexAlg 0).carrier := h.1 (le_refl 0)
  have : Module.Finite k (C.vertexAlg 1).carrier := h.1 (le_refl 1)
  have : Module.Finite k (BimoduleCat.carrier (C.edgeBimodule (Fin.zero_le 1))) :=
    h.1 (Fin.zero_le 1)
  obtain ⟨N, ⟨hN, -⟩, ⟨adj⟩⟩ := (exists_adjoints_of_isSeparableAlgebra (h.2 0) (h.2 1)
    (C.edgeBimodule (Fin.zero_le 1))).1
  obtain ⟨P⟩ := nonempty_adjointPairing adj
  obtain ⟨L, lB, lA, eN, h₀, h₁⟩ := exists_edgeChain _ _ N (C.rank_vertexAlg_le 1)
    (C.rank_vertexAlg_le 0) rank_le_aleph0_of_finite
  exact ⟨L, isFiniteSeparable_of_edge L lB lA eN (h.2 1) (h.2 0),
    isAdjointPair_of_pairing hglue P L C lB lA eN h₀ h₁ AlgEquiv.refl AlgEquiv.refl
      (LinearEquiv.refl k _) (fun _ _ => rfl) (fun _ _ => rfl)⟩

end Glue

end Chain

end CobordismGeneral.Algebras
