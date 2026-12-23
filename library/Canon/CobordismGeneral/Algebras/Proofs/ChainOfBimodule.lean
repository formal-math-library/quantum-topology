import Canon.CobordismGeneral.Algebras.Proofs.PointChain
import Canon.CobordismGeneral.Algebras.Proofs.VertexLift

/-!
# The chain of a bimodule

Every bimodule of countable dimension between the algebras of two chains without arrows is the
bimodule of a chain with one arrow and exactly these two vertices.

## Main results

* `CobordismGeneral.Algebras.exists_edgeChain`: the chain of a bimodule, up to isomorphisms of
  the algebras at the ends.
* `CobordismGeneral.Algebras.exists_edgeChain_over`: the chain of a bimodule over given vertices.
-/

open CategoryTheory Morita MulOpposite
open scoped Cardinal

noncomputable section

namespace CobordismGeneral.Algebras

variable {k : Type} [Field k]

section Bimodule

variable (A B : Type) [Ring A] [Algebra k A] [Ring B] [Algebra k B] (M : Type) [AddCommGroup M]
  [Module k M]

/-- The spaces of the model of a bimodule. -/
@[reducible]
def ofBimoduleSpace : Fin 2 → Fin 2 → Type
  | 0, 0 => A
  | 0, 1 => M
  | 1, 0 => PUnit
  | 1, 1 => B

/-- The groups of the model of a bimodule. -/
@[reducible]
def ofBimoduleGroup : ∀ i j, AddCommGroup (ofBimoduleSpace A B M i j)
  | 0, 0 => inferInstanceAs (AddCommGroup A)
  | 0, 1 => inferInstanceAs (AddCommGroup M)
  | 1, 0 => inferInstanceAs (AddCommGroup PUnit)
  | 1, 1 => inferInstanceAs (AddCommGroup B)

attribute [local instance] ofBimoduleGroup

/-- The scalars of the model of a bimodule. -/
@[reducible]
def ofBimoduleModule : ∀ i j, Module k (ofBimoduleSpace A B M i j)
  | 0, 0 => inferInstanceAs (Module k A)
  | 0, 1 => inferInstanceAs (Module k M)
  | 1, 0 => inferInstanceAs (Module k PUnit)
  | 1, 1 => inferInstanceAs (Module k B)

attribute [local instance] ofBimoduleModule

variable {A B M} (s : Bimodule k A B M)

/-- The compositions of the model of a bimodule. -/
def ofBimoduleComp : ∀ {i j l : Fin 2}, i ≤ j → j ≤ l →
    (ofBimoduleSpace A B M i j →ₗ[k] ofBimoduleSpace A B M j l →ₗ[k] ofBimoduleSpace A B M i l)
  | 0, 0, 0, _, _ => LinearMap.mul k A
  | 0, 0, 1, _, _ => s.lsmul.toLinearMap
  | 0, 1, 1, _, _ => (s.rsmul.toLinearMap ∘ₗ (opLinearEquiv k).toLinearMap).flip
  | 1, 1, 1, _, _ => LinearMap.mul k B
  | 1, 0, 0, h, _ => absurd h (by decide)
  | 1, 0, 1, h, _ => absurd h (by decide)
  | 0, 1, 0, _, h => absurd h (by decide)
  | 1, 1, 0, _, h => absurd h (by decide)

/-- The units of the model of a bimodule. -/
def ofBimoduleOne : ∀ i, ofBimoduleSpace A B M i i
  | 0 => (1 : A)
  | 1 => (1 : B)

/-- The model of a chain with one arrow given by a bimodule. -/
def ChainModel.ofBimodule : ChainModel k 1 where
  V := ofBimoduleSpace A B M
  one := ofBimoduleOne
  comp := ofBimoduleComp s
  one_comp {i j} hij x := by
    match i, j, hij, x with
    | 0, 0, _, x => exact one_mul (M := A) x
    | 0, 1, _, x => exact LinearMap.congr_fun (map_one s.lsmul) x
    | 1, 1, _, x => exact one_mul (M := B) x
  comp_one {i j} hij x := by
    match i, j, hij, x with
    | 0, 0, _, x => exact mul_one (M := A) x
    | 0, 1, _, x => exact LinearMap.congr_fun (map_one s.rsmul) x
    | 1, 1, _, x => exact mul_one (M := B) x
  assoc {i j l m} hij hjl hlm x y z := by
    match i, j, l, m, hij, hjl, hlm, x, y, z with
    | 0, 0, 0, 0, _, _, _, x, y, z => exact mul_assoc (G := A) x y z
    | 0, 0, 0, 1, _, _, _, x, y, z => exact LinearMap.congr_fun (map_mul s.lsmul x y) z
    | 0, 0, 1, 1, _, _, _, x, y, z => exact (s.lsmul_rsmul x (op z) y).symm
    | 0, 1, 1, 1, _, _, _, x, y, z =>
      exact (LinearMap.congr_fun (map_mul s.rsmul (op z) (op y)) x).symm
    | 1, 1, 1, 1, _, _, _, x, y, z => exact mul_assoc (G := B) x y z
  balanced {i j l} hij hjl := by
    match i, j, l, hij, hjl with
    | 0, 0, 0, _, _ => exact isBalanced_of_left_unit _ _ (1 : A) one_mul one_mul mul_assoc
    | 0, 0, 1, _, _ =>
      exact isBalanced_of_left_unit _ _ (1 : A) one_mul
        (LinearMap.congr_fun (map_one s.lsmul)) fun a b => LinearMap.congr_fun (map_mul s.lsmul a b)
    | 0, 1, 1, _, _ =>
      exact isBalanced_of_right_unit _ _ (1 : B) mul_one
        (LinearMap.congr_fun (map_one s.rsmul))
        fun m a b => LinearMap.congr_fun (map_mul s.rsmul (op b) (op a)) m
    | 1, 1, 1, _, _ => exact isBalanced_of_left_unit _ _ (1 : B) one_mul one_mul mul_assoc

end Bimodule

/-- Every bimodule of countable dimension between algebras of countable dimension is that of a
chain with one arrow, up to isomorphisms of the algebras at the ends. -/
theorem exists_edgeChain (A B : Alg2.{0} k) (M : A ⟶ B) (hA : Module.rank k A.carrier ≤ ℵ₀)
    (hB : Module.rank k B.carrier ≤ ℵ₀) (hM : Module.rank k (BimoduleCat.carrier M) ≤ ℵ₀) :
    ∃ (C : Chain k 1) (eA : (C.vertexAlg 0).carrier ≃ₐ[k] A.carrier)
      (eB : (C.vertexAlg 1).carrier ≃ₐ[k] B.carrier)
      (eM : C.car 0 1 (Fin.zero_le _) ≃ₗ[k] BimoduleCat.carrier M),
      (∀ a x, eM (C.comp le_rfl (Fin.zero_le _) a x) = M.str.lsmul (eA a) (eM x)) ∧
        ∀ x b, eM (C.comp (Fin.zero_le _) le_rfl x b) = M.str.rsmul (op (eB b)) (eM x) := by
  let model := ChainModel.ofBimodule M.str
  have hrank : ∀ i j : Fin 2, i ≤ j → Module.rank k (model.V i j) ≤ ℵ₀ := by
    intro i j h
    match i, j, h with
    | 0, 0, _ => exact hA
    | 0, 1, _ => exact hM
    | 1, 1, _ => exact hB
  let car : ∀ i j : Fin 2, i ≤ j → Submodule k (CountableSpace k) := fun i j h =>
    carrierOf k (model.V i j) (hrank i j h)
  let e : ∀ i j (h : i ≤ j), model.V i j ≃ₗ[k] car i j h := fun i j h =>
    carrierEquiv k (model.V i j) (hrank i j h)
  refine ⟨model.toChain car e,
    AlgEquiv.ofLinearEquiv (e 0 0 le_rfl).symm ((e 0 0 le_rfl).symm_apply_apply _) fun a b => ?_,
    AlgEquiv.ofLinearEquiv (e 1 1 le_rfl).symm ((e 1 1 le_rfl).symm_apply_apply _) fun a b => ?_,
    (e 0 1 (Fin.zero_le _)).symm, fun a x => ?_, fun x b => ?_⟩
  · exact (e 0 0 le_rfl).symm_apply_apply _
  · exact (e 1 1 le_rfl).symm_apply_apply _
  · exact (e 0 1 (Fin.zero_le _)).symm_apply_apply _
  · exact (e 0 1 (Fin.zero_le _)).symm_apply_apply _

/-- Every bimodule of countable dimension over the algebras of two chains without arrows is that
of a chain with one arrow that has exactly these two vertices. -/
theorem exists_edgeChain_over (X Y : Chain k 0) (M : X.vertexAlg 0 ⟶ Y.vertexAlg 0)
    (hM : Module.rank k (BimoduleCat.carrier M) ≤ ℵ₀) :
    ∃ C : Chain k 1,
      (Chain.restrict (vertexMap 0)).obj C = X ∧ (Chain.restrict (vertexMap 1)).obj C = Y ∧
      ∃ eM : C.car 0 1 (Fin.zero_le _) ≃ₗ[k] BimoduleCat.carrier M,
        (∀ (a : C.car 0 0 le_rfl) (a' : X.car 0 0 le_rfl) x, (a : CountableSpace k) = a' →
          eM (C.comp le_rfl (Fin.zero_le _) a x) = M.str.lsmul a' (eM x)) ∧
        ∀ (b : C.car 1 1 le_rfl) (b' : Y.car 0 0 le_rfl) x, (b : CountableSpace k) = b' →
          eM (C.comp (Fin.zero_le _) le_rfl x b) = M.str.rsmul (op b') (eM x) := by
  obtain ⟨C, eA, eB, eM, hl, hr⟩ := exists_edgeChain (X.vertexAlg 0) (Y.vertexAlg 0) M
    (rank_carrier_le _) (rank_carrier_le _) hM
  let β : ∀ i : Fin 2, (Chain.restrict (vertexMap i)).obj C ≅ ![X, Y] i :=
    Fin.cases (pointIso eA) (Fin.cases (pointIso eB) fun i => i.elim0)
  obtain ⟨D, φ, h, hφ⟩ := C.exists_lift ![X, Y] β
  have hval : ∀ (i : Fin 2) (u : C.car i i le_rfl),
      (Chain.Hom.app φ.hom le_rfl u : CountableSpace k) =
        Chain.Hom.app (β i).hom (le_refl (0 : Fin (0 + 1))) u := fun i u =>
    (congrArg (fun g => (Chain.Hom.app g (le_refl (0 : Fin (0 + 1))) u : CountableSpace k))
      (hφ i)).trans (Chain.eqToHom_app_coe _ _ _)
  refine ⟨D, h 0, h 1, (Chain.isoApp φ (Fin.zero_le 1)).symm.trans eM, fun a a' x ha => ?_,
    fun b b' x hb => ?_⟩
  · obtain ⟨u, rfl⟩ := (φ.hom.bijective 0).2 a
    obtain ⟨y, rfl⟩ := (Chain.isoApp φ (Fin.zero_le 1)).surjective x
    obtain rfl : eA u = a' := Subtype.ext ((hval 0 u).symm.trans ha)
    refine ((congrArg eM ?_).trans (hl u y)).trans
      (congrArg (fun z => M.str.lsmul (eA u) (eM z))
        ((Chain.isoApp φ (Fin.zero_le 1)).symm_apply_apply y).symm)
    rw [Chain.isoApp_apply, ← φ.hom.map_comp le_rfl (Fin.zero_le 1)]
    exact (Chain.isoApp φ (Fin.zero_le 1)).symm_apply_apply _
  · obtain ⟨u, rfl⟩ := (φ.hom.bijective 1).2 b
    obtain ⟨y, rfl⟩ := (Chain.isoApp φ (Fin.zero_le 1)).surjective x
    obtain rfl : eB u = b' := Subtype.ext ((hval 1 u).symm.trans hb)
    refine ((congrArg eM ?_).trans (hr y u)).trans
      (congrArg (fun z => M.str.rsmul (op (eB u)) (eM z))
        ((Chain.isoApp φ (Fin.zero_le 1)).symm_apply_apply y).symm)
    rw [Chain.isoApp_apply, ← φ.hom.map_comp (Fin.zero_le 1) le_rfl]
    exact (Chain.isoApp φ (Fin.zero_le 1)).symm_apply_apply _

end CobordismGeneral.Algebras
