/-
Contravariant dg functors freely presented modulo units.
-/
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.Normalisation
import Canon.Lemmas.ChainFactorization.DerivedExtension.Coend

/-!
# Tensoring a freely presented contravariant functor

A presentation of a contravariant dg functor `P` lists generators `gen i ∈ P (target i)` of which
every element is a combination `gen i ∘ φ`, uniquely up to morphisms `φ` through the units at
`target i`, which kill `gen i`; each unit is split by a merge.  Then `P ⊗_A N` is the sum of the
`N (target i)` modulo units, for every module `N`.

This is the form in which Costello's bimodule of annuli is free: the generators are the annuli,
weighted by their numbers of marked points, and the units the discs with one marked point at a
marked point other than the first.

* `ChainFactorization.AnnulusFreeness.FreePresentation`: the presentation.
* `ChainFactorization.AnnulusFreeness.FreePresentation.coendEquiv`: the tensor product.
-/

universe w u v

noncomputable section

namespace ChainFactorization.AnnulusFreeness

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory DerivedExtension
open scoped DirectSum Classical

variable {R : Type w} [CommRing R] {A : Type u} [Category.{v} A] [Preadditive A] [Linear R A]
  [ChainDGCategory R A]

/-- A presentation of `P` by weighted generators, free modulo split units. -/
structure FreePresentation (P : ContravariantFunctor.{w, u, v, u} R A) where
  /-- The indices of the generators. -/
  Index : Type u
  /-- The object over which a generator lives. -/
  target : Index → A
  /-- The weight, lowered by the differential. -/
  weight : Index → ℕ
  /-- The degree. -/
  degree : Index → ℤ
  /-- The generator. -/
  gen : ∀ i, P.obj (target i)
  /-- It has its degree. -/
  gen_mem : ∀ i, gen i ∈ P.deg (target i) (degree i)
  /-- The number of units. -/
  numUnits : Index → ℕ
  /-- The object from which a unit starts. -/
  source : ∀ i, Fin (numUnits i) → A
  /-- The units. -/
  unit : ∀ i j, source i j ⟶ target i
  /-- Their splittings. -/
  merge : ∀ i j, target i ⟶ source i j
  /-- Units are closed of degree zero. -/
  unit_mem : ∀ i j, closedDegZero A (unit i j)
  /-- Merges are closed of degree zero. -/
  merge_mem : ∀ i j, closedDegZero A (merge i j)
  /-- The splitting law. -/
  unit_merge : ∀ i j, unit i j ≫ merge i j = 𝟙 _
  /-- The idempotent of an earlier unit absorbs that of a later one. -/
  exchange : ∀ i, ∀ {j m : Fin (numUnits i)}, j < m →
    (merge i j ≫ unit i j) ≫ (merge i m ≫ unit i m) ≫ (merge i j ≫ unit i j) =
      (merge i j ≫ unit i j) ≫ (merge i m ≫ unit i m)
  /-- Units kill the generators. -/
  act_unit : ∀ i j, P.act (unit i j) (gen i) = 0
  /-- The generators generate. -/
  span_gen : ∀ a, (⊤ : Submodule R (P.obj a)) ≤
    ⨆ i, LinearMap.range ((P.act (a := a) (a' := target i)).flip (gen i))
  /-- Relations between generators come from units. -/
  relations : ∀ (a : A) (z : ⨁ i, a ⟶ target i),
    DirectSum.toModule R Index (P.obj a) (fun i => (P.act (a := a) (a' := target i)).flip (gen i))
        z = 0 →
      ∀ i, z i ∈ ⨆ j, LinearMap.range (Linear.rightComp R a (unit i j))
  /-- The differential of a generator has lower weight. -/
  d_gen : ∀ i, P.d (target i) (gen i) ∈ ⨆ (k : Index) (_ : weight k < weight i),
    LinearMap.range ((P.act (a := target i) (a' := target k)).flip (gen k))

namespace FreePresentation

variable {P : ContravariantFunctor.{w, u, v, u} R A} (F : FreePresentation P)

/-- The element `∑ gen i ∘ φ i`. -/
def eval (a : A) : (⨁ i, a ⟶ F.target i) →ₗ[R] P.obj a :=
  DirectSum.toModule R F.Index _ fun i => (P.act (a := a) (a' := F.target i)).flip (F.gen i)

theorem eval_lof (a : A) (i : F.Index) (φ : a ⟶ F.target i) :
    F.eval a (DirectSum.lof R F.Index (fun i => a ⟶ F.target i) i φ) = P.act φ (F.gen i) := by
  classical
  simp [eval]

theorem eval_surjective (a : A) : Function.Surjective (F.eval a) := by
  classical
  refine LinearMap.range_eq_top.1 (top_le_iff.1 ((F.span_gen a).trans (iSup_le fun i => ?_)))
  rintro _ ⟨φ, rfl⟩
  exact ⟨_, F.eval_lof a i φ⟩

variable [DGSymmetricMonoidalCategory R A] (N : LeftModule.{w, v, u, u} R A)

/-- The idempotent of a unit on the values of `N`. -/
def unitEnd (i : F.Index) (j : Fin (F.numUnits i)) : Module.End R (N.obj (F.target i)) :=
  N.act (F.merge i j ≫ F.unit i j)

/-- The part of the value coming from units. -/
abbrev unitImages (i : F.Index) : Submodule R (N.obj (F.target i)) :=
  degeneracies (F.unitEnd N i) (List.finRange (F.numUnits i))

theorem unitEnd_idem (i : F.Index) (j : Fin (F.numUnits i)) :
    F.unitEnd N i j * F.unitEnd N i j = F.unitEnd N i j := by
  ext x
  simp only [unitEnd, Module.End.mul_apply, ← N.act_comp, Category.assoc]
  rw [← Category.assoc (F.unit i j), F.unit_merge, Category.id_comp]

theorem unitEnd_pairwise (i : F.Index) : (List.finRange (F.numUnits i)).Pairwise fun j m =>
    F.unitEnd N i j * F.unitEnd N i m * F.unitEnd N i j = F.unitEnd N i m * F.unitEnd N i j := by
  refine (List.pairwise_lt_finRange _).imp fun {j m} h => ?_
  ext x
  simp only [unitEnd, Module.End.mul_apply, ← N.act_comp]
  rw [show ∀ (a b : F.target i ⟶ F.target i), (a ≫ b) ≫ a = a ≫ b ≫ a from
    fun a b => Category.assoc a b a, F.exchange i h]

/-- The idempotents of the units are chain maps. -/
theorem d_comp_unitEnd (i : F.Index) (j : Fin (F.numUnits i)) :
    N.d _ ∘ₗ F.unitEnd N i j = F.unitEnd N i j ∘ₗ N.d _ := by
  ext x
  have hc : ∀ {a b : A} {φ : a ⟶ b}, closedDegZero A φ → ∀ y,
      N.d b (N.act φ y) = N.act φ (N.d a y) := fun hφ y => by
    rw [N.d_act y hφ.1, hφ.2, map_zero, LinearMap.zero_apply, zero_add, Int.negOnePow_zero,
      one_smul]
  simp only [unitEnd, LinearMap.comp_apply, N.act_comp, hc (F.merge_mem i j),
    hc (F.unit_mem i j)]

theorem act_unit_mem (i : F.Index) (j : Fin (F.numUnits i)) (y : N.obj (F.source i j)) :
    N.act (F.unit i j) y ∈ F.unitImages N i := by
  refine le_iSup₂ (f := fun m _ => LinearMap.range (F.unitEnd N i m)) j (List.mem_finRange j)
    ⟨N.act (F.unit i j) y, ?_⟩
  rw [unitEnd, ← N.act_comp, ← Category.assoc, F.unit_merge, Category.id_comp]

/-- The value at a generator modulo units. -/
def Piece (i : F.Index) : ModuleCat.{u} R :=
  ModuleCat.of R (N.obj (F.target i) ⧸ F.unitImages N i)

/-- The class of a value at a generator. -/
def pieceMk (i : F.Index) : N.obj (F.target i) →ₗ[R] F.Piece N i :=
  (F.unitImages N i).mkQ

/-- `gen i ⊗ y ↦ y`, on the combinations of generators. -/
def pairAux (a : A) : (⨁ i, a ⟶ F.target i) →ₗ[R] N.obj a →ₗ[R] ⨁ i, F.Piece N i :=
  DirectSum.toModule R F.Index _ fun i =>
    N.act.compr₂ (DirectSum.lof R F.Index (fun i => F.Piece N i) i ∘ₗ F.pieceMk N i)

theorem ker_eval_le (a : A) : LinearMap.ker (F.eval a) ≤ LinearMap.ker (F.pairAux N a) := by
  classical
  intro z hz
  rw [LinearMap.mem_ker] at hz ⊢
  rw [← DirectSum.sum_support_of z, map_sum]
  refine Finset.sum_eq_zero fun i _ => LinearMap.ext fun y => ?_
  rw [← DirectSum.lof_eq_of R, pairAux, DirectSum.toModule_lof]
  have hi : z i ∈ (F.unitImages N i).comap ((N.act (a := a) (a' := F.target i)).flip y) := by
    refine (iSup_le fun j => ?_ : (⨆ j, LinearMap.range (Linear.rightComp R a (F.unit i j))) ≤
      (F.unitImages N i).comap ((N.act (a := a) (a' := F.target i)).flip y)) (F.relations a z ?_ i)
    · rintro _ ⟨ψ, rfl⟩
      simpa [N.act_comp] using F.act_unit_mem N i j (N.act ψ y)
    · rw [← hz, eval]
  have hi' : F.pieceMk N i (N.act (z i) y) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 hi
  simp only [LinearMap.compr₂_apply, LinearMap.comp_apply, LinearMap.zero_apply]
  rw [hi', map_zero]

/-- Combinations of generators modulo relations are the elements of `P`. -/
def evalEquiv (a : A) : ((⨁ i, a ⟶ F.target i) ⧸ LinearMap.ker (F.eval a)) ≃ₗ[R] P.obj a :=
  (F.eval a).quotKerEquivOfSurjective (F.eval_surjective a)

/-- `pairAux` on combinations modulo relations. -/
def pairingQuot (a : A) :
    ((⨁ i, a ⟶ F.target i) ⧸ LinearMap.ker (F.eval a)) →ₗ[R] N.obj a →ₗ[R] ⨁ i, F.Piece N i :=
  (LinearMap.ker (F.eval a)).liftQ (F.pairAux N a) (F.ker_eval_le N a)

/-- `gen i ∘ φ ⊗ y ↦ φ y`. -/
def pairing (a : A) : P.obj a →ₗ[R] N.obj a →ₗ[R] ⨁ i, F.Piece N i :=
  F.pairingQuot N a ∘ₗ (F.evalEquiv a).symm.toLinearMap

theorem pairing_eval (a : A) (z : ⨁ i, a ⟶ F.target i) :
    F.pairing N a (F.eval a z) = F.pairAux N a z := by
  have : F.evalEquiv a (Submodule.Quotient.mk z) = F.eval a z :=
    LinearMap.quotKerEquivOfSurjective_apply_mk (F.eval a) (F.eval_surjective a) z
  rw [pairing, LinearMap.comp_apply, LinearEquiv.coe_coe, ← this,
    LinearEquiv.symm_apply_apply, pairingQuot, Submodule.liftQ_apply]

theorem pairing_act {a : A} (i : F.Index) (φ : a ⟶ F.target i)
    (y : N.obj a) :
    F.pairing N a (P.act φ (F.gen i)) y =
      DirectSum.lof R F.Index (fun i => F.Piece N i) i (F.pieceMk N i (N.act φ y)) := by
  rw [← F.eval_lof a i φ, pairing_eval, pairAux]
  simp [DirectSum.toModule_lof]

theorem pairing_balanced {a b : A} (ψ : a ⟶ b) (x : P.obj b) (y : N.obj a) :
    F.pairing N a (P.act ψ x) y = F.pairing N b x (N.act ψ y) := by
  classical
  obtain ⟨z, rfl⟩ := F.eval_surjective b x
  induction z using DirectSum.induction_on with
  | zero => simp
  | of i φ => rw [← DirectSum.lof_eq_of R, eval_lof, ← P.act_comp, pairing_act, pairing_act,
      N.act_comp]
  | add z z' hz hz' => simp only [map_add, LinearMap.add_apply, hz, hz']

/-- The map to the sum over the generators. -/
def toSum : coendModule P N →ₗ[R] ⨁ i, F.Piece N i :=
  coendDesc (F.pairing N) (F.pairing_balanced N)

theorem unitImages_le_ker (i : F.Index) :
    F.unitImages N i ≤ LinearMap.ker (coendClass P N (F.target i) (F.gen i)) := by
  refine iSup₂_le fun j _ => ?_
  rintro _ ⟨y, rfl⟩
  rw [LinearMap.mem_ker, unitEnd, N.act_comp, ← coendClass_act, F.act_unit, map_zero,
    LinearMap.zero_apply]

/-- The map from the sum over the generators. -/
def ofSum : (⨁ i, F.Piece N i) →ₗ[R] coendModule P N :=
  DirectSum.toModule R F.Index _ fun i =>
    ((F.unitImages N i).liftQ _ (F.unitImages_le_ker N i) :
      (F.Piece N i : Type _) →ₗ[R] coendModule P N)

theorem ofSum_lof (i : F.Index) (y : N.obj (F.target i)) :
    F.ofSum N (DirectSum.lof R F.Index (fun i => F.Piece N i) i (F.pieceMk N i y)) =
      coendClass P N (F.target i) (F.gen i) y := by
  exact (DirectSum.toModule_lof R i _).trans (Submodule.liftQ_apply _ _ _)

theorem toSum_coendClass (i : F.Index) (y : N.obj (F.target i)) :
    F.toSum N (coendClass P N (F.target i) (F.gen i) y) =
      DirectSum.lof R F.Index (fun i => F.Piece N i) i (F.pieceMk N i y) := by
  rw [toSum, coendDesc_coendClass _ (F.pairing_balanced N)]
  conv_lhs => rw [← P.act_id (F.gen i)]
  rw [pairing_act, N.act_id]

/-- **The tensor product with a freely presented functor**: the sum of the values at the targets
of the generators modulo units. -/
def coendEquiv : coendModule P N ≃ₗ[R] ⨁ i, F.Piece N i :=
  LinearEquiv.ofLinearMap (F.toSum N) (F.ofSum N) (by
    classical
    refine DirectSum.linearMap_ext R fun i => LinearMap.ext fun y => ?_
    obtain ⟨y, rfl⟩ : ∃ x, F.pieceMk N i x = y := Submodule.mkQ_surjective _ y
    simp [ofSum_lof, toSum_coendClass]) (by
    classical
    refine coend_hom_ext fun a p x hx y => ?_
    clear hx
    obtain ⟨z, rfl⟩ := F.eval_surjective a x
    induction z using DirectSum.induction_on with
    | zero => simp
    | of i φ =>
      rw [← DirectSum.lof_eq_of R, eval_lof, coendClass_act]
      simp [toSum_coendClass, ofSum_lof]
    | add z z' hz hz' => simp only [map_add, LinearMap.add_apply, hz, hz'])

end FreePresentation

end ChainFactorization.AnnulusFreeness
