/-
The free p-DG module on a p-complex does not see quasi-isomorphisms.
-/
import Canon.Lemmas.CategoryTheory.Localization.LeftDerivedAdjoint
import Canon.Lemmas.PDG.Morita.RegularAdjunction

/-!
# Free p-DG modules on p-complexes

For a p-DG module `V` over `A` the module `A ⊗ V` depends on the p-complex of `V` alone. Morphisms
out of it are maps of p-complexes out of `V`, so it is left orthogonal to the quasi-isomorphisms
(`Checks.PDGResolution.leftOrthogonal_free`), and `V` is a retract of it over the ground field.
-/

noncomputable section

open CategoryTheory TensorProduct

namespace Checks.PDGResolution

open PDG

universe u

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A : Alg k p δ}

/-- The free p-DG module `A ⊗ V` on the p-complex of `V`. -/
abbrev free (V : Mod A) : Mod A :=
  (Mod.regular A).tensorMod V

/-- The map `v ↦ 1 ⊗ v` of p-complexes. -/
def freeUnit (V : Mod A) : V.carrier →ₗ[k] (free V).carrier :=
  TensorProduct.mk k (Mod.regular A).carrier V.carrier AlgHom.regularOne

/-- It has degree zero. -/
theorem freeUnit_mem (V : Mod A) (i : ℤ) (v : V.carrier) (hv : v ∈ V.grading i) :
    freeUnit V v ∈ (free V).grading i := by
  have h : freeUnit V v ∈ (free V).grading (0 + i) :=
    Submodule.tmul_mem_tensorGrading AlgHom.regularOne_mem hv
  rwa [zero_add] at h

/-- It commutes with the differentials. -/
theorem freeUnit_d (V : Mod A) (v : V.carrier) :
    freeUnit V (V.d v) = (free V).d (freeUnit V v) := by
  change _ = (Mod.regular A).d AlgHom.regularOne ⊗ₜ[k] v + AlgHom.regularOne ⊗ₜ[k] V.d v
  rw [AlgHom.d_regularOne, zero_tmul, zero_add]
  rfl

/-- The morphism `a ⊗ v ↦ a • g v` for a map `g` of p-complexes. -/
def freeDesc {V M : Mod A} (g : V.carrier →ₗ[k] M.carrier)
    (hg : ∀ i, ∀ v ∈ V.grading i, g v ∈ M.grading i) (hgd : ∀ v, g (V.d v) = M.d (g v)) :
    free V ⟶ M where
  toLinearMap := AlgHom.extendMap g
  map_mem n t ht := by
    refine Submodule.tensorGrading_induction (p := fun t => AlgHom.extendMap g t ∈ M.grading n)
      (by simp) (fun i j hij a ha v hv => ?_)
      (fun s t hs ht => by rw [map_add]; exact add_mem hs ht)
      (fun c t ht => by rw [LinearMap.map_smul_of_tower]; exact Submodule.smul_mem _ c ht) ht
    rw [AlgHom.extendMap_tmul, ← hij]
    exact M.smul_mem ha (hg j v hv)
  map_d t := by
    change AlgHom.extendMap g ((TensorProduct.map (Mod.regular A).d LinearMap.id +
      TensorProduct.map LinearMap.id V.d :
        Module.End k ((Mod.regular A).carrier ⊗[k] V.carrier)) t) = M.d (AlgHom.extendMap g t)
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a v =>
      rw [LinearMap.add_apply, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul,
        LinearMap.id_apply, LinearMap.id_apply, AlgHom.extendMap_tmul, AlgHom.extendMap_tmul,
        AlgHom.extendMap_tmul, hgd]
      exact (M.leibniz _ _).symm
    | add x y hx hy => simp only [map_add, hx, hy]

/-- Linear maps out of `A ⊗ V` that agree on `1 ⊗ V` agree. -/
theorem free_ext {V M : Mod A} {f g : (free V).carrier →ₗ[A.carrier] M.carrier}
    (h : ∀ v, f (freeUnit V v) = g (freeUnit V v)) : f = g := by
  refine LinearMap.ext fun t => ?_
  induction t using TensorProduct.induction_on with
  | zero => exact (map_zero f).trans (map_zero g).symm
  | tmul a v =>
    have ha : a ⊗ₜ[k] v = (show A.carrier from a) • freeUnit V v := by
      change _ = ((show A.carrier from a) • AlgHom.regularOne) ⊗ₜ[k] v
      rw [AlgHom.smul_regularOne]
    rw [ha, map_smul, map_smul, h]
  | add x y hx hy =>
    exact (map_add f x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add g x y).symm)

/-- The morphism `a ⊗ v ↦ a • g v` extends `g`. -/
theorem freeDesc_unit {V M : Mod A} (g : V.carrier →ₗ[k] M.carrier) (hg) (hgd) (v : V.carrier) :
    (freeDesc g hg hgd : free V ⟶ M).toLinearMap (freeUnit V v) = g v :=
  one_smul A.carrier (g v)

/-- The morphism `a ⊗ m ↦ a • m`. -/
def freeCounit (M : Mod A) : free M ⟶ M :=
  freeDesc LinearMap.id (fun _ _ h => h) fun _ => rfl

/-- It is split by `m ↦ 1 ⊗ m`. -/
theorem freeCounit_unit (M : Mod A) (m : M.carrier) :
    (freeCounit M).toLinearMap (freeUnit M m) = m :=
  one_smul A.carrier m

/-- A morphism out of `A ⊗ V` that is null-homotopic over the ground field on `V` is
null-homotopic. -/
theorem isNullHomotopic_of_unit {V M : Mod A} (c : free V ⟶ M)
    (h : IsNullHomotopic k (M := V) (N := M) fun v => c.toLinearMap (freeUnit V v)) :
    IsNullHomotopic A.carrier (M := free V) (N := M) fun t => c.toLinearMap t := by
  let g : V.carrier →ₗ[k] M.carrier := (Mod.Hom.base c).comp (freeUnit V)
  refine (((Mod.regular A).isNullHomotopic_lTensor g h).comp_left (freeCounit M).toLinearMap
    (freeCounit M).map_mem (freeCounit M).map_d).congr fun t => ?_
  have hc : c.toLinearMap = (freeCounit M).toLinearMap.comp
      (AlgebraTensorModule.map (LinearMap.id : (Mod.regular A).carrier →ₗ[A.carrier] _) g) :=
    free_ext fun v => (freeCounit_unit M (g v)).symm
  exact LinearMap.congr_fun hc.symm t

/-- **The free p-DG module on a p-complex is left orthogonal to the quasi-isomorphisms.** -/
theorem leftOrthogonal_free (V : Mod A) :
    (quasiIso A).LeftOrthogonal ((toHomotopy A).obj (free V)) := by
  rintro M N _ ⟨f, ⟨g, hg, hgd, hgf, hfg⟩, rfl⟩
  refine ⟨fun a b h => ?_, fun b => ?_⟩
  · obtain ⟨a, rfl⟩ := (toHomotopy A).map_surjective (Y := M.as) a
    obtain ⟨b, rfl⟩ := (toHomotopy A).map_surjective (Y := M.as) b
    have h' : (toHomotopy A).map (a ≫ f) = (toHomotopy A).map (b ≫ f) :=
      ((toHomotopy A).map_comp _ _).trans (h.trans ((toHomotopy A).map_comp _ _).symm)
    have h₁ := (((functor_map_eq_iff _ _).1 h').base.comp_right (freeUnit V) (freeUnit_mem V)
      (freeUnit_d V)).comp_left g hg hgd
    have h₂ := hgf.comp_right ((Mod.Hom.base (a - b)).comp (freeUnit V))
      (fun i v hv => (a - b).map_mem i _ (freeUnit_mem V i v hv))
      fun v => (congrArg (a - b).toLinearMap (freeUnit_d V v)).trans ((a - b).map_d _)
    refine (functor_map_eq_iff a b).2 ((isNullHomotopic_of_unit (a - b)
      ((h₁.sub h₂).congr fun v => ?_)).congr fun t => by simp)
    simp
  · obtain ⟨b, rfl⟩ := (toHomotopy A).map_surjective (Y := N.as) b
    have hb := freeUnit_d V
    let a : free V ⟶ M.as := freeDesc (g.comp ((Mod.Hom.base b).comp (freeUnit V)))
      (fun i v hv => hg i _ (b.map_mem i _ (freeUnit_mem V i v hv)))
      fun v => by simp [hb, b.map_d, hgd]
    refine ⟨(toHomotopy A).map a, ((toHomotopy A).map_comp _ _).symm.trans
      ((functor_map_eq_iff (a ≫ f) b).2 ((isNullHomotopic_of_unit (a ≫ f - b)
        ((hfg.comp_right ((Mod.Hom.base b).comp (freeUnit V))
          (fun i v hv => b.map_mem i _ (freeUnit_mem V i v hv))
          fun v => by simp [hb, b.map_d]).congr fun v => ?_)).congr fun t => by simp))⟩
    have ha : a.toLinearMap (freeUnit V v) = g (b.toLinearMap (freeUnit V v)) :=
      freeDesc_unit _ _ _ v
    simp [ha]

end Checks.PDGResolution
