/-
Transitivity of the extension of scalars along homomorphisms of rings that need not be commutative.
-/
import Canon.Lemmas.Algebra.ExtendScalars
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Extension of scalars in two steps

For ring homomorphisms `ψ : S → Λ` and `ι : Λ → F` between rings, none of which need be
commutative, and a left `S`-module `M`, extending the scalars of `M` first to `Λ` and then to `F`
is the same as extending them to `F` along `ι ∘ ψ`.

* `ExtendScalars.compEquiv`: the `F`-linear equivalence `F ⊗_ι (Λ ⊗_ψ M) ≃ F ⊗_{ι ∘ ψ} M`, with
  `1 ⊗ (1 ⊗ m) ↦ 1 ⊗ m` (`ExtendScalars.compEquiv_mk_mk`); it is natural in `M`
  (`ExtendScalars.compEquiv_map`).
* `ExtendScalars.compEquiv_d`, `ExtendScalars.acyclic_complex_comp_iff`: for a complex `C` of
  `S`-modules these equivalences form an isomorphism of the complexes `F ⊗_ι (Λ ⊗_ψ C)` and
  `F ⊗_{ι ∘ ψ} C`, so the two are acyclic together.
-/

open CategoryTheory

universe u v w

namespace ExtendScalars

variable {S : Type w} [Ring S] {Λ : Type u} [Ring Λ] {F : Type u} [Ring F]
  (ψ : S →+* Λ) (ι : Λ →+* F)

section Module

variable (M : Type v) [AddCommGroup M] [Module S M]

/-- The additive map `Λ ⊗_ψ M → F ⊗_{ι ∘ ψ} M` with `a ⊗ m ↦ ι(a) ⊗ m`. -/
private noncomputable def compAux : ExtendScalars ψ M →+ ExtendScalars (ι.comp ψ) M :=
  letI : Module Λ (ExtendScalars (ι.comp ψ) M) := Module.compHom _ ι
  (lift ψ (mk (ι.comp ψ)) fun s m => mk_smul (ι.comp ψ) s m).toAddMonoidHom

private theorem compAux_mk (m : M) : compAux ψ ι M (mk ψ m) = mk (ι.comp ψ) m := by
  let _ : Module Λ (ExtendScalars (ι.comp ψ) M) := Module.compHom _ ι
  exact lift_mk ψ (mk (ι.comp ψ)) (fun s m => mk_smul (ι.comp ψ) s m) m

private theorem compAux_smul (s : Λ) (x : ExtendScalars ψ M) :
    compAux ψ ι M (s • x) = ι s • compAux ψ ι M x := by
  let _ : Module Λ (ExtendScalars (ι.comp ψ) M) := Module.compHom _ ι
  exact (lift ψ (mk (ι.comp ψ)) fun s m => mk_smul (ι.comp ψ) s m).map_smul s x

/-- The `F`-linear map `F ⊗_ι (Λ ⊗_ψ M) → F ⊗_{ι ∘ ψ} M` with `1 ⊗ (1 ⊗ m) ↦ 1 ⊗ m`. -/
private noncomputable def compHom :
    ExtendScalars ι (ExtendScalars ψ M) →ₗ[F] ExtendScalars (ι.comp ψ) M :=
  lift ι (compAux ψ ι M) (compAux_smul ψ ι M)

private theorem compHom_mk_mk (m : M) :
    compHom ψ ι M (mk ι (mk ψ m)) = mk (ι.comp ψ) m := by
  unfold compHom
  rw [lift_mk, compAux_mk]

/-- The `F`-linear map `F ⊗_{ι ∘ ψ} M → F ⊗_ι (Λ ⊗_ψ M)` with `1 ⊗ m ↦ 1 ⊗ (1 ⊗ m)`. -/
private noncomputable def compInv :
    ExtendScalars (ι.comp ψ) M →ₗ[F] ExtendScalars ι (ExtendScalars ψ M) :=
  lift (ι.comp ψ) ((mk ι).comp (mk ψ)) fun s m => by
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, mk_smul, mk_smul]
    rfl

private theorem compInv_mk (m : M) : compInv ψ ι M (mk (ι.comp ψ) m) = mk ι (mk ψ m) := by
  unfold compInv
  rw [lift_mk]
  rfl

/-- **Transitivity of extension of scalars.**  For ring homomorphisms `ψ : S → Λ` and
`ι : Λ → F` of rings, `F ⊗_ι (Λ ⊗_ψ M)` is `F ⊗_{ι ∘ ψ} M`, with
`1 ⊗ (1 ⊗ m) ↦ 1 ⊗ m`. -/
noncomputable def compEquiv :
    ExtendScalars ι (ExtendScalars ψ M) ≃ₗ[F] ExtendScalars (ι.comp ψ) M :=
  LinearEquiv.ofLinearMap (compHom ψ ι M) (compInv ψ ι M)
    (hom_ext _ fun m => by
      rw [LinearMap.comp_apply, compInv_mk, compHom_mk_mk, LinearMap.id_apply])
    (hom_ext _ fun x => by
      rw [LinearMap.comp_apply, LinearMap.id_apply]
      induction x using induction_on ψ with
      | h0 => rw [map_zero, map_zero, map_zero]
      | hmk a m =>
        rw [mk_smul ι, map_smul, compHom_mk_mk, map_smul, compInv_mk]
      | hadd x y hx hy =>
        rw [_root_.map_add, _root_.map_add, _root_.map_add, hx, hy])

/-- The equivalence `F ⊗_ι (Λ ⊗_ψ M) ≃ F ⊗_{ι ∘ ψ} M` sends `1 ⊗ (1 ⊗ m)` to `1 ⊗ m`. -/
@[simp] theorem compEquiv_mk_mk (m : M) :
    compEquiv ψ ι M (mk ι (mk ψ m)) = mk (ι.comp ψ) m :=
  compHom_mk_mk ψ ι M m

variable {M} {M' : Type v} [AddCommGroup M'] [Module S M']

/-- The equivalences `F ⊗_ι (Λ ⊗_ψ M) ≃ F ⊗_{ι ∘ ψ} M` are natural in `M`. -/
theorem compEquiv_map (f : M →ₗ[S] M') (x : ExtendScalars ι (ExtendScalars ψ M)) :
    compEquiv ψ ι M' (map ι (map ψ f) x) = map (ι.comp ψ) f (compEquiv ψ ι M x) := by
  have key : (compEquiv ψ ι M').toLinearMap ∘ₗ map ι (map ψ f) =
      map (ι.comp ψ) f ∘ₗ (compEquiv ψ ι M).toLinearMap := by
    refine hom_ext ι fun y => ?_
    induction y using induction_on ψ with
    | h0 => rw [_root_.map_zero, _root_.map_zero, _root_.map_zero]
    | hmk a m =>
      rw [mk_smul ι, _root_.map_smul, _root_.map_smul]
      refine congrArg (fun z => ι a • z) ?_
      change compEquiv ψ ι M' (map ι (map ψ f) (mk ι (mk ψ m))) =
        map (ι.comp ψ) f (compEquiv ψ ι M (mk ι (mk ψ m)))
      rw [map_mk, map_mk, compEquiv_mk_mk, compEquiv_mk_mk, map_mk]
    | hadd x y hx hy => rw [_root_.map_add, _root_.map_add, _root_.map_add, hx, hy]
  exact LinearMap.congr_fun key x

end Module

section Complex

variable (C : ChainComplex (ModuleCat.{v} S) ℕ)

/-- The equivalences `F ⊗_ι (Λ ⊗_ψ C_i) ≃ F ⊗_{ι ∘ ψ} C_i` commute with the differentials of
the complexes `F ⊗_ι (Λ ⊗_ψ C)` and `F ⊗_{ι ∘ ψ} C`. -/
theorem compEquiv_d (i j : ℕ) (x : (complex ι (complex ψ C)).X i) :
    compEquiv ψ ι (C.X j) (((complex ι (complex ψ C)).d i j).hom x) =
      ((complex (ι.comp ψ) C).d i j).hom (compEquiv ψ ι (C.X i) x) :=
  compEquiv_map ψ ι (C.d i j).hom x

/-- The complexes `F ⊗_ι (Λ ⊗_ψ C)` and `F ⊗_{ι ∘ ψ} C` are isomorphic, so they are acyclic
together. -/
theorem acyclic_complex_comp_iff :
    (complex ι (complex ψ C)).Acyclic ↔ (complex (ι.comp ψ) C).Acyclic := by
  have φ : complex ι (complex ψ C) ≅ complex (ι.comp ψ) C :=
    HomologicalComplex.Hom.isoOfComponents (fun i => (compEquiv ψ ι (C.X i)).toModuleIso) (by
      intro i j _
      ext x
      exact (compEquiv_d ψ ι C i j x).symm)
  exact ⟨fun h i => (h i).of_iso φ, fun h i => (h i).of_iso φ.symm⟩

end Complex

end ExtendScalars
