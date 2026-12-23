import Canon.Lemmas.DerivedGeometry.ClassifyingStack.TwistQuasiIso

/-!
# Extension of scalars keeps short exact sequences

A map of complexes of comodules extends to the extensions of scalars, and a sequence of complexes
that is short exact in every degree stays so, as it splits in every degree over the field.

## Main definitions and results

* `DerivedGeometry.ComoduleComplex.extendHom f`;
* `DerivedGeometry.ComoduleComplex.extendHom_exact`.
-/

universe u

open CategoryTheory

noncomputable section

namespace DerivedGeometry.ComoduleComplex

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]
  {M N P : ComoduleComplex k H} (R : CommAlgCat.{u} k)

/-- A map of complexes, as a linear map to an extension of scalars. -/
def toExtensionComp (f : M.toDGModule ⟶ N.toDGModule) :
    M.toComod.carrier →ₗ[k] ((Σ n, N.IndexIn n) →₀ R) :=
  N.toExtension R ∘ₗ (show M.toComod.carrier →ₗ[k] N.toComod.carrier from f.toLinearMap)

/-- The extension of a map of complexes to the extensions of scalars. -/
def extendHom (f : M.toDGModule ⟶ N.toDGModule) : M.extension R ⟶ N.extension R :=
  M.extensionHom (toExtensionComp R f)
    (fun hx => N.toExtension_mem R (f.map_mem hx))
    (fun x => (congrArg (N.toExtension R) (f.map_d x)).trans (N.toExtension_diff R _))

theorem extendHom_toExtension (f : M.toDGModule ⟶ N.toDGModule) (x : M.toComod.carrier) :
    (extendHom R f).toLinearMap (M.toExtension R x) = N.toExtension R (f.toLinearMap x) :=
  M.linearCombination_toExtension (toExtensionComp R f) x

/-- Maps linear over the algebra agree when they agree on the basis of the complex. -/
theorem eq_of_adaptedBasis {ι : Type u} {F G : ((Σ n, M.IndexIn n) →₀ R) →ₗ[R] (ι →₀ R)}
    (h : ∀ i, F (M.toExtension R (M.adaptedBasis i)) = G (M.toExtension R (M.adaptedBasis i)))
    (x : (Σ n, M.IndexIn n) →₀ R) : F x = G x := by
  refine LinearMap.congr_fun (Finsupp.lhom_ext' fun i => LinearMap.ext_ring ?_) x
  have e : M.toExtension R (M.adaptedBasis i) = Finsupp.single i (1 : R) :=
    toExtension_adaptedBasis (S := R) i
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  exact (congrArg F e).symm.trans ((h i).trans (congrArg G e))

/-- The linear map over the algebra with given values on the basis keeps degrees. -/
theorem linearCombination_mem {v : (Σ n, M.IndexIn n) → N.toComod.carrier}
    (hv : ∀ i, v i ∈ N.deg i.1) {n : ℤ} {x : (Σ n, M.IndexIn n) →₀ R}
    (hx : x ∈ (M.extension R).deg n) :
    Finsupp.linearCombination R (fun i => N.toExtension R (v i)) x ∈ (N.extension R).deg n :=
  (M.model.baseChange (unitMap R)).extend_mem (N := N.extension R)
    (fun i => N.toExtension_mem R (hv i)) hx

/-- **A degreewise short exact sequence of complexes stays so after extension of scalars.** -/
theorem extendHom_exact {f : M.toDGModule ⟶ N.toDGModule} {g : N.toDGModule ⟶ P.toDGModule}
    (hf : Function.Injective f.toLinearMap) (hfg : f ≫ g = 0)
    (hg : ∀ n, ∀ z ∈ P.toDGModule.deg n, ∃ y ∈ N.toDGModule.deg n, g.toLinearMap y = z)
    (hex : ∀ n, ∀ y ∈ N.toDGModule.deg n, g.toLinearMap y = 0 →
      ∃ x ∈ M.toDGModule.deg n, f.toLinearMap x = y) :
    Function.Injective (extendHom R f).toLinearMap ∧ extendHom R f ≫ extendHom R g = 0 ∧
      (∀ n, ∀ z ∈ (P.extension R).deg n,
        ∃ y ∈ (N.extension R).deg n, (extendHom R g).toLinearMap y = z) ∧
      ∀ n, ∀ y ∈ (N.extension R).deg n, (extendHom R g).toLinearMap y = 0 →
        ∃ x ∈ (M.extension R).deg n, (extendHom R f).toLinearMap x = y := by
  let f' : M.toComod.carrier →ₗ[k] N.toComod.carrier := f.toLinearMap
  let g' : N.toComod.carrier →ₗ[k] P.toComod.carrier := g.toLinearMap
  have hf' : Function.Injective f' := hf
  have hfg' : ∀ x, g' (f' x) = 0 := fun x =>
    congrArg (fun t : M.toDGModule ⟶ P.toDGModule => t.toLinearMap x) hfg
  choose s hs hsg using fun i : Σ n, P.IndexIn n => hg i.1 _ (P.adaptedBasis_mem i)
  let S : P.toComod.carrier →ₗ[k] N.toComod.carrier := P.adaptedBasis.constr k s
  have hS : ∀ z, g' (S z) = z := fun z => LinearMap.congr_fun (P.adaptedBasis.ext fun i => by
    rw [LinearMap.comp_apply, Module.Basis.constr_basis]
    exact hsg i : g' ∘ₗ S = LinearMap.id) z
  have hSmem : ∀ {n : ℤ} {z : P.toComod.carrier}, z ∈ P.deg n → S z ∈ N.deg n := by
    intro n z hz
    have hle : P.deg n ≤ Submodule.comap S (N.deg n) := by
      have hspan : P.deg n = Submodule.span k
          (Set.range fun i => ((P.basisIn n i : P.deg n) : P.toComod.carrier)) := by
        rw [show (fun i => ((P.basisIn n i : P.deg n) : P.toComod.carrier)) =
          (P.deg n).subtype ∘ P.basisIn n from rfl, Set.range_comp, Submodule.span_image,
          (P.basisIn n).span_eq, Submodule.map_top, Submodule.range_subtype]
      rw [hspan, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have e : ((P.basisIn n i : P.deg n) : P.toComod.carrier) = P.adaptedBasis ⟨n, i⟩ :=
        (congrFun (DirectSum.IsInternal.collectedBasis_coe P.isInternal P.basisIn) ⟨n, i⟩).symm
      show S ((P.basisIn n i : P.deg n) : P.toComod.carrier) ∈ N.deg n
      rw [e, Module.Basis.constr_basis]
      exact hs ⟨n, i⟩
    exact hle hz
  choose r hr hrf using fun i : Σ n, N.IndexIn n => hex i.1
    (N.adaptedBasis i - S (g' (N.adaptedBasis i)))
    (sub_mem (N.adaptedBasis_mem i) (hSmem (g.map_mem (N.adaptedBasis_mem i))))
    ((map_sub g' _ _).trans (by rw [hS, sub_self]))
  let ρ : N.toComod.carrier →ₗ[k] M.toComod.carrier := N.adaptedBasis.constr k r
  have hρ : ∀ y, f' (ρ y) + S (g' y) = y := fun y =>
    LinearMap.congr_fun (N.adaptedBasis.ext fun i => by
      rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        Module.Basis.constr_basis, show f' (r i) = _ from hrf i]
      exact sub_add_cancel _ _ : f' ∘ₗ ρ + S ∘ₗ g' = LinearMap.id) y
  have hρf : ∀ x, ρ (f' x) = x := fun x => hf' (by
    have := hρ (f' x)
    rwa [hfg', map_zero, add_zero] at this)
  let F : ((Σ n, M.IndexIn n) →₀ R) →ₗ[R] ((Σ n, N.IndexIn n) →₀ R) :=
    (extendHom R f).toLinearMap
  let G : ((Σ n, N.IndexIn n) →₀ R) →ₗ[R] ((Σ n, P.IndexIn n) →₀ R) :=
    (extendHom R g).toLinearMap
  let S' : ((Σ n, P.IndexIn n) →₀ R) →ₗ[R] ((Σ n, N.IndexIn n) →₀ R) :=
    Finsupp.linearCombination R fun i => N.toExtension R (s i)
  let ρ' : ((Σ n, N.IndexIn n) →₀ R) →ₗ[R] ((Σ n, M.IndexIn n) →₀ R) :=
    Finsupp.linearCombination R fun i => M.toExtension R (r i)
  have hS' : ∀ z, S' (P.toExtension R z) = N.toExtension R (S z) := fun z =>
    (congrArg (fun t => Finsupp.linearCombination R t (P.toExtension R z)) (funext fun i =>
      (congrArg (N.toExtension R) (Module.Basis.constr_basis P.adaptedBasis k s i)).symm)).trans
      (P.linearCombination_toExtension (N.toExtension R ∘ₗ S) z)
  have hρ' : ∀ y, ρ' (N.toExtension R y) = M.toExtension R (ρ y) := fun y =>
    (congrArg (fun t => Finsupp.linearCombination R t (N.toExtension R y)) (funext fun i =>
      (congrArg (M.toExtension R) (Module.Basis.constr_basis N.adaptedBasis k r i)).symm)).trans
      (N.linearCombination_toExtension (M.toExtension R ∘ₗ ρ) y)
  have hF : ∀ x, F (M.toExtension R x) = N.toExtension R (f' x) := extendHom_toExtension R f
  have hG : ∀ x, G (N.toExtension R x) = P.toExtension R (g' x) := extendHom_toExtension R g
  have e₁ : ∀ z, G (S' z) = z := eq_of_adaptedBasis R (F := G ∘ₗ S') (G := LinearMap.id)
    fun i => by rw [LinearMap.comp_apply, hS', hG, hS, LinearMap.id_apply]
  have e₂ : ∀ y, F (ρ' y) + S' (G y) = y :=
    eq_of_adaptedBasis R (F := F ∘ₗ ρ' + S' ∘ₗ G) (G := LinearMap.id) fun i => by
      rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, hρ', hF, hG, hS',
        ← map_add, hρ, LinearMap.id_apply]
  have e₃ : ∀ x, ρ' (F x) = x := eq_of_adaptedBasis R (F := ρ' ∘ₗ F) (G := LinearMap.id)
    fun i => by rw [LinearMap.comp_apply, hF, hρ', hρf, LinearMap.id_apply]
  refine ⟨Function.LeftInverse.injective e₃, ?_, fun n z hz => ⟨S' z,
    linearCombination_mem R hs hz, e₁ z⟩, fun n y hy hy₀ => ⟨ρ' y,
    linearCombination_mem R hr hy, ?_⟩⟩
  · refine DGModule.hom_ext fun x => ?_
    exact eq_of_adaptedBasis R (F := G ∘ₗ F) (G := 0)
      (fun i => by rw [LinearMap.comp_apply, hF, hG, hfg', map_zero, LinearMap.zero_apply]) x
  · have := e₂ y
    rwa [show G y = 0 from hy₀, map_zero, add_zero] at this

end DerivedGeometry.ComoduleComplex
