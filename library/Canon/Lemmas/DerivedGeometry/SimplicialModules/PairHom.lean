import Canon.Lemmas.Algebra.SimplicialModules.TensorHom
import Canon.Lemmas.DerivedGeometry.SimplicialModules.LevelSemifree
import Canon.Lemmas.DerivedGeometry.SimplicialModules.LiftBasisSmall
import Canon.Lemmas.DerivedGeometry.SimplicialModules.PositionFibres
import Canon.Lemmas.DerivedGeometry.SimplicialModules.Vertical
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The pairing of a map of tuples at a position with two preimages

A map of tuples that sends exactly two positions to a position pairs the simplicial modules at
the two positions into the one at their image, bilinearly over the rings.  For a lift at every
level whose map of rings is bijective the pairing makes the target the tensor product.

## Main definitions and results

* `DerivedGeometry.SimplicialModuleTuple.pairValue`, natural by `pairValue_naturality`.
* `DerivedGeometry.SimplicialModuleTuple.pairHom`, `pairHomRestrict`: the maps of tensor products.
* `DerivedGeometry.SimplicialModuleTuple.pairHom_bijective`, `pairHomRestrict_bijective`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory InfinityCat DerivedGeometry.Koszul
  SimplicialDifferential TensorProduct

namespace DerivedGeometry

/-- Two maps with single preimages followed by a map with two preimages. -/
theorem fibre_comp_eq_pair {m m' l : FinPtd.{u}} {f : m ⟶ m'} {g : m' ⟶ l} {a₁ a₂ : Fin m.card}
    {i₁ i₂ : Fin m'.card} {j : Fin l.card} (h₁ : fibre f i₁ = {a₁}) (h₂ : fibre f i₂ = {a₂})
    (hg : fibre g j = {i₁, i₂}) : fibre (f ≫ g : m ⟶ l) j = {a₁, a₂} := by
  ext c
  rw [mem_fibre, Finset.mem_insert, Finset.mem_singleton, ← Finset.mem_singleton (b := c),
    ← h₁, ← Finset.mem_singleton (b := c) (a := a₂), ← h₂, mem_fibre, mem_fibre]
  change (f c).bind g = some j ↔ _
  rw [Option.bind_eq_some_iff]
  refine ⟨fun ⟨i, hi, hij⟩ => ?_, ?_⟩
  · have := mem_fibre.2 hij
    rw [hg, Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl
    exacts [Or.inl hi, Or.inr hi]
  · rintro (h | h)
    exacts [⟨i₁, h, mem_fibre.1 (hg.symm ▸ Finset.mem_insert_self _ _)⟩,
      ⟨i₂, h, mem_fibre.1 (hg.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩]

/-- A map with two preimages followed by a map with one preimage. -/
theorem fibre_comp_eq_pair' {m m' l : FinPtd.{u}} {f : m ⟶ m'} {g : m' ⟶ l} {a₁ a₂ : Fin m.card}
    {i : Fin m'.card} {j : Fin l.card} (h : fibre f i = {a₁, a₂}) (hg : fibre g j = {i}) :
    fibre (f ≫ g : m ⟶ l) j = {a₁, a₂} := by
  ext c
  rw [mem_fibre, ← h, mem_fibre]
  change (f c).bind g = some j ↔ _
  rw [Option.bind_eq_some_iff]
  refine ⟨fun ⟨i', hi, hij⟩ => ?_, fun hc => ⟨i, hc, mem_fibre.1 (hg.symm ▸
    Finset.mem_singleton_self i)⟩⟩
  obtain rfl : i' = i := Finset.mem_singleton.1 (hg ▸ mem_fibre.2 hij)
  exact hi

namespace SimplicialModuleTuple

variable {k : Type u} [CommRing k] {W X X' : SimplicialModuleTuple k} (φ : X ⟶ X')
  {j : Fin (X'.obj.obj (op ⦋0⦌)).index.card} {a₁ a₂ : Fin (X.obj.obj (op ⦋0⦌)).index.card}
  (h : fibre (φ.hom.app (op ⦋0⦌)).indexHom j = {a₁, a₂}) (hlt : a₁ < a₂)

/-- The biadditive map of a map of tuples at two positions and a level. -/
noncomputable def pairValue (n : SimplexCategoryᵒᵖ) :
    ((X.obj.obj n).obj (X.positionAt a₁ n)).carrier →+
      ((X.obj.obj n).obj (X.positionAt a₂ n)).carrier →+
        ((X'.obj.obj n).obj (X'.positionAt j n)).carrier :=
  ((φ.hom.app n).maps (X'.positionAt j n)).extend₂
    ((fibre_app_eq_pair φ j n h).symm ▸ Finset.mem_insert_self _ _)
    ((fibre_app_eq_pair φ j n h).symm ▸
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    ((positionAt_lt_iff n).2 hlt).ne

theorem pairValue_naturality {n l : SimplexCategoryᵒᵖ} (f : n ⟶ l)
    (u : ((X.obj.obj n).obj (X.positionAt a₁ n)).carrier)
    (v : ((X.obj.obj n).obj (X.positionAt a₂ n)).carrier) :
    pairValue φ h hlt l (X.levelMap a₁ f u) (X.levelMap a₂ f v) =
      X'.levelMap j f (pairValue φ h hlt n u v) := by
  have key : ∀ (g g' : X.obj.obj n ⟶ X'.obj.obj l) (_ : g = g')
      (hg : fibre g.indexHom (X'.positionAt j l) = {X.positionAt a₁ n, X.positionAt a₂ n})
      (hg' : fibre g'.indexHom (X'.positionAt j l) = {X.positionAt a₁ n, X.positionAt a₂ n}),
      (g.maps (X'.positionAt j l)).extend₂ (hg.symm ▸ Finset.mem_insert_self _ _)
          (hg.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          ((positionAt_lt_iff n).2 hlt).ne u v =
        (g'.maps (X'.positionAt j l)).extend₂ (hg'.symm ▸ Finset.mem_insert_self _ _)
          (hg'.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          ((positionAt_lt_iff n).2 hlt).ne u v := by
    rintro g _ rfl hg hg'
    rfl
  have h₁ : fibre (X.obj.map f ≫ φ.hom.app l).indexHom (X'.positionAt j l) =
      {X.positionAt a₁ n, X.positionAt a₂ n} :=
    fibre_comp_eq_pair (X.fibre_map_positionAt a₁ f) (X.fibre_map_positionAt a₂ f)
      (fibre_app_eq_pair φ j l h)
  have h₂ : fibre (φ.hom.app n ≫ X'.obj.map f).indexHom (X'.positionAt j l) =
      {X.positionAt a₁ n, X.positionAt a₂ n} :=
    fibre_comp_eq_pair' (fibre_app_eq_pair φ j n h) (X'.fibre_map_positionAt j f)
  refine (ModuleTuple.extend₂_comp_left (X.obj.map f) (φ.hom.app l)
    (X.fibre_map_positionAt a₁ f) (X.fibre_map_positionAt a₂ f) ((positionAt_lt_iff n).2 hlt)
    ((positionAt_lt_iff l).2 hlt) (fibre_app_eq_pair φ j l h) h₁ u v).symm.trans ?_
  refine (key _ _ (φ.hom.naturality f) h₁ h₂).trans ?_
  exact ModuleTuple.extend₂_comp_right (φ.hom.app n) (X'.obj.map f) (fibre_app_eq_pair φ j n h)
    ((positionAt_lt_iff n).2 hlt) (X'.fibre_map_positionAt j f) h₂ u v

theorem pairValue_smul_left (n : SimplexCategoryᵒᵖ) (r : (X.obj.obj n).alg.obj.carrier)
    (u : ((X.obj.obj n).obj (X.positionAt a₁ n)).carrier)
    (v : ((X.obj.obj n).obj (X.positionAt a₂ n)).carrier) :
    pairValue φ h hlt n (r • u) v =
      (φ.hom.app n).algHom.hom.toAlgHom r • pairValue φ h hlt n u v :=
  MultilinearMap.extend₂_smul_left _ _ _ (fibre_app_eq_pair φ j n h) (X.mem_deg_zero n r) u v

theorem pairValue_smul_right (n : SimplexCategoryᵒᵖ) (r : (X.obj.obj n).alg.obj.carrier)
    (u : ((X.obj.obj n).obj (X.positionAt a₁ n)).carrier)
    (v : ((X.obj.obj n).obj (X.positionAt a₂ n)).carrier) :
    pairValue φ h hlt n u (r • v) =
      (φ.hom.app n).algHom.hom.toAlgHom r • pairValue φ h hlt n u v :=
  MultilinearMap.extend₂_smul_right _ _ _ (fibre_app_eq_pair φ j n h) (X.mem_deg_zero n r) u v

theorem pairValue_d (n : SimplexCategoryᵒᵖ)
    (u : ((X.obj.obj n).obj (X.positionAt a₁ n)).carrier)
    (v : ((X.obj.obj n).obj (X.positionAt a₂ n)).carrier) :
    ((X'.obj.obj n).obj (X'.positionAt j n)).d (pairValue φ h hlt n u v) =
      pairValue φ h hlt n (((X.obj.obj n).obj (X.positionAt a₁ n)).d u) v +
        pairValue φ h hlt n (((X.obj.obj n).obj (X.positionAt a₁ n)).signMap u)
          (((X.obj.obj n).obj (X.positionAt a₂ n)).d v) :=
  MultilinearMap.extend₂_d _ _ _ (fibre_app_eq_pair φ j n h) ((positionAt_lt_iff n).2 hlt) u v

/-- The pairing, on the tensor product over the rings of the source. -/
noncomputable def pairHom : X.moduleAt a₁ ⊗ X.moduleAt a₂ ⟶ restrictAt φ j :=
  bilinearHom (fun n u v => pairValue φ h hlt n u v)
    (fun n u u' v => DFunLike.congr_fun (map_add (pairValue φ h hlt n) u u') v)
    (fun n r u v => pairValue_smul_left φ h hlt n r u v)
    (fun n u v v' => map_add (pairValue φ h hlt n u) v v')
    (fun n r u v => pairValue_smul_right φ h hlt n r u v)
    (fun f u v => (pairValue_naturality φ h hlt f u v).symm)

/-- The pairing, on the tensor product over rings that map to those of the source. -/
noncomputable def pairHomRestrict (ψ : W ⟶ X) :
    restrictAt ψ a₁ ⊗ restrictAt ψ a₂ ⟶ restrictAt (ψ ≫ φ) j :=
  bilinearHom (fun n u v => pairValue φ h hlt n u v)
    (fun n u u' v => DFunLike.congr_fun (map_add (pairValue φ h hlt n) u u') v)
    (fun n r u v => pairValue_smul_left φ h hlt n ((ψ.hom.app n).algHom.hom.toAlgHom r) u v)
    (fun n u v v' => map_add (pairValue φ h hlt n u) v v')
    (fun n r u v => pairValue_smul_right φ h hlt n ((ψ.hom.app n).algHom.hom.toAlgHom r) u v)
    (fun f u v => (pairValue_naturality φ h hlt f u v).symm)

/-- The pairing takes the differential of the tensor product to that of the image. -/
theorem differential_comp_pairHom :
    (X.differentialAt a₁ ▷ X.moduleAt a₂ + X.signAt a₁ ⊗ₘ X.differentialAt a₂) ≫
        pairHom φ h hlt = pairHom φ h hlt ≫ restrictDifferential φ j := by
  refine tensor_hom_ext fun n u v => ?_
  let G : (X.moduleAt a₁).obj n ⊗[X.simplicialRing.obj n] (X.moduleAt a₂).obj n
      →ₗ[X.simplicialRing.obj n] (restrictAt φ j).obj n := ((pairHom φ h hlt).app n).hom
  change G ((X.differentialAt a₁).app n u ⊗ₜ[X.simplicialRing.obj n] v +
    (X.signAt a₁).app n u ⊗ₜ[X.simplicialRing.obj n] (X.differentialAt a₂).app n v) = _
  rw [map_add]
  exact (pairValue_d φ h hlt n u v).symm

/-- The same over rings that map to those of the source. -/
theorem differential_comp_pairHomRestrict (ψ : W ⟶ X) :
    (restrictDifferential ψ a₁ ▷ restrictAt ψ a₂ +
        restrictSign ψ a₁ ⊗ₘ restrictDifferential ψ a₂) ≫ pairHomRestrict φ h hlt ψ =
      pairHomRestrict φ h hlt ψ ≫ restrictDifferential (ψ ≫ φ) j := by
  refine tensor_hom_ext fun n u v => ?_
  let G : (restrictAt ψ a₁).obj n ⊗[W.simplicialRing.obj n] (restrictAt ψ a₂).obj n
      →ₗ[W.simplicialRing.obj n] (restrictAt (ψ ≫ φ) j).obj n :=
    ((pairHomRestrict φ h hlt ψ).app n).hom
  change G ((restrictDifferential ψ a₁).app n u ⊗ₜ[W.simplicialRing.obj n] v +
    (restrictSign ψ a₁).app n u ⊗ₜ[W.simplicialRing.obj n]
      (restrictDifferential ψ a₂).app n v) = _
  rw [map_add]
  exact (pairValue_d φ h hlt n u v).symm

section Bijective

/-- A linear map out of a tensor product that takes the products of two bases to a basis is
bijective. -/
theorem bijective_of_basis_tmul {R : Type u} [CommRing R] {M N P : Type u} [AddCommGroup M]
    [AddCommGroup N] [AddCommGroup P] [Module R M] [Module R N] [Module R P] {ι κ : Type u}
    (e : Module.Basis ι R M) (e' : Module.Basis κ R N) (b : Module.Basis (ι × κ) R P)
    (F : M ⊗[R] N →ₗ[R] P) (hF : ∀ i i', F (e i ⊗ₜ e' i') = b (i, i')) : Function.Bijective F := by
  have : F = ((e.tensorProduct e').equiv b (Equiv.refl _)).toLinearMap :=
    (e.tensorProduct e').ext fun i => by
      rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, Module.Basis.tensorProduct_apply']
      exact hF i.1 i.2
  rw [this]
  exact ((e.tensorProduct e').equiv b (Equiv.refl _)).bijective

variable {φ} (hφ : ∀ n, ModuleTuple.IsLevelLift (φ.hom.app n))
include hφ

/-- For a lift over bijective rings the pairing is bijective. -/
theorem pairHom_bijective (hφr : ∀ n, Function.Bijective ((ringMap φ).app n))
    (n : SimplexCategoryᵒᵖ) : Function.Bijective ((pairHom φ h hlt).app n) := by
  obtain ⟨ι₁, ι₂, e₁, e₂, b, hb⟩ := ModuleTuple.exists_basis_of_fibre_eq_pair
    (X.property.2.2 n) (φ.hom.app n) (hφ n) ((positionAt_lt_iff n).2 hlt)
    (fibre_app_eq_pair φ j n h)
  exact bijective_of_basis_tmul (R := X.simplicialRing.obj n) (M := (X.moduleAt a₁).obj n)
    (N := (X.moduleAt a₂).obj n) e₁ e₂
    (restrictBasis φ (hφr n) b) ((pairHom φ h hlt).app n).hom
    fun i i' => ((restrictBasis_apply φ (hφr n) b (i, i')).trans (hb (i, i'))).symm

/-- The same over rings that map bijectively to those of the source. -/
theorem pairHomRestrict_bijective (ψ : W ⟶ X)
    (hψ : ∀ n, Function.Bijective ((ringMap ψ).app n))
    (hψφ : ∀ n, Function.Bijective ((ringMap (ψ ≫ φ)).app n)) (n : SimplexCategoryᵒᵖ) :
    Function.Bijective ((pairHomRestrict φ h hlt ψ).app n) := by
  obtain ⟨ι₁, ι₂, e₁, e₂, b, hb⟩ := ModuleTuple.exists_basis_of_fibre_eq_pair
    (X.property.2.2 n) (φ.hom.app n) (hφ n) ((positionAt_lt_iff n).2 hlt)
    (fibre_app_eq_pair φ j n h)
  refine bijective_of_basis_tmul (R := W.simplicialRing.obj n) (restrictBasis ψ (hψ n) e₁)
    (restrictBasis ψ (hψ n) e₂) (restrictBasis (ψ ≫ φ) (hψφ n) b)
    ((pairHomRestrict φ h hlt ψ).app n).hom fun i i' => ?_
  rw [restrictBasis_apply, restrictBasis_apply, restrictBasis_apply]
  exact (hb (i, i')).symm

end Bijective

end SimplicialModuleTuple

end DerivedGeometry
