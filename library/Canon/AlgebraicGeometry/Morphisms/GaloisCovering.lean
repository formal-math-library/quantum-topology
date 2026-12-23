import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.FieldTheory.Fixed
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.TensorProduct.Pi

universe u

open CategoryTheory Limits TensorProduct AlgebraicGeometry

namespace Algebra

variable (A B G : Type*) [CommRing A] [CommRing B] [Algebra A B] [Group G]
  [MulSemiringAction G B] [SMulCommClass G A B]

/-- The Galois homomorphism `B ⊗_A B → ∏_{g ∈ G} B`, `b ⊗ b' ↦ (b · g(b'))_g`, a `B`-algebra map
for the `B`-structure on the left factor.
Original citation: Milne, Lectures on Étale Cohomology, §6.
See more: Rognes, Galois extensions of structured ring spectra, arXiv:math/0502183, Definition 2.3.1
and Proposition 2.3.4(a).
Catalogue: nt-def-galois-algebra. -/
noncomputable def galoisTensorHom : B ⊗[A] B →ₐ[B] (G → B) :=
  Algebra.TensorProduct.lift (Algebra.ofId B (G → B))
    (AlgHom.pi fun g : G => MulSemiringAction.toAlgHom A B g) fun _ _ => .all _ _

end Algebra

/-- `B` is a Galois `A`-algebra with group `G` (acting by `A`-algebra automorphisms): `A → B` is
faithfully flat and `B ⊗_A B → ∏_{g ∈ G} B`, `b ⊗ b' ↦ (b · g(b'))_g`, is bijective; that is,
`Spec B → Spec A` is a Galois covering with group `G`.
Original citation: Milne, Lectures on Étale Cohomology, §6.
See more: Rognes, Galois extensions of structured ring spectra, arXiv:math/0502183, Definition 2.3.1
and Proposition 2.3.4(a).
Catalogue: nt-def-galois-algebra. -/
class IsGaloisAlgebra (G A B : Type*) [Group G] [Finite G] [CommRing A] [CommRing B]
    [Algebra A B] [MulSemiringAction G B] [SMulCommClass G A B] : Prop where
  /-- `A → B` is faithfully flat. -/
  faithfullyFlat : Module.FaithfullyFlat A B
  /-- `B ⊗_A B → ∏_{g ∈ G} B` is an isomorphism. -/
  bijective_galoisTensorHom : Function.Bijective (Algebra.galoisTensorHom A B G)

namespace IsGalois

variable (K L : Type u) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

/-- For `L/K` finite Galois with group `G`, the isomorphism `L ⊗_K L ≃ ∏_{σ ∈ G} L`,
`a ⊗ b ↦ (a · σ(b))_σ`, of `L`-algebras (`L` acting on the left factor).
Original citation: Poonen, Rational Points on Varieties.
See more: Rognes, Galois extensions of structured ring spectra, arXiv:math/0502183.
Catalogue: nt-con-identification-of-s-and-s-with-s-g-in-the-galois-case. -/
noncomputable def tensorEquivPi : L ⊗[K] L ≃ₐ[L] (Gal(L/K) → L) :=
  AlgEquiv.ofBijective (Algebra.galoisTensorHom K L Gal(L/K)) <| by
    classical
    have : Fintype Gal(L/K) := Fintype.ofFinite _
    let f := (Algebra.galoisTensorHom K L Gal(L/K)).toLinearMap
    have hrank : Module.finrank L (L ⊗[K] L) = Module.finrank L (Gal(L/K) → L) := by
      rw [Module.finrank_baseChange, Module.finrank_fintype_fun_eq_card,
        ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
    have hsurj : Function.Surjective f := by
      rw [← LinearMap.range_eq_top]
      by_contra hne
      obtain ⟨φ, hφ, hle⟩ :=
        (LinearMap.range f).exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 hne)
      have hli := (linearIndependent_toLinearMap K L L).comp (fun σ : Gal(L/K) => (σ : L →ₐ[K] L))
        AlgEquiv.coe_toAlgHom_injective
      have hc : ∀ σ : Gal(L/K), φ (fun τ => if σ = τ then 1 else 0) = 0 := by
        refine Fintype.linearIndependent_iff.1 hli _ (LinearMap.ext fun b => ?_)
        have hb : φ (f (1 ⊗ₜ b)) = 0 := hle (LinearMap.mem_range_self f _)
        rw [LinearMap.pi_apply_eq_sum_univ φ] at hb
        rw [LinearMap.sum_apply, LinearMap.zero_apply]
        refine (Finset.sum_congr rfl fun σ _ => ?_).trans hb
        simp only [Function.comp_apply, AlgEquiv.toAlgHom_toLinearMap, LinearMap.smul_apply,
          AlgEquiv.toLinearMap_apply, smul_eq_mul, mul_comm, Algebra.galoisTensorHom,
          AlgHom.toLinearMap_apply, Algebra.TensorProduct.lift_tmul, map_one,
          Pi.mul_apply, Pi.one_apply, AlgHom.pi_apply, MulSemiringAction.toAlgHom_apply,
          AlgEquiv.smul_def, one_mul, f]
      exact hφ (LinearMap.ext fun v => by
        simp only [LinearMap.pi_apply_eq_sum_univ φ v, hc, smul_eq_mul, mul_zero,
          Finset.sum_const_zero, LinearMap.zero_apply])
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).2 hsurj, hsurj⟩

/-- The identification `S'' ≅ S' × G` of (4.4.3): for `S = Spec K`, `S' = Spec L` with `L/K` finite
Galois with group `G`, the isomorphism `∐_{σ ∈ G} Spec L ≅ Spec L ×_{Spec K} Spec L` induced by
`L ⊗_K L ≃ ∏_σ L`; on the `σ`-th copy it is `(id, Spec σ)`.
Original citation: Poonen, Rational Points on Varieties.
See more: Rognes, Galois extensions of structured ring spectra, arXiv:math/0502183.
Catalogue: nt-con-identification-of-s-and-s-with-s-g-in-the-galois-case. -/
noncomputable def sigmaSpecIsoPullback :
    (∐ fun _ : Gal(L/K) => Spec (.of L)) ≅
      pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))
        (Spec.map (CommRingCat.ofHom (algebraMap K L))) :=
  asIso (sigmaSpec fun _ : Gal(L/K) => CommRingCat.of L) ≪≫
    Scheme.Spec.mapIso (tensorEquivPi K L).toRingEquiv.toCommRingCatIso.op ≪≫
    (pullbackSpecIso K L L).symm

/-- The identification `S''' = S' ×_S S'' ≅ S' × G × G` of (4.4.3) on rings:
`L ⊗_K (L ⊗_K L) ≃ ∏_{σ ∈ G} ∏_{τ ∈ G} L`, `a ⊗ (b ⊗ c) ↦ (a · τ(b) · τσ(c))_{σ, τ}`, obtained
from `L ⊗_K L ≃ ∏_σ L` on the right factor, then on each factor of `∏_σ (L ⊗_K L)`.
Original citation: Poonen, Rational Points on Varieties.
See more: Rognes, Galois extensions of structured ring spectra, arXiv:math/0502183.
Catalogue: nt-con-identification-of-s-and-s-with-s-g-in-the-galois-case. -/
noncomputable def tripleTensorEquivPi :
    L ⊗[K] (L ⊗[K] L) ≃ₐ[L] (Gal(L/K) → Gal(L/K) → L) := by
  classical
  letI : Fintype Gal(L/K) := Fintype.ofFinite _
  exact (Algebra.TensorProduct.congr AlgEquiv.refl ((tensorEquivPi K L).restrictScalars K)).trans
    ((Algebra.TensorProduct.piRight K L L fun _ : Gal(L/K) => L).trans
      (AlgEquiv.piCongrRight fun _ => tensorEquivPi K L))

/-- The identification `S''' = S' ×_S S'' ≅ S' × G × G` of (4.4.3) as schemes: for `S = Spec K`,
`S' = Spec L` with `L/K` finite Galois with group `G`, the isomorphism
`∐_{(σ, τ) ∈ G × G} Spec L ≅ Spec L ×_{Spec K} (Spec L ×_{Spec K} Spec L)` induced by
`L ⊗_K (L ⊗_K L) ≃ ∏_{σ, τ} L`; on the `(σ, τ)`-th copy its three projections to `Spec L` are
`id`, `Spec τ` and `Spec (τσ)`.
Original citation: Poonen, Rational Points on Varieties.
See more: Rognes, Galois extensions of structured ring spectra, arXiv:math/0502183.
Catalogue: nt-con-identification-of-s-and-s-with-s-g-in-the-galois-case. -/
noncomputable def sigmaSpecIsoPullbackPullback :
    (∐ fun _ : Gal(L/K) × Gal(L/K) => Spec (.of L)) ≅
      pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))
        (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap K L)))
          (Spec.map (CommRingCat.ofHom (algebraMap K L))) ≫
          Spec.map (CommRingCat.ofHom (algebraMap K L))) :=
  asIso (sigmaSpec fun _ : Gal(L/K) × Gal(L/K) => CommRingCat.of L) ≪≫
    Scheme.Spec.mapIso ((tripleTensorEquivPi K L).toRingEquiv.trans
      { (Equiv.curry _ _ L).symm with
        map_mul' := by intro f g; rfl
        map_add' := by intro f g; rfl }).toCommRingCatIso.op ≪≫
    (pullbackSpecIso K L (L ⊗[K] L)).symm ≪≫
    asIso (pullback.map _ _ _ _ (𝟙 _) (pullbackSpecIso K L L).inv (𝟙 _)
      (by simp only [Category.comp_id, Category.id_comp]) (by
        rw [Category.comp_id, pullbackSpecIso_inv_fst_assoc, ← Spec.map_comp]
        congr 1))

end IsGalois

namespace AlgebraicGeometry

variable {S S' : Scheme.{u}} (p : S' ⟶ S) {G : Type*} [Group G] [Finite G]

/-- For a right action `ρ` of a finite group `G` on `S'` by `S`-automorphisms, the shear
`S' × G ⟶ S' ×_S S'` which is `(id, ρ(σ))` on the copy `S' × {σ}`.
Original citation: Poonen, Rational Points on Varieties, Remark 4.4.7.
See more: González-Avilés, Some remarks on descent data with applications to Galois descent,
arXiv:1701.03688, §3, (3.2); Vakil, Wickelgren, Universal covering spaces and fundamental groups in
algebraic geometry as schemes, arXiv:0902.3464, Proposition 2.6; Edixhoven, van der Geer, Moonen,
Abelian Varieties.
Original citation: Milne, Lectures on Étale Cohomology, Definition 6.1.
See more: Mustaţă, Zeta functions in algebraic geometry, §4.3; Kindler, Rülling, Introductory course
on ℓ-adic sheaves and their ramification theory on curves, arXiv:1409.6899, Definition 6.3;
Edixhoven, van der Geer, Moonen, Abelian Varieties.
Catalogue: nt-def-galois-covering-tale-scheme-theoretic-sense. -/
noncomputable def galoisShear (ρ : Gᵐᵒᵖ →* Aut (Over.mk p)) :
    (∐ fun _ : G => S') ⟶ pullback p p :=
  Sigma.desc fun σ => pullback.lift (𝟙 S') (ρ (.op σ)).hom.left <| by
    rw [Category.id_comp]
    exact (Over.w (ρ (.op σ)).hom).symm

/-- `p : S' ⟶ S` with the right action `ρ` of the finite group `G` by `S`-automorphisms is a
Galois covering with group `G`: `p` is finite and faithfully flat (flat and surjective) and the
shear `S' × G ⟶ S' ×_S S'`, `(id, σ)` on `S' × {σ}`, is an isomorphism.
Original citation: Poonen, Rational Points on Varieties, Remark 4.4.7.
See more: González-Avilés, Some remarks on descent data with applications to Galois descent,
arXiv:1701.03688, §3, (3.2); Vakil, Wickelgren, Universal covering spaces and fundamental groups in
algebraic geometry as schemes, arXiv:0902.3464, Proposition 2.6; Edixhoven, van der Geer, Moonen,
Abelian Varieties.
Original citation: Milne, Lectures on Étale Cohomology, Definition 6.1.
See more: Mustaţă, Zeta functions in algebraic geometry, §4.3; Kindler, Rülling, Introductory course
on ℓ-adic sheaves and their ramification theory on curves, arXiv:1409.6899, Definition 6.3;
Edixhoven, van der Geer, Moonen, Abelian Varieties.
Catalogue: nt-def-galois-covering-tale-scheme-theoretic-sense. -/
class IsGaloisCovering (ρ : Gᵐᵒᵖ →* Aut (Over.mk p)) : Prop where
  /-- `p` is finite. -/
  isFinite : IsFinite p
  /-- `p` is flat. -/
  flat : Flat p
  /-- `p` is surjective (with flatness: faithfully flat). -/
  surjective : Surjective p
  /-- The shear `S' × G ⟶ S' ×_S S'` is an isomorphism. -/
  isIso_galoisShear : IsIso (galoisShear p ρ)

variable (A B : Type u) (G : Type*) [CommRing A] [CommRing B] [Algebra A B] [Group G]
  [MulSemiringAction G B] [SMulCommClass G A B]

/-- For a group `G` acting on `B` by `A`-algebra automorphisms, the right action `σ ↦ Spec σ` of
`G` on `Spec B` by `Spec A`-automorphisms; with it, `B` is a Galois `A`-algebra with group `G`
when `Spec B → Spec A` is a Galois covering.
Original citation: Milne, Lectures on Étale Cohomology, §6.
See more: Rognes, Galois extensions of structured ring spectra, arXiv:math/0502183, Definition 2.3.1
and Proposition 2.3.4(a).
Catalogue: nt-def-galois-algebra. -/
noncomputable def specRightAction :
    Gᵐᵒᵖ →* Aut (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap A B)))) :=
  MonoidHom.mk' (fun σ => Over.isoMk
      (Scheme.Spec.mapIso
        (MulSemiringAction.toAlgEquiv A B σ.unop).toRingEquiv.toCommRingCatIso.op) (by
        change Spec.map (CommRingCat.ofHom
            (MulSemiringAction.toAlgEquiv A B σ.unop).toRingEquiv.toRingHom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap A B)) =
            Spec.map (CommRingCat.ofHom (algebraMap A B))
        rw [← Spec.map_comp]
        congr 1
        ext x
        exact (MulSemiringAction.toAlgEquiv A B σ.unop).commutes x)) fun σ τ => by
    apply Iso.ext
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom
        (MulSemiringAction.toAlgEquiv A B (σ * τ).unop).toRingEquiv.toRingHom) =
      Spec.map (CommRingCat.ofHom
          (MulSemiringAction.toAlgEquiv A B τ.unop).toRingEquiv.toRingHom) ≫
        Spec.map (CommRingCat.ofHom
          (MulSemiringAction.toAlgEquiv A B σ.unop).toRingEquiv.toRingHom)
    rw [← Spec.map_comp]
    congr 1
    ext x
    exact mul_smul τ.unop σ.unop x

end AlgebraicGeometry
