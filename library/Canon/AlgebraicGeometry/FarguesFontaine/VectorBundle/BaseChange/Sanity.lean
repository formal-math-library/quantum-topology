import Canon.AlgebraicGeometry.FarguesFontaine.VectorBundle.BaseChange
import Canon.Lemmas.ComplementaryLemmas.GBundle.PointBaseChange

noncomputable section

namespace ComplementaryLemmas.GBundle

open CategoryTheory FarguesFontaine Published2.GroupFunctor TensorProduct WittVector.FractionRing
open scoped Isocrystal

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
  {G : CommAlgCat.{0} (frobeniusFixedField p k) ⥤ GrpCat.{0}} {R A : Type} [CommRing R]
  [CommRing A] [Algebra (frobeniusFixedField p k) R] [Algebra (frobeniusFixedField p k) A]
  {σR : R ≃ₐ[frobeniusFixedField p k] R} {σA : A ≃ₐ[frobeniusFixedField p k] A}
  (j : R →ₐ[frobeniusFixedField p k] A) (hj : ∀ r, σA (j r) = j (σR r))

/-- An isomorphism of tensor functors is an isomorphism of `G`-bundles. -/
def isoMk {B B' : GBundle p k G R σR} (e : B.toFunctor ≅ B'.toFunctor)
    [he : NatTrans.IsMonoidal e.hom] : B ≅ B' where
  hom := ⟨e.hom⟩
  inv := ⟨e.inv⟩
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

/-- The base change of the `G`-bundle `E_b` is the `G`-bundle `E_b`. -/
theorem nonempty_baseChange_ofElement (ι : K(p, k) →ₐ[frobeniusFixedField p k] R)
    (hι : ∀ a, σR (ι a) = ι (φ(p, k) a)) (b : G.obj (CommAlgCat.of _ K(p, k))) :
    Nonempty ((baseChange j hj).obj (GBundle.ofElement σR ι hι b) ≅
      GBundle.ofElement σA (j.comp ι) (fun a => (hj _).trans (congrArg j (hι a))) b) := by
  let _ := j.toRingHom.toAlgebra
  have _ : IsScalarTower (frobeniusFixedField p k) R A :=
    .of_algebraMap_eq fun c => (j.commutes c).symm
  have key : ∀ c, pointImage A ((G.map (CommAlgCat.ofHom ι)).hom b) = c →
      Nonempty ((baseChange j hj).obj (GBundle.ofElement σR ι hι b) ≅
        { toFunctor := pointBundle σA c, exact := pointBundle_exact c }) := by
    rintro _ rfl
    exact ⟨isoMk (pointBaseChange hj _)
      (he := inferInstanceAs (NatTrans.IsMonoidal (pointBaseChange hj _).hom))⟩
  refine key _ ?_
  change (G.map (CommAlgCat.ofHom ι) ≫ G.map (CommAlgCat.ofHom
    (IsScalarTower.toAlgHom (frobeniusFixedField p k) R A))).hom b = _
  rw [← Functor.map_comp]
  rfl

/-- A bundle embeds in its base change along an injective map. -/
theorem toBaseChange_injective (hinj : Function.Injective j) (B : GBundle p k G R σR)
    (V : FinRep G) : Function.Injective (toBaseChange j hj B V) := by
  let _ := j.toRingHom.toAlgebra
  have h := Module.Flat.rTensor_preserves_injective_linearMap (M := (B.obj V).carrier)
    (Algebra.linearMap R A) hinj
  have h1 : ∀ x, (Algebra.linearMap R A).rTensor (B.obj V).carrier (1 ⊗ₜ x) =
      toBaseChange j hj B V x := fun x => congrArg (· ⊗ₜ[R] x) (map_one j)
  exact fun x y hxy => (TensorProduct.lid R _).symm.injective
    (h ((h1 x).trans (hxy.trans (h1 y).symm)))

/-- Base change along an injective map is faithful. -/
theorem baseChange_faithful (hinj : Function.Injective j) :
    (baseChange (G := G) j hj).Faithful where
  map_injective {B B' _ _} h := hom_ext <| NatTrans.ext <| funext fun V => PhiBundle.hom_ext <|
    LinearMap.ext fun x => toBaseChange_injective j hj hinj B' V <|
      LinearMap.congr_fun (congrArg (fun γ => Hom.app γ V) h) (toBaseChange j hj B V x)

end ComplementaryLemmas.GBundle

end
