import Canon.AlgebraicGeometry.FarguesFontaine.PhiBundle.Pullback
import Canon.AlgebraicGeometry.FarguesFontaine.VectorBundle.BaseChange
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Core

/-!
# The groupoids of `G`-bundles on Fargues–Fontaine curves

The groupoids of `G`-bundles over the algebras with Frobenius form a pseudofunctor with their base
changes.
-/

noncomputable section

open CategoryTheory FarguesFontaine WittVector

namespace ComplementaryLemmas.GBundle

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
  {G : CommAlgCat.{0} (FractionRing.frobeniusFixedField p k) ⥤ GrpCat.{0}}
  {R A B : PhiAlgebra.{0, 0} (FractionRing.frobeniusFixedField p k)}

/-- The base change of `G`-bundles along a map of algebras with Frobenius. -/
def pullback (f : R ⟶ A) : GBundle p k G R.ring R.frob ⥤ GBundle p k G A.ring A.frob :=
  baseChange f.toAlgHom f.frob_apply

/-- An isomorphism of tensor functors is an isomorphism of `G`-bundles. -/
def isoOfMonoidal {R : Type} [CommRing R] [Algebra (FractionRing.frobeniusFixedField p k) R]
    {σ : R ≃ₐ[FractionRing.frobeniusFixedField p k] R} {X Y : GBundle p k G R σ}
    (e : X.toFunctor ≅ Y.toFunctor) (he : NatTrans.IsMonoidal e.hom) : X ≅ Y where
  hom := ⟨e.hom⟩
  inv := ⟨e.inv⟩
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

/-- The base change along the identity is the identity. -/
def pullbackId (R : PhiAlgebra.{0, 0} (FractionRing.frobeniusFixedField p k)) :
    pullback (𝟙 R) ≅ 𝟭 (GBundle p k G R.ring R.frob) :=
  NatIso.ofComponents (fun X => isoOfMonoidal
    (Functor.isoWhiskerLeft X.toFunctor (PhiBundle.pullbackId R)) (inferInstanceAs
      (NatTrans.IsMonoidal (Functor.whiskerLeft X.toFunctor (PhiBundle.pullbackId R).hom))))
    fun φ => hom_ext (NatTrans.ext (funext fun V =>
      (PhiBundle.pullbackId R).hom.naturality (φ.toNatTrans.app V)))

/-- The base change along a composite is the composite of the base changes. -/
def pullbackComp (f : R ⟶ A) (g : A ⟶ B) :
    pullback (G := G) (f ≫ g) ≅ pullback f ⋙ pullback g :=
  NatIso.ofComponents (fun X => isoOfMonoidal
    (Functor.isoWhiskerLeft X.toFunctor (PhiBundle.pullbackComp f g) ≪≫
      (Functor.associator X.toFunctor (PhiBundle.pullback f) (PhiBundle.pullback g)).symm)
    (inferInstanceAs (NatTrans.IsMonoidal
      (Functor.whiskerLeft X.toFunctor (PhiBundle.pullbackComp f g).hom ≫
        (Functor.associator X.toFunctor (PhiBundle.pullback f) (PhiBundle.pullback g)).inv))))
    fun _ => hom_ext (NatTrans.ext (funext fun _ => PhiBundle.pullback_hom_ext fun _ => rfl))

variable (p k G) in
/-- The groupoids of `G`-bundles over the algebras with Frobenius, with their base changes. -/
def pseudofunctor : Pseudofunctor (LocallyDiscrete
    (PhiAlgebra.{0, 0} (FractionRing.frobeniusFixedField p k))) Cat.{1, 1} :=
  LocallyDiscrete.mkPseudofunctor (fun R => Cat.of (Core (GBundle p k G R.ring R.frob)))
    (fun f => (pullback f).core.toCatHom) (fun R => Cat.Hom.isoMk (pullbackId R).core)
    (fun f g => Cat.Hom.isoMk (pullbackComp f g).core)
    (fun f g h => by
      ext1
      exact NatTrans.ext (funext fun X => Core.hom_ext (hom_ext (NatTrans.ext (funext fun V =>
        PhiBundle.pullback_hom_ext (f := (f ≫ g) ≫ h) fun x => (congrArg (PhiBundle.Hom.toLinearMap
          ((PhiBundle.pullbackComp f (g ≫ h)).inv.app _))
          (PhiBundle.pullbackComp_inv_tmul g h 1 (PhiBundle.pullbackTMul f 1 x))).trans
            (PhiBundle.pullbackComp_inv_tmul f (g ≫ h) 1 x))))))
    (fun {R _} f => by
      ext1
      exact NatTrans.ext (funext fun X => Core.hom_ext (hom_ext (NatTrans.ext (funext fun V =>
        PhiBundle.pullback_hom_ext (f := 𝟙 R ≫ f) fun x =>
          congrArg (PhiBundle.pullbackTMul f 1) (one_smul R.ring x))))))
    (fun {_ A} f => by
      ext1
      exact NatTrans.ext (funext fun X => Core.hom_ext (hom_ext (NatTrans.ext (funext fun V =>
        PhiBundle.pullback_hom_ext (f := f ≫ 𝟙 A) fun x =>
          one_smul A.ring (PhiBundle.pullbackTMul f 1 x))))))

end ComplementaryLemmas.GBundle
