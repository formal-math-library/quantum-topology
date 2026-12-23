import Canon.NumberTheory.ArithmeticDuality.EtaleSheaf
import Canon.AlgebraicTopology.KTheory.DiscreteRing
import Canon.Lemmas.ComplementaryLemmas.KTheory.Groups
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.WittVector.Frobenius
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.RingTheory.WittVector.Verschiebung

noncomputable section

universe w u

open CategoryTheory Limits Opposite

namespace Ring

def quillenKGroup (R : Type) [Ring R] (r : ℕ) : Type :=
  HomotopyGroup.Pi (r + 2) (SSet.toTop.obj ((Ring.kTheory R).X 2))
    ((SSet.toTop.map (CartesianMonoidalCategory.toUnit (SSet.stdSimplex.obj (.mk 0)) ≫
      (Ring.kTheory R).base 2)).hom default)

instance (R : Type) [Ring R] (r : ℕ) : CommGroup (quillenKGroup R r) :=
  inferInstanceAs (CommGroup (HomotopyGroup (Fin (r + 2)) _ _))

end Ring

/-- The homomorphism `K_r(A) → K_r(B)` induced by a ring homomorphism `A → B`: apply it to the
entries of idempotent matrices. This gives a map of the K-theory spectra, hence of the homotopy
groups of their levels. -/
def ComplementaryLemmas.quillenKGroupMap {A B : Type} [Ring A] [Ring B] (φ : A →+* B) (r : ℕ) :
    Ring.quillenKGroup A r →* Ring.quillenKGroup B r :=
  RingKTheory.groupMap φ r

/-- Quillen's K-groups of commutative rings as functors: `K r` is the functor of the `r`-th
K-groups, up to natural isomorphism. So ring homomorphisms induce the maps of
`ComplementaryLemmas.quillenKGroupMap`. -/
structure CommRingCat.QuillenKTheory where
  K : ℕ → CommRingCat.{0} ⥤ AddCommGrpCat.{0}
  objEquiv (r : ℕ) (A : CommRingCat.{0}) : (K r).obj A ≃+ Additive (Ring.quillenKGroup A r)
  objEquiv_map (r : ℕ) {A B : CommRingCat.{0}} (f : A ⟶ B) (a : (K r).obj A) :
    (objEquiv r B ((K r).map f a)).toMul =
      ComplementaryLemmas.quillenKGroupMap f.hom r (objEquiv r A a).toMul

namespace AlgebraicGeometry.Scheme

def quillenKSheaf (X : Scheme.{0}) (K : CommRingCat.QuillenKTheory) (r : ℕ) :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{0} :=
  (presheafToSheaf _ _).obj ((Etale.forget X ⋙ Over.forget X).op ⋙ Scheme.Γ ⋙ K.K r)

def rootsOfUnityAddPresheaf (X : Scheme.{u}) (m : ℕ) : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u} :=
  (Etale.forget X ⋙ Over.forget X).op ⋙ Scheme.Γ ⋙
    { obj := fun A => AddCommGrpCat.of (Additive (rootsOfUnity m A))
      map := fun f => AddCommGrpCat.ofHom (MonoidHom.toAdditive (restrictRootsOfUnity f.hom m))
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }

def rootsOfUnitySheaf (X : Scheme.{u}) (m : ℕ) : Sheaf X.smallEtaleTopology AddCommGrpCat.{u} :=
  (presheafToSheaf _ _).obj (X.rootsOfUnityAddPresheaf m)

structure TateTwistColimit (X : Scheme.{u}) (r : ℤ) where
  level (m : ℕ+) (hm : IsUnit ((m : ℕ) : Γ(X, ⊤))) : X.TateTwistSheaf m r
  trans (m k : ℕ+) hm (hmk : IsUnit (((m * k : ℕ+) : ℕ) : Γ(X, ⊤))) :
    (level m hm).sheaf ⟶ (level (m * k) hmk).sheaf
  trans_gen (m k : ℕ+) hm hmk (U : X.Etale) (η : Γ(U.left, ⊤)) hη hu hη' hu' :
    (trans m k hm hmk).hom.app (op U) ((level m hm).gen U (η ^ (k : ℕ)) hη' hu') =
      (k : ℕ) • (level (m * k) hmk).gen U η hη hu
  colim : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}
  ι (m : ℕ+) hm : (level m hm).sheaf ⟶ colim
  trans_ι (m k : ℕ+) hm hmk : trans m k hm hmk ≫ ι (m * k) hmk = ι m hm
  desc (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (f : ∀ (m : ℕ+) hm, (level m hm).sheaf ⟶ G)
    (hf : ∀ (m k : ℕ+) hm hmk, trans m k hm hmk ≫ f (m * k) hmk = f m hm) :
    ∃! g : colim ⟶ G, ∀ m hm, ι m hm ≫ g = f m hm

end AlgebraicGeometry.Scheme
