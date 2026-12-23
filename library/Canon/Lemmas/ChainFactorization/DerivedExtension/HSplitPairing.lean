/-
Pairings whose products with field theories are quasi-isomorphisms.
-/
import Canon.Lemmas.ChainFactorization.DerivedExtension.ShiftPairing

/-!
# h-split pairings

A pairing of contravariant dg functors is h-split if the product on tensor products with flat
h-split modules is a quasi-isomorphism.  Over a field this does not change when the functors are
replaced by quasi-isomorphic ones, over the same category or over one that a quasi-isomorphism joins
to it.  The push-forwards of flat h-split modules are h-split if the pairings of the functors
`a ↦ B(f a, b)` are.

## Main definitions

* `ChainFactorization.DerivedExtension.Pairing.IsHSplit`
* `ChainFactorization.DerivedExtension.postComp`: composition with a closed morphism.

## Main results

* `ChainFactorization.DerivedExtension.Pairing.isHSplit_iff_of_hom`,
  `ChainFactorization.DerivedExtension.Pairing.isHSplit_iff_of_functor`.
* `ChainFactorization.DerivedExtension.isHSplit_homPairing_iff`.
-/

universe u

noncomputable section

namespace ChainFactorization.DerivedExtension

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory GComplex
open StatementNotions.OpenModuli (IsQuasiFullyFaithful isHSplit_of_splitting isHSplit_inducedModule)

section PostComposition

variable {R : Type u} [CommRing R] {A : Type u} [Category.{u} A] [Preadditive A] [Linear R A]
  [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A] {B : Type u} [Category.{u} B]
  [Preadditive B] [Linear R B] [ChainDGCategory R B] [DGSymmetricMonoidalCategory R B]
  (f : DGSymmetricMonoidalFunctor R A B) {b b' c c' : B} {k k' : ℤ} {α : b ⟶ c} {α' : b' ⟶ c'}

/-- Composition with a closed morphism of degree `-k`, as a map into a shifted functor. -/
def postComp (hα : α ∈ homDeg b c (-k)) (hd : d b c α = 0) :
    ContravariantFunctor.Hom (homFunctor f b) (shiftFunctor (homFunctor f c) k) where
  app a := Linear.rightComp R (f.obj a) α
  app_mem h := comp_mem h hα
  d_app {a} x := by
    show d _ _ x ≫ α = koszul R k • d _ _ (x ≫ α)
    rw [d_comp _ hα, hd, Limits.comp_zero, zero_add, negOnePow_smul (R := R), smul_smul,
      ← koszul_add, add_neg_cancel, show koszul R 0 = 1 by simp [koszul], one_smul]
  app_act φ x := Category.assoc _ _ _

/-- Composition with closed morphisms respects tensor products. -/
theorem postComp_homPairing (s : Splitting f) (hα : α ∈ homDeg b c (-k)) (hd : d b c α = 0)
    (hα' : α' ∈ homDeg b' c' (-k')) (hd' : d b' c' α' = 0)
    (h : tensorHom α α' ∈ homDeg _ _ (-(k + k'))) (h' : d _ _ (tensorHom α α') = 0) (a a' : A)
    (x : f.obj a ⟶ b) (x' : f.obj a' ⟶ b') :
    (postComp f h h').app (tensorObj a a') ((homPairing s b b').mul a a' x x') =
      ((homPairing s c c').shift k k').mul a a' ((postComp f hα hd).app a x)
        ((postComp f hα' hd').app a' x') := by
  refine (GComplex.hom (f.obj a) b).induction (P := fun x =>
    (postComp f h h').app (tensorObj a a') ((homPairing s b b').mul a a' x x') =
      ((homPairing s c c').shift k k').mul a a' ((postComp f hα hd).app a x)
        ((postComp f hα' hd').app a' x')) (by simp) (fun {n x} hx => ?_) (fun x y hx hy => by
      simp only [map_add, LinearMap.add_apply, hx, hy]) x
  have hxα : x ≫ α ∈ (GComplex.shift (ofFamily (homFunctor f c).toComplexFamily a) k).deg n :=
    comp_mem hx hα
  have e : ((homPairing s c c').shift k k').mul a a' (x ≫ α) (x' ≫ α') =
      koszul R (k' * n) • (s.ν a a' ≫ tensorHom (x ≫ α) (x' ≫ α')) :=
    (congrArg (fun y => (homPairing s c c').mul a a' y (x' ≫ α')) (scale_apply _ _ hxα)).trans
      (LinearMap.congr_fun (map_smul ((homPairing s c c').mul a a') _ _) _)
  refine Eq.trans ?_ e.symm
  show (s.ν a a' ≫ tensorHom x x') ≫ tensorHom α α' = _
  rw [Category.assoc, tensorHom_comp α x' hx hα', negOnePow_smul (R := R), Linear.comp_smul]
  exact congrArg (· • _) (koszul_congr ⟨-(n * k'), by ring⟩)

end PostComposition

section Field

variable {R : Type u} [Field R] {A : Type u} [Category.{u} A] [Preadditive A] [Linear R A]
  [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A] {B : Type u} [Category.{u} B]
  [Preadditive B] [Linear R B] [ChainDGCategory R B] [DGSymmetricMonoidalCategory R B]
  {f : DGSymmetricMonoidalFunctor R A B} (s : Splitting f)
  {X X' X'' Z Z' Z'' : ContravariantFunctor.{u, u, u, u} R A} {π : Pairing X X' X''}

/-- A pairing is *h-split* if the product on tensor products with flat h-split modules is a
quasi-isomorphism. -/
def Pairing.IsHSplit (π : Pairing X X' X'') : Prop :=
  ∀ M : LeftModule.{u, u, u, u} R A, IsFlat M → ChainFactorization.IsHSplit M → π.IsSplit M

/-- An h-split pairing stays so when its functors are replaced by quasi-isomorphic ones. -/
theorem Pairing.isHSplit_iff_of_hom {σ : Pairing Z Z' Z''} {r : ContravariantFunctor.Hom X Z}
    {r' : ContravariantFunctor.Hom X' Z'} {r'' : ContravariantFunctor.Hom X'' Z''}
    (hr : ∀ a, IsHomologyIso (X.d a) (Z.d a) (r.app a))
    (hr' : ∀ a, IsHomologyIso (X'.d a) (Z'.d a) (r'.app a))
    (hr'' : ∀ a, IsHomologyIso (X''.d a) (Z''.d a) (r''.app a))
    (h : ∀ a a' x x', r''.app (tensorObj a a') (π.mul a a' x x') =
      σ.mul a a' (r.app a x) (r'.app a' x')) : π.IsHSplit ↔ σ.IsHSplit :=
  forall₂_congr fun _ hM => forall_congr' fun _ => Pairing.isSplit_iff_of_hom hM hr hr' hr'' h

/-- An h-split pairing stays so along a functor that is onto on objects and a quasi-isomorphism on
complexes of morphisms, when the functors are quasi-isomorphic over it. -/
theorem Pairing.isHSplit_iff_of_functor {Y Y' Y'' : ContravariantFunctor.{u, u, u, u} R B}
    {ρ : Pairing Y Y' Y''} (Q : FlatResolution R A) (hobj : Function.Surjective f.obj)
    (hf : IsQuasiFullyFaithful f)
    {r : ContravariantFunctor.Hom X (precomp f Y)} {r' : ContravariantFunctor.Hom X' (precomp f Y')}
    {r'' : ContravariantFunctor.Hom X'' (precomp f Y'')}
    (hr : ∀ a, IsHomologyIso (X.d a) (Y.d (f.obj a)) (r.app a))
    (hr' : ∀ a, IsHomologyIso (X'.d a) (Y'.d (f.obj a)) (r'.app a))
    (hr'' : ∀ a, IsHomologyIso (X''.d a) (Y''.d (f.obj a)) (r''.app a))
    (h : ∀ a a' x x', r''.app (tensorObj a a') (π.mul a a' x x') =
      Y''.act (s.ν a a') (ρ.mul (f.obj a) (f.obj a') (r.app a x) (r'.app a' x'))) :
    π.IsHSplit ↔ ρ.IsHSplit := by
  refine ⟨fun H N hN hN' => ?_, fun H M hM hM' => ?_⟩
  · have hε := Q.quasiIso_ε ((restrict f).obj N)
    exact (Pairing.isSplit_iff_of_functor s hobj hf (Q.isFlat _) hN hr hr' hr'' h hε).1
      (H _ (Q.isFlat _) (isHSplit_of_quasiIso hε (IsHSplit.restrict (isHSplit_of_splitting s) hN')))
  · exact (Pairing.isSplit_iff_of_functor s hobj hf hM (isFlat_inducedModule s hM) hr hr' hr'' h
      (StatementNotions.OpenModuli.quasiIso_inducedEta s hf hM)).2
        (H _ (isFlat_inducedModule s hM) (isHSplit_inducedModule s hobj hf M hM hM'))

/-- Push-forwards of flat h-split modules are h-split exactly when the pairings of the functors
`a ↦ B(f a, b)` are. -/
theorem isHSplit_homPairing_iff : (∀ b b' : B, (homPairing s b b').IsHSplit) ↔
    ∀ M : LeftModule.{u, u, u, u} R A, IsFlat M → IsHSplit M →
      IsHSplit (inducedModule s (RelMorphisms.top R A) M) :=
  ⟨fun H M hM hM' b b' => (isSplit_homPairing_iff s b b').1 (H b b' M hM hM'),
    fun H b b' M hM hM' => (isSplit_homPairing_iff s b b').2 (H M hM hM' b b')⟩

end Field

end ChainFactorization.DerivedExtension
