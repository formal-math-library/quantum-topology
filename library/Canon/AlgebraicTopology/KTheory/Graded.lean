import Canon.AlgebraicTopology.KTheory.ExternalProduct
import Canon.Topology.Homotopy.HomotopyGroup.Whitehead
import Mathlib.Topology.CWComplex.Classical.Finite

open CategoryTheory Opposite Bundle Bundle.ComplexVectorBundle TensorProduct OnePoint unitInterval

universe u

namespace PointedTopCat

def suspensionMk (X : PointedTopCat.{u}) :
    (n : ℕ) → X.right → (Fin n → I) → ((iteratedSuspension n).obj X).right
  | 0, x, _ => x
  | n + 1, x, s => Quot.mk _ (suspensionMk X n x (Fin.init s), s (Fin.last n))

def quotientPair (X : TopCat.{u}) (A : Set X) : PointedTopCat.{u} :=
  of (Topology.PointedQuotient X A) (Topology.PointedQuotient.base X A)

def quotientPairMap {X Y : TopCat.{u}} (f : X ⟶ Y) (A : Set X) (B : Set Y)
    (h : Set.MapsTo f A B) : quotientPair X A ⟶ quotientPair Y B :=
  Under.homMk (TopCat.ofHom (Topology.PointedQuotient.map f.hom h)) (by ext ⟨⟩; rfl)

def pairSmash (X Y : TopCat.{u}) (A : Set X) (B : Set Y) :
    quotientPair (TopCat.of (X × Y)) {p | p.1 ∈ A ∨ p.2 ∈ B} ⟶
      smashProduct (quotientPair X A) (quotientPair Y B) :=
  let g : (X × Y) ⊕ Unit → SmashProduct (quotientPair X A).pt (quotientPair Y B).pt :=
    Sum.elim (fun p => SmashProduct.mk _ _ (Quot.mk _ (.inl p.1)) (Quot.mk _ (.inl p.2)))
      fun _ => SmashProduct.base _ _
  have hg : ∀ p, Sum.elim (· ∈ {p : X × Y | p.1 ∈ A ∨ p.2 ∈ B}) (fun _ => True) p →
      g p = SmashProduct.base _ _
    | .inl _, .inl h => Quot.sound ⟨.inl (Quot.sound ⟨h, trivial⟩), .inl rfl⟩
    | .inl _, .inr h => Quot.sound ⟨.inr (Quot.sound ⟨h, trivial⟩), .inl rfl⟩
    | .inr _, _ => rfl
  Under.homMk (TopCat.ofHom ⟨Quot.lift g fun p q hpq => (hg p hpq.1).trans (hg q hpq.2).symm,
    continuous_quot_lift _ (Continuous.sumElim (continuous_quot_mk.comp
      ((continuous_quot_mk.comp continuous_inl).prodMap
        (continuous_quot_mk.comp continuous_inl))) continuous_const)⟩) (by ext ⟨⟩; rfl)

def smashDiagonal (X : PointedTopCat.{u}) : X ⟶ smashProduct X X :=
  Under.homMk (TopCat.ofHom ⟨fun x => SmashProduct.mk X.pt X.pt x x,
    continuous_quot_mk.comp (continuous_id.prodMk continuous_id)⟩) (by ext ⟨⟩; rfl)

def pairDiagonal (X : TopCat.{u}) (A B : Set X) :
    quotientPair X (A ∪ B) ⟶ smashProduct (quotientPair X A) (quotientPair X B) :=
  quotientPairMap (X := X) (TopCat.ofHom ⟨fun x => (x, x), continuous_id.prodMk continuous_id⟩)
    (A ∪ B) {p | p.1 ∈ A ∨ p.2 ∈ B} (fun _ hx => hx) ≫ pairSmash X X A B

end PointedTopCat

open PointedTopCat

namespace Bundle.ComplexKTheory

def gradedSpace (X : PointedTopCat.{u}) : ℤ → PointedTopCat.{u}
  | .ofNat k => (iteratedSuspension (k % 2)).obj X
  | .negSucc m => (iteratedSuspension (m + 1)).obj X

abbrev ReducedGraded (X : PointedTopCat.{u}) (n : ℤ) : Type _ := reduced (gradedSpace X n).pt

abbrev RelativeGraded (X : TopCat.{u}) (A : Set X) (n : ℤ) : Type _ :=
  ReducedGraded (quotientPair X A) n

abbrev ReducedTotal (X : PointedTopCat.{u}) : Type _ := ReducedGraded X 0 × ReducedGraded X 1

noncomputable def sphereCoord (s t : I) : OnePoint ℂ :=
  if 0 < (s : ℝ) ∧ (s : ℝ) < 1 ∧ 0 < (t : ℝ) ∧ (t : ℝ) < 1 then
    ((⟨(2 * s - 1) / (s * (1 - s)), (2 * t - 1) / (t * (1 - t))⟩ : ℂ) : OnePoint ℂ) else ∞

structure GradedExternalProduct (X Y : PointedTopCat.{u}) where
  tensor (m n : ℕ) :
    TensorProductData (((iteratedSuspension m).obj X).right × ((iteratedSuspension n).obj Y).right)
  external (m n : ℕ) :
    ReducedExternalProduct (tensor m n) ((iteratedSuspension m).obj X).pt
      ((iteratedSuspension n).obj Y).pt
  shuffle (m n : ℕ) : C(((iteratedSuspension (m + n)).obj (smashProduct X Y)).right,
    SmashProduct ((iteratedSuspension m).obj X).pt ((iteratedSuspension n).obj Y).pt)
  shuffle_mk (m n : ℕ) (x : X.right) (y : Y.right) (s : Fin (m + n) → I) :
    shuffle m n (suspensionMk (smashProduct X Y) (m + n) (SmashProduct.mk X.pt Y.pt x y) s) =
      SmashProduct.mk _ _ (suspensionMk X m x fun i => s (Fin.castAdd n i))
        (suspensionMk Y n y fun j => s (Fin.natAdd m j))
  mul (m n : ℕ) : reduced ((iteratedSuspension m).obj X).pt ⊗[ℤ]
    reduced ((iteratedSuspension n).obj Y).pt →ₗ[ℤ]
      reduced ((iteratedSuspension (m + n)).obj (smashProduct X Y)).pt
  mul_tmul (m n : ℕ) (a b) : (mul m n (a ⊗ₜ b) : ComplexKTheory _) =
    ComplexKTheory.pullback (shuffle m n) ((external m n).toLinearMap (a ⊗ₜ b))
  sphereTensor : TensorProductData (OnePoint ℂ × (smashProduct X Y).right)
  sphereExternal : ReducedExternalProduct sphereTensor ∞ (smashProduct X Y).pt
  sphere : C(((iteratedSuspension 2).obj (smashProduct X Y)).right,
    SmashProduct (∞ : OnePoint ℂ) (smashProduct X Y).pt)
  sphere_mk (z : (smashProduct X Y).right) (s : Fin 2 → I) :
    sphere (suspensionMk (smashProduct X Y) 2 z s) = SmashProduct.mk _ _ (sphereCoord (s 0) (s 1)) z
  unbott :
    reduced ((iteratedSuspension 2).obj (smashProduct X Y)).pt →+ reduced (smashProduct X Y).pt
  unbott_bott (a : reduced (smashProduct X Y).pt)
    (h : ComplexKTheory.pullback sphere (bottMap sphereExternal a) ∈ reduced _) :
    unbott ⟨_, h⟩ = a

noncomputable def GradedExternalProduct.totalMul {X Y : PointedTopCat.{u}}
    (P : GradedExternalProduct X Y) :
    ReducedTotal X ⊗[ℤ] ReducedTotal Y →ₗ[ℤ] ReducedTotal (smashProduct X Y) :=
  LinearMap.prod
    (P.mul 0 0 ∘ₗ TensorProduct.map (LinearMap.fst ℤ _ _) (LinearMap.fst ℤ _ _) +
      P.unbott.toIntLinearMap ∘ₗ P.mul 1 1 ∘ₗ
        TensorProduct.map (LinearMap.snd ℤ _ _) (LinearMap.snd ℤ _ _))
    (P.mul 0 1 ∘ₗ TensorProduct.map (LinearMap.fst ℤ _ _) (LinearMap.snd ℤ _ _) +
      P.mul 1 0 ∘ₗ TensorProduct.map (LinearMap.snd ℤ _ _) (LinearMap.fst ℤ _ _))

structure InducedProduct {X Y W : PointedTopCat.{u}} (P : GradedExternalProduct X Y)
    (f : W ⟶ smashProduct X Y) where
  mul : ReducedTotal X ⊗[ℤ] ReducedTotal Y →ₗ[ℤ] ReducedTotal W
  mul_fst (a b) : ((mul (a ⊗ₜ b)).1.1 : ComplexKTheory W.right) =
    ComplexKTheory.pullback f.right.hom (P.totalMul (a ⊗ₜ b)).1.1
  mul_snd (a b) : ((mul (a ⊗ₜ b)).2.1 : ComplexKTheory (suspension.obj W).right) =
    ComplexKTheory.pullback (suspension.map f).right.hom (P.totalMul (a ⊗ₜ b)).2.1

end Bundle.ComplexKTheory

structure ComplexKTheoryCohomology extends CohomologyTheory.{u} where
  periodic (n : ℤ) : A n ≅ A (n + 2)
  periodic_δ (n : ℤ) : δ n ≫ (periodic (n + 1)).hom =
    Functor.whiskerLeft (TopPair.proj₂.op ⋙ TopPair.incl.op) (periodic n).hom ≫ δ (n + 2) ≫
      eqToHom (by rw [show n + 2 + 1 = n + 1 + 2 by omega])
  comparison (X : PointedTopCat.{u}) [Topology.CWSpace X.right]
    [Topology.RelCWComplex.Finite (Set.univ : Set X.right)] (n : ℤ) :
    (A n).obj (op (TopPair.ofSubset ({X.pt} : Set X.right))) ≃+ ComplexKTheory.ReducedGraded X n
  comparison_natural (X Y : PointedTopCat.{u}) [Topology.CWSpace X.right]
    [Topology.RelCWComplex.Finite (Set.univ : Set X.right)] [Topology.CWSpace Y.right]
    [Topology.RelCWComplex.Finite (Set.univ : Set Y.right)] (f : X ⟶ Y)
    (g : TopPair.ofSubset ({X.pt} : Set X.right) ⟶ TopPair.ofSubset ({Y.pt} : Set Y.right))
    (hg : TopPair.Hom.fst g = f.right)
    (y : (A 0).obj (op (TopPair.ofSubset ({Y.pt} : Set Y.right)))) :
    (comparison X 0 (((A 0).map g.op).hom y)).1 =
      ComplexKTheory.pullback ((iteratedSuspension 0).map f).right.hom (comparison Y 0 y).1
