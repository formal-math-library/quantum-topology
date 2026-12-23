import Canon.RingTheory.FormalGroup.OneDimensional
import Canon.RingTheory.HopfAlgebra.Divisible
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.CategoryTheory.Yoneda
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
import Mathlib.RingTheory.MvPowerSeries.Trunc
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

noncomputable section
universe u

open CategoryTheory TensorProduct WithConv
namespace AlgebraicGeometry
variable {R : Type u} [CommRing R]
/-- The `n`-torsion functor `G[n] : A ↦ Hom(ℤ/n, G(A)) = {x ∈ G(A) | n x = 0}` of a functor
`G : CAlg_R → Ab`, with `G[n](f) = G(f) ∘ -`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Definition 3.1.1.
See more: Hazewinkel, Formal Groups and Applications, (B.2.1) p-divisible groups, unnumbered
definition.
See more: Behrens, Topological modular and automorphic forms, Definition 1.7.1.
Catalogue: ht-def-p-divisible-group. -/
def PDivisibleGroup.torsion (G : CommAlgCat.{u} R ⥤ AddCommGrpCat.{u}) (n : ℕ) :
    CommAlgCat.{u} R ⥤ AddCommGrpCat.{u} where
  obj A := AddCommGrpCat.of (ZMod n →+ G.obj A)
  map f := AddCommGrpCat.ofHom (AddMonoidHom.compHom (G.map f).hom)
  map_id A := by ext φ m; exact congrArg (fun g => g.hom (φ m)) (G.map_id A)
  map_comp f g := by ext φ m; exact congrArg (fun k => k.hom (φ m)) (G.map_comp f g)

/-- The inclusion `G[m] ⊆ G[n]` for `m ∣ n`: `φ ↦ φ ∘ (ℤ/n → ℤ/m)`.
See more: Behrens, Topological modular and automorphic forms, p. 33, prose.
Catalogue: ht-def-trivializable-p-divisible-group. -/
def PDivisibleGroup.torsionInclusion (G : CommAlgCat.{u} R ⥤ AddCommGrpCat.{u}) {m n : ℕ}
    (hmn : m ∣ n) : torsion G m ⟶ torsion G n where
  app _ := AddCommGrpCat.ofHom
    { toFun := fun φ => φ.comp (ZMod.castHom hmn (ZMod m)).toAddMonoidHom
      map_zero' := AddMonoidHom.zero_comp _
      map_add' := fun φ ψ => AddMonoidHom.add_comp φ ψ _ }
  naturality _ _ _ := rfl

/-- A *p-divisible group of height `h`* over `R`: a functor `G : CAlg_R → Ab` such that (a) each
`G[p^t]` is corepresented by a finite flat `R`-algebra `B_t` of constant rank `p^{ht}`; (b) `p`
acts locally nilpotently on each `G(A)`; (c) `p : G → G` is an fpqc epimorphism.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Definition 3.1.1.
See more: Hazewinkel, Formal Groups and Applications, (B.2.1) p-divisible groups, unnumbered
definition.
See more: Behrens, Topological modular and automorphic forms, Definition 1.7.1.
Catalogue: ht-def-p-divisible-group. -/
structure PDivisibleGroup (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime] (h : ℕ) where
  /-- The functor `G : CAlg_R → Ab`. -/
  toFunctor : CommAlgCat.{u} R ⥤ AddCommGrpCat.{u}
  /-- The algebra `B_t` corepresenting `G[p^t]`. -/
  torsionAlgebra : ℕ → CommAlgCat.{u} R
  /-- (a) `G[p^t] ≅ Alg_R(B_t, -)` as set-valued functors. -/
  torsionIso (t : ℕ) : PDivisibleGroup.torsion toFunctor (p ^ t) ⋙ forget AddCommGrpCat ≅
    coyoneda.obj (Opposite.op (torsionAlgebra t))
  /-- (a) `B_t` is a finite `R`-module. -/
  finite (t : ℕ) : Module.Finite R (torsionAlgebra t)
  /-- (a) `B_t` is a projective `R`-module. -/
  projective (t : ℕ) : Module.Projective R (torsionAlgebra t)
  /-- (a) `B_t` has constant rank `p^{ht}`. -/
  rankAtStalk_eq (t : ℕ) : Module.rankAtStalk (R := R) (torsionAlgebra t) = fun _ => p ^ (h * t)
  /-- (b) Every point of `G(A)` is killed by some `p^t`. -/
  exists_pow_smul_eq_zero (A : CommAlgCat.{u} R) (x : toFunctor.obj A) : ∃ t : ℕ, p ^ t • x = 0
  /-- (c) Every point of `G(A)` is divisible by `p` after a faithfully flat extension. -/
  exists_smul_eq_map (A : CommAlgCat.{u} R) (x : toFunctor.obj A) :
    ∃ (B : CommAlgCat.{u} R) (f : A ⟶ B), f.hom.toRingHom.FaithfullyFlat ∧
      ∃ y : toFunctor.obj B, p • y = (toFunctor.map f).hom x

/-- The Frobenius kernel of `ε : B → R` has rank `p^d`: `B_0 ⧸ (x^p : x ∈ ker ε_0)`,
`B_0 = R/p ⊗ B`, the algebra of `G_0[F]` (`F` the relative Frobenius of `Spec B_0`), has rank
`p^d` over `R/p`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 3.1.9.
Catalogue: ht-def-dimension-of-a-p-divisible-group-2. -/
def _root_.AlgHom.HasFrobeniusKernelDim (p : ℕ) {B : Type u} [CommRing B] [Algebra R B]
    (ε : B →ₐ[R] R) (d : ℕ) : Prop :=
  Module.rankAtStalk (R := R ⧸ Ideal.span {(p : R)}) (((R ⧸ Ideal.span {(p : R)}) ⊗[R] B) ⧸
    Ideal.span ((· ^ p) '' SetLike.coe (RingHom.ker ((Algebra.TensorProduct.rid R
      (R ⧸ Ideal.span {(p : R)}) (R ⧸ Ideal.span {(p : R)})).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id _ _) ε))))) = fun _ => p ^ d

namespace PDivisibleGroup
variable {p : ℕ} [Fact p.Prime] {h : ℕ} (G : PDivisibleGroup R p h)
/-- The augmentation `ε_t : B_t → R`, the unit section `0 ∈ G[p^t](R)`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 3.1.9.
Catalogue: ht-def-dimension-of-a-p-divisible-group-2. -/
def counit (t : ℕ) : G.torsionAlgebra t ⟶ CommAlgCat.of R R :=
  (G.torsionIso t).hom.app _ (0 : ZMod (p ^ t) →+ G.toFunctor.obj (CommAlgCat.of R R))

/-- `G` has *dimension `d`*: `G_0[F] ⊆ G_0[p]` has rank `p^d` over `R/p` (also Behrens's).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 3.1.9.
Catalogue: ht-def-dimension-of-a-p-divisible-group-2. -/
def HasDimension (d : ℕ) : Prop := AlgHom.HasFrobeniusKernelDim p (G.counit 1).hom d

/-- The map `B_{t+1} → B_t` corepresenting the inclusion `G[p^t] ⊆ G[p^{t+1}]` (Yoneda).
See more: Behrens, Topological modular and automorphic forms, p. 33, prose.
Catalogue: ht-def-trivializable-p-divisible-group. -/
def transition (t : ℕ) : G.torsionAlgebra (t + 1) ⟶ G.torsionAlgebra t :=
  (G.torsionIso (t + 1)).hom.app _ (((torsionInclusion G.toFunctor
    (pow_dvd_pow p t.le_succ)).app _).hom ((G.torsionIso t).inv.app _ (𝟙 (G.torsionAlgebra t))))

/-- The map `ω_{G[p^{t+1}]} → ω_{G[p^t]}` of cotangent spaces `I/I²` at the unit section.
See more: Behrens, Topological modular and automorphic forms, p. 33, prose.
Catalogue: ht-def-trivializable-p-divisible-group. -/
def cotangentTransition (t : ℕ) : (RingHom.ker (G.counit (t + 1)).hom).Cotangent →ₗ[R]
    (RingHom.ker (G.counit t).hom).Cotangent :=
  Ideal.mapCotangent _ _ (G.transition t).hom fun x hx => by
    have key : G.transition t ≫ G.counit t = G.counit (t + 1) := by
      change (coyoneda.obj _).map (G.counit t) (G.transition t) = _
      rw [transition, ← NatTrans.naturality_apply]
      rw [show (torsion G.toFunctor (p ^ (t + 1)) ⋙ forget AddCommGrpCat).map (G.counit t)
          (((torsionInclusion G.toFunctor (pow_dvd_pow p t.le_succ)).app _).hom
            ((G.torsionIso t).inv.app _ (𝟙 (G.torsionAlgebra t)))) = 0 from ?_]
      · rfl
      change ((torsionInclusion G.toFunctor (pow_dvd_pow p t.le_succ)).app _).hom
        ((torsion G.toFunctor (p ^ t) ⋙ forget AddCommGrpCat).map (G.counit t)
          ((G.torsionIso t).inv.app _ (𝟙 (G.torsionAlgebra t)))) = 0
      rw [← NatTrans.naturality_apply, show (coyoneda.obj (Opposite.op (G.torsionAlgebra t))).map
        (G.counit t) (𝟙 _) = G.counit t from Category.id_comp (G.counit t), counit]
      exact (congrArg ((torsionInclusion G.toFunctor (pow_dvd_pow p t.le_succ)).app _).hom
        (types_congr_hom ((G.torsionIso t).hom_inv_id_app _)
          (0 : ZMod (p ^ t) →+ G.toFunctor.obj (CommAlgCat.of R R)))).trans (map_zero _)
    change (G.counit t).hom ((G.transition t).hom x) = 0
    rw [← CommAlgCat.comp_apply, key]
    exact hx

/-- `ω_G = lim_t ω_{G[p^t]}` (compatible families), `T₀*(F_G)` when `R` is p-complete.
See more: Behrens, Topological modular and automorphic forms, p. 33, prose.
Catalogue: ht-def-trivializable-p-divisible-group. -/
def cotangentSpace : Submodule R (∀ t, (RingHom.ker (G.counit t).hom).Cotangent) where
  carrier := {x | ∀ t, G.cotangentTransition t (x (t + 1)) = x t}
  add_mem' {x y} hx hy := by intro t; simp only [Pi.add_apply, map_add, hx t, hy t]
  zero_mem' := by intro t; simp only [Pi.zero_apply, map_zero]
  smul_mem' c x hx := by intro t; simp only [Pi.smul_apply, map_smul, hx t]

/-- `G` is *trivializable*: the line bundle `T₀*(F_G) = ω_G` is trivial, `ω_G ≅ R`.
See more: Behrens, Topological modular and automorphic forms, p. 33, prose.
Catalogue: ht-def-trivializable-p-divisible-group. -/
def IsTrivializable : Prop := Nonempty (G.cotangentSpace ≃ₗ[R] R)
end PDivisibleGroup

/-- A *truncated p-divisible group of height `h`, level `t`*, as its finite flat cocommutative Hopf
algebra: (a) rank `p^{ht}`; (b) `[p^t] = 0`; (c) `G(κ) ≅ (ℤ/p^t)^h`, `κ = κ̄` of characteristic
`≠ p`; (d) `rank G_κ[F] · rank G_κ[V] = p^h`, `κ` perfect of characteristic `p`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Definition 3.1.3.
Catalogue: ht-def-truncated-barsotti-tate-group. -/
structure TruncatedBarsottiTateGroup (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime]
    (h t : ℕ) where
  /-- The Hopf algebra `H` with `G = Spec H`. -/
  carrier : Type u
  /-- The ring structure of `H`. -/
  [commRing : CommRing carrier]
  /-- The Hopf algebra structure of `H` over `R`. -/
  [hopfAlgebra : HopfAlgebra R carrier]
  /-- `H` is cocommutative (`G` is commutative). -/
  [isCocomm : Coalgebra.IsCocomm R carrier]
  /-- `H` is a finite `R`-module. -/
  [finite : Module.Finite R carrier]
  /-- `H` is a projective `R`-module. -/
  [projective : Module.Projective R carrier]
  /-- (a) `H` has constant rank `p^{ht}`. -/
  rankAtStalk_eq : Module.rankAtStalk (R := R) carrier = fun _ => p ^ (h * t)
  /-- (b) `[p^t] = 0`: the identity has convolution order dividing `p^t`. -/
  pow_eq_one : toConv (AlgHom.id R carrier) ^ (p ^ t) = 1
  /-- (c) `G(κ) ≅ (ℤ/p^t)^h` for `κ` algebraically closed with `p ≠ 0` in `κ`. -/
  points (κ : Type u) [Field κ] [IsAlgClosed κ] [Algebra R κ] : (p : κ) ≠ 0 →
    Nonempty (WithConv (carrier →ₐ[R] κ) ≃* Multiplicative (Fin h → ZMod (p ^ t)))
  /-- (d) `rank G_κ[F] · rank G_κ[V] = p^h` for `κ` perfect of characteristic `p`. -/
  frobenius_verschiebung (κ : Type u) [Field κ] [CharP κ p] [PerfectRing κ p] [Algebra R κ]
    (V : HopfAlgebra.Verschiebung κ p (κ ⊗[R] carrier)) :
    let I : Set (κ ⊗[R] carrier) := RingHom.ker (Bialgebra.counitAlgHom κ (κ ⊗[R] carrier))
    Module.finrank κ ((κ ⊗[R] carrier) ⧸ Ideal.span ((· ^ p) '' I)) * Module.finrank κ
      (HopfAlgebra.FrobeniusTwist κ p (κ ⊗[R] carrier) ⧸ Ideal.span (V.toBialgHom '' I)) = p ^ h

attribute [instance] TruncatedBarsottiTateGroup.commRing TruncatedBarsottiTateGroup.hopfAlgebra
  TruncatedBarsottiTateGroup.isCocomm TruncatedBarsottiTateGroup.finite
  TruncatedBarsottiTateGroup.projective

/-- A truncated p-divisible group `G = Spec H` has *dimension `d`*: `G_0[F]` has rank `p^d`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 3.1.9.
Catalogue: ht-def-dimension-of-a-p-divisible-group-2. -/
def TruncatedBarsottiTateGroup.HasDimension {p : ℕ} [Fact p.Prime] {h t : ℕ}
    (G : TruncatedBarsottiTateGroup R p h t) (d : ℕ) : Prop :=
  AlgHom.HasFrobeniusKernelDim p (Bialgebra.counitAlgHom R G.carrier) d
end AlgebraicGeometry
namespace MvFormalGroup
variable {R : Type u} [CommRing R] {m : ℕ}
/-- The algebra `R[[X]]/J_t`, `J_t` generated by the `m` components of `[p^t]_F(X)`.
See more: Hazewinkel, Formal Groups and Applications, §B.2.1, unnumbered.
Catalogue: ht-con-p-divisible-group-associated-to-a-finite-height-formal-group. -/
abbrev pPowTorsionAlgebra (F : MvFormalGroup R m) (p t : ℕ) : Type u :=
  MvPowerSeries (Fin m) R ⧸ Ideal.span (Set.range (F.nsmulSeries (p ^ t)))

/-- The p-divisible group `F(p)` of a formal group law `F` over a complete local noetherian ring:
`B_t ≅ R[[X]]/J_t`; where `𝔪` is nilpotent, coordinates `a, b` (`aⱼᵏ = bⱼᵏ = 0`) add to `F(a, b)`;
the levels are glued by the canonical closed immersions `Spec R[[X]]/J_t ↪ Spec R[[X]]/J_{t+1}`.
See more: Hazewinkel, Formal Groups and Applications, §B.2.1, unnumbered.
Catalogue: ht-con-p-divisible-group-associated-to-a-finite-height-formal-group. -/
structure AssociatedPDivisibleGroup [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] (F : MvFormalGroup R m) (p : ℕ)
    [Fact p.Prime] (h : ℕ) extends AlgebraicGeometry.PDivisibleGroup R p h where
  /-- `B_t ≅ R[[X]]/J_t`. -/
  algEquiv (t : ℕ) : torsionAlgebra t ≃ₐ[R] F.pPowTorsionAlgebra p t
  /-- Where `𝔪` is nilpotent, points with coordinates `a, b` (`aⱼᵏ = bⱼᵏ = 0`) add to `F(a, b)`. -/
  add_coord (t : ℕ) (A : CommAlgCat.{u} R) (k : ℕ) (x y : ZMod (p ^ t) →+ toFunctor.obj A) :
    IsNilpotent ((IsLocalRing.maximalIdeal R).map (algebraMap R A)) →
    let c : (ZMod (p ^ t) →+ toFunctor.obj A) → Fin m → A := fun z j =>
      ((torsionIso t).hom.app A z).hom ((algEquiv t).symm (Ideal.Quotient.mk _ (MvPowerSeries.X j)))
    (∀ j, c x j ^ k = 0 ∧ c y j ^ k = 0) → ∀ i, c (x + y) i =
      MvPolynomial.aeval (fun q : Fin 2 × Fin m => ![c x, c y] q.1 q.2)
        (MvPowerSeries.trunc' R (Finsupp.equivFunOnFinite.symm fun _ => k) (F.toFun i))
  /-- The inclusion `G[p^t] ⊆ G[p^{t+1}]` preserves the coordinates `X_j`: in the charts
  `algEquiv` it is the canonical closed immersion `Spec R[[X]]/J_t ↪ Spec R[[X]]/J_{t+1}`. -/
  coord_torsionInclusion (t : ℕ) (A : CommAlgCat.{u} R) (z : ZMod (p ^ t) →+ toFunctor.obj A)
    (j : Fin m) : ((torsionIso (t + 1)).hom.app A
      (((AlgebraicGeometry.PDivisibleGroup.torsionInclusion toFunctor
        (pow_dvd_pow p t.le_succ)).app A).hom z)).hom
          ((algEquiv (t + 1)).symm (Ideal.Quotient.mk _ (MvPowerSeries.X j))) =
      ((torsionIso t).hom.app A z).hom ((algEquiv t).symm (Ideal.Quotient.mk _ (MvPowerSeries.X j)))
end MvFormalGroup
