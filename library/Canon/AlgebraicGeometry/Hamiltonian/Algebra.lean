/-
Affine Hamiltonian schemes for complex algebraic groups, as Hamiltonian Poisson algebras.
-/
import Canon.Lemmas.Hamiltonian.SymplecticProduct
import Canon.FurtherTheorems.MooreTachikawa.ScalingProduct

/-!
# Affine Hamiltonian schemes

An action of a finite product of groups is given by commuting actions of the factors, so that a
Hamiltonian algebra is indexed by a family of groups.

The morphisms of Moore and Tachikawa are the symplectic case `HamiltonianAlgebra G True`:
holomorphic symplectic varieties with a scaling action of `ℂ^×` that commutes with the groups.

## Main definitions

* `HamiltonianAlgebra G`: a Poisson algebra with a Hamiltonian action of the product of the
  groups of the family `G`.
* `HamiltonianAlgebra G True`: a symplectic one with a scaling action of `ℂ^×`.
* `HamiltonianAlgebra.Isomorphic`: isomorphism of Hamiltonian algebras.
* `HamiltonianAlgebra.prod X Y`: the product of two Hamiltonian algebras.
* `HamiltonianAlgebra.IsProduct`: a Hamiltonian algebra is the product of two others.
* `HamiltonianAlgebra.reindex`, `HamiltonianAlgebra.split`: relabelling of the factors.
-/

noncomputable section

open TensorProduct HopfAlgebra
open FurtherTheorems.MooreTachikawa (Scaling)

/-- A Hamiltonian algebra for a family of complex algebraic groups `G i`: the coordinate ring of
an affine Hamiltonian `(∏ᵢ G i)`-scheme, that is, a commutative Poisson `ℂ`-algebra with
Hamiltonian actions of the groups `G i` that commute with one another and leave one another's
comoment maps invariant.

In the symplectic case the scheme is a holomorphic symplectic variety with an action of `ℂ^×` that
scales the form with weight `-2` and commutes with the groups.  For two semisimple groups these are
the morphisms of Moore and Tachikawa (`HamiltonianAlgebra.bijective_morphism`).  Those with finitely
many symplectic leaves have composites over reductive groups
(`ComplementaryLemmas.Hamiltonian.exists_isSymplecticComposite`), others need not
(`HamiltonianAlgebra.exists_forall_not_isSymplecticComposite`).

See more: moore-tachikawa-2d-tqfts-whose p.5
See more: standard textbooks
Convention: `HamiltonianAlgebra G True` is the page's notion, for affine varieties; the default, outside its domain, leaves out the symplectic form and the scaling.
Convention: sources differ: the default is the wider notion of affine Hamiltonian Poisson schemes. Groups are any affine ones, a product acting by commuting factors. Varieties are reduced and may be singular, the form living on the smooth points. The comoment maps are data, invariant under the other factors and of the weight of the form, as those of the page's semisimple groups are by themselves. -/
structure HamiltonianAlgebra {ι : Type} (G : ι → ComplexAlgebraicGroup)
    (symplectic : Prop := False) where
  /-- The coordinate ring. -/
  carrier : Type
  [commRing : CommRing carrier]
  [algebra : Algebra ℂ carrier]
  /-- The Poisson bracket. -/
  poisson : PoissonAlgebra ℂ carrier
  /-- The Hamiltonian actions of the factors. -/
  action : ∀ i, HamiltonianAction poisson (G i)
  /-- The actions of different factors commute. -/
  act_comm : ∀ i j, i ≠ j → ∀ (g : (G i).Point) (h : (G j).Point) (x : carrier),
    (action i).act g ((action j).act h x) = (action j).act h ((action i).act g x)
  /-- The comoment map of a factor is invariant under the other factors. -/
  act_comoment : ∀ i j, i ≠ j → ∀ (g : (G i).Point) (ξ : (G j).LieAlg),
    (action i).act g ((action j).comoment ξ) = (action j).comoment ξ
  /-- The variety is holomorphic symplectic. -/
  isSymplectic : symplectic → poisson.IsHolomorphicSymplecticVariety := by exact False.elim
  /-- The action of `ℂ^×` that scales the symplectic form. -/
  scaling : symplectic → Scaling poisson := by exact False.elim
  /-- The scaling commutes with the groups. -/
  scale_act : ∀ (h : symplectic) i (t : LaurentPolynomial ℂ →ₐ[ℂ] ℂ) (g : (G i).Point)
    (x : carrier), (scaling h).act t ((action i).act g x) =
      (action i).act g ((scaling h).act t x) := by exact fun h ↦ h.elim
  /-- The comoment maps have the weight of the symplectic form. -/
  scale_comoment : ∀ (h : symplectic) i (t : LaurentPolynomial ℂ →ₐ[ℂ] ℂ) (ξ : (G i).LieAlg),
    (scaling h).act t ((action i).comoment ξ) =
      t (LaurentPolynomial.T 2) • (action i).comoment ξ := by exact fun h ↦ h.elim

namespace HamiltonianAlgebra

variable {ι : Type} {G : ι → ComplexAlgebraicGroup} {symplectic : Prop}

instance instCommRing (X : HamiltonianAlgebra G symplectic) : CommRing X.carrier := X.commRing

instance instAlgebra (X : HamiltonianAlgebra G symplectic) : Algebra ℂ X.carrier := X.algebra

/-- Two Hamiltonian algebras for the same family of groups are isomorphic when an algebra
isomorphism respects the brackets, commutes with the actions and intertwines the comoment maps.
In the symplectic case it commutes with the scalings as well; for two semisimple groups this
identifies morphisms as Moore and Tachikawa do (`HamiltonianAlgebra.isomorphic_iff_morphism`).

See more: moore-tachikawa-2d-tqfts-whose p.5
See more: standard textbooks
Convention: the comoment maps are part of the datum, being determined by the action only up to Casimir functions, so an isomorphism intertwines them, as it does by itself for the page's semisimple groups. In the default, wider case there is no `ℂ^×` action to commute with. -/
def Isomorphic (X Y : HamiltonianAlgebra G symplectic) : Prop :=
  ∃ e : X.carrier ≃ₐ[ℂ] Y.carrier,
    (∀ a b, e (X.poisson.bracket a b) = Y.poisson.bracket (e a) (e b)) ∧
    (∀ i g a, e ((X.action i).act g a) = (Y.action i).act g (e a)) ∧
    (∀ i ξ, e ((X.action i).comoment ξ) = (Y.action i).comoment ξ) ∧
    ∀ h t a, e ((X.scaling h).act t a) = (Y.scaling h).act t (e a)

/-- An isomorphism of Hamiltonian Poisson schemes. -/
theorem isomorphic_iff {X Y : HamiltonianAlgebra G} :
    X.Isomorphic Y ↔ ∃ e : X.carrier ≃ₐ[ℂ] Y.carrier,
      (∀ a b, e (X.poisson.bracket a b) = Y.poisson.bracket (e a) (e b)) ∧
      (∀ i g a, e ((X.action i).act g a) = (Y.action i).act g (e a)) ∧
      ∀ i ξ, e ((X.action i).comoment ξ) = (Y.action i).comoment ξ :=
  exists_congr fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_iff_left fun h ↦ h.elim

/-- The Hamiltonian algebra with its factors relabelled along a bijection. -/
def reindex {ι' : Type} (X : HamiltonianAlgebra G symplectic) (e : ι' ≃ ι) :
    HamiltonianAlgebra (fun i ↦ G (e i)) symplectic where
  carrier := X.carrier
  poisson := X.poisson
  action i := X.action (e i)
  act_comm i j hij := X.act_comm (e i) (e j) (e.injective.ne hij)
  act_comoment i j hij := X.act_comoment (e i) (e j) (e.injective.ne hij)
  isSymplectic := X.isSymplectic
  scaling := X.scaling
  scale_act h i := X.scale_act h (e i)
  scale_comoment h i := X.scale_comoment h (e i)

/-- A Hamiltonian algebra for powers of one group, indexed by a sum of two index types, seen as
one for the two families of its incoming and of its outgoing factors. -/
def split {H : ComplexAlgebraicGroup} {κ : Type}
    (X : HamiltonianAlgebra (fun _ : ι ⊕ κ ↦ H) symplectic) :
    HamiltonianAlgebra (Sum.elim (fun _ : ι ↦ H) (fun _ : κ ↦ H)) symplectic where
  carrier := X.carrier
  poisson := X.poisson
  action
    | .inl i => X.action (.inl i)
    | .inr k => X.action (.inr k)
  act_comm
    | .inl i, .inl j, h => X.act_comm (.inl i) (.inl j) h
    | .inl i, .inr j, h => X.act_comm (.inl i) (.inr j) h
    | .inr i, .inl j, h => X.act_comm (.inr i) (.inl j) h
    | .inr i, .inr j, h => X.act_comm (.inr i) (.inr j) h
  act_comoment
    | .inl i, .inl j, h => X.act_comoment (.inl i) (.inl j) h
    | .inl i, .inr j, h => X.act_comoment (.inl i) (.inr j) h
    | .inr i, .inl j, h => X.act_comoment (.inr i) (.inl j) h
    | .inr i, .inr j, h => X.act_comoment (.inr i) (.inr j) h
  isSymplectic := X.isSymplectic
  scaling := X.scaling
  scale_act
    | h, .inl i => X.scale_act h (.inl i)
    | h, .inr k => X.scale_act h (.inr k)
  scale_comoment
    | h, .inl i => X.scale_comoment h (.inl i)
    | h, .inr k => X.scale_comoment h (.inr k)

/-- The product of a Hamiltonian algebra `X` for the family `H` and one `Y` for the family `K`: the
coordinate ring `ℂ[X] ⊗ ℂ[Y]` of the product scheme with the bracket of the product, a Hamiltonian
algebra for the two families together, each group acting on its own factor with its comoment
map.  When `H` lists a source and a target of `X`, and `K` those of `Y`, the source of the product
is the product of the sources and its target that of the targets.  In the symplectic case `ℂ^×`
scales both factors.  A Hamiltonian algebra for two groups is a Poisson algebra with a Hamiltonian
action of their product (`HamiltonianAlgebra.bijective_productAction`), so the two families side by
side stand for the product groups of the source.  It is recognised by its two projections, functions
pulled back from different factors commuting: `HamiltonianAlgebra.isomorphic_prod_iff`.

See more: moore-tachikawa-2d-tqfts-whose p.6
See more: standard textbooks
Convention: in the default, wider case this is the product of the underlying Hamiltonian Poisson schemes, without scaling; a product of groups is the family of its factors, so the two families are put side by side. -/
def prod {κ : Type} {K : κ → ComplexAlgebraicGroup} (X : HamiltonianAlgebra G symplectic)
    (Y : HamiltonianAlgebra K symplectic) : HamiltonianAlgebra (Sum.elim G K) symplectic where
  carrier := X.carrier ⊗[ℂ] Y.carrier
  poisson := X.poisson.tensorProduct Y.poisson
  action
    | .inl i => (X.action i).extendLeft Y.poisson
    | .inr j => (Y.action j).extendRight X.poisson
  act_comm s t hst g h u := by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul x y =>
      match s, t, hst, g, h with
      | .inl i, .inl j, hst, g, h =>
        exact (congrArg ((X.action i).extendLeft Y.poisson |>.act g)
          (HamiltonianAction.act_extendLeft (X.action j) h x y)).trans
          ((HamiltonianAction.act_extendLeft (X.action i) g _ y).trans
            ((congrArg (· ⊗ₜ[ℂ] y) (X.act_comm i j (fun e ↦ hst (congrArg _ e)) g h x)).trans
              ((congrArg ((X.action j).extendLeft Y.poisson |>.act h)
                (HamiltonianAction.act_extendLeft (X.action i) g x y)).trans
                (HamiltonianAction.act_extendLeft (X.action j) h _ y)).symm))
      | .inl i, .inr j, _, g, h =>
        exact (congrArg ((X.action i).extendLeft Y.poisson |>.act g)
          (HamiltonianAction.act_extendRight (Y.action j) h x y)).trans
          ((HamiltonianAction.act_extendLeft (X.action i) g x _).trans
            ((congrArg ((Y.action j).extendRight X.poisson |>.act h)
              (HamiltonianAction.act_extendLeft (X.action i) g x y)).trans
              (HamiltonianAction.act_extendRight (Y.action j) h _ y)).symm)
      | .inr i, .inl j, _, g, h =>
        exact (congrArg ((Y.action i).extendRight X.poisson |>.act g)
          (HamiltonianAction.act_extendLeft (X.action j) h x y)).trans
          ((HamiltonianAction.act_extendRight (Y.action i) g _ y).trans
            ((congrArg ((X.action j).extendLeft Y.poisson |>.act h)
              (HamiltonianAction.act_extendRight (Y.action i) g x y)).trans
              (HamiltonianAction.act_extendLeft (X.action j) h x _)).symm)
      | .inr i, .inr j, hst, g, h =>
        exact (congrArg ((Y.action i).extendRight X.poisson |>.act g)
          (HamiltonianAction.act_extendRight (Y.action j) h x y)).trans
          ((HamiltonianAction.act_extendRight (Y.action i) g x _).trans
            ((congrArg (x ⊗ₜ[ℂ] ·) (Y.act_comm i j (fun e ↦ hst (congrArg _ e)) g h y)).trans
              ((congrArg ((Y.action j).extendRight X.poisson |>.act h)
                (HamiltonianAction.act_extendRight (Y.action i) g x y)).trans
                (HamiltonianAction.act_extendRight (Y.action j) h x _)).symm))
  act_comoment
    | .inl i, .inl j, h, g, ξ =>
      (HamiltonianAction.act_extendLeft (X.action i) g ((X.action j).comoment ξ) 1).trans
        (congrArg (· ⊗ₜ[ℂ] (1 : Y.carrier)) (X.act_comoment i j (fun e ↦ h (congrArg _ e)) g ξ))
    | .inl i, .inr j, _, g, ξ =>
      (HamiltonianAction.act_extendLeft (X.action i) g 1 ((Y.action j).comoment ξ)).trans
        (congrArg (· ⊗ₜ[ℂ] (Y.action j).comoment ξ) (map_one ((X.action i).act g)))
    | .inr i, .inl j, _, g, ξ =>
      (HamiltonianAction.act_extendRight (Y.action i) g ((X.action j).comoment ξ) 1).trans
        (congrArg ((X.action j).comoment ξ ⊗ₜ[ℂ] ·) (map_one ((Y.action i).act g)))
    | .inr i, .inr j, h, g, ξ =>
      (HamiltonianAction.act_extendRight (Y.action i) g 1 ((Y.action j).comoment ξ)).trans
        (congrArg ((1 : X.carrier) ⊗ₜ[ℂ] ·) (Y.act_comoment i j (fun e ↦ h (congrArg _ e)) g ξ))
  isSymplectic h := (X.isSymplectic h).tensorProduct (Y.isSymplectic h)
  scaling h := (X.scaling h).prod (Y.scaling h)
  scale_act h s t g u := by
    rw [Scaling.prod_act]
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul x y =>
      match s, g with
      | .inl i, g =>
        exact (congrArg (Algebra.TensorProduct.map ((X.scaling h).act t) ((Y.scaling h).act t))
          (HamiltonianAction.act_extendLeft (X.action i) g x y)).trans
          ((congrArg (· ⊗ₜ[ℂ] (Y.scaling h).act t y) (X.scale_act h i t g x)).trans
            (HamiltonianAction.act_extendLeft (X.action i) g _ _).symm)
      | .inr j, g =>
        exact (congrArg (Algebra.TensorProduct.map ((X.scaling h).act t) ((Y.scaling h).act t))
          (HamiltonianAction.act_extendRight (Y.action j) g x y)).trans
          ((congrArg ((X.scaling h).act t x ⊗ₜ[ℂ] ·) (Y.scale_act h j t g y)).trans
            (HamiltonianAction.act_extendRight (Y.action j) g _ _).symm)
  scale_comoment h s t ξ := by
    rw [Scaling.prod_act]
    match s, ξ with
    | .inl i, ξ =>
      exact (congrArg₂ (· ⊗ₜ[ℂ] ·) (X.scale_comoment h i t ξ)
        (map_one ((Y.scaling h).act t))).trans (smul_tmul' _ _ _)
    | .inr j, ξ =>
      exact (congrArg₂ (· ⊗ₜ[ℂ] ·) (map_one ((X.scaling h).act t))
        (Y.scale_comoment h j t ξ)).trans (tmul_smul _ _ _)

/-- The Hamiltonian algebra `Z` is the product of `X` and `Y`, their groups being placed among those
of `Z` along `p` and `q`: an isomorphism from `X.prod Y` to `Z` respects the brackets, the actions
and the comoment maps, the factors of `X` going by `p` and those of `Y` by `q`, and in the
symplectic case the scalings.  This is the monoidal product of morphisms, up to the identification
of morphisms by isomorphism. On the products `x ⊗ y` of functions it is written out in
`HamiltonianAlgebra.isProduct_iff_tmul`.

See more: moore-tachikawa-2d-tqfts-whose p.6
See more: standard textbooks
Convention: in the default, wider case this is about the underlying Hamiltonian Poisson schemes of morphisms, without scaling; morphisms being isomorphism classes, being the product is being isomorphic to it; sources and targets are remembered by the indices `p` and `q`. -/
def IsProduct {κ α : Type} {K : α → ComplexAlgebraicGroup} {p : ι → α} {q : κ → α}
    (X : HamiltonianAlgebra (fun i ↦ K (p i)) symplectic)
    (Y : HamiltonianAlgebra (fun j ↦ K (q j)) symplectic) (Z : HamiltonianAlgebra K symplectic) :
    Prop :=
  Function.Bijective (Sum.elim p q) ∧
    ∃ e : (X.prod Y).carrier ≃ₐ[ℂ] Z.carrier,
      (∀ u v, e ((X.prod Y).poisson.bracket u v) = Z.poisson.bracket (e u) (e v)) ∧
      (∀ i g u, e (((X.prod Y).action (.inl i)).act g u) = (Z.action (p i)).act g (e u)) ∧
      (∀ j g u, e (((X.prod Y).action (.inr j)).act g u) = (Z.action (q j)).act g (e u)) ∧
      (∀ i ξ, e (((X.prod Y).action (.inl i)).comoment ξ) = (Z.action (p i)).comoment ξ) ∧
      (∀ j ξ, e (((X.prod Y).action (.inr j)).comoment ξ) = (Z.action (q j)).comoment ξ) ∧
      ∀ h t u, e (((X.prod Y).scaling h).act t u) = (Z.scaling h).act t (e u)

/-- A product of Hamiltonian Poisson schemes on pure tensors: an algebra isomorphism from
`ℂ[X] ⊗ ℂ[Y]` that respects the bracket and carries the actions and comoment maps of the two factors
to those of `Z`. -/
theorem isProduct_iff_tmul {κ α : Type} {K : α → ComplexAlgebraicGroup} {p : ι → α} {q : κ → α}
    {X : HamiltonianAlgebra fun i ↦ K (p i)} {Y : HamiltonianAlgebra fun j ↦ K (q j)}
    {Z : HamiltonianAlgebra K} :
    X.IsProduct Y Z ↔ Function.Bijective (Sum.elim p q) ∧
      ∃ e : X.carrier ⊗[ℂ] Y.carrier ≃ₐ[ℂ] Z.carrier,
        (∀ u v, e ((X.poisson.tensorProduct Y.poisson).bracket u v) =
          Z.poisson.bracket (e u) (e v)) ∧
        (∀ i g a b, e ((X.action i).act g a ⊗ₜ b) = (Z.action (p i)).act g (e (a ⊗ₜ b))) ∧
        (∀ j g a b, e (a ⊗ₜ (Y.action j).act g b) = (Z.action (q j)).act g (e (a ⊗ₜ b))) ∧
        (∀ i ξ, e ((X.action i).comoment ξ ⊗ₜ 1) = (Z.action (p i)).comoment ξ) ∧
        ∀ j ξ, e (1 ⊗ₜ (Y.action j).comoment ξ) = (Z.action (q j)).comoment ξ := by
  constructor
  · rintro ⟨hpq, e, hb, hl, hr, hμ, hν, -⟩
    exact ⟨hpq, e, hb,
      fun i g a b ↦ (congrArg e (HamiltonianAction.act_extendLeft (X.action i) g a b)).symm.trans
        (hl i g (a ⊗ₜ b)),
      fun j g a b ↦ (congrArg e (HamiltonianAction.act_extendRight (Y.action j) g a b)).symm.trans
        (hr j g (a ⊗ₜ b)), hμ, hν⟩
  · rintro ⟨hpq, e, hb, hl, hr, hμ, hν⟩
    have hl' : ∀ i g (u : X.carrier ⊗[ℂ] Y.carrier),
        e (((X.action i).extendLeft Y.poisson).act g u) = (Z.action (p i)).act g (e u) := by
      intro i g u
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add, hu, hv]
      | tmul a b => rw [HamiltonianAction.act_extendLeft, hl]
    have hr' : ∀ j g (u : X.carrier ⊗[ℂ] Y.carrier),
        e (((Y.action j).extendRight X.poisson).act g u) = (Z.action (q j)).act g (e u) := by
      intro j g u
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add, hu, hv]
      | tmul a b => rw [HamiltonianAction.act_extendRight, hr]
    exact ⟨hpq, e, hb, hl', hr', hμ, hν, fun h ↦ h.elim⟩

end HamiltonianAlgebra

end
