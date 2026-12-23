import Canon.AlgebraicGeometry.Group.FiniteFlat.Basic

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open scoped MonObj

namespace AlgebraicGeometry

open Scheme

variable {S : Scheme.{u}}

namespace GroupScheme.AlphaStructure

variable {G : Over S} [GrpObj G] {p m : ℕ} [Fact p.Prime]

/-- The coordinate `T ∈ Γ(G, O_G)` of an `α_{p^m}`-structure on `G`: the function to which the
universal point `𝟙 G` is sent. For `α_{p^m} = Spec O_S[T]/(T^{p^m})` it is the class of `T`
(`GroupScheme.alpha_coord_eq`), in line with the description of `α_{p^m}` in the source.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Example 7.1.7(3), p. 87.
Catalogue: nt-def-alpha-p-m-group-scheme. -/
def coord (a : GroupScheme.AlphaStructure G p m) : Γ(G.left, ⊤) :=
  (a.equiv G (𝟙 G)).1

/-- Every `T`-point of `G` is sent to the pullback of the coordinate along it.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Example 7.1.7(3), pdf p. 87.
Catalogue: nt-def-alpha-p-m-group-scheme. -/
theorem equiv_eq (a : GroupScheme.AlphaStructure G p m) {T : Over S} (x : T ⟶ G) :
    (a.equiv T x).1 = x.left.appTop.hom a.coord := by
  have h := a.naturality x (𝟙 G)
  rwa [Category.comp_id] at h

/-- The coordinate is a `p^m`-th root of zero.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Example 7.1.7(3), pdf p. 87.
Catalogue: nt-def-alpha-p-m-group-scheme. -/
theorem coord_pow (a : GroupScheme.AlphaStructure G p m) : a.coord ^ p ^ m = 0 :=
  (a.equiv G (𝟙 G)).2

/-- The unit point `1` of `G(T)` is sent to the zero function.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Example 7.1.7(3), pdf p. 87.
Catalogue: nt-def-alpha-p-m-group-scheme. -/
theorem equiv_one_val (a : GroupScheme.AlphaStructure G p m) (T : Over S) :
    (a.equiv T 1).1 = 0 := by
  have h := a.map_mul (1 : T ⟶ G) 1
  rw [mul_one] at h
  simpa using h

/-- The coordinate is primitive: `μ^* T = pr₁^* T + pr₂^* T` in `Γ(G ×_S G, O)`, i.e.
`Δ T = T ⊗ 1 + 1 ⊗ T`; the group law of `G` is addition of coordinates.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Example 7.1.7(3), pdf p. 87.
Catalogue: nt-def-alpha-p-m-group-scheme. -/
theorem coord_mul (a : GroupScheme.AlphaStructure G p m) :
    μ[G].left.appTop.hom a.coord =
      (fst G G).left.appTop.hom a.coord + (snd G G).left.appTop.hom a.coord := by
  rw [← a.equiv_eq, ← a.equiv_eq, ← a.equiv_eq, MonObj.mul_eq_mul]
  exact a.map_mul _ _

/-- The counit kills the coordinate: `η^* T = 0`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Example 7.1.7(3), pdf p. 87.
Catalogue: nt-def-alpha-p-m-group-scheme. -/
theorem coord_one (a : GroupScheme.AlphaStructure G p m) :
    η[G].left.appTop.hom a.coord = 0 := by
  rw [← a.equiv_eq, MonObj.one_eq_one]
  exact a.equiv_one_val _

/-- The antipode negates the coordinate: `ι^* T = -T`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Example 7.1.7(3), pdf p. 87.
Catalogue: nt-def-alpha-p-m-group-scheme. -/
theorem coord_inv (a : GroupScheme.AlphaStructure G p m) :
    ι[G].left.appTop.hom a.coord = -a.coord := by
  have h := a.map_mul (𝟙 G)⁻¹ (𝟙 G)
  rw [inv_mul_cancel, a.equiv_one_val, ← GrpObj.inv_eq_inv, a.equiv_eq] at h
  exact eq_neg_of_add_eq_zero_left h.symm

end GroupScheme.AlphaStructure

namespace GroupScheme

/-- The `α_{p^m}`-structure of the group scheme `α_{p^m}` over an `𝔽_p`-scheme `S`: a `T`-point of
`Spec_S O_S[X]/(X^{p^m})` is sent to the pullback `a ∈ Γ(T, O_T)` of `X`, `a^{p^m} = 0`, and the
group law of `α_{p^m}` becomes addition: the product of two points is sent to the sum of their
coordinates.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Example 7.1.7(3), p. 87.
Catalogue: nt-def-alpha-p-m-group-scheme. -/
noncomputable def alphaAdditiveStructure (S : Scheme.{u}) (p m : ℕ) [Fact p.Prime]
    (hp : (p : Γ(S, ⊤)) = 0) : AlphaStructure (alpha S p m hp).X p m where
  charP := hp
  equiv _ := ((alphaRepresentableBy S p m hp).homEquiv.trans Multiplicative.toAdd).trans
    (Equiv.subtypeEquivRight fun _ => Iff.rfl)
  map_mul {T} x y := congrArg (fun a => (Multiplicative.toAdd a).1)
    (((yonedaGrpObjIsoOfRepresentableBy _
      (alphaFunctor S p m hp ⋙ forget₂ CommGrpCat GrpCat)
      (alphaRepresentableBy S p m hp)).hom.app (Opposite.op T)).hom.map_mul x y)
  naturality φ x := congrArg (fun a => (Multiplicative.toAdd a).1)
    ((alphaRepresentableBy S p m hp).homEquiv_comp φ x)

/-- The coordinate of `α_{p^m}` is the class of `X` in `Γ(S, O_S)[X]/(X^{p^m})`, pulled back along
the projection `alphaObj S (p^m) ⟶ Spec Γ(S, O_S)[X]/(X^{p^m})` of the base change, as in the
source's description of the coordinate of `α_{p^m}`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Example 7.1.7(3), p. 87.
Catalogue: nt-def-alpha-p-m-group-scheme. -/
theorem alpha_coord_eq (S : Scheme.{u}) (p m : ℕ) [Fact p.Prime] (hp : (p : Γ(S, ⊤)) = 0) :
    (alphaAdditiveStructure S p m hp).coord =
      (pullback.fst (Spec.map (alphaCoordHom S (p ^ m))) S.toSpecΓ).appTop.hom
        ((ΓSpecIso _).inv.hom (AdjoinRoot.root (Polynomial.X ^ (p ^ m) : Polynomial Γ(S, ⊤)))) :=
  rfl

/-- The coordinate `X` of `α_{p^m} = Spec_S O_S[X]/(X^{p^m})` is primitive for the group law of
`GroupScheme.alpha`: `μ^* X = pr₁^* X + pr₂^* X`, i.e. `Δ X = X ⊗ 1 + 1 ⊗ X`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Example 7.1.7(3), pdf p. 87.
Catalogue: nt-def-alpha-p-m-group-scheme. -/
theorem alpha_coord_mul (S : Scheme.{u}) (p m : ℕ) [Fact p.Prime] (hp : (p : Γ(S, ⊤)) = 0) :
    μ[(alpha S p m hp).X].left.appTop.hom (alphaAdditiveStructure S p m hp).coord =
      (fst (alpha S p m hp).X (alpha S p m hp).X).left.appTop.hom
          (alphaAdditiveStructure S p m hp).coord +
        (snd (alpha S p m hp).X (alpha S p m hp).X).left.appTop.hom
          (alphaAdditiveStructure S p m hp).coord :=
  (alphaAdditiveStructure S p m hp).coord_mul

end GroupScheme

end AlgebraicGeometry
