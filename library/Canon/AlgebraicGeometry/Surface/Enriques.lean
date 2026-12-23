import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.CategoryTheory.Monoidal.Grp

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

namespace AlgebraicGeometry

namespace Scheme.Hom

/-- `π : P ⟶ X` with the involution `σ` is a `ℤ/2ℤ`-torsor: `σ` is an involution over `X`, `π` is
étale and surjective, and the action map `ℤ/2 × P = P ⨿ P ⟶ P ×_X P`, `(id, id) ⊔ (id, σ)`, is
an isomorphism (the action is free and transitive on fibres). The K3 double cover `S̃ ⟶ S` of a
singular Enriques surface is the example.

See more: Bhatt–Morrow–Scholze, Integral p-adic Hodge theory, §2.1, unnumbered (prose, p. 13).
Catalogue: nt-def-singular-enriques-surface. -/
structure IsZModTwoTorsor {P X : Scheme.{u}} (π : P ⟶ X) (σ : P ⟶ P) : Prop where
  /-- `σ` is a map over `X`. -/
  comp_eq : σ ≫ π = π
  /-- `σ` is an involution. -/
  involutive : σ ≫ σ = 𝟙 P
  /-- `π` is étale. -/
  etale : Etale π
  /-- `π` is surjective. -/
  surjective : Surjective π
  /-- The action map `P ⨿ P ⟶ P ×_X P`, `(id, id) ⊔ (id, σ)`, is an isomorphism. -/
  isIso : IsIso (coprod.desc (pullback.lift (𝟙 P) (𝟙 P) rfl)
    (pullback.lift (𝟙 P) σ (by rw [Category.id_comp, comp_eq])))

/-- The adjective ⸢singular⸣ for an Enriques surface `f : S ⟶ B`: some `ℤ/2`-torsor `P ⟶ S` is
geometrically connected over `B` (then `P` is the K3 double cover `S̃`). For `f` an Enriques
surface this implies `Pic^τ_{S/B} ≅ μ_2`, by Cartier duality (`Hom(μ_2, Pic^τ_{S/B})` is the
sections of `R¹f_*(ℤ/2)`). It is equivalent to `Pic^τ_{S/B} ≅ μ_2` (over `𝔽_2` also to
`π_1(S_{𝔽̄_2}) ≅ ℤ/2`) when the Leray obstruction in `H²(B, ℤ/2)` vanishes: `B = Spec R` with `R`
a field or a henselian local ring (the source's `ℤ_2` and `𝔽_2`), or `f` with a section. Over a
general base it says that a global K3 double cover exists, which is stronger than
`Pic^τ ≅ μ_2`. That `f` is an Enriques surface is not part of the predicate; it is the hypothesis
of every use.

See more: Bhatt–Morrow–Scholze, Integral p-adic Hodge theory, §2.1, unnumbered (prose, p. 13).
Catalogue: nt-def-singular-enriques-surface. -/
def IsSingularEnriques {S B : Scheme.{u}} (f : S ⟶ B) : Prop :=
  ∃ (P : Scheme.{u}) (π : P ⟶ S) (σ : P ⟶ P), π.IsZModTwoTorsor σ ∧ GeometricallyConnected (π ≫ f)

/-- The pushout `D = P ×^{ℤ/2} E` of a `ℤ/2`-torsor `(π, σ)` over `f : X ⟶ B` along the
homomorphism `η : ℤ/2 ⟶ E` with `η(1) = t`, for a group scheme `E` over `B`: a scheme `D` with
`p : D ⟶ X` and the quotient map `q : P ×_B E ⟶ D`, a `ℤ/2`-torsor for the free involution
`(x, e) ↦ (σ x, t · e)`, with `q ≫ p = fst ≫ π`. `D ⟶ X` is then an `E_X`-torsor. BMS's 3-fold
`D` is the case `B = Spec ℤ_2`, `f` a singular Enriques surface with its K3 double cover, `E` an
ordinary elliptic curve and `t = -1` in its canonical subgroup `μ_2`.

See more: Bhatt–Morrow–Scholze, Integral p-adic Hodge theory, §2.1, unnumbered (prose, pp. 13-14).
Catalogue: nt-con-the-3-fold-d-an-elliptic-torsor-pushout-of-a-singular-enriqu. -/
structure IsZModTwoTorsor.Pushout {X B P : Scheme.{u}} {π : P ⟶ X} {σ : P ⟶ P}
    (h : π.IsZModTwoTorsor σ) (f : X ⟶ B) (E : Over B) [GrpObj E] (t : 𝟙_ (Over B) ⟶ E) where
  /-- The total space `D`. -/
  D : Scheme.{u}
  /-- The projection `D ⟶ X`. -/
  p : D ⟶ X
  /-- The quotient map `P ×_B E ⟶ D`. -/
  q : pullback (π ≫ f) E.hom ⟶ D
  /-- `q` lies over `X`. -/
  q_comp_p : q ≫ p = pullback.fst _ _ ≫ π
  /-- `q` is a `ℤ/2`-torsor for the involution `σ × (t · -)` of `P ×_B E`. -/
  isZModTwoTorsor : q.IsZModTwoTorsor (pullback.map _ _ _ _ σ
    (lift (toUnit E ≫ t) (𝟙 E) ≫ μ).left (𝟙 B)
    (by rw [Category.comp_id, ← Category.assoc, h.comp_eq]) (by rw [Category.comp_id, Over.w]))

end Scheme.Hom

end AlgebraicGeometry
