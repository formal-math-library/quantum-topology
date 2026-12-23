import Mathlib.AlgebraicTopology.ModelCategory.Bifibrant
import Mathlib.AlgebraicTopology.ModelCategory.Cylinder
import Mathlib.AlgebraicTopology.ModelCategory.PathObject
import Mathlib.CategoryTheory.MorphismProperty.Factorization

universe v u

open CategoryTheory Limits

namespace HomotopicalAlgebra

variable {C : Type u} [Category.{v} C] [ModelCategory C]

namespace Cylinder

variable {A X Y : C}

/-- The *homotopy pushout* (*double mapping cylinder*) `M(f, g)` of `f : A ⟶ X` and
`g : A ⟶ Y`, formed with a good cylinder object `P` for `A`: the pushout of
`f ⊔ g : A ⊔ A ⟶ X ⊔ Y` along the cofibration `i₀ + i₁ : A ⊔ A ⟶ P.I`. A map `M(f, g) ⟶ Z`
is a pair of maps `u : X ⟶ Z`, `v : Y ⟶ Z` with a good left homotopy `f ≫ u ≃ g ≫ v`.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 15.5.2.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467; Druţu–Kapovich, Geometric
Group Theory.
Catalogue: ht-def-homotopy-pushout-2. -/
noncomputable def homotopyPushout (P : Cylinder A) [P.IsGood] (f : A ⟶ X) (g : A ⟶ Y) : C :=
  pushout (coprod.map f g) P.i

/-- The *spool* `Spl f` of `f : A ⟶ X`: the homotopy pushout `M(f, f)` of `f` with itself,
formed with a good cylinder object `P` for `A`.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 15.5.2.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467; Druţu–Kapovich, Geometric
Group Theory.
Catalogue: ht-def-homotopy-pushout-2. -/
noncomputable def spool (P : Cylinder A) [P.IsGood] (f : A ⟶ X) : C :=
  P.homotopyPushout f f

/-- The *comparison map* `Cyl i : Cyl A ⟶ Cyl X` for `i : A ⟶ X`, a good cylinder object `Q`
for `A` and a very good cylinder object `P` for `X`: a chosen lift in the square whose top is
`(i ⊔ i) ≫ (i₀ + i₁) : A ⊔ A ⟶ P.I`, left side the cofibration `i₀ + i₁ : A ⊔ A ⟶ Q.I`, right
side the acyclic fibration `P.π : P.I ⟶ X` and bottom `Q.π ≫ i : Q.I ⟶ X`. So
`(i₀ + i₁) ≫ Cyl i = (i ⊔ i) ≫ (i₀ + i₁)` and `Cyl i ≫ P.π = Q.π ≫ i`.
Original citation: May, Ponto, More Concise Algebraic Topology, §15.5.
See more: Riehl, Homotopical categories, arXiv:1904.00886, Definition 3.3.4; Lurie, Higher Topos
Theory, arXiv:math/0608040, §A.2.2.
Catalogue: ht-con-canonical-comparison-map-k-spl-i-cyl-x-is-a-cofibration-betw. -/
noncomputable def cylMap (Q : Cylinder A) [Q.IsGood] (P : Cylinder X) [P.IsVeryGood]
    (i : A ⟶ X) : Q.I ⟶ P.I :=
  (CommSq.mk (f := coprod.map i i ≫ P.i) (g := Q.i) (h := P.π) (i := Q.π ≫ i)
    (by
      ext
      · simp only [Category.assoc, coprod.inl_map_assoc, Precylinder.inl_i_assoc,
          Precylinder.i₀_π, Category.comp_id, Precylinder.i₀_π_assoc]
      · simp only [Category.assoc, coprod.inr_map_assoc, Precylinder.inr_i_assoc,
          Precylinder.i₁_π, Category.comp_id, Precylinder.i₁_π_assoc])).lift

/-- The *canonical map* `k : Spl i ⟶ Cyl X` for `i : A ⟶ X`, a good cylinder object `Q` for
`A` (with respect to which the spool `Spl i = Q.spool i` is formed), a cylinder object `P` for
`X` and a comparison map `c : Q.I ⟶ P.I` with `(i₀ + i₁) ≫ c = (i ⊔ i) ≫ (i₀ + i₁)`. It is
defined as the map of pushouts induced by the diagram (15.5.9): `i₀ + i₁ : X ⊔ X ⟶ P.I` on the `X ⊔ X` leg and
`c` on the `Q.I` leg. The domain is `Q.spool i` unfolded.
Original citation: May, Ponto, More Concise Algebraic Topology, §15.5.
See more: Riehl, Homotopical categories, arXiv:1904.00886, Definition 3.3.4; Lurie, Higher Topos
Theory, arXiv:math/0608040, §A.2.2.
Catalogue: ht-con-canonical-comparison-map-k-spl-i-cyl-x-is-a-cofibration-betw. -/
noncomputable def spoolComparison (Q : Cylinder A) [Q.IsGood] (P : Cylinder X) (i : A ⟶ X)
    (c : Q.I ⟶ P.I) (hc : Q.i ≫ c = coprod.map i i ≫ P.i) :
    pushout (coprod.map i i) Q.i ⟶ P.I :=
  pushout.desc P.i c hc.symm

end Cylinder

namespace PathObject

variable {A X Y : C}

/-- The *homotopy pullback* of `f : X ⟶ A` and `g : Y ⟶ A`, formed with a good path object
`P` for `A` (dual to the homotopy pushout): the pullback of `f × g : X × Y ⟶ A × A` along the
fibration `(p₀, p₁) : P.P ⟶ A × A`. A map `Z ⟶` it is a pair of maps `u : Z ⟶ X`,
`v : Z ⟶ Y` with a good right homotopy `u ≫ f ≃ v ≫ g`.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 15.5.2.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467; Druţu–Kapovich, Geometric
Group Theory.
Catalogue: ht-def-homotopy-pushout-2. -/
noncomputable def homotopyPullback (P : PathObject A) [P.IsGood] (f : X ⟶ A) (g : Y ⟶ A) : C :=
  pullback (prod.map f g) P.p

end PathObject

end HomotopicalAlgebra
