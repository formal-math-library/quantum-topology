/-
The structure morphisms of the object 1 in the category of 4-dimensional 2-handlebodies.
-/
import Canon.Kirby.HandlebodyCategory

/-!
# The Hopf algebra generators among Kirby tangles

The structure morphisms carried by the genus one object of `Kirby.HandlebodyCat`, each given by a
Kirby diagram closed off by identity diagrams.

## Main definitions

* `Kirby.HandlebodyCat.mulHandle`, `unitHandle`, `comulHandle`, `counitHandle`, `antipodeHandle`,
  `ribbonHandle`, `integralHandle`, `cointegralHandle`: product, unit, coproduct, counit,
  antipode, ribbon morphism, integral form and integral element.
-/

open CategoryTheory MonoidalCategory

namespace Kirby.HandlebodyCat

open KirbyDiagram

/-- The product `1 ⊗ 1 ⟶ 1`: the two inner ends of the two pairs are joined by a maximum.

See more: bbrp-algebraic-presentation-4 p.44
See more: bbrp-algebraic-presentation-4 p.38 -/
def mulHandle : one ⊗ one ⟶ one :=
  ofDiagram (g := 2) (h := 1) (((KirbyDiagram.id 1).tensor cap).tensor (KirbyDiagram.id 1))

/-- The unit `0 ⟶ 1`: an unlinked top arc.

See more: bbrp-algebraic-presentation-4 p.44 -/
def unitHandle : 𝟙_ HandlebodyCat ⟶ one :=
  ofDiagram (g := 0) (h := 1) cup

/-- The counit `1 ⟶ 0`: a bottom arc through a dotted unknot of its own.

See more: bbrp-algebraic-presentation-4 p.44 -/
def counitHandle : one ⟶ 𝟙_ HandlebodyCat :=
  ofDiagram (g := 1) (h := 0) (((KirbyDiagram.id 1).tensor (ring 1)).comp cap)

/-- The coproduct `1 ⟶ 1 ⊗ 1`: one dotted unknot around the bottom arc and the two top arcs, the
second top arc lying over the returning strand of the first.

See more: bbrp-algebraic-presentation-4 p.44
See more: bbrp-algebraic-presentation-4 p.38 -/
def comulHandle : one ⟶ one ⊗ one :=
  ofDiagram (g := 1) (h := 2)
    ((((KirbyDiagram.id 2).tensor (nestedCup 2)).comp
        ((((KirbyDiagram.id 1).tensor (ring 3)).comp
          (cap.tensor (KirbyDiagram.id 2))).tensor (KirbyDiagram.id 2))).comp
      ((KirbyDiagram.id 1).tensor (crossing 2 1)))

/-- The antipode: the two strands of the pair cross, the left one over, and the strand then on
the left gets a positive curl.

See more: bbrp-algebraic-presentation-4 p.44 -/
def antipodeHandle : one ⟶ one :=
  ofDiagram (g := 1) (h := 1)
    ((crossing 1 1).comp ((bundleKink true 1).tensor (KirbyDiagram.id 1)))

/-- The ribbon morphism `v : 1 ⟶ 1`: a curl of writhe plus one, so of framing plus one, on one
strand of the pair.

See more: bbrp-algebraic-presentation-4 p.44
See more: bbrp-algebraic-presentation-4 p.19
Convention: it multiplies by the ribbon element, so one strand of the pair is curled, as in the figure of the page; curling both strands as a band is the twist of the braided category, which fixes the unit. -/
def ribbonHandle : one ⟶ one :=
  ofDiagram (g := 1) (h := 1) ((bundleKink true 1).tensor (KirbyDiagram.id 1))

/-- The integral form `1 ⟶ 0`: an unlinked bottom arc.

See more: bbrp-algebraic-presentation-4 p.44 -/
def integralHandle : one ⟶ 𝟙_ HandlebodyCat :=
  ofDiagram (g := 1) (h := 0) cap

/-- The integral element `0 ⟶ 1`: a top arc through a dotted unknot of its own.

See more: bbrp-algebraic-presentation-4 p.44 -/
def cointegralHandle : 𝟙_ HandlebodyCat ⟶ one :=
  ofDiagram (g := 0) (h := 1) (cup.comp ((KirbyDiagram.id 1).tensor (ring 1)))

end Kirby.HandlebodyCat
