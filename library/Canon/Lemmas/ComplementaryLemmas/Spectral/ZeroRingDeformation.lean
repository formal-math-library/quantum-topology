import Canon.AlgebraicGeometry.Spectral.PDivisibleGroup.UniversalDeformation
import Canon.Lemmas.ComplementaryLemmas.Spectral.ZeroDeformation

/-!
# Deformations over the zero ring

Over the zero ring every p-divisible group is zero. So it has one deformation over the zero ring,
and this is the terminal object of the category of all deformations.

## Main results

* `ComplementaryLemmas.ZeroDeformation.isTerminal`: the deformation over the zero ring is terminal.
-/

universe u

open CategoryTheory EInfinityRingSpace Limits Opposite

noncomputable section

namespace ComplementaryLemmas.ZeroDeformation

open Spectral (pi0Hom)

variable {P : Operad.EInfinityPair.{u}}

variable {p : ℕ} [Fact p.Prime] {R₀ : Type u} [CommRing R₀]
  (G₀ : PDivisibleGroupCat (discretePi0 P R₀) p)

/-- A p-divisible group has one point with values in a zero ring. -/
abbrev uniquePoint (B : CommAlgCat.{u} R₀) [Subsingleton B] (M) :
    Unique (((torsionPresheaf p G₀.obj).obj B).obj M) :=
  let h := exists_isPDivisibleGroup R₀ G₀
  have : Unique ((((familyPoints (discretePi0 P R₀) p).obj (op h.choose)).obj B).obj M) :=
    uniqueTo _ _
  ((h.choose_spec.2.some.app B).app M).toEquiv.unique

variable (Z : AdicEInfinityRing P) [Subsingleton Z.ring.carrier]

instance : Subsingleton Z.pi0.ring :=
  have : Subsingleton (ZerothHomotopy Z.ring.carrier) :=
    ⟨fun a b => by
      induction a
      induction b
      exact congrArg _ (Subsingleton.elim _ _)⟩
  Z.pi0.equiv.subsingleton

/-- The map to a zero ring. -/
def toZero (A : EInfinityRingSpace P) : A ⟶ Z.ring where
  toContinuousMap := .const _ Z.ring.zero
  isHom_add _ _ := Subsingleton.elim _ _
  isHom_mul _ _ := Subsingleton.elim _ _

omit [Subsingleton Z.ring.carrier] in
theorem hom_ext {A : EInfinityRingSpace P} [Subsingleton Z.ring.carrier] (f g : A ⟶ Z.ring) :
    f = g := by
  obtain ⟨f, _, _⟩ := f
  obtain ⟨g, _, _⟩ := g
  obtain rfl : f = g := ContinuousMap.ext fun _ => Subsingleton.elim _ _
  rfl

/-- The zero group over the zero ring as a deformation of `G₀`. -/
abbrev overZero : AdicDeformation G₀ :=
  let I := Z.isAdicTopology.choose
  let μ : R₀ →+* Z.pi0.ring ⧸ I := ringToZero _
  { ring := Z
    group := ⟨op ⟨torsion Z.ring p, isPDivisibleGroup_torsion Z.pi0 p⟩, Quot.mk _
      { I := I
        isIdealOfDefinition := Z.isAdicTopology.choose_spec
        μ := μ
        α := isoOfUnique (fun B M =>
          have : Subsingleton ((CommAlgCat.restrictScalars μ).obj B) :=
            (algebraMap (Z.pi0.ring ⧸ I) B).codomain_trivial
          uniquePoint G₀ _ M) fun _ _ => uniqueHom Z.pi0 _ }⟩ }

variable {G₀ Z} in
/-- A deformation has one point over every algebra over a zero ring. -/
abbrev uniqueRestrict (X : AdicDeformation G₀) (φ : X.ring.pi0.ring →+* Z.pi0.ring)
    (B : CommAlgCat.{u} Z.pi0.ring) (M) :
    Unique ((((familyPoints X.ring.pi0 p).obj (op X.algebras)).obj
      ((CommAlgCat.restrictScalars φ).obj B)).obj M) :=
  have : Subsingleton ((CommAlgCat.restrictScalars φ).obj B) :=
    (algebraMap Z.pi0.ring B).codomain_trivial
  uniqueTo _ _

/-- The map from a deformation to the one over the zero ring. -/
def toOverZero (X : AdicDeformation G₀) : X ⟶ overZero G₀ Z where
  ring := ⟨toZero Z X.ring.ring, continuous_of_const fun _ _ => Subsingleton.elim _ _⟩
  algebras :=
    { app := fun M => Under.homMk (toZero Z _) (hom_ext Z _ _)
      naturality := fun _ _ _ => Under.UnderMorphism.ext (hom_ext Z _ _) }
  isIso := isIso_of_unique (fun _ _ => uniqueHom Z.pi0 _) (fun B M => uniqueRestrict X _ B M) _
  carriesTaggings := by
    obtain ⟨t, ht⟩ := Quot.exists_rep X.group.2
    exact ⟨t, _, _, Z.isAdicTopology.choose_spec,
      fun x _ => Subsingleton.elim (0 : Z.pi0.ring) x ▸ zero_mem _, ht, rfl, _,
      Z.isAdicTopology.choose_spec, le_rfl, le_rfl, ringToZero (Z.pi0.ring ⧸ _),
      fun _ => Subsingleton.elim (α := Z.pi0.ring ⧸ _) _ _,
      fun _ => Subsingleton.elim (α := Z.pi0.ring ⧸ _) _ _,
      eq_of_unique (fun B M => uniqueRestrict X _ _ M) _ _⟩

/-- The deformation over the zero ring is terminal. -/
def isTerminal : IsTerminal (overZero G₀ Z) :=
  IsTerminal.ofUniqueHom (toOverZero G₀ Z) fun _ _ =>
    AdicDeformation.Hom.ext (Subtype.ext (hom_ext Z _ _)) fun _ => hom_ext Z _ _

end ComplementaryLemmas.ZeroDeformation
