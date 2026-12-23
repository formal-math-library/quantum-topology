import Canon.AlgebraicTopology.EllipticCohomology.Equivariant
import Canon.Lemmas.ComplementaryLemmas.CommutingPairs.Torsion
import Canon.Lemmas.ComplementaryLemmas.Spectral.ClassicalStacks
import Canon.Lemmas.CobordismGeneral.Localisation.NatEquiv
import Canon.Lemmas.InfinityCat.EdgeSubcomplexHomotopy
import Canon.Lemmas.InfinityCat.NerveEquivalent
import Canon.Lemmas.FurtherNotions.YonedaRigid.ValueUniversal
import Canon.Lemmas.Quasicategory.SliceUnderApex
import Canon.Models.FurtherNotions.LargeNerveSquares

/-!
# Tests for equivariant elliptic cohomology
-/

namespace EquivariantEllipticSanity

open CategoryTheory Simplicial ComplementaryLemmas ComplementaryLemmas.CommutingPairs

/-- Two triangles of a nerve form a pullback square exactly when their arrows do. -/
theorem isPullbackSquare_iff {D : Type 1} [Category.{0} D] {x y z w : (nerve D) _⦋0⦌}
    {a : SSet.Edge x y} {f : SSet.Edge y w} {b : SSet.Edge x z} {g : SSet.Edge z w}
    {h : SSet.Edge x w} (t : SSet.Edge.CompStruct a f h) (t' : SSet.Edge.CompStruct b g h) :
    SSet.IsPullbackSquare t t' ↔
      IsPullback (nerve.homEquiv a) (nerve.homEquiv b) (nerve.homEquiv f) (nerve.homEquiv g) := by
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨z, rfl⟩ := nerveEquiv.symm.surjective z
  obtain ⟨w, rfl⟩ := nerveEquiv.symm.surjective w
  obtain ⟨a, rfl⟩ := nerve.edgeMk_surjective a
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective f
  obtain ⟨b, rfl⟩ := nerve.edgeMk_surjective b
  obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective g
  obtain ⟨h, rfl⟩ := nerve.edgeMk_surjective h
  rw [nerve.homEquiv_edgeMk a, nerve.homEquiv_edgeMk b, nerve.homEquiv_edgeMk f,
    nerve.homEquiv_edgeMk g]
  exact NerveSquares.isPullbackSquare_iff t t'

lemma homotopic_of_eq {Y : SSet.{1}} {x y : Y _⦋0⦌} {a b : SSet.Edge x y} (h : a = b) :
    a.Homotopic b :=
  h ▸ .inl ⟨.compId _⟩

variable {X : AddCommGrpCat.{0}}

theorem isAbelianExtension_roots (n : ℕ) [NeZero n] :
    EquivariantSchemes.IsAbelianExtension (inclusion n) (power n) where
  mul_comm := mul_comm_of_isTorus isTorus_circle
  injective := Subtype.val_injective
  exact z := ⟨fun h => ⟨⟨z, h⟩, rfl⟩, by rintro ⟨z, rfl⟩; exact z.2⟩
  surjective := power_surjective n

/-- The morphism of the homotopy category given by an edge. -/
abbrev edgeHom {Y : SSet.{1}} {x y : Y _⦋0⦌} (e : SSet.Edge x y) : SSet.hoObj x ⟶ SSet.hoObj y :=
  SSet.Truncated.HomotopyCategory.homMk e.toTruncated

lemma edgeHom_comp {Y : SSet.{1}} {x y z : Y _⦋0⦌} {e : SSet.Edge x y} {f : SSet.Edge y z}
    {g : SSet.Edge x z} (h : SSet.Edge.CompStruct e f g) : edgeHom e ≫ edgeHom f = edgeHom g :=
  SSet.Truncated.HomotopyCategory.homMk_comp_homMk h.toTruncated

variable {G : CompactLieGroupCat}

end EquivariantEllipticSanity
