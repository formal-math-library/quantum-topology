import Canon.AlgebraicGeometry.Shimura.BailyBorel.Proj

universe v u

namespace RingedSpaceAgreement

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

/-- Ringed spaces are exactly the pairs `(X, 𝒪_X)` of a topological space `X` and a sheaf of
commutative rings `𝒪_X` on `X`: the equivalence sends a ringed space to its carrier and its sheaf.
Original citation: Milne, Modular Functions and Modular Forms, §7.
See more: Stacks Project, Chapter 6, Definition 6.25.1; Gathmann, Algebraic Geometry (class notes
2021), Ch. 4, Definition 4.1.
Catalogue: nt-def-ringed-space. -/
def equivSigmaSheaf : RingedSpace.{v, u} ≃ Σ X : TopCat.{u}, TopCat.Sheaf CommRingCat.{v} X where
  toFun Y := ⟨Y.carrier, Y.sheaf⟩
  invFun p := { carrier := p.1, presheaf := p.2.obj, IsSheaf := p.2.property }
  left_inv _ := rfl
  right_inv _ := rfl

/-- The pair attached to a ringed space is its carrier and its sheaf of rings.
Original citation: Milne, Modular Functions and Modular Forms, §7.
See more: Stacks Project, Chapter 6, Definition 6.25.1; Gathmann, Algebraic Geometry (class notes
2021), Ch. 4, Definition 4.1.
Catalogue: nt-def-ringed-space. -/
@[simp]
theorem equivSigmaSheaf_apply (Y : RingedSpace.{v, u}) :
    equivSigmaSheaf Y = ⟨Y.carrier, Y.sheaf⟩ :=
  rfl

/-- Every pair `(X, F)` of a topological space `X` and a sheaf of commutative rings `F` on `X`
comes from a ringed space, with carrier `X` and sheaf `F`.
Original citation: Milne, Modular Functions and Modular Forms, §7.
See more: Stacks Project, Chapter 6, Definition 6.25.1; Gathmann, Algebraic Geometry (class notes
2021), Ch. 4, Definition 4.1.
Catalogue: nt-def-ringed-space. -/
theorem exists_of_sheaf (X : TopCat.{u}) (F : TopCat.Sheaf CommRingCat.{v} X) :
    ∃ Y : RingedSpace.{v, u}, Y.carrier = X ∧ Y.sheaf ≍ F :=
  ⟨_, Sigma.ext_iff.mp (equivSigmaSheaf.apply_symm_apply ⟨X, F⟩)⟩

/-- A ringed space is determined by its pair: two with the same carrier and the same sheaf are
equal.
Original citation: Milne, Modular Functions and Modular Forms, §7.
See more: Stacks Project, Chapter 6, Definition 6.25.1; Gathmann, Algebraic Geometry (class notes
2021), Ch. 4, Definition 4.1.
Catalogue: nt-def-ringed-space. -/
theorem ext_of_sheaf {Y Z : RingedSpace.{v, u}} (h : Y.carrier = Z.carrier)
    (h' : Y.sheaf ≍ Z.sheaf) : Y = Z :=
  equivSigmaSheaf.injective (Sigma.ext h h')

/-- The unique-gluing sheaf condition on a presheaf of commutative rings, written out: for every
open covering `(U_i)` of `⋃ U_i` and sections `s_i ∈ F(U_i)` agreeing on overlaps, there is
exactly one `t ∈ F(⋃ U_i)` with `t|_{U_i} = s_i` for all `i`.
Original citation: Milne, Modular Functions and Modular Forms, Definition 7.1.
See more: Stacks Project, Tag 006T; Freed, Bordism: old and new, Definition 21.18; Nicolaescu,
Lectures on the Geometry of Manifolds, Definition 7.5.2.
Catalogue: nt-def-ringed-space. -/
def GluingCondition {X : TopCat.{u}} (F : TopCat.Presheaf CommRingCat.{u} X) : Prop :=
  ∀ ⦃ι : Type u⦄ (U : ι → Opens X) (s : ∀ i, F.obj (op (U i))),
    (∀ i j, F.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (s i) =
      F.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (s j)) →
    ∃! t : F.obj (op (iSup U)), ∀ i, F.map (homOfLE (le_iSup U i)).op t = s i

/-- Mathlib's sheaf condition on a presheaf of commutative rings (a limit condition) is the
unique-gluing one: unique gluing of families of sections that agree on overlaps.
Original citation: Milne, Modular Functions and Modular Forms, Definition 7.1.
See more: Stacks Project, Tag 006T; Freed, Bordism: old and new, Definition 21.18; Nicolaescu,
Lectures on the Geometry of Manifolds, Definition 7.5.2.
Catalogue: nt-def-ringed-space. -/
theorem isSheaf_iff_gluingCondition {X : TopCat.{u}} (F : TopCat.Presheaf CommRingCat.{u} X) :
    F.IsSheaf ↔ GluingCondition F :=
  TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing F

/-- The sheaf of rings of a ringed space satisfies the unique-gluing sheaf condition: a family of
sections on an open covering that agrees on overlaps has exactly one gluing.
Original citation: Milne, Modular Functions and Modular Forms, Definition 7.1.
See more: Stacks Project, Tag 006T; Chapter 6, Definition 6.25.1; Schnell, Complex Manifolds; Freed,
Bordism: old and new, Definition 21.18.
Catalogue: nt-def-ringed-space. -/
theorem gluingCondition (Y : RingedSpace.{u, u}) : GluingCondition Y.presheaf :=
  (isSheaf_iff_gluingCondition Y.presheaf).mp Y.IsSheaf

/-- A presheaf of commutative rings on a topological space that satisfies the unique-gluing gluing
condition makes a ringed space: the converse of `gluingCondition`.
Original citation: Milne, Modular Functions and Modular Forms, Definition 7.1.
See more: Stacks Project, Tag 006T; Chapter 6, Definition 6.25.1; Schnell, Complex Manifolds; Freed,
Bordism: old and new, Definition 21.18.
Catalogue: nt-def-ringed-space. -/
def ofGluingCondition (X : TopCat.{u}) (F : TopCat.Presheaf CommRingCat.{u} X)
    (hF : GluingCondition F) : RingedSpace.{u, u} where
  carrier := X
  presheaf := F
  IsSheaf := (isSheaf_iff_gluingCondition F).mpr hF

/-- The sheaf clause has force: the constant presheaf with value `ℤ` (on any space in
`TopCat.{0}`) fails the unique-gluing gluing condition, since gluing the empty family over the
empty covering asks `ℤ` to have exactly one element; so it carries no ringed space by
`ofGluingCondition`.
Original citation: Milne, Modular Functions and Modular Forms, Definition 7.1.
See more: McMullen, Riemann Surfaces (Math 213b course notes); Stacks Project, Tag 006T.
Catalogue: nt-def-ringed-space. -/
theorem not_gluingCondition_const (X : TopCat.{0}) :
    ¬ GluingCondition ((Functor.const _).obj (CommRingCat.of ℤ) :
      TopCat.Presheaf CommRingCat.{0} X) := by
  intro h
  obtain ⟨t, -, ht⟩ := h (U := (PEmpty.elim : PEmpty.{1} → Opens X)) (fun i => i.elim)
    (fun i => i.elim)
  have h0 := ht (0 : ℤ) (fun i => i.elim)
  have h1 := ht (1 : ℤ) (fun i => i.elim)
  exact (zero_ne_one : (0 : ℤ) ≠ 1) (h0.trans h1.symm)

/-- Morphisms of ringed spaces are exactly the pairs `(f, f^♯)` of a continuous map
`f : Y → Z` and a map of sheaves of rings `f^♯ : 𝒪_Z ⟶ f_* 𝒪_Y`, with no further condition.
Original citation: Milne, Modular Functions and Modular Forms, §7.
See more: Stacks Project, Chapter 6, Definition 6.25.1; Gathmann, Algebraic Geometry (class notes
2021), Ch. 4, Definition 4.1.
Catalogue: nt-def-ringed-space. -/
def homEquiv (Y Z : RingedSpace.{v, u}) :
    (Y ⟶ Z) ≃ Σ f : Y.carrier ⟶ Z.carrier, Z.presheaf ⟶ f _* Y.presheaf where
  toFun α := ⟨α.hom.base, α.hom.c⟩
  invFun p := ⟨⟨p.1, p.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The sheaf part `f^♯` of a morphism is data, not determined by the continuous map `f`: on the
one-point ringed space `Spec ℂ`, the morphism induced by complex conjugation and the identity have
the same underlying map but differ.
Original citation: Milne, Modular Functions and Modular Forms, §7.
See more: Stacks Project, Chapter 6, Definition 6.25.1; Gathmann, Algebraic Geometry (class notes
2021), Ch. 4, Definition 4.1.
Catalogue: nt-def-ringed-space. -/
theorem exists_hom_ne_of_base_eq :
    ∃ (Y Z : RingedSpace.{0, 0}) (α β : Y ⟶ Z),
      (homEquiv Y Z α).1 = (homEquiv Y Z β).1 ∧ α ≠ β := by
  let G : Scheme.{0} ⥤ RingedSpace.{0, 0} :=
    Scheme.forgetToLocallyRingedSpace ⋙ LocallyRingedSpace.forgetToSheafedSpace
  refine ⟨G.obj (Spec (CommRingCat.of ℂ)), G.obj (Spec (CommRingCat.of ℂ)),
    G.map (Spec.map (CommRingCat.ofHom (starRingEnd ℂ))), 𝟙 _, ?_, ?_⟩
  · ext x
    exact @Subsingleton.elim (PrimeSpectrum ℂ) _ _ _
  · intro h
    rw [← G.map_id, ← Spec.map_id] at h
    have h2 := congrArg (fun f => f Complex.I)
      (congrArg CommRingCat.Hom.hom (Spec.map_injective (G.map_injective h)))
    simp only [CommRingCat.hom_ofHom, CommRingCat.hom_id, RingHom.id_apply,
      Complex.conj_I] at h2
    have h3 := congrArg Complex.im h2
    norm_num at h3

/-- Under `homEquiv`, the identity of a ringed space is the identity map with the identity of
its sheaf.
Original citation: Milne, Modular Functions and Modular Forms, §7.
See more: Stacks Project, Chapter 6, Definition 6.25.1; Gathmann, Algebraic Geometry (class notes
2021), Ch. 4, Definition 4.1.
Catalogue: nt-def-ringed-space. -/
theorem homEquiv_id (Y : RingedSpace.{v, u}) :
    homEquiv Y Y (𝟙 Y) = ⟨𝟙 Y.carrier, 𝟙 Y.presheaf⟩ :=
  rfl

/-- Under `homEquiv`, a composite `(f, f^♯) ≫ (g, g^♯)` is `(g ∘ f, g_*(f^♯) ∘ g^♯)`.
Original citation: Milne, Modular Functions and Modular Forms, §7.
See more: Stacks Project, Chapter 6, Definition 6.25.1; Gathmann, Algebraic Geometry (class notes
2021), Ch. 4, Definition 4.1.
Catalogue: nt-def-ringed-space. -/
theorem homEquiv_comp {X Y Z : RingedSpace.{v, u}} (α : X ⟶ Y) (β : Y ⟶ Z) :
    homEquiv X Z (α ≫ β) = ⟨(homEquiv X Y α).1 ≫ (homEquiv Y Z β).1,
      (homEquiv Y Z β).2 ≫
        (TopCat.Presheaf.pushforward CommRingCat (homEquiv Y Z β).1).map (homEquiv X Y α).2⟩ :=
  rfl

end RingedSpaceAgreement
