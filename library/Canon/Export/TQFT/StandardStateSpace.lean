/-
The state space of standard handlebodies in space.
-/
import Canon.Export.TQFT.StandardHandlebodies
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Skein.Functoriality
import Canon.Manifold.Orientation.Euclidean
import Canon.Skein.Functoriality

/-!
# The state space of standard handlebodies in space

The Kauffman bracket state space of the boundary of standard handlebodies in `ℝ³`: their skein
module modulo the skeins which pair to zero with every link outside them.

## Main definitions

* `Export.StandardStateSpace genera R A`: the space.
* `Export.StandardStateSpace.ofLink R A L`: the vector of a framed link of the handlebodies.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Export

/-- The orientation of the standard handlebodies as open subsets of space with its standard
orientation. -/
def standardHandlebodiesOrientation (genera : List ℕ) :
    Manifold.Orientation (𝓡 3) (standardHandlebodies genera) :=
  (Manifold.Orientation.euclidean 3).restrictOpens (standardHandlebodies genera)

namespace StandardStateSpace

open Set Skein

variable (genera : List ℕ) (R : Type*) [CommRing R] (A : Rˣ)

/-- The framed link of space made of a framed link of the standard handlebodies and a framed link
outside them: its underlying set is the union of theirs. -/
def linkWith (V : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (hV : Disjoint (standardHandlebodies genera : Set (EuclideanSpace ℝ (Fin 3)))
      (V : Set (EuclideanSpace ℝ (Fin 3))))
    (L : FramedLink (𝓡 3) (standardHandlebodies genera)) :
    FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  ⟨Subtype.val '' (L : Set (standardHandlebodies genera)) ∪
      (V : Set (EuclideanSpace ℝ (Fin 3))),
    FramedLink.coe_map_union contMDiff_subtype_val Subtype.val_injective
      ((Manifold.Orientation.euclidean 3).restrictOpens_preserves _) L
        (by rwa [Subtype.range_coe]) ▸ FramedLink.exists_bands _⟩

variable {genera} in
/-- The underlying set of the union with an outside link written by bands. -/
theorem coe_linkWith {V : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    {hV : Disjoint (standardHandlebodies genera : Set (EuclideanSpace ℝ (Fin 3)))
      (V : Set (EuclideanSpace ℝ (Fin 3)))} {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : (V : Set (EuclideanSpace ℝ (Fin 3))) = S)
    (L : FramedLink (𝓡 3) (standardHandlebodies genera)) :
    (linkWith genera V hV L : Set (EuclideanSpace ℝ (Fin 3))) =
      Subtype.val '' (L : Set (standardHandlebodies genera)) ∪ S :=
  hS ▸ rfl

/-- The pairing of the skeins of the standard handlebodies with a framed link `V` outside them:
the linear map sending the class of each framed link `L` to the class of `L ∪ V` in the skein
module of space.  It is the map of the quotient, as adding `V` takes isotopic links to isotopic
links, skein triples to skein triples and trivial unions to trivial unions. -/
def pairing (V : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (hV : Disjoint (standardHandlebodies genera : Set (EuclideanSpace ℝ (Fin 3)))
      (V : Set (EuclideanSpace ℝ (Fin 3)))) :
    SkeinModule (standardHandlebodiesOrientation genera) R A →ₗ[R]
      SkeinModule (Manifold.Orientation.euclidean 3) R A :=
  SkeinModule.lift _ R A
    (fun L => SkeinModule.mk (Manifold.Orientation.euclidean 3) R A (linkWith genera V hV L))
    (fun L L' h => by
      obtain ⟨n, c, hc, hVc⟩ := V.exists_bands
      exact SkeinModule.mk_eq_of_isotopic _ R A (FramedLink.IsotopicB.of_image_union
        (o := standardHandlebodiesOrientation genera) contMDiff_subtype_val Subtype.val_injective
        ((Manifold.Orientation.euclidean 3).restrictOpens_preserves _) hc
        (by rw [Subtype.range_coe]; exact hV.mono_right hVc.superset) h _ _
        (coe_linkWith hVc L) (coe_linkWith hVc L')))
    (fun Lp L0 Li h => by
      obtain ⟨n, c, hc, hVc⟩ := V.exists_bands
      exact SkeinModule.mk_skeinTriple _ R A (h.of_image_union contMDiff_subtype_val
        Subtype.val_injective ((Manifold.Orientation.euclidean 3).restrictOpens_preserves _) hc
        (by rw [Subtype.range_coe]; exact hV.mono_right hVc.superset)
        (coe_linkWith hVc Lp) (coe_linkWith hVc L0) (coe_linkWith hVc Li)))
    fun L L' h => SkeinModule.mk_trivialUnion _ R A (h.of_image_union contMDiff_subtype_val
      Subtype.val_injective ((Manifold.Orientation.euclidean 3).restrictOpens_preserves _)
      (by rwa [Subtype.range_coe]) rfl rfl)

/-- The radical of the pairing: the skeins of the standard handlebodies that pair to zero with
every framed link of space disjoint from them. -/
def radical : Submodule R (SkeinModule (standardHandlebodiesOrientation genera) R A) :=
  ⨅ (V : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (hV : Disjoint (standardHandlebodies genera : Set (EuclideanSpace ℝ (Fin 3)))
      (V : Set (EuclideanSpace ℝ (Fin 3)))),
    LinearMap.ker (pairing genera R A V hV)

variable {genera R A}

/-- The pairing sends the class of a link to the class of its union with the outside link. -/
theorem pairing_mk {V : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hV : Disjoint (standardHandlebodies genera : Set (EuclideanSpace ℝ (Fin 3)))
      (V : Set (EuclideanSpace ℝ (Fin 3))))
    (L : FramedLink (𝓡 3) (standardHandlebodies genera)) :
    pairing genera R A V hV (SkeinModule.mk (standardHandlebodiesOrientation genera) R A L) =
      SkeinModule.mk (Manifold.Orientation.euclidean 3) R A (linkWith genera V hV L) :=
  SkeinModule.lift_mk ..

/-- The pairing is the general map `[L] ↦ [j(L) ∪ V]` of skein modules, for the inclusion `j`. -/
theorem pairing_eq_unionRight {V : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hV : Disjoint (standardHandlebodies genera : Set (EuclideanSpace ℝ (Fin 3)))
      (V : Set (EuclideanSpace ℝ (Fin 3)))) :
    pairing genera R A V hV = SkeinModule.unionRight (standardHandlebodiesOrientation genera)
      (Manifold.Orientation.euclidean 3) R A Subtype.val V :=
  SkeinModule.hom_ext _ R A fun L => (pairing_mk hV L).trans
    (SkeinModule.unionRight_mk_of_coe_eq (o := standardHandlebodiesOrientation genera)
      contMDiff_subtype_val Subtype.val_injective
      ((Manifold.Orientation.euclidean 3).restrictOpens_preserves _)
      (by rwa [Subtype.range_coe]) rfl).symm

end StandardStateSpace

/-- The Blanchet–Habegger–Masbaum–Vogel space at `A` of the closed surface that bounds standard
handlebodies of the listed genera in `ℝ³`: the Kauffman bracket skein module of the handlebodies,
modulo the radical of the pairing `([L], V) ↦ [L ∪ V]` with the framed links `V` outside the
handlebodies, valued in the skein module of `ℝ³`.

See more: korinman-stated-skein-survey p.39
Convention: the surface need not be connected; the outside of the handlebodies is taken in `ℝ³`, whose skein module is that of the sphere, spanned by the empty link, so the pairing has values there; any commutative ring and unit `A`. -/
def StandardStateSpace (genera : List ℕ) (R : Type*) [CommRing R] (A : Rˣ) : Type _ :=
  Skein.SkeinModule (standardHandlebodiesOrientation genera) R A ⧸
    StandardStateSpace.radical genera R A

instance (genera : List ℕ) (R : Type*) [CommRing R] (A : Rˣ) :
    AddCommGroup (StandardStateSpace genera R A) :=
  Submodule.Quotient.addCommGroup _

instance (genera : List ℕ) (R : Type*) [CommRing R] (A : Rˣ) :
    Module R (StandardStateSpace genera R A) :=
  Submodule.Quotient.module _

/-- The vector of a framed link of the standard handlebodies: the class of its skein modulo the
radical of the pairing with the links outside.

See more: korinman-stated-skein-survey p.39
Convention: the link is a framed link of the open handlebodies; the vector of the empty link is that of the handlebodies themselves. -/
def StandardStateSpace.ofLink {genera : List ℕ} (R : Type*) [CommRing R] (A : Rˣ)
    (L : Skein.FramedLink (𝓡 3) (standardHandlebodies genera)) :
    StandardStateSpace genera R A :=
  Submodule.Quotient.mk (Skein.SkeinModule.mk (standardHandlebodiesOrientation genera) R A L)

end Export

end
