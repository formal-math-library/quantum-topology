/-
The cone of a map of hypercoverings, for a functor on log pairs.
-/
import Canon.Lemmas.DeligneWeight.Algebra.ConeMap
import Canon.Lemmas.DeligneWeight.Total.PairFunctor

/-!
# Cones of maps of hypercoverings

A functor on log pairs gives a complex for each compactified hypercovering, and for a map of
hypercoverings the cone of the map of these complexes.  Up to maps that lower the weight the cone is
the product of the complexes of the levels of both hypercoverings.  So a Hodge filtration for each
log pair gives one of the cone, and its weight spectral sequence degenerates.

## Main definitions

* `FurtherNotions.DeligneWeight.PairFunctor.cone F f`: the cone of the map of the total complexes that
  the map `f` of hypercoverings gives.
* `FurtherNotions.DeligneWeight.PairFunctor.SpectralEquiv F G`: the natural isomorphisms of the weight
  spectral sequences, with
  `FurtherNotions.DeligneWeight.PairFunctor.SpectralEquiv.ofHom`,
  `FurtherNotions.DeligneWeight.PairFunctor.SpectralEquiv.symm` and
  `FurtherNotions.DeligneWeight.PairFunctor.SpectralEquiv.trans`.

## Main results

* `FurtherNotions.DeligneWeight.PairFunctor.isDegenerate_cone`: if the complexes of the log pairs have
  Hodge filtrations that the pull-backs respect, the weight spectral sequences of the cones
  degenerate.
-/

noncomputable section

namespace FurtherNotions.DeligneWeight.PairFunctor

universe u v w

attribute [local instance] Module.Grassmannian.classicalTopology

variable {M : Type} [TopologicalSpace M] {X : ComplexVariety M} {r : ℕ}
  {E H : CompactifiedHypercovering X r}

section

variable (F : PairFunctor.{u}) (f : HypercoveringHom E H)

/-- The **cone** of the map of the total complexes that a map of hypercoverings gives. -/
abbrev cone : FilteredComplex.{u} := FilteredComplex.cone (F.levelsMap f).total

/-- The complexes of the levels of two hypercoverings. -/
abbrev coneLevels (E H : CompactifiedHypercovering X r) :
    Fin (r + 1) ⊕ Fin (r + 1) → FilteredComplex.{u} :=
  Sum.elim (F.levels H).obj (F.levels E).obj

/-- The **cone is a twisted product** of the complexes of the levels. -/
def coneProduct : FilteredComplex.TwistedProduct (F.cone f) (F.coneLevels E H)
    (Sum.elim (fun p => ((p : ℕ) : ℤ) - 1) fun p => ((p : ℕ) : ℤ)) :=
  (F.levels H).twistedProduct.cone (F.levels E).twistedProduct (F.levelsMap f).total

end

variable {F : PairFunctor.{u}} {G : PairFunctor.{v}} {K : PairFunctor.{w}}

/-- The **map of the cones** that a natural transformation gives. -/
def Hom.cone (φ : F.Hom G) (f : HypercoveringHom E H) : FilteredComplex.Hom (F.cone f) (G.cone f) :=
  FilteredComplex.coneMap (φ.levels H).total (φ.levels E).total fun _ =>
    funext fun p => funext fun _ => funext fun _ => φ.app_map (f.level p) _

/-- The maps of the levels. -/
def Hom.coneLevels (φ : F.Hom G) (E H : CompactifiedHypercovering X r) :
    ∀ i, FilteredComplex.Hom (F.coneLevels E H i) (G.coneLevels E H i)
  | .inl p => (φ.levels H).app p
  | .inr p => (φ.levels E).app p

theorem Hom.proj_cone (φ : F.Hom G) (f : HypercoveringHom E H) (x : F.cone f) (i) :
    (G.coneProduct f).proj i (φ.cone f x) =
      φ.coneLevels E H i ((F.coneProduct f).proj i x) := by
  cases i <;> rfl

theorem Hom.isQuasiIso_coneLevels {φ : F.Hom G} (h : ∀ P, (φ.app P).cechHom.IsQuasiIso) :
    ∀ i, (φ.coneLevels E H i).IsQuasiIso
  | .inl p => h (level H p)
  | .inr p => h (level E p)

/-- A natural transformation that is a quasi-isomorphism on each log pair is one on the cones. -/
theorem Hom.isQuasiIso_cone {φ : F.Hom G} (h : ∀ P, (φ.app P).cechHom.IsQuasiIso)
    (f : HypercoveringHom E H) : (φ.cone f).IsQuasiIso :=
  (F.coneProduct f).isQuasiIso (G.coneProduct f) (φ.cone f) (φ.coneLevels E H) (φ.proj_cone f)
    (Hom.isQuasiIso_coneLevels h)

/-- Isomorphisms of the spectral sequences of all log pairs, for the levels of two
hypercoverings. -/
def coneLevelsEquiv
    (R : ∀ P, FilteredComplex.SpectralEquiv (F.obj P).cechComplex (G.obj P).cechComplex)
    (E H : CompactifiedHypercovering X r) :
    ∀ i, FilteredComplex.SpectralEquiv (F.coneLevels E H i) (G.coneLevels E H i)
  | .inl p => R (level H p)
  | .inr p => R (level E p)

variable (F G) in
/-- A **natural isomorphism of the weight spectral sequences** of two functors on log pairs: one for
each log pair, and one for the cone of each map of hypercoverings, the product of those of the
levels. -/
structure SpectralEquiv where
  /-- The isomorphisms for the log pairs. -/
  app : ∀ P, FilteredComplex.SpectralEquiv (F.obj P).cechComplex (G.obj P).cechComplex
  /-- The isomorphisms for the cones. -/
  cone : ∀ {M : Type} [TopologicalSpace M] {X : ComplexVariety M} {r : ℕ}
    {E H : CompactifiedHypercovering X r} (f : HypercoveringHom E H),
    FilteredComplex.SpectralEquiv (F.cone f) (G.cone f)
  isProduct : ∀ {M : Type} [TopologicalSpace M] {X : ComplexVariety M} {r : ℕ}
    {E H : CompactifiedHypercovering X r} (f : HypercoveringHom E H),
    (cone f).IsProduct (F.coneProduct f) (G.coneProduct f) (coneLevelsEquiv app E H)

namespace SpectralEquiv

/-- A natural transformation that is a quasi-isomorphism on each log pair. -/
def ofHom (φ : F.Hom G) (h : ∀ P, (φ.app P).cechHom.IsQuasiIso) : SpectralEquiv F G where
  app P := FilteredComplex.SpectralEquiv.ofHom _ (h P)
  cone f := FilteredComplex.SpectralEquiv.ofHom _ (Hom.isQuasiIso_cone h f)
  isProduct {_ _ _ _ E H} f := by
    convert FilteredComplex.SpectralEquiv.isProduct_ofHom (F.coneProduct f) (G.coneProduct f)
      (φ.proj_cone f) (Hom.isQuasiIso_cone h f) (Hom.isQuasiIso_coneLevels h) with i
    cases i <;> rfl

/-- The inverse isomorphism. -/
def symm (S : SpectralEquiv F G) : SpectralEquiv G F where
  app P := (S.app P).symm
  cone f := (S.cone f).symm
  isProduct f := by
    convert (S.isProduct f).symm with i
    cases i <;> rfl

/-- The composite of two isomorphisms. -/
def trans (S : SpectralEquiv F G) (T : SpectralEquiv G K) : SpectralEquiv F K where
  app P := (S.app P).trans (T.app P)
  cone f := (S.cone f).trans (T.cone f)
  isProduct f := by
    convert (S.isProduct f).trans (T.isProduct f) with i
    cases i <;> rfl

end SpectralEquiv

/-- **Hodge filtrations of the log pairs** that the pull-backs respect make the weight spectral
sequence of the cone of each map of hypercoverings degenerate. -/
theorem isDegenerate_cone (S : SpectralEquiv F F)
    (h : ∀ P, FilteredComplex.HodgeFiltration (S.app P))
    (hF : ∀ {P Q : LogPair} (g : P.Hom Q) {a w}, w ∈ (h Q).F a → F.cechMap g w ∈ (h P).F a)
    (f : HypercoveringHom E H) : (F.cone f).IsDegenerate := by
  have hface (D : CompactifiedHypercovering X r) {a} {x : ∀ p, ((F.levels D).obj p)}
      (hx : ∀ p, x p ∈ (h (level D p)).F a) (p) :
      (F.levels D).totalD x p ∈ (h (level D p)).F a := by
    refine add_mem (zsmul_mem ((h _).d_mem_F (hx p)) _) ?_
    obtain ⟨_ | p, hp⟩ := p
    · exact zero_mem _
    · rw [FilteredLevels.faceSum_succ]
      exact sum_mem fun i _ => zsmul_mem (hF (levelFace D p hp i) (hx ⟨p, _⟩)) _
  let R : ∀ i, FilteredComplex.HodgeFiltration (coneLevelsEquiv S.app E H i)
    | .inl p => h (level H p)
    | .inr p => h (level E p)
  refine (FilteredComplex.HodgeFiltration.ofProduct (F.coneProduct f) (S.isProduct f) R
    fun a x hx => ?_).isDegenerate
  rintro (p | p)
  · exact neg_mem (hface H (fun p => hx (.inl p)) p)
  · exact add_mem (hF (f.level p) (hx (.inl p))) (hface E (fun p => hx (.inr p)) p)

end FurtherNotions.DeligneWeight.PairFunctor

end
