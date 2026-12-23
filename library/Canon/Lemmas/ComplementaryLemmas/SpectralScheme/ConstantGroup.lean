import Canon.Lemmas.ComplementaryLemmas.SpectralScheme.Spec

/-!
# The trivial group over a ring spectrum

All values of a constant diagram of derived schemes with value `Spec A` are isomorphic to its base,
so it is the trivial commutative group scheme over `A`.
-/

open CategoryTheory Limits Opposite TopologicalSpace FurtherNotions AlgebraicGeometry
  AlgebraicGeometry.Spectral

namespace ComplementaryLemmas.SpectralScheme

variable {J : Type*} [Category* J] {z : J} (hz : IsTerminal z) (A : CommutativeRingSpectrum)

instance : IsIso (toSpec.app (spec A)) :=
  (asIso (Spec (homotopyRing.obj A)).toSpecΓ ≪≫ Scheme.Spec.mapIso
    (@asIso _ _ _ _ _ ((spec A).shadow.isIso_app ⊤ ⟨⟨PUnit.unit, trivial⟩,
      isAffineOpen_top (Spec (homotopyRing.obj A))⟩)).op).isIso_hom

instance (j : J) : IsIso ((overBase hz ((Functor.const J).obj (spec A))).obj j).hom :=
  inferInstanceAs (IsIso (scheme.map (𝟙 (spec A)) ≫ toSpec.app (spec A)))

/-- The underlying schemes of a constant diagram are all isomorphic to the base. -/
noncomputable def isTerminalOverBase (j : J) :
    IsTerminal ((overBase hz ((Functor.const J).obj (spec A))).obj j) :=
  Over.mkIdTerminal.ofIso (Over.isoMk (asIso ((overBase hz _).obj j).hom).symm
    (IsIso.inv_hom_id _))

instance : PreservesFiniteProducts (overBase hz ((Functor.const J).obj (spec A))) where
  preserves _ := ⟨⟨fun _ => ⟨{
    lift _ := (isTerminalOverBase hz A _).from _
    fac _ _ := (isTerminalOverBase hz A _).hom_ext _ _
    uniq _ _ _ := (isTerminalOverBase hz A _).hom_ext _ _ }⟩⟩⟩

theorem isFlatOverBase_const : IsFlatOverBase hz ((Functor.const J).obj (spec A)) := fun j W _ => by
  have h : (functions.map (((Functor.const J).obj (spec A)).map (hz.from j))).unop ≫
      (spec A).space.presheaf.map W.leTop.op = 𝟙 A :=
    (Category.comp_id _).trans (congrArg Quiver.Hom.unop (functions.map_id (spec A)))
  exact h ▸ isFlatMap_id

/-- An isomorphism is geometrically connected. -/
theorem geometricallyConnected_of_isIso {X Y : Scheme.{0}} (p : X ⟶ Y) [IsIso p] :
    GeometricallyConnected p :=
  ⟨fun K _ y Z fst snd hZ => by
    have : IsIso snd := hZ.isIso_snd_of_isIso
    exact snd.homeomorph.symm.surjective.connectedSpace snd.homeomorph.symm.continuous⟩

/-- The trivial group is a commutative group scheme. -/
theorem commGroups_const : commGroups ((Functor.const _).obj (spec A)) :=
  ⟨isFlatOverBase_const _ _, inferInstance⟩

/-- The trivial group is an abelian scheme. -/
theorem isAbelianScheme_const :
    ClassicalShadow.IsAbelianScheme ((Functor.const _).obj (spec A)) := by
  let h := isTerminalOverBase isTerminalLattice A (lattice 1)
  let g : GrpObj (pointedScheme (commGroups_const A)).right :=
    { one := h.from _
      mul := h.from _
      inv := h.from _
      one_mul := h.hom_ext _ _
      mul_one := h.hom_ext _ _
      mul_assoc := h.hom_ext _ _
      left_inv := h.hom_ext _ _
      right_inv := h.hom_ext _ _ }
  have : IsIso (pointedScheme (commGroups_const A)).right.hom :=
    inferInstanceAs (IsIso ((overBase isTerminalLattice _).obj (lattice 1)).hom)
  have := geometricallyConnected_of_isIso (pointedScheme (commGroups_const A)).right.hom
  exact ⟨commGroups_const A, g, h.hom_ext _ _, ⟨⟩⟩

/-- Over a ring spectrum with `π₀A = 0` the trivial group is an elliptic curve, since all schemes
are empty. -/
theorem strictEllipticCurves_const [Subsingleton (homotopyRing.obj A)] :
    ClassicalShadow.strictEllipticCurves ((Functor.const _).obj (spec A)) :=
  ⟨isAbelianScheme_const A, ⟨fun x =>
    isEmptyElim (α := PrimeSpectrum (homotopyRing.obj A)) x⟩⟩

/-- An isomorphism is not smooth of relative dimension one. -/
theorem not_smoothOfRelativeDimension_one {X Y : Scheme.{0}} (p : X ⟶ Y) [IsIso p] [Nonempty X] :
    ¬ SmoothOfRelativeDimension 1 p := fun hd => by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨U, hU, V, hV, hx, e, h⟩ := hd.exists_isStandardSmoothOfRelativeDimension x
  have hu : (p.appLE U V e).hom.FormallyUnramified := p.formallyUnramified_appLE hU hV e
  have : Nonempty V := ⟨⟨x, hx⟩⟩
  let _ := (p.appLE U V e).hom.toAlgebra
  have h1 : Algebra.IsStandardSmoothOfRelativeDimension 1 Γ(Y, U) Γ(X, V) := h
  have h2 : Algebra.FormallyUnramified Γ(Y, U) Γ(X, V) := hu
  have := h1.rank_kaehlerDifferential
  rw [rank_subsingleton'] at this
  exact absurd this (by norm_num)

end ComplementaryLemmas.SpectralScheme
