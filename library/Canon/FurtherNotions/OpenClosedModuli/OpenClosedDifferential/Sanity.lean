/-
Tests for the degrees and the differential of chains on the moduli spaces of open–closed surfaces.
-/
import Canon.Lemmas.FurtherNotions.CircleCapping.CapDegree
import Canon.Lemmas.FurtherNotions.CircleCapping.LongCoordinates
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.ConstantSurfaces
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.EmptySurfaces
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.FlatChains
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Morphisms
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.NoLabels
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.SurfaceDegrees
import Canon.Models.FurtherNotions.CircleDisc
import Canon.FurtherNotions.OpenClosedModuli.OpenClosedDifferential
import Canon.StatementNotions.OpenModuli.ModuliDifferential

/-!
# Tests for chains on the moduli spaces of open–closed surfaces as a differential graded category

* The degree and the boundary of a family of surfaces.
* The disc with an incoming circle has degree `d`, and an annulus that turns a circle into an
  interval has degree `-d`.
* The identity is no boundary, and strips and annuli of any length differ from it by one.
* Composition with a surface that does not vary carries a sign.
* Without circles and D-branes there is only the empty surface.
* On open surfaces it is the category of chains on their moduli spaces.
-/

noncomputable section

universe u

open AlgebraicTopology CategoryTheory ChainFactorization ChainDGCategory Module
open StatementNotions.OpenModuli
open scoped ContinuousMap

namespace FurtherNotions.OpenClosedModuli.OpenClosedDifferentialSanity

open OpenClosedChains

variable {L K : Type u} [Field K] [CharZero K] {d e e' : ℤ} {n : ℕ} {X Y Z : OpenClosedChains K d L}

theorem surface_mem_degree (x : TwistedSimplex (det K d X.boundary Y.boundary) n e) :
    surface x ∈ homDeg (R := K) X Y (n + d * x.1.degree) :=
  surfaceChain_mem_degree x

/-- The degree of a family over a simplex: the dimension of the simplex plus `d` times the degree of
the determinant line, which is the Euler characteristic of the surfaces less the number of outgoing
open boundaries. -/
theorem surface_mem_homDeg (x : TwistedSimplex (det K d X.boundary Y.boundary) n e) :
    surface x ∈ homDeg (R := K) X Y (n + d * (finrank ℤ (relativeCohomology ℤ x.1.carrier ℤ ∅ 0) -
      finrank ℤ (relativeCohomology ℤ x.1.carrier ℤ ∅ 1) - Y.boundary.numOpen)) :=
  degree_eq_finrank x.1 ▸ surface_mem_degree x

/-- The boundary of a family over an interval is its end minus its start. -/
theorem d_surface (x : TwistedSimplex (det K d X.boundary Y.boundary) 1 e) :
    ChainDGCategory.d (R := K) X Y (surface x) =
      surface (x.comap (Fin.succAbove 0)) - surface (x.comap (Fin.succAbove 1)) :=
  SurfaceChains.boundary_surfaceChain_one x

/-- A surface that does not vary is a cycle. -/
theorem d_surface_eq_zero (x : TwistedSimplex (det K d X.boundary Y.boundary) 0 e) :
    ChainDGCategory.d (R := K) X Y (surface x) = 0 :=
  SurfaceChains.boundary_surfaceChain x

/-- The identity is no boundary. -/
theorem d_ne_id (c : X ⟶ X) : ChainDGCategory.d (R := K) X X c ≠ 𝟙 X :=
  boundary_ne_thin (.refl X.boundary) c

/-- The identity is not zero. -/
theorem id_ne_zero : 𝟙 X ≠ 0 := fun h => d_ne_id (K := K) (0 : X ⟶ X) ((map_zero _).trans h.symm)

/-- Strips and annuli of any length `l` differ from the identity by a boundary.  They are not the
identity, unless `l = 1` or there are no boundaries. -/
theorem exists_d_eq_surface_sub_id (X : OpenClosedChains K d L) {l : ℝ} (hl : 1 ≤ l) :
    ∃ (x : TwistedSimplex (det K d X.boundary X.boundary) 0 0) (c : X ⟶ X),
      (∀ k k' b z w, x.1.incoming k b z = x.1.outgoing k' b w ↔
        k = k' ∧ z.1.1 - collarCentre k = l • (w.1.1 - collarCentre k')) ∧
      ChainDGCategory.d (R := K) X X c = surface x - 𝟙 X ∧
      (Nonempty (Fin X.boundary.numClosed ⊕ Fin X.boundary.numOpen) → l ≠ 1 →
        surface x ≠ 𝟙 X) := by
  obtain ⟨x, h1, h0, hne⟩ := exists_flatChain K d X.boundary hl
  exact ⟨x.comap (Fin.succAbove 0), surface x, h0, (d_surface x).trans (congrArg _ h1),
    fun ⟨k⟩ => hne ⟨⟨k, (CircleCapping.nonempty_collar k).some⟩⟩⟩

/-- Composition with a surface that does not vary.  Its line changes places with the simplex over
which the earlier surfaces vary. -/
theorem surface_comp_surface_const {x : TwistedSimplex (det K d X.boundary Y.boundary) n e}
    {y : TwistedSimplex (det K d Y.boundary Z.boundary) 0 e'}
    {z : TwistedSimplex (det K d X.boundary Z.boundary) n (e' + e)}
    (h : IsComposite (y.comap fun _ => 0) x z) :
    surface x ≫ surface y = (((e' * n).negOnePow : ℤ) : K) • surface z :=
  comp_surfaceChain_const h

/-- The boundary of a family over an interval, glued to a surface of odd degree, is its start minus
its end. -/
theorem d_surface_comp_surface (he : Odd e')
    (x : TwistedSimplex (det K d X.boundary Y.boundary) 1 e)
    (y : TwistedSimplex (det K d Y.boundary Z.boundary) 0 e') :
    ChainDGCategory.d (R := K) X Z (surface x ≫ surface y) =
      surface (x.comap (Fin.succAbove 1)) ≫ surface y -
        surface (x.comap (Fin.succAbove 0)) ≫ surface y := by
  have hy : surface y ∈ homDeg (R := K) Y Z e' := by
    have h := SurfaceChains.surfaceChain_mem y
    rwa [Nat.cast_zero, zero_add] at h
  rw [d_comp _ hy, d_surface_eq_zero, Limits.comp_zero, zero_add, Int.negOnePow_odd _ he,
    Units.neg_smul, one_smul, d_surface, Preadditive.sub_comp, neg_sub]

/-- No boundaries. -/
abbrev empty (K : Type u) (d : ℤ) (L : Type u) : OpenClosedChains K d L :=
  ⟨⟨0, 0, Fin.elim0, Fin.elim0⟩⟩

/-- One circle. -/
abbrev circle (K : Type u) (d : ℤ) (L : Type u) : OpenClosedChains K d L :=
  ⟨⟨1, 0, Fin.elim0, Fin.elim0⟩⟩

/-- One interval, with the D-brane `a` at both ends. -/
abbrev interval (K : Type u) (d : ℤ) (a : L) : OpenClosedChains K d L :=
  ⟨⟨0, 1, fun _ => a, fun _ => a⟩⟩

/-- The disc whose boundary circle is an incoming closed boundary: a cycle of degree `d` that is no
boundary. -/
theorem exists_disc (K : Type u) [Field K] [CharZero K] (d : ℤ) (L : Type u) :
    ∃ (f : circle K d L ⟶ empty K d L) (e : ℤ) (x : TwistedSimplex (det K d _ _) 0 e),
      ContractibleSpace x.1.carrier ∧ surface x = f ∧ f ∈ homDeg (R := K) _ _ d ∧
        ChainDGCategory.d (R := K) _ _ f = 0 ∧ ∀ c, ChainDGCategory.d (R := K) _ _ c ≠ f := by
  let D := CircleDisc.family L 0
  have h : ContractibleSpace D.carrier := inferInstanceAs (ContractibleSpace CircleDisc.disc)
  have : SimplyConnectedSpace (ExtendedSimplex 0 × D.carrier) := SimplyConnectedSpace.prod
  obtain ⟨o, ho⟩ := exists_boundary_ne_of_simplyConnected K d D
  refine ⟨_, _, ofOriented ⟨D, o⟩, h, rfl, ?_, d_surface_eq_zero _, ho⟩
  have hD : D.degree = 1 := by
    rw [OpenClosedFamily.degree, D.finrank_cohomology_of_simplyConnected.1,
      D.finrank_cohomology_of_simplyConnected.2]
    rfl
  simpa [hD] using surface_mem_degree (X := circle K d L) (Y := empty K d L) (ofOriented ⟨D, o⟩)

/-- The annulus whose boundary circles are an incoming closed boundary and one with an outgoing open
boundary: a cycle of degree `-d`, which is no boundary for even `d`. -/
theorem exists_annulus (K : Type u) [Field K] [CharZero K] (d : ℤ) {L : Type u} (a : L) :
    ∃ (f : circle K d L ⟶ interval K d a) (e : ℤ) (x : TwistedSimplex (det K d _ _) 0 e),
      Nonempty (x.1.carrier ≃ₕ ({0}ᶜ : Set ℂ)) ∧ surface x = f ∧
        f ∈ homDeg (R := K) _ _ (-d) ∧ ChainDGCategory.d (R := K) _ _ f = 0 ∧
          (Even d → ∀ c, ChainDGCategory.d (R := K) _ _ c ≠ f) := by
  obtain ⟨A, g, hA⟩ := CircleCapping.exists_isCapping
    (α := (circle K d L).boundary) (β := ⟨(interval K d a).boundary, rfl⟩) (Equiv.sumEmpty _ _)
    (fun _ => rfl) (fun k => k.elim0) fun k => k.elim0
  obtain ⟨o⟩ := nonempty_orientation A
  refine ⟨_, _, ofOriented ⟨A, o⟩, ?_, rfl, ?_, d_surface_eq_zero _,
    fun hd => boundary_ne_of_even hd _⟩
  · obtain ⟨f, hf⟩ := hA.exists_isHomeomorph
    have h := (hf.isOpenEmbedding.comp (.sigmaMk (i := .inl 0))).toHomeomorphOfSurjective
      fun y => by
        obtain ⟨⟨i | i, z⟩, rfl⟩ := hf.surjective y
        exacts [⟨Subsingleton.elim i 0 ▸ z, by cases Subsingleton.elim i 0; rfl⟩, i.elim0]
    exact ⟨h.symm.toHomotopyEquiv.trans ((CircleCapping.nonempty_pieceEquiv _).some.trans
      ((collarAnnulus 0).toHomotopyEquiv.trans annulusEquiv))⟩
  · simpa [hA.degree_eq] using surface_mem_degree (X := circle K d L) (Y := interval K d a)
      (ofOriented ⟨A, o⟩)

/-- Without circles and D-branes there is only the empty surface. -/
theorem existsUnique_eq_smul_id [IsEmpty L] (hX : X.boundary.numClosed = 0) (f : X ⟶ X) :
    ∃! r : K, f = r • 𝟙 X :=
  existsUnique_of_exists_of_unique (exists_eq_smul_thin hX f) fun _ _ h h' =>
    smul_left_injective K id_ne_zero (h.symm.trans h')

/-- Without D-branes there are no surfaces from no circles to some. -/
theorem eq_zero [IsEmpty L] (hX : X.boundary.numClosed = 0) (hY : Y.boundary.numClosed ≠ 0)
    (f : X ⟶ Y) : f = 0 :=
  (subsingleton_surfaceChains hX hY).elim f 0

/-- On open surfaces the grading and the differential are those of the category of chains on their
moduli spaces. -/
theorem d_of_open {X Y : ModuliChains K d L} (f : X ⟶ Y) :
    (∀ n, f ∈ homDeg (R := K) (C := OpenClosedChains K d L) ⟨X.boundary.1⟩ ⟨Y.boundary.1⟩ n ↔
      f ∈ homDeg (R := K) X Y n) ∧
    ChainDGCategory.d (R := K) (C := OpenClosedChains K d L) ⟨X.boundary.1⟩ ⟨Y.boundary.1⟩ f =
      ChainDGCategory.d (R := K) X Y f :=
  ⟨fun _ => .rfl, rfl⟩

end FurtherNotions.OpenClosedModuli.OpenClosedDifferentialSanity

end
