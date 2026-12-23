import Canon.AlgebraicTopology.Spectrum.EInfinityRing.OperadOverL
import Canon.Lemmas.ComplementaryLemmas.OperadOverL.Cofree
import Canon.Lemmas.ComplementaryLemmas.OperadOverL.FreeAlgebra
import Canon.Lemmas.ComplementaryLemmas.OperadOverL.GeneratedPower
import Canon.Lemmas.ComplementaryLemmas.OperadOverL.SphereAction
import Canon.Lemmas.ComplementaryLemmas.OperadOverL.SphereNontrivial
import Canon.Lemmas.ComplementaryLemmas.OperadOverL.Wedge.Formula
import Canon.Lemmas.ComplementaryLemmas.OperadOverL.ZeroAlgebras

/-!
# Operads over the linear isometries operad: tests

Every operad over the linear isometries operad has at most one free-algebra monad. For compactly
generated spaces the usual formula for it is a wedge of twisted half-smash products over the
symmetric groups. The sphere spectrum is an algebra over every operad.
-/

noncomputable section

namespace ComplementaryLemmas.OperadTests

universe u v w

open CategoryTheory CoordinateFree OnePoint OperadOverL ZeroUniverse
open WithLp (toLp)

section General

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- The unit of an operad is the only right unit. -/
theorem eq_one (C : OperadOverL.{u, w} U) (e : C.ops 1)
    (h : ∀ c : C.ops 1, C.comp (fun _ : Fin 1 => 1) c (fun _ => e) = relabel C.toSigmaObjectOverL
      ((Equiv.sigmaUnique (Fin 1) fun _ => Fin 1).symm.trans finSigmaFinEquiv) c) : e = C.one := by
  have hinj {m n : ℕ} (e e' : Fin m ≃ Fin n) (hm : m = 1) {c c' : C.ops m}
      (h : relabel C.toSigmaObjectOverL e c = relabel C.toSigmaObjectOverL e' c') : c = c' := by
    obtain rfl : m = n := Fin.equiv_iff_eq.1 ⟨e⟩
    subst hm
    rw [Subsingleton.elim e 1, Subsingleton.elim e' 1] at h
    exact (C.act_one c).symm.trans (h.trans (C.act_one c'))
  exact hinj _ _ rfl ((C.one_comp e).symm.trans (h C.one))

/-- The composition of operations is continuous if the spaces of operations are compact Hausdorff
spaces. -/
theorem continuous_comp_of_compactSpace (C : OperadOverL.{u, w} U) {k : ℕ} (js : Fin k → ℕ)
    [CompactSpace (C.ops k)] [T2Space (C.ops k)] [∀ i, CompactSpace (C.ops (js i))]
    [∀ i, T2Space (C.ops (js i))] :
    Continuous fun p : C.ops k × ∀ i, C.ops (js i) => C.comp js p.1 p.2 :=
  C.continuous_comp js _ ⟨Prod.fst, continuous_fst⟩ ⟨Prod.snd, continuous_snd⟩

/-- The twisted half-smash product `T ⋉ (X₁ ∧ ⋯ ∧ Xₙ)` exists: there is a spectrum `Z` such that
every map from `T ⋉ (X₁ ∧ ⋯ ∧ Xₙ)` to a spectrum is given by exactly one map of spectra on `Z`. -/
theorem exists_twistedHalfSmash {T : Type u} [TopologicalSpace T] {n : ℕ}
    (ξ : C(T, LinearIsometrySpace (PiLp 2 fun _ : Fin n => U) U))
    (X : Fin n → Prespectrum.{u, u} (IndexingSet.univ : IndexingSet U)) :
    ∃ (Z : Spectrum.{u, u} (IndexingSet.univ : IndexingSet U)) (θ : SmashFamily ξ X Z.obj),
      ∀ (Y : Spectrum.{u, u} (IndexingSet.univ : IndexingSet U)) (g : SmashFamily ξ X Y.obj),
        ∃! φ : Z ⟶ Y, ∀ t V W h x, φ.hom.map W (θ.map t V W h x) = g.map t V W h x :=
  SmashFamily.exists_universal ξ X

/-- `TX = ⋁ C(n) ⋉ X^(n) / Σₙ` for a spectrum `X` of compactly generated spaces: invariant maps `gₙ`
from the `C(n) ⋉ X^(n)` to a spectrum `Y` are given by exactly one map of spectra `TX → Y`. -/
theorem existsUnique_wedge {C : OperadOverL.{u, u} U} (T : OperadMonad.{u, u, u} C)
    (X : Spectrum.{u, u} (IndexingSet.univ : IndexingSet U))
    [∀ V, UCompactlyGeneratedSpace.{u} (X.obj.space V)]
    (Y : Spectrum.{u, u} (IndexingSet.univ : IndexingSet U))
    (g : ∀ n, SmashFamily (C.aug n) (fun _ => X.obj) Y.obj)
    (hg : ∀ {n : ℕ} (c : C.ops n) (σ : Equiv.Perm (Fin n))
      (V : Fin n → (IndexingSet.univ : IndexingSet U)) W h h' (x : ∀ i, X.obj.space (V i)),
        (g n).map (C.act c σ) (fun i => V (σ i)) W h' (fun i => x (σ i)) = (g n).map c V W h x) :
    ∃! φ : T.toMonad.obj X ⟶ Y, ∀ {n : ℕ} (c : C.ops n)
      (V : Fin n → (IndexingSet.univ : IndexingSet U)) W h (x : ∀ i, X.obj.space (V i)),
        φ.hom.map W (((T.action X).family n).map c V W h fun i =>
          (T.toMonad.η.app X).hom.map (V i) (x i)) = (g n).map c V W h x :=
  Wedge.existsUnique_freeAlgebra T FunctionSpectrum.isTested_of_compactlyGenerated hg

variable {C : OperadOverL.{u, w} U}

/-- The free-algebra monad is unique up to isomorphism. -/
theorem monad_unique (T T' : OperadMonad.{u, v, w} C) : Nonempty (T.toMonad ≅ T'.toMonad) :=
  T.nonempty_iso T'

/-- The sphere spectrum is an algebra over every operad. The vectors of `V` are distinct points of
its level `V`, and the operation of `c` takes them to their image under the isometry of `c`. -/
theorem exists_sphereAction (C : OperadOverL.{u, u} U) :
    ∃ (S : Spectrum.{u, u} (IndexingSet.univ : IndexingSet U)) (b : C.Action S)
      (p : ∀ V : (IndexingSet.univ : IndexingSet U), V.1 → S.obj.space V),
      (∀ V, Function.Injective (p V)) ∧ (∀ V v, p V v ≠ S.obj.base V) ∧
        ∀ {n : ℕ} (c : C.ops n) V W h (v : ∀ i, (V i).1) (w : W.1),
          (w : U) = C.aug n c (toLp 2 fun i => (v i : U)) →
            (b.family n).map c V W h (fun i => p (V i) (v i)) = p W w := by
  refine ⟨Sphere.sphere U, Sphere.action C, Sphere.point, Sphere.point_injective,
    Sphere.point_ne_base, fun c V W h v w hw => ?_⟩
  obtain rfl : W = IndexingSet.imageLevel (C.aug _ c) V := Subtype.ext h
  exact (Sphere.action_point C c V v).trans (congrArg _ (Subtype.ext hw.symm))

/-- A commutative monoid with zero gives an algebra over every operad. -/
example (C : OperadOverL.{u, w} U) (M : Type v) [CommMonoidWithZero M] :
    C.Action (FoundationalLemmas.CofreeMonoid.spectrum (U := U) M) :=
  cofreeAction M C

end General

section Zero

attribute [local instance] powersTopology discreteTopology_powers

/-- Over the zero space a map out of a smash product is a function that is based in each variable
and continuous along compact Hausdorff spaces. -/
example {T : Type w} [TopologicalSpace T] {n : ℕ}
    (ξ : C(T, LinearIsometrySpace (PiLp 2 fun _ : Fin n => Zero) Zero))
    {Z : Fin n → Type v} [∀ i, TopologicalSpace (Z i)] (z : ∀ i, Z i)
    {Z' : Type v} [TopologicalSpace Z'] (z' : Z')
    (θ : SmashFamily ξ (fun i => (ofBased (Z i) (z i)).obj) (ofBased Z' z').obj) :
    ∃ F h₀ hF, θ = family ξ z z' F h₀ hF :=
  exists_eq_family ξ z z' θ

end Zero

end ComplementaryLemmas.OperadTests

end
