import Canon.Lemmas.ComplementaryLemmas.EInfinityRing.SourceEquivalence
import Canon.Lemmas.ComplementaryLemmas.FreeEInfinity.Free

/-!
# The free `E∞` algebra corepresents the powers of the space of points

Let `R` be the cofibrant replacement of an `E∞` ring space. For algebras `C` over `R` the derived
mapping space from the free algebra `R{t₁, …, tₙ}` to `C` is then weakly equivalent to `Cⁿ`.

## Main results

* `ComplementaryLemmas.FreeEInfinity.isPiBijective_specEval`: evaluation at the generators is a weak
  homotopy equivalence from `(Spec R{t₁, …, tₙ})(C)` to `Cⁿ`.
-/

universe u

open ComplementaryLemmas.EInfinityRing CategoryTheory DeltaGeneratedQuillen EInfinityRingSpace
open HomotopyFinite
open scoped Topology Topology.Homotopy unitInterval

namespace ComplementaryLemmas.FreeEInfinity

/-- A map that lifts cubes is surjective. -/
theorem surjective_of_hasCubeLifts {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {p : C(X, Y)} (hp : HasCubeLifts p) : Function.Surjective p := fun y => by
  have : IsEmpty (Cube.boundary (Fin 0)) := ⟨fun s => s.2.choose.elim0⟩
  obtain ⟨L, -, hL⟩ := hp 0 ⟨isEmptyElim, continuous_of_discreteTopology⟩ (.const _ y) isEmptyElim
  exact ⟨L default, DFunLike.congr_fun hL default⟩

variable {P : Operad.EInfinityPair.{u}} {A Z : EInfinityRingSpace P}

/-- If the cofibrant replacement `Q A → A` has a section, composition with it is a weak equivalence
from the maps `A → Z` to the maps `Q A → Z`. -/
theorem isPiBijective_precomp_proj {s : Hom A (cofibrantReplacement A).ring}
    (hs : (cofibrantReplacement A).proj.comp s = .id A) (Z : EInfinityRingSpace P) :
    IsPiBijective (precomp (cofibrantReplacement A).proj Z) := by
  have h : Joined (s.comp (cofibrantReplacement A).proj) (.id _) := by
    refine Quotient.exact ((isPiBijective_postcomp (A := A)
      (cofibrantReplacement A).isPiBijective_proj).1.1 ?_)
    exact congrArg (fun j : Hom A A => ZerothHomotopy.mk (j.comp (cofibrantReplacement A).proj)) hs
  have h' : Joined ((cofibrantReplacement A).proj.comp s) (.id A) := hs ▸ .refl _
  exact isPiBijective_of_homotopyEquiv ⟨precomp (cofibrantReplacement A).proj Z, precomp s Z,
    precomp_homotopic h' Z, precomp_homotopic h Z⟩

/-- A continuous cube of maps `Q A → Z` is a map from `Q A` to the cubes of `Z`. -/
theorem exists_functions {m : ℕ} (b : C(I^(Fin m), Hom (cofibrantReplacement A).ring Z)) :
    ∃ g : Hom (cofibrantReplacement A).ring (functions (I^(Fin m)) Z), ∀ t x,
      (evalAt t).toContinuousMap (g.toContinuousMap x) = (b t).toContinuousMap x := by
  obtain ⟨r, hr⟩ := exists_liftRing (A := A) (p := .id Z) (b := ⟨fun s => b s.1, by fun_prop⟩)
    (c := b) (fun _ _ c h => ⟨c, h, rfl⟩) fun _ => rfl
  exact ⟨(liftSet _ _ _).snd.comp r, fun t x =>
    ((r.toContinuousMap x).2.1 t).trans (congrArg (b t).toContinuousMap (hr x))⟩

variable (R : EInfinityRingSpace P) (n : ℕ)

/-- The free algebra `R{t₁, …, tₙ}` over `R`. -/
noncomputable def freeUnder : Under R :=
  Under.mk (Y := free R (ULift.{u} (Fin n))) (freeUnit R _)

/-- The generators lift to the cofibrant replacement of the free algebra. -/
theorem exists_lift_gen (i : Fin n) :
    ∃ x, (cofibrantReplacement (freeUnder R n).right).proj.toContinuousMap x =
      freeGen R (ULift.{u} (Fin n)) ⟨i⟩ :=
  surjective_of_hasCubeLifts (cofibrantReplacement (freeUnder R n).right).hasCubeLifts_proj _

/-- Evaluation at the generators, on the derived mapping space from `R{t₁, …, tₙ}` to `C`. -/
noncomputable def specEval (C : Under R) :
    C((spec (freeUnder R n)).obj C, Fin n → C.right.carrier) :=
  ⟨fun f i => f.1.1.toContinuousMap (exists_lift_gen R n i).choose, continuous_pi fun _ =>
    (continuous_eval_const _).comp (continuous_induced_dom.comp continuous_spec_hom)⟩

/-- Over the cofibrant replacement `R` of an `E∞` ring space, evaluation at the generators is a weak
homotopy equivalence from the derived mapping space from `R{t₁, …, tₙ}` to `C`, to `Cⁿ`. -/
theorem isPiBijective_specEval (S : EInfinityRingSpace P) (n : ℕ)
    (C : Under (cofibrantReplacement S).ring) :
    IsPiBijective (specEval (cofibrantReplacement S).ring n C) := by
  let R := (cofibrantReplacement S).ring
  let F := (freeUnder R n).right
  let q : Hom (cofibrantReplacement R).ring R := (cofibrantReplacement R).proj
  let q' : Hom (cofibrantReplacement F).ring F := (cofibrantReplacement F).proj
  let u : Hom R F := freeUnit R _
  let v := (cofibrantReplacementMap u).hom
  have hv (g : Hom F C.right) : (g.comp q').comp v = (g.comp u).comp q :=
    EInfinityRing.hom_ext fun x =>
      congrArg g.toContinuousMap ((cofibrantReplacementMap u).proj_hom x)
  obtain ⟨s, hs : q.comp s = .id R⟩ := surjective_of_hasCubeLifts
    (hasCubeLifts_postcomp (A := S) (cofibrantReplacement R).hasCubeLifts_proj) (.id R)
  have hs' : q'.comp (freeDesc (v.comp s) ⟨fun i => (exists_lift_gen R n i.down).choose,
      continuous_of_discreteTopology⟩) = .id F := by
    refine free_hom_ext (fun r => ?_) fun i => (exists_lift_gen R n i.down).choose_spec
    exact ((cofibrantReplacementMap u).proj_hom _).trans
      (congrArg (fun j : Hom R R => u.toContinuousMap (j.toContinuousMap r)) hs)
  refine isPiBijective_of_precomp (HomotopyFibre.isPiBijective_map
    (isPiBijective_precomp_proj hs' C.right) (precomp v C.right) (Hom.comp C.hom q))
    (isPiBijective_of_hasCubeLifts fun m β c hβ => ?_)
  let r : C(I, I) := ⟨unitInterval.symm, unitInterval.continuous_symm⟩
  have hr (γ : C(I, Hom (cofibrantReplacement R).ring C.right)) : (γ.comp r).comp r = γ :=
    ContinuousMap.ext fun t => congrArg γ (unitInterval.symm_symm t)
  obtain ⟨L, hL, hL'⟩ := hasCubeLifts_endPathsStart (isPiBijective_precomp_proj hs C.right) m
    ⟨fun t => ⟨((β t).1.1.comp u, (β t).1.2.comp r),
      (congrArg (β t).1.2 unitInterval.symm_one).trans ((β t).2.1.trans (hv _))⟩, by
        refine (Continuous.prodMk ?_ ?_).subtype_mk _
        · exact (continuous_precomp_hom u).comp (by fun_prop)
        · exact (ContinuousMap.continuous_precomp r).comp (by fun_prop)⟩
    (.const _ (Hom.comp C.hom q))
    fun t => ((congrArg (β t).1.2 unitInterval.symm_zero).trans (β t).2.2).symm
  obtain ⟨g, hg⟩ := exists_functions (A := S) (Z := C.right) ⟨fun t => (L t).1.1, by fun_prop⟩
  let G : Hom F (functions (I^(Fin m)) C.right) := freeDesc g
    ⟨fun i => (⟨fun t => c t i.down, by fun_prop⟩ : C(I^(Fin m), C.right.carrier)),
      continuous_of_discreteTopology⟩
  have hG : Continuous fun t => (evalAt t).comp G := by
    have h : Continuous fun x : (I^(Fin m)) × F.carrier =>
        (evalAt x.1).toContinuousMap (G.toContinuousMap x.2) :=
      continuous_evalAt.comp (f := fun x : (I^(Fin m)) × F.carrier =>
        (G.toContinuousMap x.2, x.1)) (by fun_prop)
    exact continuous_induced_rng.2 (ContinuousMap.curry ⟨_, h⟩).continuous
  have hGu (t) : ((evalAt t).comp G).comp u = (L t).1.1 := EInfinityRing.hom_ext fun x => hg t x
  refine ⟨⟨fun t => ⟨((evalAt t).comp G, (L t).1.2.comp r), ?_, ?_⟩, ?_⟩, fun t => ?_, ?_⟩
  · refine (congrArg (L t).1.2 unitInterval.symm_zero).trans ((L t).2.trans ?_)
    exact (congrArg (fun j : Hom R C.right => j.comp q) (hGu t)).symm.trans (hv _).symm
  · exact (congrArg (L t).1.2 unitInterval.symm_one).trans (DFunLike.congr_fun hL' t)
  · refine (hG.prodMk ((ContinuousMap.continuous_precomp r).comp ?_)).subtype_mk _
    fun_prop
  · refine Subtype.ext (Prod.ext (free_hom_ext (fun x => ?_) fun i => ?_) ?_)
    · exact (hg _ x).trans (congrArg (fun e => e.1.1.toContinuousMap x) (hL t))
    · exact (congrFun (hβ t) i.down).trans (congrArg (β t).1.1.toContinuousMap
        (exists_lift_gen R n i.down).choose_spec)
    · exact (congrArg (fun e => e.1.2.comp r) (hL t)).trans (hr _)
  · exact ContinuousMap.ext fun t => funext fun i =>
      congrArg ((evalAt t).comp G).toContinuousMap (exists_lift_gen R n i).choose_spec

end ComplementaryLemmas.FreeEInfinity
