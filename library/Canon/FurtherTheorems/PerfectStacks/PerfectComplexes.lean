import Canon.Lemmas.FurtherTheory.DerivedGeometry.QCPullbackMonoidal
import Canon.Lemmas.InfinityCat.Operators.Functor

/-!
# Perfect complexes on a prestack

The perfect complexes on a prestack over any commutative ring form a symmetric monoidal
infinity-category under the tensor product of quasi-coherent sheaves, and pullback of sheaves
restricts to a monoidal functor between these.

## Main definitions

* `FurtherTheorems.PerfectStacks.perfTensor Y`, with `perfProj Y` to pointed finite sets: the
  symmetric monoidal infinity-category of perfect complexes on `Y`.
* `FurtherTheorems.PerfectStacks.perfMonoidalPullback f`: pullback of perfect complexes along `f`.
-/

universe u

open CategoryTheory Simplicial Limits SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace FurtherTheorems.PerfectStacks

/-- For a symmetric monoidal infinity-category `p : C^⊗ ⟶ N(Fin_*)` and a class `D` of objects, the
full simplicial subset of `C^⊗` on the families all of whose entries lie in `D`.  The `i`-th entry
of a family over `{*, 1, …, n}` is the end of a coCartesian edge over `ρ^i`. -/
def familiesIn {C : SSet.{u}} (p : C ⟶ NFin.{u}) (D : Set ((underlying p : SSet.{u}) _⦋0⦌)) :
    C.Subcomplex :=
  InfinityCat.fullSubcomplex C {x | ∀ n : ℕ, p.app _ x = NFin.pt n → ∀ i : Fin n,
    ∃ y ∈ D, ∃ e : Edge x y.1, p.app _ e.edge = (NFin.rho n i).edge ∧ IsCoCartesianEdge p e.edge}

variable {k : Type u} [CommRing k]

/-- The total space of the symmetric monoidal infinity-category `Perf(Y)` of perfect complexes on a
prestack `Y`: its objects over `{*, 1, …, n}` are the families of `n` perfect complexes, and it is
full in the symmetric monoidal infinity-category of quasi-coherent sheaves.

See more: gaitsgory-rozenblyum-vol1 p.200 ; ben-zvi-francis-nadler-integral-transforms p.17
Convention: perfect complexes are the dualisable sheaves, kept with their tensor product; k is any commutative ring and Y any prestack. -/
def perfTensor (Y : Prestack k) : (QCTensor Y : SSet.{u + 1}).Subcomplex :=
  familiesIn (qcProj Y) {M | IsDualisable (qcProj Y) M}

/-- The map of `Perf(Y)` to pointed finite sets, which makes the perfect complexes on a prestack a
symmetric monoidal infinity-category.

See more: ben-zvi-francis-nadler-integral-transforms p.17
Convention: symmetric monoidal infinity-categories lie over the nerve of pointed finite sets. -/
abbrev perfProj (Y : Prestack k) : (perfTensor Y : SSet.{u + 1}) ⟶ NFin.{u + 1} :=
  (perfTensor Y).ι ≫ qcProj Y

/-- Pullback carries perfect complexes to perfect complexes. -/
theorem range_qcPullback_le {X Y : Prestack k} (f : X ⟶ Y) :
    Subcomplex.range ((perfTensor Y).ι ≫ qcPullback f) ≤ perfTensor X := by
  have hf := FurtherTheory.QCPullback.isSymMonFunctor f
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  refine range_le_fullSubcomplex _ fun z n hn i => ?_
  obtain ⟨y, hy, e, he, hc⟩ := (vertex_mem_fullSubcomplex_iff z.1).1 z.2 n
    ((congrArg (fun φ => φ.app _ z.1) (qcPullback_proj f)).symm.trans hn) i
  exact ⟨(underlyingMap (qcPullback f) hf.1).app _ y,
    Operators.isDualisable_map (C := ⟨_, _, isSymmetricMonoidal_qcProj hq Y⟩)
      (D := ⟨_, _, isSymmetricMonoidal_qcProj hq X⟩) hf hy, e.map (qcPullback f),
    (congrArg (fun φ => φ.app _ e.edge) (qcPullback_proj f)).trans he, hf.2 _ hc⟩

/-- Pullback of perfect complexes along a map of prestacks, as a monoidal functor: the restriction
of the pullback of quasi-coherent sheaves, on the monoidal infinity-categories underlying the
symmetric monoidal ones.

See more: gaitsgory-rozenblyum-vol1 p.200 ; ben-zvi-francis-nadler-integral-transforms p.17
Convention: the functor is kept with its monoidal structure; monoidal infinity-categories are taken over `N(Δᵒᵖ)`, by restriction along the cut functor. -/
def perfMonoidalPullback {X Y : Prestack k} (f : X ⟶ Y) :
    associativeMonoidalTotal (perfProj Y) ⟶ associativeMonoidalTotal (perfProj X) :=
  pullback.map _ _ _ _ (Subcomplex.lift ((perfTensor Y).ι ≫ qcPullback f) (range_qcPullback_le f))
    (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id, Subcomplex.lift_ι_assoc, Category.assoc, qcPullback_proj])
    ((Category.comp_id _).trans (Category.id_comp _).symm)

end FurtherTheorems.PerfectStacks
