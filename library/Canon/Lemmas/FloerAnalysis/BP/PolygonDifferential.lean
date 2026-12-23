/-
The hat differential of a nice diagram through finite lists of polygons.
-/
import Canon.Lemmas.FloerAnalysis.BP.NoIndexZero
import Canon.Lemmas.FloerAnalysis.HS.NiceCounts
import Canon.Lemmas.FloerAnalysis.BP.PolygonDifferential.Basic

/-!
# Lists of polygons in a nice diagram

Up to their values on the curves the domains of the classes of index one of a nice diagram that
avoid the basepoints and are empty bigons or squares form a finite list.  For a path that counts
discs as in a nice diagram the differential is read off from any such list.

## Main definitions

* `FloerAnalysis.BP.CountsAsNice`: the discs are counted by the polygons.
* `FloerAnalysis.BP.IsPolygonClass`: a counted domain.
* `FloerAnalysis.BP.IsPolygonList`: a list of the counted domains without repetitions.

## Main results

* `FloerAnalysis.BP.exists_isPolygonList`: lists exist.
* `FloerAnalysis.BP.hatDifferential_eq_card`: a coefficient is the length of a list modulo two.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.BP

variable {E : PointedDiagram}

/-- Classes of index one that avoid the basepoints have an odd number of discs in all for a
polygon as domain, and no disc otherwise. -/
def CountsAsNice (E : PointedDiagram) (J : ℝ → ∀ p : SymmetricProductSpace E.Surface E.d,
    TangentSpace 𝓘(ℝ, Fin E.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin E.d → ℂ) p) : Prop :=
  ∀ (x y : E.Generator)
    (φ : WhitneyClass (torus (range ∘ E.lower)) (torus (range ∘ E.upper)) x.1 y.1),
    IsWFree (range ∘ E.lower) (range ∘ E.upper) E.w φ →
    IsMaslovIndex (range ∘ E.lower) (range ∘ E.upper) φ 1 →
      (∀ f, IsDomain (range ∘ E.lower) (range ∘ E.upper) φ f →
          (IsPolygonDomain (range ∘ E.lower) (range ∘ E.upper) 1 x.1 y.1 f ∨
            IsPolygonDomain (range ∘ E.lower) (range ∘ E.upper) 2 x.1 y.1 f) →
        Odd (⋃ (ψ : WhitneyClass (torus (range ∘ E.lower)) (torus (range ∘ E.upper)) x.1 y.1)
            (_ : IsDomain (range ∘ E.lower) (range ∘ E.upper) ψ f),
          unparametrizedModuli 𝓘(ℝ, Fin E.d → ℂ) J (torus (range ∘ E.lower))
            (torus (range ∘ E.upper)) x.1 y.1 ψ).ncard) ∧
      ((¬ ∃ f, IsDomain (range ∘ E.lower) (range ∘ E.upper) φ f ∧
          (IsPolygonDomain (range ∘ E.lower) (range ∘ E.upper) 1 x.1 y.1 f ∨
            IsPolygonDomain (range ∘ E.lower) (range ∘ E.upper) 2 x.1 y.1 f)) →
        moduliSpace 𝓘(ℝ, Fin E.d → ℂ) J (torus (range ∘ E.lower))
          (torus (range ∘ E.upper)) x.1 y.1 φ = ∅)

/-- The function is the domain of a class of index one avoiding the basepoints and an empty bigon
or square. -/
def IsPolygonClass (E : PointedDiagram) (x y : E.Generator) (f : E.Surface → ℤ) : Prop :=
  HasClass E (x : SymmetricProductSpace E.Surface E.d) y f 1 ∧ (∀ m, f (E.w m) = 0) ∧
    (IsPolygonDomain (range ∘ E.lower) (range ∘ E.upper) 1 x.1 y.1 f ∨
      IsPolygonDomain (range ∘ E.lower) (range ∘ E.upper) 2 x.1 y.1 f)

/-- The list names every counted domain once, up to the values on the curves, and nothing else. -/
structure IsPolygonList (x y : E.Generator) {κ : Type*} (dom : κ → E.Surface → ℤ) : Prop where
  /-- The listed functions are counted. -/
  isPolygonClass : ∀ k, IsPolygonClass E x y (dom k)
  /-- There are no repetitions. -/
  injective : ∀ k k', EqOn (dom k) (dom k') (offCurves (range ∘ E.lower) (range ∘ E.upper)) → k = k'
  /-- Nothing is missing. -/
  surjective : ∀ f, IsPolygonClass E x y f →
    ∃ k, EqOn f (dom k) (offCurves (range ∘ E.lower) (range ∘ E.upper))

/-- Being counted depends only on the values off the curves. -/
theorem IsPolygonClass.congr {x y : E.Generator} {f g : E.Surface → ℤ}
    (hf : IsPolygonClass E x y f)
    (h : EqOn f g (offCurves (range ∘ E.lower) (range ∘ E.upper))) : IsPolygonClass E x y g := by
  obtain ⟨hc, hw, hp⟩ := hf
  exact ⟨hc.congr h, fun m => h (E.w_notMem m) ▸ hw m,
    hp.imp (isEmptyPolygon_congr h) (isEmptyPolygon_congr h)⟩

/-- A polygon is non-negative. -/
theorem IsPolygonClass.nonneg {x y : E.Generator} {f : E.Surface → ℤ}
    (hf : IsPolygonClass E x y f) :
    ∀ p ∈ offCurves (range ∘ E.lower) (range ∘ E.upper), f p = 0 ∨ f p = 1 :=
  hf.2.2.elim (fun h => h.2.1) fun h => h.2.1

/-- A function on the regions of a nice diagram that vanishes at the basepoints is determined by
its values in the corners. -/
theorem eqOn_of_dartValue_eq
    (hnice : Manifold3.IsNiceDiagram (univ : Set E.Surface) E.lower E.upper (range E.w))
    {x y : SymmetricProductSpace E.Surface E.d} {f g : E.Surface → ℤ} {μ ν : ℤ}
    (hf : HasClass E x y f μ) (hg : HasClass E x y g ν) (hfw : ∀ m, f (E.w m) = 0)
    (hgw : ∀ m, g (E.w m) = 0)
    (h : (Cells.cellPair E).dartValue f = (Cells.cellPair E).dartValue g) :
    EqOn f g (offCurves (range ∘ E.lower) (range ∘ E.upper)) := by
  obtain ⟨φ, hφ, -⟩ := hf
  obtain ⟨ψ, hψ, -⟩ := hg
  set C := Cells.cellPair E
  have hrf : C.IsRegionConstant f := Cells.CurvePair.isRegionConstant_of_isDomain hφ
  have hrg : C.IsRegionConstant g := Cells.CurvePair.isRegionConstant_of_isDomain hψ
  intro q hq
  by_cases hd : Disjoint (C.regionOf q) (range E.w)
  · obtain ⟨e, he⟩ := (Cells.isNice_cellPair hnice).exists_corner (x := q) hq hd
    have hqm : q ∈ C.cornerRegion e := he ▸ mem_connectedComponentIn hq
    rw [hrf _ (C.cornerPoint_mem_off e) q hqm, hrg _ (C.cornerPoint_mem_off e) q hqm]
    exact congrFun h e
  · obtain ⟨_, hr, m, rfl⟩ := not_disjoint_iff.1 hd
    rw [← hrf q hq _ hr, ← hrg q hq _ hr, hfw m, hgw m]

open Classical in
/-- **A nice diagram has finitely many counted domains**: there is a finite list. -/
theorem exists_isPolygonList
    (hnice : Manifold3.IsNiceDiagram (univ : Set E.Surface) E.lower E.upper (range E.w))
    (x y : E.Generator) :
    ∃ (n : ℕ) (dom : Fin n → E.Surface → ℤ), IsPolygonList x y dom := by
  set C := Cells.cellPair E
  set K := C.dartValue '' {f | IsPolygonClass E x y f}
  have hfin : K.Finite := by
    refine (Set.Finite.pi' (t := fun _ : C.Dart => ({0, 1} : Set ℤ))
      fun _ => (Set.toFinite _)).subset ?_
    rintro _ ⟨f, hf, rfl⟩ e
    exact hf.nonneg _ (C.cornerPoint_mem_off e)
  have : Fintype K := hfin.fintype
  let σ := (Fintype.equivFin K).symm
  refine ⟨_, fun k => (σ k).2.choose, ⟨fun k => (σ k).2.choose_spec.1, fun k k' h => ?_,
    fun f hf => ?_⟩⟩
  · refine σ.injective (Subtype.ext ?_)
    rw [← (σ k).2.choose_spec.2, ← (σ k').2.choose_spec.2]
    exact funext fun e => h (C.cornerPoint_mem_off e)
  · refine ⟨σ.symm ⟨_, f, hf, rfl⟩, ?_⟩
    have h := (σ (σ.symm ⟨_, f, hf, rfl⟩)).2.choose_spec
    exact eqOn_of_dartValue_eq hnice hf.1 h.1.1 hf.2.1 h.1.2.1
      (by rw [h.2, Equiv.apply_symm_apply])

/-- **A coefficient of the differential** is the length of a list of polygons modulo two. -/
theorem hatDifferential_eq_card (hform : HasIndexFormula E)
    {J : ℝ → ∀ p : SymmetricProductSpace E.Surface E.d,
      TangentSpace 𝓘(ℝ, Fin E.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin E.d → ℂ) p}
    (hJ : CountsAsNice E J) {x y : E.Generator} {κ : Type*} [Fintype κ]
    {dom : κ → E.Surface → ℤ} (h : IsPolygonList x y dom) :
    E.hatDifferential J (Finsupp.single x 1) y = (Fintype.card κ : ZMod 2) := by
  refine hatDifferential_single_apply_eq_card E (hJ x y) (hform x y) dom (fun k => ?_)
    h.injective fun φ f hφ hw hμ hp => h.surjective f ⟨⟨φ, hφ, hμ⟩, ?_, hp⟩
  · obtain ⟨⟨φ, hφ, hμ⟩, hw, hp⟩ := h.isPolygonClass k
    exact ⟨φ, hφ, (hφ.isWFree_iff fun m => E.w_notMem m).2 hw, hμ, hp⟩
  · exact (hφ.isWFree_iff fun m => E.w_notMem m).1 hw

end FloerAnalysis.BP
