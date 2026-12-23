/-
Small fillers and representatives of objects under a vertex.
-/
import Canon.Lemmas.InfinityCat.LeftFibrationInvertible
import Canon.Lemmas.InfinityCat.PresentableLimits.OverObjects
import Canon.Lemmas.InfinityCat.PrLLimits.ArrowEnds
import Canon.Lemmas.InfinityCat.PrLLimits.PullbackSmall
import Canon.Lemmas.InfinityCat.SectionsSmall.FunctorCategory
import Canon.Lemmas.InfinityCat.SectionsSmall.Invariance
import Canon.Lemmas.InfinityCat.SolutionSet.UnderObjectsEdge

/-!
# Representatives of objects under a vertex

In a quasicategory with small fillers the edges between two vertices have, up to homotopy with
fixed ends, a small set of representatives.  So the objects of `c / G` that lie over a small set
of vertices have, up to invertible edges, a small set of representatives.  The objects under a
vertex also inherit small fillers.

## Main results

* `FieldTheoryResults.DefectTriple.exists_small_underObjects_representatives_invertible`.
* `FieldTheoryResults.DefectTriple.hasSmallFillers_underObjects`.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.underObjects

namespace FieldTheoryResults.DefectTriple

variable {C D : SSet.{u}}

/-- A small set of edges between two vertices meets every edge up to a homotopy with fixed ends,
given as a family of edges along the interval. -/
theorem exists_small_edges (hC : HasSmallFillers.{w} C) (a b : C _⦋0⦌) :
    ∃ T : Set (Edge a b), Small.{w} T ∧ ∀ e : Edge a b, ∃ r ∈ T, ∃ H : Δ[1] ⊗ Δ[1] ⟶ C,
      ι₀ ≫ H = SSet.const a ∧ ι₁ ≫ H = SSet.const b ∧
        (stdSimplex.δ 1 ▷ Δ[1]) ≫ H = snd Δ[0] Δ[1] ≫ SSet.yonedaEquiv.symm e.edge ∧
        (stdSimplex.δ 0 ▷ Δ[1]) ≫ H = snd Δ[0] Δ[1] ≫ SSet.yonedaEquiv.symm r.edge := by
  by_cases hne : Nonempty (Edge a b)
  swap
  · exact ⟨∅, inferInstance, fun e => (hne ⟨e⟩).elim⟩
  obtain ⟨e₀⟩ := hne
  let A : (Δ[1] : SSet.{u}).Subcomplex := ∂Δ[1]
  have hend : ∀ e : Edge a b,
      (SSet.yonedaEquiv.symm e.edge).app _ (stdSimplex.obj₀Equiv.symm 0) = a ∧
        (SSet.yonedaEquiv.symm e.edge).app _ (stdSimplex.obj₀Equiv.symm 1) = b := fun e =>
    ⟨(δ_yonedaEquiv_eq_app _ 1).symm.trans
        ((congrArg (C.δ 1) (Equiv.apply_symm_apply _ _)).trans e.src_eq),
      (δ_yonedaEquiv_eq_app _ 0).symm.trans
        ((congrArg (C.δ 0) (Equiv.apply_symm_apply _ _)).trans e.tgt_eq)⟩
  obtain ⟨R, hR, -, hcov⟩ := hC 0 (A.ι ≫ SSet.yonedaEquiv.symm e₀.edge)
  refine ⟨{r | SSet.yonedaEquiv.symm r.edge ∈ R}, small_of_injective
    (f := fun r => (⟨_, r.2⟩ : R)) (fun r r' h => Subtype.ext
      (Edge.ext (SSet.yonedaEquiv.symm.injective (congrArg Subtype.val h)))), fun e => ?_⟩
  obtain ⟨r, hr, hγr⟩ := hcov (SSet.yonedaEquiv.symm e.edge) (boundary_one_hom_ext
    ((hend e).1.trans (hend e₀).1.symm) ((hend e).2.trans (hend e₀).2.symm))
  have hrA : ∀ i, r.app _ (stdSimplex.obj₀Equiv.symm i) =
      (SSet.yonedaEquiv.symm e.edge).app _ (stdSimplex.obj₀Equiv.symm i) := fun i =>
    congrArg (fun ψ : (A : SSet.{u}) ⟶ C => ψ.app _
      ⟨stdSimplex.obj₀Equiv.symm i, by simp [A, boundary_obj_eq_univ]⟩) hγr.comp_eq
  refine ⟨Edge.mk (SSet.yonedaEquiv r)
    ((δ_yonedaEquiv_eq_app r 1).trans ((hrA 0).trans (hend e).1))
    ((δ_yonedaEquiv_eq_app r 0).trans ((hrA 1).trans (hend e).2)),
    show SSet.yonedaEquiv.symm (SSet.yonedaEquiv r) ∈ R by rwa [Equiv.symm_apply_apply], ?_⟩
  obtain ⟨H, H₀, H₁, HA⟩ := hγr
  have hH : ∀ (i : Fin 2) m (z : (Δ[1] : SSet.{u}).obj m),
      H.app m (endSimplex m i, z) =
        (SSet.yonedaEquiv.symm e.edge).app m (endSimplex m i) := fun i m z =>
    congrArg (fun ψ : (A : SSet.{u}) ⊗ Δ[1] ⟶ C => ψ.app m
      (⟨endSimplex m i, A.map _ (by simp [A, boundary_obj_eq_univ])⟩, z)) HA
  refine ⟨(β_ _ _).hom ≫ H, ?_, ?_, ?_, ?_⟩
  · ext m z
    refine (hH 0 m z).trans ?_
    rw [endSimplex, NatTrans.naturality_apply, (hend e).1]
    rfl
  · ext m z
    refine (hH 1 m z).trans ?_
    rw [endSimplex, NatTrans.naturality_apply, (hend e).2]
    rfl
  · rw [← H₀]
    ext ⟨⟨q⟩⟩ ⟨z, s⟩
    exact congrArg (fun y => H.app (op ⦋q⦌) (s, y)) (SSet.stdSimplex.ext _ _ fun l =>
      (by decide : ∀ c : Fin 1, (1 : Fin 2).succAbove c = 0) (z l))
  · refine Eq.trans ?_ (congrArg (snd _ _ ≫ ·) (SSet.yonedaEquiv.symm_apply_apply r).symm)
    rw [← H₁]
    ext ⟨⟨q⟩⟩ ⟨z, s⟩
    exact congrArg (fun y => H.app (op ⦋q⦌) (s, y)) (SSet.stdSimplex.ext _ _ fun l =>
      (by decide : ∀ c : Fin 1, (0 : Fin 2).succAbove c = 1) (z l))

/-- The objects under `c` that lie over a small set of vertices have a small set of
representatives up to invertible edges. -/
theorem exists_small_underObjects_representatives_invertible [Quasicategory C] [Quasicategory D]
    (hC : HasSmallFillers.{w} C) (G : D ⟶ C) (c : C _⦋0⦌) (T : Set (D _⦋0⦌)) [Small.{w} T] :
    ∃ S : Set ((underObjects G c) _⦋0⦌), Small.{w} S ∧ ∀ y, (base G c).app _ y ∈ T →
      ∃ r ∈ S, ∃ e : Edge y r, Nonempty e.InvStruct := by
  choose R hR hcov using fun t : T => exists_small_edges hC c (G.app _ t.1)
  refine ⟨Set.range fun p : Σ t : T, R t => ofEdge (G := G) p.2.1, ?_, fun y hy => ?_⟩
  · have : ∀ t, Small.{w} (R t) := hR
    exact small_range _
  obtain ⟨t, g, rfl⟩ := exists_ofEdge_eq y
  rw [base_ofEdge] at hy
  obtain ⟨r, hr, H, h₀, h₁, hy', hr'⟩ := hcov ⟨t, hy⟩ g
  let f : Δ[1] ⟶ underObjects G c :=
    mk (SSet.const t) H h₀ (h₁.trans (const_comp _ _).symm)
  have hy₁ : (underObjects G c).δ 1 (SSet.yonedaEquiv f) = ofEdge g := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    refine congrArg SSet.yonedaEquiv (hom_ext ?_ ?_)
    · rw [Category.assoc, mk_base, mk_base, comp_const]
    · rw [homotopy_comp, homotopy_mk, homotopy_mk, hy']
  have hr₀ : (underObjects G c).δ 0 (SSet.yonedaEquiv f) = ofEdge r := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    refine congrArg SSet.yonedaEquiv (hom_ext ?_ ?_)
    · rw [Category.assoc, mk_base, mk_base, comp_const]
    · rw [homotopy_comp, homotopy_mk, homotopy_mk, hr']
  have := quasicategory G c
  have hinv : (underObjects G c).IsInvertibleEdge (SSet.yonedaEquiv f) :=
    (leftFibrations_base G c).isInvertibleEdge_of_map ⟨(Edge.InvStruct.invStructId t).ofEq (by
      change _ = (base G c).app _ (SSet.yonedaEquiv f)
      rw [← SSet.yonedaEquiv_comp, mk_base]
      exact (SSet.yonedaEquiv_const_one t).symm)⟩
  let ε := Edge.mk (SSet.yonedaEquiv f) hy₁ hr₀
  exact ⟨_, ⟨⟨⟨t, hy⟩, r, hr⟩, rfl⟩, ε, nonempty_invStruct_of_isIso_homMk ε
    ((isInvertibleEdge_iff_isIso_homMk ε).1 hinv)⟩

/-- The objects under a vertex along a functor between quasicategories with small fillers have
small fillers. -/
theorem hasSmallFillers_underObjects [Quasicategory C] [Quasicategory D]
    (hC : HasSmallFillers.{w} C) (hD : HasSmallFillers.{w} D) (G : D ⟶ C) (c : C _⦋0⦌) :
    HasSmallFillers.{w} (underObjects G c) := by
  obtain ⟨hQ, hP, hi, -⟩ := isIsofibration_arrowEnds C
  exact HasSmallFillers.of_isPullback (IsPullback.of_hasPullback _ _).flip hD
    (hC.functors fun d => by obtain ⟨⟨m⟩⟩ := d; exact Countable.toSmall _) (hC.prod hC)

end FieldTheoryResults.DefectTriple
