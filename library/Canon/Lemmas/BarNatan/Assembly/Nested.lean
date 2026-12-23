/-
Surroundings of tangle diagrams from planar arc diagrams, and surroundings inside surroundings.
-/
import Canon.Lemmas.BarNatan.Assembly.Assoc
import Canon.Lemmas.BarNatan.Assembly.TrivialSurroundings

/-!
# Surroundings inside surroundings

Surroundings of tangle diagrams come from planar arc diagrams with tangle diagrams in all holes but
one, whichever hole is free, and surroundings can be placed into surroundings.

## Main results

* `BarNatan.TangleContext.exists_of_assembly`: a tangle diagram that is put together from tangle
  diagrams is each of them with surroundings.
* `BarNatan.TangleContext.exists_nested`: surroundings inside surroundings are surroundings.
-/

namespace BarNatan

open ArcDiagram

namespace TangleContext

variable {s s' s'' : List Bool}

/-- **Surroundings from a planar arc diagram** with tangle diagrams in all holes but the first. -/
theorem exists_of_code {n : ℕ} {ss : Fin (n + 1) → List Bool}
    (D : OrientedPlanarArcCode (Fin (n + 1)) ss s') (hs : ss 0 = s)
    (T : ∀ j : Fin n, OrientedTangleDiagram (ss j.succ)) :
    ∃ E : TangleContext s s', ∃ h : E.holes = n,
      (∀ j, (⟨_, E.piece j⟩ : Σ t, OrientedTangleDiagram t) = ⟨_, T (j.cast h)⟩) ∧
      ∀ (X : OrientedTangleDiagram s) (P : ∀ i, OrientedTangleDiagram (ss i))
        (U : OrientedTangleDiagram s'), HEq (P 0) X → (∀ j, P (Fin.succ j) = T j) →
          D.Assembly P U → ∃ e r π, (E.fill X).IsRelabelling U e r π := by
  obtain ⟨s₀, t, rfl⟩ : ∃ s₀ t, ss = withActiveString s₀ t :=
    ⟨ss 0, fun j => ss j.succ, (Fin.cons_self_tail ss).symm⟩
  obtain rfl : s₀ = s := hs
  refine ⟨⟨n, t, D, T⟩, rfl, fun _ => rfl, fun X P U h0 hP A => ?_⟩
  obtain rfl : P = withActive X T := funext fun i => by
    cases i using Fin.cases with
    | zero => exact eq_of_heq h0
    | succ j => exact hP j
  let E : TangleContext s₀ s' := ⟨n, t, D, T⟩
  obtain ⟨S, -⟩ := (D.compositeAssembly (withActive X T) (E.region X) (E.seam X)
    (E.isRegionGluing X)).exists_renaming A fun i => .refl _
  obtain ⟨π, h, -⟩ := S.exists_isRelabelling
  exact ⟨_, _, π, h⟩

/-- **Any hole can be the free one.**  A tangle diagram that is put together from tangle diagrams is
each of them with surroundings. -/
theorem exists_of_assembly {n : ℕ} {ss : Fin n → List Bool} {s : List Bool}
    {D : OrientedPlanarArcCode (Fin n) ss s} {V : ∀ i, OrientedTangleDiagram (ss i)}
    {U : OrientedTangleDiagram s} (A : D.Assembly V U) (i₀ : Fin n) :
    ∃ E : TangleContext (ss i₀) s, E.holes + 1 = n ∧
      (∀ j, ∃ i ≠ i₀, (⟨_, E.piece j⟩ : Σ t, OrientedTangleDiagram t) = ⟨_, V i⟩) ∧
      ∃ e r π, (E.fill (V i₀)).IsRelabelling U e r π := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i₀.isLt; omega⟩
  choose R hR using OrientedPlanarArcCode.exists_radial
  let τ : (Σ _ : Fin (n + 1), Fin 1) ≃ Fin (n + 1) :=
    (Equiv.sigmaUnique _ _).trans (Equiv.swap i₀ 0)
  have hτ : τ.symm 0 = ⟨i₀, 0⟩ := (Equiv.symm_apply_eq τ).2 (Equiv.swap_apply_left _ _).symm
  obtain ⟨E, hE, hp, h⟩ := exists_of_code (s := ss i₀)
    (OrientedPlanarArcCode.substCode D (fun i => R (ss i)) τ)
    (congrArg (fun x : Σ _ : Fin (n + 1), Fin 1 => ss x.1) hτ) fun j => V (τ.symm j.succ).1
  refine ⟨E, congrArg (· + 1) hE, fun j => ⟨(τ.symm (j.cast hE).succ).1, fun h0 => ?_, ?_⟩,
    h (V i₀) (fun c => V (τ.symm c).1) U ?_ (fun _ => rfl)
      (A.assoc (E := fun i => R (ss i)) (P := fun x => V x.1)
        (fun i => (R (ss i)).radialAssembly (hR _) (V i)) τ)⟩
  · have h1 : τ.symm (j.cast hE).succ = ⟨i₀, 0⟩ :=
      Sigma.ext h0 (heq_of_eq (Subsingleton.elim (α := Fin 1) _ _))
    exact Fin.succ_ne_zero _ (τ.symm.injective (h1.trans hτ.symm))
  · exact hp j
  · rw [hτ]

/-- A planar arc diagram for a hole, with the number of its own holes. -/
structure Layer (t : List Bool) where
  /-- The number of holes. -/
  holes : ℕ
  /-- The strings along the holes. -/
  string : Fin holes → List Bool
  /-- The planar arc diagram. -/
  code : OrientedPlanarArcCode (Fin holes) string t

/-- **Surroundings inside surroundings** are surroundings: the holes of the inner ones take the
place of the free hole of the outer ones. -/
theorem exists_nested (E' : TangleContext s' s'') (E : TangleContext s s') :
    ∃ F : TangleContext s s'', F.holes = E.holes + E'.holes ∧ ∀ X : OrientedTangleDiagram s,
      ∃ e r π, (F.fill X).IsRelabelling (E'.fill (E.fill X)) e r π := by
  choose R hR using OrientedPlanarArcCode.exists_radial
  let L : ∀ i : Fin (E'.holes + 1), Layer (withActiveString s' E'.string i) :=
    Fin.cases ⟨E.holes + 1, withActiveString s E.string, E.arcs⟩
      fun j => ⟨1, fun _ => E'.string j, R (E'.string j)⟩
  let x₀ : Σ i, Fin (L i).holes := ⟨0, (0 : Fin (E.holes + 1))⟩
  have hc : Fintype.card (Σ i, Fin (L i).holes) = E.holes + E'.holes + 1 := by
    rw [Fintype.card_sigma, Fin.sum_univ_succ]
    have h0 : Fintype.card (Fin (L 0).holes) = E.holes + 1 := Fintype.card_fin _
    have h1 : ∀ j : Fin E'.holes, Fintype.card (Fin (L j.succ).holes) = 1 :=
      fun j => Fintype.card_fin _
    rw [h0, Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
    simp only [smul_eq_mul, mul_one]
    omega
  let τ₀ := Fintype.equivFinOfCardEq hc
  let τ : (Σ i, Fin (L i).holes) ≃ Fin (E.holes + E'.holes + 1) :=
    τ₀.trans (Equiv.swap (τ₀ x₀) 0)
  have hτ : τ x₀ = 0 := Equiv.swap_apply_left _ _
  have hτ' : τ.symm 0 = x₀ := (Equiv.symm_apply_eq τ).2 hτ.symm
  let P (X : OrientedTangleDiagram s) : ∀ x : Σ i, Fin (L i).holes,
      OrientedTangleDiagram ((L x.1).string x.2) := fun x =>
    Fin.cases (motive := fun i => ∀ j : Fin (L i).holes, OrientedTangleDiagram ((L i).string j))
      (withActive X E.piece) (fun i _ => E'.piece i) x.1 x.2
  let Q : ∀ x : Σ i, Fin (L i).holes, x ≠ x₀ → OrientedTangleDiagram ((L x.1).string x.2) :=
    fun x => Fin.cases
      (motive := fun i => ∀ j : Fin (L i).holes, (⟨i, j⟩ : Σ i, Fin (L i).holes) ≠ x₀ →
        OrientedTangleDiagram ((L i).string j))
      (Fin.cases (fun h => absurd rfl h) fun j _ => E.piece j) (fun i _ _ => E'.piece i) x.1 x.2
  have hQ : ∀ X x hx, P X x = Q x hx := by
    rintro X ⟨i, j⟩ hx
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact absurd rfl hx
      | succ j => rfl
    | succ i => rfl
  have hne : ∀ j : Fin (E.holes + E'.holes), τ.symm j.succ ≠ x₀ := fun j h =>
    Fin.succ_ne_zero j (τ.symm.injective (h.trans hτ'.symm))
  obtain ⟨F, hF, -, h⟩ := exists_of_code (s := s)
    (OrientedPlanarArcCode.substCode E'.arcs (fun i => (L i).code) τ)
    (congrArg (fun x : Σ i, Fin (L i).holes => (L x.1).string x.2) hτ') fun j => Q _ (hne j)
  refine ⟨F, hF, fun X => ?_⟩
  let A : E'.arcs.Assembly (withActive (E.fill X) E'.piece) (E'.fill (E.fill X)) :=
    E'.arcs.compositeAssembly (withActive (E.fill X) E'.piece) (E'.region (E.fill X))
      (E'.seam (E.fill X)) (E'.isRegionGluing (E.fill X))
  let B : ∀ i, (L i).code.Assembly (fun j => P X ⟨i, j⟩) (withActive (E.fill X) E'.piece i) :=
    Fin.cases (E.arcs.compositeAssembly (withActive X E.piece) (E.region X) (E.seam X)
      (E.isRegionGluing X)) fun j => (R (E'.string j)).radialAssembly (hR _) (E'.piece j)
  refine h X (fun c => P X (τ.symm c)) _ ?_ (fun j => hQ X _ (hne j))
    (A.assoc (E := fun i => (L i).code) (P := P X) B τ)
  rw [hτ']
  rfl

end TangleContext

end BarNatan
