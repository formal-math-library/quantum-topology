/-
The lift of the formal map of a removing move as a homotopy inverse.
-/
import Canon.BarNatan.MovieEntry
import Canon.Export.LinkHom.FormalComparison
import Canon.Lemmas.BarNatan.ActEntryEquiv
import Canon.Lemmas.BarNatan.MovieDegree
import Canon.Lemmas.ClarkMorrisonWalker.EntryHomotopy
import Canon.Lemmas.Export.LinkHom.ConjEntry

/-!
# Lifts of formal homotopy inverses

Comparisons carry the entries of a homotopy equivalence of formal cubes to entries of chain maps
of the disoriented complexes.  So if a chain map is a lift up to a unit of one of two formal maps
inverse to each other up to homotopy, then the lift of the other by the inverse unit is its
inverse up to homotopy.

## Main results

* `Export.exists_inverse_lift`: the lift of a formal homotopy inverse.
* `Export.exists_inverse_lift_act`: the same for the two directions of a move inside a diagram.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory BarNatan ClarkMorrisonWalker

namespace Export

variable {R : Type} [CommRing R] {ω : Rˣ} {X Y Z : OrientedTangleDiagram []}

private theorem neg_add_neg_add {G : Type*} [AddCommGroup G] (p q d : G) :
    -p + -q + d = d - (p + q) := by abel

/-- **The lift of a formal homotopy inverse.**  Let `φ` be a lift up to a unit of `E.inv`, the
entries of `E` being those of a homotopy equivalence of the formal cubes, and let `E.hom` keep
the degree.  Then a lift up to a unit of `E.hom` is a homotopy inverse of `φ` on the left. -/
theorem exists_inverse_lift (κ : FormalComparison R ω X) (κ' : FormalComparison R ω Y)
    {φ : recordComplex R ω X ⟶ recordComplex R ω Y}
    (E : CubeEquivData Y.cubeEdgeMap inferInstance Y.numNegative X.cubeEdgeMap inferInstance
      X.numNegative)
    (hφ : IsLiftUpToUnit κ κ' φ E.inv)
    (hsupp : ∀ b a, (cubeHeight b : ℤ) - Y.numNegative ≠ cubeHeight a - X.numNegative →
      E.hom b a = 0) :
    ∃ ψ₁ : recordComplex R ω Y ⟶ recordComplex R ω X,
      Nonempty (Homotopy (φ ≫ ψ₁) (𝟙 _)) ∧ IsLiftUpToUnit κ' κ ψ₁ E.hom := by
  classical
  obtain ⟨u, hu⟩ := hφ
  obtain ⟨ψ₁, hψ₁⟩ := exists_hom_conj κ' κ ((u⁻¹ : Rˣ) : R) E.hom E.hom_comm hsupp
  refine ⟨ψ₁, ?_, u⁻¹, fun b a => hψ₁ b a⟩
  let e := fun s t : X.State => X.toCode.1.edgeMap X.toCode.2 R ω s t
  let H : ∀ a b, stateObject R ω X a ⟶ stateObject R ω X b := fun a b =>
    if X.toCode.1.stateHeight X.toCode.2 b + 1 = X.toCode.1.stateHeight X.toCode.2 a then
      -conjEntry κ κ a b (E.k' a b) else 0
  obtain ⟨ρ, ⟨Hρ⟩, hρ⟩ := exists_hom_homotopic_id H fun a b h => if_neg h
  suffices φ ≫ ψ₁ = ρ by rw [this]; exact ⟨Hρ⟩
  have hedge : ∀ p q, X.toCode.1.stateHeight X.toCode.2 q ≠
      X.toCode.1.stateHeight X.toCode.2 p + 1 → e p q = 0 :=
    fun p q h => edgeMap_eq_zero fun ⟨c, hc, hq⟩ =>
      h (hq ▸ X.toCode.1.stateHeight_update X.toCode.2 p c hc)
  ext r : 1
  funext s t
  rw [← chainEntry_eq_f, ← chainEntry_eq_f, hρ, chainEntry_comp_eq_sum]
  obtain ⟨s, hs⟩ := s
  obtain ⟨t, ht⟩ := t
  have hlay : ∀ a : X.State, X.toCode.1.stateHeight X.toCode.2 a = r →
      a ∈ cubeLayer X.Crossing X.numNegative r := fun a ha =>
    (mem_cubeLayer_iff _ _ _).2 (by have := stateHeight_toCode a; omega)
  have h := (map_sum (conjEntry κ κ s t) _ _).symm.trans
    (congrArg (conjEntry κ κ s t) (E.inv_hom r s (hlay s hs) t (hlay t ht)))
  rw [map_add, map_add, map_sum, map_sum, conjEntry_cubeDelta] at h
  have hprod : ∀ b, chainEntry φ s b ≫ chainEntry ψ₁ b t =
      conjEntry κ κ s t (E.inv s b ≫ E.hom b t) := fun b => by
    rw [hu, hψ₁, conjEntry_comp κ κ' κ]
    show ((u : R) • _) ≫ _ = _
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, Units.mul_inv, one_smul]
    rfl
  refine ((Finset.sum_congr rfl fun b _ => hprod b).trans (Finset.sum_subset
    (Finset.subset_univ (cubeLayer Y.Crossing Y.numNegative r)) fun b _ hb => ?_).symm).trans
      (h.trans ?_)
  · rw [hsupp b t fun hbt => hb ((mem_cubeLayer_iff _ _ _).2 (by
      have := stateHeight_toCode t; omega)), Limits.comp_zero, map_zero]
  have h₁ : ∀ a, conjEntry κ κ s t (cubeEdge X.cubeEdgeMap inferInstance s a ≫ E.k' a t) =
      -(e s a ≫ H a t) := fun a => by
    rw [conjEntry_comp κ κ κ, conjEntry_cubeEdge]
    by_cases ha : X.toCode.1.stateHeight X.toCode.2 a = X.toCode.1.stateHeight X.toCode.2 s + 1
    · simp only [H]
      rw [if_pos (by omega), Preadditive.comp_neg, neg_neg]
    · rw [hedge s a ha, Limits.zero_comp, neg_zero]
      exact (congrArg (· ≫ _) (hedge s a ha)).trans Limits.zero_comp
  have h₂ : ∀ a, conjEntry κ κ s t (E.k' s a ≫ cubeEdge X.cubeEdgeMap inferInstance a t) =
      -(H s a ≫ e a t) := fun a => by
    rw [conjEntry_comp κ κ κ, conjEntry_cubeEdge]
    by_cases ha : X.toCode.1.stateHeight X.toCode.2 t = X.toCode.1.stateHeight X.toCode.2 a + 1
    · simp only [H]
      rw [if_pos (by omega), Preadditive.neg_comp, neg_neg]
    · rw [hedge a t ha, Limits.comp_zero, neg_zero]
      exact (congrArg (_ ≫ ·) (hedge a t ha)).trans Limits.comp_zero
  rw [Finset.sum_congr rfl fun a _ => h₁ a, Finset.sum_congr rfl fun a _ => h₂ a,
    Finset.sum_neg_distrib, Finset.sum_neg_distrib]
  exact neg_add_neg_add _ _ _

/-- A homotopy inverse agrees up to homotopy with every inverse on the other side. -/
theorem nonempty_homotopy_of_homotopyEquiv {V : Type*} [Category V] [Preadditive V] {ι : Type*}
    {c : ComplexShape ι} {A B : HomologicalComplex V c} (e : HomotopyEquiv A B) {φ : B ⟶ A}
    (he : e.inv = φ) {ψ : A ⟶ B} (H : Nonempty (Homotopy (φ ≫ ψ) (𝟙 _))) :
    Nonempty (Homotopy e.hom ψ) := by
  obtain ⟨H⟩ := H
  subst he
  exact ⟨(Homotopy.ofEq (Category.comp_id _).symm).trans (((H.symm.compLeft e.hom).trans
    (Homotopy.ofEq (Category.assoc _ _ _).symm)).trans ((e.homotopyHomInvId.compRight ψ).trans
      (Homotopy.ofEq (Category.id_comp _))))⟩

section Act

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  {L L' : OrientedTangleDiagram s₀}
  (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
  (hJ' : D.IsRegionGluing (withActive L' T) J')

/-- Entries induced from entries that keep the degree keep the degree. -/
theorem actEntry_eq_zero_of_degree_ne
    (f : ∀ (b : L.State) (b' : L'.State), Cob3l.of (L.smoothing b) ⟶ Cob3l.of (L'.smoothing b'))
    (hf : ∀ b b', (cubeHeight b : ℤ) - L.numNegative ≠ cubeHeight b' - L'.numNegative →
      f b b' = 0)
    (a : (D.composite (withActive L T) J ν hJ).State)
    (a' : (D.composite (withActive L' T) J' ν' hJ').State)
    (h : (cubeHeight a : ℤ) - (D.composite (withActive L T) J ν hJ).numNegative ≠
      cubeHeight a' - (D.composite (withActive L' T) J' ν' hJ').numNegative) :
    D.actEntry f T J ν hJ J' ν' hJ' a a' = 0 := by
  by_cases hne : ∃ j : Fin d, pieceState (withActive L T) a j.succ ≠
      pieceState (withActive L' T) a' j.succ
  · obtain ⟨j, hj⟩ := hne
    exact D.actEntry_eq_zero_of_ne f T J ν hJ J' ν' hJ' a a' hj
  push Not at hne
  refine Eq.trans ?_ (D.actEntry_zero T J ν hJ J' ν' hJ' a a')
  unfold OrientedPlanarArcCode.actEntry
  rw [hf (pieceState (withActive L T) a 0) (pieceState (withActive L' T) a' 0) fun e => h ?_]
  have hD : D.toPlanarArcCode.toArcDiagram.IsDrawable := D.toPlanarArcCode.isRegions.1
  have h1 : ∀ {M : OrientedTangleDiagram s₀} {n : ℕ}
      (K : D.PieceRegion (withActive M T) → Fin n) (μ) (hK)
      (c : (D.composite (withActive M T) K μ hK).State),
      cubeHeight c = @cubeHeight M.Crossing _ (pieceState (withActive M T) c 0) +
        ∑ l : Fin d, cubeHeight (pieceState (withActive M T) c l.succ) :=
    fun {M n} K μ hK c => (D.toPlanarArcCode.toArcDiagram.cubeHeight_eq_sum_pieceState hD
      (fun i => ((withActive M T) i).toTangleDiagram) c).trans (Fin.sum_univ_succ _)
  rw [h1 J ν hJ a, h1 J' ν' hJ' a', D.numNegative_composite_withActive T J ν hJ,
    D.numNegative_composite_withActive T J' ν' hJ']
  have hs : ∑ l : Fin d, cubeHeight (pieceState (withActive L T) a l.succ) =
      ∑ l : Fin d, cubeHeight (pieceState (withActive L' T) a' l.succ) :=
    Finset.sum_congr rfl fun l _ => congrArg cubeHeight (hne l)
  rw [hs]
  push_cast
  linarith

/-- **The map of a removing move, up to homotopy.**  If a map that makes the picture `L` from `L'`
is a lift up to a unit of the induced formal map, then every homotopy inverse of it is homotopic
to one lift up to a unit of the induced map of the formal homotopy inverse. -/
theorem exists_inverse_lift_act
    (κ : FormalComparison R ω (D.composite (withActive L' T) J' ν' hJ'))
    (κ' : FormalComparison R ω (D.composite (withActive L T) J ν hJ))
    (E : CubeEquivData L.cubeEdgeMap inferInstance L.numNegative L'.cubeEdgeMap inferInstance
      L'.numNegative)
    {f : ∀ b b', Cob3l.of (L'.smoothing b) ⟶ Cob3l.of (L.smoothing b')}
    {g : ∀ b b', Cob3l.of (L.smoothing b) ⟶ Cob3l.of (L'.smoothing b')}
    (hE : E.hom = g) (hE' : E.inv = f)
    (hg : ∀ b b', (cubeHeight b : ℤ) - L.numNegative ≠ cubeHeight b' - L'.numNegative →
      g b b' = 0)
    {φ : recordComplex R ω (D.composite (withActive L' T) J' ν' hJ') ⟶
      recordComplex R ω (D.composite (withActive L T) J ν hJ)}
    (hφ : IsLiftUpToUnit κ κ' φ (D.actEntry f T J' ν' hJ' J ν hJ)) :
    ∃ ψ₁, IsLiftUpToUnit κ' κ ψ₁ (D.actEntry g T J ν hJ J' ν' hJ') ∧
      ∀ e : HomotopyEquiv (recordComplex R ω (D.composite (withActive L T) J ν hJ))
          (recordComplex R ω (D.composite (withActive L' T) J' ν' hJ')),
        e.inv = φ → Nonempty (Homotopy e.hom ψ₁) := by
  subst hE hE'
  obtain ⟨ψ₁, H, hl⟩ := exists_inverse_lift κ κ' (D.actCubeEquivData T J ν hJ J' ν' hJ' E) hφ
    fun b a h => actEntry_eq_zero_of_degree_ne D T J ν hJ J' ν' hJ' _ hg b a h
  exact ⟨ψ₁, hl, fun e he => nonempty_homotopy_of_homotopyEquiv e he H⟩

end Act

end Export

end
