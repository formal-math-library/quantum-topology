/-
Flat labels of the moves inside one piece of a surface.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.PantsComplex

/-!
# Flat labels inside a piece

Flat labels of the moves of a surface give flat labels of the moves of a model of a piece.  If the
complex of the model is simply connected, they are the differences of a function.  So a given
function has these differences inside the piece, as soon as it has them along moves which connect
all markings of the model.

## Main results

* `AdditionalLemmas.Lego.IsFlat.eq_of_generators`: moves which connect all markings of the model are
  enough.
* `AdditionalLemmas.Lego.IsFlat.eq_of_pants`: in a pair of pants the braidings about one circle and the
  twists about the two others are enough.
-/

open scoped Manifold ContDiff
open Set Surface SimpleGraph BordismPresentation.Markings BordismPresentation.FlagWalks
  Published2.Links.TwoComplex

noncomputable section

namespace AdditionalLemmas.Lego

section Pieces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold I' ∞ Y] [T2Space Y]
  {X : ESurface I S} {Z : ESurface I' Y} {M : Marking X} {U : Set S} {π : Y → S}
  {Γ : Type*} [Group Γ] {θ : StandardMarkingClass X → StandardMarkingClass X → Γ}

/-- **Labels of a model.**  Flat labels of the surface are flat labels of a model of a piece. -/
theorem IsFlat.push (hθ : IsFlat θ) (hπ : IsInnerModel Z M U π) (hM : M.IsStandard) :
    IsFlat fun a b => θ (pushClass hπ hM a) (pushClass hπ hM b) where
  self _ := hθ.self _
  mul_symm _ _ := hθ.mul_symm _ _
  cell {a L} p hp hL := by
    have := hθ.cell _ (pushWalk_mem hπ hM hp)
      (hL.mapWalk (f := pushClass hπ hM) fun _ _ h => length_stepWalk_le (near_push hπ hM h))
    rwa [← List.map_tail, List.zipWith_map] at this

/-- Flat labels of a surface with a simply connected complex are the differences of a function. -/
theorem IsFlat.exists_potential (hθ : IsFlat θ)
    (h : (Surface.legoGraph X).IsSimplyConnectedWith (relatorCells X)) :
    ∃ f : StandardMarkingClass X → Γ, ∀ a b, (Surface.legoGraph X).Adj a b →
      θ a b = (f a)⁻¹ * f b := by
  refine IsCocycle.isCoboundary (K := ⟨Surface.legoGraph X, relatorCells X⟩)
    ⟨fun a b _ => hθ.mul_symm a b, fun a p hp => ?_⟩ h.2
  rw [holonomy_eq_prod hθ.self (runsThrough_support p)]
  exact hθ.cell p hp (runsThrough_support p)

/-- **Labels inside a piece.**  If a function has the labels as differences along steps which
connect all markings of a model of a piece, then it has them along all moves of the model. -/
theorem IsFlat.eq_of_generators (hθ : IsFlat θ) (hπ : IsInnerModel Z M U π) (hM : M.IsStandard)
    (hZ : (Surface.legoGraph Z).IsSimplyConnectedWith (relatorCells Z))
    {f : StandardMarkingClass X → Γ}
    {T : StandardMarkingClass Z → StandardMarkingClass Z → Prop} (hT : ∀ a b, Relation.EqvGen T a b)
    (hn : ∀ a b, T a b → Near (Surface.legoGraph Z) a b)
    (hf : ∀ a b, T a b → θ (pushClass hπ hM a) (pushClass hπ hM b) =
      (f (pushClass hπ hM a))⁻¹ * f (pushClass hπ hM b)) {a b : StandardMarkingClass Z}
    (hab : Near (Surface.legoGraph Z) a b) :
    θ (pushClass hπ hM a) (pushClass hπ hM b) =
      (f (pushClass hπ hM a))⁻¹ * f (pushClass hπ hM b) := by
  obtain ⟨h, hh⟩ := (hθ.push hπ hM).exists_potential hZ
  have key : ∀ {a b}, Near (Surface.legoGraph Z) a b →
      θ (pushClass hπ hM a) (pushClass hπ hM b) = (h a)⁻¹ * h b := by
    rintro a b (rfl | hab)
    · rw [hθ.self, inv_mul_cancel]
    · exact hh a b hab
  have hconst : ∀ a b, f (pushClass hπ hM a) * (h a)⁻¹ =
      f (pushClass hπ hM b) * (h b)⁻¹ := fun a b => by
    induction hT a b with
    | rel a b hab =>
      have := (hf a b hab).symm.trans (key (hn a b hab))
      rw [inv_mul_eq_iff_eq_mul] at this
      rw [this]
      group
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  rw [key hab, mul_inv_eq_iff_eq_mul.1 (hconst b a)]
  group

end Pieces

section Pants

open PantsModel

/-- The functions of three integers which do not change when the middle one grows by one, or one of
the two others together with it, are constant. -/
theorem eq_of_periods {A : Type*} {F : (Fin 3 → ℤ) → A} (h : ∀ v, ∀ d ∈ ({Pi.single 1 1,
    1 - Pi.single 0 1, 1 - Pi.single 2 1} : Set (Fin 3 → ℤ)), F (v + d) = F v) (v u : Fin 3 → ℤ) :
    F v = F u := by
  have h1 : Function.Periodic F (Pi.single 1 1) := fun v => h v _ (by simp)
  have e2 : (1 - Pi.single 0 1 - Pi.single 1 1 : Fin 3 → ℤ) = Pi.single 2 1 := by decide
  have e0 : (1 - Pi.single 2 1 - Pi.single 1 1 : Fin 3 → ℤ) = Pi.single 0 1 := by decide
  have h2 : Function.Periodic F (1 - Pi.single 0 1 - Pi.single 1 1) :=
    Function.Periodic.sub_period (fun v => h v _ (by simp)) h1
  have h0 : Function.Periodic F (1 - Pi.single 2 1 - Pi.single 1 1) :=
    Function.Periodic.sub_period (fun v => h v _ (by simp)) h1
  rw [e2] at h2
  rw [e0] at h0
  have hk : ∀ k : Fin 3, Function.Periodic F (Pi.single k 1) := by
    intro k
    fin_cases k
    exacts [h0, h1, h2]
  have e : u = v + (u 0 - v 0) • Pi.single 0 1 + (u 1 - v 1) • Pi.single 1 1 +
      (u 2 - v 2) • Pi.single 2 1 := by
    ext k
    fin_cases k <;> simp
  rw [e, (hk 2).zsmul, (hk 1).zsmul, (hk 0).zsmul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : ESurface I S} {M : Marking X} {U : Set S} {π : Pants → S}
  {Γ : Type*} [Group Γ] {θ : StandardMarkingClass X → StandardMarkingClass X → Γ}

/-- **Labels inside a pair of pants.**  It is enough to know the labels of one braiding move about
the outer circle and of one twist about each hole for every marking of the pair of pants. -/
theorem IsFlat.eq_of_pants (hθ : IsFlat θ) (hπ : IsInnerModel PantsModel.eSurface M U π)
    (hM : M.IsStandard) {f : StandardMarkingClass X → Γ}
    (h : ∀ (R : StandardMarking PantsModel.eSurface) v, HasTurns R.1.seams v →
      ∀ d ∈ ({Pi.single 1 1, 1 - Pi.single 0 1, 1 - Pi.single 2 1} : Set (Fin 3 → ℤ)),
        ∃ R' : StandardMarking PantsModel.eSurface, HasTurns R'.1.seams (v + d) ∧
          θ (cls (pushStd hπ hM R)) (cls (pushStd hπ hM R')) =
            (f (cls (pushStd hπ hM R)))⁻¹ * f (cls (pushStd hπ hM R')))
    {a b : StandardMarkingClass PantsModel.eSurface}
    (hab : Near (Surface.legoGraph PantsModel.eSurface) a b) :
    θ (pushClass hπ hM a) (pushClass hπ hM b) =
      (f (pushClass hπ hM a))⁻¹ * f (pushClass hπ hM b) := by
  let T (a b : StandardMarkingClass PantsModel.eSurface) : Prop :=
    Near (Surface.legoGraph PantsModel.eSurface) a b ∧ θ (pushClass hπ hM a) (pushClass hπ hM b) =
      (f (pushClass hπ hM a))⁻¹ * f (pushClass hπ hM b)
  refine hθ.eq_of_generators hπ hM isSimplyConnectedWith_pants (T := T) (fun a b => ?_)
    (fun _ _ h => h.1) (fun _ _ h => h.2) hab
  choose N hN hv using exists_isStandard_hasTurns
  have hc : ∀ {R : StandardMarking PantsModel.eSurface} {v}, HasTurns R.1.seams v →
      cls R = cls ⟨N v, hN v⟩ := fun {R v} hR =>
    Subtype.ext (toClass_eq_of_hasTurns R.2 (hN v) hR (hv v))
  have key : ∀ v u, Quot.mk T (cls ⟨N v, hN v⟩) = Quot.mk T (cls ⟨N u, hN u⟩) :=
    eq_of_periods (F := fun v => Quot.mk T (cls ⟨N v, hN v⟩)) fun v d hd => by
      obtain ⟨R, hR, hθR⟩ := h ⟨N v, hN v⟩ v (hv v) d hd
      refine (Quot.sound (show T _ _ from ⟨?_, ?_⟩)).symm
      · rcases hd with rfl | hd
        · obtain ⟨Q, hQ, hb, hu⟩ := exists_isBraidingMove (hN (v + Pi.single 1 1)) (hv _) 1
          rw [add_sub_cancel_right] at hu
          exact (near_of_leads (l := .fwd .braiding) ⟨_, Q, rfl,
            toClass_eq_of_hasTurns hQ (hN v) hu (hv v), hb⟩).imp Eq.symm SimpleGraph.Adj.symm
        · obtain ⟨j, rfl⟩ : ∃ j, d = 1 - Pi.single j 1 := by
            rcases hd with rfl | rfl
            exacts [⟨0, rfl⟩, ⟨2, rfl⟩]
          obtain ⟨Q, hQ, hb, hu⟩ := exists_isTwistMove (hN v) (hv v) j
          exact near_of_leads (l := .fwd .twist) ⟨_, Q, rfl,
            toClass_eq_of_hasTurns hQ (hN _) hu (hv _), hb⟩
      · rw [← hc hR]
        exact hθR
  obtain ⟨_, A, rfl, hA⟩ := a
  obtain ⟨_, B, rfl, hB⟩ := b
  obtain ⟨v, hA'⟩ := exists_hasTurns_seams hA
  obtain ⟨u, hB'⟩ := exists_hasTurns_seams hB
  refine Quot.eqvGen_exact ?_
  have e1 := hc (R := ⟨A, hA⟩) hA'
  have e2 := hc (R := ⟨B, hB⟩) hB'
  have := key v u
  rw [← e1, ← e2] at this
  exact this

end Pants

end AdditionalLemmas.Lego
