/-
Equations between families of entries, read on the codes.
-/
import Canon.Bridge.Proofs.BarNatan.StepEntry

/-!
# Equations between entries, read on the codes

The condition on the map of a third move is an equation between its composite with entries that
are given on the codes and other such entries.  When both come from entries between the two
diagrams, the equation is one between those entries.

## Main results

* `BarNatan.OrientedTangleDiagram.codeEntry_comp`, `codeEntry_zsmul`, `codeEntry_sum`;
* `BarNatan.OrientedTangleDiagram.sum_layer_eq_sum_state`: sums over a layer and over the states;
* `BarNatan.OrientedTangleDiagram.sum_comp_chainEntry_codeMap`, `sum_chainEntry_codeMap_comp`:
  composites with a chain map, on the codes.
-/

noncomputable section

open CategoryTheory

/-- A family given along two equivalences extends to all pairs of values. -/
theorem Equiv.exists_forall₂_apply_eq {α α' β β' : Sort*} (f : α ≃ β) (f' : α' ≃ β')
    (P : β → β' → Sort*) (g : ∀ a a', P (f a) (f' a')) :
    ∃ E : ∀ b b', P b b', ∀ a a', E (f a) (f' a') = g a a' :=
  ⟨f.piCongrLeft (fun b => ∀ b', P b b') fun a => f'.piCongrLeft (P (f a)) (g a), fun a a' => by
    simp⟩

namespace BarNatan

namespace OrientedTangleDiagram

open Canon.UnorientedVirtualTangleDiagram (stateSmoothing)
open Canon.LinkHomology (StateHom chainEntry)

variable {X Y Z : OrientedTangleDiagram []} (hX : X.linkTangle.IsPlanar)
  (hY : Y.linkTangle.IsPlanar) (hZ : Z.linkTangle.IsPlanar)

/-- Entries read on the codes compose. -/
theorem codeEntry_comp {s : X.State} {t : Y.State} {u : Z.State}
    (f : Cob3l.of (X.smoothing s) ⟶ Cob3l.of (Y.smoothing t))
    (g : Cob3l.of (Y.smoothing t) ⟶ Cob3l.of (Z.smoothing u)) :
    codeEntry hX hY f ≫ codeEntry hY hZ g = codeEntry hX hZ (f ≫ g) := by
  simp [codeEntry]

/-- A sum of entries is read term by term. -/
theorem codeEntry_sum {α : Type*} (A : Finset α) {s : X.State} {t : Y.State}
    (f : α → (Cob3l.of (X.smoothing s) ⟶ Cob3l.of (Y.smoothing t))) :
    codeEntry hX hY (∑ i ∈ A, f i) = ∑ i ∈ A, codeEntry hX hY (f i) := by
  simp only [codeEntry, Functor.map_sum, Preadditive.sum_comp, Preadditive.comp_sum]

/-- What vanishes off a layer has the same sum over the layer as over the states. -/
theorem sum_layer_eq_sum_state {M : Type*} [AddCommMonoid M] (r : ℤ)
    (F : Finset (Fin X.numCrossings) → M)
    (hF : ∀ s : X.State, (¬ ∃ B : X.linkTangle.Layer r, B.1 = X.stateSet s) →
      F (X.stateSet s) = 0) :
    ∑ B : X.linkTangle.Layer r, F B.1 = ∑ s : X.State, F (X.stateSet s) := by
  classical
  refine (Finset.sum_bij_ne_zero (fun B _ _ => X.stateEquiv.symm B.1) (fun B _ _ =>
    Finset.mem_univ _) (fun B _ _ B' _ _ h => Subtype.ext (X.stateEquiv.symm.injective h))
    (fun s _ hs => ?_) fun B _ _ => congrArg F (X.stateEquiv.apply_symm_apply B.1).symm)
  by_contra h
  refine hs (hF s fun ⟨B, hB⟩ => h ⟨B, Finset.mem_univ _, by rw [hB]; exact hs, ?_⟩)
  rw [hB]
  exact X.stateEquiv.symm_apply_apply s

variable (m : ∀ (a : Y.State) (a' : Z.State), Cob3l.of (Y.smoothing a) ⟶ Cob3l.of (Z.smoothing a'))

/-- Some family on all pairs of sets of crossings consists of the entries `m` read on the
codes. -/
theorem exists_codeEntries :
    ∃ E : ∀ (A : Finset (Fin Y.numCrossings)) (A' : Finset (Fin Z.numCrossings)),
      StateHom ℤ (D := Y.linkCode) (D' := Z.linkCode) hY hZ A A',
      ∀ s t, E (Y.stateSet s) (Z.stateSet t) = codeEntry hY hZ (m s t) :=
  Equiv.exists_forall₂_apply_eq Y.stateEquiv Z.stateEquiv
    (fun A A' => StateHom ℤ (D := Y.linkCode) (D' := Z.linkCode) hY hZ A A')
    fun s t => codeEntry hY hZ (m s t)

variable (so : LinearOrder Y.State) (so' : LinearOrder Z.State) (hm : IsChainMap Y Z m)

/-- A multiple of a row of entries followed by a chain map, on the codes. -/
theorem sum_comp_chainEntry_codeMap (r : ℤ) (s : X.State) (e : ℤ)
    (R : ∀ t : Y.State, Cob3l.of (X.smoothing s) ⟶ Cob3l.of (Y.smoothing t))
    (F : ∀ A : Finset (Fin Y.numCrossings),
      StateHom ℤ (D := X.linkCode) (D' := Y.linkCode) hX hY (X.stateSet s) A)
    (hF : ∀ t, F (Y.stateSet t) = e • codeEntry hX hY (R t))
    (hF0 : ∀ t, (¬ ∃ B : Y.linkTangle.Layer r, B.1 = Y.stateSet t) → F (Y.stateSet t) = 0)
    (u : Z.State) (hu : ((Z.stateSet u).card : ℤ) - Z.linkTangle.numNegative = r) :
    ∑ B : Y.linkTangle.Layer r,
        F B.1 ≫ chainEntry ℤ hY hZ (codeMap hY hZ so so' (bracketMap Y Z so so' m hm)) r B
          ⟨Z.stateSet u, hu⟩ =
      e • codeEntry hX hZ (∑ t, R t ≫ m t u) := by
  classical
  obtain ⟨E, hE⟩ := exists_codeEntries hY hZ m
  simp only [chainEntry_codeMap hY hZ m hm hE]
  refine (sum_layer_eq_sum_state r (fun A => F A ≫ E A (Z.stateSet u))
    fun t ht => by rw [hF0 t ht, Limits.zero_comp]).trans ?_
  simp only [hF, hE, Linear.smul_comp, codeEntry_comp, codeEntry_sum,
    ← Finset.smul_sum]

/-- A chain map followed by a multiple of a column of entries, on the codes. -/
theorem sum_chainEntry_codeMap_comp (r : ℤ) (u : X.State) (e : ℤ)
    (C : ∀ t : Z.State, Cob3l.of (Z.smoothing t) ⟶ Cob3l.of (X.smoothing u))
    (F : ∀ A : Finset (Fin Z.numCrossings),
      StateHom ℤ (D := Z.linkCode) (D' := X.linkCode) hZ hX A (X.stateSet u))
    (hF : ∀ t, F (Z.stateSet t) = e • codeEntry hZ hX (C t))
    (hF0 : ∀ t, (¬ ∃ B : Z.linkTangle.Layer r, B.1 = Z.stateSet t) → F (Z.stateSet t) = 0)
    (s : Y.State) (hs : ((Y.stateSet s).card : ℤ) - Y.linkTangle.numNegative = r) :
    ∑ B : Z.linkTangle.Layer r,
        chainEntry ℤ hY hZ (codeMap hY hZ so so' (bracketMap Y Z so so' m hm)) r ⟨Y.stateSet s, hs⟩
          B ≫ F B.1 =
      e • codeEntry hY hX (∑ t, m s t ≫ C t) := by
  classical
  obtain ⟨E, hE⟩ := exists_codeEntries hY hZ m
  simp only [chainEntry_codeMap hY hZ m hm hE]
  refine (sum_layer_eq_sum_state r (fun A => E (Y.stateSet s) A ≫ F A)
    fun t ht => by rw [hF0 t ht, Limits.comp_zero]).trans ?_
  simp only [hF, hE, Linear.comp_smul, codeEntry_comp, codeEntry_sum,
    ← Finset.smul_sum]

end OrientedTangleDiagram

end BarNatan
