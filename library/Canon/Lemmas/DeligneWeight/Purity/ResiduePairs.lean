/-
Logarithmic forms together with their residues.
-/
import Canon.Lemmas.DeligneWeight.Log.ResidueGlue
import Canon.Lemmas.DeligneWeight.Purity.Closed
import Canon.Lemmas.DeligneWeight.Purity.Conjugation
import Canon.Lemmas.DeligneWeight.Purity.LogForms

/-!
# Logarithmic forms and their residues

The logarithmic forms on a compact complex manifold, together with their residues along `m` branches
of the divisor, form a complex with local conditions.

## Main definitions

* `FurtherNotions.DeligneWeight.multipleForms d D m`: the complex of the forms on the manifold of the
  multiple points of the divisor.
* `FurtherNotions.DeligneWeight.residuePairs hD m`: the complex of the logarithmic forms with their
  residues.
* `FurtherNotions.DeligneWeight.logResidues hD m`: the residues as maps of complexes.
-/

open Equiv Filter Set Topology TopologicalSpace
open scoped ContDiff Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.DeligneWeight

universe u

variable {d : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * d))) M] {D : Set M} {m : ℕ}

variable (d D m) in
/-- The complex of the **forms on the manifold of the multiple points** that change by the sign when
the branches are permuted, in the degrees and weights of residues. -/
abbrev multipleForms : LocalComplex M :=
  formsOver (d - m) (MultiplePoint.point : MultiplePoint d D m → M) (Perm.sign (α := Fin m)) m

/-- There are no forms of negative degree on the multiple points. -/
theorem isBoundedBelow_multipleForms : (multipleForms d D m).IsBoundedBelow := fun j =>
  ⟨m, fun V n hn α hα => by
    have h : α = 0 := Subtype.ext <| Subtype.ext <| funext fun k => hα.1 k (by omega)
    rw [h]
    exact zero_mem _⟩

/-- The forms on the multiple points are smooth. -/
theorem eventually_isSmoothFormAt (α : (multipleForms d D m).A) (k : ℕ) (p : MultiplePoint d D m) :
    ∀ᶠ q in 𝓝 p, IsSmoothFormAt (𝓡 (2 * (d - m))) (α.1.1 k) q :=
  Eventually.of_forall fun q => (α.1.2 k q).1 trivial

variable [IsManifold (𝓡 (2 * d)) ∞ M] (hD : IsNormalCrossings d D)

/-- The pairs of a form off the divisor and of a form on the multiple points that over `V` is its
**residue**. -/
def residuesOver (m : ℕ) (V : Set M) : AddSubgroup ((logForms hD).A × (multipleForms d D m).A) where
  carrier := {z | ∀ p : MultiplePoint d D m, p.point ∈ V → ∀ k,
    IsResidue (z.1.1 (m + k)) (z.2.1.1 k) p}
  zero_mem' p _ k := .of_isLogFormAt (zero_mem (logFormsOver hD univ (m - 1)) p.point trivial _)
  add_mem' h h' p hp k := (h p hp k).add (h' p hp k)
  neg_mem' h p hp k := by
    have := (h p hp k).smul (-1)
    rwa [neg_one_smul, neg_one_smul] at this

variable {hD} {V : Set M} {n j : ℤ}

/-- The residue of the exterior derivative is the exterior derivative of the residue. -/
theorem map_deriv_mem_residuesOver {η : (logForms hD).A} {α : (multipleForms d D m).A}
    (hη : η ∈ logFormsOver hD V j) (h : (η, α) ∈ residuesOver hD m V) :
    ((logForms hD).d η, (multipleForms d D m).d α) ∈ residuesOver hD m V := fun p hp k => by
  have hs (i) : ∀ᶠ y in 𝓝 p.point, y ∉ D → IsSmoothFormAt (𝓡 (2 * d)) (η.1 i) y :=
    Eventually.of_forall fun y hy => (η.2 i y).1 hy
  have hd (i) : ∀ᶠ y in 𝓝 p.point, y ∉ D →
      Manifold.extDeriv (𝓡 (2 * d)) (η.1 i) y = ((logForms hD).d η).1 (i + 1) y :=
    Eventually.of_forall fun y hy => (openForms.deriv_apply η hy).symm
  cases k with
  | zero =>
    refine .of_isLogFormAt ?_
    cases m with
    | zero => exact zero_mem (logFormsOver hD univ _) p.point trivial 0
    | succ m =>
      exact (((hη p.point hp m).of_le (by push_cast; omega)).extDeriv (hs m)).congr (hd m)
  | succ k =>
    exact ((h p hp k).extDeriv (hs _) (eventually_isSmoothFormAt α k p)).congr (hd _)
      (Eventually.of_forall fun q => (openForms.deriv_apply α.1 trivial).symm)

variable (hD) in
/-- **Logarithmic forms together with their residues** along `m` branches of the divisor. -/
abbrev residuePairs (m : ℕ) : LocalComplex M where
  A := (logForms hD).A × (multipleForms d D m).A
  d := (logForms hD).d.prodMap (multipleForms d D m).d
  P V n j := ((logForms hD).P V n (min j m)).prod ((multipleForms d D m).P V n m) ⊓
    residuesOver hD m V
  d_d z := Prod.ext ((logForms hD).d_d _) ((multipleForms d D m).d_d _)
  anti h _ _ _ hz := ⟨⟨(logForms hD).anti h hz.1.1, (multipleForms d D m).anti h hz.1.2⟩,
    fun p hp => hz.2 p (h hp)⟩
  mono h _ hz := ⟨⟨(logForms hD).mono (by omega) hz.1.1, hz.1.2⟩, hz.2⟩
  d_mem hz := ⟨⟨(logForms hD).d_mem hz.1.1, (multipleForms d D m).d_mem hz.1.2⟩,
    map_deriv_mem_residuesOver hz.1.1.2 hz.2⟩
  mem_empty hz _ := ⟨⟨(logForms hD).mem_empty hz.1.1 _, hz.1.2⟩, fun _ hp => hp.elim⟩

/-- There are no logarithmic forms of negative degree. -/
theorem isBoundedBelow_residuePairs : (residuePairs hD m).IsBoundedBelow := fun j =>
  ⟨0, fun V n hn z hz => by
    have h : z = 0 := Prod.ext (Subtype.ext <| funext fun k => hz.1.1.1 k (by omega))
      (Subtype.ext <| Subtype.ext <| funext fun k => hz.1.2.1 k (by omega))
    rw [h]
    exact zero_mem _⟩

/-- The residue of a form with fewer poles vanishes. -/
theorem snd_mem_of_mem_residuePairs {z : (residuePairs hD m).A}
    (hz : z ∈ (residuePairs hD m).P V n j) : z.2 ∈ (multipleForms d D m).P V n j :=
  ⟨hz.1.2.1, fun _ k p hp => (hz.2 p hp k).eventually_eq_zero
    ((hz.1.1.2 p.point hp (m + k)).mono (by omega)) (eventually_isSmoothFormAt z.2 k p)⟩

/-- A form that vanishes near `V` is logarithmic there, with any number of poles. -/
theorem mem_logForms_of_vanish {η : (logForms hD).A}
    (h : η ∈ (openForms.localComplex (𝓡 (2 * d)) hD.compl).P V n (-1)) :
    η ∈ (logForms hD).P V n j :=
  (logForms.isPoleFiltration hD).le_of_neg ⟨h.1, (logForms.mem_logFormsOver_iff (by simp)).2 <|
    (LocalComplex.mem_ofVanishing.1 h).2 (by simp)⟩

variable [CompactSpace M] [T2Space M]

variable (hD) in
/-- The **residues of the logarithmic forms** with `m` poles. -/
def logResidues (m : ℕ) : LocalComplex.Residues (logForms hD) (logForms hD).unfiltered.truncate
    (openForms.localComplex (𝓡 (2 * d)) hD.compl) (residuePairs hD m) (multipleForms d D m) m where
  toLog := (logForms.isPoleFiltration hD).truncateHom
  toSmooth := (logForms.toForms hD).truncate
  form := AddMonoidHom.fst _ _
  residue :=
    { f := AddMonoidHom.snd _ _
      f_d _ := rfl
      f_mem := snd_mem_of_mem_residuePairs }
  form_d _ := rfl
  toLog_form_mem hz := (logForms hD).mono (min_le_left _ _) hz.1.1
  mem_of_mem {V n k w} h h' := (logForms.isPoleFiltration hD).mem_truncate_unfiltered.2
    ⟨(le_total n k).elim (fun hk => (logForms.isPoleFiltration hD).le_self hk h)
      fun hk => (logForms hD).mono hk h, fun hk => mem_logForms_of_vanish (h'.2.1 hk),
      fun hk => mem_logForms_of_vanish (h'.2.2 hk)⟩
  toLog_mem h := mem_logForms_of_vanish h
  exists_form_eq hN hw := by
    obtain ⟨N', hN', α, hα, hn, h⟩ := exists_residue_of_mem_logForms hN hw
    exact ⟨_, inter_mem hN hN', (_, ⟨α, hα⟩),
      ⟨⟨(logForms hD).anti inter_subset_left (by simpa using hw), hn, by simp⟩,
        fun p hp => h p hp.2⟩, rfl⟩
  mem_of_toLog_mem hz h := ⟨⟨by simpa using h, hz.1.2⟩, hz.2⟩
  residue_mem hn hc := ⟨hc.1, fun _ k p _ => Eventually.of_forall fun q =>
    congrFun (hc.1 k (by omega)) q⟩

end FurtherNotions.DeligneWeight

end
