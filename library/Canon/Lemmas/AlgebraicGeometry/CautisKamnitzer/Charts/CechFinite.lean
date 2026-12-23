import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Charts.ChartRatios
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Charts.Diagram
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.StackChart
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.CechSystemModule

/-!
# Chart ratios of coherent modules along a factor `Y_n`

Over an open `V` of another variety, the sections of a coherent module on the product over the
intersections of the stack charts of `Y_n` carry projective chart ratios.

## Main results

* `CautisKamnitzer.nonempty_chartRatios_cechSystem`: the chart ratios of a coherent module.
-/

open CategoryTheory TensorProduct AlgebraicGeometry GradedRingDiagram

noncomputable section

namespace CautisKamnitzer

open Chain

variable {N n : ℕ} (hn : n ≤ N) {ι : Type} (e : ι ≃ (Fin n → Fin 2))

/-- Different words have different frames. -/
theorem wordFrame_injective : Function.Injective (wordFrame (N := N) hn) := fun u v h => by
  funext k
  have := congrArg Prod.fst (congrFun (congrFun h (Fin.last n)) k)
  simpa [wordFrame, stackFrame, stack] using this

/-- The frame of the letters of a word below `n`. -/
theorem wordFrame_restrict (v : ℕ → Fin 2) :
    wordFrame (N := N) hn (fun k => v k) = stackFrame v hn :=
  funext fun i => stack_congr
    (w := fun l => if h : l < n then (fun k : Fin n => v k) ⟨l, h⟩ else 0) (w' := v)
    (le_trans (Nat.le_of_lt_succ i.2) hn) fun _ hl =>
      dif_pos (lt_of_lt_of_le hl (Nat.le_of_lt_succ i.2))

/-- The set of charts of a set of indices; all charts for the empty set. -/
def chartPos (S : Finset ι) : ChartSet n :=
  ⟨if S.Nonempty then S.image e else Finset.univ, by
    split_ifs with h
    · exact h.image _
    · exact Finset.univ_nonempty⟩

theorem chartPos_mono {S T : Finset ι} (hS : S.Nonempty) (h : S ⊆ T) :
    chartPos e S ≤ chartPos e T := by
  show (if S.Nonempty then S.image e else Finset.univ) ⊆
    (if T.Nonempty then T.image e else Finset.univ)
  rw [if_pos hS, if_pos (hS.mono h)]
  exact Finset.image_subset_image h

/-- The universal chains over the intersections of the stack charts form an overlap family. -/
theorem isOverlapFamily_chartPos :
    IsOverlapFamily (fun j => wordFrame (N := N) hn (e j))
      (fun S : Finset ι => chartChain hn (chartPos e S)) := by
  refine ⟨fun a b h => e.injective ?_, fun S hS => ?_⟩
  · exact wordFrame_injective hn h
  · have := isUniversalFor_chartChain hn (chartPos e S)
    have hF : chartFrames (N := N) hn (chartPos e S) = S.image fun j => wordFrame hn (e j) := by
      rw [chartFrames, show (chartPos e S).1 = S.image e from if_pos hS, Finset.image_image]
      rfl
    exact hF ▸ this

variable (d : ℤ) (w : Fin 2 → ℤ) {Q : Type} [Preorder Q] (Y : GradedRingDiagram Q) (V : Q)

/-- The system of a module on `Y_n × Y` in the stack charts over `V`. -/
abbrev stackSystem :
    ((chartDiagram hn d w).prod Y).Modules ⥤ Finset ι ⥤ ModuleCat.{0} (Y.ring V) :=
  cechSystem (X := chartDiagram hn d w) (Y := Y) (chartPos e)
    (fun hS h => chartPos_mono e hS h) V

variable {d w Y} {M : ((chartDiagram hn d w).prod Y).Modules}

attribute [local instance] cechModule

/-- **A coherent module carries the chart ratios.** -/
theorem nonempty_chartRatios_cechSystem [Fintype ι] [DecidableEq ι] (hM : IsCoherent M) :
    Nonempty (GradedCech.ChartRatios ((stackSystem hn e d w Y V).obj M)) := by
  let : ∀ S, Module (chartOverlap hn (chartPos e S)) (((stackSystem hn e d w Y V).obj M).obj S) :=
    fun S => cechModule (X := chartDiagram hn d w) (Y := Y) (chartPos e)
      (fun hS h => chartPos_mono e hS h) V M S
  have : ∀ S, SMulCommClass (chartOverlap hn (chartPos e S)) (Y.ring V)
      (((stackSystem hn e d w Y V).obj M).obj S) := fun S => smulCommClass_cechObj
    (X := chartDiagram hn d w) (Y := Y) (pos := chartPos e)
      (fun hS h => chartPos_mono e hS h) V M S
  have hU := isOverlapFamily_chartPos (N := N) hn e
  have haway {S : Finset ι} {j : ι} (hj : j ∈ S) :
      letI := (chartRes hn (chartPos_mono e (Finset.singleton_nonempty j)
        (Finset.singleton_subset_iff.2 hj))).toRingHom.toAlgebra
      IsLocalization.Away (∏ l ∈ S, overlapRatio hU {j} j l) (chartOverlap hn (chartPos e S)) :=
    isLocalizationAway_overlapRatio hU hj (map_chartRes hn _)
  have hprod {S : Finset ι} {j : ι} (hj : j ∈ S) :
      chartRes hn (chartPos_mono e (Finset.singleton_nonempty j)
        (Finset.singleton_subset_iff.2 hj)) (∏ l ∈ S, overlapRatio hU {j} j l) =
          ∏ l ∈ S, overlapRatio hU S j l :=
    (map_prod _ _ _).trans (Finset.prod_congr rfl fun l _ => map_overlapRatio hU
      (Finset.singleton_subset_iff.2 hj) (Finset.mem_singleton_self j) l (map_chartRes hn _))
  refine ⟨chartRatios hn hU (fun j => ⟨_, rfl⟩)
    (fun v => ⟨e.symm (fun k => v k), by rw [Equiv.apply_symm_apply, wordFrame_restrict]⟩)
    (fun j a x => algebraMap_smul_cechObj (X := chartDiagram hn d w) (Y := Y)
      (fun hS h => chartPos_mono e hS h) V M {j} a x)
    (fun {S T} h hS φ hφ r x => ?_) (fun {S j} hj x => ?_) (fun {S j} hj y hy => ?_)
    (fun j => IsCoherent.exists_cech_generators (X := chartDiagram hn d w) (Y := Y)
      (pos := chartPos e) (hpos := fun hS h => chartPos_mono e hS h) (V := V) (M := M) hM j)⟩
  · obtain rfl : φ = chartRes hn (chartPos_mono e hS h) :=
      (isUniversalFor_chartChain hn _).algHom_ext
        (hφ.trans (map_chartRes hn (chartPos_mono e hS h)).symm)
    exact res_smul_cechObj (X := chartDiagram hn d w) (Y := Y) (pos := chartPos e)
      (hpos := fun hS h => chartPos_mono e hS h) (V := V) (M := M) h hS r x
  · obtain ⟨r, y, hy⟩ := IsCoherent.exists_cechRes_eq (X := chartDiagram hn d w) (Y := Y)
      (pos := chartPos e) (hpos := fun hS h => chartPos_mono e hS h) (V := V) (M := M) hM
      (Finset.singleton_subset_iff.2 hj)
      (Finset.singleton_nonempty j) _ (haway hj) x
    exact ⟨r, y, hy.trans (congrArg
      (fun c : chartOverlap hn (chartPos e S) => c ^ r • x) (hprod hj))⟩
  · exact IsCoherent.exists_pow_smul_eq_zero (X := chartDiagram hn d w) (Y := Y)
      (pos := chartPos e) (hpos := fun hS h => chartPos_mono e hS h) (V := V) (M := M) hM
      (Finset.singleton_subset_iff.2 hj)
      (Finset.singleton_nonempty j) _ (haway hj) y hy

end CautisKamnitzer
