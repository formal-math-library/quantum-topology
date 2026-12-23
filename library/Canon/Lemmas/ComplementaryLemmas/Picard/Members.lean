import Canon.Lemmas.ComplementaryLemmas.Picard.ConnectedBase
import Canon.Lemmas.StatementNotions.AmpleLineBundle.NonvanishingLocus

/-!
# The degrees of the members of a connected family

For a curve `π : Y ⟶ Spec k` the fibre product `S ×_k Y` of the Picard presheaf has the curve on the
right. The exchange of the factors takes a line bundle on it to one on `Y ×_k S`, where the degree on
the fibres is defined. Two members of a family of line bundles over a connected scheme have the same
degree.

## Main results

* `ComplementaryLemmas.Picard.exists_hasFibreDegree_members`.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite
open AlgebraicGeometry

noncomputable section

namespace ComplementaryLemmas.Picard

variable {B Y : Scheme.{u}} (π : Y ⟶ B)

/-- The exchange of the two factors of `Y ×_B S`. -/
def exchange (S : Over B) : (Over.mk π ⊗ S).left ⟶ pullback S.hom π :=
  pullback.lift (snd (Over.mk π) S).left (fst (Over.mk π) S).left
    ((Over.w _).trans (Over.w (fst (Over.mk π) S)).symm)

/-- The base change of `S ×_B Y` along a morphism. -/
def baseMap {S T : Over B} (f : S ⟶ T) : pullback S.hom π ⟶ pullback T.hom π :=
  pullback.map _ _ _ _ f.left (𝟙 Y) (𝟙 B) (by simp only [Category.comp_id, Over.w])
    (by simp only [Category.comp_id, Category.id_comp])

theorem whiskerLeft_exchange {S T : Over B} (f : S ⟶ T) :
    (Over.mk π ◁ f).left ≫ exchange π T = exchange π S ≫ baseMap π f := by
  have h₁ : (Over.mk π ◁ f).left ≫ (snd (Over.mk π) T).left = (snd (Over.mk π) S).left ≫ f.left :=
    congrArg (·.left) (whiskerLeft_snd (Over.mk π) f)
  have h₂ : (Over.mk π ◁ f).left ≫ (fst (Over.mk π) T).left = (fst (Over.mk π) S).left :=
    congrArg (·.left) (whiskerLeft_fst (Over.mk π) f)
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, exchange, baseMap, pullback.lift_fst, pullback.map,
      pullback.lift_fst, exchange, pullback.lift_fst_assoc, h₁]
  · rw [Category.assoc, Category.assoc, exchange, baseMap, pullback.lift_snd, pullback.map,
      pullback.lift_snd, exchange, pullback.lift_snd_assoc, h₂, Category.comp_id]

/-- Line bundles on `S ×_B Y`, seen on `Y ×_B S`. -/
abbrev exchanged (S : Over B) (L : (pullback S.hom π).Modules) : (Over.mk π ⊗ S).left.Modules :=
  (Scheme.Modules.pullback (exchange π S)).obj L

/-- The exchange of the factors commutes with base change. -/
def exchangedBaseChange {S T : Over B} (f : S ⟶ T) (L : (pullback T.hom π).Modules) :
    (Scheme.Modules.pullback (Over.mk π ◁ f).left).obj (exchanged π T L) ≅
      exchanged π S ((Scheme.Modules.pullback (baseMap π f)).obj L) :=
  Scheme.Modules.squareIso (whiskerLeft_exchange π f) L

variable {k : Type u} [Field k] [IsAlgClosed k] {Y : Scheme.{u}} (π : Y ⟶ Spec (CommRingCat.of k))
  [IsSmoothProjectiveCurve π]

/-- **The members of a connected family have one degree.** -/
theorem exists_hasFibreDegree_members {T : Over (Spec (CommRingCat.of k))} [ConnectedSpace T.left]
    {N : (pullback T.hom π).Modules} (hN : N.IsInvertible) :
    ∃ d, ∀ {S : Over (Spec (CommRingCat.of k))} (s : S ⟶ T),
      HasFibreDegree (exchanged π S ((Scheme.Modules.pullback (baseMap π s)).obj N)) d := by
  have : IsSmoothProjectiveCurve (Over.mk π).hom := ‹_›
  obtain ⟨d, hd⟩ := exists_hasFibreDegree (X := Over.mk π) ⟨exchanged π T N, hN.pullback _⟩
  exact ⟨d, fun s ↦ (hd.pullback s).of_iso (exchangedBaseChange π s N)⟩

/-- The trivial line bundle has degree zero. -/
theorem hasFibreDegree_exchanged_unit (S : Over (Spec (CommRingCat.of k))) :
    HasFibreDegree (exchanged π S (SheafOfModules.unit _)) 0 := by
  have : IsSmoothProjectiveCurve (Over.mk π).hom := ‹_›
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover (Over.mk π).hom
  exact (hasFibreDegree_unit C).of_iso (Scheme.Modules.pullbackUnitIso (exchange π S)).symm

/-- The degree of the `n`-th power of a line bundle is `n` times its degree. -/
theorem hasFibreDegree_exchanged_tensorPower {S : Over (Spec (CommRingCat.of k))}
    {L : (pullback S.hom π).Modules} (hL : L.IsInvertible) {d : ℤ}
    (h : HasFibreDegree (exchanged π S L) d) :
    ∀ n : ℕ, HasFibreDegree (exchanged π S (L.tensorPower n)) (n * d)
  | 0 => by
    rw [Nat.cast_zero, zero_mul]
    exact hasFibreDegree_exchanged_unit π S
  | n + 1 => by
    have : IsSmoothProjectiveCurve (Over.mk π).hom := ‹_›
    obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover (Over.mk π).hom
    have hn := StatementNotions.isInvertible_tensorPower hL n
    obtain ⟨i⟩ := Scheme.Modules.nonempty_pullback_tensorObj_iso (exchange π S) hn hL
    rw [Nat.cast_succ, add_one_mul]
    exact ((hasFibreDegree_exchanged_tensorPower hL h n).tensorObj C h (hn.pullback _)
      (hL.pullback _)).of_iso i.symm

end ComplementaryLemmas.Picard
