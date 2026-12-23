/-
Proof that standard generators lift to a once-punctured surface.
-/
import Canon.Export.Manifold.PuncturedMarking.Statements
import Canon.Bridge.Proofs.Export.Manifold.PuncturedMarking
import Canon.Bridge.Proofs.Export.Manifold.SurfaceType
import Canon.Lemmas.Export.Manifold.LoopWords
import Canon.Lemmas.Export.Manifold.SurfaceRelator

/-!
# Lifting standard generators, proved

The generators are carried to a copy of the surface in the lowest universe, lifted there, and the
lift is carried back.
-/

noncomputable section

universe u

namespace Export.Manifold

open FundamentalGroup
open scoped commutatorElement

/-- Standard generators come from a free basis off a puncture.

Route: `Export.exists_homeomorph_surface_type` for a copy in `Type`; `Export.presentation_relabel`
for the letters; `Export.exists_puncturedMarking_concat`, which is the older
`Canon.CassonHeegaard.exists_puncturedMarking` (Dehn–Nielsen–Baer) on the component of the base point, read in
concatenation order with the plane turned over; `Export.concatCongr_map` and
`Export.concatCongr_basepointChange` carry it back. -/
theorem exists_puncturedMarking_proved {S : Type u} [TopologicalSpace S]
    (hS : TopManifold.IsClosedManifold 2 S) (ho : Nonempty (TopManifold.Orientation 2 S))
    {g : ℕ} (hg : 2 ≤ g) {x : S} (a b : Fin g → Concat S x)
    (hab : (FreeGroup.lift (Sum.elim a b)).IsPresentation
      {(List.ofFn fun i : Fin g =>
        ⁅(FreeGroup.of (Sum.inl i) : FreeGroup (Fin g ⊕ Fin g)),
          FreeGroup.of (Sum.inr i)⁆).prod}) :
    ∃ (y : S) (e : EuclideanSpace ℝ (Fin 2) → S), Topology.IsOpenEmbedding e ∧ e 0 = y ∧
      ∃ (x' x'' : ({y}ᶜ : Set S))
        (θ : FreeGroup (Fin g ⊕ Fin g) ≃* Concat ({y}ᶜ : Set S) x')
        (c : Path x (x' : S)) (w : Path x' x'') (l : Path x'' x''),
        (∀ t : unitInterval, (l t : S) =
          e !₂[Real.cos (2 * Real.pi * (t : ℝ)), Real.sin (2 * Real.pi * (t : ℝ))]) ∧
        θ (List.ofFn fun i : Fin g =>
          ⁅(FreeGroup.of (Sum.inl i) : FreeGroup (Fin g ⊕ Fin g)),
            FreeGroup.of (Sum.inr i)⁆).prod = Concat.mk (w.trans (l.trans w.symm)) ∧
        (∀ i, Concat.map (⟨Subtype.val, continuous_subtype_val⟩ : C(({y}ᶜ : Set S), S))
            (rfl : (x' : S) = (x' : S)) (θ (FreeGroup.of (Sum.inl i))) =
              Concat.basepointChange c (a i)) ∧
        (∀ i, Concat.map (⟨Subtype.val, continuous_subtype_val⟩ : C(({y}ᶜ : Set S), S))
            (rfl : (x' : S) = (x' : S)) (θ (FreeGroup.of (Sum.inr i))) =
              Concat.basepointChange c (b i)) := by
  obtain ⟨T, _, ⟨h⟩, hT, hoT⟩ := Export.exists_homeomorph_surface_type hS ho
  set Ψ := Export.concatCongr h x
  set v : Fin g × Fin 2 → Concat T (h x) :=
    fun k => Ψ (Sum.elim a b ((Export.pairLetters g).symm k))
  have hv : FreeGroup.lift (v ∘ Export.pairLetters g) =
      Ψ.toMonoidHom.comp (FreeGroup.lift (Sum.elim a b)) :=
    FreeGroup.ext_hom _ _ fun k => by simp [v]
  have hsur : Function.Surjective (FreeGroup.lift v) := by
    refine (Export.presentation_relabel (Export.pairLetters g) v (R := ∅)).1.1 ?_
    rw [hv, MonoidHom.coe_comp]
    exact Ψ.surjective.comp hab.1
  have hker : (FreeGroup.lift v).ker =
      Subgroup.normalClosure {Canon.SurfaceWord.orientableWord g} := by
    have h1 := (Export.presentation_relabel (Export.pairLetters g) v
      (R := {(List.ofFn fun i : Fin g => ⁅(FreeGroup.of (Sum.inl i) :
        FreeGroup (Fin g ⊕ Fin g)), FreeGroup.of (Sum.inr i)⁆).prod})).2.1 (by
          rw [hv]; exact (MonoidHom.ker_mulEquiv_comp _ Ψ).trans hab.2)
    rwa [Set.image_singleton, Export.map_pairLetters_prod_commutator] at h1
  obtain ⟨y, e, x', x'', θ, c, w, ℓ, he, h0, hℓ, hθ, hgen⟩ :=
    Export.exists_puncturedMarking_concat hT hoT hg hsur hker
  let k : ({y}ᶜ : Set T) ≃ₜ ({h.symm y}ᶜ : Set S) := h.symm.subtype fun z => by simp
  let c' : Path x (k x' : S) :=
    (c.map h.symm.continuous).cast (h.symm_apply_apply x).symm rfl
  have hgen' : ∀ s : Fin g ⊕ Fin g,
      Concat.map (⟨Subtype.val, continuous_subtype_val⟩ : C(({h.symm y}ᶜ : Set S), S)) rfl
          (Export.concatCongr k x' (θ (FreeGroup.of (Export.pairLetters g s)))) =
        Concat.basepointChange c' (Sum.elim a b s) := by
    intro s
    refine (Export.concatCongr_map ⟨Subtype.val, continuous_subtype_val⟩
      ⟨Subtype.val, continuous_subtype_val⟩ k h.symm (fun z => rfl) x' _).trans ?_
    refine ((congrArg _ (hgen _)).trans (Export.concatCongr_basepointChange h.symm c _)).trans ?_
    simp only [v, Equiv.symm_apply_apply, c']
    generalize Sum.elim a b s = q
    obtain ⟨q⟩ := q
    induction q using Path.Homotopic.Quotient.ind with | mk γ =>
    refine congrArg MulOpposite.op ?_
    show Path.Homotopic.Quotient.mk ((c.map h.symm.continuous).symm.trans
      (((γ.map h.continuous).map h.symm.continuous).trans (c.map h.symm.continuous))) =
      Path.Homotopic.Quotient.mk (((c.map h.symm.continuous).cast _ rfl).symm.trans
        (γ.trans ((c.map h.symm.continuous).cast _ rfl)))
    congr 1
    ext t
    simp [Path.trans_apply]
  refine ⟨h.symm y, h.symm ∘ e, h.symm.isOpenEmbedding.comp he, congrArg h.symm h0, k x', k x'',
    ((FreeGroup.freeGroupCongr (Export.pairLetters g)).trans θ).trans
      (Export.concatCongr k x'),
    c', w.map k.continuous, ℓ.map k.continuous, fun t => congrArg h.symm (hℓ t), ?_,
    fun i => hgen' (Sum.inl i), fun i => hgen' (Sum.inr i)⟩
  show Export.concatCongr k x' (θ (FreeGroup.map (Export.pairLetters g) _)) = _
  rw [Export.map_pairLetters_prod_commutator,
    show θ (List.ofFn fun i : Fin g => ⁅FreeGroup.of (i, (0 : Fin 2)),
      FreeGroup.of (i, (1 : Fin 2))⁆).prod = _ from hθ,
    Export.concatCongr_mk, Export.concatMk_tie_assoc, Path.map_trans, Path.map_trans,
    ← Path.map_symm]

end Export.Manifold

end
