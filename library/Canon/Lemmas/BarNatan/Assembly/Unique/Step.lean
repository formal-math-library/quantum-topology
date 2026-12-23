/-
The exchanges that steps of movies perform.
-/
import Canon.Lemmas.BarNatan.Assembly.Unique.Entries
import Canon.Lemmas.BarNatan.Assembly.Unique.Relabel

/-!
# The exchanges of steps

A step of a movie that performs an elementary string interaction, between two relabellings,
exchanges the tangle diagrams of the interaction in a small disk.

## Main results

* `BarNatan.Exchange.exists_of_step`: the exchange of a step.
-/

open CategoryTheory

namespace BarNatan

open ArcDiagram

variable {s : List Bool} {X Y A B : OrientedTangleDiagram s}

namespace OrientedTangleDiagram.Renaming

/-- A relabelling backwards. -/
theorem exists_symm (R : X.Renaming Y) : ∃ S : Y.Renaming X, S.cross = R.cross.symm ∧
    ∀ c, S.strand (R.strand c) = c := by
  obtain ⟨π, h, hπ⟩ := R.exists_isRelabelling
  obtain ⟨S, h1, h2, h3⟩ := h.symm.exists_renaming
  refine ⟨S, h1, fun c => ?_⟩
  rcases c.exists_rep with ⟨x, rfl⟩ | ⟨l, rfl⟩
  · rw [R.strand_thru, S.strand_thru, h1, h2]
    exact congrArg Curves.thru (TangleDiagram.relabel_symm_relabel _ _ x)
  · rw [hπ, h3, π.symm_apply_apply]

/-- The renaming of loops of a relabelling backwards. -/
theorem stateIso_symm {R : X.Renaming Y} {S : Y.Renaming X} (hS : ∀ c, S.strand (R.strand c) = c)
    {a : X.State} {b : Y.State} (h : ∀ c, b (R.cross c) = a c) (h' : ∀ c, a (S.cross c) = b c) :
    (S.stateIso h').symm = R.stateIso h := by
  refine X.iso_ext a fun c => ?_
  rw [R.stateIso_stateCurve]
  have h1 := S.stateIso_stateCurve h' (R.strand c)
  rw [hS] at h1
  rw [← h1, Smoothing.Iso.curve_symm_curve]

end OrientedTangleDiagram.Renaming

/-- The sign of a relabelling, seen from the relabelled record. -/
theorem cubeInvSign_lift_symm {n n' : ℕ} (e : Fin n ≃ Fin n') (a : Fin n' → Bool) :
    cubeInvSign inferInstance (LinearOrder.lift' e e.injective) (fun c => a (e c)) =
      cubeInvSign (LinearOrder.lift' e.symm e.symm.injective) inferInstance a := by
  refine Eq.trans (congrArg (fun S : Set _ => (-1 : ℤ) ^ S.ncard) (Set.ext fun p => ?_))
    (cubeInvSign_comp_equiv e (LinearOrder.lift' e.symm e.symm.injective) inferInstance a)
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_left fun _ => ?_
  change p.1 < p.2 ↔ e.symm (e p.1) < e.symm (e p.2)
  rw [e.symm_apply_apply, e.symm_apply_apply]

namespace Exchange

variable {s₀ : List Bool} {L L' : OrientedTangleDiagram s₀}

/-- The curves that the exchange of a string interaction keeps, between two relabellings. -/
theorem keeps_iff_of_act (E : Exchange L L' X Y) {R : X.Renaming E.before.record}
    (hR : ∀ c, E.before.relabelling.strand (R.strand c) = c) (u v) :
    E.Keeps u v ↔ ∃ b b', R.strand u = b ∧
      E.before.assembly.Share E.after.assembly (Fin.cases (fun _ _ => False) fun _ => Eq) b b' ∧
      E.after.relabelling.strand b' = v := by
  have hR' : ∀ c, R.strand (E.before.relabelling.strand c) = c := fun c =>
    E.before.relabelling.bijective.1 (hR _)
  constructor
  · rintro ⟨o, rfl, rfl⟩
    induction o using Quot.ind with
    | _ o =>
      rcases o with c | ⟨j, c⟩
      · exact ⟨_, _, hR' _, Or.inl ⟨c, rfl, rfl⟩, rfl⟩
      · exact ⟨_, _, hR' _, Or.inr ⟨j.succ, c, c, rfl, rfl, rfl⟩, rfl⟩
  · rintro ⟨b, b', rfl, ⟨c, h1, rfl⟩ | ⟨i, c, c', hc, h1, rfl⟩, rfl⟩
    · exact ⟨Quot.mk _ (Sum.inl c), (congrArg _ h1).trans (hR u), rfl⟩
    · cases i using Fin.cases with
      | zero => exact hc.elim
      | succ j =>
        obtain rfl := hc
        exact ⟨Quot.mk _ (Sum.inr ⟨j, c⟩), (congrArg _ h1).trans (hR u), rfl⟩

/-- The entries of the exchange of a string interaction, between two relabellings. -/
theorem entries_eq_of_act (E : Exchange L L' X Y) {R : X.Renaming E.before.record}
    (hc : E.before.relabelling.cross = R.cross.symm)
    (hR : ∀ c, E.before.relabelling.strand (R.strand c) = c) (f : L.Entries L') (a : X.State)
    (a' : Y.State) : ∑ b, ∑ b',
      (cubeInvSign inferInstance (LinearOrder.lift' R.cross R.cross.injective) a • R.entry a b) ≫
        E.before.assembly.entries E.after.assembly (OrientedPlanarArcCode.activeEntries f
          E.context.piece (L.numNegative + L'.numNegative)) b b' ≫
        (cubeInvSign inferInstance (LinearOrder.lift' E.after.relabelling.cross
          E.after.relabelling.cross.injective) b' • E.after.relabelling.entry b' a') =
      E.entries f a a' := by
  let b : E.before.record.State := fun c => a (E.before.relabelling.cross c)
  let b' : E.after.record.State := fun c => a' (E.after.relabelling.cross c)
  have hb : ∀ c, b (R.cross c) = a c := fun c => congrArg a (by rw [hc, R.cross.symm_apply_apply])
  rw [Finset.sum_eq_single b (fun d _ hd => Finset.sum_eq_zero fun d' _ => ?_)
    fun h => absurd (Finset.mem_univ _) h, Finset.sum_eq_single b' (fun d' _ hd => ?_)
    fun h => absurd (Finset.mem_univ _) h]
  · have h1 : cubeInvSign inferInstance (LinearOrder.lift' R.cross R.cross.injective) a =
        cubeInvSign inferInstance E.before.order a := by
      have h : E.before.relabelling.cross.symm = R.cross := by
        rw [hc]
        rfl
      simp only [OrientedPlanarArcCode.Presentation.order, h]
    have h2 : (E.before.stateIso (E.before.apply_cross a)).symm = (R.stateIso hb).trans
        (E.before.assembly.stateIso (E.before.assembly.apply_cross b)) :=
      congrArg (Smoothing.Iso.trans · _)
        (OrientedTangleDiagram.Renaming.stateIso_symm hR hb fun _ => rfl)
    have h3 := cubeInvSign_lift_symm E.after.relabelling.cross a'
    rw [R.entry_eq hb, E.after.relabelling.entry_eq (a := b') (a' := a') fun _ => rfl, h1, h3,
      Preadditive.comp_zsmul, Preadditive.comp_zsmul, Preadditive.zsmul_comp, smul_smul, mul_comm]
    have h4 : ∀ {A₁ A₂ A₃ A₄ A₅ A₆ : Cob3l s.length} (α : A₁ ⟶ A₂) (β : A₂ ⟶ A₃) (g : A₃ ⟶ A₄)
        (γ : A₄ ⟶ A₅) (δ : A₅ ⟶ A₆), α ≫ (β ≫ g ≫ γ) ≫ δ = (α ≫ β) ≫ g ≫ γ ≫ δ := by
      intros
      simp only [Category.assoc]
    refine congrArg (_ • ·) ((h4 _ _ _ _ _).trans (congrArg₂ (fun f g => f ≫ _ ≫ g) ?_
      (Smoothing.Iso.hom_comp_hom _ _)))
    exact (Smoothing.Iso.hom_comp_hom _ _).trans (congrArg Smoothing.Iso.hom h2.symm)
  · rw [E.after.relabelling.entry_eq_zero fun h => hd (funext fun c => (h c).symm), smul_zero,
      Limits.comp_zero, Limits.comp_zero]
  · rw [R.entry_eq_zero fun h => hd (funext fun c => ?_), smul_zero, Limits.zero_comp]
    obtain ⟨c, rfl⟩ := R.cross.surjective c
    exact (h c).trans (hb c).symm

/-- **A string interaction between two relabellings** is an exchange in a small disk. -/
theorem exists_of_step {ρ : TangleStep X A} {τ : TangleStep A B} {ρ' : TangleStep B Y}
    {σ : LocalStep L L'} (hρ : ρ.interaction = none) (hτ : τ.interaction = some ⟨s₀, L, L', σ⟩)
    (hρ' : ρ'.interaction = none) : ∃ E : Exchange L L' X Y,
      (∀ u v, E.Keeps u v ↔ ∃ b b', ρ.Common u b ∧ τ.Common b b' ∧ ρ'.Common b' v) ∧
      ∀ a a', ∑ b, ∑ b', ρ.entry a b ≫ τ.entry b b' ≫ ρ'.entry b' a' = E.entries σ.entry a a' := by
  obtain ⟨R, hR, hR'⟩ := ρ.exists_renaming hρ
  obtain ⟨S, hS, hS'⟩ := R.exists_symm
  obtain ⟨Q, hQ, hQ'⟩ := ρ'.exists_renaming hρ'
  cases τ with
  | relabel => exact nomatch hτ
  | act D σ' T J ν hJ J' ν' hJ' =>
    cases hτ
    let E : Exchange L L' X Y := ⟨⟨_, _, D, T⟩, ⟨_, D.compositeAssembly (withActive L T) J ν hJ, S⟩,
      ⟨_, D.compositeAssembly (withActive L' T) J' ν' hJ', Q⟩,
      D.isOrdered_compositeAssembly _ J ν hJ, D.isOrdered_compositeAssembly _ J' ν' hJ'⟩
    refine ⟨E, fun u v => ?_, fun a a' => ?_⟩
    · rw [hR, hQ, TangleStep.common_eq (TangleStep.keeps_act_iff D σ T J ν hJ J' ν' hJ')]
      exact E.keeps_iff_of_act hS' u v
    · have h : (TangleStep.act D σ T J ν hJ J' ν' hJ').entry = _ :=
        D.tangleActEntry_eq_entries σ.entry T J ν hJ J' ν' hJ'
      rw [← E.entries_eq_of_act hS hS']
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
      rw [hR', hQ', h]

end Exchange

end BarNatan
