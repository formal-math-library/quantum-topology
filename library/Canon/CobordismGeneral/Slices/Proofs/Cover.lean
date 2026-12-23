import Canon.CobordismLow.Structured.Proofs.Assembly.ExcisionBase
import Canon.CobordismLow.Structured.Proofs.Tower.RobustAll
import Canon.CobordismGeneral.Slices.Proofs.Reindex

/-!
# Theories over an open cover of the values

For any kind of fields, the bordisms with values in either of two open sets include locally in
those with values in their union.  So theories of the latter, read in one more direction, are the
pairs of theories on the two parts which agree on their intersection, for complete targets.

## Main definitions

* `CobordismGeneral.Slices.restrictCover`: restriction to the two parts, into the pullback.

## Main results

* `CobordismGeneral.Slices.isLocal_union_valueSub_le`: excision for two open sets of values.
* `CobordismGeneral.Slices.isWeakEquivalence_restrictCover`: theories over an open cover.
-/

open CategoryTheory Limits Opposite HigherCat Canon.Bordism CobordismLow
open scoped SSet.modelCategoryQuillen
open Canon (mapSpace)

noncomputable section

namespace CobordismGeneral.Slices

variable {n : ℕ} {D : FieldType n}

/-- **Excision for two open sets of values.** If two open conditions on values, kept by linear
maps, cover a third, the bordisms meeting one of them and the third include locally in those
meeting the third. -/
theorem isLocal_union_valueSub_le (T U V : D.Value → Prop) (hT : ∀ L x, T x → T (D.map L x))
    (hU : ∀ L x, U x → U (D.map L x)) (hV : ∀ L x, V x → V (D.map L x))
    (oU : IsOpen {x | U x}) (oV : IsOpen {x | V x}) (hcover : ∀ x, T x → U x ∨ V x)
    (hle : Local.Sub.union (Opens.valueSub D fun x ↦ T x ∧ U x)
      (Opens.valueSub D fun x ↦ T x ∧ V x) ≤ Opens.valueSub D T) :
    Local.IsLocal (Local.Sub.homOfLE hle) := by
  have htop := Tower.isLocal_stageTowerι_of_isOpen (D := Opens.restrictType D T hT)
    (U := ![U, V]) (fun i ↦ by fin_cases i <;> [exact oU; exact oV]) fun σ p ↦
      (hcover _ ((σ.str : TangentField _ σ.family.total).isAdmissible p).2).elim
        (fun h ↦ ⟨0, h⟩) fun h ↦ ⟨1, h⟩
  have h := Opens.isLocal_iUnion_valueSub_le D T hT ![U, V]
    (fun i L x hx ↦ by fin_cases i <;> [exact hU L x hx; exact hV L x hx]) htop
  have e : Local.Sub.iUnion (fun i ↦ Opens.valueSub D fun x ↦ T x ∧ (![U, V] : Fin 2 → _) i x) =
      Local.Sub.union (Opens.valueSub D fun x ↦ T x ∧ U x)
        (Opens.valueSub D fun x ↦ T x ∧ V x) := by
    refine Local.Sub.ext fun z ↦ ⟨fun ⟨i, hi⟩ ↦ ?_, fun hz ↦ hz.elim (fun hz ↦ ⟨0, hz⟩)
      fun hz ↦ ⟨1, hz⟩⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  have key : ∀ {a b : Local.Sub (Opens.fieldBord D)} (ha : a ≤ Opens.valueSub D T)
      (hb : b ≤ Opens.valueSub D T), a = b → Local.IsLocal (Local.Sub.homOfLE ha) →
      Local.IsLocal (Local.Sub.homOfLE hb) := by
    rintro a b ha hb rfl hl
    exact hl
  exact key (Opens.iUnion_valueSub_le D T ![U, V]) hle e h

variable {F : Local.Diagram n} {a b r w : Local.Sub F} (hra : r ≤ a) (hrb : r ≤ b)
  (haw : a ≤ w) (hbw : b ≤ w) (Z : Local.Diagram (n + 1))

/-- Restriction of maps out of a subdiagram read in one more direction to two parts, into those
which agree on a common part. -/
def restrictCover :
    mapSpace (forgetLast n ⋙ w.toDiagram) Z ⟶
      pullback (mapSpace.precomp (Functor.whiskerLeft (forgetLast n) (Local.Sub.homOfLE hra)) Z)
        (mapSpace.precomp (Functor.whiskerLeft (forgetLast n) (Local.Sub.homOfLE hrb)) Z) :=
  pullback.lift
    (mapSpace.precomp (Functor.whiskerLeft (forgetLast n) (Local.Sub.homOfLE haw)) Z)
    (mapSpace.precomp (Functor.whiskerLeft (forgetLast n) (Local.Sub.homOfLE hbw)) Z)
    (by rw [← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp]; rfl)

/-- Restriction to a part is a Kan fibration. -/
theorem fibration_precomp_homOfLE {s t : Local.Sub F} (h : s ≤ t)
    (hZ : Canon.IsInjectivelyFibrant Z) :
    HomotopicalAlgebra.Fibration
      (mapSpace.precomp (Functor.whiskerLeft (forgetLast n) (Local.Sub.homOfLE h)) Z) := by
  have : Mono (Functor.whiskerLeft (forgetLast n) (Local.Sub.homOfLE h)) := by
    have : ∀ d, Mono ((Functor.whiskerLeft (forgetLast n) (Local.Sub.homOfLE h)).app d) :=
        fun d ↦ by
      have : ∀ l, Mono (((Functor.whiskerLeft (forgetLast n) (Local.Sub.homOfLE h)).app d).app l) :=
        fun l ↦ (mono_iff_injective _).2 fun x y e ↦ Subtype.ext (congrArg Subtype.val e :)
      exact NatTrans.mono_of_mono_app _
    exact NatTrans.mono_of_mono_app _
  exact Canon.mapSpace.fibration_precomp _ hZ

/-- **Theories over a union of two parts.** If the union of two parts includes locally in a
third, maps of the third, read in one more direction, into a complete target are the pairs of
maps of the parts which agree on their intersection. -/
theorem isWeakEquivalence_restrictCover (hr : Local.Sub.inter a b ≤ r)
    (hunion : Local.Sub.union a b ≤ w) (hloc : Local.IsLocal (Local.Sub.homOfLE hunion))
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)} (hC : IsSymmetricMonoidalComplete C) :
    Canon.IsWeakEquivalence (restrictCover hra hrb haw hbw (Local.model C)) := by
  have hau := Local.Sub.le_union_left a b
  have hbu := Local.Sub.le_union_right a b
  let ψ {s t : Local.Sub F} (h : s ≤ t) :=
    mapSpace.precomp (Functor.whiskerLeft (forgetLast n) (Local.Sub.homOfLE h)) (Local.model C)
  have pb : IsPullback (ψ hau) (ψ hbu) (ψ hra) (ψ hrb) :=
    Canon.mapSpace.isPullback_precomp
      ((Local.Sub.isPushout_of_le_union hra hrb hau hbu hr le_rfl).map
        ((Functor.whiskeringLeft (Local.Index (n + 1)) (Local.Index n) SSet.{0}).obj
          (forgetLast n)))
      (Local.model C)
  have e : restrictCover hra hrb haw hbw (Local.model C) =
      mapSpace.precomp (Functor.whiskerLeft (forgetLast n) (Local.Sub.homOfLE hunion))
        (Local.model C) ≫ pb.isoPullback.hom := by
    refine pullback.hom_ext ?_ ?_
    · rw [restrictCover, pullback.lift_fst, Category.assoc]
      refine Eq.trans ?_ (congrArg (_ ≫ ·) pb.isoPullback_hom_fst).symm
      rw [← Canon.mapSpace.precomp_comp]
      rfl
    · rw [restrictCover, pullback.lift_snd, Category.assoc]
      refine Eq.trans ?_ (congrArg (_ ≫ ·) pb.isoPullback_hom_snd).symm
      rw [← Canon.mapSpace.precomp_comp]
      rfl
  rw [e]
  exact (isWeakEquivalence_precomp_forgetLast hloc hC).comp
    (Canon.IsWeakEquivalence.of_isIso _)

end CobordismGeneral.Slices
