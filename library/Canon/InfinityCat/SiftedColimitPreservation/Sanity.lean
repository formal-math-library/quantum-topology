import Canon.InfinityCat.SiftedColimitPreservation
import Canon.Lemmas.InfinityCat.SiftedDirected
import Canon.Lemmas.InfinityCat.SmallColimits
import Canon.Lemmas.SSet.MapsToColimitNerve
import Canon.Lemmas.SSet.NerveColimitExists
import Canon.InfinityCat.Cofinal.Sanity
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Preorder.Finite

/-!
# Tests for preservation of sifted colimits

The values of a sifted diagram in a poset are nonempty and directed, so a finite poset has a
greatest one among them and every monotone map out of it preserves sifted colimits.  The
conjunction of two truth values and the constant map at `1` do so without preserving all small
colimits.  The map from the natural numbers with a top to `0 < 1` that is `1` only at the top
loses the colimit of the natural numbers.
-/

namespace InfinityCat

namespace SiftedColimitPreservationSanity

universe w u

open CategoryTheory Simplicial SSet Opposite

/-- The identity preserves sifted colimits. -/
theorem preservesSiftedColimits_id (X : SSet.{u}) : PreservesSiftedColimits.{w} (𝟙 X) := by
  intro K _ _ p c hc
  rw [MapsToColimit, Category.comp_id]
  exact ⟨c, by simp, rfl, hc⟩

/-- Maps that preserve sifted colimits compose. -/
theorem preservesSiftedColimits_comp {X Y Z : SSet.{u}} {F : X ⟶ Y} {G : Y ⟶ Z}
    (hF : PreservesSiftedColimits.{w} F) (hG : PreservesSiftedColimits.{w} G) :
    PreservesSiftedColimits.{w} (F ≫ G) := fun K hK hs p c hc => by
  obtain ⟨c₁, h₁, h₂, h₃⟩ := hF K hK hs p c hc
  obtain ⟨c₂, h₄, h₅, h₆⟩ := hG K hK hs _ c₁ h₃
  refine ⟨c₂, h₄.trans (congrArg _ h₁), h₅.trans ((congrArg _ h₂).trans ?_), h₆⟩
  simp only [Functor.map_comp, NatTrans.comp_app]
  rfl

/-- A map that preserves all small colimits preserves the sifted ones. -/
theorem preservesSiftedColimits_of_preservesSmallColimits {X Y : SSet.{u}} {F : X ⟶ Y}
    (h : SSet.PreservesSmallColimits.{w} F) : PreservesSiftedColimits.{w} F :=
  fun K hK _ p c hc => h K hK p c hc

/-- Between quasicategories the notion is the one of HTT §1.2.13: the image of a sifted colimit
cylinder is a colimit cylinder of the composite diagram. -/
theorem preservesSiftedColimits_iff_isColimitCocone {X Y : SSet.{u}} [Quasicategory Y]
    (F : X ⟶ Y) :
    PreservesSiftedColimits.{w} F ↔ ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), IsSifted K →
      ∀ (p : K ⟶ X) (c : (coconeSpace p) _⦋0⦌), SSet.IsColimitCocone c →
        InfinityCat.IsColimitCocone (coconeCylinder c ≫ F) (F.app _ (coconeApex c)) :=
  forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun c => forall_congr' fun _ => mapsToColimit_iff_isColimitCocone F c

/-- Every monotone map out of a finite poset preserves sifted colimits: the values of a sifted
diagram have a greatest one. -/
theorem preservesSiftedColimits_nerveMap_of_finite {P Q : Type u} [PartialOrder P]
    [_root_.Finite P] [Preorder Q] {f : P → Q} (hf : Monotone f) :
    PreservesSiftedColimits.{w} (nerveMap hf.functor) := by
  intro K _ hK p c hc
  obtain ⟨k₀⟩ := hK.1
  let v : K _⦋0⦌ → P := fun k => nerveEquiv (p.app _ k)
  have hv : ∀ e : K _⦋1⦌, v (K.δ 1 e) ≤ v (K.δ 0 e) := fun e => by
    simp only [v]
    rw [SSet.δ_naturality_apply p 1 e, SSet.δ_naturality_apply p 0 e]
    exact DiscreteDiagram.le_of_nerve_edge (p.app _ e)
  obtain ⟨m, ⟨k, hk⟩, hmax⟩ := (Set.toFinite (Set.range v)).exists_maximal ⟨v k₀, k₀, rfl⟩
  have hg : IsGreatest (Set.range v) m := by
    refine ⟨⟨k, hk⟩, ?_⟩
    rintro _ ⟨l, rfl⟩
    obtain ⟨j, h1, h2⟩ := hK.exists_le_le v hv k l
    exact h2.trans (hmax ⟨j, rfl⟩ (hk ▸ h1))
  have ha : nerveEquiv (coconeApex c) = m :=
    ((isColimitCocone_nerve_iff_isLUB p c).1 hc).unique hg.isLUB
  rw [mapsToColimit_nerve_iff_isLUB]
  change IsLUB (Set.range (f ∘ v)) (f (nerveEquiv (coconeApex c)))
  rw [Set.range_comp, ha]
  exact (hf.map_isGreatest hg).isLUB

/-- The constant map at the greatest element of `0 < 1` preserves sifted colimits. -/
theorem preservesSiftedColimits_const_one :
    PreservesSiftedColimits.{0}
      (nerveMap (monotone_const (α := Fin 2) (c := (1 : Fin 2))).functor) :=
  preservesSiftedColimits_nerveMap_of_finite monotone_const

/-- The constant map at the greatest element does not preserve the colimit of the empty
diagram. -/
theorem not_preservesSmallColimits_const_one :
    ¬ SSet.PreservesSmallColimits.{0}
      (nerveMap (monotone_const (α := Fin 2) (c := (1 : Fin 2))).functor) := by
  intro h
  have hr := NerveColimit.range_setDiagram (∅ : Set (Fin 2))
  obtain ⟨c, hc⟩ := exists_coconeApex_eq_of_upperBound
    (NerveColimit.setDiagram (∅ : Set (Fin 2))) (0 : Fin 2) fun k => (show False from k.2).elim
  have hcc : SSet.IsColimitCocone c := (isColimitCocone_nerve_iff_isLUB _ c).2 (by
    rw [hr, hc]; exact ⟨by simp, fun x _ => Fin.zero_le _⟩)
  have h' := (mapsToColimit_nerve_iff_isLUB _ _ c).1 (h _ (fun _ => inferInstance) _ c hcc)
  have : (1 : Fin 2) ≤ 0 := h'.2 (by rintro _ ⟨k, -⟩; exact (show False from k.2).elim)
  exact absurd this (by decide)

/-- The four pairs of truth values. -/
abbrev Square : Type :=
  {_x : Fin 2 × Fin 2 // True}

/-- The conjunction of two truth values. -/
def conj (x : Square) : Fin 2 :=
  min x.1.1 x.1.2

/-- The conjunction is monotone. -/
theorem monotone_conj : Monotone conj :=
  fun _ _ h => min_le_min h.1 h.2

/-- The conjunction preserves sifted colimits. -/
theorem preservesSiftedColimits_conj :
    PreservesSiftedColimits.{0} (nerveMap monotone_conj.functor) :=
  preservesSiftedColimits_nerveMap_of_finite monotone_conj

/-- The conjunction does not preserve the colimit of the discrete diagram of two elements. -/
theorem not_preservesSmallColimits_conj :
    ¬ SSet.PreservesSmallColimits.{0} (nerveMap monotone_conj.functor) := by
  intro h
  let S : Set Square := {⟨(0, 1), trivial⟩, ⟨(1, 0), trivial⟩}
  obtain ⟨c, hc⟩ := exists_coconeApex_eq_of_upperBound (NerveColimit.setDiagram S)
    (⟨(1, 1), trivial⟩ : Square) fun _ => ⟨Fin.le_last _, Fin.le_last _⟩
  have hcc : SSet.IsColimitCocone c := (isColimitCocone_nerve_iff_isLUB _ c).2 (by
    rw [NerveColimit.range_setDiagram, hc]
    refine ⟨fun x _ => ⟨Fin.le_last _, Fin.le_last _⟩, fun b hb => ?_⟩
    exact ⟨(hb (Set.mem_insert_of_mem _ (Set.mem_singleton _))).1, (hb (Set.mem_insert _ _)).2⟩)
  have h' := (mapsToColimit_nerve_iff_isLUB _ _ c).1 (h _ (fun _ => inferInstance) _ c hcc)
  change IsLUB _ (conj (nerveEquiv (coconeApex c))) at h'
  rw [hc] at h'
  have : (1 : Fin 2) ≤ 0 := h'.2 (by
    rintro _ ⟨⟨x, hx⟩, rfl⟩
    change conj x ≤ 0
    rcases hx with rfl | rfl <;> decide)
  exact absurd this (by decide)

/-- The map from the natural numbers with a top to `0 < 1` that is `1` only at the top. -/
noncomputable def atTop : WithTop ℕ →o Fin 2 where
  toFun x := if x = ⊤ then 1 else 0
  monotone' a b h := by
    by_cases hb : b = ⊤
    · simp only [hb, if_true]
      exact Fin.le_last _
    · have ha : a ≠ ⊤ := fun ha => hb (top_le_iff.1 (ha ▸ h))
      simp [ha, hb]

/-- The map that is `1` only at the top does not preserve the colimit of the natural numbers. -/
theorem not_preservesSiftedColimits_atTop :
    ¬ PreservesSiftedColimits.{0} (nerveMap atTop.monotone.functor) := by
  intro h
  let p : nerve ℕ ⟶ nerve (WithTop ℕ) := nerveMap (WithTop.coe_mono (α := ℕ)).functor
  obtain ⟨c, hc⟩ := exists_coconeApex_eq_of_upperBound p (⊤ : WithTop ℕ) fun _ => le_top
  have hlub : SSet.IsColimitCocone c := by
    refine (isColimitCocone_nerve_iff_isLUB _ c).2 ?_
    rw [hc]
    refine ⟨fun _ _ => le_top, fun b hb => ?_⟩
    induction b with
    | top => exact le_rfl
    | coe n =>
      have h' : ((n + 1 : ℕ) : WithTop ℕ) ≤ (n : WithTop ℕ) := hb ⟨nerveEquiv.symm (n + 1), rfl⟩
      exact absurd (WithTop.coe_le_coe.1 h') (Nat.not_succ_le_self n)
  have h' := (mapsToColimit_nerve_iff_isLUB _ _ c).1
    (h (nerve ℕ) (fun _ => inferInstance) (isSifted_nerve_of_semilatticeSup ℕ) _ c hlub)
  have h1 : atTop (nerveEquiv (coconeApex c)) ≤ 0 := h'.2 (by
    rintro _ ⟨k, rfl⟩
    exact le_of_eq (show (if ((nerveEquiv k : ℕ) : WithTop ℕ) = ⊤ then (1 : Fin 2) else 0) = 0 from
      if_neg WithTop.coe_ne_top))
  rw [hc] at h1
  exact absurd ((if_pos rfl).symm.trans_le h1) (by decide : ¬ (1 : Fin 2) ≤ 0)

end SiftedColimitPreservationSanity

end InfinityCat
