import Canon.CobordismLow.DimensionOne.Proofs.Circles.Thicken
import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.PreorderExhaustion

/-!
# The cut sets valid on a family

They form a countable ordered set in which every finite part is joined to a point: a set `f` lies
over its union with a cut set compatible with all of the part, which lies under that cut set.  So
their nerve is weakly contractible.

## Main results

* `CobordismLow.DimensionOne.isContractible_nerve_validCuts`.
-/

open CategoryTheory Set Canon Canon.Bordism

namespace CobordismLow.DimensionOne

/-- There are countably many cut sets, their end points being rational. -/
instance : Countable CutSet := by
  let g : Finset (ℚ × ℚ) → Finset (ℝ × ℝ) := fun F => F.image fun p => ((p.1 : ℝ), (p.2 : ℝ))
  have := (Set.countable_range g).to_subtype
  refine Function.Injective.countable (β := Set.range g) (f := fun S => ⟨S.cuts, ?_⟩)
    fun S S' h => CutSet.ext (congrArg Subtype.val h)
  refine ⟨S.cuts.preimage (fun p : ℚ × ℚ => ((p.1 : ℝ), (p.2 : ℝ))) ?_, ?_⟩
  · exact fun p _ q _ h => Prod.ext (Rat.cast_injective (α := ℝ) (congrArg Prod.fst h))
      (Rat.cast_injective (α := ℝ) (congrArg Prod.snd h))
  · refine Finset.ext fun J => ?_
    simp only [g, Finset.mem_image]
    refine ⟨fun ⟨p, hp, hpJ⟩ => hpJ ▸
      (Finset.mem_preimage (f := fun p : ℚ × ℚ => ((p.1 : ℝ), (p.2 : ℝ)))).1 hp, fun hJ => ?_⟩
    obtain ⟨⟨x, hx⟩, y, hy⟩ := S.rational J hJ
    exact ⟨(x, y), (Finset.mem_preimage (f := fun p : ℚ × ℚ => ((p.1 : ℝ), (p.2 : ℝ)))).2
      (show (((x : ℝ), (y : ℝ)) : ℝ × ℝ) ∈ S.cuts by rwa [hx, hy]), Prod.ext hx hy⟩

variable {m : ℕ} {k : Fin 1 → ℕ} {a : SimplexCategory}

/-- The cut sets valid on a family. -/
abbrev ValidCuts (σ : BordismFamily 1 m k a.len) : Type := {S : CutSet // IsValid S σ}

variable {σ : BordismFamily 1 m k a.len}

/-- A cut set compatible with finitely many valid ones, with the union with each. -/
theorem exists_join (p₀ : ValidCuts σ) (F : Finset (ValidCuts σ)) :
    ∃ (z : ValidCuts σ) (u : ValidCuts σ → ValidCuts σ),
      ∀ f, f = p₀ ∨ f ∈ F → (u f).1.cuts = f.1.cuts ∪ z.1.cuts := by
  classical
  obtain ⟨z, hz, hu⟩ := exists_thickening ((insert p₀ F).image Subtype.val)
    ((Finset.insert_nonempty _ _).image _) fun f hf => by
      obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hf
      exact g.2
  choose u hu hu' using hu
  refine ⟨⟨z, hz⟩, fun f => if h : f.1 ∈ (insert p₀ F).image Subtype.val then ⟨u f.1 h, hu' f.1 h⟩
    else f, fun f hf => ?_⟩
  simp only [dif_pos (Finset.mem_image_of_mem Subtype.val (Finset.mem_insert.2 hf))]
  exact hu f.1 _

/-- The nerve of the cut sets valid on a family is weakly contractible as soon as there is
one. -/
theorem isContractible_nerve_validCuts (p₀ : ValidCuts σ) :
    IsContractibleSSet (nerve (ValidCuts σ)) := by
  classical
  choose z u hu using exists_join p₀
  have : Nonempty (ValidCuts σ) := ⟨p₀⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (ValidCuts σ)
  let step : ℕ → Finset (ValidCuts σ) → Finset (ValidCuts σ) := fun n F =>
    insert (e n) (insert (z F) (F ∪ (insert p₀ F).image (u F)))
  let G : ℕ → Finset (ValidCuts σ) := fun n => Nat.rec {p₀} step n
  have hsucc : ∀ n, G n ⊆ G (n + 1) := fun n x hx =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hx))
  let GS : ℕ → Set (ValidCuts σ) := fun n => {f | f ∈ G n}
  have hmono : Monotone GS := monotone_nat_of_le_succ fun n _ hx => hsucc n hx
  refine isContractible_nerve_of_exhaustion hmono (fun p => ?_) (p₀ := p₀)
    (Finset.mem_singleton_self p₀) fun n => ?_
  · obtain ⟨n, rfl⟩ := he p
    exact ⟨n + 1, Finset.mem_insert_self (e n) _⟩
  · have hp₀ : p₀ ∈ G n := hmono (Nat.zero_le n) (Finset.mem_singleton_self p₀)
    have hz : z (G n) ∈ G (n + 1) :=
      Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hmem : ∀ f ∈ G n, u (G n) f ∈ G (n + 1) := fun f hf =>
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem hf))))
    have hu' : ∀ f ∈ G n, (u (G n) f).1.cuts = f.1.cuts ∪ (z (G n)).1.cuts := fun f hf =>
      hu (G n) f (Or.inr hf)
    have hle₁ : ∀ f ∈ G n, u (G n) f ≤ f := fun f hf => by
      change f.1.cuts ⊆ (u (G n) f).1.cuts
      rw [hu' f hf]
      exact Finset.subset_union_left
    have hle₂ : ∀ f ∈ G n, u (G n) f ≤ z (G n) := fun f hf => by
      change (z (G n)).1.cuts ⊆ (u (G n) f).1.cuts
      rw [hu' f hf]
      exact Finset.subset_union_right
    let A := GS n
    let B := GS (n + 1)
    let join : A ⥤ B := Monotone.functor (f := fun f : A => (⟨u (G n) f.1, hmem f.1 f.2⟩ : B))
      fun f g h => by
        change (u (G n) g.1).1.cuts ⊆ (u (G n) f.1).1.cuts
        rw [hu' f.1 f.2, hu' g.1 g.2]
        exact Finset.union_subset_union h subset_rfl
    have nat : ∀ F F' : A ⥤ B, (∀ f, F.obj f ≤ F'.obj f) → HasNatTrans F F' := fun F F' h =>
      ⟨{ app := fun f => homOfLE (h f), naturality := fun _ _ _ => Subsingleton.elim _ _ }⟩
    refine ((Relation.EqvGen.rel join _ (nat _ _ fun f => hle₁ f.1 f.2)).symm.trans _ _ _
      (Relation.EqvGen.rel join ((Functor.const A).obj ⟨z (G n), hz⟩)
        (nat _ _ fun f => hle₂ f.1 f.2))).trans _ _ _ ?_
    refine (Relation.EqvGen.rel
      ((Functor.const A).obj (⟨u (G n) p₀, hmem p₀ hp₀⟩ : B)) _
      (nat _ _ fun _ => hle₂ p₀ hp₀)).symm.trans _ _ _ ?_
    exact Relation.EqvGen.rel _ _ (nat _ _ fun _ => hle₁ p₀ hp₀)

end CobordismLow.DimensionOne
