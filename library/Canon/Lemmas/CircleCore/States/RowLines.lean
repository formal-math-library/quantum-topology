/-
Bordisms with lines between their members.
-/
import Canon.Lemmas.CircleCore.Labels.Values
import Canon.Lemmas.CircleCore.States.ConstantClusters
import Canon.Lemmas.CircleCore.Rows.Row

/-!
# Bordisms with lines between their members

The members of a tuple of framed bordisms may be separated by the lines along which it is cut. A
field theory that is constant on clusters then only sees which members lie between the same lines.
So the value of the tuple is a row whose columns are values of its members.

## Main definitions and results

* `AdditionalLemmas.CircleCore.LiesBetween`: the members lie on given sides of the lines.
* `AdditionalLemmas.CircleCore.LiesBetween.isGroupedRow`
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherFusion
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {m m' a a' a₁ a₂ b l : ℕ}

/-- The member `β` of the tuple lies after the lines with `s β j = 0` and before those with
`s β j = 1`, and the same holds for the lines of the bounding circle. -/
structure LiesBetween (T : BordFamily m a b l) (s : Fin m → (⦋a⦌ ⟶ ⦋1⦌)) : Prop where
  avoids (β) : Avoids (T.1.1 0) (s β).toOrderHom (T.1.2 β)
  avoids_outer (β) : Avoids ((outerLines l).reindex (s β).toOrderHom) (s β).toOrderHom (T.1.2 β)

/-- The points of the tuple between two of the lines. -/
theorem LiesBetween.mem_reindex_iff {T : BordFamily m a b l} {s : Fin m → (⦋a⦌ ⟶ ⦋1⦌)}
    (h : LiesBetween T s) (α : ⦋a'⦌ ⟶ ⦋a⦌) (β : Fin m) (z) :
    z ∈ (StableStrTuple.reindex (columnMap α b) T).1.2 β ↔
      z ∈ T.1.2 β ∧ (α ≫ s β).toOrderHom 0 = 0 ∧ (α ≫ s β).toOrderHom (Fin.last _) = 1 := by
  refine and_congr_right fun hz => ?_
  have hz' : z ∈ (T.reindex fun _ => OrderHom.id).1.2 β := (StableStrTuple.reindex_id T).symm ▸ hz
  refine (Fin.forall_fin_succ (n := 2)).trans
    ((and_iff_left fun i : Fin 2 => hz'.2 i.succ).trans ?_)
  exact (h.avoids β).lt_and_lt_iff hz (α.toOrderHom 0) (α.toOrderHom (Fin.last _))

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {f : PBordFrGamma 3 3 ⟶ R} {M : ℕ}

/-- **A field theory that is constant on clusters only sees which members lie between the same two
lines.** -/
theorem IsConstantOnClusters.cellMap_eq (hf : IsConstantOnClusters f M) (hm : m' ≤ M)
    {T : BordFamily m a₁ b l} {T' : BordFamily m a₂ b l} {s : Fin m → (⦋a₁⦌ ⟶ ⦋1⦌)}
    {s' : Fin m → (⦋a₂⦌ ⟶ ⦋1⦌)} (h : LiesBetween T s) (h' : LiesBetween T' s')
    (hI : ∀ i : Fin 2, T.1.1 i.succ = T'.1.1 i.succ) (hG : T.1.2 = T'.1.2)
    (γ γ' : @Quiver.Hom SegalGamma _ m m') (α : ⦋a'⦌ ⟶ ⦋a₁⦌) (α' : ⦋a'⦌ ⟶ ⦋a₂⦌) (t : ⦋a'⦌ ⟶ ⦋1⦌)
    (hγ : ∀ β, γ.hom.toFun β.succ ≠ 0 → (α ≫ s β).toOrderHom 0 = 0 →
      (α ≫ s β).toOrderHom (Fin.last _) = 1 → α ≫ s β = t)
    (hγ' : ∀ β, γ'.hom.toFun β.succ ≠ 0 → (α' ≫ s' β).toOrderHom 0 = 0 →
      (α' ≫ s' β).toOrderHom (Fin.last _) = 1 → α' ≫ s' β = t)
    (hs : ∀ β (j : Fin m'), (γ.hom.toFun β.succ = j.succ ∧ (α ≫ s β).toOrderHom 0 = 0 ∧
        (α ≫ s β).toOrderHom (Fin.last _) = 1) ↔ (γ'.hom.toFun β.succ = j.succ ∧
          (α' ≫ s' β).toOrderHom 0 = 0 ∧ (α' ≫ s' β).toOrderHom (Fin.last _) = 1)) :
    cellMap f T ≫ (grids R).map (γ ×ₘ α.op ×ₘ 𝟙 _) =
      cellMap f T' ≫ (grids R).map (γ' ×ₘ α'.op ×ₘ 𝟙 _) := by
  let S {a : ℕ} (γ : @Quiver.Hom SegalGamma _ m m') (α : ⦋a'⦌ ⟶ ⦋a⦌) (T : BordFamily m a b l) :
      BordFamily m' a' b l :=
    StableStrTuple.gamma γ.hom.toFun (StableStrTuple.reindex (columnMap α b) T)
  have hS {a : ℕ} (γ : @Quiver.Hom SegalGamma _ m m') (α : ⦋a'⦌ ⟶ ⦋a⦌) (T : BordFamily m a b l) :
      cellMap f T ≫ (grids R).map (γ ×ₘ α.op ×ₘ 𝟙 _) = cellMap f (S γ α T) := by
    have e : γ ×ₘ α.op ×ₘ 𝟙 (op ⦋b⦌) = (𝟙 _ ×ₘ α.op ×ₘ 𝟙 _) ≫ (γ ×ₘ 𝟙 _ ×ₘ 𝟙 _) :=
      Prod.ext (Category.id_comp _).symm
        (Prod.ext (Category.comp_id _).symm (Category.comp_id _).symm)
    rw [e, Functor.map_comp, ← Category.assoc]
    exact (congrArg (· ≫ _) (cellMap_left f T α)).trans (cellMap_gamma f _ γ)
  have key {a : ℕ} {T : BordFamily m a b l} {s : Fin m → (⦋a⦌ ⟶ ⦋1⦌)} (h : LiesBetween T s)
      (γ : @Quiver.Hom SegalGamma _ m m') (α : ⦋a'⦌ ⟶ ⦋a⦌) (j z) : z ∈ (S γ α T).1.2 j ↔
        ∃ β, (γ.hom.toFun β.succ = j.succ ∧ (α ≫ s β).toOrderHom 0 = 0 ∧
          (α ≫ s β).toOrderHom (Fin.last _) = 1) ∧ z ∈ T.1.2 β := by
    refine (mem_gamma_iff _ _ j z).trans (exists_congr fun β => ?_)
    rw [h.mem_reindex_iff]
    tauto
  let C {a : ℕ} {T : BordFamily m a b l} {s : Fin m → (⦋a⦌ ⟶ ⦋1⦌)} (h : LiesBetween T s)
      (γ : @Quiver.Hom SegalGamma _ m m') (α : ⦋a'⦌ ⟶ ⦋a⦌)
      (hγ : ∀ β, γ.hom.toFun β.succ ≠ 0 → (α ≫ s β).toOrderHom 0 = 0 →
        (α ≫ s β).toOrderHom (Fin.last _) = 1 → α ≫ s β = t) :
      ((clusters m').obj (op ((consFunctor 2).obj (⦋a'⦌, (consFunctor 1).obj
        (⦋b⦌, zeroIndex 1))))) _⦋l⦌ :=
    { bordism := S γ α T
      side := t.toOrderHom
      avoids := fun j z hz i => by
        obtain ⟨β, ⟨hβ, h₀, h₁⟩, hz⟩ := (key h γ α j z).1 hz
        rw [← hγ β (hβ ▸ Fin.succ_ne_zero j) h₀ h₁]
        exact h.avoids β z hz (α.toOrderHom i)
      avoids_outer := fun j z hz i => by
        obtain ⟨β, ⟨hβ, h₀, h₁⟩, hz⟩ := (key h γ α j z).1 hz
        rw [← hγ β (hβ ▸ Fin.succ_ne_zero j) h₀ h₁]
        exact h.avoids_outer β z hz (α.toOrderHom i) }
  refine (hS γ α T).trans (Eq.trans (congrArg (simplexMap _) ?_) (hS γ' α' T').symm)
  refine hf hm (C h γ α hγ) (C h' γ' α' hγ') rfl (fun i => ?_) (funext fun j => Set.ext fun z => ?_)
  · exact hI i
  · refine (key h γ α j z).trans (Iff.trans (exists_congr fun β => ?_) (key h' γ' α' j z).symm)
    rw [hG]
    exact and_congr_left fun _ => hs β j

/-- **The value of bordisms with lines between them is a row** whose columns are values of these
bordisms. Members in the same column may be taken together. -/
theorem LiesBetween.isGroupedRow {ι : Type} [DecidableEq ι] (hf : IsConstantOnClusters f M)
    (hm : m ≤ M) {T : BordFamily m a b l} {γ : Fin m → ι} {s : ι → (⦋a⦌ ⟶ ⦋1⦌)}
    (h : LiesBetween T fun β => s (γ β)) {N : BordFamily m 1 b l} (hN : LiesBetween N fun _ => 𝟙 _)
    (hI : ∀ i : Fin 2, T.1.1 i.succ = N.1.1 i.succ) (hG : T.1.2 = N.1.2) :
    IsGroupedRow γ s (cellMap f N) (cellMap f T) where
  group i := by
    have hi (β : Fin m) (h : (keep fun β => γ β = i).hom.toFun β.succ ≠ 0) : γ β = i := by
      by_contra h'
      exact h ((keep_succ _ β).trans (if_neg h'))
    exact hf.cellMap_eq hm h hN hI hG (keep fun β => γ β = i) (keep fun β => γ β = i) (𝟙 _) (s i)
      (s i) (fun β hβ _ _ => (Category.id_comp _).trans (congrArg s (hi β hβ)))
      (fun β _ _ _ => Category.comp_id _) fun β j => and_congr_right fun hβ => by
        rw [hi β (hβ ▸ Fin.succ_ne_zero j), Category.id_comp, Category.comp_id]
  column α := by
    have hα {β : ⦋1⦌ ⟶ ⦋1⦌} : β.toOrderHom 0 = 0 ∧ β.toOrderHom (Fin.last _) = 1 ↔ β = 𝟙 _ := by
      refine ⟨fun h => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => ?_)), ?_⟩
      · change Fin 2 at x
        fin_cases x
        exacts [h.1, h.2]
      · rintro rfl
        exact ⟨rfl, rfl⟩
    refine hf.cellMap_eq hm h hN hI hG (𝟙 _) (between (fun β => s (γ β)) α) α (𝟙 _) (𝟙 _)
      (fun β _ h₀ h₁ => hα.1 ⟨h₀, h₁⟩) (fun β _ _ _ => Category.comp_id _) fun β j => ?_
    rw [hα, hα, Category.comp_id, between_succ, and_iff_left rfl]
    by_cases h' : α ≫ s (γ β) = 𝟙 _
    · rw [if_pos h', and_iff_left h']
      rfl
    · rw [if_neg h']
      exact ⟨fun e => (h' e.2).elim, fun e => (Fin.succ_ne_zero j e.symm).elim⟩

end AdditionalLemmas.CircleCore

end
