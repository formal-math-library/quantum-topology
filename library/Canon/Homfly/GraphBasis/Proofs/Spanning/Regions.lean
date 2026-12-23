/-
Figures replaced in several columns at once.
-/
import Canon.Homfly.GraphBasis.Proofs.Spanning.Drawable

/-!
# Figures replaced in several columns

A replacement in one column, valid whatever the rest of the figure outside of it, extends to
finitely many disjoint columns: the value lies in the closure of the values of all choices, for
any closure operator, such as the span.

## Main definitions

* `SkeinStructure.GraphBasis.InColumn`: figures of the column.
* `SkeinStructure.GraphBasis.Avoids`: figures outside an embedded column.

## Main results

* `SkeinStructure.GraphBasis.mem_closure_regions`.
-/

open CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning RibbonGraphB Set

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

variable {C : Type u} [Category.{v} C]

/-- The ribbons are in the slab of the column and the coupons in the column. -/
def InColumn (Γ : Figure C) : Prop :=
  (∀ z ∈ Γ.1, z.1 ∈ columnSlab) ∧ ∀ w ∈ Γ.2, ∀ q, w.1 q ∈ column

/-- The figure is outside the image of the column. -/
def Avoids (rest : Figure C) (K : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) : Prop :=
  (∀ z ∈ rest.1, z.1 ∉ K '' columnSlab) ∧ ∀ w ∈ rest.2, ∀ q, w.1 q ∉ K '' column

variable [MonoidalCategory C] [RightRigidCategory C]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- Two figures outside an embedded column. -/
theorem Avoids.sup {F G : Figure C} {K : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hF : Avoids F K)
    (hG : Avoids G K) : Avoids (F ⊔ G) K :=
  ⟨fun z hz => hz.elim (hF.1 z) (hG.1 z), fun w hw => hw.elim (hF.2 w) (hG.2 w)⟩

variable {S₀ S : DecoratedSurface C} {M : DecoratedCobordism S₀ S} {N : Type*}

/-- **Replacement in finitely many disjoint columns.** -/
theorem mem_closure_regions (v : Figure C → N) (cl : ClosureOperator (Set N)) {ι : Type*}
    [Fintype ι] (K : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (hdisj : Pairwise fun i j => Disjoint (K i '' column) (K j '' column)) (Γ : ι → Figure C)
    (P : ι → Set (Figure C)) (hΓ : ∀ i, InColumn (Γ i)) (hP : ∀ i, ∀ Δ ∈ P i, InColumn Δ)
    (hstep : ∀ i rest, Avoids rest (K i) → IsShown M (rest ⊔ (Γ i).map (K i)) →
      v (rest ⊔ (Γ i).map (K i)) ∈ cl
        {x | ∃ Δ ∈ P i, IsShown M (rest ⊔ Δ.map (K i)) ∧ x = v (rest ⊔ Δ.map (K i))})
    {base : Figure C} (hbase : ∀ i, Avoids base (K i))
    (hsh : IsShown M (base ⊔ ⨆ i, (Γ i).map (K i))) :
    v (base ⊔ ⨆ i, (Γ i).map (K i)) ∈ cl
      {x | ∃ Δ : ι → Figure C, (∀ i, Δ i ∈ P i) ∧ IsShown M (base ⊔ ⨆ i, (Δ i).map (K i)) ∧
        x = v (base ⊔ ⨆ i, (Δ i).map (K i))} := by
  classical
  suffices H : ∀ (s : Finset ι) (f : ι → Figure C), (∀ i ∈ s, f i = Γ i) →
      (∀ i ∉ s, f i ∈ P i) → IsShown M (base ⊔ ⨆ i, (f i).map (K i)) →
      v (base ⊔ ⨆ i, (f i).map (K i)) ∈ cl
        {x | ∃ Δ : ι → Figure C, (∀ i, Δ i ∈ P i) ∧ IsShown M (base ⊔ ⨆ i, (Δ i).map (K i)) ∧
          x = v (base ⊔ ⨆ i, (Δ i).map (K i))} from
    H Finset.univ Γ (fun _ _ => rfl) (fun i h => absurd (Finset.mem_univ i) h) hsh
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun f _ h hs => cl.le_closure _ ⟨f, fun i => h i (by simp), hs, rfl⟩
  | @insert i s his ih =>
    intro f hf hf' hs
    have hsplit : ∀ Δ, (base ⊔ ⨆ j, (Function.update f i Δ j).map (K j)) =
        (base ⊔ ⨆ j ∈ ({i}ᶜ : Set ι), (f j).map (K j)) ⊔ Δ.map (K i) := fun Δ => by
      rw [iSup_split_single (fun j => (Function.update f i Δ j).map (K j)) i, sup_assoc,
        Function.update_self, sup_comm (Δ.map (K i))]
      congr 2
      exact biSup_congr fun j hj => by rw [Function.update_of_ne hj]
    have hin : ∀ j, InColumn (f j) := fun j => if h : j ∈ insert i s then hf j h ▸ hΓ j
      else hP j _ (hf' j h)
    set rest := base ⊔ ⨆ j ∈ ({i}ᶜ : Set ι), (f j).map (K j) with hrest
    have hav : Avoids rest (K i) := by
      refine (hbase i).sup ⟨fun z hz h => ?_, fun w hw q h => ?_⟩
      · simp only [Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion] at hz
        obtain ⟨j, hj, w, hw, rfl⟩ := hz
        exact disjoint_left.1 (hdisj hj) (mem_image_of_mem _
          (columnSlab_subset_column ((hin j).1 w hw))) (image_mono columnSlab_subset_column h)
      · simp only [Prod.snd_iSup, iSup_eq_iUnion, mem_iUnion] at hw
        obtain ⟨j, hj, w, hw', rfl⟩ := hw
        exact disjoint_left.1 (hdisj hj) (mem_image_of_mem _ ((hin j).2 w hw' q)) h
    have hfi := hsplit (f i)
    rw [Function.update_eq_self, hf i (Finset.mem_insert_self ..)] at hfi
    rw [hfi] at hs ⊢
    refine cl.closure_min ?_ (cl.isClosed_closure _) (hstep i rest hav hs)
    rintro _ ⟨Δ, hΔ, hsh', rfl⟩
    rw [← hsplit Δ] at hsh' ⊢
    refine ih _ (fun j hj => ?_) (fun j hj => ?_) hsh'
    · rw [Function.update_of_ne (ne_of_mem_of_not_mem hj his)]
      exact hf j (Finset.mem_insert_of_mem hj)
    · rcases eq_or_ne j i with rfl | hji
      · rwa [Function.update_self]
      · rw [Function.update_of_ne hji]
        exact hf' j (by simp [hji, hj])

end SkeinStructure.GraphBasis

end
