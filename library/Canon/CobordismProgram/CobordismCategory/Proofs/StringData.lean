import Canon.CobordismProgram.CobordismCategory.ArrowNerve
import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.NerveStrings
import Canon.Lemmas.ComparisonTheorems.CobordismCategory.Graphs

/-!
# Strings of the cobordism category as unions

A string of composable morphisms of the cobordism category is determined by the times of its objects
and by the union of its morphisms.

## Main definitions

* `ComparisonTheorems.CobordismCategory.stringData σ`: the times and the union of a string.

## Main results

* `ComparisonTheorems.CobordismCategory.stringData_injective`
* `ComparisonTheorems.CobordismCategory.stringData_whiskerLeft`: faces and degeneracies.
* `ComparisonTheorems.CobordismCategory.exists_stringData_eq`: strings with a given union.
-/

open CategoryTheory Set ComparisonTheorems.StringFamilies

noncomputable section

namespace ComparisonTheorems.CobordismCategory

variable {d p q : ℕ} {B : Type} [TopologicalSpace B] {θ : C(B, TopCat.infiniteGrassmannian d)}

/-- The times of the objects of a string and the union of its morphisms. -/
def stringData (σ : ComposableArrows (Obj θ) p) : StringGraph B p :=
  (fun i ↦ (σ.obj i).time, Hom.graph (σ.map (homOfLE (Fin.zero_le (Fin.last p)))))

/-- The composites of neighbours are the parts of the union between their times. -/
theorem graph_map_eq_restrict (σ : ComposableArrows (Obj θ) p) {i j : Fin (p + 1)} (h : i ⟶ j) :
    Hom.graph (σ.map h) =
      GMTW.restrict (stringData σ).2 ((stringData σ).1 i) ((stringData σ).1 j) := by
  have h₁ := Hom.restrict_comp_right (σ.map (homOfLE (Fin.zero_le i))) (σ.map h)
  have h₂ := Hom.restrict_comp_left (σ.map (homOfLE (Fin.zero_le i)) ≫ σ.map h)
    (σ.map (homOfLE (Fin.le_last j)))
  rw [← h₁, ← h₂, ← σ.map_comp, ← σ.map_comp]
  refine subset_antisymm (fun q hq ↦ ⟨hq.1.1, hq.2⟩) fun q hq ↦ ⟨⟨hq.1, ?_⟩, hq.2⟩
  exact ⟨(Hom.time_le (σ.map (homOfLE (Fin.zero_le i)))).trans hq.2.1, hq.2.2⟩

/-- **Strings are determined by their times and their unions.** -/
theorem stringData_injective :
    Function.Injective (stringData : ComposableArrows (Obj θ) p → StringGraph B p) := by
  intro σ τ h
  have hg : ∀ {i j : Fin (p + 1)} (f : i ⟶ j), Hom.graph (σ.map f) = Hom.graph (τ.map f) :=
    fun f ↦ by rw [graph_map_eq_restrict, graph_map_eq_restrict, h]
  have ho : ∀ i, σ.obj i = τ.obj i := fun i ↦ by
    have h' := hg (𝟙 i)
    rw [σ.map_id, τ.map_id] at h'
    exact Obj.ext (congrFun (congrArg Prod.fst h) i) h'
  exact CategoryTheory.Functor.hext ho fun i j f ↦ Hom.heq_of_graph (ho i) (ho j) (hg f)

/-- The times and the union of a face or of a degenerate string. -/
theorem stringData_whiskerLeft (σ : ComposableArrows (Obj θ) p) (f : Fin (q + 1) →o Fin (p + 1)) :
    stringData (σ.whiskerLeft f.monotone.functor) = (stringData σ).along f :=
  Prod.ext rfl (graph_map_eq_restrict σ _)

/-- A graph whose parts between the times of given objects are morphisms is the union of a
string. -/
theorem exists_stringData_eq (x : Fin (p + 1) → Obj θ) {G : Set ((ℕ →₀ ℝ) × B)}
    (hG : GMTW.restrict G (x 0).time (x (Fin.last p)).time = G)
    (h : ∀ i j, i ≤ j → ∃ f : x i ⟶ x j, Hom.graph f = GMTW.restrict G (x i).time (x j).time) :
    ∃ σ : ComposableArrows (Obj θ) p, stringData σ = (fun i ↦ (x i).time, G) := by
  choose f hf using h
  have hid : ∀ i, f i i le_rfl = 𝟙 (x i) := fun i ↦ by
    generalize f i i le_rfl = g
    change Hom (x i) (x i) at g
    cases g with
    | id => rfl
    | cobordism g => exact absurd g.time_lt (lt_irrefl _)
  let σ : ComposableArrows (Obj θ) p :=
    { obj := x
      map := fun {i j} g ↦ f i j (leOfHom g)
      map_id := hid
      map_comp := fun {i j k} g g' ↦ Hom.ext_graph <| by
        have hij := Hom.time_le (f i j (leOfHom g))
        have hjk := Hom.time_le (f j k (leOfHom g'))
        rw [Hom.graph_comp, hf, hf, hf]
        exact (congrArg (fun I ↦ G ∩ {q | GMTW.time q.1 ∈ I})
          (Icc_union_Icc_eq_Icc hij hjk).symm).trans (inter_union_distrib_left _ _ _) }
  exact ⟨σ, Prod.ext rfl ((hf _ _ _).trans hG)⟩

end ComparisonTheorems.CobordismCategory
