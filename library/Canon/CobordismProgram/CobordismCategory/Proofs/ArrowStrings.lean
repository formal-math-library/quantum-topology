import Canon.CobordismProgram.CobordismCategory.Proofs.StringData
import Canon.Lemmas.ComparisonTheorems.CobordismCategory.ArrowSpace
import Canon.Lemmas.ComparisonTheorems.CobordismCategory.FreeIdentities

/-!
# Continuous families of strings of the cobordism category

A family of strings of composable morphisms of the cobordism category is continuous when the parts
of its unions between any two of its times are continuous families of morphisms.  The identities are
the morphisms between equal times, so they are an open and closed set, and no composite of other
morphisms is an identity.

## Main results

* `ComparisonTheorems.CobordismCategory.hasFreeIdentities`
* `ComparisonTheorems.CobordismCategory.exists_continuous_strings`
-/

open CategoryTheory Set ComparisonTheorems.StringFamilies
open scoped Topology

noncomputable section

namespace ComparisonTheorems.CobordismCategory

variable {d p : ℕ} {B T : Type} [TopologicalSpace B] [TopologicalSpace T]
  {θ : C(B, TopCat.infiniteGrassmannian d)}

/-- The identities are the morphisms between equal times. -/
theorem isIdentity_iff {f : Arrow (Obj θ)} :
    TopologicalCategory.IsIdentity f ↔ f.left.time = f.right.time := by
  constructor
  · rintro ⟨x, rfl⟩
    rfl
  · obtain ⟨x, y, f⟩ := f
    change Hom x y at f
    intro h
    cases f with
    | id => exact ⟨x, rfl⟩
    | cobordism f => exact absurd h f.time_lt.ne

/-- **The identities of the cobordism category are free**: they are an open and closed set, and no
composite of other morphisms is an identity. -/
theorem hasFreeIdentities (θ : C(B, TopCat.infiniteGrassmannian d)) :
    TopologicalCategory.HasFreeIdentities (arrowTopology θ) where
  isClopen := by
    let _ : TopologicalSpace (Arrow (Obj θ)) := arrowTopology θ
    simp only [isIdentity_iff]
    exact ⟨isClosed_eq continuous_time_left continuous_time_right, isOpen_identities⟩
  of_comp f g h := isIdentity_iff.2 (le_antisymm (Hom.time_le f)
    ((Hom.time_le g).trans (isIdentity_iff.1 h).ge))

/-- **Strings from their parts.** A family of times and graphs whose parts are continuous families
of morphisms is a continuous family of strings. -/
theorem exists_continuous_strings {x : T → StringGraph B p}
    (hG : ∀ s, GMTW.restrict (x s).2 ((x s).1 0) ((x s).1 (Fin.last p)) = (x s).2)
    (h : ∀ i j, i ≤ j → ∃ A : T → Arrow (Obj θ), (∀ s, (A s).left.time = (x s).1 i ∧
      (A s).right.time = (x s).1 j ∧
        Hom.graph (A s).hom = GMTW.restrict (x s).2 ((x s).1 i) ((x s).1 j)) ∧
          Continuous[_, arrowTopology θ] A) :
    ∃ σ : C(T, TopologicalCategory.Strings (arrowTopology θ) p), ∀ s, stringData (σ s) = x s := by
  choose A hA hAc using h
  let o : Fin (p + 1) → T → Obj θ := fun i s ↦ (A i i le_rfl s).left
  have hcut : ∀ (G : Set ((ℕ →₀ ℝ) × B)) (a b c : ℝ), a ≤ c → c ≤ b →
      GMTW.restrict G a b ∩ {q | q.1 0 = c} = GMTW.restrict G c c := fun G a b c h h' ↦ by
    rw [← GMTW.restrict_restrict _ h h', GMTW.restrict.eq_def (GMTW.restrict _ _ _), Icc_self]
    rfl
  have hle : ∀ i j (hij : i ≤ j) s, (x s).1 i ≤ (x s).1 j := fun i j hij s ↦ by
    rw [← (hA i j hij s).1, ← (hA i j hij s).2.1]
    exact Hom.time_le (A i j hij s).hom
  have hl : ∀ i j (hij : i ≤ j) s, (A i j hij s).left.graph =
      GMTW.restrict (x s).2 ((x s).1 i) ((x s).1 i) := fun i j hij s ↦ by
    rw [← Hom.graph_source (A i j hij s).hom, (hA i j hij s).2.2, (hA i j hij s).1,
      hcut _ _ _ _ le_rfl (hle i j hij s)]
  have hr : ∀ i j (hij : i ≤ j) s, (A i j hij s).right.graph =
      GMTW.restrict (x s).2 ((x s).1 j) ((x s).1 j) := fun i j hij s ↦ by
    rw [← Hom.graph_target (A i j hij s).hom, (hA i j hij s).2.2, (hA i j hij s).2.1,
      hcut _ _ _ _ (hle i j hij s) le_rfl]
  have key : ∀ s, ∃ σ : ComposableArrows (Obj θ) p, stringData σ = x s := fun s ↦ by
    have ht : ∀ i, (o i s).time = (x s).1 i := fun i ↦ (hA i i le_rfl s).1
    obtain ⟨σ, hσ⟩ := exists_stringData_eq (fun i ↦ o i s) (G := (x s).2) (by
      rw [ht, ht, hG]) fun i j hij ↦ by
        have h₁ : (A i j hij s).left = o i s := Obj.ext
          ((hA i j hij s).1.trans (ht i).symm) ((hl i j hij s).trans (hl i i le_rfl s).symm)
        have h₂ : (A i j hij s).right = o j s := Obj.ext
          ((hA i j hij s).2.1.trans (ht j).symm) ((hr i j hij s).trans (hl j j le_rfl s).symm)
        rw [← h₁, ← h₂, (hA i j hij s).1, (hA i j hij s).2.1]
        exact ⟨_, (hA i j hij s).2.2⟩
    exact ⟨σ, hσ.trans (Prod.ext (funext ht) rfl)⟩
  choose σ hσ using key
  refine ⟨⟨σ, continuous_iInf_rng.2 fun i ↦ continuous_iInf_rng.2 fun j ↦ continuous_iInf_rng.2
    fun hij ↦ continuous_induced_rng.2 ?_⟩, hσ⟩
  convert hAc i j hij
  refine funext fun s ↦ arrow_ext ?_ ?_ ?_
  · exact (congrFun (congrArg Prod.fst (hσ s)) i).trans (hA i j hij s).1.symm
  · exact (congrFun (congrArg Prod.fst (hσ s)) j).trans (hA i j hij s).2.1.symm
  · refine (graph_map_eq_restrict (σ s) (homOfLE hij)).trans ?_
    rw [hσ, (hA i j hij s).2.2]

end ComparisonTheorems.CobordismCategory
