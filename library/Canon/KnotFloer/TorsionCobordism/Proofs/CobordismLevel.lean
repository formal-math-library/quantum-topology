/-
A property of labelled grid diagrams along a connected movie of plane diagrams.
-/
import Canon.KnotFloer.Tau.Proofs.LevelFamily
import Canon.KnotFloer.Tau.Proofs.LevelSteps
import Canon.Lemmas.Grid.Concordance.MovieIncrements

/-!
# Labelled grid diagrams along a connected movie

Let a property of a labelled grid diagram with a marked column on each component, clusters of the
labels and two numbers be carried by births, deaths and the three kinds of saddles between
labelled braids, a death raising the first number and a saddle that splits a component or joins
two components of one cluster the second.  If it holds with both numbers `0` at the bottom of a
connected movie, it holds at the top with the first number at most the number of deaths and the
second larger by twice the genus.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `KnotFloer.CobordismLevel`: the property for every presentation of the link of a level.

## Main results

* `KnotFloer.exists_of_cobordismMovie`: the property along a connected movie.
-/

open scoped Manifold
open Function

namespace KnotFloer

/-- Every presentation of the link of a level, labelled by the numbers of its components, has
the property `Q` for the clusters `cl` and the numbers `d` and `k`. -/
def CobordismLevel
    (Q : ∀ ⦃n l : ℕ⦄, Grid.Diagram n → (Fin n → Fin (l + 1)) → (Fin (l + 1) → Fin n) →
      (Fin (l + 1) → ℕ) → ℕ → ℕ → Prop) :
    (X : Diagram.PlaneLevel) → (Fin X.1 → ℕ) → ℕ → ℕ → Prop
  | ⟨0, _⟩ => fun _ _ _ => False
  | ⟨l + 1, D⟩ => fun cl d k =>
    ∀ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (l + 1),
      D.IsDiagramOf L → ∀ (n : ℕ) (G : Grid.Diagram n) (start : Fin (l + 1) → Fin n),
        G.PresentsAt start L.toSphere → ∀ e : G.Component ≃ Fin (l + 1),
          (∀ t, e (G.comp (start t)) = t) → Q G (fun c => e (G.comp c)) start cl d k

variable {Q : ∀ ⦃n l : ℕ⦄, Grid.Diagram n → (Fin n → Fin (l + 1)) → (Fin (l + 1) → Fin n) →
  (Fin (l + 1) → ℕ) → ℕ → ℕ → Prop}

/-- **A property along a connected movie.**  Only a death raises the first number, and only
saddles that split a component or join two components of one cluster the second. -/
theorem exists_of_cobordismMovie (M : Diagram.PlaneMovie) (hM : M.IsConnected)
    {D₀ D₁ : Diagram.PlaneDiagram 1} (h0 : M.level 0 = ⟨1, D₀⟩)
    (hN : M.level (Fin.last M.length) = ⟨1, D₁⟩)
    {k₀ k₁ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hD₀ : D₀.IsDiagramOf k₀) (hD₁ : D₁.IsDiagramOf k₁)
    (base : ∀ (n : ℕ) (G : Grid.Diagram n) (start : Fin 1 → Fin n),
      G.PresentsAt start k₀.toSphere → ∀ e : G.Component ≃ Fin 1,
        Q G (fun c => e (G.comp c)) start (fun _ => 0) 0 0)
    (birth : ∀ {n n' l : ℕ} {G : Grid.Diagram n} {G' : Grid.Diagram n'}
      {lab : Fin n → Fin (l + 1)} {lab' : Fin n' → Fin (l + 2)} {j₀ : Fin (l + 2)},
      G.IsBraidBirth lab G' lab' j₀ →
      ∀ e : G.Component ≃ Fin (l + 1), (∀ c, e (G.comp c) = lab c) →
      ∀ e' : G'.Component ≃ Fin (l + 2), (∀ c, e' (G'.comp c) = lab' c) →
      ∀ {m : Fin (l + 1) → Fin n}, (∀ t, lab (m t) = t) →
      ∀ {m' : Fin (l + 2) → Fin n'}, (∀ t, lab' (m' t) = t) →
      ∀ (cl : Fin (l + 1) → ℕ) (c : ℕ) (d k : ℕ), (∀ i, cl i ≠ c) → Q G lab m cl d k →
        Q G' lab' m' (Fin.insertNth (α := fun _ => ℕ) j₀ c cl) d k)
    (death : ∀ {n n' l : ℕ} {G : Grid.Diagram n} {G' : Grid.Diagram n'}
      {lab : Fin n → Fin (l + 1)} {lab' : Fin n' → Fin (l + 2)} {j₀ : Fin (l + 2)},
      G.IsBraidBirth lab G' lab' j₀ →
      ∀ e : G.Component ≃ Fin (l + 1), (∀ c, e (G.comp c) = lab c) →
      ∀ e' : G'.Component ≃ Fin (l + 2), (∀ c, e' (G'.comp c) = lab' c) →
      ∀ {m : Fin (l + 1) → Fin n}, (∀ t, lab (m t) = t) →
      ∀ {m' : Fin (l + 2) → Fin n'}, (∀ t, lab' (m' t) = t) →
      ∀ (cl : Fin (l + 2) → ℕ) (i : Fin (l + 1)) (d k : ℕ), cl (j₀.succAbove i) = cl j₀ →
        Q G' lab' m' cl d k → Q G lab m (cl ∘ j₀.succAbove) (d + 1) k)
    (mergeClusters : ∀ {n n' l : ℕ} {G : Grid.Diagram n} {G' : Grid.Diagram n'}
      {lab : Fin n → Fin (l + 2)} {lab' : Fin n' → Fin (l + 1)} {π : Fin (l + 2) → Fin (l + 1)},
      G.IsBraidSaddle lab G' lab' π → Surjective π →
      ∀ e : G.Component ≃ Fin (l + 2), (∀ c, e (G.comp c) = lab c) →
      ∀ e' : G'.Component ≃ Fin (l + 1), (∀ c, e' (G'.comp c) = lab' c) →
      ∀ {m : Fin (l + 2) → Fin n}, (∀ t, lab (m t) = t) →
      ∀ {m' : Fin (l + 1) → Fin n'}, (∀ t, lab' (m' t) = t) →
      ∀ (cl : Fin (l + 2) → ℕ) (cl' : Fin (l + 1) → ℕ) (p q : Fin (l + 2)) (d k : ℕ), p ≠ q →
      π p = π q → cl p ≠ cl q → (∀ t, cl' (π t) = if cl t = cl q then cl p else cl t) →
      Q G lab m cl d k → Q G' lab' m' cl' d k)
    (mergeWithin : ∀ {n n' l : ℕ} {G : Grid.Diagram n} {G' : Grid.Diagram n'}
      {lab : Fin n → Fin (l + 2)} {lab' : Fin n' → Fin (l + 1)} {π : Fin (l + 2) → Fin (l + 1)},
      G.IsBraidSaddle lab G' lab' π → Surjective π →
      ∀ e : G.Component ≃ Fin (l + 2), (∀ c, e (G.comp c) = lab c) →
      ∀ e' : G'.Component ≃ Fin (l + 1), (∀ c, e' (G'.comp c) = lab' c) →
      ∀ {m : Fin (l + 2) → Fin n}, (∀ t, lab (m t) = t) →
      ∀ {m' : Fin (l + 1) → Fin n'}, (∀ t, lab' (m' t) = t) →
      ∀ (cl' : Fin (l + 1) → ℕ) (d k : ℕ), Q G lab m (cl' ∘ π) d k →
        Q G' lab' m' cl' d (k + 1))
    (split : ∀ {n n' l : ℕ} {G : Grid.Diagram n} {G' : Grid.Diagram n'}
      {lab : Fin n → Fin (l + 2)} {lab' : Fin n' → Fin (l + 1)} {π : Fin (l + 2) → Fin (l + 1)},
      G.IsBraidSaddle lab G' lab' π → Surjective π →
      ∀ e : G.Component ≃ Fin (l + 2), (∀ c, e (G.comp c) = lab c) →
      ∀ e' : G'.Component ≃ Fin (l + 1), (∀ c, e' (G'.comp c) = lab' c) →
      ∀ {m : Fin (l + 2) → Fin n}, (∀ t, lab (m t) = t) →
      ∀ {m' : Fin (l + 1) → Fin n'}, (∀ t, lab' (m' t) = t) →
      ∀ (cl : Fin (l + 1) → ℕ) (d k : ℕ), Q G' lab' m' cl d k →
        Q G lab m (cl ∘ π) d (k + 1)) :
    ∃ (d k : ℕ), d ≤ Nat.card {i // ∃ a, ∀ b, ¬ (M.step i).Rel a b} ∧
      (k : ℤ) = d - M.euler ∧ ∃ cl : Fin 1 → ℕ, ∀ (n : ℕ) (G : Grid.Diagram n)
        (start : Fin 1 → Fin n), G.PresentsAt start k₁.toSphere → ∀ e : G.Component ≃ Fin 1,
          Q G (fun c => e (G.comp c)) start cl d k := by
  let P : (X : Diagram.PlaneLevel) → (Fin X.1 → ℕ) → ℤ → ℕ → Prop := fun X cl L d =>
    ∃ k : ℕ, (k : ℤ) - d = 2 * L - ((Grid.numClusters cl : ℤ) - 1) - ((X.1 : ℤ) - 1) ∧
      CobordismLevel Q X cl d k
  have hstart : P ⟨1, D₀⟩ (fun _ => 0) 0 0 :=
    ⟨0, by simp [Grid.numClusters], fun L hL n G start hG e _ =>
      base n G start (hG.of_isotopic (Knot.Link.isotopic_toSphere_iff.2 (hL.isotopic hD₀))) e⟩
  suffices h : ∃ (cl : Fin 1 → ℕ) (L : ℤ) (d : ℕ), 2 * L = 2 * 0 - M.euler ∧
      d ≤ Nat.card {i // ∃ a, ∀ b, ¬ (M.step i).Rel a b} ∧ P ⟨1, D₁⟩ cl L d by
    obtain ⟨cl, L, d, hL, hd, k, hk, h⟩ := h
    have hn : Grid.numClusters cl = 1 := by simp [Grid.numClusters]
    refine ⟨d, k, hd, ?_, cl, fun n G start hG e => h k₁ hD₁ n G start hG e fun t =>
      Subsingleton.elim (α := Fin 1) _ _⟩
    simp only [hn] at hk
    omega
  refine M.cluster_induction_deaths hM P ?_ ?_ ?_ ?_ ?_ ?_ h0 hN hstart
  · rintro (_ | l) D D' h cl L d ⟨k, hk, hP⟩
    · exact hP.elim
    · exact ⟨k, hk, fun L hL => hP L ((h.isDiagramOf_iff L).2 hL)⟩
  · rintro (_ | l) D D' j₀ x r h cl L c hc d ⟨k, hk, hP⟩
    · exact hP.elim
    refine ⟨k, ?_, ?_⟩
    · rw [Grid.numClusters_insertNth j₀ hc]
      push_cast at hk ⊢
      omega
    intro L' hL' n' G' start' hG' e' he'
    obtain ⟨L, hL⟩ := D.exists_isDiagramOf
    obtain ⟨n, G, start, hG⟩ := Grid.Diagram.exists_presentsAt_of_smooth l.succ_pos L.toSphere
    obtain ⟨e, he⟩ := hG.exists_labelling
    exact birth (Grid.Diagram.isBraidBirth_of_isBirthIn h hL hL' hG hG'
      (fun c => by rw [G.comp_next]) he (fun c => by rw [G'.comp_next]) he') e (fun _ => rfl) e'
      (fun _ => rfl) he he' cl c d k hc (hP L hL n G start hG e he)
  · rintro (_ | l) D D' j₀ x r h cl L i hi d ⟨k, hk, hP⟩
    · exact i.elim0
    refine ⟨k, ?_, ?_⟩
    · rw [Grid.numClusters_comp_succAbove j₀ ⟨i, hi⟩]
      push_cast at hk ⊢
      omega
    intro L hL n G start hG e he
    obtain ⟨L', hL'⟩ := D'.exists_isDiagramOf
    obtain ⟨n', G', start', hG'⟩ :=
      Grid.Diagram.exists_presentsAt_of_smooth (l + 1).succ_pos L'.toSphere
    obtain ⟨e', he'⟩ := hG'.exists_labelling
    exact death (Grid.Diagram.isBraidBirth_of_isBirthIn h hL hL' hG hG'
      (fun c => by rw [G.comp_next]) he (fun c => by rw [G'.comp_next]) he') e (fun _ => rfl) e'
      (fun _ => rfl) he he' cl i d k hi (hP L' hL' n' G' start' hG' e' he')
  · rintro (_ | l) D D' x r h π hiff cl cl' L p q hpq hpi hne hcl d ⟨k, hk, hP⟩
    · exact (π p).elim0
    have hπ : Surjective π := fun j =>
      (h.elim (fun h => h.exists_sharesBranchOff_right j) fun h =>
        (h.exists_sharesBranchOff_left j).imp fun _ hij => hij.symm).imp fun i hij =>
          (hiff i j).1 hij
    refine ⟨k, ?_, ?_⟩
    · have hn := Grid.numClusters_merge hπ hne hcl
      push_cast at hk ⊢
      omega
    intro L' hL' n' G' start' hG' e' he'
    obtain ⟨L, hL⟩ := D.exists_isDiagramOf
    obtain ⟨n, G, start, hG⟩ :=
      Grid.Diagram.exists_presentsAt_of_smooth (l + 1).succ_pos L.toSphere
    obtain ⟨e, he⟩ := hG.exists_labelling
    exact mergeClusters (Grid.Diagram.isBraidSaddle_of_isSaddleIn h hL hL' hG hG'
      (fun c => by rw [G.comp_next]) he (fun c => by rw [G'.comp_next]) he'
      fun i j hij => (hiff i j).1 hij) hπ e (fun _ => rfl) e' (fun _ => rfl) he he' cl cl' p q d k
      hpq hpi hne hcl (hP L hL n G start hG e he)
  · rintro (_ | l) D D' x r h π hiff cl' L d ⟨k, hk, hP⟩
    · exact (π 0).elim0
    have hπ : Surjective π := fun j =>
      (h.elim (fun h => h.exists_sharesBranchOff_right j) fun h =>
        (h.exists_sharesBranchOff_left j).imp fun _ hij => hij.symm).imp fun i hij =>
          (hiff i j).1 hij
    refine ⟨k + 1, ?_, ?_⟩
    · rw [Grid.numClusters_comp_of_surjective cl' hπ] at hk
      push_cast at hk ⊢
      omega
    intro L' hL' n' G' start' hG' e' he'
    obtain ⟨L, hL⟩ := D.exists_isDiagramOf
    obtain ⟨n, G, start, hG⟩ :=
      Grid.Diagram.exists_presentsAt_of_smooth (l + 1).succ_pos L.toSphere
    obtain ⟨e, he⟩ := hG.exists_labelling
    exact mergeWithin (Grid.Diagram.isBraidSaddle_of_isSaddleIn h hL hL' hG hG'
      (fun c => by rw [G.comp_next]) he (fun c => by rw [G'.comp_next]) he'
      fun i j hij => (hiff i j).1 hij) hπ e (fun _ => rfl) e' (fun _ => rfl) he he' cl' d k
      (hP L hL n G start hG e he)
  · rintro (_ | l) D D' x r h π hiff cl L d ⟨k, hk, hP⟩
    · exact hP.elim
    have hπ : Surjective π := fun i =>
      (h.elim (fun h => h.exists_sharesBranchOff_left i) fun h =>
        (h.exists_sharesBranchOff_right i).imp fun _ hij => hij.symm).imp fun j hij =>
          (hiff i j).1 hij
    refine ⟨k + 1, ?_, ?_⟩
    · rw [Grid.numClusters_comp_of_surjective cl hπ]
      push_cast at hk ⊢
      omega
    intro L' hL' n' G' start' hG' e' he'
    obtain ⟨L, hL⟩ := D.exists_isDiagramOf
    obtain ⟨n, G, start, hG⟩ := Grid.Diagram.exists_presentsAt_of_smooth l.succ_pos L.toSphere
    obtain ⟨e, he⟩ := hG.exists_labelling
    exact split (Grid.Diagram.isBraidSaddle_of_isSaddleIn h.symm hL' hL hG' hG
      (fun c => by rw [G'.comp_next]) he' (fun c => by rw [G.comp_next]) he
      fun i j hij => (hiff j i).1 hij.symm) hπ e' (fun _ => rfl) e (fun _ => rfl) he' he cl d k
      (hP L hL n G start hG e he)

end KnotFloer
