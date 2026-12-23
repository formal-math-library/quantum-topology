/-
The grid invariant τ is an invariant of concordance.
-/
import Canon.KnotFloer.Tau.Proofs.LevelFamily
import Canon.KnotFloer.Tau.Proofs.LevelSteps
import Canon.Lemmas.Diagram.LinkOfCode
import Canon.Lemmas.Grid.Concordance.BraidBirth
import Canon.Lemmas.Grid.Concordance.BraidSaddle
import Canon.Lemmas.Grid.Concordance.MovieIncrements
import Canon.Lemmas.Knot.Concordance.Movie

/-!
# The invariant `τ` of concordant knots

A concordance gives a connected movie of plane diagrams of Euler characteristic zero.  Along it
families of the levels are carried by the steps, the level changing by half the negative
of the Euler characteristic in the end; so concordant knots have classes in the same levels.

## Main results

* `Grid.exists_levelFamily_of_planeMovie`: families of any kind along a connected movie.
* `Grid.hasHatCycle_of_planeMovie`: classes along a connected movie between knot diagrams.
* `Grid.hasHatCycle_of_concordant`: classes in the same levels.
* `Grid.eq_of_isHatTau_of_concordant`: the same invariant `τ`.
-/

open scoped Manifold

namespace Grid

variable {N : ℕ} {x : EuclideanSpace ℝ (Fin 2)} {r : ℝ}

/-- Families of the two levels of a saddle, for any presentations: the setting of a saddle between
labelled braids. -/
private theorem exists_isBraidSaddle {D : _root_.Diagram.PlaneDiagram (N + 1)}
    {D' : _root_.Diagram.PlaneDiagram N} (h : D.IsSaddleIn D' x r ∨ D'.IsSaddleIn D x r)
    {π : Fin (N + 1) → Fin N} (hπ : ∀ i j, D.SharesBranchOff D' x r i j ↔ π i = j)
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (N + 1)}
    {L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) N}
    (hL : D.IsDiagramOf L) (hL' : D'.IsDiagramOf L')
    {n n' : ℕ} {G : Diagram n} {G' : Diagram n'} {start : Fin (N + 1) → Fin n}
    {start' : Fin N → Fin n'} (hG : G.PresentsAt start L.toSphere)
    (hG' : G'.PresentsAt start' L'.toSphere) :
    ∃ (e : G.Component ≃ Fin (N + 1)) (e' : G'.Component ≃ Fin N),
      (∀ t, e (G.comp (start t)) = t) ∧ (∀ t, e' (G'.comp (start' t)) = t) ∧
        Diagram.IsBraidSaddle G (fun c => e (G.comp c)) G' (fun c => e' (G'.comp c)) π := by
  obtain ⟨e, he⟩ := hG.exists_labelling
  obtain ⟨e', he'⟩ := hG'.exists_labelling
  exact ⟨e, e', he, he', Diagram.isBraidSaddle_of_isSaddleIn h hL hL' hG hG'
    (fun c => congrArg e (G.comp_next c)) he (fun c => congrArg e' (G'.comp_next c)) he'
    fun i j => (hπ i j).1⟩

/-- The setting of a birth between labelled braids, for any presentations of the two levels. -/
private theorem exists_isBraidBirth {D : _root_.Diagram.PlaneDiagram N}
    {D' : _root_.Diagram.PlaneDiagram (N + 1)} {j₀ : Fin (N + 1)} (h : D.IsBirthIn D' j₀ x r)
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) N}
    {L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (N + 1)}
    (hL : D.IsDiagramOf L) (hL' : D'.IsDiagramOf L')
    {n n' : ℕ} {G : Diagram n} {G' : Diagram n'} {start : Fin N → Fin n}
    {start' : Fin (N + 1) → Fin n'} (hG : G.PresentsAt start L.toSphere)
    (hG' : G'.PresentsAt start' L'.toSphere) :
    ∃ (e : G.Component ≃ Fin N) (e' : G'.Component ≃ Fin (N + 1)),
      (∀ t, e (G.comp (start t)) = t) ∧ (∀ t, e' (G'.comp (start' t)) = t) ∧
        Diagram.IsBraidBirth G (fun c => e (G.comp c)) G' (fun c => e' (G'.comp c)) j₀ := by
  obtain ⟨e, he⟩ := hG.exists_labelling
  obtain ⟨e', he'⟩ := hG'.exists_labelling
  exact ⟨e, e', he, he', Diagram.isBraidBirth_of_isBirthIn h hL hL' hG hG'
    (fun c => congrArg e (G.comp_next c)) he (fun c => congrArg e' (G'.comp_next c)) he'⟩

variable {P : ∀ {n l : ℕ}, Diagram n → (Fin l → Fin n) → (Fin l → ℕ) → ℤ → Prop}

/-- What is carried along a movie: there are components and the level has families. -/
private def Carried (P : ∀ {n l : ℕ}, Diagram n → (Fin l → Fin n) → (Fin l → ℕ) → ℤ → Prop)
    (X : _root_.Diagram.PlaneLevel) (cl : Fin X.1 → ℕ) (L : ℤ) : Prop :=
  0 < X.1 ∧ LevelFamily P X cl L

/-- At a saddle the relation of the components is the same read from the other level. -/
private theorem shares_iff_symm {D : _root_.Diagram.PlaneDiagram N}
    {D' : _root_.Diagram.PlaneDiagram (N + 1)} {π : Fin (N + 1) → Fin N}
    (hπ : ∀ i j, D.SharesBranchOff D' x r i j ↔ π j = i) (i : Fin (N + 1)) (j : Fin N) :
    D'.SharesBranchOff D x r i j ↔ π i = j :=
  ⟨fun h => (hπ j i).1 h.symm, fun h => ((hπ j i).2 h).symm⟩

/-- A saddle that joins two clusters. -/
private theorem carried_mergeClusters (hP : IsFamilyKind P)
    {D : _root_.Diagram.PlaneDiagram (N + 1)}
    {D' : _root_.Diagram.PlaneDiagram N} (h : D.IsSaddleIn D' x r ∨ D'.IsSaddleIn D x r)
    {π : Fin (N + 1) → Fin N} (hπ : ∀ i j, D.SharesBranchOff D' x r i j ↔ π i = j)
    {cl : Fin (N + 1) → ℕ} {cl' : Fin N → ℕ} {L : ℤ} {p q : Fin (N + 1)} (hπpq : π p = π q)
    (hne : cl p ≠ cl q) (hcl : ∀ t, cl' (π t) = if cl t = cl q then cl p else cl t)
    (hF : Carried P ⟨N + 1, D⟩ cl L) : Carried P ⟨N, D'⟩ cl' (L - 1) := by
  refine ⟨(π p).pos, fun Lk hLk n' G' start' hG' => ?_⟩
  obtain ⟨Lk₀, hLk₀⟩ := D.exists_isDiagramOf
  obtain ⟨n, G, start, hG⟩ := Diagram.exists_presentsAt_of_smooth N.succ_pos Lk₀.toSphere
  obtain ⟨e, e', he, he', hB⟩ := exists_isBraidSaddle h hπ hLk₀ hLk hG hG'
  exact Diagram.IsBraidSaddle.merge_clusters hB hP e (fun _ => rfl) e' (fun _ => rfl) he he' hπpq
    hne hcl
    (hF.2 Lk₀ hLk₀ n G start hG)

/-- A saddle that joins two components of one cluster. -/
private theorem carried_mergeWithin (hP : IsFamilyKind P) {D : _root_.Diagram.PlaneDiagram (N + 1)}
    {D' : _root_.Diagram.PlaneDiagram N} (h : D.IsSaddleIn D' x r ∨ D'.IsSaddleIn D x r)
    {π : Fin (N + 1) → Fin N} (hπ : ∀ i j, D.SharesBranchOff D' x r i j ↔ π i = j)
    {cl : Fin N → ℕ} {L : ℤ} (hF : Carried P ⟨N + 1, D⟩ (cl ∘ π) L) : Carried P ⟨N, D'⟩ cl L := by
  refine ⟨(π 0).pos, fun Lk hLk n' G' start' hG' => ?_⟩
  obtain ⟨Lk₀, hLk₀⟩ := D.exists_isDiagramOf
  obtain ⟨n, G, start, hG⟩ := Diagram.exists_presentsAt_of_smooth N.succ_pos Lk₀.toSphere
  obtain ⟨e, e', he, he', hB⟩ := exists_isBraidSaddle h hπ hLk₀ hLk hG hG'
  exact Diagram.IsBraidSaddle.merge_within hB hP e (fun _ => rfl) e' (fun _ => rfl) he he'
    (hF.2 Lk₀ hLk₀ n G start hG)

/-- A saddle that splits a component. -/
private theorem carried_split (hP : IsFamilyKind P) {D : _root_.Diagram.PlaneDiagram N}
    {D' : _root_.Diagram.PlaneDiagram (N + 1)} (h : D.IsSaddleIn D' x r ∨ D'.IsSaddleIn D x r)
    {π : Fin (N + 1) → Fin N} (hπ : ∀ i j, D.SharesBranchOff D' x r i j ↔ π j = i)
    {cl : Fin N → ℕ} {L : ℤ} (hF : Carried P ⟨N, D⟩ cl L) :
    Carried P ⟨N + 1, D'⟩ (cl ∘ π) (L + 1) := by
  refine ⟨N.succ_pos, fun Lk hLk n' G' start' hG' => ?_⟩
  obtain ⟨Lk₀, hLk₀⟩ := D.exists_isDiagramOf
  obtain ⟨n, G, start, hG⟩ := Diagram.exists_presentsAt_of_smooth hF.1 Lk₀.toSphere
  obtain ⟨e, e', he, he', hB⟩ :=
    exists_isBraidSaddle h.symm (shares_iff_symm hπ) hLk hLk₀ hG' hG
  exact Diagram.IsBraidSaddle.split hB hP e (fun _ => rfl) e' (fun _ => rfl) he he'
    (hF.2 Lk₀ hLk₀ n G start hG)

/-- A birth. -/
private theorem carried_birth (hP : IsFamilyKind P) {D : _root_.Diagram.PlaneDiagram N}
    {D' : _root_.Diagram.PlaneDiagram (N + 1)} {j₀ : Fin (N + 1)} (h : D.IsBirthIn D' j₀ x r)
    {cl : Fin N → ℕ} {L : ℤ} {c : ℕ} (hc : ∀ i, cl i ≠ c) (hF : Carried P ⟨N, D⟩ cl L) :
    Carried P ⟨N + 1, D'⟩ (Fin.insertNth (α := fun _ => ℕ) j₀ c cl) (L + 1) := by
  refine ⟨N.succ_pos, fun Lk hLk n' G' start' hG' => ?_⟩
  obtain ⟨Lk₀, hLk₀⟩ := D.exists_isDiagramOf
  obtain ⟨n, G, start, hG⟩ := Diagram.exists_presentsAt_of_smooth hF.1 Lk₀.toSphere
  obtain ⟨e, e', he, he', hB⟩ := exists_isBraidBirth h hLk₀ hLk hG hG'
  exact Diagram.IsBraidBirth.birth hB hP hF.1 e (fun _ => rfl) e' (fun _ => rfl) he he' hc
    (hF.2 Lk₀ hLk₀ n G start hG)

/-- A death. -/
private theorem carried_death (hP : IsFamilyKind P) {D : _root_.Diagram.PlaneDiagram N}
    {D' : _root_.Diagram.PlaneDiagram (N + 1)} {j₀ : Fin (N + 1)} (h : D.IsBirthIn D' j₀ x r)
    {cl : Fin (N + 1) → ℕ} {L : ℤ} {i : Fin N} (hi : cl (j₀.succAbove i) = cl j₀)
    (hF : Carried P ⟨N + 1, D'⟩ cl L) : Carried P ⟨N, D⟩ (cl ∘ j₀.succAbove) (L - 1) := by
  refine ⟨i.pos, fun Lk hLk n G start hG => ?_⟩
  obtain ⟨Lk₁, hLk₁⟩ := D'.exists_isDiagramOf
  obtain ⟨n', G', start', hG'⟩ := Diagram.exists_presentsAt_of_smooth N.succ_pos Lk₁.toSphere
  obtain ⟨e, e', he, he', hB⟩ := exists_isBraidBirth h hLk hLk₁ hG hG'
  exact Diagram.IsBraidBirth.death hB hP e (fun _ => rfl) e' (fun _ => rfl) he he' hi
    (hF.2 Lk₁ hLk₁ n' G' start' hG')

/-- **Families along a connected movie between knot diagrams**: families of level `L` at the
first level give ones of level `L'` at the last, where `2 L'` is `2 L` minus the Euler
characteristic. -/
theorem exists_levelFamily_of_planeMovie (hP : IsFamilyKind P) (M : _root_.Diagram.PlaneMovie)
    (hM : M.IsConnected) {D₀ D₁ : _root_.Diagram.PlaneDiagram 1} (h0 : M.level 0 = ⟨1, D₀⟩)
    (hN : M.level (Fin.last M.length) = ⟨1, D₁⟩) {cl : Fin 1 → ℕ} {L : ℤ}
    (h : LevelFamily P ⟨1, D₀⟩ cl L) :
    ∃ (cl' : Fin 1 → ℕ) (L' : ℤ), 2 * L' = 2 * L - M.euler ∧ LevelFamily P ⟨1, D₁⟩ cl' L' := by
  obtain ⟨cl', L', hL, -, hF⟩ := M.cluster_induction hM (Carried P)
    (fun h _ _ hF => ⟨hF.1, hF.2.of_equivalent h⟩)
    (fun h _ _ _ hc hF => carried_birth hP h hc hF)
    (fun h _ _ _ hi hF => carried_death hP h hi hF)
    (fun h _ hπ _ _ _ _ _ _ hpq hne hcl hF => carried_mergeClusters hP h hπ hpq hne hcl hF)
    (fun h _ hπ _ _ hF => carried_mergeWithin hP h hπ hF)
    (fun h _ hπ _ _ hF => carried_split hP h hπ hF) h0 hN ⟨one_pos, h⟩
  exact ⟨cl', L', hL, hF⟩

/-- **Classes along a connected movie between knot diagrams**: a class of level `a` at the first
level gives one of level `b` at the last, where `2 b` is `2 a` minus the Euler characteristic. -/
theorem hasHatCycle_of_planeMovie (M : _root_.Diagram.PlaneMovie) (hM : M.IsConnected)
    {D₀ D₁ : _root_.Diagram.PlaneDiagram 1} (h0 : M.level 0 = ⟨1, D₀⟩)
    (hN : M.level (Fin.last M.length) = ⟨1, D₁⟩)
    {k k' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hD₀ : D₀.IsDiagramOf k) (hK : K.IsotopicB k.toSphere)
    (hD₁ : D₁.IsDiagramOf k') (hK' : K'.IsotopicB k'.toSphere)
    {n n' : ℕ} {G : Diagram n} {G' : Diagram n'} (hG : G.Presents K) (hG' : G'.Presents K')
    {i : Fin n} {a : ℤ} (ha : G.HasHatCycle i a) (i' : Fin n') :
    ∃ b : ℤ, 2 * b = 2 * a - M.euler ∧ G'.HasHatCycle i' b := by
  obtain ⟨cl, L, hL, hF⟩ := exists_levelFamily_of_planeMovie isFamilyKind_hasClusterFamily M hM
    h0 hN
    (levelFamily_of_hasHatCycle hD₀ hK hG ha)
  exact ⟨L - 1, by omega, LevelFamily.hasHatCycle hF hD₁ hK' hG' i'⟩

/-- **Concordant knots have classes in the same levels**: a class of level `a` of a diagram of
one gives one of every diagram of the other. -/
theorem hasHatCycle_of_concordant
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : Knot.Concordant K K') {n n' : ℕ} {G : Diagram n} {G' : Diagram n'} (hG : G.Presents K)
    (hG' : G'.Presents K') {i : Fin n} {a : ℤ} (ha : G.HasHatCycle i a) (i' : Fin n') :
    G'.HasHatCycle i' a := by
  obtain ⟨k, k', M, D₀, D₁, hK, hK', h0, hN, hD₀, hD₁, he, hM⟩ := h.exists_planeMovie_sphere
  obtain ⟨b, hb, hb'⟩ := hasHatCycle_of_planeMovie M hM h0 hN hD₀ hK hD₁ hK' hG hG' ha i'
  rwa [show b = a by omega] at hb'

/-- **Concordant knots have the same invariant `τ`.** -/
theorem eq_of_isHatTau_of_concordant
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : Knot.Concordant K K') {n n' : ℕ} {G : Diagram n} {G' : Diagram n'} (hG : G.Presents K)
    (hG' : G'.Presents K') {t t' : ℤ} (ht : G.IsHatTau t) (ht' : G'.IsHatTau t') : t = t' := by
  obtain ⟨m, rfl⟩ := hG.exists_add_two
  obtain ⟨m', rfl⟩ := hG'.exists_add_two
  rw [Diagram.isHatTau_iff_hasHatCycle] at ht ht'
  refine le_antisymm ?_ ?_
  · by_contra hlt
    exact ht.2 ((hasHatCycle_of_concordant h.symm hG' hG ht'.1 0).mono (by omega))
  · by_contra hlt
    exact ht'.2 ((hasHatCycle_of_concordant h hG hG' ht.1 0).mono (by omega))

end Grid
