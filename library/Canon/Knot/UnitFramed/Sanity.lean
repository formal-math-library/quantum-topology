/-
Tests for unit-framed links.
-/
import Canon.Knot.UnitFramed
import Canon.Knot.Framing.Sanity
import Canon.Lemmas.Kirby.HopfTube
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.Manifold3.SurgeryOfHomologySphere
import Canon.WRT.LinkTrace

/-!
# Tests for `Knot.Tube.HasUnitFraming`

* The source's form: every component has framing `1` or `-1` (`hasUnitFraming_iff`).
* Sublinks: the framing of a component is measured in the complement of that component alone
  (`hasFraming_sublink_iff`), so the tube of a sublink of a unit-framed tube is unit-framed
  (`hasUnitFraming_sublink`), and a tube is unit-framed exactly when the tube around each single
  component is (`hasUnitFraming_iff_forall_component`).
* Values: the tube of the great circle of the 3-sphere with `k` twists, whose framing is `k`, is
  unit-framed exactly when `k = 1` or `k = -1` (`hasUnitFraming_tube_iff`); so the tubes with `1`
  twist and with `-1` twist are unit-framed (`hasUnitFraming_tube_one`,
  `hasUnitFraming_tube_neg_one`), and the tubes with no twist and with `2` twists are not
  (`not_hasUnitFraming_tube_zero`, `not_hasUnitFraming_tube_two`).
* In the 3-sphere, where each component of a tube has exactly one framing, a tube with framings
  `a i` is unit-framed exactly when every `a i` is `1` or `-1` (`hasUnitFraming_iff_of_sphere`).
* The signs may differ: every tube around the Hopf link can be twisted so that the first
  component has framing `1` and the second has framing `-1`, and the twisted tube is unit-framed
  (`exists_twist_hopfTube`); more generally every tube around a link in the 3-sphere has a
  twist with prescribed framings `±1` (`exists_twist_hasUnitFraming`).
* A tube around the link with no components is unit-framed (`hasUnitFraming_of_eq_zero`).
* The source's notion: in the 3-sphere a tube is unit-framed exactly when each component has
  linking number `1` or `-1` with its parallel, for either orientation of the tube
  (`hasUnitFraming_iff_sphereLinkingNumber`), and for a knot exactly when the surgery along the
  parallel is an integral homology sphere (`isIntegralHomologySphere_surgery_iff_hasUnitFraming`).
* In an integral homology sphere, the source's setting, every component of every tube has a
  framing, so every tube has twists with any prescribed unit framings
  (`exists_hasFraming_of_isIntegralHomologySphere`,
  `exists_twist_hasUnitFraming_of_isIntegralHomologySphere`).
* Homologous is weaker than homotopic, and only the component itself is removed: the trefoil
  tube that twists `k` times relative to the Clifford torus is unit-framed exactly for `k = -5`
  and `k = -7` (`hasUnitFraming_trefoil_iff`), and the tube of the complex Hopf link twisted to
  framings `1` and `-1` is unit-framed although its parallels wind around the other component
  (`hasUnitFraming_twist_hopfTube`).
-/

namespace Knot.UnitFramedSanity

open scoped Manifold ContDiff

open Metric

section Links

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- The source's form: a tube is unit-framed exactly when every component has framing `1` or
framing `-1`. -/
theorem hasUnitFraming_iff (T : Tube L) :
    T.HasUnitFraming ↔ ∀ i, T.HasFraming i 1 ∨ T.HasFraming i (-1) := by
  constructor
  · rintro ⟨ε, hε⟩ i
    rcases Int.units_eq_one_or (ε i) with h | h
    · exact Or.inl (by simpa [h] using hε i)
    · exact Or.inr (by simpa [h] using hε i)
  · intro h
    classical
    refine ⟨fun i => if T.HasFraming i 1 then 1 else -1, fun i => ?_⟩
    by_cases h1 : T.HasFraming i 1
    · simp [h1]
    · simpa [h1] using (h i).resolve_left h1

/-- The framing of a component of a tube is its framing in the tube of a sublink: it is measured
in the complement of that component alone, whatever the other components are. -/
theorem hasFraming_sublink_iff {m : ℕ} (T : Tube L) (f : Fin m ↪ Fin n) (j : Fin m) (k : ℤ) :
    (T.sublink f).HasFraming j k ↔ T.HasFraming (f j) k :=
  Iff.rfl

/-- The tube of a sublink of a unit-framed tube is unit-framed, with the signs of the components
that are kept. -/
theorem hasUnitFraming_sublink {m : ℕ} (T : Tube L) (f : Fin m ↪ Fin n) (h : T.HasUnitFraming) :
    (T.sublink f).HasUnitFraming := by
  obtain ⟨ε, hε⟩ := h
  exact ⟨fun j => ε (f j), fun j => hε (f j)⟩

/-- A tube around a link is unit-framed exactly when the tube around each single component is:
the other components, linked with it or not, do not enter. -/
theorem hasUnitFraming_iff_forall_component (T : Tube L) :
    T.HasUnitFraming ↔ ∀ i : Fin n,
      (T.sublink ⟨fun _ : Fin 1 => i, fun _ _ _ => Subsingleton.elim _ _⟩).HasUnitFraming := by
  constructor
  · exact fun h _ => hasUnitFraming_sublink T _ h
  · intro h
    choose ε hε using h
    exact ⟨fun i => ε i 0, fun i => hε i 0⟩

/-- A tube around the link with no components is unit-framed. -/
theorem hasUnitFraming_of_eq_zero (T : Tube L) (hn : n = 0) : T.HasUnitFraming := by
  subst hn
  exact ⟨fun _ => 1, fun i => i.elim0⟩

end Links

/-- The tube of the great circle of the 3-sphere with `k` twists is unit-framed exactly when
`k = 1` or `k = -1`. -/
theorem hasUnitFraming_tube_iff (k : ℤ) :
    (SphereTube.tube k).HasUnitFraming ↔ k = 1 ∨ k = -1 := by
  rw [hasUnitFraming_iff]
  constructor
  · intro h
    rcases h 0 with h1 | h1
    · exact Or.inl ((SphereTube.hasFraming_tube_iff k 1 0).1 h1).symm
    · exact Or.inr ((SphereTube.hasFraming_tube_iff k (-1) 0).1 h1).symm
  · rintro (rfl | rfl) i
    · exact Or.inl ((SphereTube.hasFraming_tube_iff 1 1 i).2 rfl)
    · exact Or.inr ((SphereTube.hasFraming_tube_iff (-1) (-1) i).2 rfl)

/-- The tube of the great circle with one twist, of framing `1`, is unit-framed. -/
theorem hasUnitFraming_tube_one : (SphereTube.tube 1).HasUnitFraming :=
  (hasUnitFraming_tube_iff 1).2 (Or.inl rfl)

/-- The tube of the great circle with one twist in the other direction, of framing `-1`, is
unit-framed. -/
theorem hasUnitFraming_tube_neg_one : (SphereTube.tube (-1)).HasUnitFraming :=
  (hasUnitFraming_tube_iff (-1)).2 (Or.inr rfl)

/-- The untwisted tube of the great circle, of framing `0`, is not unit-framed. -/
theorem not_hasUnitFraming_tube_zero : ¬ (SphereTube.tube 0).HasUnitFraming := fun h => by
  have := (hasUnitFraming_tube_iff 0).1 h
  omega

/-- The tube of the great circle with two twists, of framing `2`, is not unit-framed. -/
theorem not_hasUnitFraming_tube_two : ¬ (SphereTube.tube 2).HasUnitFraming := fun h => by
  have := (hasUnitFraming_tube_iff 2).1 h
  omega

section Sphere

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- In the 3-sphere a tube with framings `a i` is unit-framed exactly when every `a i` is `1` or
`-1`. -/
theorem hasUnitFraming_iff_of_sphere (T : Tube L) (a : Fin n → ℤ)
    (ha : ∀ i, T.HasFraming i (a i)) : T.HasUnitFraming ↔ ∀ i, a i = 1 ∨ a i = -1 := by
  rw [hasUnitFraming_iff]
  refine forall_congr' fun i => ?_
  constructor
  · rintro (h | h)
    · exact Or.inl ((ha i).unique_sphere h)
    · exact Or.inr ((ha i).unique_sphere h)
  · rintro (h | h)
    · exact Or.inl (h ▸ ha i)
    · exact Or.inr (h ▸ ha i)

/-- Every tube around a link in the 3-sphere has a twist with prescribed framings `±1`: for
signs `ε i`, some twist of the tube has framing `ε i` on the `i`-th component for all `i`, and
it is unit-framed. -/
theorem exists_twist_hasUnitFraming (T : Tube L) (ε : Fin n → ℤˣ) :
    ∃ k : Fin n → ℤ, (T.twist k).HasUnitFraming ∧ ∀ i, (T.twist k).HasFraming i (ε i) := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  choose a ha using fun i => T.exists_hasFraming i
  have h : ∀ i, (T.twist fun i => (ε i : ℤ) - a i).HasFraming i (ε i) := fun i => by
    have := (T.hasFraming_twist_iff (fun i => (ε i : ℤ) - a i) i (a i)).2 (ha i)
    simpa using this
  exact ⟨_, ⟨ε, h⟩, h⟩

end Sphere

/-- The signs may differ from component to component: the tube `Kirby.hopfTube 0` around the
Hopf link has a twist that is unit-framed, with framing `1` on the first component and framing
`-1` on the second. -/
theorem exists_twist_hopfTube :
    ∃ k : Fin 2 → ℤ, ((Kirby.hopfTube 0).twist k).HasUnitFraming ∧
      ((Kirby.hopfTube 0).twist k).HasFraming 0 1 ∧
      ((Kirby.hopfTube 0).twist k).HasFraming 1 (-1) := by
  obtain ⟨k, hk, h⟩ := exists_twist_hasUnitFraming (Kirby.hopfTube 0) ![1, -1]
  exact ⟨k, hk, by simpa using h 0, by simpa using h 1⟩

section SourceSetting

/-- The source's notion: a tube around a link in the 3-sphere is unit-framed exactly when each
component has linking number `1` or `-1` with its parallel, whichever orientation the tube has. -/
theorem hasUnitFraming_iff_sphereLinkingNumber {n : ℕ}
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (T : Tube L) :
    T.HasUnitFraming ↔ ∀ i, (T.corePair i).sphereLinkingNumber 0 1 = 1 ∨
      (T.corePair i).sphereLinkingNumber 0 1 = -1 := by
  rw [hasUnitFraming_iff]
  refine forall_congr' fun i => ?_
  obtain ⟨e, he, h⟩ := T.exists_sign_abelianization_eq_meridian_zpow_iff i
  have hk : ∀ k : ℤ, T.HasFraming i k ↔ (T.corePair i).sphereLinkingNumber 0 1 = e * k :=
    h (T.parallelLoop i) (T.meridianLoop i) (fun _ => rfl) (fun _ => rfl)
  rw [hk, hk]
  rcases he with rfl | rfl <;> omega

/-- A knot of the 3-sphere is unit-framed exactly when the surgery along its framing curve gives
an integral homology sphere. -/
theorem isIntegralHomologySphere_surgery_iff_hasUnitFraming
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Tube K}
    {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] {oN : Manifold.Orientation (𝓡 3) N}
    (hs : Manifold3.IsOrientedDehnSurgery o T (fun _ => 0) (fun _ => 1) oN) :
    Manifold3.IsIntegralHomologySphere (𝓡 3) N ↔ T.HasUnitFraming := by
  obtain ⟨k, hk, -⟩ := T.existsUnique_hasFraming_sphere 0
  have hall : ∀ i, T.HasFraming i ((fun _ : Fin 1 => k) i) := fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact hk
  rw [hs.isIntegralHomologySphere_iff hk, hasUnitFraming_iff_of_sphere T _ hall]
  simp

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- In an integral homology sphere the meridian generates the first homology of the complement
of each component, so every component of every tube has a framing. -/
theorem exists_hasFraming_of_isIntegralHomologySphere
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (T : Tube L) (i : Fin n) :
    ∃ k : ℤ, T.HasFraming i k := by
  obtain ⟨-, hT2, -, -, hconn, hH⟩ := hM
  have := hT2
  have := hconn
  have : PathConnectedSpace M := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) M
  have h := T.zpowers_abelianization_meridian_of_subsingleton i (T.isPathConnected_compl_range i)
    (T.meridianLoop i) (fun _ => rfl)
    ((Hurewicz.subsingleton_homology_one_iff ULift.moduleEquiv (T.framingBase i : M)).mp hH)
  have hmem : T.parallelHomology i ∈ Subgroup.zpowers (T.meridianHomology i) := by
    rw [show Subgroup.zpowers (T.meridianHomology i) = ⊤ from h]
    exact Subgroup.mem_top _
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hmem
  exact ⟨k, hk.symm⟩

/-- In an integral homology sphere every tube has a twist with prescribed framings `±1`. -/
theorem exists_twist_hasUnitFraming_of_isIntegralHomologySphere
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (T : Tube L) (ε : Fin n → ℤˣ) :
    ∃ k : Fin n → ℤ, (T.twist k).HasUnitFraming ∧ ∀ i, (T.twist k).HasFraming i (ε i) := by
  choose a ha using fun i => exists_hasFraming_of_isIntegralHomologySphere hM T i
  have h : ∀ i, (T.twist fun i => (ε i : ℤ) - a i).HasFraming i (ε i) := fun i => by
    have := (T.hasFraming_twist_iff (fun i => (ε i : ℤ) - a i) i (a i)).2 (ha i)
    simpa using this
  exact ⟨_, ⟨ε, h⟩, h⟩

end SourceSetting

/-- The tube of the trefoil that twists `k` times relative to the Clifford torus, of framing
`6 + k`, is unit-framed exactly when `k` is `-5` or `-7`. -/
theorem hasUnitFraming_trefoil_iff (k : ℤ) :
    (TorusKnotTube.tube 2 3 (by decide) k).HasUnitFraming ↔ k = -5 ∨ k = -7 := by
  rw [hasUnitFraming_iff, Fin.forall_fin_one, TorusKnotTube.hasFraming_tube_two_three_iff,
    TorusKnotTube.hasFraming_tube_two_three_iff]
  omega

/-- The tube of the trefoil that twists `-5` times is unit-framed, although its parallel is not
homotopic to its meridian, nor to the inverse meridian, in the complement of the knot. -/
theorem hasUnitFraming_trefoil : (TorusKnotTube.tube 2 3 (by decide) (-5)).HasUnitFraming :=
  (hasUnitFraming_trefoil_iff (-5)).2 (Or.inl rfl)

/-- The tube of the complex Hopf link twisted to framings `1` and `-1` is unit-framed, although
the parallel of each component winds once around the other one. -/
theorem hasUnitFraming_twist_hopfTube :
    ((Kirby.hopfTube 0).twist ![1, -1]).HasUnitFraming := by
  refine (hasUnitFraming_iff _).2 (Fin.forall_fin_two.2 ⟨Or.inl ?_, Or.inr ?_⟩)
  · simpa using ((Kirby.hasFraming_hopfTube_zero_iff 0 0).2 rfl).twist ![1, -1]
  · simpa using ((Kirby.hasFraming_hopfTube_one_iff 0 0).2 rfl).twist ![1, -1]

/-- No tube `Kirby.hopfTube k` of the Hopf link is unit-framed: the framing of its second
component is `0`. -/
theorem not_hasUnitFraming_hopfTube (k : ℤ) : ¬ (Kirby.hopfTube k).HasUnitFraming := fun h => by
  rcases (hasUnitFraming_iff _).1 h 1 with h1 | h1 <;>
    simpa using (Kirby.hasFraming_hopfTube_one_iff k _).1 h1

end Knot.UnitFramedSanity
