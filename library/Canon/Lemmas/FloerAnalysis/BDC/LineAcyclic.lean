/-
Acyclic lines in a complex over the positions of a cube.
-/
import Canon.Lemmas.FloerAnalysis.ALG.CubeLine

/-!
# Acyclicity of the lines from an exact triangle

In a complex over `{0, 1, ∞}^l` the three vertices that agree off one coordinate carry the chain
maps `f`, `g` and the null-homotopy of `g f` that are components of the differential.  If these
continue to a sequence `A → B → C → A' → B' → C'` of chain maps with null-homotopies of the
composites of successive ones, and the three maps built from the homotopies are isomorphisms on
homology, then the line is acyclic.  This is the step of Ozsváth and Szabó that feeds their
surgery exact triangle into the induction over the cube.

## Main results

* `FloerAnalysis.CubeComplex.isAcyclic_of_detection`: for three sets of positions.
* `FloerAnalysis.BDC.isAcyclic_line`: for a line of the cube.
-/

namespace FloerAnalysis

namespace CubeComplex

open TriangleDetection

variable {X P : Type*} [PartialOrder P] {pos : X → P}
  {d : (X →₀ ZMod 2) →ₗ[ZMod 2] (X →₀ ZMod 2)}
  {A' B' C' : Type*} [AddCommGroup A'] [Module (ZMod 2) A'] [AddCommGroup B']
  [Module (ZMod 2) B'] [AddCommGroup C'] [Module (ZMod 2) C']
  {dA' : A' →ₗ[ZMod 2] A'} {dB' : B' →ₗ[ZMod 2] B'} {dC' : C' →ₗ[ZMod 2] C'}

/-- **Acyclicity from the detection of an exact triangle.**  If the components of the
differential on three sets `A`, `B`, `C` of positions continue by `h`, `f'`, `g'` to a sequence
with null-homotopies whose maps `ψ` are bijective on homology, in elementwise form, then the
union of the three sets is acyclic. -/
theorem isAcyclic_of_detection
    (hmono : ∀ x y, d (Finsupp.single x 1) y ≠ 0 → pos x ≤ pos y) (hd : d ∘ₗ d = 0)
    {A B C : Set P} (hAB : ∀ a ∈ A, ∀ b ∈ B, ¬ b ≤ a) (hAC : ∀ a ∈ A, ∀ c ∈ C, ¬ c ≤ a)
    (hBC : ∀ b ∈ B, ∀ c ∈ C, ¬ c ≤ b) (hconv : (A ∪ B ∪ C).OrdConnected)
    (h : ({x // pos x ∈ C} →₀ ZMod 2) →ₗ[ZMod 2] A') (f' : A' →ₗ[ZMod 2] B')
    (g' : B' →ₗ[ZMod 2] C') (HB : ({x // pos x ∈ B} →₀ ZMod 2) →ₗ[ZMod 2] A')
    (HC : ({x // pos x ∈ C} →₀ ZMod 2) →ₗ[ZMod 2] B') (HA' : A' →ₗ[ZMod 2] C')
    (hh : ∀ c, dA' (h c) = h (part pos d C c)) (hf' : ∀ a, dB' (f' a) = f' (dA' a))
    (hg' : ∀ b, dC' (g' b) = g' (dB' b))
    (hB : ∀ b, dA' (HB b) + HB (part pos d B b) = h (component pos d B C b))
    (hC : ∀ c, dB' (HC c) + HC (part pos d C c) = f' (h c))
    (hA' : ∀ a, dC' (HA' a) + HA' (dA' a) = g' (f' a))
    (surjA : ∀ a', dA' a' = 0 → ∃ a, part pos d A a = 0 ∧
      a' + (h (component pos d A C a) + HB (component pos d A B a)) ∈ LinearMap.range dA')
    (injA : ∀ a, part pos d A a = 0 →
      h (component pos d A C a) + HB (component pos d A B a) ∈ LinearMap.range dA' →
        a ∈ LinearMap.range (part pos d A))
    (surjB : ∀ b', dB' b' = 0 → ∃ b, part pos d B b = 0 ∧
      b' + (f' (HB b) + HC (component pos d B C b)) ∈ LinearMap.range dB')
    (injB : ∀ b, part pos d B b = 0 →
      f' (HB b) + HC (component pos d B C b) ∈ LinearMap.range dB' →
        b ∈ LinearMap.range (part pos d B))
    (injC : ∀ c, part pos d C c = 0 → g' (HC c) + HA' (h c) ∈ LinearMap.range dC' →
      c ∈ LinearMap.range (part pos d C)) :
    IsAcyclic pos d (A ∪ B ∪ C) := by
  obtain ⟨hf, hg, hA⟩ := line_identities hmono hd hAB hAC hBC hconv
  exact isAcyclic_of_cone hmono hAB hAC hBC hd hconv
    (fun _ hp him => cone_injective (g := component pos d B C) hf hh hf' hA hB hC surjA injA
      injB hp him)
    fun _ hc => cone_surjective (g := component pos d B C) (HA := component pos d A C) hf hg hh
      hf' hg' hA hB hC hA' surjA surjB injB injC hc

end CubeComplex

namespace BDC

open CubeComplex

variable {l : ℕ} (k : Fin l) (J : Fin l → Fin 3)

/-- The line through `J` in the direction `k` consists of three vertices. -/
theorem line_eq :
    {I : Fin l → Fin 3 | ∀ i, i ≠ k → I i = J i} =
      {Function.update J k 0} ∪ {Function.update J k 1} ∪ {Function.update J k 2} := by
  have hI : ∀ I : Fin l → Fin 3, (∀ i, i ≠ k → I i = J i) ↔ I = Function.update J k (I k) :=
    fun I => ⟨fun h => Function.eq_update_iff.2 ⟨rfl, h⟩,
      fun h => (Function.eq_update_iff.1 h).2⟩
  ext I
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  refine ⟨fun h => ?_, ?_⟩
  · rw [hI I] at h
    generalize I k = t at h
    fin_cases t
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  · rintro ((rfl | rfl) | rfl) <;> exact fun i hi => Function.update_of_ne hi _ _

/-- A vertex further along the line is not below an earlier one. -/
theorem not_le_update {s t : Fin 3} (h : s < t) :
    ∀ a ∈ ({Function.update J k s} : Set (Fin l → Fin 3)),
      ∀ b ∈ ({Function.update J k t} : Set (Fin l → Fin 3)), ¬ b ≤ a := by
  rintro _ rfl _ rfl hle
  exact h.not_ge (by simpa using hle k)

/-- A line of the cube is convex. -/
theorem ordConnected_line : {I : Fin l → Fin 3 | ∀ i, i ≠ k → I i = J i}.OrdConnected :=
  ⟨fun _ ha _ hb _ hc i hi => le_antisymm ((hc.2 i).trans (hb i hi).le)
    ((ha i hi).ge.trans (hc.1 i))⟩

variable {k J} {X : Type*} {pos : X → Fin l → Fin 3}
  {d : (X →₀ ZMod 2) →ₗ[ZMod 2] (X →₀ ZMod 2)}
  {A' B' C' : Type*} [AddCommGroup A'] [Module (ZMod 2) A'] [AddCommGroup B']
  [Module (ZMod 2) B'] [AddCommGroup C'] [Module (ZMod 2) C']
  {dA' : A' →ₗ[ZMod 2] A'} {dB' : B' →ₗ[ZMod 2] B'} {dC' : C' →ₗ[ZMod 2] C'}

/-- **A line is acyclic**, the hypothesis on lines of the induction over the cube
`{0, 1, ∞}^l`: it is enough that the components between the vertices `0`, `1`, `∞` of the line
continue to a sequence with null-homotopies whose maps `ψ` are bijective on homology. -/
theorem isAcyclic_line (hd : d ∘ₗ d = 0)
    (hmono : ∀ x y, d (Finsupp.single x 1) y ≠ 0 → pos x ≤ pos y)
    (h : ({x // pos x ∈ ({Function.update J k 2} : Set _)} →₀ ZMod 2) →ₗ[ZMod 2] A')
    (f' : A' →ₗ[ZMod 2] B') (g' : B' →ₗ[ZMod 2] C')
    (HB : ({x // pos x ∈ ({Function.update J k 1} : Set _)} →₀ ZMod 2) →ₗ[ZMod 2] A')
    (HC : ({x // pos x ∈ ({Function.update J k 2} : Set _)} →₀ ZMod 2) →ₗ[ZMod 2] B')
    (HA' : A' →ₗ[ZMod 2] C')
    (hh : ∀ c, dA' (h c) = h (part pos d {Function.update J k 2} c))
    (hf' : ∀ a, dB' (f' a) = f' (dA' a)) (hg' : ∀ b, dC' (g' b) = g' (dB' b))
    (hB : ∀ b, dA' (HB b) + HB (part pos d {Function.update J k 1} b) =
      h (component pos d {Function.update J k 1} {Function.update J k 2} b))
    (hC : ∀ c, dB' (HC c) + HC (part pos d {Function.update J k 2} c) = f' (h c))
    (hA' : ∀ a, dC' (HA' a) + HA' (dA' a) = g' (f' a))
    (surjA : ∀ a', dA' a' = 0 → ∃ a, part pos d {Function.update J k 0} a = 0 ∧
      a' + (h (component pos d {Function.update J k 0} {Function.update J k 2} a) +
        HB (component pos d {Function.update J k 0} {Function.update J k 1} a)) ∈
          LinearMap.range dA')
    (injA : ∀ a, part pos d {Function.update J k 0} a = 0 →
      h (component pos d {Function.update J k 0} {Function.update J k 2} a) +
          HB (component pos d {Function.update J k 0} {Function.update J k 1} a) ∈
        LinearMap.range dA' → a ∈ LinearMap.range (part pos d {Function.update J k 0}))
    (surjB : ∀ b', dB' b' = 0 → ∃ b, part pos d {Function.update J k 1} b = 0 ∧
      b' + (f' (HB b) +
        HC (component pos d {Function.update J k 1} {Function.update J k 2} b)) ∈
          LinearMap.range dB')
    (injB : ∀ b, part pos d {Function.update J k 1} b = 0 →
      f' (HB b) + HC (component pos d {Function.update J k 1} {Function.update J k 2} b) ∈
        LinearMap.range dB' → b ∈ LinearMap.range (part pos d {Function.update J k 1}))
    (injC : ∀ c, part pos d {Function.update J k 2} c = 0 →
      g' (HC c) + HA' (h c) ∈ LinearMap.range dC' →
        c ∈ LinearMap.range (part pos d {Function.update J k 2})) :
    IsAcyclic pos d {I | ∀ i, i ≠ k → I i = J i} := by
  rw [line_eq k J]
  exact isAcyclic_of_detection hmono hd (not_le_update k J (by decide))
    (not_le_update k J (by decide)) (not_le_update k J (by decide))
    (line_eq k J ▸ ordConnected_line k J) h f' g' HB HC HA' hh hf' hg' hB hC hA' surjA injA
    surjB injB injC

end BDC

end FloerAnalysis
