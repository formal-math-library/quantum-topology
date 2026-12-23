/-
The symbol of a function of braids given by alternating sums satisfies the four-term relations.
-/
import Canon.Lemmas.Braid.MarkedWord.Symbol
import Canon.Lemmas.Braid.MarkedWord.FourTermWord
import Canon.Lemmas.Braid.MarkedWord.FourTermCode
import Canon.ChordDiagram.WeightSystem

/-!
# The four-term relation for symbols

A function on the chord diagrams of order `d` whose value at the chord diagram of the closure of
every marked braid word with `d` marks is the alternating sum of a fixed function of braids over
the word is a weight system (`Braid.MarkedWord.mem_weightSystem_of_altSum`): the four diagrams of
a four-term relation are the diagrams of four marked words whose alternating sums, for every
function of braids, add up to zero with the signs of the relation.
-/

namespace Braid

namespace MarkedWord

/-- The value of a function on chord diagrams of order `d` that is given by alternating sums, at
the chord diagram of a Gauss code that is the Gauss word of the contacts of a marked word. -/
private theorem extendByZero_mk_eq_altSum {R : Type*} [CommRing R] {d : ℕ}
    (f : (Σ n, BraidGroup n) → R)
    (s : {D : ChordDiagram.OnCircles 1 // D.order = d} → R)
    (hs : ∀ (n : ℕ) (w : MarkedWord n d) (x₀ : Fin n), w.IsMarked →
      (∀ x, w.perm.SameCycle x₀ x) → ∀ h : (w.chordDiagramFrom x₀).order = d,
      w.altSum (fun u => f ⟨n, BraidGroup.mk n (FreeGroup.mk u)⟩) =
        s ⟨w.chordDiagramFrom x₀, h⟩)
    {n : ℕ} (W : MarkedWord n d) (E : List (Fin d × Fin n × Fin n)) (p : Equiv.Perm (Fin n))
    (x₀ : Fin n) (hW : ev W = ⟨E, p⟩) (hmarks : ∀ j : Fin d, (E.map Prod.fst).count j = 1)
    (hcyc : ∀ x, p.SameCycle x₀ x) (ν : Fin d → ℕ) (hν : Function.Injective ν)
    (code : List ℕ) (hcode : ChordDiagram.IsCode fun _ : Fin 1 => code)
    (hord : (code.length) / 2 = d)
    (hg : ((⟨E, p⟩ : Data n d).gauss x₀).map ν = code) :
    ChordDiagram.extendByZero R d s (ChordDiagram.OnCircles.mk (fun _ : Fin 1 => code) hcode) =
      W.altSum (fun u => f ⟨n, BraidGroup.mk n (FreeGroup.mk u)⟩) := by
  have hc : contacts W = E := congrArg Data.contacts hW
  have hp : W.perm = p := congrArg Data.perm hW
  have hm : W.IsMarked := (isMarked_iff_count_contacts W).mpr (by rw [hc]; exact hmarks)
  have hcy : ∀ x, W.perm.SameCycle x₀ x := by rw [hp]; exact hcyc
  have hD := chordDiagramFrom_eq_mk_of_ev W E p x₀ hW hm hcy ν hν code hcode hg
  have hord' : (W.chordDiagramFrom x₀).order = d := by
    rw [hD, ChordDiagram.OnCircles.order_mk]
    simpa using hord
  rw [hs n W x₀ hm hcy hord']
  unfold ChordDiagram.extendByZero
  have hord'' : (ChordDiagram.OnCircles.mk (fun _ : Fin 1 => code) hcode).order = d := by
    rw [← hD]; exact hord'
  rw [dif_pos hord'']
  congr 1
  exact Subtype.ext hD.symm

/-- The four-term relation: let `f` be a function of braids with values in a commutative ring,
and let `s` be a function on the chord diagrams of order `d` whose value at the chord diagram of
the closure of every marked word with one cycle and `d` marks is the alternating sum of `f` over
the word. Then `s` is a weight system. -/
theorem mem_weightSystem_of_altSum {R : Type*} [CommRing R] (d : ℕ)
    (f : (Σ n, BraidGroup n) → R)
    (s : {D : ChordDiagram.OnCircles 1 // D.order = d} → R)
    (hs : ∀ (n : ℕ) (w : MarkedWord n d) (x₀ : Fin n), w.IsMarked →
      (∀ x, w.perm.SameCycle x₀ x) → ∀ h : (w.chordDiagramFrom x₀).order = d,
      w.altSum (fun u => f ⟨n, BraidGroup.mk n (FreeGroup.mk u)⟩) =
        s ⟨w.chordDiagramFrom x₀, h⟩) :
    s ∈ ChordDiagram.weightSystem R d := by
  intro X hX
  refine Submodule.span_induction
    (p := fun X _ => Finsupp.linearCombination R (ChordDiagram.extendByZero R d s) X = 0)
    ?_ ?_ ?_ ?_ hX
  · rintro X ⟨w, a, b, c₁, c₂, i₁, i₂, h₁, h₂, h₃, h₄, ha₁, ha₂, hne, rfl⟩
    simp only [map_sub, map_add, Finsupp.linearCombination_single, one_smul]
    obtain rfl : c₁ = 0 := Subsingleton.elim _ _
    obtain rfl : c₂ = 0 := Subsingleton.elim _ _
    have hne' : i₁ ≠ i₂ := fun h => hne (by rw [h])
    have hins : ∀ i, ChordDiagram.insertAt w 0 i b = fun _ : Fin 1 => (w 0).insertIdx i b := by
      intro i
      funext c
      obtain rfl : c = 0 := Subsingleton.elim _ _
      simp [ChordDiagram.insertAt]
    have hmk : ∀ (i : ℕ) (h : ChordDiagram.IsCode (ChordDiagram.insertAt w 0 i b))
        (h' : ChordDiagram.IsCode fun _ : Fin 1 => (w 0).insertIdx i b),
        ChordDiagram.OnCircles.mk (ChordDiagram.insertAt w 0 i b) h =
          ChordDiagram.OnCircles.mk (fun _ : Fin 1 => (w 0).insertIdx i b) h' := by
      intro i h h'
      apply Subtype.ext
      show ChordDiagram.codes _ = ChordDiagram.codes _
      rw [hins i]
    have hc : ∀ i, ChordDiagram.IsCode (ChordDiagram.insertAt w 0 i b) →
        ChordDiagram.IsCode fun _ : Fin 1 => (w 0).insertIdx i b := fun i h => by
      rw [← hins i]; exact h
    have hi₁ : i₁ < (w 0).length := (List.getElem?_eq_some_iff.mp ha₁).1
    have hi₂ : i₂ < (w 0).length := (List.getElem?_eq_some_iff.mp ha₂).1
    have hlen : ∀ i, i ≤ (w 0).length → ((w 0).insertIdx i b).length = (w 0).length + 1 :=
      fun i hi => List.length_insertIdx_of_le_length hi b
    rw [hmk i₁ h₁ (hc _ h₁), hmk (i₁ + 1) h₂ (hc _ h₂), hmk i₂ h₃ (hc _ h₃),
      hmk (i₂ + 1) h₄ (hc _ h₄)]
    by_cases hd : ((w 0).length + 1) / 2 = d
    · obtain ⟨n, cs, p, x₀, x, y, z, j₁, j₂, ν, hxy, hyz, hxz, hj, hν, hcne, hcj, hcount, hcyc,
        g₁, g₂, g₃, g₄⟩ := exists_data_of_fourTerm (w 0) a b i₁ i₂ (hc _ h₁) hd ha₁ ha₂ hne'
      obtain ⟨W₁, W₂, W₃, W₄, e₁, e₂, e₃, e₄, hI⟩ := exists_fourTerm cs [] hcne (by simp) p
        hxy hyz hxz hj (fun c hc => (hcj c hc).2) (by simp)
      simp only [List.append_nil] at e₁ e₂ e₃ e₄
      have hz₁ : (cs.map Prod.fst).count j₁ = 0 :=
        List.count_eq_zero.mpr fun hm => by
          obtain ⟨c, hc, hcj₁⟩ := List.mem_map.mp hm
          exact (hcj c hc).1 hcj₁
      have hz₂ : (cs.map Prod.fst).count j₂ = 0 :=
        List.count_eq_zero.mpr fun hm => by
          obtain ⟨c, hc, hcj₂⟩ := List.mem_map.mp hm
          exact (hcj c hc).2 hcj₂
      have hmarks : ∀ (c c' : Fin d × Fin n × Fin n), (c.1 = j₁ ∧ c'.1 = j₂) ∨
          (c.1 = j₂ ∧ c'.1 = j₁) → ∀ j : Fin d, ((cs ++ [c, c']).map Prod.fst).count j = 1 := by
        intro c c' hcc j
        rw [List.map_append, List.count_append]
        by_cases h1 : j = j₁
        · subst h1
          rcases hcc with ⟨hc, hc'⟩ | ⟨hc, hc'⟩
          · simp [hz₁, hc, hc', hj.symm]
          · simp [hz₁, hc, hc', hj.symm]
        · by_cases h2 : j = j₂
          · subst h2
            rcases hcc with ⟨hc, hc'⟩ | ⟨hc, hc'⟩
            · simp [hz₂, hc, hc', hj]
            · simp [hz₂, hc, hc', hj]
          · rcases hcc with ⟨hc, hc'⟩ | ⟨hc, hc'⟩
            · simp [hcount j h1 h2, hc, hc', Ne.symm h1, Ne.symm h2]
            · simp [hcount j h1 h2, hc, hc', Ne.symm h1, Ne.symm h2]
      have k₁ := extendByZero_mk_eq_altSum f s hs W₂ _ p x₀ e₂
        (hmarks _ _ (Or.inr ⟨rfl, rfl⟩)) hcyc ν hν _ (hc _ h₁)
        (by rw [hlen _ hi₁.le]; exact hd) g₁
      have k₂ := extendByZero_mk_eq_altSum f s hs W₁ _ p x₀ e₁
        (hmarks _ _ (Or.inl ⟨rfl, rfl⟩)) hcyc ν hν _ (hc _ h₂)
        (by rw [hlen _ hi₁]; exact hd) g₂
      have k₃ := extendByZero_mk_eq_altSum f s hs W₄ _ p x₀ e₄
        (hmarks _ _ (Or.inr ⟨rfl, rfl⟩)) hcyc ν hν _ (hc _ h₃)
        (by rw [hlen _ hi₂.le]; exact hd) g₃
      have k₄ := extendByZero_mk_eq_altSum f s hs W₃ _ p x₀ e₃
        (hmarks _ _ (Or.inl ⟨rfl, rfl⟩)) hcyc ν hν _ (hc _ h₄)
        (by rw [hlen _ hi₂]; exact hd) g₄
      rw [k₁, k₂, k₃, k₄]
      have hI' := hI (fun β => f ⟨n, β⟩)
      linear_combination (-1 : R) * hI'
    · have hzero : ∀ (i : ℕ) (hi : i ≤ (w 0).length)
          (h' : ChordDiagram.IsCode fun _ : Fin 1 => (w 0).insertIdx i b),
          ChordDiagram.extendByZero R d s
            (ChordDiagram.OnCircles.mk (fun _ : Fin 1 => (w 0).insertIdx i b) h') = 0 := by
        intro i hi h'
        unfold ChordDiagram.extendByZero
        rw [dif_neg]
        rw [ChordDiagram.OnCircles.order_mk]
        simpa [hlen i hi] using hd
      rw [hzero _ hi₁.le, hzero _ hi₁, hzero _ hi₂.le, hzero _ hi₂]
      simp
  · simp
  · intro X Y _ _ hX hY
    rw [map_add, hX, hY, add_zero]
  · intro c X _ hX
    rw [map_smul, hX, smul_zero]

end MarkedWord

end Braid
