/-
The alternating sums of a Markov function over marked braid words depend on the chord diagram.
-/
import Canon.Lemmas.Braid.MarkedWord.ChordDiagram
import Canon.Lemmas.Braid.MarkedWord.AltSum
import Canon.Lemmas.Braid.MarkedWord.CodeData
import Canon.Lemmas.Braid.MarkedWord.Realise

/-!
# The symbol of a Markov function

Let `f` be a function of braids, on any numbers of strands, that is invariant under Markov moves
and whose alternating sums over the marked words with more than `d` marks whose closure is a
singular knot vanish (the braid form of a Vassiliev invariant of order at most `d`).

* `Braid.MarkedWord.altSum_eq_of_chordDiagramFrom_eq`: the alternating sum of `f` over a marked
  word with `d` marks whose closure is a singular knot depends only on the chord diagram of the
  closure.
* `Braid.MarkedWord.exists_chordDiagramFrom_eq`: every chord diagram of order `d` on one circle
  is the chord diagram of the closure of such a marked word.

So `f` has a symbol, a function on the chord diagrams of order `d`.
-/

namespace Braid

namespace MarkedWord

/-- The symbol is well defined: let `f` be a function of braids that is invariant under Markov
moves and whose alternating sums over the marked words with one cycle and more than `d` marks
vanish. Then the alternating sums of `f` over two marked words with one cycle and `d` marks whose
closures have the same chord diagram are equal. -/
theorem altSum_eq_of_chordDiagramFrom_eq {A : Type*} [AddCommGroup A] (d : ℕ)
    (f : (Σ n, BraidGroup n) → A) (hf : ∀ x y, MarkovEquiv x y → f x = f y)
    (hvan : ∀ (n k : ℕ) (w : MarkedWord n k) (x₀ : Fin n), w.IsMarked →
      (∀ x, w.perm.SameCycle x₀ x) → d < k →
        w.altSum (fun u => f ⟨n, BraidGroup.mk n (FreeGroup.mk u)⟩) = 0)
    {n n' : ℕ} (w : MarkedWord n d) (w' : MarkedWord n' d) (hw : w.IsMarked) (hw' : w'.IsMarked)
    (x₀ : Fin n) (x₀' : Fin n') (hx : ∀ x, w.perm.SameCycle x₀ x)
    (hx' : ∀ x, w'.perm.SameCycle x₀' x)
    (hD : w.chordDiagramFrom x₀ = w'.chordDiagramFrom x₀') :
    w.altSum (fun u => f ⟨n, BraidGroup.mk n (FreeGroup.mk u)⟩) =
      w'.altSum (fun u => f ⟨n', BraidGroup.mk n' (FreeGroup.mk u)⟩) :=
  eq_of_chordDiagramFrom_eq
    (fun x : Σ n, MarkedWord n d =>
      x.2.altSum (fun u => f ⟨x.1, BraidGroup.mk x.1 (FreeGroup.mk u)⟩))
    (fun _ _ hx h => altSum_eq_of_step d f hf hvan hx h) w w' hw hw' x₀ x₀' hx hx' hD

/-- The chord diagram of the closure of a marked word whose contacts have a Gauss word that is,
up to the names of the chords, a given Gauss code: it is the chord diagram of that code. -/
theorem chordDiagramFrom_eq_mk_of_ev {n d : ℕ} (W : MarkedWord n d)
    (E : List (Fin d × Fin n × Fin n)) (p : Equiv.Perm (Fin n)) (x₀ : Fin n)
    (hW : ev W = ⟨E, p⟩) (hm : W.IsMarked) (hcy : ∀ x, W.perm.SameCycle x₀ x) (ν : Fin d → ℕ)
    (hν : Function.Injective ν) (code : List ℕ)
    (hcode : ChordDiagram.IsCode fun _ : Fin 1 => code)
    (hg : ((⟨E, p⟩ : Data n d).gauss x₀).map ν = code) :
    W.chordDiagramFrom x₀ = ChordDiagram.OnCircles.mk (fun _ : Fin 1 => code) hcode := by
  rw [chordDiagramFrom_eq_mk W hm x₀ hcy]
  have hv := valid_ev W hm x₀ hcy
  set w₀ : Fin 1 → List ℕ := fun _ => ((ev W).gauss x₀).map Fin.val with hw₀
  have hw₀c : ChordDiagram.IsCode w₀ := (ev W).isCode_gauss x₀ hv
  let g : ℕ → ℕ := fun m => if h : m < d then ν ⟨m, h⟩ else 0
  have hginj : ∀ a ∈ ChordDiagram.flat w₀, ∀ b ∈ ChordDiagram.flat w₀, g a = g b → a = b := by
    intro a ha b hb hab
    obtain ⟨c, hac⟩ := ChordDiagram.mem_flat.mp ha
    obtain ⟨c', hbc⟩ := ChordDiagram.mem_flat.mp hb
    obtain ⟨ja, -, rfl⟩ := List.mem_map.mp hac
    obtain ⟨jb, -, rfl⟩ := List.mem_map.mp hbc
    simp only [g, ja.isLt, jb.isLt, dif_pos, Fin.eta] at hab
    rw [hν hab]
  have hmap := ChordDiagram.OnCircles.mk_map hw₀c g hginj
  have hfun : (fun c => (w₀ c).map g) = fun _ : Fin 1 => code := by
    funext c
    rw [← hg, ← hW, hw₀, List.map_map]
    refine List.map_congr_left fun j _ => ?_
    simp [g]
  rw [← hmap]
  congr 1

/-- Every chord diagram of order `d` on one circle is the chord diagram of the closure of a
marked word with `d` marks whose strands form one cycle. -/
theorem exists_chordDiagramFrom_eq {d : ℕ} (D : ChordDiagram.OnCircles 1) (hD : D.order = d) :
    ∃ (n : ℕ) (w : MarkedWord n d) (x₀ : Fin n), w.IsMarked ∧
      (∀ x, w.perm.SameCycle x₀ x) ∧ w.chordDiagramFrom x₀ = D := by
  obtain ⟨c, hc, rfl⟩ := ChordDiagram.OnCircles.exists_mk D
  have hfun : c = fun _ : Fin 1 => c 0 := by
    funext i
    rw [Subsingleton.elim i 0]
  have hc' : ChordDiagram.IsCode fun _ : Fin 1 => c 0 := by rw [← hfun]; exact hc
  have hmk : ChordDiagram.OnCircles.mk c hc =
      ChordDiagram.OnCircles.mk (fun _ : Fin 1 => c 0) hc' := by
    apply Subtype.ext
    show ChordDiagram.codes _ = ChordDiagram.codes _
    rw [← hfun]
  have hd : (c 0).length / 2 = d := by
    rw [ChordDiagram.OnCircles.order_mk] at hD
    simpa using hD
  obtain ⟨n, cs, p, x₀, ν, hν, hv, hg⟩ := exists_data_of_code (c 0) hc' hd
  obtain ⟨w, hw⟩ := exists_ev_eq cs hv.ne p
  have hcw : contacts w = cs := congrArg Data.contacts hw
  have hpw : w.perm = p := congrArg Data.perm hw
  have hm : w.IsMarked := (isMarked_iff_count_contacts w).mpr (by rw [hcw]; exact hv.marks)
  have hcy : ∀ x, w.perm.SameCycle x₀ x := by rw [hpw]; exact hv.cycle
  exact ⟨n, w, x₀, hm, hcy, by
    rw [hmk]; exact chordDiagramFrom_eq_mk_of_ev w cs p x₀ hw hm hcy ν hν (c 0) hc' hg⟩

end MarkedWord

end Braid
