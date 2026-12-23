/-
Bracketing of borders.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.BorderAlgebra

/-!
# Bracketing of borders

## Main result

* `FloerAnalysis.Orientation.relSign_append_assoc`: bracketing changes no sign.
-/

open SingularInstanton

namespace FloerAnalysis.Orientation

variable {U T : Type*}

/-- Block diagonal matrices of three blocks do not depend on the bracketing. -/
theorem blockDiagonal_assoc {n n' n'' m m' m'' : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (N : Matrix (Fin n') (Fin m') ℝ) (K : Matrix (Fin n'') (Fin m'') ℝ)
    (hn : n + n' + n'' = n + (n' + n'')) (hm : m + m' + m'' = m + (m' + m''))
    (i : Fin (n + n' + n'')) (j : Fin (m + m' + m'')) :
    (Matrix.of fun i j => Fin.addCases (fun i₁ => Fin.addCases
          ((Matrix.of fun (i : Fin (n + n')) (j : Fin (m + m')) =>
            Fin.addCases (motive := fun _ => ℝ) (fun i₁ => Fin.addCases (M i₁) 0 j)
              (fun i₂ => Fin.addCases 0 (N i₂) j) i) i₁) 0 j)
          (fun i₂ => Fin.addCases 0 (K i₂) j) i :
        Matrix (Fin (n + n' + n'')) (Fin (m + m' + m'')) ℝ) i j =
      (Matrix.of fun i j => Fin.addCases (fun i₁ => Fin.addCases (M i₁) 0 j)
          (fun i₂ => Fin.addCases 0 ((Matrix.of fun (i : Fin (n' + n'')) (j : Fin (m' + m'')) =>
            Fin.addCases (motive := fun _ => ℝ) (fun i₁ => Fin.addCases (N i₁) 0 j)
              (fun i₂ => Fin.addCases 0 (K i₂) j) i) i₂) j) i :
        Matrix (Fin (n + (n' + n''))) (Fin (m + (m' + m''))) ℝ)
          (Fin.cast hn i) (Fin.cast hm j) := by
  have cl : ∀ {a b c : ℕ} (h : a + b + c = a + (b + c)) (x : Fin a),
      Fin.cast h (Fin.castAdd c (Fin.castAdd b x)) = Fin.castAdd (b + c) x :=
    fun _ _ => Fin.ext rfl
  have cm : ∀ {a b c : ℕ} (h : a + b + c = a + (b + c)) (x : Fin b),
      Fin.cast h (Fin.castAdd c (Fin.natAdd a x)) = Fin.natAdd a (Fin.castAdd c x) :=
    fun _ _ => Fin.ext rfl
  have cr : ∀ {a b c : ℕ} (h : a + b + c = a + (b + c)) (x : Fin c),
      Fin.cast h (Fin.natAdd (a + b) x) = Fin.natAdd a (Fin.natAdd b x) :=
    fun _ _ => Fin.ext (Nat.add_assoc _ _ _)
  refine Fin.addCases (fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i) (fun i => ?_) i <;>
    refine Fin.addCases (fun j => Fin.addCases (fun j => ?_) (fun j => ?_) j) (fun j => ?_) j <;>
      simp [cl, cm, cr]

variable [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T] {U0 : Submodule ℝ U}
  {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {D : U → T}

/-- **Bracketing.**  It keeps framings and changes no sign. -/
theorem relSign_append_assoc (hD : IsLinearMap ℝ fun u : U0 => D u) {f g h : Border U T}
    (hf : (f.append (g.append h)).IsFraming D U0 T0 Q0) :
    ((f.append g).append h).IsFraming D U0 T0 Q0 ∧
      relSign D (U0 : Set U) T0 Q0 ((f.append g).append h) (f.append (g.append h)) = 1 := by
  obtain ⟨m, n, ψ, Q, M⟩ := f
  obtain ⟨m', n', φ, P, N⟩ := g
  obtain ⟨m'', n'', χ, O, K⟩ := h
  set L : Border U T :=
    Border.append (Border.append ⟨m, n, ψ, Q, M⟩ ⟨m', n', φ, P, N⟩) ⟨m'', n'', χ, O, K⟩
  set L' : Border U T :=
    Border.append ⟨m, n, ψ, Q, M⟩ (Border.append ⟨m', n', φ, P, N⟩ ⟨m'', n'', χ, O, K⟩)
  have hm : L.m = L'.m := Nat.add_assoc m m' m''
  have hn : L.n = L'.n := Nat.add_assoc n n' n''
  have h1 : ∀ j, L.ψ j = L'.ψ (Fin.cast hm j) := fun j => by
    show Fin.append (Fin.append ψ φ) χ j = Fin.append ψ (Fin.append φ χ) (Fin.cast hm j)
    rw [Fin.append_assoc]
    rfl
  have h2 : ∀ u i, L.Q u i = L'.Q u (Fin.cast hn i) := fun u i => by
    show Fin.append (Fin.append (Q u) (P u)) (O u) i =
      Fin.append (Q u) (Fin.append (P u) (O u)) (Fin.cast hn i)
    rw [Fin.append_assoc]
    rfl
  have h3 : ∀ i j, L.M i j = L'.M (Fin.cast hn i) (Fin.cast hm j) := fun i j =>
    blockDiagonal_assoc M N K (Nat.add_assoc n n' n'') (Nat.add_assoc m m' m'') i j
  refine ⟨isFraming_reindex (finCongr hm) (finCongr hn) h1 h2 h3 hf, ?_⟩
  rw [relSign_reindex hD hm hn 1 1 h1 h2 h3 hf]
  simp

end FloerAnalysis.Orientation
