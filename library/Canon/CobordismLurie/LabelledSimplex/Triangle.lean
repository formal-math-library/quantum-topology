import Canon.CobordismLurie.LabelledSimplex.Category

/-!
# Triangles of a labelled simplex

## Main definitions and results

* `CobordismLurie.TriangleOn ea eb ec`: the 2-simplices of a labelled simplex with three given
  edges.
* `CobordismLurie.TriangleOn.map_eq`: there is at most one.
-/

universe w

open CategoryTheory

namespace CobordismLurie

open LabelledSimplex

variable {O : Type w}

/-- The 2-simplices of a labelled simplex `t` with first edge `ea`, second edge `eb` and long
edge `ec`, as maps from the 2-simplex on their labels. -/
abbrev TriangleOn {t : LabelledSimplex O} {a b c : O} (ea : pair a b ⟶ t) (eb : pair b c ⟶ t)
    (ec : pair a c ⟶ t) : Type :=
  {f : triple a b c ⟶ t // edge₀₁ a b c ≫ f = ea ∧ edge₁₂ a b c ≫ f = eb ∧ edge₀₂ a b c ≫ f = ec}

namespace TriangleOn

variable {t : LabelledSimplex O} {a b c : O} {ea : pair a b ⟶ t} {eb : pair b c ⟶ t}
  {ec : pair a c ⟶ t}

/-- The map of a 2-simplex. -/
abbrev map (s : TriangleOn ea eb ec) : triple a b c ⟶ t := s.1

/-- The first edge. -/
theorem fst_eq (s : TriangleOn ea eb ec) : edge₀₁ a b c ≫ s.map = ea := s.2.1

/-- The second edge. -/
theorem snd_eq (s : TriangleOn ea eb ec) : edge₁₂ a b c ≫ s.map = eb := s.2.2.1

/-- The long edge. -/
theorem long_eq (s : TriangleOn ea eb ec) : edge₀₂ a b c ≫ s.map = ec := s.2.2.2

/-- A 2-simplex is determined by its first two edges. -/
theorem map_eq (s s' : TriangleOn ea eb ec) : s.map = s'.map :=
  ext_pos fun i => match i with
    | ⟨0, _⟩ => congrArg (fun f : pair a b ⟶ t => pos f 0) (s.fst_eq.trans s'.fst_eq.symm)
    | ⟨1, _⟩ => congrArg (fun f : pair a b ⟶ t => pos f 1) (s.fst_eq.trans s'.fst_eq.symm)
    | ⟨2, _⟩ => congrArg (fun f : pair b c ⟶ t => pos f 1) (s.snd_eq.trans s'.snd_eq.symm)

/-- The vertices of the edges of a 2-simplex. -/
theorem values (s : TriangleOn ea eb ec) :
    pos ec 0 = pos ea 0 ∧ pos eb 0 = pos ea 1 ∧ pos ec 1 = pos eb 1 := by
  obtain ⟨f, rfl, rfl, rfl⟩ := s
  exact ⟨rfl, rfl, rfl⟩

end TriangleOn

end CobordismLurie
