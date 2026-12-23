import Canon.FiniteTypeFoundations.JacobiCategory.DiagramAlgebra
import Canon.FiniteTypeFoundations.LMOFunctor.OpenDiagrams
import Canon.Jacobi.GaussianIntegral
import Canon.Lemmas.FiniteTypeFoundations.JacobiCategory.Eval
import Canon.Lemmas.FiniteTypeFoundations.JacobiCategory.Degree
import Canon.Lemmas.Jacobi.TreeValues

/-!
# Tests for the graded algebra of coloured diagrams

Struts, their combinations, the degree and the change of colours are computed on struts, tripods
and the theta graph. The struts are those of the coloured open diagrams, `Jacobi.colouredStrut`.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi

namespace JacobiCategoryDiagramAlgebraSanity

open DiagramSpace

universe u

variable {k : Type u} [CommRing k] {C C' : Type}

/-- The graph of a strut on two numbered legs. -/
def strutGraph : Diagram Empty (Fin 2) := SmallDiagram.strut.graph

/-- The vectors `e₀`, `e₁`, `e₂`. -/
def unit (i a : Fin 3) : k := if i = a then 1 else 0

/-- The ends of a strut are unordered. -/
theorem strut_symm (x y : C) : strut k x y = strut k y x :=
  strut_swap x y

/-- A strut is the class of any graph made of one edge between two legs. -/
theorem strut_eq_edge {V L : Type} [Fintype V] [IsEmpty V] [Fintype L] (G : Diagram V L)
    (col : L → C) (a b : L) (hab : a ≠ b) (hL : ∀ l, l = a ∨ l = b) :
    of k G col = strut k (col a) (col b) :=
  of_eq_strut G col a b hab hL

/-- **The struts of the open diagrams are these struts.** Open diagrams, which have a leg in every
component, are diagrams with coloured legs, and `Jacobi.colouredStrut` is the strut with the same
colours. -/
theorem ofOpenSpace_colouredStrut {p : ℕ} (x y : Colour p) :
    ofOpenSpace (Colour p) (colouredStrut ℚ x y) = strut ℚ x y := by
  refine (ofOpenSpace_of (SmallDiagram.strandChord x y)).trans
    (congrArg (of ℚ strutGraph) (funext fun l => ?_))
  change Fin 2 at l
  fin_cases l
  · exact SmallDiagram.strandChord_site_zero x y
  · exact SmallDiagram.strandChord_site_one x y

/-- The strut between two given colours differs from the strut between two others. -/
theorem strut_ne_strut : strut ℚ (0 : Fin 3) 0 ≠ strut ℚ 0 1 := by
  intro h
  have h' := congrArg (crossEval ℚ unit) h
  simp [crossEval_strut, unit] at h'

/-- A strut with two different colours is not zero. -/
theorem strut_ne_zero [Nontrivial k] : strut k (0 : Fin 2) 1 ≠ 0 := by
  intro h
  have h' := congrArg (crossEval k fun _ a => (unit 0 a : k)) h
  simp [crossEval_strut, unit] at h'

/-- A matrix with one entry gives that multiple of one strut. -/
theorem strutsOfMatrix_single [Fintype C] [DecidableEq C] (i j : C) (r : k) :
    strutsOfMatrix k (Matrix.single i j r) = r • strut k i j := by
  rw [strutsOfMatrix, Finset.sum_eq_single i, Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp
  · intro a _ ha
    simp [Ne.symm ha]
  · simp

/-- A symmetric off-diagonal pair of entries counts twice. -/
theorem strutsOfMatrix_offDiag :
    strutsOfMatrix ℚ !![0, 1; 1, 0] = (2 : ℚ) • strut ℚ (0 : Fin 2) 1 := by
  simp [strutsOfMatrix, Fin.sum_univ_two, strut_swap (1 : Fin 2) 0, two_smul]

/-- A strut has degree one, a tripod degree two and the theta graph degree one. -/
theorem degree_values (x y : C) (col : Fin 3 → C) :
    strut k x y ∈ degreePart k C 1 ∧ of k Diagram.tripod col ∈ degreePart k C 2 ∧
      of k Diagram.theta (Empty.elim : Empty → C) ∈ degreePart k C 1 ∧
      (1 : DiagramSpace k C) ∈ degreePart k C 0 :=
  ⟨strut_mem_degreePart x y, of_mem_degreePart _ _ (by simp),
    of_mem_degreePart _ _ (by simp), SetLike.one_mem_graded _⟩

/-- A tripod with three different colours is not zero. -/
theorem tripod_ne_zero [Nontrivial k] : of k Diagram.tripod (id : Fin 3 → Fin 3) ≠ 0 := by
  intro h
  have h' := congrArg (crossEval k unit) h
  rw [map_zero, crossEval_tripod, Finset.sum_eq_single id] at h'
  · simp [unit, epsilon, epsilonInt_zero_one_two] at h'
  · intro c _ hc
    obtain ⟨l, hl⟩ := Function.ne_iff.mp hc
    rw [Finset.prod_eq_zero (Finset.mem_univ l) (if_neg fun e => hl e.symm), zero_mul]
  · exact fun hm => absurd (Finset.mem_univ _) hm

/-- The tripod is not of degree one. -/
theorem tripod_notMem_degreePart_one [Nontrivial k] :
    of k Diagram.tripod (id : Fin 3 → Fin 3) ∉ degreePart k (Fin 3) 1 := fun h =>
  tripod_ne_zero (eq_zero_of_mem_degreePart_of_ne h (of_mem_degreePart _ _ (by simp))
    (show (1 : ℕ) ≠ 2 by decide))

/-- A strut is not of degree two. -/
theorem strut_notMem_degreePart_two :
    strut ℚ (0 : Fin 2) 1 ∉ degreePart ℚ (Fin 2) 2 := fun h =>
  strut_ne_zero (eq_zero_of_mem_degreePart_of_ne h (strut_mem_degreePart _ _) (by decide))

/-- The product of a strut and a tripod is their disjoint union, with the colours kept. -/
theorem strut_mul_tripod (x y : C) (col : Fin 3 → C) :
    strut k x y * of k Diagram.tripod col =
      of k (strutGraph.sum Diagram.tripod) (Sum.elim ![x, y] col) :=
  of_mul_of (V := Empty) (L := Fin 2) strutGraph ![x, y] Diagram.tripod col

/-- A change of colours changes both ends of a strut. -/
theorem recolour_strut (u : C → C') (x y : C) :
    recolour k u (strut k x y) = strut k (u x) (u y) := by
  refine (recolour_of (V := Empty) (L := Fin 2) u strutGraph ![x, y]).trans ?_
  refine congrArg (of k strutGraph) (funext fun l => ?_)
  fin_cases l <;> rfl

/-- A change of colours changes all legs of a tripod. -/
theorem recolour_tripod (u : C → C') (col : Fin 3 → C) :
    recolour k u (of k Diagram.tripod col) = of k Diagram.tripod (u ∘ col) :=
  recolour_of u Diagram.tripod col

/-- A change of colours can be composed. -/
theorem recolour_recolour {C'' : Type} (u : C → C') (w : C' → C'') (x : DiagramSpace k C) :
    recolour k w (recolour k u x) = recolour k (w ∘ u) x := by
  have h : (recolour k w).toLinearMap.comp (recolour k u).toLinearMap =
      (recolour k (w ∘ u)).toLinearMap :=
    hom_ext fun n L _ _ G col => by simp [Function.comp_assoc]
  exact LinearMap.congr_fun h x

/-- Keeping every colour keeps the diagram. -/
theorem recolour_id (x : DiagramSpace k C) : recolour k id x = x := by
  have h : (recolour k (id : C → C)).toLinearMap = LinearMap.id :=
    hom_ext fun n L _ _ G col => by simp
  exact LinearMap.congr_fun h x

/-- Keeping the colours of a tripod keeps it, with its sign. -/
theorem recolour_id_tripod :
    recolour ℚ id (of ℚ Diagram.tripod (id : Fin 3 → Fin 3)) = of ℚ Diagram.tripod id :=
  recolour_id _

/-- Colours that are identified are merged. -/
theorem recolour_merge : recolour k (fun _ : Fin 2 => (0 : Fin 1)) (strut k 0 1) = strut k 0 0 :=
  recolour_strut _ _ _

/-- The algebra is graded by the degree: it is the direct sum of the parts, and degrees add up in
a product. -/
theorem graded_by_degree : DirectSum.IsInternal (degreePart k C) ∧
    ∀ (i j : ℕ) (x y : DiagramSpace k C), x ∈ degreePart k C i → y ∈ degreePart k C j →
      x * y ∈ degreePart k C (i + j) :=
  ⟨DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top BasedSpace.iSupIndep_degreePart
    BasedSpace.iSup_degreePart, fun _ _ _ _ hx hy => SetLike.mul_mem_graded hx hy⟩

end JacobiCategoryDiagramAlgebraSanity

end FiniteTypeFoundations

end
