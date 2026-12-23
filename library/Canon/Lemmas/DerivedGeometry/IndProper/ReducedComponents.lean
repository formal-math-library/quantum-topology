import Canon.DerivedGeometry.DG.ModuleObjects
import Canon.DerivedGeometry.DeRham
import Canon.Lemmas.DerivedGeometry.DG.AlgebraEdgeMap
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedHomology

/-!
# The reduced components of a semifree algebra

The animated algebra of a semifree algebra `R` has as reduced algebra of components the quotient
of the cycles of degree zero by the cycles with a power that bounds, naturally in `R`.

## Main definitions and results

* `DerivedGeometry.reducedComponents R`, with `DerivedGeometry.toReducedComponents R`;
* `DerivedGeometry.toReducedComponents_eq_zero_iff`: the kernel;
* `DerivedGeometry.exists_reducedPiZero_algebraEdge`: naturality.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The reduction of a chain of two algebras with given ends, on the classes of given maps to
the ends. -/
theorem exists_nilradicalReduction_mk₁ (c : ComposableArrows (CommAlgCat.{u} k) 1)
    {A A' : CommAlgCat.{u} k} (h₀ : A = c.obj 0) (h₁ : A' = c.obj 1) {Z Z' : Type u} [CommRing Z]
    [Algebra k Z] [CommRing Z'] [Algebra k Z'] (p : Z →ₐ[k] A) (p' : Z' →ₐ[k] A')
    (p₀ : Z →ₐ[k] c.obj 0) (p₁ : Z' →ₐ[k] c.obj 1) (ψ : Z → Z')
    (hp : ∀ x, HEq (p₀ x) (p x) ∧ HEq (p₁ (ψ x)) (p' (ψ x)))
    (hc : ∀ x, (c.map (homOfLE (Fin.zero_le (1 : Fin 2)))).hom (p₀ x) = p₁ (ψ x)) :
    ∃ g : (CommAlgCat.nilradicalReduction k).obj A ⟶ (CommAlgCat.nilradicalReduction k).obj A',
      (nerveMap (CommAlgCat.nilradicalReduction k)).app (op ⦋1⦌) c = ComposableArrows.mk₁ g ∧
        ∀ x, g.hom ((Ideal.Quotient.mkₐ k (nilradical A)).comp p x) =
          (Ideal.Quotient.mkₐ k (nilradical A')).comp p' (ψ x) := by
  subst h₀ h₁
  refine ⟨(CommAlgCat.nilradicalReduction k).map (c.map (homOfLE (Fin.zero_le (1 : Fin 2)))),
    ComposableArrows.ext₁ rfl rfl ?_, fun x => ?_⟩
  · simp
    rfl
  · exact congrArg (Ideal.Quotient.mk (nilradical (c.obj 1)))
      (((congrArg _ (eq_of_heq (hp x).1).symm).trans (hc x)).trans (eq_of_heq (hp x).2))

/-- The objects at the vertices of an edge of a nerve are read at the vertices. -/
theorem obj_app_of_edge {A B : SSet.{u + 1}} {C : Type (u + 1)} [Category.{u} C] (f : A ⟶ B)
    (g : B ⟶ nerve C) {v w : A _⦋0⦌} (e : SSet.Edge v w) :
    (g.app (op ⦋0⦌) (f.app (op ⦋0⦌) v) : ComposableArrows C 0).obj 0 =
        (g.app (op ⦋1⦌) (f.app (op ⦋1⦌) e.edge) : ComposableArrows C 1).obj 0 ∧
      (g.app (op ⦋0⦌) (f.app (op ⦋0⦌) w) : ComposableArrows C 0).obj 0 =
        (g.app (op ⦋1⦌) (f.app (op ⦋1⦌) e.edge) : ComposableArrows C 1).obj 1 := by
  obtain ⟨e, rfl, rfl⟩ := e
  exact ⟨congrArg (fun t : ComposableArrows C 0 => t.obj 0)
      (SSet.δ_naturality_apply (f ≫ g) 1 e),
    congrArg (fun t : ComposableArrows C 0 => t.obj 0) (SSet.δ_naturality_apply (f ≫ g) 0 e)⟩

/-- The ends of an edge, for the chains that a map to a nerve gives. -/
private theorem obj_chain_of_edge {A B : SSet.{u + 1}} {C : Type (u + 1)} [Category.{u} C]
    (f : A ⟶ B) (g : B ⟶ nerve C)
    (P : ∀ {m : SimplexCategoryᵒᵖ}, B.obj m → ComposableArrows C m.unop.len)
    (hP : ∀ {m : SimplexCategoryᵒᵖ} (x : B.obj m), P x = g.app m x) {v w : A _⦋0⦌}
    (e : SSet.Edge v w) :
    (P (f.app _ v)).obj 0 = (P (f.app _ e.edge)).obj (0 : Fin 2) ∧
      (P (f.app _ w)).obj 0 = (P (f.app _ e.edge)).obj (1 : Fin 2) := by
  rw [hP, hP, hP]
  exact obj_app_of_edge f g e

/-- `exists_nilradicalReduction_mk₁` for a simplex of dimension one. -/
private theorem exists_nilradicalReduction_edge
    (c : ComposableArrows (CommAlgCat.{u} k) (op ⦋1⦌).unop.len) {A A' : CommAlgCat.{u} k}
    (h₀ : A = c.obj (0 : Fin 2)) (h₁ : A' = c.obj (1 : Fin 2)) {Z Z' : Type u} [CommRing Z]
    [Algebra k Z] [CommRing Z'] [Algebra k Z'] (p : Z →ₐ[k] A) (p' : Z' →ₐ[k] A')
    (p₀ : Z →ₐ[k] c.obj (0 : Fin 2)) (p₁ : Z' →ₐ[k] c.obj (1 : Fin 2)) (ψ : Z → Z')
    (hp : ∀ x, HEq (p₀ x) (p x) ∧ HEq (p₁ (ψ x)) (p' (ψ x)))
    (hc : ∀ x, (c.map (homOfLE (Fin.zero_le (1 : Fin 2)))).hom (p₀ x) = p₁ (ψ x)) :
    ∃ g : (CommAlgCat.nilradicalReduction k).obj A ⟶ (CommAlgCat.nilradicalReduction k).obj A',
      (nerveMap (CommAlgCat.nilradicalReduction k)).app (op ⦋1⦌) c = ComposableArrows.mk₁ g ∧
        ∀ x, g.hom ((Ideal.Quotient.mkₐ k (nilradical A)).comp p x) =
          (Ideal.Quotient.mkₐ k (nilradical A')).comp p' (ψ x) :=
  exists_nilradicalReduction_mk₁ c h₀ h₁ p p' p₀ p₁ ψ hp hc

variable [Algebra ℚ k] (R : {R : CommDGAlgCat.{u} k // IsSemifree R})

/-- The reduced algebra of components of a semifree algebra. -/
abbrev reducedComponents : CommAlgCat.{u} k :=
  (CommAlgCat.nilradicalReduction k).obj
    ((animatedAlgebras.piZeroChain ((toAnimated k).app _ (algebraVertex R))).obj 0)

instance : IsReduced (reducedComponents R) :=
  (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical _)

/-- The class of a cycle of degree zero in the reduced components. -/
def toReducedComponents : CommDGAlgCat.zeroCycles R.1 →ₐ[k] reducedComponents R :=
  (Ideal.Quotient.mkₐ k (nilradical
    ((animatedAlgebras.piZeroChain ((toAnimated k).app _ (algebraVertex R))).obj 0))).comp
    (piZeroClass (algebraVertex R) 0)

omit [Algebra ℚ k] in
theorem surjective_toReducedComponents : Function.Surjective (toReducedComponents R) :=
  Ideal.Quotient.mk_surjective.comp (surjective_piZeroClass (algebraVertex R) 0)

/-- A cycle of degree zero is zero in the reduced components exactly when a power of it bounds. -/
theorem toReducedComponents_eq_zero_iff (x : CommDGAlgCat.zeroCycles R.1) :
    toReducedComponents R x = 0 ↔
      ∃ N : ℕ, ∃ b ∈ R.1.obj.deg 1, R.1.obj.d b = (x ^ N).1 := by
  refine Ideal.Quotient.eq_zero_iff_mem.trans (mem_nilradical.trans (exists_congr fun N => ?_))
  rw [← map_pow]
  exact piZeroClass_eq_zero_iff (algebraVertex R) 0 (x ^ N)

/-- Cycles of degree zero have one class in the reduced components when their difference
bounds. -/
theorem toReducedComponents_eq_of_d_eq {x y : CommDGAlgCat.zeroCycles R.1} {b : R.1.obj.carrier}
    (hb : b ∈ R.1.obj.deg 1) (h : R.1.obj.d b = x.1 - y.1) :
    toReducedComponents R x = toReducedComponents R y := by
  rw [← sub_eq_zero, ← map_sub, toReducedComponents_eq_zero_iff]
  exact ⟨1, b, hb, by rw [pow_one]; exact h⟩

variable {R} {S : {R : CommDGAlgCat.{u} k // IsSemifree R}} (φ : R.1 ⟶ S.1)

omit [Algebra ℚ k] in
/-- The component of a cycle at an end of the edge of a map is its component at the vertex. -/
theorem piZeroClass_algebraEdge_heq (x : CommDGAlgCat.zeroCycles R.1)
    (y : CommDGAlgCat.zeroCycles S.1) :
    HEq (piZeroClass (algebraEdge φ).edge (0 : Fin 2) x) (piZeroClass (algebraVertex R) 0 x) ∧
      HEq (piZeroClass (algebraEdge φ).edge (1 : Fin 2) y)
        (piZeroClass (algebraVertex S) 0 y) :=
  ⟨heq_of_eq ((piZeroClass_apply (algebraEdge φ).edge (0 : Fin 2) x).trans
      (piZeroClass_apply (algebraVertex R) 0 x).symm),
    heq_of_eq ((piZeroClass_apply (algebraEdge φ).edge (1 : Fin 2) y).trans
      (piZeroClass_apply (algebraVertex S) 0 y).symm)⟩

omit [Algebra ℚ k] in
/-- The map of components of the edge of a map is the map on cycles. -/
theorem piZeroClass_algebraEdge_map (x : CommDGAlgCat.zeroCycles R.1) :
    ((animatedAlgebras.piZeroChain ((toAnimated k).app _ (algebraEdge φ).edge)).map
      (homOfLE (Fin.zero_le (1 : Fin 2)))).hom (piZeroClass (algebraEdge φ).edge (0 : Fin 2) x) =
      piZeroClass (algebraEdge φ).edge (1 : Fin 2) (CommDGAlgCat.zeroCyclesMap φ x) :=
  (piZeroChain_map_piZeroClass (algebraEdge φ).edge (Fin.zero_le (1 : Fin 2)) x).trans
    (congrArg (fun ψ : R.1 ⟶ S.1 => piZeroClass (algebraEdge φ).edge (1 : Fin 2)
      (CommDGAlgCat.zeroCyclesMap ψ x)) (simplexMap_algebraEdge φ))

set_option maxHeartbeats 800000 in
-- the algebras of components of the animated algebras unfold to chains of models
omit [Algebra ℚ k] in
/-- The reduced components of the edge of a map are the edge of its map of reduced components. -/
theorem exists_reducedPiZero_algebraEdge : ∃ g : reducedComponents R ⟶ reducedComponents S,
    (animatedAlgebras.reducedPiZero k).app _ ((toAnimated k).app _ (algebraEdge φ).edge) =
        ComposableArrows.mk₁ g ∧
      ∀ x, g.hom (toReducedComponents R x) =
        toReducedComponents S (CommDGAlgCat.zeroCyclesMap φ x) :=
  have h := obj_chain_of_edge (toAnimated k) (animatedAlgebras.piZero k)
    animatedAlgebras.piZeroChain (fun _ => rfl) (algebraEdge φ)
  exists_nilradicalReduction_edge
    (animatedAlgebras.piZeroChain ((toAnimated k).app _ (algebraEdge φ).edge)) h.1 h.2
    (piZeroClass (algebraVertex R) 0) (piZeroClass (algebraVertex S) 0)
    (piZeroClass (algebraEdge φ).edge (0 : Fin 2)) (piZeroClass (algebraEdge φ).edge (1 : Fin 2))
    (CommDGAlgCat.zeroCyclesMap φ) (fun x => piZeroClass_algebraEdge_heq φ x _)
    (piZeroClass_algebraEdge_map φ)

end DerivedGeometry

end
