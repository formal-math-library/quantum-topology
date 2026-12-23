/-
The SO(3) Turaev–Viro state sums of a triangulation in the two parts of the library.
-/
import Canon.Bridge.Proofs.TuraevViro.Boundary
import Canon.Bridge.Proofs.TuraevViro.Gluing
import Canon.TuraevViro.StateSum
import Canon.Other.Proofs.QuantumInvariant.TuraevViro.StateSum

/-!
# Turaev–Viro state sums in the two parts of the library

A triangulation of a 3-manifold by glued tetrahedra is a triangulation of the other part of the library, and
the two have the same SO(3) Turaev–Viro state sum, the unit of the other part of the library being the square
of the Kauffman variable.

## Main results

* `TuraevViro.GluedTetrahedra.toOtherTriangulation`
* `TuraevViro.GluedTetrahedra.turaevViroSO3_eq_other`
-/

noncomputable section

namespace TuraevViro

variable {K : Type*} [Field K]

/-- The quantum integers of a natural number agree in the two parts of the library. -/
theorem qInt_natCast_eq_other (q : Kˣ) (n : ℕ) :
    QuantumGroup.qInt q n = Canon.qInt q n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [QuantumGroup.qInt, Canon.qInt, Canon.qNat]
  · simp [QuantumGroup.qInt, Canon.qInt, Canon.qNat, Int.sign_natCast_of_ne_zero hn.ne']

/-- The quantum factorials agree in the two parts of the library. -/
theorem qFactorial_eq_other (q : Kˣ) (n : ℕ) :
    QuantumGroup.qFactorial q n = Canon.qFactorial q n :=
  Finset.prod_congr rfl fun k _ => by rw [← Nat.cast_add_one, qInt_natCast_eq_other]

/-- The trihedral coefficient of the other part of the library, at the square of the Kauffman variable and
with the colours in the reverse order, is ours. -/
theorem theta_eq_other (A : Kˣ) (i j k : ℕ) :
    theta A i j k = Canon.thetaCoefficient (A ^ 2) k j i := by
  simp only [theta, Canon.thetaCoefficient, qFactorial_eq_other]
  rw [show k + j + i = i + j + k by omega, show k + j - i = j + k - i by omega,
    show j + i - k = i + j - k by omega, show i + k - j = k + i - j by omega]
  ring

/-- The tetrahedral coefficient of the other part of the library at the square of the Kauffman variable is
ours. -/
theorem tet_eq_other (A : Kˣ) (i j k l m n : ℕ) :
    tet A i j k l m n = Canon.tetrahedralCoefficient (A ^ 2) i j k l m n := by
  have hsup : ∀ g : Fin 4 → ℕ, Finset.univ.sup g = max (max (g 0) (g 1)) (max (g 2) (g 3)) :=
    fun g => le_antisymm (Finset.sup_le fun a _ => by fin_cases a <;> simp)
      (max_le (max_le (Finset.le_sup (Finset.mem_univ _)) (Finset.le_sup (Finset.mem_univ _)))
        (max_le (Finset.le_sup (Finset.mem_univ _)) (Finset.le_sup (Finset.mem_univ _))))
  have hinf : ∀ g : Fin 3 → ℕ,
      Finset.univ.inf' Finset.univ_nonempty g = min (min (g 0) (g 1)) (g 2) :=
    fun g => le_antisymm (le_min (le_min (Finset.inf'_le _ (Finset.mem_univ _))
      (Finset.inf'_le _ (Finset.mem_univ _))) (Finset.inf'_le _ (Finset.mem_univ _)))
      (Finset.le_inf' _ _ fun a _ => by fin_cases a <;> simp)
  simp only [tet, Canon.tetrahedralCoefficient, Canon.quantumSixJ, qFactorial_eq_other, hsup, hinf]
  congr 1
  · rw [Finset.prod_comm]
    rfl
  · refine Finset.sum_congr rfl fun z _ => ?_
    simp only [Canon.faceSums, Canon.quadSums, Fin.prod_univ_four, Fin.prod_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring

/-- Admissible triples agree at a level at least two, in any order of the colours. -/
theorem admissible_iff_other {r : ℕ} (hr : 2 ≤ r) (i j k : ℕ) :
    Admissible r i j k ↔ Canon.IsAdmissibleTriple r i j k := by
  simp only [Admissible, Canon.IsAdmissibleTriple, Nat.even_iff]
  omega

namespace GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- A triangulation of a 3-manifold by glued tetrahedra as a triangulation of the other
part of the library. -/
@[reducible]
def toOtherTriangulation (hM : Canon.IsTopologicalManifoldWithBoundary 3 M) :
    Canon.GluedTriangulation M where
  toTetrahedralGluing := T.toOtherGluing
  boundaryHomeomorph := ⟨T.otherSpaceHomeomorph.symm.trans T.homeo, hM,
    T.toOtherGluing.image_truncationTriangles_eq_manifoldBoundary _ hM⟩

variable (hM : Canon.IsTopologicalManifoldWithBoundary 3 M)

/-- The colour of an edge, read through the bijection of edges. -/
theorem colour_comp_otherEdgeEquiv (c : T.toOtherGluing.Edge → ℕ) (t : T.Tet) (a b : Fin 4)
    (h : a ≠ b) : T.colour (c ∘ T.otherEdgeEquiv) t a b h = c (T.toOtherGluing.edge t a b h) :=
  congrArg c (T.otherEdgeEquiv_edge t a b h)

/-- The colours of the four sides of a tetrahedron, read through the bijection of edges. -/
theorem sideColours_comp_otherEdgeEquiv (c : T.toOtherGluing.Edge → ℕ) (t : T.Tet) :
    let e := fun a b (h : a ≠ b) => c (T.toOtherGluing.edge t a b h)
    T.sideColours (c ∘ T.otherEdgeEquiv) (t, 0) =
        (e 1 2 (by decide), e 1 3 (by decide), e 2 3 (by decide)) ∧
      T.sideColours (c ∘ T.otherEdgeEquiv) (t, 1) =
        (e 0 2 (by decide), e 0 3 (by decide), e 2 3 (by decide)) ∧
      T.sideColours (c ∘ T.otherEdgeEquiv) (t, 2) =
        (e 0 1 (by decide), e 0 3 (by decide), e 1 3 (by decide)) ∧
      T.sideColours (c ∘ T.otherEdgeEquiv) (t, 3) =
        (e 0 1 (by decide), e 0 2 (by decide), e 1 2 (by decide)) := by
  simp only [sideColours, colour_comp_otherEdgeEquiv]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Admissible colourings correspond at levels at least two. -/
theorem mem_admissibleColourings_iff_other {r : ℕ} (hr : 2 ≤ r)
    (c : T.toOtherGluing.Edge → ℕ) :
    c ∘ T.otherEdgeEquiv ∈ T.admissibleColourings r ↔
      c ∈ (T.toOtherTriangulation hM).admissibleColorings r := by
  classical
  simp only [admissibleColourings, Canon.GluedTriangulation.admissibleColorings,
    Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Finset.mem_Iic,
    Canon.GluedTriangulation.IsAdmissibleColoring]
  have hb : (∀ e : T.Edge, (c ∘ T.otherEdgeEquiv) e < r - 1) ↔ ∀ e, c e ≤ r - 2 :=
    T.otherEdgeEquiv.forall_congr fun e => by simp only [Function.comp_apply]; omega
  rw [hb]
  refine and_congr_right fun h => ?_
  rw [and_iff_right h]
  refine ⟨fun hc t => ?_, fun hc => ?_⟩
  · obtain ⟨e0, e1, e2, e3⟩ := T.sideColours_comp_otherEdgeEquiv c t
    have h0 := hc (t, 0)
    have h1 := hc (t, 1)
    have h2 := hc (t, 2)
    have h3 := hc (t, 3)
    simp only [e0, e1, e2, e3, admissible_iff_other hr] at h0 h1 h2 h3
    simp only [Canon.IsAdmissibleTriple, Canon.IsAdmissibleSextuple, Nat.even_iff] at h0 h1 h2 h3 ⊢
    omega
  · rintro ⟨t, a⟩
    obtain ⟨e0, e1, e2, e3⟩ := T.sideColours_comp_otherEdgeEquiv c t
    obtain ⟨h1, h2, h3, h4⟩ := hc t
    simp only [Canon.IsAdmissibleTriple, Nat.even_iff] at h1 h2 h3 h4
    fin_cases a <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, e0, e1, e2, e3,
        admissible_iff_other hr, Canon.IsAdmissibleTriple, Nat.even_iff] <;>
      omega

/-- The weight of a colouring in the form of Kauffman and Lins agrees in the two parts of the library. -/
theorem kauffmanLinsWeight_eq_other (A : Kˣ) (c : T.toOtherGluing.Edge → ℕ) :
    T.kauffmanLinsWeight A (c ∘ T.otherEdgeEquiv) =
      (T.toOtherTriangulation hM).spinNetworkTerm (A ^ 2) c := by
  unfold kauffmanLinsWeight Canon.GluedTriangulation.spinNetworkTerm
  congr 1
  · congr 1
    · refine Fintype.prod_equiv T.otherEdgeEquiv _ _ fun e => ?_
      simp only [Function.comp_apply, Canon.GluedTriangulation.edgeWeight, Canon.colorWeight]
      rw [← qInt_natCast_eq_other]
      push_cast
      rfl
    · refine Finset.prod_congr rfl fun t _ => ?_
      simp only [colour_comp_otherEdgeEquiv, tet_eq_other]
      rfl
  · refine Fintype.prod_equiv T.otherFaceEquiv _ _ fun f => ?_
    simp only [sideColours, colour_comp_otherEdgeEquiv, theta_eq_other]
    rfl

/-- The SO(3) state sum at the Kauffman variable `A` is that of the other part of the library at `A²`, at
levels at least two. -/
theorem turaevViroSO3_eq_other {r : ℕ} (hr : 2 ≤ r) (A : ℂˣ) :
    T.turaevViroSO3 r A = (T.toOtherTriangulation hM).so3TuraevViroSum r (A ^ 2) := by
  unfold turaevViroSO3 Canon.GluedTriangulation.so3TuraevViroSum
  congr 1
  · rw [Canon.GluedTriangulation.numInteriorVertices, ← Nat.card_congr T.otherVertexEquiv, pow_mul]
    congr 1
    rw [Canon.so3TuraevViroEta, div_pow, mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
      Real.sq_sqrt (Nat.cast_nonneg r)]
    simp
  · refine Finset.sum_nbij' (fun c => c ∘ T.otherEdgeEquiv.symm) (fun c => c ∘ T.otherEdgeEquiv)
      ?_ ?_ (fun c _ => by funext e; simp) (fun c _ => by funext e; simp) fun c hc => ?_
    · intro c hc
      simp only [Finset.mem_filter, Canon.GluedTriangulation.so3AdmissibleColorings] at hc ⊢
      refine ⟨(T.mem_admissibleColourings_iff_other hM hr _).1 ?_, fun e => hc.2 _⟩
      simpa [Function.comp_assoc] using hc.1
    · intro c hc
      simp only [Finset.mem_filter, Canon.GluedTriangulation.so3AdmissibleColorings] at hc ⊢
      exact ⟨(T.mem_admissibleColourings_iff_other hM hr c).2 hc.1, fun e => hc.2 _⟩
    · rw [← T.kauffmanLinsWeight_eq_other hM, Function.comp_assoc, Equiv.symm_comp_self,
        Function.comp_id]

end GluedTetrahedra

end TuraevViro

end
