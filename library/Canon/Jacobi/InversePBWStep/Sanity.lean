import Canon.Jacobi.InversePBWStep
import Canon.Jacobi.Telescoping.Sanity
import Canon.Lemmas.Jacobi.PBW.DeleteLine
import Canon.Lemmas.Jacobi.PBW.LineWeight
import Canon.Lemmas.Jacobi.VertexFree

/-!
# Tests for the inductive step of the inverse of the Poincaré–Birkhoff–Witt map

Throughout, `σ_n` is a linear map on the combinations of the diagrams with at most `n` external
vertices and `σ_{n+1}` is the map that the step makes from it.

* The map `σ_{n+1}` extends `σ_n`, and on a diagram with exactly `n + 1` external vertices it
  is given by the formula of the definition.
* A map on the diagrams up to isomorphism, pulled back to the combinations of presentations,
  is fed with the telescoping map, and the step takes equal values on two presentations of one
  diagram.
* The choice of the words is harmless. If `σ_n` vanishes on the relations between diagrams on
  a directed line in which no diagram has more than `n` external vertices, then `Λ_D(π)` is the
  same for all words that present `π`, and the formula holds with any presentations.
* Under the same hypothesis `σ_{n+1}` satisfies the STU relation between diagrams with `n + 1`
  external vertices, `σ_{n+1}(D) - σ_{n+1}(U_i D) = σ_n(S_i D)`; more generally
  `σ_{n+1}(π D) = σ_{n+1}(D) - Λ_D(π)`; and the values of `σ_{n+1}` on the `(n + 1)!` diagrams
  `π D` add up to the Chinese character `D^CC`. These three properties and the extension
  property determine `σ_{n+1}`.
* Without the hypothesis the value on the telescoping map depends on the word: for the map
  that sends every diagram to the strut, the word `U_1 U_1` and the empty word give different
  values, and the formula does not hold for every choice of presentations.
* The first steps. From `σ_0`, deleting the line of the diagrams without external vertices,
  the step makes `σ_1`, deleting the line of the diagrams with at most one external vertex, and
  `σ_2` sends the chord to half the strut; the values of `σ_2` on a diagram with two external
  vertices and on the diagram with the two vertices exchanged add up to its Chinese character.
* The property (Σ1) of the source, `σ_{n+1}(χ(C)) = C` for a Chinese character `C` with `n + 1`
  external vertices, where `χ(C)` is the sum of the `(n + 1)!` diagrams that place the external
  vertices of `C` on the line: in general, and on the strut, where `χ` gives the chord and the
  chord with its ends exchanged, each of which `σ_2` sends to half the strut. On the average of
  the two, in place of their sum, the value is half the strut.
-/

noncomputable section

namespace Jacobi

namespace InversePBWStepSanity

open TangleSpace TangleDiagram Finsupp SmallDiagram

section general

variable {k : Type*} [Field k] [CharZero k] {n : ℕ}
  (σ : formalLegsLE k n →ₗ[k] OpenSpace k)

/-- The fixed word `U_π` presents the permutation `π`: the product of the transpositions
`(i, i + 1)` of its letters is `π`. -/
theorem placePerm_adjacentWord (π : Equiv.Perm (Fin (n + 1))) :
    placePerm (adjacentWord π).toList = π :=
  (exists_placePerm_eq π).choose_spec

omit [CharZero k] in
/-- The combinations of diagrams with at most `n` external vertices are combinations of
diagrams with at most `n + 1`. -/
theorem formalLegsLE_le_succ : formalLegsLE k n ≤ formalLegsLE k (n + 1) :=
  Submodule.span_mono (by
    rintro _ ⟨D, hD, rfl⟩
    exact ⟨D, Nat.le_succ_of_le hD, rfl⟩)

/-- On a diagram with fewer than `n + 1` external vertices, `σ_{n+1}` is `σ_n`. -/
theorem inversePBWStep_of_numLegs_le (D : TangleDiagram Unit) (h : D.numLegs () ≤ n) :
    inversePBWStep k n σ ⟨single D 1, single_mem_formalLegsLE (Nat.le_succ_of_le h)⟩ =
      σ ⟨single D 1, single_mem_formalLegsLE h⟩ := by
  change Finsupp.linearCombination k (inversePBWValue k σ) (single D 1) = _
  rw [Finsupp.linearCombination_single, one_smul, inversePBWValue,
    dif_neg (Nat.ne_of_lt (Nat.lt_succ_of_le h)), dif_pos h]

/-- The map `σ_{n+1}` extends `σ_n`: on the combinations of diagrams with at most `n` external
vertices the two agree. -/
theorem inversePBWStep_comp_inclusion :
    (inversePBWStep k n σ).comp (Submodule.inclusion formalLegsLE_le_succ) = σ := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨x, hx⟩ := x
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨D, hD, rfl⟩ := h
    exact inversePBWStep_of_numLegs_le σ D hD
  | zero => exact (map_zero _).trans (map_zero σ).symm
  | add x y hx hy ihx ihy =>
    have e : (⟨x + y, Submodule.add_mem _ hx hy⟩ : formalLegsLE k n) =
        ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [e, map_add, ihx, ihy, map_add]
  | smul a x hx ih =>
    have e : (⟨a • x, Submodule.smul_mem _ a hx⟩ : formalLegsLE k n) = a • ⟨x, hx⟩ := rfl
    rw [e, map_smul, ih, map_smul]

/-- On a diagram `D` with exactly `n + 1` external vertices, `σ_{n+1}(D)` is
`(1/(n+1)!) (D^CC + ∑_π σ_n(Γ_D(U_π)))` for the fixed words `U_π`. -/
theorem inversePBWStep_of_numLegs_eq (D : TangleDiagram Unit) (h : D.numLegs () = n + 1) :
    inversePBWStep k n σ ⟨single D 1, single_mem_formalLegsLE h.le⟩ =
      ((n + 1).factorial : k)⁻¹ • (of k (fun _ : Unit => SiteKind.asterisk) D +
        ∑ π : Equiv.Perm (Fin (n + 1)), σ
            ⟨telescope k D ((adjacentWord π).toList.map Fin.val), telescope_mem k D h _⟩) := by
  change Finsupp.linearCombination k (inversePBWValue k σ) (single D 1) = _
  rw [Finsupp.linearCombination_single, one_smul, inversePBWValue, dif_pos h]

/-- Reading every presentation of a diagram as the diagram on the line that it presents. -/
def classMap (k : Type*) [Field k] (n : ℕ) :
    formalLegsLE k n →ₗ[k] externalVertexFiltration k SiteKind.interval n :=
  ((Finsupp.lmapDomain k k (DiagramClass.mk SiteKind.interval)).domRestrict _).codRestrict _
    (mapDomain_mk_mem k)

/-- The sums that the step feeds to `σ_n` present the values of the telescoping map: if `σ_n`
comes from a linear map `τ` on the diagrams up to isomorphism, its value on the sum of a word is
`τ(Γ_D(U))`. -/
theorem comp_classMap_apply_telescope
    (τ : externalVertexFiltration k SiteKind.interval n →ₗ[k] OpenSpace k)
    (D : TangleDiagram Unit) (h : D.numLegs () = n + 1) (U : FreeMonoid (Fin n)) :
    τ.comp (classMap k n) ⟨telescope k D (U.toList.map Fin.val), telescope_mem k D h _⟩ =
      τ (telescopingMap k D h U) :=
  rfl

/-- If `σ_n` comes from a linear map on the diagrams up to isomorphism, then `σ_{n+1}` takes
equal values on two presentations of one diagram with `n + 1` external vertices. -/
theorem inversePBWStep_comp_classMap_eq_of_iso
    (τ : externalVertexFiltration k SiteKind.interval n →ₗ[k] OpenSpace k)
    {D E : TangleDiagram Unit} (h : Iso (fun _ => SiteKind.interval) D E)
    (hD : D.numLegs () = n + 1) (hE : E.numLegs () = n + 1) :
    inversePBWStep k n (τ.comp (classMap k n)) ⟨single D 1, single_mem_formalLegsLE hD.le⟩ =
      inversePBWStep k n (τ.comp (classMap k n))
        ⟨single E 1, single_mem_formalLegsLE hE.le⟩ := by
  have hof : of k (fun _ : Unit => SiteKind.asterisk) D =
      of k (fun _ : Unit => SiteKind.asterisk) E := by
    obtain ⟨f, g, hgraph, hlegs⟩ := h
    exact (of_iso ⟨f, g, hgraph, fun s => by
      rw [show E.legs s = (D.legs s).map g from hlegs s]
      exact List.Perm.refl _⟩).symm
  rw [inversePBWStep_of_numLegs_eq _ D hD, inversePBWStep_of_numLegs_eq _ E hE, hof]
  congr 2
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [comp_classMap_apply_telescope τ D hD, comp_classMap_apply_telescope τ E hE,
    TelescopingSanity.telescopingMap_eq_of_iso k h hD hE]

/-- `Λ_D(π)` is well defined: if `σ_n` vanishes on the relations between diagrams on a directed
line (AS, IHX, STU, and the identification of isomorphic diagrams) in which no diagram has more
than `n` external vertices, then its value on the telescoping map of a diagram with `n + 1`
external vertices is the same at any two words that present the same permutation. -/
theorem apply_telescopingMap_eq_of_placePerm_eq
    (hσ : ∀ x (hx : x ∈ formalLegsLE k n),
      x ∈ TangleSpace.relators k (fun _ : Unit => SiteKind.interval) → σ ⟨x, hx⟩ = 0)
    (D : TangleDiagram Unit) (h : D.numLegs () = n + 1) (U U' : FreeMonoid (Fin n))
    (hU : placePerm U.toList = placePerm U'.toList) :
    σ ⟨telescope k D (U.toList.map Fin.val), telescope_mem k D h _⟩ = σ
        ⟨telescope k D (U'.toList.map Fin.val), telescope_mem k D h _⟩ :=
  apply_telescope_eq_of_placePerm_eq σ hσ D h U.toList U'.toList hU

/-- The choice of the words `U_π` is harmless: if `σ_n` vanishes on the relations between
diagrams on a directed line in which no diagram has more than `n` external vertices, then
`σ_{n+1}(D) = (1/(n+1)!) (D^CC + ∑_π σ_n(Γ_D(U_π)))` for every choice of words `U_π` that
present the permutations `π`. -/
theorem inversePBWStep_of_presentations
    (hσ : ∀ x (hx : x ∈ formalLegsLE k n),
      x ∈ TangleSpace.relators k (fun _ : Unit => SiteKind.interval) → σ ⟨x, hx⟩ = 0)
    (D : TangleDiagram Unit) (h : D.numLegs () = n + 1)
    (U : Equiv.Perm (Fin (n + 1)) → FreeMonoid (Fin n))
    (hU : ∀ π, placePerm (U π).toList = π) :
    inversePBWStep k n σ ⟨single D 1, single_mem_formalLegsLE h.le⟩ =
      ((n + 1).factorial : k)⁻¹ • (of k (fun _ : Unit => SiteKind.asterisk) D +
        ∑ π : Equiv.Perm (Fin (n + 1)), σ
            ⟨telescope k D ((U π).toList.map Fin.val), telescope_mem k D h _⟩) := by
  rw [inversePBWStep_of_numLegs_eq σ D h]
  congr 2
  exact Finset.sum_congr rfl fun π _ => apply_telescopingMap_eq_of_placePerm_eq σ hσ D h _ _
    ((placePerm_adjacentWord π).trans (hU π).symm)

/-- The map `σ_{n+1}` satisfies the STU relation between diagrams with `n + 1` external
vertices: if `σ_n` vanishes on the relations in which no diagram has more than `n` external
vertices, then `σ_{n+1}(D) - σ_{n+1}(U_i D) = σ_n(S_i D)` for a diagram `D` with `n + 1` external
vertices, where `U_i D` has the vertices at the places `i` and `i + 1` exchanged and `S_i D` has
them merged. -/
theorem inversePBWStep_sub_swapAt
    (hσ : ∀ x (hx : x ∈ formalLegsLE k n),
      x ∈ TangleSpace.relators k (fun _ : Unit => SiteKind.interval) → σ ⟨x, hx⟩ = 0)
    (D : TangleDiagram Unit) (h : D.numLegs () = n + 1) (i : Fin n) :
    inversePBWStep k n σ ⟨single D 1, single_mem_formalLegsLE h.le⟩ -
        inversePBWStep k n σ ⟨single (D.swapAt i) 1,
          single_mem_formalLegsLE ((D.numLegs_swapAt i).trans h).le⟩ =
      σ ⟨single (D.fuseAt i) 1, single_mem_formalLegsLE (numLegs_fuseAt_le h i)⟩ := by
  have h' : (D.swapAt i).numLegs () = n + 1 := (D.numLegs_swapAt i).trans h
  have hsum : ∑ π : Equiv.Perm (Fin (n + 1)),
      σ
          ⟨telescope k (D.swapAt i) ((adjacentWord π).toList.map Fin.val),
            telescope_mem k (D.swapAt i) h' _⟩ =
      ∑ π : Equiv.Perm (Fin (n + 1)), σ
          ⟨telescope k D ((adjacentWord π).toList.map Fin.val), telescope_mem k D h _⟩ -
        (n + 1).factorial •
          σ ⟨single (D.fuseAt i) 1, single_mem_formalLegsLE (numLegs_fuseAt_le h i)⟩ :=
    sum_apply_telescope_swapAt σ hσ D h i (fun π => (adjacentWord π).toList)
      (fun π => (adjacentWord π).toList) placePerm_adjacentWord placePerm_adjacentWord
  have hfact : ((n + 1).factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [inversePBWStep_of_numLegs_eq σ D h, inversePBWStep_of_numLegs_eq σ (D.swapAt i) h',
    ← smul_sub, of_swapAt_asterisk, hsum, add_sub_add_left_eq_sub, sub_sub_cancel,
    ← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ hfact, one_smul]

/-- The values of `σ_{n+1}` on the reorderings of a diagram: if `σ_n` vanishes on the relations
in which no diagram has more than `n` external vertices, then for a diagram `D` with `n + 1`
external vertices and a word `U` that presents the permutation `π`,
`σ_{n+1}(π D) = σ_{n+1}(D) - σ_n(Γ_D(U))`, where `π D` is the image of `D` under the word. -/
theorem inversePBWStep_actWord
    (hσ : ∀ x (hx : x ∈ formalLegsLE k n),
      x ∈ TangleSpace.relators k (fun _ : Unit => SiteKind.interval) → σ ⟨x, hx⟩ = 0)
    (D : TangleDiagram Unit) (h : D.numLegs () = n + 1) (U : FreeMonoid (Fin n)) :
    inversePBWStep k n σ ⟨single (D.actWord (U.toList.map Fin.val)) 1,
        single_mem_formalLegsLE ((D.numLegs_actWord _).trans h).le⟩ =
      inversePBWStep k n σ ⟨single D 1, single_mem_formalLegsLE h.le⟩ -
        σ ⟨telescope k D (U.toList.map Fin.val), telescope_mem k D h _⟩ :=
  apply_actWord_of_stu σ (inversePBWStep k n σ) (inversePBWStep_sub_swapAt σ hσ) D h U.toList

/-- The values of `σ_{n+1}` on all the reorderings of a diagram add up to its Chinese
character: if `σ_n` vanishes on the relations in which no diagram has more than `n` external
vertices, then for a diagram `D` with `n + 1` external vertices and words `U_π` that present the
permutations `π`, `∑_π σ_{n+1}(π D) = D^CC`, where `π D` is the image of `D` under `U_π`. So
`σ_{n+1}` inverts, on the Chinese characters with exactly `n + 1` external vertices, the map
that places the external vertices on the line in all orders. -/
theorem sum_inversePBWStep_actWord
    (hσ : ∀ x (hx : x ∈ formalLegsLE k n),
      x ∈ TangleSpace.relators k (fun _ : Unit => SiteKind.interval) → σ ⟨x, hx⟩ = 0)
    (D : TangleDiagram Unit) (h : D.numLegs () = n + 1)
    (U : Equiv.Perm (Fin (n + 1)) → FreeMonoid (Fin n))
    (hU : ∀ π, placePerm (U π).toList = π) :
    ∑ π : Equiv.Perm (Fin (n + 1)),
        inversePBWStep k n σ ⟨single (D.actWord ((U π).toList.map Fin.val)) 1,
          single_mem_formalLegsLE ((D.numLegs_actWord _).trans h).le⟩ =
      of k (fun _ : Unit => SiteKind.asterisk) D := by
  have hfact : ((n + 1).factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [Finset.sum_congr rfl fun π _ => inversePBWStep_actWord σ hσ D h (U π),
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, inversePBWStep_of_presentations σ hσ D h U hU,
    ← Nat.cast_smul_eq_nsmul k, smul_smul, mul_inv_cancel₀ hfact, one_smul, add_sub_cancel_right]

/-- The property (Σ1) for the Chinese characters with exactly `n + 1` external vertices. The map
`χ` of the source sends the character `D^CC` of a diagram `D` with `n + 1` external vertices to
the sum, not the average, of the `(n + 1)!` diagrams `π D` that place its external vertices on
the line in all orders. If `σ_n` vanishes on the relations in which no diagram has more than `n`
external vertices, then `σ_{n+1}(χ(D^CC)) = D^CC`: the map `σ_{n+1}` inverts `χ` on these
characters. Here `π D` is the image of `D` under a word `U_π` that presents `π`. -/
theorem inversePBWStep_sum_actWord
    (hσ : ∀ x (hx : x ∈ formalLegsLE k n),
      x ∈ TangleSpace.relators k (fun _ : Unit => SiteKind.interval) → σ ⟨x, hx⟩ = 0)
    (D : TangleDiagram Unit) (h : D.numLegs () = n + 1)
    (U : Equiv.Perm (Fin (n + 1)) → FreeMonoid (Fin n))
    (hU : ∀ π, placePerm (U π).toList = π) :
    inversePBWStep k n σ (∑ π : Equiv.Perm (Fin (n + 1)),
        ⟨single (D.actWord ((U π).toList.map Fin.val)) 1,
          single_mem_formalLegsLE ((D.numLegs_actWord _).trans h).le⟩) =
      of k (fun _ : Unit => SiteKind.asterisk) D := by
  rw [map_sum]
  exact sum_inversePBWStep_actWord σ hσ D h U hU

/-- The properties above determine the step. A linear map `τ` on the combinations of the
diagrams with at most `n + 1` external vertices is `σ_{n+1}` as soon as it extends `σ_n`, it
satisfies the STU relation between diagrams with `n + 1` external vertices,
`τ(D) - τ(U_i D) = σ_n(S_i D)`, and its values on the reorderings `π D` of every such diagram,
by the fixed words `U_π`, add up to the Chinese character `D^CC`. -/
theorem eq_inversePBWStep (τ : formalLegsLE k (n + 1) →ₗ[k] OpenSpace k)
    (hext : τ.comp (Submodule.inclusion formalLegsLE_le_succ) = σ)
    (hstu : ∀ (D : TangleDiagram Unit) (h : D.numLegs () = n + 1) (i : Fin n),
      τ ⟨single D 1, single_mem_formalLegsLE h.le⟩ -
          τ ⟨single (D.swapAt i) 1,
            single_mem_formalLegsLE ((D.numLegs_swapAt i).trans h).le⟩ =
        σ ⟨single (D.fuseAt i) 1, single_mem_formalLegsLE (numLegs_fuseAt_le h i)⟩)
    (hsum : ∀ (D : TangleDiagram Unit) (h : D.numLegs () = n + 1),
      ∑ π : Equiv.Perm (Fin (n + 1)),
          τ ⟨single (D.actWord ((adjacentWord π).toList.map Fin.val)) 1,
            single_mem_formalLegsLE ((D.numLegs_actWord _).trans h).le⟩ =
        of k (fun _ : Unit => SiteKind.asterisk) D) :
    τ = inversePBWStep k n σ := by
  have hfact : ((n + 1).factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  refine LinearMap.ext fun x => ?_
  obtain ⟨x, hx⟩ := x
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨D, hD, rfl⟩ := h
    rcases Nat.lt_or_eq_of_le hD with hlt | heq
    · have hle : D.numLegs () ≤ n := Nat.lt_succ_iff.mp hlt
      exact (LinearMap.congr_fun hext ⟨single D 1, single_mem_formalLegsLE hle⟩).trans
        (inversePBWStep_of_numLegs_le σ D hle).symm
    · have h1 := hsum D heq
      rw [Finset.sum_congr rfl fun π _ =>
          apply_actWord_of_stu σ τ hstu D heq (adjacentWord π).toList,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin, sub_eq_iff_eq_add, ← Nat.cast_smul_eq_nsmul k] at h1
      have h2 : ((n + 1).factorial : k) • τ ⟨single D 1, single_mem_formalLegsLE heq.le⟩ =
          of k (fun _ : Unit => SiteKind.asterisk) D +
            ∑ π : Equiv.Perm (Fin (n + 1)), σ
                ⟨telescope k D ((adjacentWord π).toList.map Fin.val), telescope_mem k D heq _⟩ := h1
      rw [inversePBWStep_of_numLegs_eq σ D heq, ← h2, smul_smul, inv_mul_cancel₀ hfact, one_smul]
  | zero => exact (map_zero τ).trans (map_zero _).symm
  | add x y hx hy ihx ihy =>
    have e : (⟨x + y, Submodule.add_mem _ hx hy⟩ : formalLegsLE k (n + 1)) =
        ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [e, map_add, ihx, ihy, map_add]
  | smul a x hx ih =>
    have e : (⟨a • x, Submodule.smul_mem _ a hx⟩ : formalLegsLE k (n + 1)) =
        a • ⟨x, hx⟩ := rfl
    rw [e, map_smul, ih, map_smul]

end general

section dependence

/-- Words that present the two permutations of two places: the empty word and the letter
`U_1`. -/
theorem placePerm_ite (π : Equiv.Perm (Fin 2)) :
    placePerm (if π = 1 then (1 : FreeMonoid (Fin 1)) else FreeMonoid.of 0).toList = π := by
  rcases perm_fin_two_eq π with rfl | rfl
  · rw [if_pos rfl]
    rfl
  · rw [if_neg (by decide)]
    exact mul_one _

/-- Other words that present the two permutations of two places: the word `U_1 U_1` and the
letter `U_1`. -/
theorem placePerm_ite_sq (π : Equiv.Perm (Fin 2)) :
    placePerm (if π = 1 then FreeMonoid.of (0 : Fin 1) * FreeMonoid.of 0
      else FreeMonoid.of 0).toList = π := by
  rcases perm_fin_two_eq π with rfl | rfl
  · rw [if_pos rfl]
    change placePerm [(0 : Fin 1), 0] = 1
    rw [placePerm_cons, placePerm_cons, placePerm_nil, mul_one, Equiv.swap_mul_self]
  · rw [if_neg (by decide)]
    exact mul_one _

variable (k : Type*) [Field k]

/-- The linear map that sends every diagram with at most one external vertex to the strut. -/
def toStrut : formalLegsLE k 1 →ₗ[k] OpenSpace k :=
  (Finsupp.linearCombination k
    fun _ : TangleDiagram Unit => of k (fun _ : Unit => SiteKind.asterisk) strut).domRestrict
    (formalLegsLE k 1)

/-- Without the hypothesis on `σ_n`, the value on the telescoping map depends on the word: the
word `U_1 U_1` presents the identity, as the empty word does, but the map that sends every
diagram to the strut takes the telescoping map of the chord at `U_1 U_1` to twice the strut and
at the empty word to zero. -/
theorem toStrut_telescopingMap_ne [CharZero k] :
    placePerm (FreeMonoid.of (0 : Fin 1) * FreeMonoid.of 0).toList =
        placePerm (1 : FreeMonoid (Fin 1)).toList ∧
      toStrut k
          ⟨telescope k strut ((FreeMonoid.of (0 : Fin 1) * FreeMonoid.of 0).toList.map Fin.val),
            telescope_mem k strut numLegs_strut _⟩ =
        (2 : k) • of k (fun _ : Unit => SiteKind.asterisk) strut ∧
      toStrut k
          ⟨telescope k strut ((1 : FreeMonoid (Fin 1)).toList.map Fin.val),
            telescope_mem k strut numLegs_strut _⟩ = 0 ∧
      (2 : k) • of k (fun _ : Unit => SiteKind.asterisk) strut ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change placePerm [(0 : Fin 1), 0] = placePerm []
    rw [placePerm_cons, placePerm_cons, placePerm_nil, mul_one, Equiv.swap_mul_self]
  · have e : (telescope k strut ((FreeMonoid.of (0 : Fin 1) * FreeMonoid.of 0).toList.map Fin.val) :
        TangleDiagram Unit →₀ k) =
        single ((strut.actWord [0]).fuseAt 0) 1 + (single (strut.fuseAt 0) 1 + 0) := rfl
    rw [toStrut, LinearMap.domRestrict_apply]
    dsimp only
    rw [e, add_zero, map_add,
      Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul, two_smul]
  · exact map_zero _
  · exact smul_ne_zero two_ne_zero (of_ne_zero_of_card_eq_zero k _ strut rfl)

/-- Without the hypothesis on `σ_n` the formula cannot hold for every choice of presentations:
for the map that sends every diagram to the strut and the chord, the presentations `1`, `U_1` and
`U_1 U_1`, `U_1` of the two permutations give the values `strut` and `2 strut`. -/
theorem not_inversePBWStep_toStrut_of_presentations [CharZero k] :
    ¬ ∀ U : Equiv.Perm (Fin 2) → FreeMonoid (Fin 1), (∀ π, placePerm (U π).toList = π) →
      inversePBWStep k 1 (toStrut k)
          ⟨single strut 1, single_mem_formalLegsLE numLegs_strut.le⟩ =
        (2 : k)⁻¹ • (of k (fun _ : Unit => SiteKind.asterisk) strut +
          ∑ π : Equiv.Perm (Fin 2), toStrut k
                ⟨telescope k strut ((U π).toList.map Fin.val),
                  telescope_mem k strut numLegs_strut _⟩) := by
  intro h
  have h1 := h _ placePerm_ite
  have h2 := h _ placePerm_ite_sq
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  obtain ⟨-, hsq, hone, hne⟩ := toStrut_telescopingMap_ne k
  have hU : toStrut k
      ⟨telescope k strut ((FreeMonoid.of (0 : Fin 1)).toList.map Fin.val),
        telescope_mem k strut numLegs_strut _⟩ =
      of k (fun _ : Unit => SiteKind.asterisk) strut := by
    have e : (telescope k strut ((FreeMonoid.of (0 : Fin 1)).toList.map Fin.val) :
        TangleDiagram Unit →₀ k) = single (strut.fuseAt 0) 1 + 0 := rfl
    rw [toStrut, LinearMap.domRestrict_apply]
    dsimp only
    rw [e, add_zero, Finsupp.linearCombination_single,
      one_smul]
  rw [huniv, Finset.sum_pair (by decide), if_pos rfl, if_neg (by decide), hone, hU] at h1
  rw [huniv, Finset.sum_pair (by decide), if_pos rfl, if_neg (by decide), hsq, hU, h1] at h2
  have h3 := smul_right_injective (OpenSpace k) (inv_ne_zero (two_ne_zero (α := k))) h2
  rw [zero_add, add_right_inj, right_eq_add] at h3
  exact hne h3

end dependence

section examples

variable (k : Type*) [Field k] [CharZero k]

omit [CharZero k] in
/-- For a diagram with one external vertex the telescoping map is zero: there are no
neighbours to exchange. -/
theorem telescopingMap_eq_zero (D : TangleDiagram Unit) (h : D.numLegs () = 0 + 1)
    (U : FreeMonoid (Fin 0)) :
    (⟨telescope k D (U.toList.map Fin.val), telescope_mem k D h _⟩ : formalLegsLE k 0) = 0 := by
  have hU : ∀ l : List (Fin 0), l = [] := fun l => by
    cases l with
    | nil => rfl
    | cons x _ => exact x.elim0
  refine Subtype.ext ?_
  change telescope k D (U.toList.map Fin.val) = 0
  rw [hU U.toList]
  rfl

variable {k} in
/-- The first step: whatever `σ_0` is, `σ_1` sends a diagram with exactly one external vertex
to its Chinese character, `σ_1(D) = D^CC`. -/
theorem inversePBWStep_zero (σ : formalLegsLE k 0 →ₗ[k] OpenSpace k)
    (D : TangleDiagram Unit) (h : D.numLegs () = 0 + 1) :
    inversePBWStep k 0 σ ⟨single D 1, single_mem_formalLegsLE h.le⟩ =
      of k (fun _ : Unit => SiteKind.asterisk) D := by
  rw [inversePBWStep_of_numLegs_eq σ D h]
  rw [Finset.sum_eq_zero fun π _ => (congrArg σ (telescopingMap_eq_zero k D h _)).trans
    (map_zero σ), add_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_smul]

/-- From `σ_0`, deleting the line of the diagrams without external vertices, the step makes
`σ_1`, deleting the line of the diagrams with at most one external vertex. -/
theorem inversePBWStep_deleteLine_zero :
    inversePBWStep k 0 (deleteLine k 0) = deleteLine k 1 := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨x, hx⟩ := x
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨D, hD, rfl⟩ := h
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hD with h0 | h1
    · exact inversePBWStep_of_numLegs_le (deleteLine k 0) D (Nat.le_of_eq h0)
    · exact inversePBWStep_zero (deleteLine k 0) D h1
  | zero => exact (map_zero _).trans (map_zero (deleteLine k 1)).symm
  | add x y hx hy ihx ihy =>
    have e : (⟨x + y, Submodule.add_mem _ hx hy⟩ : formalLegsLE k (0 + 1)) =
        ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [e, map_add, ihx, ihy, map_add]
  | smul a x hx ih =>
    have e : (⟨a • x, Submodule.smul_mem _ a hx⟩ : formalLegsLE k (0 + 1)) =
        a • ⟨x, hx⟩ := rfl
    rw [e, map_smul, ih, map_smul]

/-- The second step on the chord, the strut with its two ends on the line: with `σ_1` deleting
the line, `σ_2` sends the chord to half the sum of the strut and of the Chinese character of the
diagram in which the two ends of the chord are merged. -/
theorem inversePBWStep_deleteLine_one_strut :
    inversePBWStep k 1 (deleteLine k 1)
        ⟨single strut 1, single_mem_formalLegsLE numLegs_strut.le⟩ =
      (2 : k)⁻¹ • (of k (fun _ : Unit => SiteKind.asterisk) strut +
        of k (fun _ : Unit => SiteKind.asterisk) (strut.fuseAt 0)) := by
  rw [inversePBWStep_of_presentations (deleteLine k 1) (deleteLine_one_eq_zero_of_mem_relators k)
    strut numLegs_strut _ placePerm_ite]
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have h1 : (⟨telescope k strut ((1 : FreeMonoid (Fin 1)).toList.map Fin.val),
      telescope_mem k strut numLegs_strut _⟩ : formalLegsLE k 1) = 0 := rfl
  have h2 : deleteLine k 1
      ⟨telescope k strut ((FreeMonoid.of (0 : Fin 1)).toList.map Fin.val),
        telescope_mem k strut numLegs_strut _⟩ =
      of k (fun _ : Unit => SiteKind.asterisk) (strut.fuseAt 0) := by
    change TangleSpace.mk k (fun _ : Unit => SiteKind.asterisk)
      (single (strut.fuseAt 0) 1 + 0) = _
    rw [add_zero]
    rfl
  rw [huniv, Finset.sum_pair (by decide), if_pos rfl, if_neg (by decide), h1, map_zero, zero_add,
    h2]
  norm_num [Nat.factorial]

/-- With `σ_1` deleting the line, `σ_2` sends the chord to half the strut, which is not zero:
the diagram in which the two ends of the chord are merged, a loop on a stem, vanishes as a
Chinese character. The half is what (Σ1) asks for: the map `χ` of the source sends the strut to
the sum of the two diagrams that place its ends on the line, both of them chords. -/
theorem inversePBWStep_deleteLine_one_strut_eq :
    inversePBWStep k 1 (deleteLine k 1)
        ⟨single strut 1, single_mem_formalLegsLE numLegs_strut.le⟩ =
      (2 : k)⁻¹ • of k (fun _ : Unit => SiteKind.asterisk) strut ∧
    (2 : k)⁻¹ • of k (fun _ : Unit => SiteKind.asterisk) strut ≠ 0 := by
  refine ⟨?_, smul_ne_zero (inv_ne_zero two_ne_zero) (of_ne_zero_of_card_eq_zero k _ strut rfl)⟩
  rw [inversePBWStep_deleteLine_one_strut, of_fuseAt_strut, add_zero]

/-- With `σ_1` deleting the line, the values of `σ_2` on a diagram with two external vertices
and on the diagram with the two vertices exchanged add up to its Chinese character: `σ_2`
inverts the map that places the two external vertices of a Chinese character on the line in
both orders. -/
theorem inversePBWStep_deleteLine_one_add_swapAt (D : TangleDiagram Unit)
    (h : D.numLegs () = 1 + 1) :
    inversePBWStep k 1 (deleteLine k 1) ⟨single D 1, single_mem_formalLegsLE h.le⟩ +
        inversePBWStep k 1 (deleteLine k 1) ⟨single (D.swapAt 0) 1,
          single_mem_formalLegsLE ((D.numLegs_swapAt 0).trans h).le⟩ =
      of k (fun _ : Unit => SiteKind.asterisk) D := by
  have hsum := sum_inversePBWStep_actWord (deleteLine k 1)
    (deleteLine_one_eq_zero_of_mem_relators k) D h _ placePerm_ite
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)] at hsum
  exact hsum

/-- The property (Σ1) on the strut. The map `χ` of the source sends the strut to the sum of the
two diagrams that place its two ends on the line, the chord and the chord with its ends
exchanged; with `σ_1` deleting the line, `σ_2` sends this sum back to the strut. -/
theorem inversePBWStep_deleteLine_one_chord_add_swapAt :
    inversePBWStep k 1 (deleteLine k 1)
        (⟨single strut 1, single_mem_formalLegsLE numLegs_strut.le⟩ +
          ⟨single (strut.swapAt 0) 1, single_mem_formalLegsLE
            ((strut.numLegs_swapAt 0).trans numLegs_strut).le⟩) =
      of k (fun _ : Unit => SiteKind.asterisk) strut := by
  rw [map_add]
  exact inversePBWStep_deleteLine_one_add_swapAt k strut numLegs_strut

/-- The map that `σ_2` inverts is the sum of the placements and not their average: on half the
sum of the chord and of the chord with its ends exchanged, `σ_2` takes the value half the strut,
which is not the strut. -/
theorem inversePBWStep_deleteLine_one_average_ne :
    inversePBWStep k 1 (deleteLine k 1)
        ((2 : k)⁻¹ • (⟨single strut 1, single_mem_formalLegsLE numLegs_strut.le⟩ +
          ⟨single (strut.swapAt 0) 1, single_mem_formalLegsLE
            ((strut.numLegs_swapAt 0).trans numLegs_strut).le⟩)) =
      (2 : k)⁻¹ • of k (fun _ : Unit => SiteKind.asterisk) strut ∧
    (2 : k)⁻¹ • of k (fun _ : Unit => SiteKind.asterisk) strut ≠
      of k (fun _ : Unit => SiteKind.asterisk) strut := by
  refine ⟨?_, fun h => ?_⟩
  · rw [map_smul, inversePBWStep_deleteLine_one_chord_add_swapAt]
  · have h2 : ((2 : k)⁻¹ - 1) • of k (fun _ : Unit => SiteKind.asterisk) strut = 0 := by
      rw [sub_smul, one_smul, h, sub_self]
    rcases smul_eq_zero.mp h2 with h3 | h3
    · norm_num at h3
    · exact of_ne_zero_of_card_eq_zero k _ strut rfl h3

/-- The terms `Λ_D(π)` matter. Take for `σ_3` the map that sends a diagram with at most three
external vertices to the strut times the weight of its closure, for the weight system of the
cross product; it vanishes on the relations between diagrams on a directed line. Then the
values of `σ_4` on two chords side by side and on the same diagram with the ends at the two
middle places exchanged, two crossing chords, differ by `σ_3` of the diagram with these two ends
merged, six times the strut, although the two diagrams have the same Chinese character. -/
theorem inversePBWStep_lineWeight_parallelChords :
    inversePBWStep k 3 (lineWeight k 3)
        ⟨single parallelChords 1, single_mem_formalLegsLE numLegs_parallelChords.le⟩ -
      inversePBWStep k 3 (lineWeight k 3) ⟨single (parallelChords.swapAt 1) 1,
        single_mem_formalLegsLE
          ((parallelChords.numLegs_swapAt 1).trans numLegs_parallelChords).le⟩ =
      (6 : k) • of k (fun _ : Unit => SiteKind.asterisk) strut ∧
    (6 : k) • of k (fun _ : Unit => SiteKind.asterisk) strut ≠ 0 ∧
    of k (fun _ : Unit => SiteKind.asterisk) (parallelChords.swapAt 1) =
      of k (fun _ : Unit => SiteKind.asterisk) parallelChords := by
  refine ⟨?_, smul_ne_zero (by norm_num) (of_ne_zero_of_card_eq_zero k _ strut rfl),
    of_swapAt_asterisk _ _⟩
  have h := inversePBWStep_sub_swapAt (lineWeight k 3)
    (fun x hx hr => lineWeight_eq_zero_of_mem_relators k x hx hr) parallelChords
    numLegs_parallelChords 1
  rw [← lineWeight_fuseAt_one_parallelChords k
    (single_mem_formalLegsLE (numLegs_fuseAt_le numLegs_parallelChords 1))]
  exact h

end examples

end InversePBWStepSanity

end Jacobi

end
