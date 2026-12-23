/-
The hat homology of a model of the grid complex is hat grid homology.
-/
import Canon.Lemmas.FloerAnalysis.LINK.GridPieces
import Canon.Lemmas.FloerAnalysis.LINK.ModelPieces
import Canon.Lemmas.Grid.ComplexFiltered
import Canon.Lemmas.Grid.Concordance.TopClass
import Canon.Lemmas.Grid.DifferentialSq

/-!
# Hat homology through a filtered quasi-isomorphism with the grid complex

Let a free complex over `F₂[U_1, …, U_l]` on finitely many bigraded generators be quasi-isomorphic
as a filtered complex to the grid complex of a grid diagram, the variable `i` acting as that of
the column `start i`, one column on every component.  Then the homology of its entries of constant
coefficient that keep the multi-grading has in every bidegree the dimension of hat grid homology
with the marked columns `start i` (Manolescu, Ozsváth, Szabó and Thurston, Section 2).

## Main results

* `FloerAnalysis.Link.isFilteredComplex_gridComplex_along`: the grid complex over `F₂[U_1, …, U_l]`.
* `FloerAnalysis.Link.nonempty_bigradedHomology_linearEquiv_gridHomology`.
-/

noncomputable section

namespace FloerAnalysis.Link

open MvPolynomial HeegaardFloer

variable {n l : ℕ} (G : Grid.Diagram n) (start : Fin l → Fin n)

/-- The grid complex, the variable `i` acting as that of the column `start i`, is a filtered
complex. -/
theorem isFilteredComplex_gridComplex_along :
    letI := (MvPolynomial.rename start : MvPolynomial (Fin l) (ZMod 2) →ₐ[ZMod 2]
      MvPolynomial (Fin n) (ZMod 2)).toRingHom.toAlgebra
    Grid.IsFilteredComplex (fun i : Fin l => Pi.single (G.comp (start i)) (1 : ℚ))
      (fun d => (G.maslovPiece (ZMod 2) d).toAddSubgroup)
      (fun s => (G.alexanderFiltration (ZMod 2) s).restrictScalars
        (MvPolynomial (Fin l) (ZMod 2)))
      ((G.gridDifferential (ZMod 2) (fun _ => 1)).restrictScalars
        (MvPolynomial (Fin l) (ZMod 2))) := by
  letI := (MvPolynomial.rename start : MvPolynomial (Fin l) (ZMod 2) →ₐ[ZMod 2]
    MvPolynomial (Fin n) (ZMod 2)).toRingHom.toAlgebra
  have hS : G.gridDifferential (ZMod 2) (fun _ => 1) = G.differential (ZMod 2) fun _ => 1 := by
    rw [Grid.Diagram.gridDifferential,
      if_pos (show Grid.IsSignFunction (ZMod 2) (fun _ => (1 : ℤˣ)) from Or.inl rfl)]
  have h := G.isFilteredComplex_of_comp_eq_zero (ZMod 2) (fun _ => 1)
    (G.differential_comp_differential_of_two_eq_zero (ZMod 2) rfl _)
  have hX : ∀ (i : Fin l) (c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)),
      (X i : MvPolynomial (Fin l) (ZMod 2)) • c =
        (X (start i) : MvPolynomial (Fin n) (ZMod 2)) • c := fun i c => by
    rw [← IsScalarTower.algebraMap_smul (MvPolynomial (Fin n) (ZMod 2))
      (X i : MvPolynomial (Fin l) (ZMod 2)) c]
    congr 1
    exact rename_X start i
  exact
    { weight_nonneg := fun i => Pi.single_nonneg.2 zero_le_one
      grade_isInternal := h.grade_isInternal
      C_smul_mem_grade := fun a e m hm => by
        rw [← IsScalarTower.algebraMap_smul (MvPolynomial (Fin n) (ZMod 2))
          (C a : MvPolynomial (Fin l) (ZMod 2)) m, show algebraMap (MvPolynomial (Fin l) (ZMod 2))
            (MvPolynomial (Fin n) (ZMod 2)) (C a) = C a from rename_C start a]
        exact h.C_smul_mem_grade a e m hm
      X_smul_mem_grade := fun i e m hm => by
        rw [hX]
        exact h.X_smul_mem_grade (start i) e m hm
      level_mono := fun s t hst m hm => h.level_mono s t hst hm
      X_smul_mem_level := fun i s m hm => by
        rw [Submodule.restrictScalars_mem, hX]
        exact h.X_smul_mem_level (start i) s m hm
      exists_level_eq_top := by
        obtain ⟨s₀, hs₀⟩ := h.exists_level_eq_top
        exact ⟨s₀, fun s hs => by rw [hs₀ s hs, Submodule.restrictScalars_top]⟩
      level_le_iSup_inf_grade := fun s => h.level_le_iSup_inf_grade s
      d_mem_level := fun s m hm => by
        rw [Submodule.restrictScalars_mem] at hm ⊢
        change G.gridDifferential (ZMod 2) (fun _ => 1) m ∈ _
        rw [hS]
        exact h.d_mem_level s m hm
      d_mem_grade := fun e m hm => by
        change G.gridDifferential (ZMod 2) (fun _ => 1) m ∈ _
        rw [hS]
        exact h.d_mem_grade e m hm
      d_comp_d := LinearMap.ext fun m => by
        change G.gridDifferential (ZMod 2) (fun _ => 1)
          (G.gridDifferential (ZMod 2) (fun _ => 1) m) = 0
        rw [hS]
        exact LinearMap.congr_fun h.d_comp_d m }

variable {Γ : Type} [Finite Γ] (hcomp : Function.Bijective fun i => G.comp (start i))
  (M : Γ → ℤ) (A : Γ → Fin l → ℚ)
  {d : (Γ →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
    (Γ →₀ MvPolynomial (Fin l) (ZMod 2))}

include hcomp in
/-- **The hat homology of a model of the grid complex** is hat grid homology in every bidegree. -/
theorem nonempty_bigradedHomology_linearEquiv_gridHomology
    (dhat : (Γ →₀ ZMod 2) →ₗ[ZMod 2] (Γ →₀ ZMod 2))
    (hhat : ∀ x y, dhat (Finsupp.single x 1) y =
      if A x = A y then constantCoeff (d (Finsupp.single x 1) y) else 0)
    (hY : Grid.IsFilteredComplex (fun i : Fin l => Pi.single (G.comp (start i)) (1 : ℚ))
      (maslovPiece M) (fun s => alexanderLevel id A fun i => s (G.comp (start i))) d)
    (h : letI := (MvPolynomial.rename start : MvPolynomial (Fin l) (ZMod 2) →ₐ[ZMod 2]
        MvPolynomial (Fin n) (ZMod 2)).toRingHom.toAlgebra
      Grid.FilteredQuasiIsomorphic (fun i : Fin l => Pi.single (G.comp (start i)) (1 : ℚ))
        (fun d => (G.maslovPiece (ZMod 2) d).toAddSubgroup)
        (fun s => (G.alexanderFiltration (ZMod 2) s).restrictScalars
          (MvPolynomial (Fin l) (ZMod 2)))
        ((G.gridDifferential (ZMod 2) (fun _ => 1)).restrictScalars
          (MvPolynomial (Fin l) (ZMod 2)))
        (maslovPiece M) (fun s => alexanderLevel id A fun i => s (G.comp (start i))) d)
    (e : ℤ) (s : G.Component → ℚ) :
    Nonempty (bigradedHomology dhat M A e (fun i => s (G.comp (start i))) ≃ₗ[ZMod 2]
      G.gridHomology (ZMod 2) (fun _ => 1) (Finset.univ.image start) e s) := by
  classical
  letI := (MvPolynomial.rename start : MvPolynomial (Fin l) (ZMod 2) →ₐ[ZMod 2]
    MvPolynomial (Fin n) (ZMod 2)).toRingHom.toAlgebra
  let c : Fin l ≃ G.Component := Equiv.ofBijective _ hcomp
  have hc : ∀ i, c i = G.comp (start i) := fun i => rfl
  obtain ⟨ε, hε, hwin⟩ := exists_levelStep
    (fun (x : Γ ⊕ Equiv.Perm (Fin n)) j =>
      x.elim (fun y => A y (c.symm j)) (fun y => G.alexander y j)) s
  set g : Fin l → G.Component → ℚ := fun i => Pi.single (G.comp (start i)) 1 with hgdef
  have hεle : ∀ j, 0 ≤ ε j := fun j => (hε j).le
  have hG := isFilteredComplex_gridComplex_along G start
  set ops := (Finset.univ : Finset (Fin l ⊕ G.Component)).toList
  have hops : ∀ ω, ω ∈ ops := fun ω => Finset.mem_toList.2 (Finset.mem_univ ω)
  have hnd : ops.Nodup := Finset.nodup_toList _
  have hA : indexedLevel (fun d => (G.maslovPiece (ZMod 2) d).toAddSubgroup)
      (fun s => (G.alexanderFiltration (ZMod 2) s).restrictScalars
        (MvPolynomial (Fin l) (ZMod 2))) = monomialPiece G.maslov G.comp G.alexander := by
    funext i
    ext v
    change v ∈ G.alexanderFiltration (ZMod 2) i.2 ∧ v ∈ G.maslovPiece (ZMod 2) i.1 ↔
      ∀ x m, coeff m (v x) ≠ 0 → InPiece G.maslov G.comp G.alexander i x m
    rw [G.mem_alexanderFiltration_iff, G.mem_maslovPiece_iff]
    simp only [← mem_support_iff]
    exact ⟨fun h x m hm => ⟨h.2 x m hm, h.1 x m hm⟩,
      fun h => ⟨fun x m hm => (h x m hm).2, fun x m hm => (h x m hm).1⟩⟩
  have hAop : levelOp (Fin l) G.Component (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) =
      monomialOp start := by
    funext ω
    rcases ω with i | j
    · refine AddMonoidHom.ext fun v => ?_
      change (X i : MvPolynomial (Fin l) (ZMod 2)) • v = _
      rw [← IsScalarTower.algebraMap_smul (MvPolynomial (Fin n) (ZMod 2))
        (X i : MvPolynomial (Fin l) (ZMod 2)) v,
        show algebraMap (MvPolynomial (Fin l) (ZMod 2)) (MvPolynomial (Fin n) (ZMod 2)) (X i) =
          X (start i) from rename_X start i]
      rfl
    · rfl
  have hB : indexedLevel (maslovPiece M)
      (fun s => alexanderLevel id A fun i => s (G.comp (start i))) =
        monomialPiece M c fun x j => A x (c.symm j) := by
    funext i
    ext v
    change v ∈ alexanderLevel id A (fun k => i.2 (c k)) ∧ v ∈ maslovPiece M i.1 ↔
      ∀ x m, coeff m (v x) ≠ 0 → InPiece M c (fun x j => A x (c.symm j)) i x m
    rw [FloerAnalysis.MinusLaws.mem_alexanderLevel_iff, FloerAnalysis.MinusLaws.mem_maslovPiece_iff]
    simp only [← mem_support_iff]
    have key : ∀ x m k, monomialLevel c (fun x j => A x (c.symm j)) x m (c k) =
        A x k - ∑ t ∈ Finset.univ.filter (fun t => id t = k), (m t : ℚ) := fun x m k => by
      simp [monomialLevel]
    refine ⟨fun h x m hm => ⟨h.2 x m hm, fun j => ?_⟩,
      fun h => ⟨fun x m hm k => ?_, fun x m hm => (h x m hm).1⟩⟩
    · obtain ⟨k, rfl⟩ := c.surjective j
      rw [key]
      exact h.1 x m hm k
    · rw [← key]
      exact (h x m hm).2 (c k)
  have hBop : levelOp (Fin l) G.Component (Γ →₀ MvPolynomial (Fin l) (ZMod 2)) = monomialOp id := by
    funext ω
    rcases ω with i | j <;> rfl
  have hXA := isOperatorComplex_of_isFilteredComplex hG hεle
  have hXB := isOperatorComplex_of_isFilteredComplex hY hεle
  rw [hA, hAop] at hXA
  rw [hB, hBop] at hXB
  have hregA : IsRegularList (levelShift g ε) (monomialPiece G.maslov G.comp G.alexander)
      (monomialOp start) ops :=
    isRegularList_monomialOp (fun _ => rfl) hεle
      (fun i j hij => hcomp.1 (congrArg G.comp hij)) ops hnd
  have hregB : IsRegularList (levelShift g ε) (monomialPiece M c fun x j => A x (c.symm j))
      (monomialOp id) ops :=
    isRegularList_monomialOp (comp := c) (fun _ => rfl) hεle Function.injective_id ops hnd
  rw [← hA, ← hAop] at hregA
  rw [← hB, ← hBop] at hregB
  obtain ⟨E⟩ := nonempty_quotientHomology_addEquiv_of_filteredQuasiIsomorphic hG hY h hεle ops
    hregA hregB (e, s)
  rw [hA, hAop, hB, hBop] at E
  have hdiff : ((G.gridDifferential (ZMod 2) (fun _ => 1)).restrictScalars
      (MvPolynomial (Fin l) (ZMod 2))).toAddMonoidHom =
        (G.differential (ZMod 2) fun _ => 1).toAddMonoidHom := by
    rw [Grid.Diagram.gridDifferential,
      if_pos (show Grid.IsSignFunction (ZMod 2) (fun _ => (1 : ℤˣ)) from Or.inl rfl)]
    rfl
  rw [hdiff] at E hXA
  obtain ⟨P⟩ := nonempty_quotientHomology_addEquiv_gridHomology G start ops hops hε
    (g := g) (fun _ => rfl) hXA s (fun x j z => hwin (.inr x) j z) e
  obtain ⟨Q⟩ := nonempty_quotientHomology_addEquiv_bigradedHomology c M A dhat hhat ops hops hε
    (g := g) (fun _ => rfl) hXB s (fun x j z => hwin (.inl x) j z) e
  let T := (Q.symm.trans (E.symm.trans P))
  exact ⟨{ T with map_smul' := fun a x => ZMod.map_smul T a x }⟩

end FloerAnalysis.Link
