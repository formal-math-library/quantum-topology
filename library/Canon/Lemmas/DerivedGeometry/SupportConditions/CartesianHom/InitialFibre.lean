/-
Left fibrations with an initial vertex over strictly Segal simplicial sets.
-/
import Canon.InfinityCat.StronglyInitial
import Canon.Lemmas.InfinityCat.Filtered.LeftKan
import Canon.Lemmas.InfinityCat.NerveFibration
import Canon.Lemmas.InfinityCat.RelativelyInitial
import Canon.Lemmas.InfinityCat.UnitObjects

/-!
# Left fibrations with an initial vertex over a strictly Segal base

Over the nerve of a category a left fibration with a strongly initial vertex `x` has homotopy
discrete fibres: a vertex is determined up to a vertical edge by the image of an edge from `x`,
every edge out of the image of `x` occurs, and parallel vertical edges are homotopic.

## Main results

* `SSet.leftFibrations.exists_edge_vertical`: equal images give a vertical edge.
* `SSet.leftFibrations.nonempty_compStruct_vertical`: parallel vertical edges are homotopic.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace SSet

variable {X B : SSet.{u}} {q : X ⟶ B}

/-- Triangles of a strictly Segal simplicial set with the same spine are equal. -/
theorem ext_two_of_isStrictSegal [B.IsStrictSegal] {s t : B _⦋2⦌} (h₂ : B.δ 2 s = B.δ 2 t)
    (h₀ : B.δ 0 s = B.δ 0 t) : s = t := by
  refine (StrictSegal.ofIsStrictSegal B).spineInjective (Path.ext' fun i => ?_)
  change (B.spine 2 s).arrow i = (B.spine 2 t).arrow i
  rw [spine_arrow, spine_arrow]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · rw [show SimplexCategory.mkOfSucc (0 : Fin 2) = SimplexCategory.δ 2 by ext a; fin_cases a <;> rfl]
    exact h₂
  · rw [show SimplexCategory.mkOfSucc (1 : Fin 2) = SimplexCategory.δ 0 by ext a; fin_cases a <;> rfl]
    exact h₀

/-- A triangle of a strictly Segal simplicial set with a degenerate last edge is degenerate. -/
theorem eq_σ_one_of_δ_zero [B.IsStrictSegal] {s : B _⦋2⦌} {e : B _⦋1⦌} (h₂ : B.δ 2 s = e)
    (h₀ : B.δ 0 s = B.σ 0 (B.δ 0 e)) : s = B.σ 1 e := by
  refine ext_two_of_isStrictSegal ?_ ?_
  · exact h₂.trans (δ_comp_σ_succ_apply (i := (1 : Fin 2)) e).symm
  · exact h₀.trans (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := 0) le_rfl e).symm

end SSet

namespace InfinityCat

variable {X : SSet.{u}}

/-- A triangle out of a strongly initial vertex. -/
theorem IsStronglyInitial.nonempty_compStruct {x y z : X _⦋0⦌} (hx : IsStronglyInitial x)
    (a : Edge x y) (b : Edge y z) (e : Edge x z) : Nonempty (Edge.CompStruct a b e) := by
  obtain ⟨σ, hσ⟩ := boundary.exists_desc (X := X) (n := 0)
    ![SSet.yonedaEquiv.symm b.edge, SSet.yonedaEquiv.symm e.edge,
      SSet.yonedaEquiv.symm a.edge] (by
    intro j k hjk
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_δ_comp, yonedaEquiv_δ_comp]
    fin_cases j <;> fin_cases k <;> first
      | exact absurd hjk (by decide)
      | simp)
  have hface : ∀ i, SSet.yonedaEquiv (boundary.ι i ≫ σ) = ![b.edge, e.edge, a.edge] i :=
    fun i => by
      rw [hσ]
      fin_cases i <;> exact Equiv.apply_symm_apply _ _
  obtain ⟨l, hl⟩ := hx 1 σ (by
    have h := boundary_two_src σ 2
    rw [hface] at h
    exact h.symm.trans a.src_eq)
  have hd := (boundary_ι_comp_eq_iff σ l).1 hl
  exact ⟨Edge.CompStruct.mk (SSet.yonedaEquiv l) ((hd 2).trans (hface 2))
    ((hd 0).trans (hface 0)) ((hd 1).trans (hface 1))⟩

end InfinityCat

namespace SSet

variable {X B : SSet.{u}} {q : X ⟶ B}

/-- The edges from a strongly initial vertex to a fixed one have one image in a strictly Segal
base. -/
theorem map_edge_eq_of_isStronglyInitial (q : X ⟶ B) [B.IsStrictSegal] {x y : X _⦋0⦌}
    (hx : InfinityCat.IsStronglyInitial x) (a a' : Edge x y) :
    q.app _ a.edge = q.app _ a'.edge := by
  obtain ⟨t⟩ := hx.nonempty_compStruct a (Edge.id y) a'
  have h : q.app _ t.simplex = B.σ 1 (q.app _ a.edge) := by
    refine eq_σ_one_of_δ_zero ?_ ?_
    · rw [← δ_naturality_apply q, t.d₂]
    · rw [← δ_naturality_apply q, t.d₀, ← δ_naturality_apply q, a.tgt_eq, Edge.id_edge]
      exact σ_naturality_apply q 0 y
  rw [← t.d₁, δ_naturality_apply q, h]
  exact (δ_comp_σ_self_apply (i := (1 : Fin 2)) _).symm

/-- An edge of the base lifts from any vertex over its source. -/
theorem leftFibrations.exists_edge_lift (hq : leftFibrations q) (x : X _⦋0⦌) {b : B _⦋0⦌}
    (f : Edge (q.app _ x) b) :
    ∃ (y : X _⦋0⦌) (e : Edge x y), q.app _ y = b ∧ q.app _ e.edge = f.edge := by
  let φ : ∀ (j : Fin 2) (_ : j ≠ 0), (Δ[0] : SSet.{u}) ⟶ X := fun _ _ => const x
  have hφ : horn.IsCompatible (n := 0) (i := (0 : Fin 2)) φ := by
    trivial
  have sq : CommSq hφ.desc (Λ[1, (0 : Fin 2)] : (Δ[1] : SSet.{u}).Subcomplex).ι q
      (yonedaEquiv.symm f.edge) := ⟨horn.hom_ext' fun j hj ↦ by
    rw [horn.IsCompatible.ι_desc_assoc, horn.ι_ι_assoc]
    obtain rfl : j = 1 := by fin_cases j <;> simp_all
    apply yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact (congrArg yonedaEquiv (const_comp x q)).trans
      ((yonedaEquiv_const _).trans f.src_eq.symm)⟩
  have := hq _ (leftHornInclusions.intro (n := 0) (0 : Fin 2) (by decide))
  let e : X _⦋1⦌ := yonedaEquiv sq.lift
  have he : X.δ 1 e = x := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι 0 1 (by decide), Category.assoc,
      sq.fac_left, horn.IsCompatible.ι_desc]
    exact yonedaEquiv_const x
  have hqe : q.app _ e = f.edge := by
    rw [← yonedaEquiv_comp, sq.fac_right, Equiv.apply_symm_apply]
  exact ⟨X.δ 0 e, Edge.mk e he rfl, by rw [δ_naturality_apply, hqe, f.tgt_eq], hqe⟩

/-- Two vertices reached by edges with one image are joined by a vertical edge. -/
theorem leftFibrations.exists_edge_vertical (hq : leftFibrations q) {x y y' : X _⦋0⦌}
    (a : Edge x y) (a' : Edge x y') (h : q.app _ a.edge = q.app _ a'.edge) :
    ∃ w : Edge y y', q.app _ w.edge = B.σ 0 (q.app _ y) := by
  obtain ⟨τ, h₂, h₁, hτ⟩ := hq.exists_triangle a.edge a'.edge (B.σ 1 (q.app _ a.edge))
    (a.src_eq.trans a'.src_eq.symm) (δ_comp_σ_succ_apply (i := (1 : Fin 2)) _)
    ((δ_comp_σ_self_apply (i := (1 : Fin 2)) _).trans h)
  refine ⟨Edge.mk (X.δ 0 τ) ?_ ?_, ?_⟩
  · exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) τ).symm.trans
      ((congrArg (X.δ 0) h₂).trans a.tgt_eq)
  · exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl τ).symm.trans
      ((congrArg (X.δ 0) h₁).trans a'.tgt_eq)
  · refine (δ_naturality_apply q 0 τ).trans ((congrArg (B.δ 0) hτ).trans
      ((δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := 0) le_rfl _).trans
        (congrArg (B.σ 0) ?_)))
    rw [← δ_naturality_apply q, a.tgt_eq]

/-- **Parallel vertical edges are homotopic**, with the homotopy over a degenerate triangle. -/
theorem leftFibrations.nonempty_compStruct_vertical [B.IsStrictSegal] (hq : leftFibrations q)
    {x y y' : X _⦋0⦌} (hx : InfinityCat.IsStronglyInitial x) (w w' : Edge y y')
    (hw : q.app _ w.edge = B.σ 0 (q.app _ y)) (hw' : q.app _ w'.edge = B.σ 0 (q.app _ y)) :
    Nonempty (Edge.CompStruct w (Edge.id y') w') := by
  obtain ⟨a⟩ := hx.nonempty_edge y
  obtain ⟨a'⟩ := hx.nonempty_edge y'
  obtain ⟨t₃⟩ := hx.nonempty_compStruct a w a'
  obtain ⟨t₂⟩ := hx.nonempty_compStruct a w' a'
  let t₁ := Edge.CompStruct.compId a'
  let φ := q.app _ a.edge
  have hbase : ∀ {v : Edge y y'} (t : Edge.CompStruct a v a'),
      q.app _ v.edge = B.σ 0 (q.app _ y) → q.app _ t.simplex = B.σ 1 φ := fun t hv => by
    refine eq_σ_one_of_δ_zero ?_ ?_
    · rw [← δ_naturality_apply q, t.d₂]
    · rw [← δ_naturality_apply q, t.d₀, hv, ← δ_naturality_apply q, a.tgt_eq]
  have h₃ := hbase t₃ hw
  have h₂ := hbase t₂ hw'
  have ha' : q.app _ a'.edge = φ := by
    rw [← t₃.d₁, δ_naturality_apply q, h₃]
    exact δ_comp_σ_self_apply (i := (1 : Fin 2)) φ
  have h₁ : q.app _ t₁.simplex = B.σ 1 φ := by
    refine eq_σ_one_of_δ_zero ?_ ?_
    · rw [← δ_naturality_apply q, t₁.d₂, ha']
    · rw [← δ_naturality_apply q, t₁.d₀, Edge.id_edge, ← ha', ← δ_naturality_apply q 0,
        a'.tgt_eq]
      exact σ_naturality_apply q 0 y'
  let φ' : ∀ (j : Fin 4) (_ : j ≠ 0), (Δ[2] : SSet.{u}) ⟶ X := fun j _ =>
    yonedaEquiv.symm (![t₁.simplex, t₁.simplex, t₂.simplex, t₃.simplex] j)
  have hφ : horn.IsCompatible (n := 2) (i := (0 : Fin 4)) φ' := by
    intro j k hj hk hjk
    refine (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans (Eq.trans (congrArg yonedaEquiv.symm ?_)
      (stdSimplex.δ_comp_yonedaEquiv_symm _ _).symm)
    fin_cases j <;> fin_cases k <;> first
      | exact absurd hjk (by decide)
      | exact absurd rfl hj
      | exact absurd rfl hk
      | exact t₁.d₁.trans t₂.d₁.symm
      | exact t₁.d₂.trans t₃.d₁.symm
      | exact t₂.d₂.trans t₃.d₂.symm
  let τ := B.σ 2 (B.σ 1 φ)
  have sq : CommSq hφ.desc (Λ[3, (0 : Fin 4)] : (Δ[3] : SSet.{u}).Subcomplex).ι q
      (yonedaEquiv.symm τ) := ⟨horn.hom_ext' fun j hj ↦ by
    rw [horn.IsCompatible.ι_desc_assoc, horn.ι_ι_assoc]
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    fin_cases j
    · exact absurd rfl hj
    · refine h₁.trans (Eq.symm ?_)
      exact (δ_comp_σ_of_le_apply (i := (1 : Fin 3)) (j := 1) le_rfl _).trans
        (congrArg (B.σ 1) (δ_comp_σ_self_apply (i := (1 : Fin 2)) φ))
    · refine h₂.trans (Eq.symm ?_)
      change B.δ 2 (B.σ 2 (B.σ 1 φ)) = _
      exact δ_comp_σ_self_apply (i := (2 : Fin 3)) _
    · refine h₃.trans (Eq.symm ?_)
      change B.δ 3 (B.σ 2 (B.σ 1 φ)) = _
      exact δ_comp_σ_succ_apply (i := (2 : Fin 3)) _⟩
  have := hq _ (leftHornInclusions.intro (n := 2) (0 : Fin 4) (by decide))
  let T : X _⦋3⦌ := yonedaEquiv sq.lift
  have face : ∀ j (hj : j ≠ (0 : Fin 4)), X.δ j T =
      ![t₁.simplex, t₁.simplex, t₂.simplex, t₃.simplex] j := fun j hj ↦ by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι 0 j hj, Category.assoc, sq.fac_left,
      horn.IsCompatible.ι_desc, Equiv.apply_symm_apply]
  refine ⟨Edge.CompStruct.mk (X.δ 0 T) ?_ ?_ ?_⟩
  · exact (δ_comp_δ_apply (i := (0 : Fin 3)) (j := 2) (by decide) T).symm.trans
      ((congrArg (X.δ 0) (face 3 (by decide))).trans t₃.d₀)
  · exact (δ_comp_δ_apply (i := (0 : Fin 3)) (j := 0) le_rfl T).symm.trans
      ((congrArg (X.δ 0) (face 1 (by decide))).trans t₁.d₀)
  · exact (δ_comp_δ_apply (i := (0 : Fin 3)) (j := 1) (by decide) T).symm.trans
      ((congrArg (X.δ 0) (face 2 (by decide))).trans t₂.d₀)

end SSet
