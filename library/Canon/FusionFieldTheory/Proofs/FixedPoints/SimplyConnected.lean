/-
Boundaries of edges and triangles in the singular complex of a simply connected space.
-/
import Canon.HigherCat.DwyerKan.Witnesses.FibrewiseEquivalence
import Canon.Lemmas.HigherCat.BoundaryFillingInvariance
import Canon.Lemmas.HigherCat.ExtendedSingular
import Canon.Lemmas.HigherCat.MonoWeakEquivalence
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.Horn
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Simply connected spaces

In a Kan complex every boundary of a triangle is filled as soon as those with two edges constant
at a vertex are: deform the two edges to the vertex. In the extended singular complex of a simply
connected space such a loop is null, so all boundaries of edges and triangles are filled.

* `FusionFieldTheory.exists_triangle_filler_of_loops`: the reduction.
* `FusionFieldTheory.exists_boundary_filler_of_simplyConnected`: the fillers.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherBord

namespace FusionFieldTheory

universe u

/-- A horn of a simplex lies in its boundary. -/
theorem horn_le_boundary {n : ℕ} (i : Fin (n + 2)) :
    (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex) ≤ ∂Δ[n + 1] := by
  rw [SSet.horn_eq_iSup, iSup_le_iff]
  exact fun j => SSet.face_singleton_compl_le_boundary _

/-- In a Kan complex all boundaries of triangles are filled when those are whose horn at the last
vertex is constant. -/
theorem exists_triangle_filler_of_loops {K : SSet.{u}} [SSet.KanComplex K]
    (h : ∀ (v : K _⦋0⦌) (F : (∂Δ[2] : SSet.{u}) ⟶ K),
      SSet.Subcomplex.homOfLE (horn_le_boundary (2 : Fin 3)) ≫ F = SSet.const v →
        ∃ g : Δ[2] ⟶ K, ∂Δ[2].ι ≫ g = F)
    (F : (∂Δ[2] : SSet.{u}) ⟶ K) : ∃ g : Δ[2] ⟶ K, ∂Δ[2].ι ≫ g = F := by
  let j := SSet.Subcomplex.homOfLE (horn_le_boundary.{u} (2 : Fin 3))
  obtain ⟨T, hT⟩ := SSet.KanComplex.hornFilling (j ≫ F)
  obtain ⟨C, hC₀, hC₁⟩ := exists_simplex_deformation.{u} 2
  let P : (Λ[2, 2] : SSet.{u}) ⊗ Δ[1] ⟶ K := Λ[2, 2].ι ▷ Δ[1] ≫ C ≫ T
  -- extend the deformation of the horn to the boundary
  obtain ⟨G, -, hG, hG₁⟩ := exists_lift_cylinder_of_mono (p := Limits.terminal.from K) j
    (Limits.terminal.from _) P 1 F (Limits.terminal.hom_ext _ _) (Limits.terminal.hom_ext _ _)
    (by
      rw [← Category.assoc (lift _ _), ← lift_id_const_whiskerRight, Category.assoc,
        reassoc_of% hC₁, hT])
  let F' := lift (𝟙 (∂Δ[2] : SSet.{u})) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ G
  obtain ⟨g, hg⟩ := h (T.app _ (SSet.stdSimplex.obj₀Equiv.symm 0)) F' (by
    rw [← Category.assoc, lift_id_const_whiskerRight, Category.assoc, hG,
      ← Category.assoc (lift _ _), ← lift_id_const_whiskerRight, Category.assoc,
      reassoc_of% hC₀, SSet.const_comp, SSet.comp_const])
  rw [← hG₁]
  exact exists_comp_eq_of_cylinder ∂Δ[2].ι G 0 1 g hg.symm

section Singular

variable {X : Type} [TopologicalSpace X]

/-- A loop of a simply connected space, as an edge of its extended singular complex, bounds a
triangle whose other two edges are constant. -/
theorem exists_triangle_of_loop [SimplyConnectedSpace X] (x : X) (e : C(ExtSimplex 1, X))
    (h₀ : e (ExtSimplex.vertex 0) = x) (h₁ : e (ExtSimplex.vertex 1) = x) :
    ∃ τ : C(ExtSimplex 2, X), ∀ (j : Fin 3) (z : ExtSimplex 1),
      τ (ExtSimplex.map j.succAbove z) = if j = 2 then e z else x := by
  let line : ℝ → ExtSimplex 1 := fun t => ⟨![1 - t, t], by simp [Fin.sum_univ_two]⟩
  have hline : Continuous line := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i <;> dsimp <;> fun_prop
  have hline_eq : ∀ z : ExtSimplex 1, line (z.1 1) = z := fun z => by
    have h := z.2
    rw [Fin.sum_univ_two] at h
    refine Subtype.ext (funext fun i => ?_)
    fin_cases i <;> simp [line]
    linarith
  have hv₀ : line 0 = ExtSimplex.vertex 0 := by
    refine Subtype.ext (funext fun i => ?_)
    fin_cases i <;> simp [line, ExtSimplex.vertex]
  have hv₁ : line 1 = ExtSimplex.vertex 1 := by
    refine Subtype.ext (funext fun i => ?_)
    fin_cases i <;> simp [line, ExtSimplex.vertex]
  let ℓ : ℝ → X := fun t => e (line t)
  have hℓ : Continuous ℓ := e.continuous.comp hline
  let γ : Path x x :=
    { toFun := fun t => ℓ t
      continuous_toFun := hℓ.comp continuous_subtype_val
      source' := by simp [ℓ, hv₀, h₀]
      target' := by simp [ℓ, hv₁, h₁] }
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic γ (Path.refl x)
  let cl : ℝ → unitInterval := Set.projIcc 0 1 zero_le_one
  have hcl : Continuous cl := continuous_projIcc
  -- `p` is the place along the edge and `q` the time: first clamp the line, then contract it
  let p : ExtSimplex 2 → ℝ := fun s => s.1 1 / max (1 - s.1 2) (1 / 2)
  let q : ExtSimplex 2 → unitInterval := fun s => cl (2 * s.1 2)
  have hcoord : ∀ i : Fin 3, Continuous fun s : ExtSimplex 2 => s.1 i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  have hp : Continuous p :=
    (hcoord 1).div ((continuous_const.sub (hcoord 2)).max continuous_const)
      fun s => (lt_max_of_lt_right one_half_pos).ne'
  have hq : Continuous q := hcl.comp (continuous_const.mul (hcoord 2))
  let f : ExtSimplex 2 → X := fun s =>
    if (q s : ℝ) ≤ 1 / 2 then ℓ ((1 - 2 * q s) * p s + 2 * q s * cl (p s))
    else H (cl (2 * q s - 1), cl (p s))
  have hf : Continuous f := by
    refine Continuous.if_le (hℓ.comp ?_) ?_ (continuous_subtype_val.comp hq) continuous_const
      fun s hs => ?_
    · exact ((continuous_const.sub (continuous_const.mul (continuous_subtype_val.comp hq))).mul
        hp).add ((continuous_const.mul (continuous_subtype_val.comp hq)).mul
          (continuous_subtype_val.comp (hcl.comp hp)))
    · exact H.continuous.comp ((hcl.comp
        ((continuous_const.mul (continuous_subtype_val.comp hq)).sub continuous_const)).prodMk
          (hcl.comp hp))
    · rw [hs, show (2 : ℝ) * (1 / 2) = 1 by norm_num, sub_self, zero_mul, zero_add, one_mul,
        show cl 0 = 0 from Set.projIcc_left (h := zero_le_one)]
      exact (H.apply_zero _).symm
  -- the value is `x` wherever the place is an end of the edge or the time is over
  have hend : ∀ s, (q s = 1 ∨ p s = 0 ∨ p s = 1) → f s = x := by
    intro s hs
    rcases hs with hs | hs | hs
    · have : ¬ ((q s : ℝ) ≤ 1 / 2) := by rw [hs]; norm_num
      simp only [f, if_neg this, hs]
      norm_num
      rw [show cl 1 = 1 from Set.projIcc_right (h := zero_le_one)]
      exact H.apply_one _
    · have hc : cl (p s) = 0 := by rw [hs]; exact Set.projIcc_left (h := zero_le_one)
      simp only [f, hc]
      split_ifs
      · simp [hs, ℓ, hv₀, h₀]
      · exact H.source _
    · have hc : cl (p s) = 1 := by rw [hs]; exact Set.projIcc_right (h := zero_le_one)
      simp only [f, hc]
      split_ifs
      · simp [hs, ℓ, hv₁, h₁]
      · exact H.target _
  refine ⟨⟨f, hf⟩, fun j z => ?_⟩
  let s := ExtSimplex.map j.succAbove z
  have hj : s.1 j = 0 := ExtSimplex.map_succAbove_val_self j z
  have hsum : s.1 0 + s.1 1 + s.1 2 = 1 := by
    have h := s.2
    rwa [Fin.sum_univ_three] at h
  change f s = _
  fin_cases j
  · rw [if_neg (by decide)]
    by_cases hs : s.1 2 ≤ 1 / 2
    · refine hend s (Or.inr (Or.inr ?_))
      have h' : s.1 0 = 0 := hj
      change s.1 1 / max (1 - s.1 2) (1 / 2) = 1
      rw [max_eq_left (by linarith), show s.1 1 = 1 - s.1 2 by linarith]
      exact div_self (by linarith)
    · exact hend s (Or.inl (Set.projIcc_of_right_le _ (by linarith)))
  · rw [if_neg (by decide)]
    refine hend s (Or.inr (Or.inl ?_))
    have h' : s.1 1 = 0 := hj
    simp [p, h']
  · rw [if_pos (by decide)]
    have h' : s.1 2 = 0 := hj
    have hq0 : q s = 0 := by
      change cl (2 * s.1 2) = 0
      rw [h', mul_zero]
      exact Set.projIcc_left (h := zero_le_one)
    have hp0 : p s = s.1 1 := by
      change s.1 1 / max (1 - s.1 2) (1 / 2) = s.1 1
      rw [h', sub_zero, max_eq_left (by norm_num), div_one]
    have hz : s.1 1 = z.1 1 := ExtSimplex.map_succAbove_val_succAbove (2 : Fin 3) z 1
    simp only [f, hq0, hp0, hz]
    norm_num [ℓ, hline_eq]

/-- **The extended singular complex of a simply connected space fills the boundaries of edges
and triangles.** -/
theorem exists_boundary_filler_of_simplyConnected [SimplyConnectedSpace X] (k : ℕ) (hk : 1 ≤ k)
    (hk' : k ≤ 2) (F : (∂Δ[k] : SSet.{0}) ⟶ ContinuousMap.yonedaPresheaf extSimplexTop X) :
    ∃ g : Δ[k] ⟶ ContinuousMap.yonedaPresheaf extSimplexTop X, ∂Δ[k].ι ≫ g = F := by
  obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
  · let a := SSet.yonedaEquiv (SSet.boundary.ι 1 ≫ F)
    let b := SSet.yonedaEquiv (SSet.boundary.ι 0 ≫ F)
    obtain ⟨σ, hσ₀, hσ₁⟩ := (extSing.exists_edge_iff_joined (extSing.vertexEquiv X a)
      (extSing.vertexEquiv X b)).2 (PathConnectedSpace.joined _ _)
    let σ' : (ContinuousMap.yonedaPresheaf extSimplexTop X) _⦋1⦌ := σ
    refine ⟨SSet.yonedaEquiv.symm σ', SSet.boundary.hom_ext fun i => ?_⟩
    apply SSet.yonedaEquiv.injective
    rw [← Category.assoc, SSet.boundary.ι_ι, SSet.stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · refine (extSing_δ_zero_edge σ).trans ?_
      rw [hσ₁]
      exact (extSing.vertexEquiv X).symm_apply_apply b
    · refine (extSing_δ_one_edge σ).trans ?_
      rw [hσ₀]
      exact (extSing.vertexEquiv X).symm_apply_apply a
  refine exists_triangle_filler_of_loops (fun v F hF => ?_) F
  let e : C(ExtSimplex 1, X) := SSet.yonedaEquiv (SSet.boundary.ι 2 ≫ F)
  have hface : ∀ (j : Fin 3), j ≠ 2 → (SSet.yonedaEquiv (SSet.boundary.ι j ≫ F) :
      C(ExtSimplex 1, X)) = ContinuousMap.const _ (extSing.vertexEquiv X v) := by
    intro j hj
    have hι : SSet.boundary.ι j =
        SSet.horn.ι (2 : Fin 3) j hj ≫ SSet.Subcomplex.homOfLE (horn_le_boundary _) := by
      rw [← cancel_mono (∂Δ[2] : (Δ[2] : SSet.{0}).Subcomplex).ι, Category.assoc,
        SSet.Subcomplex.homOfLE_ι, SSet.boundary.ι_ι, SSet.horn.ι_ι]
    rw [hι, Category.assoc, hF, SSet.comp_const]
    refine ContinuousMap.ext fun s => ?_
    exact congrArg (show C(ExtSimplex 0, X) from v) (ExtSimplex.eq_vertex_zero _)
  -- the ends of the last edge are vertices of the horn
  have hvert : ∀ i : Fin 2, e (ExtSimplex.vertex i) = extSing.vertexEquiv X v := by
    intro i
    have key : ∀ {j : Fin 3} (a b : ⦋0⦌ ⟶ ⦋1⦌), a ≫ SimplexCategory.δ j =
        b ≫ SimplexCategory.δ (2 : Fin 3) →
        (show C(ExtSimplex 1, X) from SSet.yonedaEquiv (SSet.boundary.ι j ≫ F))
          (ExtSimplex.map a.toOrderHom (ExtSimplex.vertex 0)) =
        e (ExtSimplex.map b.toOrderHom (ExtSimplex.vertex 0)) := by
      intro j a b h
      have hf : SSet.stdSimplex.map a ≫ SSet.boundary.ι.{0} j =
          SSet.stdSimplex.map b ≫ SSet.boundary.ι.{0} 2 := by
        rw [← cancel_mono (∂Δ[2] : (Δ[2] : SSet.{0}).Subcomplex).ι, Category.assoc,
          Category.assoc, SSet.boundary.ι_ι, SSet.boundary.ι_ι]
        exact (SSet.stdSimplex.{0}.map_comp _ _).symm.trans
          ((congrArg (SSet.stdSimplex.{0}.map) h).trans (SSet.stdSimplex.{0}.map_comp _ _))
      have hc := congrArg (fun φ => SSet.yonedaEquiv (φ ≫ F)) hf
      simp only [Category.assoc, ← SSet.yonedaEquiv_naturality] at hc
      exact congrArg (fun σ : C(ExtSimplex 0, X) => σ (ExtSimplex.vertex 0)) hc
    fin_cases i
    · have h := key (j := 1) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
        (by decide)
      rw [hface 1 (by decide), ExtSimplex.map_vertex] at h
      exact h.symm
    · have h := key (j := 0) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
        (by decide)
      rw [hface 0 (by decide), ExtSimplex.map_vertex, ExtSimplex.map_vertex] at h
      exact h.symm
  obtain ⟨τ, hτ⟩ := exists_triangle_of_loop _ e (hvert 0) (hvert 1)
  let τ' : (ContinuousMap.yonedaPresheaf extSimplexTop X) _⦋2⦌ := τ
  refine ⟨SSet.yonedaEquiv.symm τ', SSet.boundary.hom_ext fun j => ?_⟩
  apply SSet.yonedaEquiv.injective
  rw [← Category.assoc, SSet.boundary.ι_ι, SSet.stdSimplex.yonedaEquiv_δ_comp,
    Equiv.apply_symm_apply]
  refine ContinuousMap.ext fun z => (hτ j z).trans ?_
  split_ifs with hj
  · subst hj
    rfl
  · exact (congrArg (fun σ : C(ExtSimplex 1, X) => σ z) (hface j hj)).symm

end Singular

end FusionFieldTheory
