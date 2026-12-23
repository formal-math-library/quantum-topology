/-
Loops of objects of a complete fold Segal space with trivial class.
-/
import Canon.HigherCat.DwyerKan.Witnesses.FibrewiseEquivalence
import Canon.HigherCat.HoCat.Witnesses.IsoEquivalent
import Canon.HigherCat.LoopAction
import Canon.FusionFieldTheory.Proofs.Core.PathArrow
import Canon.Lemmas.HigherCat.HoCat

/-!
# Loops with trivial class are null homotopic

A loop `q` of objects at `x` of a complete fold Segal space gives the automorphism
`HigherCat.hoCat.homOfPath q` of `x` in the homotopy category. If this is the identity, `q` is
homotopic to the constant loop relative to its ends.

* `FusionFieldTheory.π₀_mk_pathVertex_eq_of_homOfPath_eq`: paths with the same class lie in one
  component of the space of paths;
* `FusionFieldTheory.exists_triangle_of_homOfPath_eq_id`: a loop with trivial class bounds a
  triangle with two degenerate sides.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra SSet.modelCategoryQuillen

namespace FusionFieldTheory

open HigherCat HigherCat.NUpleSimplicialSpace

section Space

variable {K : SSet.{u}} {x y : K _⦋0⦌}

/-- A path from `x` to `y`, as a point of the space of paths between them. -/
def pathVertex (q : Δ[1] ⟶ K) (h₀ : intervalVertex 0 ≫ q = SSet.const x)
    (h₁ : intervalVertex 1 ≫ q = SSet.const y) :
    (hoPullback (SSet.const x : Δ[0] ⟶ K) (SSet.const y : Δ[0] ⟶ K)) _⦋0⦌ :=
  SSet.yonedaEquiv (hoPullback.mk (𝟙 Δ[0]) (𝟙 Δ[0]) (pathSpace.ofHom q)
    (by rw [pathSpace.ofHom_ev, Category.id_comp]; exact h₀.symm)
    (by rw [pathSpace.ofHom_ev, Category.id_comp]; exact h₁.symm))

/-- The image of the point of a path in the homotopy fibre over `(x, y)` of a map `e` that has a
section `t ≫ i` over the diagonal: the image of the start, with the constant path and the path. -/
theorem pathVertex_comp_map {I Y : SSet.{u}} (t : K ⟶ I) (i : I ⟶ Y) (e : Y ⟶ K ⊗ K)
    (he : lift (𝟙 K) (𝟙 K) ≫ 𝟙 _ = t ≫ i ≫ e) (q : Δ[1] ⟶ K)
    (h₀ : intervalVertex 0 ≫ q = SSet.const x) (h₁ : intervalVertex 1 ≫ q = SSet.const y)
    (w₀ : SSet.const x ≫ t ≫ i ≫ e = pathSpace.ofHom (lift (SSet.const x) q) ≫ pathSpace.ev _ 0)
    (w₁ : 𝟙 _ ≫ lift (SSet.const x) (SSet.const y) =
      pathSpace.ofHom (lift (SSet.const x) q) ≫ pathSpace.ev _ 1)
    (w : (SSet.const x ≫ t ≫ i) ≫ e = SSet.const x ≫ t ≫ i ≫ e)
    (hg₁ : lift (SSet.const x) (SSet.const y) ≫ 𝟙 (K ⊗ K) =
      𝟙 (Δ[0] : SSet.{u}) ≫ lift (SSet.const x) (SSet.const y)) :
    hoPullback.mk (𝟙 Δ[0]) (𝟙 Δ[0]) (pathSpace.ofHom q)
        (by rw [pathSpace.ofHom_ev, Category.id_comp]; exact h₀.symm)
        (by rw [pathSpace.ofHom_ev, Category.id_comp]; exact h₁.symm) ≫
        pathToDiagonalFibre (SSet.const x) (SSet.const y) ≫
          hoPullback.map t (𝟙 Δ[0]) (𝟙 (K ⊗ K)) he hg₁ ≫
            hoPullback.map i (𝟙 Δ[0]) (𝟙 (K ⊗ K)) (Category.comp_id _) hg₁ =
      hoPullback.mk (SSet.const x ≫ t ≫ i) (𝟙 Δ[0]) (pathSpace.ofHom (lift (SSet.const x) q))
        (w.trans w₀) w₁ := by
  apply hoPullback.hom_ext
  · rw [Category.assoc, Category.assoc, Category.assoc, hoPullback.map_fst,
      hoPullback.map_fst_assoc, ← Category.assoc (pathToDiagonalFibre _ _),
      pathToDiagonalFibre_fst, hoPullback.mk_fst, Category.assoc, hoPullback.mk_fst_assoc,
      Category.id_comp]
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · rw [Category.assoc, Category.assoc, Category.assoc, hoPullback.map_path,
      hoPullback.map_path_assoc]
    simp only [CategoryTheory.Functor.map_id, Category.comp_id]
    rw [pathToDiagonalFibre_path, hoPullback.mk_path, pathSpace.comp_pair,
      hoPullback.mk_fst_assoc, hoPullback.mk_path, Category.id_comp, pathSpace.const_comp_const]
    apply MonoidalClosed.uncurry_injective
    simp only [pathSpace.pair, pathSpace.ofHom, MonoidalClosed.uncurry_curry, comp_lift]

/-- Along a Kan fibration that is a monomorphism, into a Kan complex, two vertices whose images
lie in one component lie in one component: its image is a union of components. -/
theorem π₀_mk_eq_of_fibration_mono {E B : SSet.{u}} [SSet.KanComplex B] (p : E ⟶ B)
    [Fibration p] [Mono p] {v v' : E _⦋0⦌}
    (h : SSet.π₀.mk (p.app (op ⦋0⦌) v) = SSet.π₀.mk (p.app (op ⦋0⦌) v')) :
    SSet.π₀.mk v = SSet.π₀.mk v' := by
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq _ h
  obtain ⟨G, hG, hG₀⟩ := exists_lift_homotopy p 0 (SSet.const v : Δ[0] ⟶ E)
    (snd _ _ ≫ SSet.yonedaEquiv.symm e.edge) (by
      rw [lift_snd_assoc, SSet.const_comp]
      exact (intervalVertex_zero_comp_edge e).symm)
  let γ : Δ[1] ⟶ E := lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ G
  have hγ : γ ≫ p = SSet.yonedaEquiv.symm e.edge := by
    rw [Category.assoc, hG, lift_snd_assoc, Category.id_comp]
  have hv : ∀ i : Fin 2, intervalVertex i ≫
      lift (SSet.stdSimplex.isTerminalObj₀.from Δ[1]) (𝟙 _) =
      lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) := fun i => by
    rw [comp_lift, Category.comp_id]
    exact congrArg (lift · _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  have h0 : intervalVertex 0 ≫ γ = SSet.const v := by rw [reassoc_of% hv 0, hG₀]
  have h1 : intervalVertex 1 ≫ γ = SSet.const v' := by
    rw [← cancel_mono p, Category.assoc, hγ, intervalVertex_one_comp_edge, SSet.const_comp]
  exact (congrArg SSet.π₀.mk (SSet.yonedaEquiv_const v).symm).trans
    ((SSet.π₀.sound (edgeOfEndpoints γ (a := SSet.const v) (b := SSet.const v') h0 h1)).trans
      (congrArg SSet.π₀.mk (SSet.yonedaEquiv_const v')))

variable (Z : SimplicialObject SSet.{u}) (a b : (Z _⦋0⦌) _⦋0⦌)

/-- The point of a path, sent to its arrow, is the arrow with the constant path at its source and
the path at its target. -/
theorem pathToInvArrow_pathVertex (q : Δ[1] ⟶ Z _⦋0⦌)
    (h₀ : intervalVertex 0 ≫ q = SSet.const a) (h₁ : intervalVertex 1 ≫ q = SSet.const b) :
    (Core.invMapInclusion Z a b).app (op ⦋0⦌)
        ((Core.pathToInvArrow Z a b).app (op ⦋0⦌) (pathVertex q h₀ h₁)) =
      SSet.yonedaEquiv (mapSpace.pathPoint Z ((Z.σ 0).app (op ⦋0⦌) a) (SSet.const a) q
        (by rw [SSet.comp_const, mapSpace.edgeSource_σ]) (SSet.comp_const _ _)
        (by rw [h₀, mapSpace.edgeTarget_σ]) h₁) := by
  rw [pathVertex, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp]
  refine congrArg SSet.yonedaEquiv ?_
  have hσ : SSet.const a ≫ toInvSpace Z ≫ (invSpace Z).ι =
      (SSet.const ((Z.σ 0).app (op ⦋0⦌) a) : Δ[0] ⟶ Z _⦋1⦌) := by
    rw [toInvSpace_ι, SSet.const_comp]
  exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).trans
    ((pathVertex_comp_map (toInvSpace Z) (invSpace Z).ι (Core.endsMap Z) _ q h₀ h₁
      (by rw [pathSpace.ofHom_ev, Core.toInvSpace_endsMap, comp_lift, comp_lift,
        SSet.comp_const, Category.comp_id]; exact congrArg (lift _) h₀.symm)
      (by rw [pathSpace.ofHom_ev, Category.id_comp, comp_lift, SSet.comp_const]
          exact congrArg (lift _) h₁.symm)
      (by simp only [Category.assoc]) _).trans (hoPullback.mk_congr _ _ hσ rfl rfl))

end Space

section Triangle

/-- The last edge of the triangle collapses under the second degeneracy. -/
theorem δ_zero_σ_one : (SSet.stdSimplex.δ 0 : Δ[1] ⟶ Δ[2]) ≫ SSet.stdSimplex.σ 1 =
    SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{u}) _⦋0⦌) := by
  apply SSet.yonedaEquiv.injective
  ext i
  fin_cases i <;> rfl

/-- The first edge of the triangle collapses under the first degeneracy. -/
theorem δ_two_σ_zero : (SSet.stdSimplex.δ 2 : Δ[1] ⟶ Δ[2]) ≫ SSet.stdSimplex.σ 0 =
    SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌) := by
  apply SSet.yonedaEquiv.injective
  ext i
  fin_cases i <;> rfl

/-- The last edge of the triangle is kept by the first degeneracy. -/
theorem δ_zero_σ_zero : (SSet.stdSimplex.δ 0 : Δ[1] ⟶ Δ[2]) ≫ SSet.stdSimplex.σ 0 =
    𝟙 (Δ[1] : SSet.{u}) :=
  SSet.stdSimplex.{u}.δ_comp_σ_self (i := (0 : Fin 2))

/-- The diagonal of the triangle is kept by the first degeneracy. -/
theorem δ_one_σ_zero : (SSet.stdSimplex.δ 1 : Δ[1] ⟶ Δ[2]) ≫ SSet.stdSimplex.σ 0 =
    𝟙 (Δ[1] : SSet.{u}) :=
  SSet.stdSimplex.{u}.δ_comp_σ_succ (i := (0 : Fin 2))

/-- The diagonal of the triangle is kept by the second degeneracy. -/
theorem δ_one_σ_one : (SSet.stdSimplex.δ 1 : Δ[1] ⟶ Δ[2]) ≫ SSet.stdSimplex.σ 1 =
    𝟙 (Δ[1] : SSet.{u}) :=
  SSet.stdSimplex.{u}.δ_comp_σ_self (i := (1 : Fin 2))

/-- The first edge of the triangle is kept by the second degeneracy. -/
theorem δ_two_σ_one : (SSet.stdSimplex.δ 2 : Δ[1] ⟶ Δ[2]) ≫ SSet.stdSimplex.σ 1 =
    𝟙 (Δ[1] : SSet.{u}) :=
  SSet.stdSimplex.{u}.δ_comp_σ_succ (i := (1 : Fin 2))

variable {K : SSet.{u}} [SSet.KanComplex K] {x : K _⦋0⦌}

/-- In a Kan complex, if two triangles have a common diagonal `d`, the first with sides `q` and
constant and the second with constant sides, then `q` bounds a triangle with the other two sides
constant. -/
theorem exists_triangle_of_common_diagonal {q d : Δ[1] ⟶ K} {t₁ t₂ : Δ[2] ⟶ K}
    (a₂ : SSet.stdSimplex.δ 2 ≫ t₁ = q) (a₀ : SSet.stdSimplex.δ 0 ≫ t₁ = SSet.const x)
    (a₁ : SSet.stdSimplex.δ 1 ≫ t₁ = d) (b₂ : SSet.stdSimplex.δ 2 ≫ t₂ = SSet.const x)
    (b₀ : SSet.stdSimplex.δ 0 ≫ t₂ = SSet.const x) (b₁ : SSet.stdSimplex.δ 1 ≫ t₂ = d) :
    ∃ t : Δ[2] ⟶ K, SSet.stdSimplex.δ 2 ≫ t = q ∧ SSet.stdSimplex.δ 0 ≫ t = SSet.const x ∧
      SSet.stdSimplex.δ 1 ≫ t = SSet.const x := by
  let f : ∀ (j : Fin 4) (_ : j ≠ 1), Δ[2] ⟶ K := fun j _ => if j = 3 then t₂ else SSet.const x
  have hf : SSet.horn.IsCompatible f := by
    rw [SSet.horn.isCompatible_iff]
    intro j l hj hl hjl
    fin_cases j <;> fin_cases l <;> simp at hj hl hjl <;>
      (simp [f, SSet.comp_const, b₀]; try exact b₂.symm)
  obtain ⟨φ, hφ⟩ := hf.exists_lift_of_kanComplex
  have f₀ : SSet.stdSimplex.δ 0 ≫ φ = SSet.const x := hφ 0 (by decide)
  have f₂ : SSet.stdSimplex.δ 2 ≫ φ = SSet.const x := hφ 2 (by decide)
  have f₃ : SSet.stdSimplex.δ 3 ≫ φ = t₂ := hφ 3 (by decide)
  let t₃ := SSet.stdSimplex.δ 1 ≫ φ
  have c₀ : SSet.stdSimplex.δ 0 ≫ t₃ = SSet.const x := by
    have e : (SSet.stdSimplex.δ 0 : Δ[1] ⟶ Δ[2]) ≫ SSet.stdSimplex.δ 1 =
        SSet.stdSimplex.δ 0 ≫ SSet.stdSimplex.δ 0 :=
      SSet.stdSimplex.{u}.δ_comp_δ (n := 1) (i := 0) (j := 0) le_rfl
    rw [reassoc_of% e, f₀, SSet.comp_const]
  have c₁ : SSet.stdSimplex.δ 1 ≫ t₃ = SSet.const x := by
    have e : (SSet.stdSimplex.δ 1 : Δ[1] ⟶ Δ[2]) ≫ SSet.stdSimplex.δ 2 =
        SSet.stdSimplex.δ 1 ≫ SSet.stdSimplex.δ 1 :=
      SSet.stdSimplex.{u}.δ_comp_δ (n := 1) (i := 1) (j := 1) le_rfl
    rw [← reassoc_of% e, f₂, SSet.comp_const]
  have c₂ : SSet.stdSimplex.δ 2 ≫ t₃ = d := by
    have e : (SSet.stdSimplex.δ 1 : Δ[1] ⟶ Δ[2]) ≫ SSet.stdSimplex.δ 3 =
        SSet.stdSimplex.δ 2 ≫ SSet.stdSimplex.δ 1 :=
      SSet.stdSimplex.{u}.δ_comp_δ (n := 1) (i := 1) (j := 2) (by decide)
    rw [← reassoc_of% e, f₃, b₁]
  let g : ∀ (j : Fin 4) (_ : j ≠ 2), Δ[2] ⟶ K :=
    fun j _ => if j = 3 then t₁ else if j = 1 then t₃ else SSet.const x
  have hg : SSet.horn.IsCompatible g := by
    rw [SSet.horn.isCompatible_iff]
    intro j l hj hl hjl
    fin_cases j <;> fin_cases l <;> simp at hj hl hjl <;>
      simp [g, SSet.comp_const, a₀, a₁, c₀, c₂]
  obtain ⟨ψ, hψ⟩ := hg.exists_lift_of_kanComplex
  have g₀ : SSet.stdSimplex.δ 0 ≫ ψ = SSet.const x := hψ 0 (by decide)
  have g₁ : SSet.stdSimplex.δ 1 ≫ ψ = t₃ := hψ 1 (by decide)
  have g₃ : SSet.stdSimplex.δ 3 ≫ ψ = t₁ := hψ 3 (by decide)
  refine ⟨SSet.stdSimplex.δ 2 ≫ ψ, ?_, ?_, ?_⟩
  · have e : (SSet.stdSimplex.δ 2 : Δ[1] ⟶ Δ[2]) ≫ SSet.stdSimplex.δ 3 =
        SSet.stdSimplex.δ 2 ≫ SSet.stdSimplex.δ 2 :=
      SSet.stdSimplex.{u}.δ_comp_δ (n := 1) (i := 2) (j := 2) le_rfl
    rw [← reassoc_of% e, g₃, a₂]
  · have e : (SSet.stdSimplex.δ 0 : Δ[1] ⟶ Δ[2]) ≫ SSet.stdSimplex.δ 2 =
        SSet.stdSimplex.δ 1 ≫ SSet.stdSimplex.δ 0 :=
      SSet.stdSimplex.{u}.δ_comp_δ (n := 1) (i := 0) (j := 1) (by decide)
    rw [reassoc_of% e, g₀, SSet.comp_const]
  · have e : (SSet.stdSimplex.δ 1 : Δ[1] ⟶ Δ[2]) ≫ SSet.stdSimplex.δ 2 =
        SSet.stdSimplex.δ 1 ≫ SSet.stdSimplex.δ 1 :=
      SSet.stdSimplex.{u}.δ_comp_δ (n := 1) (i := 1) (j := 1) le_rfl
    rw [reassoc_of% e, g₁, c₁]

/-- A loop in the component of the constant loop in the space of loops bounds a triangle with the
other two sides constant. -/
theorem exists_triangle_of_π₀_mk_pathVertex_eq (q : Δ[1] ⟶ K)
    (h₀ : intervalVertex 0 ≫ q = SSet.const x) (h₁ : intervalVertex 1 ≫ q = SSet.const x)
    (h : SSet.π₀.mk (pathVertex q h₀ h₁) = SSet.π₀.mk
      (pathVertex (SSet.const x) (SSet.comp_const (intervalVertex 0) x)
        (SSet.comp_const (intervalVertex 1) x))) :
    ∃ t : Δ[2] ⟶ K, SSet.stdSimplex.δ 2 ≫ t = q ∧ SSet.stdSimplex.δ 0 ≫ t = SSet.const x ∧
      SSet.stdSimplex.δ 1 ≫ t = SSet.const x := by
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have : SSet.KanComplex (hoPullback (SSet.const x : Δ[0] ⟶ K) (SSet.const x : Δ[0] ⟶ K)) :=
    kanComplex_hoPullback _ _
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq _ h
  let E : Δ[1] ⟶ pathSpace K := SSet.yonedaEquiv.symm e.edge ≫ hoPullback.path _ _
  let H : Δ[1] ⊗ Δ[1] ⟶ K := MonoidalClosed.uncurry E
  have side : ∀ (i : Fin 2) (p : Δ[1] ⟶ K), intervalVertex i ≫ E = pathSpace.ofHom p →
      lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ H = p := fun i p hp => by
    have := congrArg MonoidalClosed.uncurry hp
    rw [pathSpace.ofHom, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_left,
      whiskerLeft_intervalVertex] at this
    have h' := congrArg (lift (𝟙 Δ[1]) (SSet.stdSimplex.isTerminalObj₀.from _) ≫ ·) this
    simp only [Category.assoc, lift_fst_assoc, Category.id_comp] at h'
    exact h'
  have s₀ : lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ H = q := by
    refine side 0 q ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      ((intervalVertex_zero_comp_edge e).trans ((SSet.yonedaEquiv_symm_zero _).symm.trans
        (Equiv.symm_apply_apply _ _)))).trans (hoPullback.mk_path _ _ _ _ _))
  have s₁ : lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ H =
      SSet.const x := by
    refine side 1 _ ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      ((intervalVertex_one_comp_edge e).trans ((SSet.yonedaEquiv_symm_zero _).symm.trans
        (Equiv.symm_apply_apply _ _)))).trans (hoPullback.mk_path _ _ _ _ _))
  have u₀ : ∀ i : Fin 2, lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 Δ[1]) ≫ H =
      SSet.const x := fun i => by
    refine Eq.trans (pathSpace.comp_ev E i).symm ?_
    fin_cases i
    · exact (show E ≫ pathSpace.ev K 0 = SSet.const x by
        rw [Category.assoc, ← hoPullback.condition₀, SSet.comp_const, SSet.comp_const])
    · exact (show E ≫ pathSpace.ev K 1 = SSet.const x by
        rw [Category.assoc, ← hoPullback.condition₁, SSet.comp_const, SSet.comp_const])
  refine exists_triangle_of_common_diagonal (d := lift (𝟙 Δ[1]) (𝟙 Δ[1]) ≫ H)
    (t₁ := lift (SSet.stdSimplex.σ 1) (SSet.stdSimplex.σ 0) ≫ H)
    (t₂ := lift (SSet.stdSimplex.σ 0) (SSet.stdSimplex.σ 1) ≫ H) ?_ ?_ ?_ ?_ ?_ ?_
  all_goals rw [← Category.assoc, comp_lift]
  all_goals first
    | rw [δ_two_σ_one, δ_two_σ_zero, s₀]
    | rw [δ_zero_σ_one, δ_zero_σ_zero, u₀]
    | rw [δ_two_σ_one, δ_two_σ_zero, u₀]
    | rw [δ_zero_σ_one, δ_zero_σ_zero, s₁]
    | rw [δ_one_σ_one, δ_one_σ_zero]

end Triangle

section Complete

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)} {x y : X.Obj}

/-- In a complete fold Segal space two paths of objects with the same class lie in one component
of the space of paths. -/
theorem π₀_mk_pathVertex_eq_of_homOfPath_eq (hX : IsCompleteNFoldSegal X)
    (q q' : Δ[1] ⟶ X.zeroSlice _⦋0⦌)
    (h₀ : intervalVertex 0 ≫ q = SSet.const (X.objZero x))
    (h₁ : intervalVertex 1 ≫ q = SSet.const (X.objZero y))
    (h₀' : intervalVertex 0 ≫ q' = SSet.const (X.objZero x))
    (h₁' : intervalVertex 1 ≫ q' = SSet.const (X.objZero y))
    (h : hoCat.homOfPath q h₀ h₁ = hoCat.homOfPath q' h₀' h₁') :
    SSet.π₀.mk (pathVertex q h₀ h₁) = SSet.π₀.mk (pathVertex q' h₀' h₁') := by
  have hZ := isCompleteSegalSpace_zeroSlice hX
  have := hZ.1.1 0
  have := hZ.1.1 1
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have := kanComplex_tensor (X.zeroSlice _⦋0⦌) (X.zeroSlice _⦋0⦌)
  have := kanComplex_invSpace hZ.1.1
  have : SSet.KanComplex (hoPullback (SSet.const (X.objZero x) : Δ[0] ⟶ X.zeroSlice _⦋0⦌)
      (SSet.const (X.objZero y) : Δ[0] ⟶ X.zeroSlice _⦋0⦌)) := kanComplex_hoPullback _ _
  have : SSet.KanComplex (Core.invMapSpace X.zeroSlice (X.objZero x) (X.objZero y)) :=
    kanComplex_hoPullback _ _
  have : SSet.KanComplex (mapSpace X.zeroSlice (X.objZero x) (X.objZero y)) :=
    kanComplex_hoPullback _ _
  have : Fibration (Core.invMapInclusion X.zeroSlice (X.objZero x) (X.objZero y)) :=
    Core.fibration_invMapInclusion _ _ _ hZ.1.1
  have hπ := π₀_mk_eq_of_homMk_eq hX h
  have hπ' := (congrArg SSet.π₀.mk (pathToInvArrow_pathVertex X.zeroSlice _ _ q h₀ h₁)).trans
    (hπ.trans (congrArg SSet.π₀.mk (pathToInvArrow_pathVertex X.zeroSlice _ _ q' h₀' h₁')).symm)
  refine (Core.isWeakEquivalence_pathToInvArrow _ _ _ hZ).bijective_mapπ₀.1 ?_
  change SSet.π₀.mk _ = SSet.π₀.mk _
  have : Mono (Core.invMapInclusion X.zeroSlice (X.objZero x) (X.objZero y)) :=
    MorphismProperty.of_isPullback (P := MorphismProperty.monomorphisms _)
      (Core.isPullback_invMapInclusion _ _ _).flip
      (MorphismProperty.monomorphisms.infer_property (invSpace X.zeroSlice).ι)
  exact π₀_mk_eq_of_fibration_mono _ hπ'

/-- In a complete fold Segal space a loop of objects whose class is the identity bounds a
triangle with the other two sides constant. -/
theorem exists_triangle_of_homOfPath_eq_id (hX : IsCompleteNFoldSegal X)
    (q : Δ[1] ⟶ X.zeroSlice _⦋0⦌)
    (h₀ : intervalVertex 0 ≫ q = SSet.const (X.objZero x))
    (h₁ : intervalVertex 1 ≫ q = SSet.const (X.objZero x))
    (h : hoCat.homOfPath q h₀ h₁ = 𝟙 (hoCat.mk x)) :
    ∃ t : Δ[2] ⟶ X.zeroSlice _⦋0⦌, SSet.stdSimplex.δ 2 ≫ t = q ∧
      SSet.stdSimplex.δ 0 ≫ t = SSet.const (X.objZero x) ∧
        SSet.stdSimplex.δ 1 ≫ t = SSet.const (X.objZero x) := by
  have := (isCompleteSegalSpace_zeroSlice hX).1.1 0
  refine exists_triangle_of_π₀_mk_pathVertex_eq q h₀ h₁
    (π₀_mk_pathVertex_eq_of_homOfPath_eq hX q _ h₀ h₁ _ _
      (h.trans (Eq.trans (hoCat.homMk_idHom x).symm ?_)))
  exact congrArg hoCat.homMk (((mapSpace.yonedaEquiv_pathPoint_const X.zeroSlice _
    (mapSpace.edgeSource_σ _ _) (mapSpace.edgeTarget_σ _ _)).trans
    ((mapSpace.idPoint_eq_point _ _).symm.trans (X.idHom_eq_idPoint x).symm)).symm)

end Complete

end FusionFieldTheory

end
