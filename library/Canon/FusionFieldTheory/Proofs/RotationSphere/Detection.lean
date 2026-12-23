/-
Loops of cells detected by composition with a lifted cell.
-/
import Canon.FusionFieldTheory.Proofs.RotationSphere.PathMorphisms
import Canon.Lemmas.FusionFieldTheory.ClosedCells.Lift
import Canon.Lemmas.HigherCat.HomotopyFiberProduct

/-!
# Loops of cells detected by composition

Let `p : E ⟶ B` send cells to their free ends: cells with a fixed end `c₀` are cells with any
end. A map homotopic to a constant one carries every loop to a loop whose morphism is the
identity.

## Main results

* `FusionFieldTheory.RotationSphere.fixedEndIncl`: cells with a fixed end as cells with any end.
* `FusionFieldTheory.RotationSphere.exists_conjugate_of_mk_eq`: loops under homotopic maps.
* `FusionFieldTheory.RotationSphere.homOfPath_eq_id_of_mk_eq_const`: loops under null maps.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace FusionFieldTheory.RotationSphere

open HigherCat

section Composite

variable {E B : SSet.{u}} (p : E ⟶ B) (c₀ : B _⦋0⦌)

/-- Cells with fixed end as cells with any end. -/
def fixedEndIncl : hoPullback p (SSet.const c₀ : Δ[0] ⟶ B) ⟶ hoPullback p (𝟙 B) :=
  hoPullback.map (𝟙 E) (SSet.const c₀) (𝟙 B) (by simp) (by simp)

/-- The end of a cell with fixed end. -/
theorem fixedEndIncl_snd :
    fixedEndIncl p c₀ ≫ hoPullback.snd p (𝟙 B) = SSet.const c₀ := by
  rw [fixedEndIncl, hoPullback.map_snd, SSet.comp_const]

end Composite

section Loop

/-- The triangle below the diagonal of the square. -/
def lowerTriangle : Δ[2] ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
  lift (SSet.stdSimplex.σ 1) (SSet.stdSimplex.σ 0)

/-- The triangle above the diagonal of the square. -/
def upperTriangle : Δ[2] ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
  lift (SSet.stdSimplex.σ 0) (SSet.stdSimplex.σ 1)

/-- The six edges of the two triangles, by their coordinates. -/
theorem triangle_edges :
    SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) ∧
      SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.stdSimplex.σ (0 : Fin 2) =
        (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) ∧
      SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) ∧
      SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.stdSimplex.σ (1 : Fin 2) =
        (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) ∧
      SSet.stdSimplex.δ (1 : Fin 3) ≫ SSet.stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) ∧
      SSet.stdSimplex.δ (1 : Fin 3) ≫ SSet.stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply SSet.yonedaEquiv.injective <;> decide

/-- **Homotopic maps carry a loop to conjugate loops.** -/
theorem exists_conjugate_of_mk_eq {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}
    [SSet.KanComplex (X.zeroSlice _⦋0⦌)] {K : SSet.{u}} {f f' : K ⟶ X.zeroSlice _⦋0⦌}
    (hf : HomotopyClass.mk f = HomotopyClass.mk f') {x y : X.Obj}
    {k₀ : K _⦋0⦌} (hk : f.app (op ⦋0⦌) k₀ = X.objZero x)
    (hk' : f'.app (op ⦋0⦌) k₀ = X.objZero y) (l : Δ[1] ⟶ K)
    (hl₀ : intervalVertex 0 ≫ l = SSet.const k₀) (hl₁ : intervalVertex 1 ≫ l = SSet.const k₀)
    (h₀ : intervalVertex 0 ≫ l ≫ f = SSet.const (X.objZero x))
    (h₁ : intervalVertex 1 ≫ l ≫ f = SSet.const (X.objZero x))
    (h₀' : intervalVertex 0 ≫ l ≫ f' = SSet.const (X.objZero y))
    (h₁' : intervalVertex 1 ≫ l ≫ f' = SSet.const (X.objZero y)) :
    ∃ α : hoCat.mk x ≅ hoCat.mk y,
      hoCat.homOfPath (l ≫ f) h₀ h₁ ≫ α.hom = α.hom ≫ hoCat.homOfPath (l ≫ f') h₀' h₁' := by
  obtain ⟨G⟩ := nonempty_homotopy_of_mk_eq hf
  let S : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X.zeroSlice _⦋0⦌ := l ▷ Δ[1] ≫ G.h
  let γ : Δ[1] ⟶ X.zeroSlice _⦋0⦌ := lift (SSet.const k₀) (𝟙 Δ[1]) ≫ G.h
  let d : Δ[1] ⟶ X.zeroSlice _⦋0⦌ := lift (𝟙 Δ[1]) (𝟙 Δ[1]) ≫ S
  have hγ₀ : intervalVertex 0 ≫ γ = SSet.const (X.objZero x) := by
    rw [← hk, ← SSet.const_comp, ← G.h₀]
    simp only [γ, ← Category.assoc]
    congr 1
  have hγ₁ : intervalVertex 1 ≫ γ = SSet.const (X.objZero y) := by
    rw [← hk', ← SSet.const_comp, ← G.h₁]
    simp only [γ, ← Category.assoc]
    congr 1
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ := triangle_edges.{u}
  have hv₀ : l.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) = k₀ := by
    have := congrArg SSet.yonedaEquiv hl₀
    rwa [intervalVertex, SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at this
  have hv₁ : l.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1) = k₀ := by
    have := congrArg SSet.yonedaEquiv hl₁
    rwa [intervalVertex, SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at this
  have left : SSet.stdSimplex.δ 2 ≫ upperTriangle ≫ S = γ := by
    simp only [S, γ, upperTriangle, ← Category.assoc]
    congr 1
    ext : 1 <;>
      simp only [Category.assoc, comp_lift, lift_fst, lift_snd, lift_fst_assoc, whiskerRight_fst,
        whiskerRight_snd, reassoc_of% e₂, e₁, SSet.const_comp, hv₀]
  have right : SSet.stdSimplex.δ 0 ≫ lowerTriangle ≫ S = γ := by
    simp only [S, γ, lowerTriangle, ← Category.assoc]
    congr 1
    ext : 1 <;>
      simp only [Category.assoc, comp_lift, lift_fst, lift_snd, lift_fst_assoc, whiskerRight_fst,
        whiskerRight_snd, reassoc_of% e₄, e₃, SSet.const_comp, hv₁]
  have bottom : SSet.stdSimplex.δ 2 ≫ lowerTriangle ≫ S = l ≫ f := by
    rw [← G.h₀]
    simp only [S, lowerTriangle, ← Category.assoc]
    congr 1
    ext : 1 <;>
      simp only [Category.assoc, comp_lift, lift_fst, lift_snd, lift_fst_assoc, whiskerRight_fst,
        whiskerRight_snd, reassoc_of% e₁, e₂, SSet.comp_const, SSet.ι₀,
        Category.comp_id]
  have top : SSet.stdSimplex.δ 0 ≫ upperTriangle ≫ S = l ≫ f' := by
    rw [← G.h₁]
    simp only [S, upperTriangle, ← Category.assoc]
    congr 1
    ext : 1 <;>
      simp only [Category.assoc, comp_lift, lift_fst, lift_snd, lift_fst_assoc, whiskerRight_fst,
        whiskerRight_snd, reassoc_of% e₃, e₄, SSet.comp_const, SSet.ι₁,
        Category.comp_id]
  have diagL : SSet.stdSimplex.δ 1 ≫ lowerTriangle ≫ S = d := by
    simp only [d, lowerTriangle, ← Category.assoc]
    congr 1
    ext : 1 <;>
      simp only [comp_lift, lift_fst, lift_snd, e₅, e₆]
  have diagU : SSet.stdSimplex.δ 1 ≫ upperTriangle ≫ S = d := by
    simp only [d, upperTriangle, ← Category.assoc]
    congr 1
    ext : 1 <;>
      simp only [comp_lift, lift_fst, lift_snd, e₅, e₆]
  have hd₀ : intervalVertex 0 ≫ d = SSet.const (X.objZero x) := by
    rw [← hγ₀]
    simp only [d, γ, S, intervalVertex, ← Category.assoc]
    congr 1
    ext : 1 <;> simp only [Category.assoc, comp_lift, lift_fst, lift_snd, whiskerRight_fst,
      whiskerRight_snd, SSet.comp_const, Category.comp_id, lift_fst_assoc, SSet.const_comp, hv₀]
  have hd₁ : intervalVertex 1 ≫ d = SSet.const (X.objZero y) := by
    rw [← hγ₁]
    simp only [d, γ, S, intervalVertex, ← Category.assoc]
    congr 1
    ext : 1 <;> simp only [Category.assoc, comp_lift, lift_fst, lift_snd, whiskerRight_fst,
      whiskerRight_snd, SSet.comp_const, Category.comp_id, lift_fst_assoc, SSet.const_comp, hv₁]
  have e' := homOfPath_triangle (lowerTriangle ≫ S) bottom right diagL
    h₀ h₁ hγ₀ hγ₁ hd₀ hd₁
  have e := homOfPath_triangle (upperTriangle ≫ S)
    left top diagU hγ₀ hγ₁ h₀' h₁' hd₀ hd₁
  have := isIso_homOfPath_of_kan γ hγ₀ hγ₁
  exact ⟨asIso (hoCat.homOfPath γ hγ₀ hγ₁), e'.trans e.symm⟩

/-- **A null map carries loops to loops with trivial morphism.** -/
theorem homOfPath_eq_id_of_mk_eq_const {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}
    [SSet.KanComplex (X.zeroSlice _⦋0⦌)] {K : SSet.{u}} {f : K ⟶ X.zeroSlice _⦋0⦌}
    {x y : X.Obj} (hf : HomotopyClass.mk f = HomotopyClass.mk (SSet.const (X.objZero y)))
    {k₀ : K _⦋0⦌} (hk : f.app (op ⦋0⦌) k₀ = X.objZero x) (l : Δ[1] ⟶ K)
    (hl₀ : intervalVertex 0 ≫ l = SSet.const k₀) (hl₁ : intervalVertex 1 ≫ l = SSet.const k₀)
    (h₀ : intervalVertex 0 ≫ l ≫ f = SSet.const (X.objZero x))
    (h₁ : intervalVertex 1 ≫ l ≫ f = SSet.const (X.objZero x)) :
    hoCat.homOfPath (l ≫ f) h₀ h₁ = 𝟙 (hoCat.mk x) := by
  obtain ⟨α, hα⟩ := exists_conjugate_of_mk_eq hf hk (const_app_vertex _ _) l hl₀ hl₁ h₀ h₁
    (by simp [SSet.comp_const]) (by simp [SSet.comp_const])
  rw [← cancel_mono α.hom, hα, Category.id_comp]
  simp [SSet.comp_const, homOfPath_const_eq]

end Loop

end FusionFieldTheory.RotationSphere
