/-
The objects of a product of spheres and a plane, from the saddle over them.
-/
import Canon.Lemmas.Bordism.Torus.BaseLoop
import Canon.Lemmas.Bordism.Torus.ProductMiddle

/-!
# Objects from saddles

On `B × ℝ²` with the coordinates `(x, y)` the circle `1/4 - (x - 1)² - y²` cut round the level `0`
is the closed 1-morphism `B × S¹ × ℝ`.  So when these closed 1-morphisms and the saddles over
`B × ℝ²` have invertible values, so have the objects `B × ℝ²`.

## Main definitions

* `HigherBord.Torus.SaddleInvertible Z a`: the saddles over `B × ℝ²` have invertible values.

## Main results

* `HigherBord.Torus.invHor_cell_cup_of_circleInvertible`: the cup over one structure.
* `HigherBord.Torus.objectInvertible_of_saddleInvertible`: the objects.
-/

noncomputable section

open Bundle Set Function CategoryTheory Simplicial Opposite HigherCat HigherCat.TwoFold
  FurtherTheorems.TorusCircles
open scoped ContDiff

namespace HigherBord.Torus

variable {κ : Type} {a : κ → ℕ} [Fintype κ]
  {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E] {n : ℕ}
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}
  {Z : (symmMonoidalFun (PBordStrGamma F E n (1 + 1)) C).Obj}

/-- The saddles over the products `B × ℝ²`, `B` the product of the spheres of dimensions `a`, have
invertible values for every structure. -/
def SaddleInvertible (Z : (symmMonoidalFun (PBordStrGamma F E n (1 + 1)) C).Obj) (a : κ → ℕ) :
    Prop :=
  ∀ (N : StructuredSubset F E n (PlaneSpace a)), N.carrier = sphereProd a ×ˢ univ →
    ∀ h : N.Fits (planeMap (fun x _ => x) saddleFun ∘ Prod.snd) Cuts.saddleSlab,
      InvVert C Z (N.cell _ ((contDiff_planeMap_cupFun_apply 0).comp contDiff_snd) _ h)

/-- **The cup over one structure on `B × ℝ²`** is invertible when the saddle and the circle are. -/
theorem invHor_cell_cup_of_circleInvertible (hC : IsSymmetricMonoidalComplete C)
    {hn : n = ∑ i, a i + 2} {N : StructuredSubset F E n (PlaneSpace a)}
    {hN : N.carrier = sphereProd a ×ˢ univ} (hP : CircleInvertible Z hn N hN)
    (hS : ∀ h : N.Fits (planeMap (fun x _ => x) saddleFun ∘ Prod.snd) Cuts.saddleSlab,
      InvVert C Z (N.cell _ ((contDiff_planeMap_cupFun_apply 0).comp contDiff_snd) _ h))
    (hK : N.Fits (planeMap (fun x _ => x) circleFun ∘ Prod.snd) Cuts.cupCuts) :
    InvHor C Z (N.cell _ ((contDiff_planeMap_cupFun_apply 1).comp contDiff_snd) _ hK) := by
  let I : Cuts 0 0 := Cuts.mk (IntSimplex.const 0 0 (-3) 3 (by norm_num))
    (IntSimplex.const 0 0 (-3) 3 (by norm_num))
  exact StructuredSubset.invHor_cell_cup hC (fits_snd N hN I) contDiff_snd
    (Fin.forall_fin_two.2 ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩) hS
    (hP.invHor_horFace_circle hC) hK

/-- **The objects `B × ℝ²` have invertible values when the saddles and the closed products
`B × S¹ × ℝ` have.** -/
theorem objectInvertible_of_saddleInvertible (hC : IsSymmetricMonoidalComplete C)
    (hn : n = ∑ i, a i + 2) (hP : ClosedInvertible Z (sphereDims a 1))
    (hS : SaddleInvertible Z a) : ObjectInvertible Z a := by
  intro N hN J
  let M : ℝ := 3 + |J.left 0 0| + |J.right 0 0| + |J.left 1 0| + |J.right 1 0|
  have hM : (-M) < M := by
    have := abs_nonneg (J.left 0 0); have := abs_nonneg (J.right 0 0)
    have := abs_nonneg (J.left 1 0); have := abs_nonneg (J.right 1 0)
    simp only [M]; linarith
  let K : Cuts 0 0 :=
    Cuts.mk (IntSimplex.const 0 0 (-M) M hM) (IntSimplex.const 0 0 (-M) M hM)
  let Q : Cuts 0 0 := Cuts.mk (IntSimplex.const 0 0 (-3) 3 (by norm_num))
    (IntSimplex.const 0 0 (-3) 3 (by norm_num))
  have hQ : Q.IsSquare := Fin.forall_fin_two.2 ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩
  have hKl : ∀ i j, K.left i j = -M := Fin.forall_fin_two.2 ⟨fun _ => rfl, fun _ => rfl⟩
  have hKr : ∀ i j, K.right i j = M := Fin.forall_fin_two.2 ⟨fun _ => rfl, fun _ => rfl⟩
  have one : ∀ i (j : Fin ((index 0 0 i).len + 1)), j = 0 :=
    Fin.forall_fin_two.2 ⟨fun j => Subsingleton.elim (α := Fin 1) _ _,
      fun j => Subsingleton.elim (α := Fin 1) _ _⟩
  have hb : ∀ i, -M ≤ J.left i 0 ∧ J.right i 0 ≤ M ∧ (3 : ℝ) ≤ M := by
    have := abs_nonneg (J.left 0 0); have := abs_nonneg (J.right 0 0)
    have := abs_nonneg (J.left 1 0); have := abs_nonneg (J.right 1 0)
    have := neg_abs_le (J.left 0 0); have := le_abs_self (J.right 0 0)
    have := neg_abs_le (J.left 1 0); have := le_abs_self (J.right 1 0)
    refine Fin.forall_fin_two.2 ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> simp only [M] <;> linarith
  obtain ⟨h₁, e₁⟩ := StructuredSubset.exists_cell_narrow (fits_snd N hN K) contDiff_snd J
    (fun i j => by rw [hKl, one i j]; exact (hb i).1)
    (fun i j => by rw [hKr, one i j]; exact (hb i).2.1)
  obtain ⟨h₂, e₂⟩ := StructuredSubset.exists_cell_narrow (fits_snd N hN K) contDiff_snd Q
    (fun i j => by rw [hKl, (hQ i j).1]; linarith [(hb i).2.2])
    (fun i j => by rw [hKr, (hQ i j).2]; linarith [(hb i).2.2])
  exact (invObj_toObj_congr hC (valueClass_congr C Z (e₁.symm.trans e₂))).2
    (StructuredSubset.invObj_cell_of_saddle_of_circle hC h₂ contDiff_snd hQ (hS N hN)
      ((circleInvertible_of_closedInvertible hC hP hn N hN).invHor_horFace_circle hC))

end HigherBord.Torus
