/-
Functors on the category of cobordisms modulo the local relations.
-/
import Canon.BarNatan.Bracket.DiskCob3l

/-!
# Functors on `Cob³/l(B)`

## Main definitions

* `BarNatan.DiskCob3l.lift F hF`: the functor on `Cob³/l(B)` that comes from a functor `F` on
  `Cob³(B)` which respects the local relations.

## Main results

* `BarNatan.DiskCob3l.mem_closure_homMk`: every morphism is a sum of cobordisms and of their
  negatives.
-/

open Set Metric Topology CategoryTheory

noncomputable section

namespace BarNatan

variable {B : Set ℂ}

namespace DiskCob3

variable {S S' : DiskCob3 B}

/-- Every formal combination of cobordisms is a sum of cobordisms and of their negatives. -/
theorem mem_closure_freeMk (x : freeOf S ⟶ freeOf S') :
    x ∈ AddSubgroup.closure {y : freeOf S ⟶ freeOf S' | ∃ C hC, y = freeMk C hC} := by
  induction x using Finsupp.induction_linear with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem hx hy
  | single f n =>
    obtain ⟨C, hC, rfl⟩ := exists_eq_homMk f
    have h : (Finsupp.single (homMk C hC) n : freeOf S ⟶ freeOf S') = n • freeMk C hC := by
      refine (Finsupp.smul_single_one _ _).symm.trans ?_
      rfl
    rw [h]
    refine zsmul_mem (AddSubgroup.subset_closure ?_) n
    exact ⟨C, hC, rfl⟩

end DiskCob3

namespace DiskCob3l

open DiskCob3

variable {S S' : DiskCob3 B}

/-- Every morphism is a sum of cobordisms and of their negatives. -/
theorem mem_closure_homMk (x : (proj B).obj S ⟶ (proj B).obj S') :
    x ∈ AddSubgroup.closure
      {y : (proj B).obj S ⟶ (proj B).obj S' | ∃ C hC, y = homMk C hC} := by
  let Q := CategoryTheory.Quotient.functor (Preadditive.idealRel (LocalRelation B))
  obtain ⟨x, rfl⟩ : ∃ y : freeOf S ⟶ freeOf S', Q.map y = x := Q.map_surjective x
  have hx := mem_closure_freeMk x
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨C, hC, rfl⟩ := hx
    exact AddSubgroup.subset_closure ⟨C, hC, rfl⟩
  | zero =>
    rw [Functor.map_zero]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [Functor.map_add]
    exact add_mem hx hy
  | neg x _ hx =>
    rw [Functor.map_neg]
    exact neg_mem hx

variable {D : Type} [Category.{0} D] [Preadditive D] (F : DiskCob3 B ⥤ D)

theorem lift_map_freeMk {C : Set (ℂ × ℝ)} (hC : IsCobordism S S' C) :
    (Free.lift ℤ F).map (freeMk C hC) = F.map (DiskCob3.homMk C hC) :=
  (Free.lift_map_single ℤ F _ 1).trans (one_smul ℤ _)

/-- A functor on `Cob³(B)` respects the local relations if it respects each of the relations `S`,
`T` and `4Tu`. -/
theorem lift_map_eq_zero
    (hS : ∀ {S S' : DiskCob3 B} {C C' : Set (ℂ × ℝ)} (hC : IsCobordism S S' C),
      IsCobordism S S' C' → C' ⊆ C →
      Nonempty (↥(C \ C') ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
      F.map (DiskCob3.homMk C hC) = 0)
    (hT : ∀ {S S' : DiskCob3 B} {C C' : Set (ℂ × ℝ)} (hC : IsCobordism S S' C)
      (hC' : IsCobordism S S' C'), C' ⊆ C → Nonempty (↥(C \ C') ≃ₜ Circle × Circle) →
      F.map (DiskCob3.homMk C hC) = 2 • F.map (DiskCob3.homMk C' hC'))
    (hTu : ∀ {S S' : DiskCob3 B} {C : Set (ℂ × ℝ)} {e : ℂ × ℝ → ℂ × ℝ}, IsCobordism S S' C →
      IsOpenEmbedding e → e '' closedBall 0 4 ⊆ interior CylinderCobordism.solidCylinder →
      C ∩ e '' closedBall 0 4 = e '' (closedBall 0 4 ∩ frontier blocks) →
      ∀ (h₁₂ : IsCobordism S S' (replaceInBall e (blocks ∪ box₁₂) C))
        (h₃₄ : IsCobordism S S' (replaceInBall e (blocks ∪ box₃₄) C))
        (h₁₃ : IsCobordism S S' (replaceInBall e (blocks ∪ box₁₃) C))
        (h₂₄ : IsCobordism S S' (replaceInBall e (blocks ∪ box₂₄) C)),
        F.map (DiskCob3.homMk _ h₁₂) + F.map (DiskCob3.homMk _ h₃₄) =
          F.map (DiskCob3.homMk _ h₁₃) + F.map (DiskCob3.homMk _ h₂₄))
    {x : freeOf S ⟶ freeOf S'} (hx : LocalRelation B x) : (Free.lift ℤ F).map x = 0 := by
  obtain ⟨C, C', hC, hC', h, f, rfl⟩ | ⟨C, C', hC, hC', h, f, rfl⟩ |
    ⟨C, e, hC, he, hball, hdiscs, h₁₂, h₃₄, h₁₃, h₂₄, rfl⟩ :
      IsSphereRelation (S := S) (S' := S') x ∨ IsTorusRelation (S := S) (S' := S') x ∨
        IsFourTubeRelation (S := S) (S' := S') x := hx
  · exact (lift_map_freeMk F hC).trans (hS hC hC' h f)
  · refine ((Free.lift ℤ F).map_sub ..).trans ?_
    rw [Functor.map_nsmul, sub_eq_zero]
    exact (lift_map_freeMk F hC).trans ((hT hC hC' h f).trans
      (congrArg (2 • ·) (lift_map_freeMk F hC').symm))
  · refine ((Free.lift ℤ F).map_sub ..).trans ?_
    rw [Functor.map_add, Functor.map_add, sub_eq_zero]
    exact (congrArg₂ (· + ·) (lift_map_freeMk F h₁₂) (lift_map_freeMk F h₃₄)).trans
      ((hTu hC he hball hdiscs h₁₂ h₃₄ h₁₃ h₂₄).trans
        (congrArg₂ (· + ·) (lift_map_freeMk F h₁₃) (lift_map_freeMk F h₂₄)).symm)

variable (hF : ∀ {S S' : DiskCob3 B} {x : freeOf S ⟶ freeOf S'}, LocalRelation B x →
  (Free.lift ℤ F).map x = 0)

/-- The additive functor on `Cob³/l(B)` that comes from a functor on `Cob³(B)` which respects the
local relations. -/
def lift : DiskCob3l B ⥤ D :=
  CategoryTheory.Quotient.lift _ (Free.lift ℤ F) fun _ _ _ _ h =>
    Preadditive.map_eq_of_idealRel _ (fun _ _ _ => hF) h

instance : (lift F hF).Additive where
  map_add {X Y f g} := by
    obtain ⟨f, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective f
    obtain ⟨g, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective g
    exact (Free.lift ℤ F).map_add

theorem lift_map_homMk {C : Set (ℂ × ℝ)} (hC : IsCobordism S S' C) :
    (lift F hF).map (homMk C hC) = F.map (DiskCob3.homMk C hC) :=
  lift_map_freeMk F hC

theorem proj_comp_lift : proj B ⋙ lift F hF = F := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun S S' f => ?_
  obtain ⟨C, hC, rfl⟩ := exists_eq_homMk f
  exact (lift_map_homMk F hF hC).trans ((Category.id_comp _).trans (Category.comp_id _)).symm

end DiskCob3l

end BarNatan
