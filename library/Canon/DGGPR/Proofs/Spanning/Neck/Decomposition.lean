/-
Decompositions through the unit from cuts of an identity cylinder.
-/
import Canon.DGGPR.Proofs.Spanning.Neck.CouponFigure
import Canon.DGGPR.Proofs.Spanning.Neck.Exterior
import Canon.DGGPR.Proofs.Spanning.Neck.Step
import Canon.DGGPR.Proofs.Spanning.Neck.UnionCut

/-!
# Decompositions from cut identity cylinders

Let an identity cylinder of `R` be cut along one sphere in a family of ways, each cut a composite
through the empty surface, and let the value of a closed cobordism be a fixed combination of the
values of such cuts along any sphere.  Beside every surface and closed off in every way, the cuts
of the cylinder are cuts along one sphere, so the identity of `R` decomposes through the unit.

## Main definitions

* `DGGPR.Spanning.IsCutThroughUnit`, `DGGPR.Spanning.IsCutRelation`.

## Main results

* `DGGPR.Spanning.exists_isUnitDecomposition_of_cuts`: the decomposition.
* `DGGPR.Spanning.exists_rowSphere_decomposition`: for a sphere with a row, by dual families.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory DGGPR.Universal RibbonGraphB

noncomputable section

universe w v u

namespace DGGPR.Spanning

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- An identity cylinder of `R` is cut along one sphere in the ways `K`, each time into a composite
through the empty surface, with the figures `F₁` and `F₂` in the balls. -/
def IsCutThroughUnit {K : Type*} (R : DecoratedSurface C) (F₁ F₂ : K → Figure C) : Prop :=
  ∃ (I : DecoratedCobordism R R) (_ : I.IsAdmissible)
    (ι : ℝ × ℝ × ℝ → I.toBordismB.carrier),
    I.IsMappingCylinder (Diffeomorph.refl (𝓡 2) R.surface.carrier ∞) ∧
    ∀ a, ∃ (A : DecoratedCobordism R DecoratedSurface.empty) (_ : A.IsAdmissible)
      (B : DecoratedCobordism DecoratedSurface.empty R) (_ : B.IsAdmissible)
      (N : DecoratedCobordism R R) (e : N.toBordismB.carrier → I.toBordismB.carrier)
      (φ₁ φ₂ : ℝ × ℝ × ℝ → N.toBordismB.carrier),
      A.IsGluing B N ∧ I.IsSphereCut N e φ₁ φ₂ (F₁ a) (F₂ a) ∧
        ∀ p ∈ cutShell, e (φ₁ p) = ι p

variable {k : Type w} [Field k]

/-- The value of a closed admissible cobordism is the combination, with the coefficients `c` and
the ways `sel`, of the values of its cuts along one sphere with the figures `F₁` and `F₂`. -/
def IsCutRelation
    (Z : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty → k)
    {K : Type*} (F₁ F₂ : K → Figure C) {n : ℕ} (sel : Fin n → K) (c : Fin n → k) : Prop :=
  ∀ X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty,
    X.IsAdmissible → ∀ (ι : ℝ × ℝ × ℝ → X.toBordismB.carrier)
      (X' : K → DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
        DecoratedSurface.empty),
      (∀ a, (X' a).IsAdmissible) →
      (∀ a, ∃ (e : (X' a).toBordismB.carrier → X.toBordismB.carrier)
        (φ₁ φ₂ : ℝ × ℝ × ℝ → (X' a).toBordismB.carrier),
          X.IsSphereCut (X' a) e φ₁ φ₂ (F₁ a) (F₂ a) ∧ ∀ p ∈ cutShell, e (φ₁ p) = ι p) →
      Z X = ∑ j, c j * Z (X' (sel j))

variable {L : CobordismLaws C}
  {Z : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty → k}
  {hcongr : ∀ X X' : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty, X.IsAdmissible → X'.IsAdmissible → X.IsDiffeomorphic X' → Z X = Z X'}

/-- **The decomposition from cuts.** A relation between the values of cuts along one sphere and
cuts of the identity cylinder of `R` through the empty surface decompose the identity of `R`
through the unit. -/
theorem exists_isUnitDecomposition_of_cuts
    {K : Type*} {R : DecoratedSurface C} {F₁ F₂ : K → Figure C}
    (hR : IsCutThroughUnit R F₁ F₂) {n : ℕ} {sel : Fin n → K} {c : Fin n → k}
    (hrel : IsCutRelation Z F₁ F₂ sel c) :
    ∃ (f : Fin n → ((⟨R⟩ : Cob L) ⟶ 𝟙_ (Cob L))) (G : Fin n → (𝟙_ (Cob L) ⟶ ⟨R⟩)),
      IsUnitDecomposition (value hcongr) f G c := by
  obtain ⟨I, hI, ι, hcyl, hcuts⟩ := hR
  choose A hA B hB N e φ₁ φ₂ hAB hcut hι using hcuts
  refine ⟨fun j => Cob.homMk (A (sel j)) (hA _), fun j => Cob.homMk (B (sel j)) (hB _),
    fun S x y => ?_⟩
  obtain ⟨Wx, hWx, rfl⟩ := Cob.exists_homMk x
  obtain ⟨Wy, hWy, rfl⟩ := Cob.exists_homMk y
  have hN : ∀ a, (N a).IsAdmissible := fun a => (hAB a).isAdmissible (hA a) (hB a)
  let J : {J : DecoratedCobordism S.surface S.surface // J.IsAdmissible} :=
    Cob.cylinder L (SurfaceIso.refl S.surface)
  let U := Cob.union L ⟨I, hI⟩ J
  let U' := fun a => Cob.union L ⟨N a, hN a⟩ J
  let X := Cob.glue ⟨Wx, hWx⟩ (Cob.glue U ⟨Wy, hWy⟩)
  let X' := fun a => Cob.glue ⟨Wx, hWx⟩ (Cob.glue (U' a) ⟨Wy, hWy⟩)
  have hone : 𝟙 ((⟨R⟩ : Cob L) ⊗ S) = Cob.homMk U.1 U.2 := by
    rw [← id_tensorHom_id]
    refine Eq.trans ?_ (Cob.homMk_tensor (L := L) (S := ⟨R⟩) (T := ⟨R⟩) hI J.2 U.2
      (Cob.isDisjointUnion_union (L := L) ⟨I, hI⟩ J))
    exact congrArg (· ⊗ₘ _) ((Cob.ofIso_refl _).symm.trans
      (Cob.ofIso_eq_homMk (L := L) (S := ⟨R⟩) (T := ⟨R⟩) (SurfaceIso.refl R) hI hcyl))
  have htwo : ∀ j, (Cob.homMk (L := L) (S := ⟨R⟩) (T := ⟨DecoratedSurface.empty⟩) (A (sel j))
      (hA _) ≫ Cob.homMk (L := L) (T := ⟨R⟩) (B (sel j)) (hB _)) ▷ S =
      Cob.homMk (U' (sel j)).1 (U' (sel j)).2 := fun j => by
    refine (congrArg (· ▷ S) (Cob.homMk_comp (L := L) (S := ⟨R⟩) (T := ⟨DecoratedSurface.empty⟩)
      (U := ⟨R⟩) (hA _) (hB _) (hN _) (hAB (sel j)))).trans ?_
    exact Cob.homMk_tensor (L := L) (S := ⟨R⟩) (T := ⟨R⟩) (hN _) J.2 _
      (Cob.isDisjointUnion_union (L := L) ⟨N (sel j), hN _⟩ J)
  obtain ⟨a, ha⟩ :=
    DecoratedCobordism.IsSphereCut.union_left (Cob.isDisjointUnion_union (L := L) ⟨I, hI⟩ J)
  obtain ⟨b, hb⟩ :=
    DecoratedCobordism.IsSphereCut.glue_left (Cob.isGluing_glue U ⟨Wy, hWy⟩)
  obtain ⟨d, hd⟩ :=
    DecoratedCobordism.IsSphereCut.glue_right (Cob.isGluing_glue ⟨Wx, hWx⟩ (Cob.glue U ⟨Wy, hWy⟩))
  have hX : ∀ a', ∃ (E : (X' a').1.toBordismB.carrier → X.1.toBordismB.carrier)
      (ψ₁ ψ₂ : ℝ × ℝ × ℝ → (X' a').1.toBordismB.carrier),
        X.1.IsSphereCut (X' a').1 E ψ₁ ψ₂ (F₁ a') (F₂ a') ∧
          ∀ p ∈ cutShell, E (ψ₁ p) = d (b (a (ι p))) := fun a' => by
    obtain ⟨i₁, E₁, h₁, hE₁⟩ := ha (hcut a')
      (Cob.isDisjointUnion_union (L := L) ⟨N a', hN a'⟩ J)
    obtain ⟨i₂, E₂, h₂, hE₂⟩ := hb h₁ (Cob.isGluing_glue (U' a') ⟨Wy, hWy⟩)
    obtain ⟨i₃, E₃, h₃, hE₃⟩ :=
      hd h₂ (Cob.isGluing_glue ⟨Wx, hWx⟩ (Cob.glue (U' a') ⟨Wy, hWy⟩))
    refine ⟨E₃, _, _, h₃, fun p hp => ?_⟩
    simp only [Function.comp_apply]
    rw [hE₃, hE₂, hE₁, hι a' p hp]
  calc value hcongr (Cob.homMk Wx hWx ≫ Cob.homMk Wy hWy)
      = value hcongr (Cob.homMk Wx hWx ≫ Cob.homMk U.1 U.2 ≫ Cob.homMk Wy hWy) := by
        exact congrArg (fun m => value hcongr (Cob.homMk Wx hWx ≫ m))
          ((Category.id_comp _).symm.trans (congrArg (· ≫ Cob.homMk Wy hWy) hone))
    _ = ∑ j, c j * Z (X' (sel j)).1 :=
        hrel X.1 X.2 _ (fun a' => (X' a').1) (fun a' => (X' a').2) hX
    _ = _ := Finset.sum_congr rfl fun j _ => by
        rw [htwo j]
        rfl

/-- **A sphere with a row decomposes through the unit.**  It does when the identity cylinder of
the sphere is cut by every pair of coupons on the row and the closed value is `D` times the sum of
the cuts by dual families. -/
theorem exists_rowSphere_decomposition
    {row : List (C × Bool)} (hrow : row ≠ [])
    (hcut : IsCutThroughUnit (rowSphere row)
      (fun q : (rowObj row ⟶ 𝟙_ C) × (𝟙_ C ⟶ rowObj row) => capFigure row hrow q.1)
      fun q => cupFigure row hrow q.2)
    {n : ℕ} (x : Fin n → (𝟙_ C ⟶ rowObj row)) (y : Fin n → (rowObj row ⟶ 𝟙_ C)) {D : k}
    (hrel : IsCutRelation Z
      (fun q : (rowObj row ⟶ 𝟙_ C) × (𝟙_ C ⟶ rowObj row) => capFigure row hrow q.1)
      (fun q => cupFigure row hrow q.2) (fun j => (y j, x j)) fun _ => D) :
    ∃ (f : Fin n → ((⟨rowSphere row⟩ : Cob L) ⟶ 𝟙_ (Cob L)))
      (G : Fin n → (𝟙_ (Cob L) ⟶ ⟨rowSphere row⟩)),
      IsUnitDecomposition (value hcongr) f G fun _ => D :=
  exists_isUnitDecomposition_of_cuts hcut hrel

end DGGPR.Spanning

end
