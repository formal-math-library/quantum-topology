/-
Full turns of the strands of a decorated sphere.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.PushAction
import Canon.Lemmas.TensorCat.Shadow.Transpositions

/-!
# Full turns of bent strands

When the lower row of a decorated sphere is bent up, full turns of its strands are full turns of
their duals.

## Main results

* `DefectTQFT.RTDefect.MappingCylinder.equatorEquiv_fullTurns`
-/

open CategoryTheory MonoidalCategory TensorCat

noncomputable section

universe w v u

namespace DefectTQFT.RTDefect.MappingCylinder

section Bend

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]
  [RightRigidCategory B] {θ : 𝟭 B ≅ 𝟭 B} (hθ : IsRibbon θ)

include hθ

/-- Full turns pass between the two factors of a vector. -/
theorem comp_fullTurns_slide (c : ℤ) {A Z : B} (f : 𝟙_ B ⟶ A ⊗ Z) :
    f ≫ (fullTurns θ c A).hom ▷ Z = f ≫ A ◁ (fullTurns θ c Z).hom := by
  have key (c : ℤ) : f ≫ (fullTurns θ (c + 1) A).hom ▷ Z = f ≫ A ◁ (fullTurns θ (c + 1) Z).hom ↔
      f ≫ (fullTurns θ c A).hom ▷ Z = f ≫ A ◁ (fullTurns θ c Z).hom := by
    rw [fullTurns_add, fullTurns_add, fullTurns_one, fullTurns_one, Iso.trans_hom, Iso.trans_hom,
      comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, ← Category.assoc, ← Category.assoc]
    exact (Eq.congr_right (Shadow.comp_twist_slide hθ _).symm).trans (cancel_mono (θ.hom.app A ▷ Z))
  induction c with
  | zero => simp
  | succ n ih => exact (key _).2 ih
  | pred n ih => exact (key _).1 (by rwa [sub_add_cancel])

variable [LeftRigidCategory B] {ι : Type w} (V : ι → B)

/-- Full turns of the strands of a lower row are full turns of their duals when the row is bent
up. -/
theorem bendEquiv_fullTurns : ∀ {n m N : ℕ} (h : n + m = N) (X : Fin n → ι) (Y : Fin m → Bool × ι)
    (a : Fin n → ℤ) (b : Fin m → Bool × ℤ)
    (f : (orderedTensor fun i => V (X i)) ⟶ orderedTensor fun i => endObj V (Y i)),
    bendEquiv V h X Y (orderedTensorHom (fun i => (fullTurns θ (a i) _).hom) ≫ f ≫
        orderedTensorHom fun i => (fullTurns θ (b i).2 _).hom) =
      bendEquiv V h X Y f ≫ orderedTensorHom fun i => (fullTurns θ (bentRow h a b i).2 _).hom
  | 0, m, N, h, X, Y, a, b, f => by
    obtain rfl : N = m := by omega
    exact (Category.comp_id _).trans ((Category.id_comp _).trans
      (congrArg (· ≫ orderedTensorHom fun i => (fullTurns θ (b i).2 _).hom)
        (Category.comp_id f).symm))
  | n + 1, m, N, h, X, Y, a, b, f => by
    have key {A A' R S : B} [ExactPairing A' A] (c : ℤ) (t : R ⟶ R) (f : A ⊗ R ⟶ S) (s : S ⟶ S) :
        tensorLeftHomEquiv R A' A S (((fullTurns θ c A).hom ⊗ₘ t) ≫ f ≫ s) =
          t ≫ tensorLeftHomEquiv R A' A S f ≫ ((fullTurns θ c A').hom ⊗ₘ s) := by
      have h₁ := congrArg (· ▷ R ≫ (α_ A' A R).hom) (comp_fullTurns_slide hθ c (η_ A' A))
      simp only [comp_whiskerRight, Category.assoc, associator_naturality_left,
        associator_naturality_middle] at h₁
      suffices h₂ : (λ_ R).inv ≫ η_ A' A ▷ R ≫ (α_ A' A R).hom ≫ A' ◁ (fullTurns θ c A).hom ▷ R ≫
          A' ◁ A ◁ t ≫ A' ◁ f ≫ A' ◁ s = t ≫ (λ_ R).inv ≫ η_ A' A ▷ R ≫ (α_ A' A R).hom ≫
            A' ◁ f ≫ (fullTurns θ c A').hom ▷ S ≫ A' ◁ s by
        simpa [tensorLeftHomEquiv, MonoidalCategory.tensorHom_def] using h₂
      rw [← reassoc_of% h₁, whisker_exchange_assoc, ← whisker_exchange_assoc _ (A ◁ t),
        ← associator_naturality_right_assoc, ← whisker_exchange_assoc _ t,
        ← leftUnitor_inv_naturality_assoc]
    exact (congrArg (bendEquiv V (by omega) (fun i => X i.succ) (Fin.cons (false, X 0) Y))
      (key (A := V (X 0)) (A' := HasLeftDual.leftDual (V (X 0))) (a 0)
        (orderedTensorHom fun i => (fullTurns θ (a i.succ) _).hom) f _)).trans
        (bendEquiv_fullTurns (by omega) (fun i => X i.succ) (Fin.cons (false, X 0) Y)
          (fun i => a i.succ) (Fin.cons (false, a 0) b) _)

end Bend

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)} {d : SphereDrawing P E}
  [LeftRigidCategory (regionProduct E d.regions).carrier]

/-- Full turns of the strands at the punctures, with the lower row bent up. -/
theorem equatorEquiv_fullTurns (hθ : IsRibbon (regionProduct E d.regions).twist)
    (e : Fin (size d.marks) → ℤ) (f : (orderedTensor fun i => (d.strand false i).obj) ⟶
      orderedTensor fun i => (d.strand true i).obj) :
    equatorEquiv d (orderedTensorHom (fun i =>
        (fullTurns (regionProduct E d.regions).twist (e (place ⟨false, i⟩)) _).hom) ≫ f ≫
          orderedTensorHom fun i =>
            (fullTurns (regionProduct E d.regions).twist (e (place ⟨true, i⟩)) _).hom) =
      equatorEquiv d f ≫ rowTurns (regionProduct E d.regions).twist _ e := by
  have he (j) : (bentRow rfl (fun i => e (place ⟨false, i⟩))
      (fun i => (true, e (place ⟨true, i⟩))) j).2 = e j := by
    induction j using Fin.addCases with
    | left i =>
      rw [bentRow_lower rfl _ _ i.rev _ (by simp; omega)]
      simp [place]
    | right i =>
      rw [bentRow_upper rfl _ _ i _ (by simp)]
      simp [place]
  have h := bendEquiv_fullTurns hθ StrandLabel.obj rfl (d.strand false)
    (fun i => (true, d.strand true i)) (fun i => e (place ⟨false, i⟩))
    (fun i => (true, e (place ⟨true, i⟩))) f
  simp only [he] at h
  have key {X Y Y' : (regionProduct E d.regions).carrier} (g : X ⟶ Y) (q : Y ⟶ Y) (p : Y = Y') :
      (g ≫ q) ≫ eqToHom p = (g ≫ eqToHom p) ≫ eqToHom p.symm ≫ q ≫ eqToHom p := by
    simp
  exact (congrArg (· ≫ eqToHom _) h).trans (key _ _ _)

end DefectTQFT.RTDefect.MappingCylinder

end
