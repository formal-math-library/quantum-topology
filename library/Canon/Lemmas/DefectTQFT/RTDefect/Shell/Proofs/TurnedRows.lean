/-
The turns of the strands on an equator.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.Proofs.Ribbonisation

/-!
# Turns of the strands on an equator

## Main results

* `DefectTQFT.RTDefect.equatorEquiv_turns`: when the lower row is bent up, turns of the strands are
  a row of coupons.
-/

open ComplementaryLemmas.RTDefect BordismPresentation.ModularFunctor CategoryTheory MonoidalCategory

noncomputable section

universe w v u

namespace DefectTQFT.RTDefect

open MappingCylinder

section Bend

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [LeftRigidCategory B] {ι : Type w}
  (V : ι → B)

/-- When the lower row is bent up, morphisms of its objects become their mates. -/
theorem bendEquiv_comp : ∀ {n m N : ℕ} (h : n + m = N) (X : Fin n → ι) (Y : Fin m → Bool × ι)
    (g : ∀ i, V (X i) ⟶ V (X i)) (t : ∀ i, endObj V (Y i) ⟶ endObj V (Y i))
    (T : ∀ i, endObj V (bentRow h X Y i) ⟶ endObj V (bentRow h X Y i))
    (_ : ∀ i j (_ : j.val = n + i.val) (e : endObj V (bentRow h X Y j) = endObj V (Y i)),
      T j = eqToHom e ≫ t i ≫ eqToHom e.symm)
    (_ : ∀ i j (_ : j.val + i.val + 1 = n)
      (e : endObj V (bentRow h X Y j) = HasLeftDual.leftDual (V (X i))),
      T j = eqToHom e ≫ leftAdjointMate (g i) ≫ eqToHom e.symm)
    (f : (orderedTensor fun i => V (X i)) ⟶ orderedTensor fun i => endObj V (Y i)),
    bendEquiv V h X Y (orderedTensorHom g ≫ f ≫ orderedTensorHom t) =
      bendEquiv V h X Y f ≫ orderedTensorHom T
  | 0, m, N, h, X, Y, g, t, T, ht, _, f => by
    obtain rfl : N = m := by omega
    have key {A : B} (x : A ⟶ A) (e : A = A) : eqToHom e ≫ x ≫ eqToHom e.symm = x := by simp
    obtain rfl : T = t := funext fun i => (ht i i (by simp) rfl).trans (key _ _)
    have key' {A : B} (f : 𝟙_ B ⟶ A) (T : A ⟶ A) (e : A = A) :
        (𝟙 _ ≫ f ≫ T) ≫ eqToHom e = (f ≫ eqToHom e) ≫ T := by simp
    exact key' f (orderedTensorHom T) rfl
  | n + 1, m, N, h, X, Y, g, t, T, ht, hg, f => by
    have key {A R S : B} [HasLeftDual A] (g : A ⟶ A) (G : R ⟶ R) (f : A ⊗ R ⟶ S) (t : S ⟶ S) :
        tensorLeftHomEquiv R (HasLeftDual.leftDual A) A S ((g ⊗ₘ G) ≫ f ≫ t) =
          G ≫ tensorLeftHomEquiv R (HasLeftDual.leftDual A) A S f ≫ (leftAdjointMate g ⊗ₘ t) := by
      calc _ = G ≫ (λ_ R).inv ≫ (η_ (HasLeftDual.leftDual A) A ≫ HasLeftDual.leftDual A ◁ g) ▷ R ≫
            (α_ _ _ _).hom ≫ HasLeftDual.leftDual A ◁ (f ≫ t) := by
            rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
            simp [tensorLeftHomEquiv, MonoidalCategory.tensorHom_def]
        _ = _ := by
            rw [← coevaluation_comp_leftAdjointMate]
            simp [tensorLeftHomEquiv, MonoidalCategory.tensorHom_def, whisker_exchange_assoc]
    refine (congrArg (bendEquiv V (by omega) (fun i => X i.succ) (Fin.cons (false, X 0) Y))
      (key (g 0) (orderedTensorHom fun i => g i.succ) f (orderedTensorHom t))).trans ?_
    refine bendEquiv_comp (by omega) (fun i => X i.succ) (Fin.cons (false, X 0) Y)
      (fun i => g i.succ) (Fin.cases (leftAdjointMate (g 0)) t) T (fun i j hj e => ?_)
      (fun i j hj e => hg i.succ j (by simp; omega) e) _
    induction i using Fin.cases with
    | zero => exact hg 0 j (by simpa using hj) e
    | succ i => exact ht i j (by simp at hj; omega) e

end Bend

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)} {d : SphereDrawing P E}
  [LeftRigidCategory (regionProduct E d.regions).carrier]

/-- When the lower row is bent up, turns of the strands are a row of coupons. -/
theorem equatorEquiv_turns {ρ : ∀ b i, (d.strand b i).obj ≅ (d.strand b i).obj}
    {T : ∀ i, endRow d i ⟶ endRow d i}
    (hT : ∀ q, T (place q) = eqToHom (congrArg (endObj StrandLabel.obj) (ends_place q)) ≫
      bentTurn StrandLabel.obj (q.1, d.strand q.1 q.2) (ρ q.1 q.2) ≫
        eqToHom (congrArg (endObj StrandLabel.obj) (ends_place q)).symm)
    (f : (orderedTensor fun i => (d.strand false i).obj) ⟶
      orderedTensor fun i => (d.strand true i).obj) :
    equatorEquiv d (orderedTensorHom (fun i => (ρ false i).inv) ≫ f ≫
        orderedTensorHom fun i => (ρ true i).hom) ≫ eqToHom (obj_wordRow_ofFn _).symm =
      (equatorEquiv d f ≫ eqToHom (obj_wordRow_ofFn _).symm) ≫
        RibbonDiagramB.eval (regionProduct E d.regions).twist (rowCoupons (endRow d) T) := by
  have h := bendEquiv_comp StrandLabel.obj rfl (d.strand false) (fun i => (true, d.strand true i))
    (fun i => (ρ false i).inv) (fun i => (ρ true i).hom) T (fun i j hj e => ?_)
    (fun i j hj e => ?_) f
  · have key {X Y Y' : (regionProduct E d.regions).carrier} {f f' : 𝟙_ _ ⟶ X} {T : X ⟶ X}
        (h : f' = f ≫ T) (p : X = Y) (q : Y = Y') (r : Y' = X) :
        (f' ≫ eqToHom p) ≫ eqToHom q =
          ((f ≫ eqToHom p) ≫ eqToHom q) ≫ eqToHom r ≫ T ≫ eqToHom r.symm := by
      subst p q
      simp [h]
    have e := (obj_wordRow_ofFn (endRow d)).trans (orderedTensor_eq_chargeObj _).symm
    rw [eval_rowCoupons _ _ _ e]
    exact key h (orderedTensor_eq_chargeObj _) _ _
  · obtain rfl : j = place ⟨true, i⟩ := Fin.ext hj
    exact hT ⟨true, i⟩
  · obtain rfl : j = place ⟨false, i⟩ := Fin.ext (by simp [place]; omega)
    exact hT ⟨false, i⟩

end DefectTQFT.RTDefect

end
