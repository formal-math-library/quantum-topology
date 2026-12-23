import Canon.Lemmas.ComplementaryLemmas.PresentedHecke.GradedRank
import Canon.Lemmas.ComplementaryLemmas.Soergel.StandardFiltration

/-!
# Isomorphic objects have the same character

## Main results

* `ComplementaryLemmas.SoergelCalculus.diagrammaticCharacter_congr`
-/

noncomputable section

universe u w

open Module CategoryTheory MonoidalCategory CoxeterMatrix.Realization LaurentPolynomial Idempotents

namespace ComplementaryLemmas.SoergelCalculus

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type u} [CommRing k] [AddCommGroup h] [Module k h]
  [Module.Free k h] [Module.Finite k h] {P : M.Realization k h} {W : Type*} [Group W]
  {cs : CoxeterSystem M W} {D : P.DiagrammaticHeckeModel.{_, w} cs} {G : D.Grading}

/-- Multiples by polynomials of positive degree are kept under composition from below. -/
theorem comp_mem_augmentationMultiples {X Y Z : D.C} (a : X ⟶ Y) {f : Y ⟶ Z}
    (hf : f ∈ D.augmentationMultiples Y Z) : a ≫ f ∈ D.augmentationMultiples X Z := by
  refine (Submodule.span_le (p := (D.augmentationMultiples X Z).comap (Linear.leftComp k Z a))).2
    ?_ hf
  rintro _ ⟨r, g, hr, rfl⟩
  refine Submodule.subset_span ⟨r, a ≫ g, hr, ?_⟩
  have := polyLeft_comp D.gens r a
  simp only [SoergelGenerators.polyLeft, Category.assoc] at this
  change a ≫ _ = _
  rw [reassoc_of% this]

/-- Multiples by polynomials of positive degree are kept under composition from above. -/
theorem augmentationMultiples_comp_mem {X Y Z : D.C} {f : X ⟶ Y}
    (hf : f ∈ D.augmentationMultiples X Y) (a : Y ⟶ Z) : f ≫ a ∈ D.augmentationMultiples X Z := by
  refine (Submodule.span_le (p := (D.augmentationMultiples X Z).comap (Linear.rightComp k X a))).2
    ?_ hf
  rintro _ ⟨r, g, hr, rfl⟩
  exact Submodule.subset_span ⟨r, g ≫ a, hr, by simp [Linear.rightComp]⟩

/-- Lower morphisms are kept under composition from below. -/
theorem comp_mem_cellularIdeal_of_mem {I : Set W} {hI : cs.IsBruhatIdeal I} {X Y Z : D.C}
    (a : X ⟶ Y) {f : Y ⟶ Z} (hf : f ∈ D.cellularIdeal I hI Y Z) :
    a ≫ f ∈ D.cellularIdeal I hI X Z := by
  refine (Submodule.span_le (p := (D.cellularIdeal I hI X Z).comap (Linear.leftComp k Z a))).2 ?_ hf
  rintro _ ⟨y, hy, hyI, b, c, rfl⟩
  exact Submodule.subset_span ⟨y, hy, hyI, a ≫ b, c, (Category.assoc _ _ _).symm⟩

/-- The morphisms that an idempotent fixes modulo lower ones. -/
abbrev fixedBy (I : Set W) (hI : cs.IsBruhatIdeal I) {X : D.C} (p : X ⟶ X) (Z : D.C) :
    Submodule k (X ⟶ Z) :=
  (D.cellularIdeal I hI X Z).comap (Linear.leftComp k Z p - LinearMap.id)

/-- The summand of a morphism space cut out by an idempotent depends, up to a shift of the degrees,
only on the image of the idempotent. -/
theorem gradedRank_congr (I : Set W) (hI : cs.IsBruhatIdeal I) {X Y Z : D.C} {n : ℤ} {p : X ⟶ X}
    {q : Y ⟶ Y} {a : X ⟶ Y} {b : Y ⟶ X} (ha : a ∈ G.deg X Y n) (hb : b ∈ G.deg Y X (-n))
    (hab : a ≫ b = p) (hba : b ≫ a = q) (hpa : p ≫ a = a) (hqb : q ≫ b = b) :
    D.gradedRank G (fixedBy I hI p Z) (D.cellularIdeal I hI X Z) =
      T n * D.gradedRank G (fixedBy I hI q Z) (D.cellularIdeal I hI Y Z) := by
  have key (i : ℤ) : finrank k (↥(fixedBy (D := D) I hI p Z ⊓ G.deg X Z i) ⧸
        (D.augmentationMultiples X Z ⊔ D.cellularIdeal I hI X Z).comap
          (fixedBy I hI p Z ⊓ G.deg X Z i).subtype) =
      finrank k (↥(fixedBy (D := D) I hI q Z ⊓ G.deg Y Z (i - n)) ⧸
        (D.augmentationMultiples Y Z ⊔ D.cellularIdeal I hI Y Z).comap
          (fixedBy I hI q Z ⊓ G.deg Y Z (i - n)).subtype) := by
    have hK {X Y : D.C} (a : X ⟶ Y) {f : Y ⟶ Z}
        (hf : f ∈ D.augmentationMultiples Y Z ⊔ D.cellularIdeal I hI Y Z) :
        a ≫ f ∈ D.augmentationMultiples X Z ⊔ D.cellularIdeal I hI X Z := by
      obtain ⟨f₁, h₁, f₂, h₂, rfl⟩ := Submodule.mem_sup.1 hf
      rw [Preadditive.comp_add]
      exact add_mem (Submodule.mem_sup_left (comp_mem_augmentationMultiples a h₁))
        (Submodule.mem_sup_right (comp_mem_cellularIdeal_of_mem a h₂))
    have hN {X Y : D.C} {p : X ⟶ X} {a : X ⟶ Y} (hpa : p ≫ a = a) (f : Y ⟶ Z) :
        a ≫ f ∈ fixedBy (D := D) I hI p Z := by
      change p ≫ a ≫ f - a ≫ f ∈ D.cellularIdeal I hI X Z
      rw [reassoc_of% hpa, sub_self]
      exact zero_mem _
    let φ := (Linear.leftComp k Z b).restrict (p := fixedBy (D := D) I hI p Z ⊓ G.deg X Z i)
      (q := fixedBy (D := D) I hI q Z ⊓ G.deg Y Z (i - n))
      fun f hf => ⟨hN hqb f, by have := G.comp_mem hb hf.2; rwa [neg_add_eq_sub] at this⟩
    let ψ := (Linear.leftComp k Z a).restrict
      (p := fixedBy (D := D) I hI q Z ⊓ G.deg Y Z (i - n))
      (q := fixedBy (D := D) I hI p Z ⊓ G.deg X Z i)
      fun f hf => ⟨hN hpa f, by have := G.comp_mem ha hf.2; rwa [add_sub_cancel] at this⟩
    refine LinearEquiv.finrank_eq (LinearEquiv.ofLinearMap
      (Submodule.mapQ _ _ φ fun f hf => hK b hf) (Submodule.mapQ _ _ ψ fun f hf => hK a hf) ?_ ?_)
    · refine Submodule.linearMap_qext _ (LinearMap.ext fun f => (Submodule.Quotient.eq _).2 ?_)
      change b ≫ a ≫ f.1 - f.1 ∈ D.augmentationMultiples Y Z ⊔ D.cellularIdeal I hI Y Z
      rw [reassoc_of% hba]
      exact Submodule.mem_sup_right f.2.1
    · refine Submodule.linearMap_qext _ (LinearMap.ext fun f => (Submodule.Quotient.eq _).2 ?_)
      change a ≫ b ≫ f.1 - f.1 ∈ D.augmentationMultiples X Z ⊔ D.cellularIdeal I hI X Z
      rw [reassoc_of% hab]
      exact Submodule.mem_sup_right f.2.1
  unfold DiagrammaticHeckeModel.gradedRank
  rw [funext key, StandardFiltration.multiplicityPoly_shift (fun i => finrank k
    (↥(fixedBy (D := D) I hI q Z ⊓ G.deg Y Z i) ⧸
      (D.augmentationMultiples Y Z ⊔ D.cellularIdeal I hI Y Z).comap
        (fixedBy I hI q Z ⊓ G.deg Y Z i).subtype)) n, map_mul]
  congr 1
  exact (AddMonoidAlgebra.mapRingHom_single ..).trans (by rw [map_one]; rfl)

/-- Isomorphic objects have the same character. -/
theorem diagrammaticCharacter_congr {X Y : Karoubi G.Shifted} (e : X ≅ Y) :
    D.diagrammaticCharacter G X = D.diagrammaticCharacter G Y := by
  have ha : e.hom.f.1 ∈ G.deg X.X.obj Y.X.obj (Y.X.shift - X.X.shift) := e.hom.f.2
  have hb : e.inv.f.1 ∈ G.deg Y.X.obj X.X.obj (-(Y.X.shift - X.X.shift)) := by
    rw [neg_sub]; exact e.inv.f.2
  have hab : e.hom.f.1 ≫ e.inv.f.1 = X.p.1 := congrArg (fun f => f.f.1) e.hom_inv_id
  have hba : e.inv.f.1 ≫ e.hom.f.1 = Y.p.1 := congrArg (fun f => f.f.1) e.inv_hom_id
  have hpa : X.p.1 ≫ e.hom.f.1 = e.hom.f.1 := congrArg Subtype.val (Karoubi.p_comp e.hom)
  have hqb : Y.p.1 ≫ e.inv.f.1 = e.inv.f.1 := congrArg Subtype.val (Karoubi.p_comp e.inv)
  unfold DiagrammaticHeckeModel.diagrammaticCharacter
  simp only [gradedRank_congr _ _ ha hb hab hba hpa hqb, mul_smul]
  rw [← smul_finsum, smul_smul, ← T_add, add_sub_cancel]

end ComplementaryLemmas.SoergelCalculus
