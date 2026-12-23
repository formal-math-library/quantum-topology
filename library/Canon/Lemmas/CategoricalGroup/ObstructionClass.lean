/-
The obstruction class of a homomorphism computed from any family of isomorphisms.
-/
import Canon.CategoryTheory.Monoidal.CategoricalGroup.Sinh
import Canon.Lemmas.GroupCohomology.TrivialCup

/-!
# The obstruction class from any family of objects and isomorphisms

* `CategoryTheory.IsCategoricalGroup.obstructionClass_eq`: the obstruction class of `c` is the class
  of the discrepancies of any family `x g` in the classes `c g` with isomorphisms
  `φ g h : x g ⊗ x h ≅ x (g * h)`.
* `CategoryTheory.IsCategoricalGroup.obstructionClass_eq_zero_iff`: it vanishes exactly when that
  discrepancy is a coboundary.
-/

universe u

namespace CategoryTheory.IsCategoricalGroup

open MonoidalCategory groupCohomology

variable {C : Type u} [Category.{u} C] [MonoidalCategory C] [IsCategoricalGroup C]

attribute [local instance] commGroupAutUnit groupSkeleton

variable {G : Type u} [Group G] (c : G →* Skeleton C) {x : G → C}

variable {c} in
/-- The discrepancies of a family in the classes `c g`, as a cochain with values in the module
pulled back along `c`. -/
noncomputable def familyCochain (φ : ∀ g h, x g ⊗ x h ≅ x (g * h)) :
    (Fin 3 → G) → Rep.res c (unitAutModule C) :=
  fun g => Additive.ofMul (discrepancy φ (g 0) (g 1) (g 2))

/-- The differential of a 2-cochain, written out. -/
theorem res_d_two (b : G × G → Aut (𝟙_ C)) (hx : ∀ g, toSkeleton (x g) = c g) (g : Fin 3 → G) :
    inhomogeneousCochains.d (Rep.res c (unitAutModule C)) 2
        (fun p => Additive.ofMul (b (p 0, p 1))) g =
      Additive.ofMul (conj (x (g 0)) (b (g 1, g 2)) / b (g 0 * g 1, g 2) * b (g 0, g 1 * g 2) /
        b (g 0, g 1)) := by
  erw [inhomogeneousCochains.d_hom_apply]
  rw [Fin.sum_univ_three, ← conjHom_toSkeleton (x (g 0)), hx]
  simp only [Fin.contractNth, Fin.val_zero, Fin.val_one, Fin.val_two]
  change Additive.ofMul (conjHom (c (g 0)) (b (g 1, g 2))) + _ = _
  norm_num [Fin.succ, Fin.castSucc]
  change Additive.ofMul (conjHom (c (g 0)) (b (g 1, g 2))) +
      ((-1 : ℤ) • Additive.ofMul (b (g 0 * g 1, g 2)) +
        (1 : ℤ) • Additive.ofMul (b (g 0, g 1 * g 2)) +
        (-1 : ℤ) • Additive.ofMul (b (g 0, g 1))) =
      (Additive.ofMul _ - _ + _ - _ : Additive (Aut (𝟙_ C)))
  rw [neg_one_zsmul, neg_one_zsmul, one_zsmul]
  abel

/-- Discrepancies of two families in the classes `c g` differ by a differential. -/
theorem familyCochain_sub {y : G → C} (φ : ∀ g h, x g ⊗ x h ≅ x (g * h))
    (ψ : ∀ g h, y g ⊗ y h ≅ y (g * h)) (hx : ∀ g, toSkeleton (x g) = c g)
    (hy : ∀ g, toSkeleton (y g) = c g) :
    ∃ b : (Fin 2 → G) → Rep.res c (unitAutModule C),
      inhomogeneousCochains.d (Rep.res c (unitAutModule C)) 2 b =
        familyCochain (c := c) ψ - familyCochain (c := c) φ := by
  obtain ⟨β, hβ⟩ := exists_discrepancy_eq_mul φ ψ fun g =>
    (Quotient.exact (s := isIsomorphicSetoid C) ((hx g).trans (hy g).symm)).some
  refine ⟨fun p => Additive.ofMul (β (p 0, p 1)), funext fun g => ?_⟩
  rw [res_d_two c β hx]
  change _ = Additive.ofMul (discrepancy ψ (g 0) (g 1) (g 2)) -
    Additive.ofMul (discrepancy φ (g 0) (g 1) (g 2))
  rw [hβ, ofMul_mul, add_sub_cancel_left]

/-- The cochain of discrepancies of a family is a cocycle. -/
theorem d_familyCochain (φ : ∀ g h, x g ⊗ x h ≅ x (g * h)) (hx : ∀ g, toSkeleton (x g) = c g) :
    inhomogeneousCochains.d (Rep.res c (unitAutModule C)) 3 (familyCochain (c := c) φ) = 0 := by
  funext g
  have h := congrArg Additive.ofMul (discrepancy_cocycle φ (g 0) (g 1) (g 2) (g 3))
  rw [← conjHom_toSkeleton (x (g 0)), hx] at h
  simp only [ofMul_mul] at h
  rw [inhomogeneousCochains.d_hom_apply, Fin.sum_univ_four]
  simp only [familyCochain, Fin.contractNth, Fin.val_zero, Fin.val_one, Fin.val_two]
  change Additive.ofMul (conjHom (c (g 0)) (discrepancy φ (g 1) (g 2) (g 3))) + _ = 0
  norm_num [Fin.succ, Fin.castSucc]
  simp only [Fin.castAdd, Fin.castLE_zero] at *
  change _ + ((-1 : ℤ) • Additive.ofMul (discrepancy φ (g 0 * g 1) (g 2) (g 3)) +
      (1 : ℤ) • Additive.ofMul (discrepancy φ (g 0) (g 1 * g 2) (g 3)) +
      (-1 : ℤ) • Additive.ofMul (discrepancy φ (g 0) (g 1) (g 2 * g 3)) +
      (1 : ℤ) • Additive.ofMul (discrepancy φ (g 0) (g 1) (g 2))) = (0 : Additive (Aut (𝟙_ C)))
  rw [← sub_eq_zero] at h
  rw [neg_one_zsmul, neg_one_zsmul, one_zsmul, one_zsmul, ← neg_eq_zero, ← h]
  abel

/-- Cochains that differ by a differential have the same class. -/
theorem π_cocyclesMk_eq {A : Rep.{u} (ULift.{u} ℤ) G} {n : ℕ}
    {f f' : (Fin (n + 1) → G) → A} (hf : inhomogeneousCochains.d A (n + 1) f = 0)
    (hf' : inhomogeneousCochains.d A (n + 1) f' = 0) :
    π A (n + 1) (cocyclesMk f hf) = π A (n + 1) (cocyclesMk f' hf') ↔
      ∃ b, inhomogeneousCochains.d A n b = f - f' := by
  rw [← sub_eq_zero, ← map_sub, TrivialCup.π_eq_zero_iff, CochainComplex.prev_nat_succ]
  have key : ∀ b : (Fin n → G) → A, iCocycles A (n + 1) (toCocycles A n (n + 1) b) =
      inhomogeneousCochains.d A n b := fun b => by
    have h := ConcreteCategory.congr_hom ((inhomogeneousCochains A).toCycles_i n (n + 1)) b
    rw [inhomogeneousCochains.d_def] at h
    exact h
  refine exists_congr fun b => ⟨fun h => ?_, fun h => ?_⟩
  · rw [← key, h, map_sub, iCocycles_mk, iCocycles_mk]
  · apply (ModuleCat.mono_iff_injective (iCocycles A (n + 1))).1 inferInstance
    rw [key, h, map_sub, iCocycles_mk, iCocycles_mk]

/-- **The obstruction class from any family.** -/
theorem obstructionClass_eq (φ : ∀ g h, x g ⊗ x h ≅ x (g * h))
    (hx : ∀ g, toSkeleton (x g) = c g) :
    obstructionClass c =
      π (Rep.res c (unitAutModule C)) 3 (cocyclesMk (familyCochain (c := c) φ)
        (d_familyCochain c φ hx)) := by
  let ψ : ∀ g h, Quotient.out (c g) ⊗ Quotient.out (c h) ≅ Quotient.out (c (g * h)) := fun g h =>
    skeletonTensorIso (c g) (c h) ≪≫
      eqToIso (congrArg Quotient.out (map_mul c g h).symm)
  have hψ : ∀ g h k, discrepancy ψ g h k = discrepancy skeletonTensorIso (c g) (c h) (c k) := by
    intro g h k
    have hc : ∀ {a b m : G} (p : a * b = m), compTo ψ p =
        compTo (φ := skeletonTensorIso) ((map_mul c a b).symm.trans (congrArg c p)) := by
      intro a b m p
      subst p
      simp [compTo, ψ]
    refine discrepancy_eq ψ (rfl : g * h = _) (rfl : h * k = _) (rfl : g * h * k = _)
      (mul_assoc g h k).symm ?_
    simp only [hc]
    exact discrepancy_spec (φ := skeletonTensorIso) _ _ _ _
  have hout : ∀ g, toSkeleton (Quotient.out (c g)) = c g := fun g => Quotient.out_eq (c g)
  trans π (Rep.res c (unitAutModule C)) 3
    (cocyclesMk (familyCochain (c := c) ψ) (d_familyCochain c ψ hout))
  · change (π (unitAutModule C) 3 ≫ groupCohomology.map c (𝟙 _) 3) _ = _
    rw [π_map]
    change π _ 3 (cocyclesMap c (𝟙 _) 3 _) = _
    congr 1
    apply (ModuleCat.mono_iff_injective (iCocycles (Rep.res c (unitAutModule C)) 3)).1 inferInstance
    change (cocyclesMap c (𝟙 _) 3 ≫ iCocycles _ 3) _ = iCocycles _ 3 _
    rw [HomologicalComplex.cyclesMap_i, iCocycles_mk]
    change (cochainsMap c (𝟙 (Rep.res c (unitAutModule C)))).f 3
      (iCocycles (unitAutModule C) 3 _) = _
    rw [iCocycles_mk]
    funext g
    exact congrArg Additive.ofMul (hψ (g 0) (g 1) (g 2)).symm
  · rw [π_cocyclesMk_eq]
    exact familyCochain_sub c φ ψ hx hout

/-- **The obstruction class vanishes exactly when the discrepancy is a coboundary.** -/
theorem obstructionClass_eq_zero_iff (φ : ∀ g h, x g ⊗ x h ≅ x (g * h))
    (hx : ∀ g, toSkeleton (x g) = c g) :
    obstructionClass c = 0 ↔ ∃ β : G × G → Aut (𝟙_ C), ∀ g h k, discrepancy φ g h k =
      conj (x g) (β (h, k)) / β (g * h, k) * β (g, h * k) / β (g, h) := by
  rw [obstructionClass_eq c φ hx, TrivialCup.π_eq_zero_iff, CochainComplex.prev_nat_succ]
  have key : ∀ b, iCocycles (Rep.res c (unitAutModule C)) 3
      (toCocycles (Rep.res c (unitAutModule C)) 2 3 b) =
        inhomogeneousCochains.d (Rep.res c (unitAutModule C)) 2 b := fun b => by
    have h := ConcreteCategory.congr_hom
      ((inhomogeneousCochains (Rep.res c (unitAutModule C))).toCycles_i 2 3) b
    rw [inhomogeneousCochains.d_def] at h
    exact h
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨fun p => Additive.toMul (b ![p.1, p.2]), fun g h k => ?_⟩
    have h₀ := congrFun ((key b).symm.trans
      ((congrArg (iCocycles (Rep.res c (unitAutModule C)) 3) hb).trans (iCocycles_mk _ _))) ![g, h, k]
    have h₁ := res_d_two c (fun p => Additive.toMul (b ![p.1, p.2])) hx ![g, h, k]
    have hb' : (fun p : Fin 2 → G =>
        Additive.ofMul (Additive.toMul (b ![(p 0, p 1).1, (p 0, p 1).2]))) = b := by
      funext p
      exact congrArg b (funext fun i => by fin_cases i <;> rfl)
    have h₂ := (congrArg (fun f => inhomogeneousCochains.d (Rep.res c (unitAutModule C)) 2 f
      ![g, h, k]) hb').symm.trans h₁
    exact Additive.ofMul.injective (h₀.symm.trans h₂)
  · rintro ⟨β, hβ⟩
    refine ⟨fun p => Additive.ofMul (β (p 0, p 1)), ?_⟩
    apply (ModuleCat.mono_iff_injective (iCocycles (Rep.res c (unitAutModule C)) 3)).1 inferInstance
    refine (key _).trans ?_
    rw [iCocycles_mk]
    funext g
    rw [res_d_two c β hx, ← hβ]
    rfl

end CategoryTheory.IsCategoricalGroup
