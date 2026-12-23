import Canon.Lemmas.Algebra.SimplicialModules.Contraction
import Canon.Lemmas.Algebra.SimplicialModules.KFlat
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Colimits

/-!
# The bottom term of a levelwise exact sequence

Let `⋯ → X 1 → X 0 → 0` be levelwise exact and `C` be levelwise K-flat.  The sum of all the
`C ⊗ X k` is levelwise exact, so totally exact.  If all terms above the bottom are totally exact,
cleaning a boundary from the top shows that the bottom term is totally exact too.

## Main results

* `SimplicialDifferential.exact_totalMap_tensor_bottom`: total exactness of the bottom term.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory DirectSum PresheafOfModules Limits

namespace SimplicialDifferential

variable {A : SimplicialObject CommRingCat.{u}}
  {X : ℕ → PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)}

/-- The map of the sum of a sequence that its maps give, zero on the bottom. -/
noncomputable def sumMap (f : ∀ k, X (k + 1) ⟶ X k) : (∐ X) ⟶ ∐ X :=
  Sigma.desc fun j =>
    match j with
    | 0 => 0
    | k + 1 => f k ≫ Sigma.ι X k

variable (X) in
/-- The projection of the sum to one term. -/
noncomputable def projection (k : ℕ) : (∐ X) ⟶ X k :=
  Sigma.desc fun j => if h : j = k then eqToHom (congrArg X h) else 0

/-- A summand projects identically to itself. -/
theorem ι_projection_self (k : ℕ) : Sigma.ι X k ≫ projection X k = 𝟙 _ := by
  simp [projection]

/-- A summand projects to zero in the others. -/
theorem ι_projection_of_ne {j k : ℕ} (h : j ≠ k) : Sigma.ι X j ≫ projection X k = 0 := by
  simp [projection, h]

/-- The map of the sum lowers the index by one. -/
theorem sumMap_projection (f : ∀ k, X (k + 1) ⟶ X k) (k : ℕ) :
    sumMap f ≫ projection X k = projection X (k + 1) ≫ f k := by
  refine Sigma.hom_ext _ _ fun j => ?_
  cases j with
  | zero =>
    simp [sumMap, projection]
  | succ j =>
    rcases eq_or_ne j k with rfl | h
    · simp [sumMap, ι_projection_self, reassoc_of% (ι_projection_self (X := X) (j + 1))]
    · simp [sumMap, ι_projection_of_ne h,
        reassoc_of% (ι_projection_of_ne (X := X) (show j + 1 ≠ k + 1 by omega))]

/-- An element of one level of the sum is the sum of its projections in a large range. -/
theorem exists_sum_projection (n : SimplexCategoryᵒᵖ) (x : (∐ X).obj n) :
    ∃ N, ∀ M, N ≤ M →
      ∑ k ∈ Finset.range M, (Sigma.ι X k).app n ((projection X k).app n x) = x := by
  let S : Submodule (A.obj n) ((∐ X).obj n) :=
    { carrier := {x | ∃ N, ∀ M, N ≤ M →
        ∑ k ∈ Finset.range M, (Sigma.ι X k).app n ((projection X k).app n x) = x}
      zero_mem' := ⟨0, fun M _ => Finset.sum_eq_zero fun k _ =>
        (congrArg _ (map_zero _)).trans (map_zero _)⟩
      add_mem' := fun {a b} ⟨N, hN⟩ ⟨N', hN'⟩ => ⟨max N N', fun M hM => by
        simp only [map_add, Finset.sum_add_distrib, hN M (le_of_max_le_left hM),
          hN' M (le_of_max_le_right hM)]⟩
      smul_mem' := fun r a ⟨N, hN⟩ => ⟨N, fun M hM => by
        simp only [map_smul, ← Finset.smul_sum, hN M hM]⟩ }
  suffices ModuleCat.ofHom S.mkQ = 0 from
    (Submodule.Quotient.mk_eq_zero S).1 (ConcreteCategory.congr_hom this x)
  refine (isColimitOfPreserves (evaluation _ n) (coproductIsCoproduct X)).hom_ext fun ⟨k⟩ => ?_
  refine (ModuleCat.hom_ext (LinearMap.ext fun y => (Submodule.Quotient.mk_eq_zero S).2 ?_)).trans
    comp_zero.symm
  refine ⟨k + 1, fun M hM => ?_⟩
  refine (Finset.sum_eq_single k (fun j _ hj => ?_) fun h => absurd (Finset.mem_range.2 hM) h).trans
    (congrArg _ ?_)
  · exact (congrArg ((Sigma.ι X j).app n) (ConcreteCategory.congr_hom
      (congrArg (fun φ => φ.app n) (ι_projection_of_ne (X := X) hj.symm)) y)).trans
        (map_zero ((Sigma.ι X j).app n).hom)
  · exact ConcreteCategory.congr_hom
      (congrArg (fun φ => φ.app n) (ι_projection_self (X := X) k)) y

/-- The map of the sum of a levelwise exact sequence is exact on every level. -/
theorem exact_sumMap (f : ∀ k, X (k + 1) ⟶ X k) (n : SimplexCategoryᵒᵖ)
    (hsurj : Function.Surjective ((f 0).app n))
    (hex : ∀ k, Function.Exact ((f (k + 1)).app n) ((f k).app n)) :
    Function.Exact ((sumMap f).app n) ((sumMap f).app n) := by
  have hproj : ∀ k x, (projection X k).app n ((sumMap f).app n x) =
      (f k).app n ((projection X (k + 1)).app n x) := fun k x =>
    ConcreteCategory.congr_hom (congrArg (fun φ => φ.app n) (sumMap_projection f k)) x
  intro x
  constructor
  · intro hx
    have h₀ : ∀ k, ∃ z, (f k).app n z = (projection X k).app n x := fun k => by
      cases k with
      | zero => exact hsurj _
      | succ k =>
        exact (hex k _).1 ((hproj k x).symm.trans ((congrArg _ hx).trans (map_zero _)))
    choose z hz using h₀
    obtain ⟨N, hN⟩ := exists_sum_projection n x
    refine ⟨∑ k ∈ Finset.range N, (Sigma.ι X (k + 1)).app n (z k), ?_⟩
    refine (map_sum _ _ _).trans ((Finset.sum_congr rfl fun k _ => ?_).trans (hN N le_rfl))
    refine (ConcreteCategory.congr_hom (congrArg (fun φ => φ.app n) (?_ :
      Sigma.ι X (k + 1) ≫ sumMap f = f k ≫ Sigma.ι X k)) (z k)).trans
        (congrArg ((Sigma.ι X k).app n) (hz k))
    simp [sumMap]
  · rintro ⟨y, rfl⟩
    obtain ⟨N, hN⟩ := exists_sum_projection n ((sumMap f).app n ((sumMap f).app n y))
    refine (hN N le_rfl).symm.trans (Finset.sum_eq_zero fun k _ => ?_)
    refine (congrArg _ ((hproj k _).trans ((congrArg _ (hproj (k + 1) y)).trans ?_))).trans
      (map_zero _)
    exact (hex k).apply_apply_eq_zero _

/-- A preimage of an element of the bottom term, cleaned term by term from the top. -/
theorem exists_bottom_preimage {G : Type*} [AddCommGroup G] {H : ℕ → Type*}
    [∀ j, AddCommGroup (H j)] {D : G →+ G} (T : ∀ j, H j →+ H j) (S : ∀ j, H (j + 1) →+ H j)
    (P : ∀ j, G →+ H j) (I : ∀ j, H j →+ G) (hD : ∀ y, D (D y) = 0)
    (hPD : ∀ j y, P j (D y) = T j (P j y) + S j (P (j + 1) y)) (hPI : ∀ j w, P j (I j w) = w)
    (hPI' : ∀ j k w, j ≠ k → P k (I j w) = 0) (hT : ∀ j, Function.Exact (T (j + 1)) (T (j + 1)))
    (N : ℕ) (y : G) (x : H 0) (hy : ∀ j, N < j → P j y = 0) (hDy : D y = I 0 x) :
    ∃ y₀, T 0 y₀ = x := by
  induction N generalizing y with
  | zero =>
    refine ⟨P 0 y, ?_⟩
    have := hPD 0 y
    rw [hy 1 one_pos, map_zero, add_zero, hDy, hPI] at this
    exact this.symm
  | succ N ih =>
    obtain ⟨w, hw⟩ := (hT N (P (N + 1) y)).1 (by
      have := hPD (N + 1) y
      rw [hy (N + 2) (by omega), map_zero, add_zero, hDy, hPI' _ _ _ (by omega)] at this
      exact this.symm)
    refine ih (y - D (I (N + 1) w)) (fun j hj => ?_) (by rw [map_sub, hD, sub_zero, hDy])
    rw [map_sub, hPD, hPI' _ (j + 1) _ (by omega), map_zero, add_zero]
    rcases eq_or_ne j (N + 1) with rfl | hne
    · rw [hPI, hw, sub_self]
    · rw [hPI' _ _ _ (Ne.symm hne), map_zero, sub_zero, hy j (by omega)]

variable (C : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat))

/-- Tensoring with a zero morphism gives zero. -/
theorem tensorHom_zero {Y Z : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)}
    {D : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)} (g : C ⟶ D) :
    g ⊗ₘ (0 : Y ⟶ Z) = 0 := by
  ext1 n
  exact MonoidalPreadditive.tensor_zero (C := ModuleCat (A.obj n)) (g.app n)

/-- The sum of the tensor products has finitely many terms at each element. -/
theorem exists_bound_projection (y : ⨁ p : ℕ, (C ⊗ ∐ X).obj (op ⦋p⦌)) :
    ∃ N, ∀ j, N ≤ j → totalHom _ (C ◁ projection X j) y = 0 := by
  induction y using DirectSum.induction_on with
  | zero => exact ⟨0, fun j _ => map_zero _⟩
  | add x y hx hy =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨N', hN'⟩ := hy
    exact ⟨max N N', fun j hj => by
      rw [map_add, hN j (le_of_max_le_left hj), hN' j (le_of_max_le_right hj), add_zero]⟩
  | of p z =>
    suffices ∃ N, ∀ j, N ≤ j → (C ◁ projection X j).app (op ⦋p⦌) z = 0 by
      obtain ⟨N, hN⟩ := this
      exact ⟨N, fun j hj =>
        (DirectSum.map_of _ _ _).trans ((congrArg _ (hN j hj)).trans (map_zero _))⟩
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, fun j _ => map_zero _⟩
    | add a b ha hb =>
      obtain ⟨N, hN⟩ := ha
      obtain ⟨N', hN'⟩ := hb
      exact ⟨max N N', fun j hj => (map_add _ a b).trans
        ((congrArg₂ (· + ·) (hN j (le_of_max_le_left hj)) (hN' j (le_of_max_le_right hj))).trans
          (add_zero _))⟩
    | tmul c x =>
      obtain ⟨N, hN⟩ := exists_sum_projection (op ⦋p⦌) x
      refine ⟨N, fun j hj => ?_⟩
      refine (congrArg (c ⊗ₜ[A.obj (op ⦋p⦌)] ·) (?_ : (projection X j).app (op ⦋p⦌) x = 0)).trans
        (TensorProduct.tmul_zero _ _)
      rw [← hN N le_rfl, map_sum]
      exact Finset.sum_eq_zero fun k hk => ConcreteCategory.congr_hom
        (congrArg (fun φ => φ.app (op ⦋p⦌)) (ι_projection_of_ne (X := X)
          (show k ≠ j by have := Finset.mem_range.1 hk; omega))) _

variable {C}

/-- **Total exactness of the bottom of a levelwise exact sequence.** -/
theorem exact_totalMap_tensor_bottom (d ε : C ⟶ C) (hd : d ≫ d = 0)
    (hK : ∀ n, IsKFlat (R := A.obj n) (C := C.obj n) (d.app n) (ε.app n))
    (f : ∀ k, X (k + 1) ⟶ X k) (hsurj : ∀ n, Function.Surjective ((f 0).app n))
    (hex : ∀ k n, Function.Exact ((f (k + 1)).app n) ((f k).app n))
    (hpieces : ∀ k, Function.Exact (totalMap (C ⊗ X (k + 1)) (d ▷ _))
      (totalMap (C ⊗ X (k + 1)) (d ▷ _))) :
    Function.Exact (totalMap (C ⊗ X 0) (d ▷ _))
      (totalMap (C ⊗ X 0) (d ▷ _)) := by
  let dS : C ⊗ (∐ X) ⟶ C ⊗ (∐ X) := d ▷ (∐ X) + ε ⊗ₘ sumMap f
  let D := totalMap (C ⊗ ∐ X) dS
  let P := fun j => totalHom _ (C ◁ projection X j)
  let I := fun j => totalHom _ (C ◁ Sigma.ι X j)
  have hD : Function.Exact D D := exact_totalMap_of_exact dS fun n =>
    hK n ((∐ X).obj n) ((sumMap f).app n) (exact_sumMap f _ (hsurj _) fun k => hex k _)
  have hPD : ∀ j y, P j (D y) = totalMap (C ⊗ X j) (d ▷ _) (P j y) +
      signedHom (ε ⊗ₘ f j) (P (j + 1) y) := fun j y => by
    refine totalHom_totalMap_eq_add (C ◁ projection X j) (C ◁ projection X (j + 1)) (ε ⊗ₘ f j) dS
      (d ▷ _) ?_ y
    simp only [dS, Preadditive.add_comp, whisker_exchange]
    congr 1
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      sumMap_projection, Category.id_comp, Category.comp_id]
  have hPI : ∀ j w, P j (I j w) = w := fun j w => DFinsupp.ext fun p => by
    rw [totalHom_apply, totalHom_apply]
    exact app_congr
      ((MonoidalCategory.whiskerLeft_comp C (Sigma.ι X j) (projection X j)).symm.trans
        ((congrArg (C ◁ ·) (ι_projection_self j)).trans
          (MonoidalCategory.whiskerLeft_id C (X j)))) _ (w p)
  have hPI' : ∀ j k w, j ≠ k → P k (I j w) = 0 := fun j k w hjk => DFinsupp.ext fun p => by
    rw [totalHom_apply, totalHom_apply]
    exact app_congr
      ((MonoidalCategory.whiskerLeft_comp C (Sigma.ι X j) (projection X k)).symm.trans
        ((congrArg (C ◁ ·) (ι_projection_of_ne hjk)).trans
          ((id_tensorHom C _).symm.trans (tensorHom_zero C (𝟙 C))))) _ (w p)
  have hI₀ : ∀ x, D (I 0 x) = I 0 (totalMap (C ⊗ X 0) (d ▷ _) x) := fun x => by
    refine (totalHom_totalMap _ (C ◁ Sigma.ι X 0) _ dS ?_ x).symm
    simp only [dS, Preadditive.comp_add, whisker_exchange]
    rw [← id_tensorHom C (Sigma.ι X 0), tensorHom_comp_tensorHom,
      show Sigma.ι X 0 ≫ sumMap f = 0 by simp [sumMap], tensorHom_zero, add_zero, id_tensorHom]
  refine exact_of_forall_cycle _ (totalMap_totalMap _ _ (whiskerRight_comp_self hd _))
    fun x hx => ?_
  obtain ⟨y, hy⟩ := (hD (I 0 x)).1 ((hI₀ x).trans ((congrArg _ hx).trans (map_zero _)))
  obtain ⟨N, hN⟩ := exists_bound_projection C y
  exact exists_bottom_preimage (fun j => totalMap (C ⊗ X j) (d ▷ _))
    (fun j => signedHom (ε ⊗ₘ f j)) P I hD.apply_apply_eq_zero hPD hPI
    (fun j k w h => hPI' j k w h) hpieces N y x (fun j hj => hN j hj.le) hy

end SimplicialDifferential
