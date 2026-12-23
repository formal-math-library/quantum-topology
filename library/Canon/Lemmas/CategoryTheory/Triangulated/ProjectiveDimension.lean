import Canon.Lemmas.CategoryTheory.Triangulated.IsoDetection
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Abelian.Projective.Dimension
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Objects of finite projective dimension

Let `O` be an object of a triangulated category that detects zero and whose maps to its shifts are
in degree zero.  Let `X` be an object with the same property of the maps from `O`.  If they form a
finite module of projective dimension at most `n` over the endomorphisms of `O`, which are
Noetherian, then `X` is built from `O` in `n` steps.  So the maps from `X` to an object are in
degrees at most `n` if those from `O` are in degrees at most zero.

## Main definition and result

* `CategoryTheory.Triangulated.homSumEquiv`: maps to finite sums of copies of an object.
* `CategoryTheory.Triangulated.prop_of_hasProjectiveDimensionLE`
-/

noncomputable section

universe v u

namespace CategoryTheory.Triangulated

open Limits Pretriangulated

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {O X N : C} {m : ℕ}

/-- Maps to a finite sum of copies of an object are tuples of its endomorphisms. -/
def homSumEquiv (O : C) (m : ℕ) :
    (O ⟶ ⨁ fun _ : Fin m => O) ≃ₗ[(End O)ᵐᵒᵖ] (Fin m → (End O)ᵐᵒᵖ) where
  toFun a j := .op (a ≫ biproduct.π (fun _ : Fin m => O) j)
  invFun r := biproduct.lift fun j => (r j).unop
  map_add' a b := funext fun _ => congrArg _ (Preadditive.add_comp _ _ _ a b _)
  map_smul' _ _ := funext fun _ => congrArg _ (Category.assoc _ _ _)
  left_inv _ := biproduct.hom_ext _ _ fun _ => biproduct.lift_π _ _
  right_inv _ := funext fun _ => congrArg _ (biproduct.lift_π _ _)

section Step

variable (h₀ : ∀ n : ℤ, n ≠ 0 → Subsingleton (O⟦n⟧ ⟶ O))
  (hX : ∀ n : ℤ, n ≠ 0 → Subsingleton (O⟦n⟧ ⟶ X)) {f : N ⟶ ⨁ fun _ : Fin m => O}
  {g : (⨁ fun _ : Fin m => O) ⟶ X} {h : X ⟶ N⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ distTriang C)
  (hg : Function.Surjective fun a : O ⟶ ⨁ fun _ : Fin m => O => a ≫ g)

include hX hT hg

/-- A map to the fibre is determined by its image. -/
theorem eq_zero_of_comp_eq_zero {n : ℤ} {a : O⟦n⟧ ⟶ N} (ha : a ≫ f = 0) : a = 0 := by
  have key (n : ℤ) (x : O⟦n⟧ ⟶ X) : x ≫ h = 0 := by
    by_cases hn : n = 0
    · subst hn
      let e := (shiftFunctorZero C ℤ).app O
      obtain ⟨y, hy⟩ := hg (e.inv ≫ x)
      have hy : x = e.hom ≫ y ≫ g := ((e.hom_inv_id_assoc x).symm.trans
        (congrArg (e.hom ≫ ·) hy.symm))
      have h₀ : g ≫ h = 0 := comp_distTriang_mor_zero₂₃ _ hT
      rw [hy, Category.assoc, Category.assoc, h₀, comp_zero, comp_zero]
    · rw [(hX n hn).elim x 0, zero_comp]
  have hf : a⟦(1 : ℤ)⟧' ≫ f⟦(1 : ℤ)⟧' = 0 := by rw [← Functor.map_comp, ha, Functor.map_zero]
  obtain ⟨x, hx⟩ : ∃ x : (O⟦n⟧)⟦(1 : ℤ)⟧ ⟶ X, a⟦(1 : ℤ)⟧' = x ≫ h :=
    (Triangle.mk f g h).coyoneda_exact₁ hT _ hf
  refine (shiftFunctor C (1 : ℤ)).map_injective ?_
  rw [hx, Functor.map_zero, ← cancel_epi ((shiftFunctorAdd C n 1).hom.app O), comp_zero,
    ← Category.assoc]
  exact key _ _

include h₀ in
/-- The fibre sees no maps of other degrees. -/
theorem subsingleton_hom_fibre {n : ℤ} (hn : n ≠ 0) : Subsingleton (O⟦n⟧ ⟶ N) :=
  ⟨fun _ _ => sub_eq_zero.1 (eq_zero_of_comp_eq_zero hX hT hg (biproduct.hom_ext _ _ fun _ =>
    (h₀ n hn).elim _ _))⟩

/-- The map from the fibre is injective on maps from `O`. -/
theorem injective_comp : Function.Injective fun a : O ⟶ N => a ≫ f :=
  (injective_iff_map_eq_zero (Preadditive.rightComp O f)).2 fun a ha => by
    let e := (shiftFunctorZero C ℤ).app O
    refine (cancel_epi e.hom).1 (Eq.trans ?_ comp_zero.symm)
    refine eq_zero_of_comp_eq_zero hX hT hg ?_
    rw [Category.assoc]
    exact (congrArg (e.hom ≫ ·) ha).trans comp_zero

include h₀ in
/-- If the maps to `X` form a projective module, `X` is a summand of the sum. -/
theorem nonempty_retract (hdet : ∀ Z : C, (∀ (n : ℤ) (a : O⟦n⟧ ⟶ Z), a = 0) → IsZero Z)
    [Module.Projective (End O)ᵐᵒᵖ (O ⟶ X)] : Nonempty (Retract X (⨁ fun _ : Fin m => O)) := by
  let ι (j : Fin m) : O ⟶ ⨁ fun _ : Fin m => O := biproduct.ι (fun _ : Fin m => O) j
  let p : (O ⟶ ⨁ fun _ : Fin m => O) →ₗ[(End O)ᵐᵒᵖ] (O ⟶ X) :=
    ((preadditiveCoyonedaObj O).map g).hom
  obtain ⟨s, hs⟩ := Module.projective_lifting_property p LinearMap.id hg
  have hs (x : O ⟶ X) : s x ≫ g = x := LinearMap.congr_fun hs x
  have ht (j : Fin m) : ∃ t : O ⟶ N, ι j - s (ι j ≫ g) = t ≫ f :=
    (Triangle.mk f g h).coyoneda_exact₂ hT _ (by
      change (ι j - s (ι j ≫ g)) ≫ g = 0
      rw [Preadditive.sub_comp, hs, sub_self])
  choose t ht using ht
  let T := biproduct.desc t
  have hT₀ (a : O ⟶ ⨁ fun _ : Fin m => O) : a ≫ T ≫ f = a - s (a ≫ g) := by
    have ha : a = ∑ j, (MulOpposite.op (a ≫ biproduct.π _ j) : (End O)ᵐᵒᵖ) • ι j := by
      refine ((Category.comp_id a).symm.trans (congrArg (a ≫ ·) biproduct.total.symm)).trans ?_
      rw [Preadditive.comp_sum]
      exact Finset.sum_congr rfl fun j _ => (Category.assoc _ _ _).symm
    have h₁ : a - s (a ≫ g) = ((LinearMap.id - s ∘ₗ p : _ →ₗ[(End O)ᵐᵒᵖ] _) a) := rfl
    rw [h₁, ha, map_sum, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h₂ : ι j ≫ T ≫ f = ι j - s (ι j ≫ g) := (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ f) (biproduct.ι_desc t j)).trans (ht j).symm)
    rw [map_smul]
    exact (Category.assoc _ _ _).trans (congrArg ((a ≫ biproduct.π _ j) ≫ ·) h₂)
  have hid (n : ℤ) (b : O⟦n⟧ ⟶ N) : b ≫ f ≫ T = b := by
    by_cases hn : n = 0
    · subst hn
      let e := (shiftFunctorZero C ℤ).app O
      have hfg : f ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ hT
      refine (cancel_epi e.inv).1 (injective_comp hX hT hg ?_)
      have h₁ := hT₀ (e.inv ≫ b ≫ f)
      have h₂ : (e.inv ≫ b ≫ f) ≫ g = 0 := by
        rw [Category.assoc, Category.assoc, hfg, comp_zero, comp_zero]
      rw [h₂, map_zero, sub_zero] at h₁
      simpa using h₁
    · exact (subsingleton_hom_fibre h₀ hX hT hg hn).elim _ _
  have : IsIso (f ≫ T) := isIso_of_bijective_of_detects (fun n : ℤ => O⟦n⟧)
    (fun i n => ⟨i + n, ⟨(shiftFunctorAdd C i n).app O⟩⟩) hdet _ fun n =>
      (show (fun b : O⟦n⟧ ⟶ N => b ≫ f ≫ T) = id from funext (hid n)) ▸ Function.bijective_id
  have h0 : h = 0 := by
    have h₁ : h ≫ f⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hT
    have h₂ : f ≫ T ≫ inv (f ≫ T) = 𝟙 N := by rw [← Category.assoc, IsIso.hom_inv_id]
    rw [← Category.comp_id h, ← (shiftFunctor C (1 : ℤ)).map_id, ← h₂, Functor.map_comp,
      ← Category.assoc, h₁, zero_comp]
  obtain ⟨i, hi⟩ : ∃ i : X ⟶ ⨁ fun _ : Fin m => O, 𝟙 X = i ≫ g :=
    (Triangle.mk f g h).coyoneda_exact₃ hT (𝟙 X) (by rw [h0]; exact comp_zero)
  exact ⟨⟨i, g, hi.symm⟩⟩

end Step

/-- The maps to a finite sum of copies, to an object spanned by finitely many maps. -/
theorem surjective_comp_desc {x : Fin m → (O ⟶ X)}
    (hx : Submodule.span (End O)ᵐᵒᵖ (Set.range x) = ⊤) :
    Function.Surjective fun a : O ⟶ ⨁ fun _ : Fin m => O => a ≫ biproduct.desc x := fun y => by
  obtain ⟨r, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1
    (hx ▸ Submodule.mem_top : y ∈ Submodule.span (End O)ᵐᵒᵖ (Set.range x))
  exact ⟨biproduct.lift fun j => (r j).unop, biproduct.lift_desc⟩

/-- **Objects of finite projective dimension** `n` are built from `O`, and they have no maps to the
shifts of `Z` by more than `n` if `O` has none to its positive shifts. -/
theorem prop_of_hasProjectiveDimensionLE [IsNoetherianRing (End O)ᵐᵒᵖ]
    (hdet : ∀ Z : C, (∀ (n : ℤ) (a : O⟦n⟧ ⟶ Z), a = 0) → IsZero Z)
    (h₀ : ∀ n : ℤ, n ≠ 0 → Subsingleton (O⟦n⟧ ⟶ O)) (P : ObjectProperty C) [P.IsTriangulated]
    [P.IsClosedUnderIsomorphisms] [P.IsStableUnderRetracts] (hP : P O) {Z : C}
    (hZ : ∀ i : ℤ, 0 < i → Subsingleton (O ⟶ Z⟦i⟧)) {n : ℕ} {X : C}
    (hX : ∀ n : ℤ, n ≠ 0 → Subsingleton (O⟦n⟧ ⟶ X)) [Module.Finite (End O)ᵐᵒᵖ (O ⟶ X)]
    (hn : HasProjectiveDimensionLE (ModuleCat.of (End O)ᵐᵒᵖ (O ⟶ X)) n) :
    P X ∧ ∀ i : ℤ, n < i → Subsingleton (X ⟶ Z⟦i⟧) := by
  have hPL (m : ℕ) : P (⨁ fun _ : Fin m => O) :=
    P.prop_of_iso (biproduct.isoProduct _).symm (P.prop_limit _ fun _ => hP)
  have hZL (m : ℕ) {i : ℤ} (hi : 0 < i) (u : (⨁ fun _ : Fin m => O) ⟶ Z⟦i⟧) : u = 0 :=
    biproduct.hom_ext' _ _ fun _ => (hZ i hi).elim _ _
  induction n generalizing X with
  | zero =>
    have := (IsProjective.iff_projective _).2
      ((projective_iff_hasProjectiveDimensionLE_zero _).2 hn)
    obtain ⟨m, x, hx⟩ := Submodule.fg_iff_exists_fin_generating_family.1
      (Module.Finite.fg_top (R := (End O)ᵐᵒᵖ) (M := O ⟶ X))
    obtain ⟨N, f, h, hT⟩ := distinguished_cocone_triangle₁ (biproduct.desc x)
    obtain ⟨r⟩ := nonempty_retract h₀ hX hT (surjective_comp_desc hx) hdet
    refine ⟨P.prop_of_retract r (hPL m), fun i hi => ⟨fun u v => ?_⟩⟩
    rw [← cancel_epi r.r, hZL m hi (r.r ≫ u), hZL m hi (r.r ≫ v)]
  | succ n ih =>
    obtain ⟨m, x, hx⟩ := Submodule.fg_iff_exists_fin_generating_family.1
      (Module.Finite.fg_top (R := (End O)ᵐᵒᵖ) (M := O ⟶ X))
    obtain ⟨N, f, h, hT⟩ := distinguished_cocone_triangle₁ (biproduct.desc x)
    have hg := surjective_comp_desc hx
    have hf := injective_comp hX hT hg
    let F := preadditiveCoyonedaObj O
    have hL : Module.Finite (End O)ᵐᵒᵖ (O ⟶ ⨁ fun _ : Fin m => O) := .equiv (homSumEquiv O m).symm
    have : IsNoetherian (End O)ᵐᵒᵖ (F.obj (⨁ fun _ : Fin m => O)) :=
      isNoetherian_of_isNoetherianRing_of_finite (End O)ᵐᵒᵖ (O ⟶ ⨁ fun _ : Fin m => O)
    have hfin : Module.Finite (End O)ᵐᵒᵖ (O ⟶ N) := .of_injective (F.map f).hom hf
    have hfg : f ≫ biproduct.desc x = 0 := comp_distTriang_mor_zero₁₂ _ hT
    have hS : (ShortComplex.mk (F.map f) (F.map (biproduct.desc x))
        (by rw [← F.map_comp, hfg, F.map_zero])).ShortExact :=
      ModuleCat.shortComplex_shortExact _ (fun a => ⟨fun ha => by
        obtain ⟨b, hb⟩ := (Triangle.mk f _ h).coyoneda_exact₂ hT a ha
        exact ⟨b, hb.symm⟩, fun ⟨b, hb⟩ => by
          subst hb
          exact (Category.assoc _ _ _).trans ((congrArg (b ≫ ·) hfg).trans comp_zero)⟩) hf hg
    have hpd : HasProjectiveDimensionLE (F.obj N) n :=
      (hS.hasProjectiveDimensionLT_X₃_iff n ((IsProjective.iff_projective _).1
        (Module.Projective.of_equiv (homSumEquiv O m).symm))).1 hn
    obtain ⟨h₁, h₂⟩ := ih (fun n hn => subsingleton_hom_fibre h₀ hX hT hg hn) hpd
    refine ⟨P.ext_of_isTriangulatedClosed₃ _ hT h₁ (hPL m), fun i hi => ⟨fun u v => ?_⟩⟩
    obtain ⟨w, hw⟩ : ∃ w : N⟦(1 : ℤ)⟧ ⟶ Z⟦i⟧, u - v = h ≫ w :=
      (Triangle.mk f _ h).yoneda_exact₃ hT _ (hZL m (by lia) _)
    let e := (shiftFunctorAdd' C (i - 1) 1 i (by simp)).app Z
    obtain ⟨w', hw'⟩ := (shiftFunctor C (1 : ℤ)).map_surjective (w ≫ e.hom)
    rw [(h₂ (i - 1) (by lia)).elim w' 0, Functor.map_zero] at hw'
    rw [← sub_eq_zero, hw, ← cancel_mono e.hom, Category.assoc, ← hw', comp_zero, zero_comp]

end CategoryTheory.Triangulated
