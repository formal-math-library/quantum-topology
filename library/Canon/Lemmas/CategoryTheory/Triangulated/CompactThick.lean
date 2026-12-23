import Mathlib.CategoryTheory.Triangulated.Generators
import Mathlib.CategoryTheory.Triangulated.Yoneda
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# Compact objects lie in the thick envelope of compact generators

In a triangulated category with coproducts, a family of compact objects which detects zero objects
generates all compact objects by shifts, finite sums, extensions and retracts (Neeman).
Compactness enters through the property `factorsFiniteSums`: every map into a coproduct is fixed by
the projection to finitely many summands.
-/

open CategoryTheory Limits Pretriangulated
open scoped ZeroObject

universe w v u

namespace CategoryTheory.Triangulated.CompactThick

variable {C : Type u} [Category.{v} C] [Preadditive C]

section Restrict

variable {J : Type*} (Y : J → C) [HasCoproduct Y]

open scoped Classical in
/-- The projection from a coproduct to one summand which kills all the other summands. -/
noncomputable def sigmaProj (j : J) : ∐ Y ⟶ Y j := Sigma.π Y j

/-- The projection to a summand splits its inclusion. -/
@[reassoc (attr := simp)]
lemma ι_sigmaProj_self (j : J) : Sigma.ι Y j ≫ sigmaProj Y j = 𝟙 (Y j) := by
  classical
  rw [sigmaProj]
  convert Sigma.ι_π_eq_id (f := Y) j

/-- The projection to a summand kills the other summands. -/
@[reassoc]
lemma ι_sigmaProj_of_ne {i j : J} (h : i ≠ j) : Sigma.ι Y i ≫ sigmaProj Y j = 0 := by
  classical
  rw [sigmaProj]
  convert Sigma.ι_π_of_ne (f := Y) h

/-- The idempotent of a coproduct which keeps the summands in a finite set and kills the others. -/
noncomputable def sigmaRestrict (s : Finset J) : ∐ Y ⟶ ∐ Y :=
  ∑ j ∈ s, sigmaProj Y j ≫ Sigma.ι Y j

/-- On a kept summand the restriction is the inclusion. -/
lemma ι_sigmaRestrict_of_mem {s : Finset J} {j : J} (hj : j ∈ s) :
    Sigma.ι Y j ≫ sigmaRestrict Y s = Sigma.ι Y j := by
  classical
  rw [sigmaRestrict, Preadditive.comp_sum, Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    rw [ι_sigmaProj_of_ne_assoc _ (Ne.symm hi), zero_comp]
  · exact fun h => (h hj).elim

/-- On a summand outside the finite set the restriction vanishes. -/
lemma ι_sigmaRestrict_of_notMem {s : Finset J} {j : J} (hj : j ∉ s) :
    Sigma.ι Y j ≫ sigmaRestrict Y s = 0 := by
  rw [sigmaRestrict, Preadditive.comp_sum, Finset.sum_eq_zero]
  intro i hi
  rw [ι_sigmaProj_of_ne_assoc _ (fun h : j = i => hj (by subst h; exact hi)), zero_comp]

/-- A map fixed by the restriction to a finite set is fixed by the restriction to a larger one. -/
lemma comp_sigmaRestrict_mono {X : C} {f : X ⟶ ∐ Y} {s t : Finset J} (hst : s ⊆ t)
    (hf : f ≫ sigmaRestrict Y s = f) : f ≫ sigmaRestrict Y t = f := by
  suffices h : sigmaRestrict Y s ≫ sigmaRestrict Y t = sigmaRestrict Y s by
    rw [← hf, Category.assoc, h]
  conv_lhs => rw [sigmaRestrict, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Category.assoc, ι_sigmaRestrict_of_mem Y (hst hj)]

end Restrict

variable (C) in
/-- The objects `X` such that every map from `X` to a coproduct factors through finitely many
summands. -/
def factorsFiniteSums : ObjectProperty C := fun X =>
  ∀ ⦃J : Type w⦄ (Y : J → C) [HasCoproduct Y] (f : X ⟶ ∐ Y),
    ∃ s : Finset J, f ≫ sigmaRestrict Y s = f

instance : (factorsFiniteSums.{w} C).IsClosedUnderIsomorphisms where
  of_iso e hX := fun J Y _ f => by
    obtain ⟨s, hs⟩ := hX Y (e.hom ≫ f)
    refine ⟨s, ?_⟩
    rw [← cancel_epi e.hom, ← Category.assoc, hs]

section Tower

variable (W : ℕ → C) (s : ∀ n, W n ⟶ W (n + 1))

/-- The map from `W k` to `W N` along the sequence for `k ≤ N`, and zero otherwise. -/
noncomputable def stepTo (k N : ℕ) : W k ⟶ W N :=
  if h : k ≤ N then (Functor.ofSequence s).map (homOfLE h) else 0

/-- `stepTo` from an index to itself is the identity. -/
lemma stepTo_self (k : ℕ) : stepTo W s k k = 𝟙 (W k) := by
  unfold stepTo
  exact (dif_pos le_rfl).trans ((Functor.ofSequence s).map_id k)

/-- `stepTo` begins with a step of the sequence. -/
lemma stepTo_succ {k N : ℕ} (h : k < N) :
    stepTo W s k N = s k ≫ stepTo W s (k + 1) N := by
  unfold stepTo
  refine (dif_pos h.le).trans ?_
  refine Eq.trans ?_ (congrArg (s k ≫ ·) (dif_pos h).symm)
  refine Eq.trans ?_ (congrArg (· ≫ (Functor.ofSequence s).map (homOfLE h))
    (Functor.ofSequence_map_homOfLE_succ s k))
  exact (Functor.ofSequence s).map_comp (homOfLE (Nat.le_add_right k 1)) (homOfLE h)

/-- `stepTo` can be extended by a step of the sequence at the end. -/
lemma stepTo_comp {k N : ℕ} (h : k ≤ N) :
    stepTo W s k N ≫ s N = stepTo W s k (N + 1) := by
  unfold stepTo
  refine Eq.trans ?_ (dif_pos (Nat.le_succ_of_le h)).symm
  refine (congrArg (· ≫ s N) (dif_pos h)).trans ?_
  refine (congrArg ((Functor.ofSequence s).map (homOfLE h) ≫ ·)
    (Functor.ofSequence_map_homOfLE_succ s N)).symm.trans ?_
  exact ((Functor.ofSequence s).map_comp (homOfLE h) (homOfLE (Nat.le_add_right N 1))).symm

/-- `stepTo` backwards is zero. -/
lemma stepTo_of_lt {k N : ℕ} (h : N < k) : stepTo W s k N = 0 := dif_neg (not_le.2 h)

variable [HasCoproducts.{w} C]

/-- The map `1 - shift` of the telescope. -/
noncomputable def telescopeMap :
    (∐ fun n : ULift.{w} ℕ => W n.down) ⟶ ∐ fun n : ULift.{w} ℕ => W n.down :=
  Sigma.desc fun n => Sigma.ι (fun n : ULift.{w} ℕ => W n.down) n -
    s n.down ≫ Sigma.ι (fun n : ULift.{w} ℕ => W n.down) ⟨n.down + 1⟩

/-- The map from the telescope's coproduct to `W N` by the steps of the sequence. -/
noncomputable def telescopeTo (N : ℕ) : (∐ fun n : ULift.{w} ℕ => W n.down) ⟶ W N :=
  Sigma.desc fun n => stepTo W s n.down N

/-- `1 - shift` followed by `telescopeTo N` is the projection to the `N`-th summand. -/
lemma telescopeMap_telescopeTo (N : ℕ) :
    telescopeMap W s ≫ telescopeTo W s N =
      sigmaProj (fun n : ULift.{w} ℕ => W n.down) ⟨N⟩ := by
  refine Sigma.hom_ext _ _ fun ⟨k⟩ => ?_
  rw [telescopeMap, telescopeTo, Sigma.ι_desc_assoc, Preadditive.sub_comp, Category.assoc,
    Sigma.ι_desc, Sigma.ι_desc]
  rcases lt_trichotomy k N with h | h | h
  · rw [ι_sigmaProj_of_ne _ (fun e => h.ne (congrArg ULift.down e)), stepTo_succ W s h, sub_self]
  · subst h
    rw [ι_sigmaProj_self, stepTo_self, stepTo_of_lt W s k.lt_succ_self, comp_zero, sub_zero]
  · rw [ι_sigmaProj_of_ne _ (fun e => h.ne' (congrArg ULift.down e)), stepTo_of_lt W s h,
      stepTo_of_lt W s (Nat.lt_succ_of_lt h), comp_zero, sub_zero]

end Tower

section FactorClass

variable [HasShift C ℤ] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] (S Q : ObjectProperty C)

/-- The objects `B` such that every map to `B` from an object of `S` factors through an object
of `Q`. -/
def factorsThrough : ObjectProperty C := fun B =>
  ∀ ⦃K : C⦄, S K → ∀ f : K ⟶ B,
    ∃ (E : C) (e : K ⟶ E) (p : E ⟶ B), Q E ∧ e ≫ p = f

omit [Preadditive C] [HasShift C ℤ] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] in
/-- `Q` itself satisfies the factorisation property. -/
lemma le_mapsFactorThrough {S : ObjectProperty C} : Q ≤ factorsThrough S Q := fun B hB _ _ f =>
  ⟨B, f, 𝟙 B, hB, Category.comp_id f⟩

variable [Q.IsTriangulated] [Q.IsClosedUnderIsomorphisms]

/-- A sum of two maps which factor through `Q` factors through `Q`. -/
lemma exists_factor_add {K B : C} {f g : K ⟶ B}
    (hf : ∃ (E : C) (e : K ⟶ E) (p : E ⟶ B), Q E ∧ e ≫ p = f)
    (hg : ∃ (E : C) (e : K ⟶ E) (p : E ⟶ B), Q E ∧ e ≫ p = g) :
    ∃ (E : C) (e : K ⟶ E) (p : E ⟶ B), Q E ∧ e ≫ p = f + g := by
  obtain ⟨E, e, p, hE, rfl⟩ := hf
  obtain ⟨E', e', p', hE', rfl⟩ := hg
  exact ⟨E ⊞ E', biprod.lift e e', biprod.desc p p',
    Q.ext_of_isTriangulatedClosed₂ _ (binaryBiproductTriangle_distinguished E E') hE hE',
    biprod.lift_desc⟩

/-- Finite sums of maps which factor through `Q` factor through `Q`. -/
lemma exists_factor_sum {J : Type*} {K B : C} (s : Finset J) (f : J → (K ⟶ B))
    (hf : ∀ j ∈ s, ∃ (E : C) (e : K ⟶ E) (p : E ⟶ B), Q E ∧ e ≫ p = f j) :
    ∃ (E : C) (e : K ⟶ E) (p : E ⟶ B), Q E ∧ e ≫ p = ∑ j ∈ s, f j :=
  Finset.sum_induction f (fun h => ∃ (E : C) (e : K ⟶ E) (p : E ⟶ B), Q E ∧ e ≫ p = h)
    (fun _ _ => exists_factor_add Q)
    (by
      obtain ⟨Z, hZ, hQ⟩ := Q.exists_prop_of_containsZero
      exact ⟨Z, 0, 0, hQ, zero_comp⟩) hf

instance : (factorsThrough S Q).IsClosedUnderIsomorphisms where
  of_iso i hB := fun K hK f => by
    obtain ⟨E, e, p, hE, h⟩ := hB hK (f ≫ i.inv)
    exact ⟨E, e, p ≫ i.hom, hE, by rw [← Category.assoc, h]; simp⟩

instance [S.IsStableUnderShift ℤ] : (factorsThrough S Q).IsStableUnderShift ℤ where
  isStableUnderShiftBy n :=
    { le_shift := fun B hB K hK f => by
        obtain ⟨E, e, p, hE, h⟩ := hB (S.le_shift (-n) K hK)
          (f⟦-n⟧' ≫ (shiftShiftNeg B n).hom)
        let a := (shiftEquiv C n).symm.toAdjunction
        refine ⟨E⟦n⟧, a.homEquiv K E e, p⟦n⟧' , Q.le_shift n E hE, ?_⟩
        refine (a.homEquiv_naturality_right e p).symm.trans ?_
        refine (congrArg (a.homEquiv K B) h).trans ?_
        refine (Equiv.eq_symm_apply _).1 ?_
        exact (a.homEquiv_counit ..).symm }

/-- Factorisation through `Q` passes to extensions. -/
lemma mapsFactorThrough_ext₂ {S : ObjectProperty C} [S.IsTriangulated]
    [S.IsClosedUnderIsomorphisms] (hQ : Q ≤ S) (T : Triangle C)
    (hT : T ∈ distTriang C) (h₁ : factorsThrough S Q T.obj₁)
    (h₃ : factorsThrough S Q T.obj₃) : factorsThrough S Q T.obj₂ := by
  intro K hK f
  obtain ⟨E, e, c, hE, hec⟩ := h₃ hK (f ≫ T.mor₂)
  obtain ⟨N, a, b, hN⟩ := distinguished_cocone_triangle e
  obtain ⟨d, hd⟩ := Triangle.yoneda_exact₂ _ hN (c ≫ T.mor₃) (by
    change e ≫ c ≫ T.mor₃ = 0
    rw [← Category.assoc, hec, Category.assoc, comp_distTriang_mor_zero₂₃ _ hT, comp_zero])
  change c ≫ T.mor₃ = a ≫ d at hd
  have hN' : S N := S.ext_of_isTriangulatedClosed₃ _ hN hK (hQ _ hE)
  obtain ⟨E', e', q, hE', he'⟩ :=
    (factorsThrough S Q).le_shift (1 : ℤ) T.obj₁ h₁ hN' d
  obtain ⟨F, i, k, hF⟩ := distinguished_cocone_triangle₁ (a ≫ e')
  have hFQ : Q F := Q.ext_of_isTriangulatedClosed₁ _ hF hE hE'
  obtain ⟨l, hl⟩ : ∃ l : K ⟶ F, e = l ≫ i := Triangle.coyoneda_exact₂ _ hF e (by
    change e ≫ a ≫ e' = 0
    have h0 : e ≫ a = 0 := comp_distTriang_mor_zero₁₂ _ hN
    rw [← Category.assoc, h0, zero_comp])
  obtain ⟨r, hr⟩ : ∃ r : F ⟶ T.obj₂, i ≫ c = r ≫ T.mor₂ :=
      Triangle.coyoneda_exact₃ T hT (i ≫ c) (by
    have h0 : i ≫ a ≫ e' = 0 := comp_distTriang_mor_zero₁₂ _ hF
    have h1 : i ≫ c ≫ T.mor₃ = (i ≫ a ≫ e') ≫ q := by
      rw [hd, ← he']; simp
    rw [Category.assoc, h1, h0, zero_comp])
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ T hT (f - l ≫ r) (by
    rw [Preadditive.sub_comp, Category.assoc, ← hr, ← Category.assoc, ← hl, hec, sub_self])
  obtain ⟨E'', e'', p'', hE'', hp''⟩ := h₁ hK g
  have h := exists_factor_add Q (f := l ≫ r) (g := g ≫ T.mor₁) ⟨F, l, r, hFQ, rfl⟩
    ⟨E'', e'', p'' ≫ T.mor₁, hE'', by rw [← Category.assoc, hp'']⟩
  rwa [← hg, add_sub_cancel] at h

end FactorClass

variable [HasShift C ℤ] [HasCoproducts.{w} C]

instance [∀ n : ℤ, (shiftFunctor C n).Additive] : (factorsFiniteSums.{w} C).IsStableUnderShift ℤ where
  isStableUnderShiftBy n :=
    { le_shift := fun X hX J Y _ f => by
        classical
        let Y' : J → C := fun j => (Y j)⟦-n⟧
        let c : ∐ Y' ⟶ (∐ Y)⟦-n⟧ := sigmaComparison (shiftFunctor C (-n)) Y
        have : IsIso c := inferInstanceAs (IsIso (sigmaComparison (shiftFunctor C (-n)) Y))
        let u : X ⟶ (X⟦n⟧)⟦-n⟧ := (shiftShiftNeg X n).inv
        obtain ⟨s, hs⟩ := hX Y' (u ≫ f⟦-n⟧' ≫ inv c)
        refine ⟨s, (shiftFunctor C (-n)).map_injective ?_⟩
        have hc : sigmaRestrict Y' s ≫ c = c ≫ (sigmaRestrict Y s)⟦-n⟧' := by
          refine Sigma.hom_ext _ _ fun j => ?_
          have hj : Sigma.ι Y' j ≫ c = (Sigma.ι Y j)⟦-n⟧' :=
            ι_comp_sigmaComparison (shiftFunctor C (-n)) Y j
          rw [← Category.assoc, ← Category.assoc, hj]
          by_cases h : j ∈ s
          · rw [ι_sigmaRestrict_of_mem Y' h, hj, ← Functor.map_comp,
              ι_sigmaRestrict_of_mem Y h]
          · rw [ι_sigmaRestrict_of_notMem Y' h, zero_comp, ← Functor.map_comp,
              ι_sigmaRestrict_of_notMem Y h, Functor.map_zero]
        have h₁ := congrArg (fun g => g ≫ c) hs
        simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, hc,
          IsIso.inv_hom_id_assoc] at h₁
        rw [Functor.map_comp, ← cancel_epi u]
        exact h₁ }

variable [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

instance : (factorsFiniteSums.{w} C).IsTriangulatedClosed₂ :=
  .mk' fun T hT h₁ h₃ J Y _ f => by
    classical
    obtain ⟨s, hs⟩ := h₁ Y (T.mor₁ ≫ f)
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ T hT (f - f ≫ sigmaRestrict Y s) (by
      rw [Preadditive.comp_sub, ← Category.assoc, hs, sub_self])
    obtain ⟨t, ht⟩ := h₃ Y g
    refine ⟨s ∪ t, ?_⟩
    have hf : f = f ≫ sigmaRestrict Y s + T.mor₂ ≫ g := by rw [← hg]; abel
    have hs' : (f ≫ sigmaRestrict Y s) ≫ sigmaRestrict Y s = f ≫ sigmaRestrict Y s := by
      rw [Category.assoc]
      congr 1
      conv_lhs => rw [sigmaRestrict, Preadditive.sum_comp]
      exact Finset.sum_congr rfl fun j hj => by
        rw [Category.assoc, ← sigmaRestrict, ι_sigmaRestrict_of_mem Y hj]
    have hg' : g ≫ sigmaRestrict Y (s ∪ t) = g :=
      comp_sigmaRestrict_mono Y Finset.subset_union_right ht
    rw [hf, Preadditive.add_comp, comp_sigmaRestrict_mono Y Finset.subset_union_left hs',
      Category.assoc, hg']

instance : (factorsFiniteSums.{w} C).IsTriangulated where
  exists_zero := ⟨0, isZero_zero C, fun _ _ _ _ => ⟨∅, (isZero_zero C).eq_of_src _ _⟩⟩

section Factor

variable (Q : ObjectProperty C)

/-- The objects `B` such that every map to `B` from an object of `factorsFiniteSums` factors
through an object of `Q`. -/
abbrev mapsFactorThrough : ObjectProperty C :=
  factorsThrough (factorsFiniteSums.{w} C) Q

variable [Q.IsTriangulated] [Q.IsClosedUnderIsomorphisms]

/-- Factorisation through `Q` passes to coproducts. -/
lemma mapsFactorThrough_sigma {J : Type w} (Y : J → C)
    (hY : ∀ j, mapsFactorThrough.{w} Q (Y j)) : mapsFactorThrough.{w} Q (∐ Y) := by
  intro K hK f
  obtain ⟨s, hs⟩ := hK Y f
  rw [← hs, sigmaRestrict, Preadditive.comp_sum]
  refine exists_factor_sum Q s _ fun j _ => ?_
  obtain ⟨E, e, p, hE, h⟩ := hY j hK (f ≫ sigmaProj Y j)
  exact ⟨E, e, p ≫ Sigma.ι Y j, hE, by rw [← Category.assoc, h, Category.assoc]⟩

end Factor

variable [LocallySmall.{w} C] {ι : Type w} (G : ι → C) (Q : ObjectProperty C) [Q.IsTriangulated]

/-- All maps from shifts of the generators to `X`. -/
abbrev CellIndex (X : C) : Type w := Σ i : ι, Σ n : ULift.{w} ℤ, Shrink.{w} ((G i)⟦n.down⟧ ⟶ X)

/-- The coproduct of the shifted generators over all their maps to `X`. -/
noncomputable def cells (X : C) : C := ∐ fun a : CellIndex G X => (G a.1)⟦a.2.1.down⟧

/-- The tautological map to `X` from the coproduct of cells. -/
noncomputable def cellsTo (X : C) : cells G X ⟶ X := Sigma.desc fun a => (equivShrink _).symm a.2.2

/-- The cofibre of the tautological map from the cells. -/
noncomputable def killCells (X : C) : C :=
  (distinguished_cocone_triangle (cellsTo G X)).choose

/-- The map from `X` to the cofibre of its cells. -/
noncomputable def toKillCells (X : C) : X ⟶ killCells G X :=
  (distinguished_cocone_triangle (cellsTo G X)).choose_spec.choose

/-- Every map from a shifted generator to `X` dies in `killCells G X`. -/
lemma comp_toKillCells {X : C} (i : ι) (n : ℤ) (f : (G i)⟦n⟧ ⟶ X) :
    f ≫ toKillCells G X = 0 := by
  have h0 : cellsTo G X ≫ toKillCells G X = 0 := comp_distTriang_mor_zero₁₂ _
    (distinguished_cocone_triangle (cellsTo G X)).choose_spec.choose_spec.choose_spec
  have hf : f = Sigma.ι (fun a : CellIndex G X => (G a.1)⟦a.2.1.down⟧) ⟨i, ⟨n⟩, equivShrink _ f⟩ ≫
      cellsTo G X := ((equivShrink _).symm_apply_apply f).symm.trans
        (Sigma.ι_desc (fun a : CellIndex G X => (equivShrink _).symm a.2.2)
          ⟨i, ⟨n⟩, equivShrink _ f⟩).symm
  exact (congrArg (· ≫ toKillCells G X) hf).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) h0).trans comp_zero))

/-- The sequence obtained by killing cells repeatedly. -/
noncomputable def killSeq (X : C) : ℕ → C
  | 0 => X
  | n + 1 => killCells G (killSeq X n)

variable [IsTriangulated C]

/-- If every shift of every generator satisfies `Q`, and the
generators detect zero objects, then every object of `factorsFiniteSums` is a retract of an
object of `Q`. -/
theorem exists_retract_of_factorsFiniteSums [Q.IsClosedUnderIsomorphisms]
    (hQ : Q ≤ factorsFiniteSums.{w} C) (hG : ∀ i, Q (G i))
    (hgen : ∀ X : C, (∀ (i : ι) (n : ℤ) (f : (G i)⟦n⟧ ⟶ X), f = 0) → IsZero X)
    {K : C} (hK : factorsFiniteSums.{w} C K) : ∃ E : C, Q E ∧ Nonempty (Retract K E) := by
  classical
  have : (mapsFactorThrough.{w} Q).IsTriangulated :=
    { toIsTriangulatedClosed₂ := .mk' (mapsFactorThrough_ext₂ Q hQ)
      exists_zero := by
        obtain ⟨Z, hZ, hZQ⟩ := Q.exists_prop_of_containsZero
        exact ⟨Z, hZ, le_mapsFactorThrough Q Z hZQ⟩ }
  let s : ∀ n, killSeq G K n ⟶ killSeq G K (n + 1) := fun n => toKillCells G _
  have hs : ∀ n, (mapsFactorThrough.{w} Q).trW (s n) := fun n => by
    have hd := (distinguished_cocone_triangle
      (cellsTo G (killSeq G K n))).choose_spec.choose_spec.choose_spec
    refine ObjectProperty.trW.mk' _ hd ?_
    exact mapsFactorThrough_sigma Q _ fun a =>
      le_mapsFactorThrough Q _ (Q.le_shift _ _ (hG a.1))
  let T := fun n : ULift.{w} ℕ => killSeq G K n.down
  let d : ∐ T ⟶ ∐ T := telescopeMap (killSeq G K) s
  have hd : ∀ N, d ≫ telescopeTo (killSeq G K) s N = sigmaProj T ⟨N⟩ :=
    telescopeMap_telescopeTo (killSeq G K) s
  obtain ⟨Z, φ, δ, hT⟩ : ∃ (Z : C) (φ : ∐ T ⟶ Z) (δ : Z ⟶ (∐ T)⟦(1 : ℤ)⟧),
      Triangle.mk d φ δ ∈ distTriang C := distinguished_cocone_triangle d
  -- the telescope is split by the projections, also after a shift
  have hinj : ∀ {X : C}, factorsFiniteSums.{w} C X → ∀ g : X ⟶ ∐ T,
      g ≫ d = 0 → g = 0 := by
    intro X hX g hg
    obtain ⟨a, ha⟩ := hX T g
    rw [← ha, sigmaRestrict, Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun ⟨k⟩ _ => ?_
    have h0 : g ≫ sigmaProj T ⟨k⟩ = 0 := (congrArg (g ≫ ·) (hd k)).symm.trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hg).trans zero_comp))
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h0).trans zero_comp)
  have hφ : ∀ n : ℕ, Sigma.ι T ⟨n⟩ ≫ φ = s n ≫ Sigma.ι T ⟨n + 1⟩ ≫ φ := fun n => by
    have h0 : d ≫ φ = 0 := comp_distTriang_mor_zero₁₂ _ hT
    have h1 : Sigma.ι T ⟨n⟩ ≫ d = Sigma.ι T ⟨n⟩ - s n ≫ Sigma.ι T ⟨n + 1⟩ := Sigma.ι_desc _ _
    have h2 : (Sigma.ι T ⟨n⟩ - s n ≫ Sigma.ι T ⟨n + 1⟩) ≫ φ = 0 := by
      rw [← h1, Category.assoc, h0, comp_zero]
    rw [Preadditive.sub_comp, Category.assoc] at h2
    exact sub_eq_zero.1 h2
  -- no shifted generator maps to the homotopy colimit
  have hZ : IsZero Z := hgen Z fun i n f => by
    let X := (G i)⟦n⟧
    have hX : factorsFiniteSums.{w} C X := hQ _ (Q.le_shift n _ (hG i))
    have hfδ : f ≫ δ = 0 := by
      let a := (shiftEquiv C (1 : ℤ)).symm.toAdjunction
      have hzero : ∀ A B : C, (a.homEquiv A B).symm 0 = 0 := fun A B => by
        rw [Adjunction.homEquiv_counit, Functor.map_zero, zero_comp]
      have h1 : δ ≫ d⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hT
      apply (a.homEquiv X (∐ T)).symm.injective
      refine (hinj ((factorsFiniteSums.{w} C).le_shift (-1 : ℤ) X hX) _ ?_).trans (hzero _ _).symm
      refine (a.homEquiv_naturality_right_symm (f ≫ δ) d).symm.trans ?_
      refine (congrArg (a.homEquiv X (∐ T)).symm ?_).trans (hzero _ _)
      exact (Category.assoc f δ _).trans ((congrArg (f ≫ ·) h1).trans comp_zero)
    obtain ⟨g, hg⟩ : ∃ g : X ⟶ ∐ T, f = g ≫ φ := Triangle.coyoneda_exact₃ _ hT f hfδ
    obtain ⟨a, ha⟩ := hX T g
    rw [hg, ← ha, sigmaRestrict, Preadditive.comp_sum, Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun ⟨k⟩ _ => ?_
    have hk : (g ≫ sigmaProj T ⟨k⟩) ≫ s k = 0 := comp_toKillCells G i n (g ≫ sigmaProj T ⟨k⟩)
    refine (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (sigmaProj T ⟨k⟩ ≫ ·) (hφ k)))).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans ?_)
    exact (congrArg (· ≫ _) hk).trans zero_comp
  obtain ⟨g, hg⟩ : ∃ g : K ⟶ ∐ T, Sigma.ι T ⟨0⟩ = g ≫ d :=
    Triangle.coyoneda_exact₂ _ hT (Sigma.ι T ⟨0⟩) (hZ.eq_of_tgt _ _)
  obtain ⟨a, ha⟩ := hK T g
  obtain ⟨N, hN⟩ : ∃ N, ∀ k ∈ a, k.down < N :=
    ⟨a.sup (fun k => k.down) + 1, fun k hk =>
      Nat.lt_succ_of_le (Finset.le_sup (f := fun k : ULift.{w} ℕ => k.down) hk)⟩
  have hzero : stepTo (killSeq G K) s 0 N = 0 := by
    have h1 : Sigma.ι T ⟨0⟩ ≫ telescopeTo (killSeq G K) s N = stepTo (killSeq G K) s 0 N :=
      Sigma.ι_desc _ _
    rw [← h1, hg, ← ha]
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hd N)).trans
      ((Category.assoc _ _ _).trans ?_))
    have h2 : sigmaRestrict T a ≫ sigmaProj T ⟨N⟩ = 0 := by
      refine Sigma.hom_ext _ _ fun j => ?_
      by_cases hj : j ∈ a
      · rw [← Category.assoc, ι_sigmaRestrict_of_mem T hj, comp_zero,
          ι_sigmaProj_of_ne _ (fun e => (hN j hj).ne (congrArg ULift.down e))]
      · rw [← Category.assoc, ι_sigmaRestrict_of_notMem T hj, zero_comp, comp_zero]
    exact (congrArg (g ≫ ·) h2).trans comp_zero
  have hmem : ∀ n, (mapsFactorThrough.{w} Q).trW (stepTo (killSeq G K) s 0 n) := by
    intro n
    induction n with
    | zero => rw [stepTo_self]; exact MorphismProperty.id_mem _ _
    | succ n ih =>
      have : stepTo (killSeq G K) s 0 (n + 1) = stepTo (killSeq G K) s 0 n ≫ s n := by
        exact (stepTo_comp (killSeq G K) s (Nat.zero_le n)).symm
      rw [this]
      exact MorphismProperty.comp_mem _ _ _ ih (hs n)
  obtain ⟨F, u, v, hF, hFm⟩ := (ObjectProperty.trW_iff' _ _).1 (hmem N)
  obtain ⟨l, hl⟩ := Triangle.coyoneda_exact₂ _ hF (𝟙 K) (by
    exact (congrArg (𝟙 K ≫ ·) hzero).trans comp_zero)
  obtain ⟨E, e, p, hE, hep⟩ := hFm hK l
  exact ⟨E, hE, ⟨⟨e, p ≫ u, (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ u) hep).trans hl.symm)⟩⟩⟩

/-- Neeman's theorem: an object of `factorsFiniteSums` lies in every triangulated, retract-stable
property which contains a detecting family of such objects. -/
theorem prop_of_factorsFiniteSums [Q.IsStableUnderRetracts]
    (hc : ∀ i, factorsFiniteSums.{w} C (G i)) (hG : ∀ i, Q (G i))
    (hgen : ∀ X : C, (∀ (i : ι) (n : ℤ) (f : (G i)⟦n⟧ ⟶ X), f = 0) → IsZero X)
    {K : C} (hK : factorsFiniteSums.{w} C K) : Q K := by
  obtain ⟨E, hE, ⟨r⟩⟩ := exists_retract_of_factorsFiniteSums G (Q ⊓ factorsFiniteSums.{w} C)
    inf_le_right (fun i => ⟨hG i, hc i⟩) hgen hK
  exact Q.prop_of_retract r hE.1

end CategoryTheory.Triangulated.CompactThick
