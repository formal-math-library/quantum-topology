import Canon.Lemmas.ComplementaryLemmas.PointSite
import Canon.Lemmas.ComplementaryLemmas.StableLifts.PointValues
import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes

/-!
# Direct images with partial supports

On the site with one point let `r` be a function on a set `X` with values in the positive rational
numbers. The subsets `{a ≤ r ≤ b}`, if they are finite, are the opens `U_{a,b}` of partial supports
on `X × S`. If `r` takes infinitely many small and infinitely many large values, the direct images
with the two partial supports and the direct image without condition on supports are different.
-/

open CategoryTheory Limits Opposite AlgebraicGeometry.Perfectoid
  AlgebraicGeometry.Perfectoid.PerfdData

universe w w' w''

noncomputable section

namespace ComplementaryLemmas.PointSite

variable {P : PerfdData.{0, 0, w'} (Discrete PUnit.{1})} [Nonempty (P.space.obj point)]
  {X S : (Discrete PUnit.{1})ᵒᵖ ⥤ Type} [Unique (S.obj (op point))]
  (r : X.obj (op point) → Set.Ioi (0 : ℚ))

variable (X S) in
/-- The projection `X × S → X` on points. -/
def fst (x : (X ⨯ S).obj (op point)) : X.obj (op point) :=
  (FunctorToTypes.binaryProductEquiv X S (op point) x).1

/-- If `S` is a point, `X × S` is `X`. -/
theorem bijective_fst : Function.Bijective (fst X S) :=
  ((FunctorToTypes.binaryProductEquiv X S (op point)).trans (Equiv.prodUnique _ _)).bijective

variable (S) in
/-- The preimage of an infinite set is infinite. -/
theorem infinite_preimage_fst {A : Set (X.obj (op point))} (h : A.Infinite) :
    (fst X S ⁻¹' A).Infinite :=
  h.preimage fun x _ => bijective_fst.surjective x

variable (P S) in
/-- The opens `U_{a,b} = {a ≤ r ≤ b}` for a positive function `r` on the points. -/
def annuli (hr : ∀ a b, (r ⁻¹' Set.Icc a b).Finite) : P.PartialSupportOpens X S where
  opens := ⟨fun i => subpresheaf (fst X S ⁻¹' (r ⁻¹' Set.Icc (OrderDual.ofDual i.1) i.2)),
    fun i j h T => Set.preimage_mono (Set.preimage_mono (Set.Icc_subset_Icc h.1 h.2))⟩
  isOpen _ _ _ := isOpenSubfunctor _
  isQuasiCompact i := isQuasiCompact_iff.2
    ((hr (OrderDual.ofDual i.1) i.2).preimage bijective_fst.injective.injOn)
  isQuasiSeparated _ _ _ := isQuasiSeparated
  eq_bot a b h := by
    ext T x
    refine iff_of_false (fun hx => ?_) id
    exact (hx.1.trans hx.2).not_gt h
  exhaustive := eq_top_iff.2 fun T x _ => Subfunctor.le_sheafify _ _ _
    ((Subfunctor.iSup_obj _ _).ge (Set.mem_iUnion.2 ⟨(OrderDual.toDual (r (fst X S x)),
      r (fst X S x)), le_rfl, le_rfl⟩))
  isOpen_sheafify_iSup _ := isOpenSubfunctor _

variable {r} (hr : ∀ a b, (r ⁻¹' Set.Icc a b).Finite)

/-- `U_a = {a ≤ r}`. -/
theorem uA_annuli (a : (Set.Ioi (0 : ℚ))ᵒᵈ) : ((annuli P S r hr).uA.obj a).obj.obj (op point) =
    fst X S ⁻¹' (r ⁻¹' Set.Ici (OrderDual.ofDual a)) := by
  refine (sheafify_obj _).trans ((Subfunctor.iSup_obj _ _).trans (Set.ext fun x => ?_))
  exact ⟨fun h => (Set.mem_iUnion.1 h).choose_spec.1, fun h => Set.mem_iUnion.2 ⟨_, h, le_rfl⟩⟩

/-- `U_b = {r ≤ b}`. -/
theorem uB_annuli (b : Set.Ioi (0 : ℚ)) : ((annuli P S r hr).uB.obj b).obj.obj (op point) =
    fst X S ⁻¹' (r ⁻¹' Set.Iic b) := by
  refine (sheafify_obj _).trans ((Subfunctor.iSup_obj _ _).trans (Set.ext fun x => ?_))
  exact ⟨fun h => (Set.mem_iUnion.1 h).choose_spec.2,
    fun h => Set.mem_iUnion.2 ⟨OrderDual.toDual (r (fst X S x)), le_rfl, h⟩⟩

section Values

variable (P) in
/-- Derived categories of functors on the points, as a theory of sheaves. -/
abbrev theory {sm : CohomologicalSmoothness (Discrete PUnit.{1})} (k : Type) [Field k]
    [∀ X : Cat.{0, 0}, HasDerivedCategory.{w''} (X ⥤ ModuleCat.{0} k)] :
    P.SheafTheory sm fun X => DerivedFunctors.Sheaves k ((DerivedFunctors.points point).obj X) :=
  DerivedFunctors.pointTheory P k (fun _ => inferInstance) fun _ => id_mem_of_mem_vTopology

variable {k : Type} [Field k] [Countable k]
  [∀ X : Cat.{0, 0}, HasDerivedCategory.{w''} (X ⥤ ModuleCat.{0} k)]
  {sm : CohomologicalSmoothness (Discrete PUnit.{1})}
  (L : StableLift.{w} (pushforwardSupported (theory (sm := sm) P k)
    (Functor.whiskerRight (prod.snd : X ⨯ S ⟶ S) typeToCat)))

include hr

/-- The points with `a ≤ r ≤ b` are finite in number. -/
theorem finite_inter_annuli (a b : Set.Ioi (0 : ℚ)) :
    (fst X S ⁻¹' (r ⁻¹' Set.Ici a) ∩ fst X S ⁻¹' (r ⁻¹' Set.Iic b)).Finite :=
  (hr a b).preimage (f := fst X S) bijective_fst.injective.injOn

/-- If `r ≤ b` has infinitely many solutions, `Rβ_{!+}` and `Rβ_{!-}` differ. -/
theorem isEmpty_pushforwardPlus_iso_pushforwardMinus {b : Set.Ioi (0 : ℚ)}
    (hb : (r ⁻¹' Set.Iic b).Infinite) : IsEmpty ((annuli P S r hr).pushforwardPlus L ≅
      (annuli P S r hr).pushforwardMinus L) := by
  have : Countable (Set.Ioi (0 : ℚ))ᵒᵈ := inferInstanceAs (Countable (Set.Ioi (0 : ℚ)))
  refine DerivedFunctors.isEmpty_colimit_iso L _ (annuli P S r hr).uB
    (infinite_preimage_fst S hb) (fun a => ?_) b
    (uB_annuli hr b).ge
  rw [uA_annuli, Set.inter_comm]
  exact finite_inter_annuli hr _ _

/-- If `r ≤ b` has infinitely many solutions, `Rβ_{!+}` and `Rβ_*` differ. -/
theorem isEmpty_pushforwardPlus_iso_pushforward {b : Set.Ioi (0 : ℚ)}
    (hb : (r ⁻¹' Set.Iic b).Infinite) : IsEmpty ((annuli P S r hr).pushforwardPlus L ≅
      (theory (sm := sm) P k).pushforward (Functor.whiskerRight prod.snd typeToCat)) := by
  have : Countable (Set.Ioi (0 : ℚ))ᵒᵈ := inferInstanceAs (Countable (Set.Ioi (0 : ℚ)))
  refine DerivedFunctors.isEmpty_colimit_iso_pushforward L (annuli P S r hr).uA
    (infinite_preimage_fst S hb) fun a => ?_
  rw [uA_annuli, Set.inter_comm]
  exact finite_inter_annuli hr _ _

/-- If `a ≤ r` has infinitely many solutions, `Rβ_{!-}` and `Rβ_*` differ. -/
theorem isEmpty_pushforwardMinus_iso_pushforward {a : Set.Ioi (0 : ℚ)}
    (ha : (r ⁻¹' Set.Ici a).Infinite) : IsEmpty ((annuli P S r hr).pushforwardMinus L ≅
      (theory (sm := sm) P k).pushforward (Functor.whiskerRight prod.snd typeToCat)) := by
  refine DerivedFunctors.isEmpty_colimit_iso_pushforward L (annuli P S r hr).uB
    (infinite_preimage_fst S ha) fun b => ?_
  rw [uB_annuli]
  exact finite_inter_annuli hr _ _

omit hr in
/-- **For the opens `{n | a ≤ 2 ^ n ≤ b}` of the integers, `Rβ_{!+}`, `Rβ_{!-}` and `Rβ_*` are
different functors.** -/
theorem exists_partialSupportOpens : ∃ (X S : (Discrete PUnit.{1})ᵒᵖ ⥤ Type)
    (U : P.PartialSupportOpens X S), ∀ L : StableLift.{w} (pushforwardSupported
      (theory (sm := sm) P k) (Functor.whiskerRight (prod.snd : X ⨯ S ⟶ S) typeToCat)),
        IsEmpty (U.pushforwardPlus L ≅ U.pushforwardMinus L) ∧
          IsEmpty (U.pushforwardPlus L ≅
            (theory (sm := sm) P k).pushforward (Functor.whiskerRight prod.snd typeToCat)) ∧
          IsEmpty (U.pushforwardMinus L ≅
            (theory (sm := sm) P k).pushforward (Functor.whiskerRight prod.snd typeToCat)) := by
  let X : (Discrete PUnit.{1})ᵒᵖ ⥤ Type := (Functor.const _).obj ℤ
  let S : (Discrete PUnit.{1})ᵒᵖ ⥤ Type := (Functor.const _).obj PUnit
  let _ : Unique (S.obj (op point)) := PUnit.instUnique
  let r (n : ℤ) : Set.Ioi (0 : ℚ) := ⟨2 ^ n, zpow_pos (two_pos (α := ℚ)) n⟩
  have hr (a b : Set.Ioi (0 : ℚ)) : (r ⁻¹' Set.Icc a b).Finite := by
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (b : ℚ) one_lt_two
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one a.2 (one_half_lt_one (α := ℚ))
    refine (Set.finite_Icc (-(M : ℤ)) N).subset fun n hn => ⟨?_, ?_⟩
    · refine ((zpow_lt_zpow_iff_right₀ (one_lt_two (α := ℚ))).1 (lt_of_lt_of_le ?_ hn.1)).le
      simpa using hM
    · refine ((zpow_lt_zpow_iff_right₀ (one_lt_two (α := ℚ))).1 (lt_of_le_of_lt hn.2 ?_)).le
      simpa using hN
  have h₁ : (r ⁻¹' Set.Iic (r 0)).Infinite := (Set.Iic_infinite (0 : ℤ)).mono fun n hn =>
    (zpow_le_zpow_iff_right₀ (one_lt_two (α := ℚ))).2 hn
  have h₂ : (r ⁻¹' Set.Ici (r 0)).Infinite := (Set.Ici_infinite (0 : ℤ)).mono fun n hn =>
    (zpow_le_zpow_iff_right₀ (one_lt_two (α := ℚ))).2 hn
  exact ⟨X, S, annuli P S r hr, fun L => ⟨isEmpty_pushforwardPlus_iso_pushforwardMinus hr L h₁,
    isEmpty_pushforwardPlus_iso_pushforward hr L h₁,
    isEmpty_pushforwardMinus_iso_pushforward hr L h₂⟩⟩

end Values

end ComplementaryLemmas.PointSite
