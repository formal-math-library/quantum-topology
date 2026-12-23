import Canon.HigherCat.Hybrid
import Canon.Lemmas.HigherCat.HybridDiscrete
import Canon.Lemmas.HigherCat.InftyNCat
import Canon.Lemmas.HigherCat.MonoWeakEquivalence
import Canon.Lemmas.InfinityCat.Stable.DiagramExtension

/-!
# Strict models for the discreteness condition

An n-uple simplicial space that satisfies the discreteness condition at some places has a levelwise
weak homotopy equivalence to one that is strictly discrete there: the diagrams behind a `0` at these
places are constant diagrams at sets. One place `j` after the other, the image in every level of the
level with a `0` at the place `j` is collapsed to its set of connected components.

## Main results

* `HigherCat.isWeakEquivalence_inl_of_isPushout`: simplicial sets are left proper.
* `HigherCat.exists_strict_of_satisfiesSC`: strict models.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed Simplicial Opposite

namespace HigherCat

/-- **Left properness**: the pushout of a weak homotopy equivalence along a monomorphism is a weak
homotopy equivalence. -/
theorem isWeakEquivalence_inl_of_isPushout {A B C P : SSet.{u}} {i : A ⟶ C} [Mono i] {f : A ⟶ B}
    {a : C ⟶ P} {b : B ⟶ P} (sq : IsPushout i f a b) (hf : IsWeakEquivalence f) :
    IsWeakEquivalence a := by
  refine IsWeakEquivalence.of_comp_left (f := (ρ_ C).hom) (isWeakEquivalence_of_isIso _) ?_
  rw [← rightUnitor_naturality]
  refine IsWeakEquivalence.comp (fun W _ => ?_) (isWeakEquivalence_of_isIso _)
  -- the function complexes into `W` form a pullback along a fibration
  have := fibration_pre_app i W
  obtain ⟨g, h₁, h₂⟩ := (hf.pre_app W).exists_homotopyInverse
  obtain ⟨k, hk, hk'⟩ := (isWeakEquivalence_of_isPullback_of_homotopyInverse g h₁ h₂
    (InfinityCat.isPullback_pre (C := W) sq.flip)).exists_homotopyInverse
  have hp : Function.Bijective (HomotopyClass.postcomp (𝟙_ SSet.{u}) ((pre a).app W)) := by
    refine Function.bijective_iff_has_inverse.2
      ⟨HomotopyClass.postcomp _ k, fun c => ?_, fun c => ?_⟩ <;>
    obtain ⟨g, rfl⟩ := HomotopyClass.mk_surjective c
    · simpa using HomotopyClass.mk_comp_congr_right g hk
    · simpa using HomotopyClass.mk_comp_congr_right g hk'
  refine (Function.Bijective.of_comp_iff' (homotopyClassCurry C (𝟙_ SSet.{u}) W).bijective _).1 ?_
  convert hp.comp (homotopyClassCurry P (𝟙_ SSet.{u}) W).bijective using 1
  funext c
  obtain ⟨φ, rfl⟩ := HomotopyClass.mk_surjective c
  refine congrArg HomotopyClass.mk ?_
  rw [eq_comm, eq_curry_iff, uncurry_natural_left, uncurry_pre, whisker_exchange_assoc,
    ← uncurry_eq, uncurry_curry]

variable {n : ℕ}

/-- Putting a `0` at the place `j` of a multi-index is a functor, with a natural map from the
multi-index that has sections and is an isomorphism where the entry is `0` already. -/
theorem exists_functor_zeroAt (j : Fin n) :
    ∃ (T : (Fin n → SimplexCategory) ⥤ (Fin n → SimplexCategory)) (t : 𝟭 _ ⟶ T),
      ∀ K, T.obj K = (freezeFunctor j K).obj K ∧ IsSplitEpi (t.app K) ∧
        (K j = ⦋0⦌ → IsIso (t.app K)) := by
  let P : Fin n → Σ F : SimplexCategory ⥤ SimplexCategory, 𝟭 SimplexCategory ⟶ F := fun i =>
    if i = j then ⟨(Functor.const _).obj ⦋0⦌, { app := fun x => x.const ⦋0⦌ 0 }⟩ else ⟨𝟭 _, 𝟙 _⟩
  have hP : ∀ (i : Fin n) (x : SimplexCategory),
      (P i).1.obj x = (if i = j then ⦋0⦌ else x) ∧ IsSplitEpi ((P i).2.app x) ∧
        ((i = j → x = ⦋0⦌) → IsIso ((P i).2.app x)) := fun i x => by
    by_cases h : i = j
    · rw [show P i = _ from if_pos h, if_pos h]
      refine ⟨rfl, ⟨⟨⟨⦋0⦌.const x 0, Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _⟩⟩⟩, fun hx => ?_⟩
      obtain rfl := hx h
      exact ⟨𝟙 _, Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _, Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _⟩
    · rw [show P i = _ from if_neg h, if_neg h]
      exact ⟨rfl, inferInstanceAs (IsSplitEpi (𝟙 x)), fun _ => inferInstanceAs (IsIso (𝟙 x))⟩
  refine ⟨Functor.pi fun i => (P i).1, NatTrans.pi fun i => (P i).2,
    fun K => ⟨?_, ?_, fun hK => ?_⟩⟩
  · funext i
    rw [freezeFunctor_obj_apply]
    refine (hP i (K i)).1.trans ?_
    split_ifs <;> first | rfl | omega
  · let s := fun i => (hP i (K i)).2.1.exists_splitEpi.some
    exact ⟨⟨⟨fun i => (s i).section_, funext fun i => (s i).id⟩⟩⟩
  · exact (isIso_pi_iff _).2 fun i => (hP i (K i)).2.2 fun h => h ▸ hK

/-- An n-uple simplicial space that satisfies the discreteness condition at a place `j` has a
levelwise weak homotopy equivalence to one with discrete levels behind a `0` at `j`, and at every
other place at which its own levels behind a `0` are discrete. -/
theorem SatisfiesSC.exists_collapse {X : NUpleSimplicialSpace.{u} n} {j : Fin n}
    (h : SatisfiesSC X j) :
    ∃ (Y : NUpleSimplicialSpace.{u} n) (φ : X ⟶ Y), (∀ K, IsWeakEquivalence (φ.app K)) ∧
      ∀ i, (i = j ∨ ∀ K : Fin n → SimplexCategory, K i = ⦋0⦌ →
        IsIso (toComponentsSSet.app (X.obj (op K)))) →
        ∀ K : Fin n → SimplexCategory, K i = ⦋0⦌ → IsIso (toComponentsSSet.app (Y.obj (op K))) := by
  obtain ⟨T, t, hT⟩ := exists_functor_zeroAt j
  let A : NUpleSimplicialSpace.{u} n := T.op ⋙ X
  let δ : A ⟶ X := Functor.whiskerRight (NatTrans.op t) X
  let c := (NUpleSimplicialSpace.toComponents n).app A
  have sq := fun K => (IsPushout.of_hasPushout δ c).map ((evaluation _ _).obj K)
  have hc : ∀ K, IsWeakEquivalence (c.app K) := fun K => by
    change IsWeakEquivalence (toComponentsSSet.app (X.obj (op (T.obj K.unop))))
    rw [(hT K.unop).1]
    obtain ⟨S, α, hα⟩ := h K.unop
    have := isIso_componentsSSet_map (hα K)
    refine IsWeakEquivalence.of_comp_right
      (isWeakEquivalence_of_isIso (componentsSSet.map (α.app K))) ?_
    exact toComponentsSSet.naturality (α.app K) ▸ (hα K).comp
      (@isWeakEquivalence_of_isIso _ _ _ (isIso_toComponentsSSet_app_discrete S))
  refine ⟨pushout δ c, pushout.inl δ c, fun K => ?_, fun i hi K hK => ?_⟩
  · have := (hT K.unop).2.1
    have : Mono (((evaluation _ _).obj K).map δ) :=
      inferInstanceAs (Mono (X.map (t.app K.unop).op))
    exact isWeakEquivalence_inl_of_isPushout (sq K) (hc K)
  · obtain rfl | hi := hi
    · have := (hT K).2.2 hK
      have : IsIso (((evaluation _ _).obj (op K)).map δ) :=
        inferInstanceAs (IsIso (X.map (t.app K).op))
      have := (sq (op K)).isIso_inr_of_isIso
      exact (NatTrans.isIso_app_iff_of_iso toComponentsSSet
        (asIso (((evaluation _ _).obj (op K)).map (pushout.inr δ c)))).1
          (isIso_toComponentsSSet_app_discrete _)
    · have hK' : T.obj K i = ⦋0⦌ := by
        rw [(hT K).1, freezeFunctor_obj_apply]
        split_ifs
        exacts [hK, rfl, hK]
      have : IsIso (((evaluation _ _).obj (op K)).map c) := hi _ hK'
      have := (sq (op K)).isIso_inl_of_isIso
      exact (NatTrans.isIso_app_iff_of_iso toComponentsSSet
        (asIso (((evaluation _ _).obj (op K)).map (pushout.inl δ c)))).1 (hi K hK)

/-- **Strict models**: an n-uple simplicial space that satisfies the discreteness condition at the
places of a finite set has a levelwise weak homotopy equivalence to one for which, at each of these
places, the diagrams behind a `0` are constant diagrams at sets. -/
theorem exists_strict_of_satisfiesSC {X : NUpleSimplicialSpace.{u} n} {s : Finset (Fin n)}
    (h : ∀ j ∈ s, SatisfiesSC X j) :
    ∃ (Y : NUpleSimplicialSpace.{u} n) (φ : X ⟶ Y), (∀ K, IsWeakEquivalence (φ.app K)) ∧
      ∀ j ∈ s, ∀ k : Fin n → SimplexCategory, ∃ S : Type u,
        Nonempty ((freezeFunctor j k).op ⋙ Y ≅
          NUpleSimplicialSpace.const n (discrete.obj S)) := by
  have key : ∃ (Y : NUpleSimplicialSpace.{u} n) (φ : X ⟶ Y), (∀ K, IsWeakEquivalence (φ.app K)) ∧
      ∀ j ∈ s, ∀ K : Fin n → SimplexCategory, K j = ⦋0⦌ →
        IsIso (toComponentsSSet.app (Y.obj (op K))) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨X, 𝟙 X, fun K => isWeakEquivalence_id _, by simp⟩
    | insert j s _ ih =>
      obtain ⟨Y, φ, hφ, hY⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
      obtain ⟨Z, ψ, hψ, hZ⟩ := SatisfiesSC.exists_collapse
        ((satisfiesSC_iff_of_isWeakEquivalence j φ hφ).1 (h j (Finset.mem_insert_self j s)))
      exact ⟨Z, φ ≫ ψ, fun K => (hφ K).comp (hψ K), fun i hi =>
        hZ i ((Finset.mem_insert.1 hi).imp_right (hY i))⟩
  obtain ⟨Y, φ, hφ, hY⟩ := key
  refine ⟨Y, φ, hφ, fun j hj => (satisfiesSC_iff_iso_of_iso_discrete fun k x => ?_).1
    ((satisfiesSC_iff_of_isWeakEquivalence j φ hφ).1 (h j hj))⟩
  have := hY j hj ((freezeFunctor j k).obj x)
    (by rw [freezeFunctor_obj_apply, if_neg (lt_irrefl j), if_pos rfl])
  exact ⟨_, ⟨asIso (toComponentsSSet.app (Y.obj (op ((freezeFunctor j k).obj x))))⟩⟩

end HigherCat
