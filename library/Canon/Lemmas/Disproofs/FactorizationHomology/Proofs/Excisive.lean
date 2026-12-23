import Canon.FactorizationHomology.Excision
import Canon.InfinityCat.Models.TypeProductsMonoidal
import Canon.Lemmas.FactorizationHomology.DiscLikeUnion
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.NerveColimit
import Canon.Lemmas.InfinityCat.NervePrism
import Canon.Lemmas.Disproofs.FactorizationHomology.Proofs.Monoidal
import Canon.Lemmas.Disproofs.FactorizationHomology.Proofs.Slide

/-!
# The functor of an invariant at infinity is excisive

For a collar-gluing of a manifold, a set-valued invariant at infinity does not see the removal of
the middle level, and by isotopy invariance every other disc-like subset of the interval is covered
by one that misses the middle point.  So the value on the manifold is the colimit of the values on
the preimages of the disc-like sets.

## Main results

* `Disproofs.nonempty_isColimit_of_bijective`: a criterion for a cocone of types.
* `Disproofs.InfinityTheory.surjective_mfldFunctor_map`: an embedding acts surjectively when
  its target is isotopic, in itself, to a part of its range.
* `Disproofs.InfinityTheory.nonempty_isColimit_preimageCocone`: the colimit.
* `Disproofs.InfinityTheory.isExcisive_toNerve`: the functor is excisive.
-/

open Set Topology FactorizationHomology CategoryTheory InfinityCat SSet Simplicial Opposite
open unitInterval

namespace Disproofs

/-- A cocone of types is a colimit as soon as one of its legs is a bijection and every object of
the diagram maps to one that is covered by an object over this leg. -/
theorem nonempty_isColimit_of_bijective {J : Type*} [Category J] {F : J ⥤ Type}
    (c : Limits.Cocone F) (u : J) (hu : Function.Bijective (c.ι.app u))
    (h : ∀ X : J, ∃ (Y V : J) (_ : X ⟶ Y) (b : V ⟶ Y) (_ : V ⟶ u), Function.Surjective (F.map b)) :
    Nonempty (Limits.IsColimit c) := by
  let e := Equiv.ofBijective _ hu
  have key : ∀ (X : J) (z : F.obj X), ∃ w : F.obj u,
      ∀ s : Limits.Cocone F, s.ι.app X z = s.ι.app u w := by
    intro X z
    obtain ⟨Y, V, a, b, d, hb⟩ := h X
    obtain ⟨v, hv⟩ := hb (F.map a z)
    refine ⟨F.map d v, fun s => ?_⟩
    rw [← ConcreteCategory.congr_hom (s.w a) z, ConcreteCategory.comp_apply, ← hv,
      ← ConcreteCategory.comp_apply, s.w b, ← ConcreteCategory.comp_apply, s.w d]
  refine ⟨⟨fun s => ↾fun p => s.ι.app u (e.symm p), fun s X => ?_, fun s m hm => ?_⟩⟩
  · ext z
    obtain ⟨w, hw⟩ := key X z
    change s.ι.app u (e.symm (c.ι.app X z)) = s.ι.app X z
    rw [hw c, hw s]
    exact congrArg _ (e.symm_apply_apply w)
  · ext p
    obtain ⟨q, rfl⟩ := hu.surjective p
    change m (c.ι.app u q) = s.ι.app u (e.symm (e q))
    rw [e.symm_apply_apply, ← hm u]
    rfl

/-- A disc-like set lies in `[-1, 1]` and is not all of this interval. -/
theorem subset_Icc_and_exists_notMem {U : Set ℝ} (hU : IsExcisive.IsDiscLike U) :
    U ⊆ Icc (-1 : ℝ) 1 ∧ ∃ t ∈ Icc (-1 : ℝ) 1, t ∉ U := by
  have hU' := HomologyTheories.isDiscLike_iff.1 hU
  refine ⟨hU'.subset, ?_⟩
  by_contra! h
  obtain rfl : U = Icc (-1 : ℝ) 1 := Subset.antisymm hU'.subset h
  rcases IntervalOp.isBasic_Icc_iff.1 (hU'.isBasic_of_isPreconnected ⟨0, by norm_num, by norm_num⟩
    isPreconnected_Icc) with ⟨a, -, ha, he⟩ | ⟨a, b, ha, -, -, he⟩ | ⟨b, hb, -, he⟩
  · have : (1 : ℝ) ∈ Ico (-1 : ℝ) a := he ▸ ⟨by norm_num, le_rfl⟩
    exact not_lt.2 ha this.2
  · have : (-1 : ℝ) ∈ Ioo a b := he ▸ ⟨le_rfl, by norm_num⟩
    exact not_lt.2 ha this.1
  · have : (-1 : ℝ) ∈ Ioc b 1 := he ▸ ⟨le_rfl, by norm_num⟩
    exact not_lt.2 hb this.1

/-- The interval `[-1, 1]` without a closed subinterval is disc-like. -/
theorem isDiscLike_Ico_union_Ioc {a b : ℝ} (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IsExcisive.IsDiscLike (Ico (-1 : ℝ) a ∪ Ioc b 1) := by
  have hempty : IsExcisive.IsDiscLike ∅ :=
    HomologyTheories.isDiscLike_iff.2 (IntervalOp.isDiscLike_empty _)
  have h₁ : IsExcisive.IsDiscLike (Ico (-1 : ℝ) a) := by
    rcases ha.eq_or_lt with rfl | h
    · rwa [Ico_self]
    · exact IsExcisive.isDiscLike_Ico_of_lt h (hab.trans hb)
  have h₂ : IsExcisive.IsDiscLike (Ioc b (1 : ℝ)) := by
    rcases hb.eq_or_lt with rfl | h
    · rwa [Ioc_self]
    · exact IsExcisive.isDiscLike_Ioc_of_lt (ha.trans hab) h
  exact h₁.union_of_disjoint h₂
    (disjoint_left.2 fun x hx hx' => absurd (hx.2.trans_le hab) (not_lt.2 hx'.1.le))

namespace InfinityTheory

variable {n : ℕ} (T : InfinityTheory n)

attribute [local instance] InfinityTheory.zero

/-- Embeddings that are joined by a path of embeddings act in the same way. -/
theorem mfldFunctor_map_eq_of_joined {M N : Mfld.{0} n} {φ ψ : Emb M N} (h : Joined φ ψ) :
    T.mfldFunctor.map (X := M) (Y := N) φ = T.mfldFunctor.map (X := M) (Y := N) ψ := by
  have h' := (MfldOp.Fam.joined_single_map_iff φ ψ).2 h
  refine TypeProd.single.map_injective ((T.familyFunctor_map_single φ).symm.trans
    (Eq.trans ?_ (T.familyFunctor_map_single ψ)))
  exact congrArg (fun m => (TypeProd.ofTotal Option.some m :
    (⟨1, fun _ => T.obj M⟩ : TypeProd) ⟶ ⟨1, fun _ => T.obj N⟩)) (T.familyMap_eq_of_joined h')

/-- An embedding acts surjectively when its target is isotopic, in itself, to a part of its
range. -/
theorem surjective_mfldFunctor_map {M N : Mfld.{0} n} (φ : M ⟶ N) (H : C(N × I, N))
    (hinj : ∀ s, Function.Injective fun x => H (x, s)) (h₀ : ∀ x, H (x, 0) = x)
    (h₁ : ∀ x, H (x, 1) ∈ range φ.1) : Function.Surjective (T.mfldFunctor.map φ) := by
  let F : I → Emb N N := fun s => ⟨⟨fun x => H (x, s), by fun_prop⟩,
    (HomologyTheories.isOpenEmbedding_of_injective N.2 N.2 (by fun_prop) (hinj s)).isEmbedding⟩
  have hF : Continuous F := continuous_induced_rng.2
    (ContinuousMap.continuous_of_continuous_uncurry _ (H.continuous.comp continuous_swap))
  choose g hg using h₁
  have hgc : Continuous g := by
    refine φ.2.isInducing.continuous_iff.2 ?_
    exact (H.continuous.comp (by fun_prop : Continuous fun x : N => (x, (1 : I)))).congr
      fun x => (hg x).symm
  have hgi : Function.Injective g := fun x x' h => hinj 1 <| by
    change H (x, 1) = H (x', 1)
    rw [← hg, ← hg, h]
  let ψ : N ⟶ M := ⟨⟨g, hgc⟩,
    (HomologyTheories.isOpenEmbedding_of_injective N.2 M.2 hgc hgi).isEmbedding⟩
  have e₀ : F 0 = 𝟙 N := Subtype.ext (ContinuousMap.ext h₀)
  have e₁ : F 1 = ψ ≫ φ := Subtype.ext (ContinuousMap.ext fun x => (hg x).symm)
  have h : T.mfldFunctor.map (𝟙 N) = T.mfldFunctor.map (ψ ≫ φ) := by
    rw [← e₀, ← e₁]
    exact T.mfldFunctor_map_eq_of_joined ⟨⟨⟨F, hF⟩, rfl, rfl⟩⟩
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_comp] at h
  intro x
  exact ⟨T.mfldFunctor.map ψ x, (ConcreteCategory.congr_hom h x).symm⟩

section Gluing

variable {M : Mfld.{0} n} {f : C(M, ℝ)} (hf : IsCollarGluing n f)
  (h₁ : IsFinitaryManifold n (f ⁻¹' Ico (-1 : ℝ) 1))
  (h₂ : IsFinitaryManifold n (f ⁻¹' Ioc (-1 : ℝ) 1))
  (h₀ : IsFinitaryManifold n ((f ⁻¹' {(0 : ℝ)}) × ℝ))

include hf h₁ h₂ h₀

/-- The inclusion of the preimage of the complement of the middle point acts bijectively. -/
theorem bijective_collapse_preimage {S : Set M} (hS : S = {x | f x ≠ 0})
    (hc : Continuous (collapse (Subtype.val : S → M))) :
    Function.Bijective (T.pull ⟨collapse (Subtype.val : S → M), hc⟩ (collapse_infty _)) := by
  subst hS
  exact T.bijective_collar M f hf h₁ h₂ h₀ ⟨collapse Subtype.val, hc⟩ (collapse_infty _)
    fun _ => rfl

/-- The value at a manifold with a collar-gluing is the colimit of the values at the preimages of
the disc-like sets. -/
theorem nonempty_isColimit_preimageCocone :
    Nonempty (Limits.IsColimit (T.mfldFunctor.mapCocone (IsExcisive.preimageCocone n f))) := by
  have : T2Space M := M.2.1
  have hI : ∀ x, f x ∈ Icc (-1 : ℝ) 1 := hf.2.1
  let obj : ∀ U : Set ℝ, IsExcisive.IsDiscLike U → IsExcisive.DiscLikeIndex n f := fun U hU =>
    ⟨⟨U, hU, HomologyTheories.isFinitaryManifold_preimage_discLike hf h₁ h₂ h₀ hU⟩⟩
  let u : IsExcisive.DiscLikeIndex n f := obj (Ico (-1) 0 ∪ Ioc 0 1)
    (isDiscLike_Ico_union_Ioc (by norm_num) le_rfl (by norm_num))
  refine nonempty_isColimit_of_bijective _ u (T.bijective_collapse_preimage hf h₁ h₂ h₀ ?_ _)
    fun X => ?_
  · ext x
    exact ⟨fun h => h.elim (fun h => h.2.ne) fun h => h.1.ne', fun h =>
      (lt_or_gt_of_ne h).imp (fun h => ⟨(hI x).1, h⟩) fun h => ⟨h, (hI x).2⟩⟩
  · obtain ⟨hX, t, ht, htX⟩ := subset_Icc_and_exists_notMem X.down.2.1
    let Y : IsExcisive.DiscLikeIndex n f := obj (Ico (-1) t ∪ Ioc t 1)
      (isDiscLike_Ico_union_Ioc ht.1 le_rfl ht.2)
    have htX' : ∀ x ∈ X.down.1, x ≠ t := fun x hx h => htX (h ▸ hx)
    let a : X ⟶ Y := ⟨⟨fun x hx => (lt_or_gt_of_ne (htX' x hx)).imp
      (fun h => ⟨(hX hx).1, h⟩) fun h => ⟨h, (hX hx).2⟩⟩⟩
    have hne : ∀ x ∈ f ⁻¹' Y.down.1, f x ≠ t := fun x hx =>
      hx.elim (fun h => h.2.ne) fun h => h.1.ne'
    rcases le_total 0 t with h | h
    · let V : IsExcisive.DiscLikeIndex n f := obj (Ico (-1) 0 ∪ Ioc t 1)
        (isDiscLike_Ico_union_Ioc (by norm_num) h ht.2)
      let b : V ⟶ Y := ⟨⟨union_subset_union_left _ (Ico_subset_Ico_right h)⟩⟩
      let d : V ⟶ u := ⟨⟨union_subset_union_right _ (Ioc_subset_Ioc_left h)⟩⟩
      obtain ⟨H, hinj, hH₀, hH₁⟩ := exists_isotopy_of_isCollarGluing hf (by norm_num) h ht.2 hne
        fun x hx => Or.inl ⟨(hI x).1, hx⟩
      exact ⟨Y, V, a, b, d, T.surjective_mfldFunctor_map _ H hinj hH₀ fun x =>
        ⟨⟨H (x, 1), (hH₁ x).imp (fun h => ⟨(hI _).1, h⟩) fun h => ⟨h, (hI _).2⟩⟩, rfl⟩⟩
    · let V : IsExcisive.DiscLikeIndex n f := obj (Ico (-1) t ∪ Ioc 0 1)
        (isDiscLike_Ico_union_Ioc ht.1 h (by norm_num))
      let b : V ⟶ Y := ⟨⟨union_subset_union_right _ (Ioc_subset_Ioc_left h)⟩⟩
      let d : V ⟶ u := ⟨⟨union_subset_union_left _ (Ico_subset_Ico_right h)⟩⟩
      obtain ⟨H, hinj, hH₀, hH₁⟩ := exists_isotopy_of_isCollarGluing hf.neg (a := 0) (t := -t)
        (N := f ⁻¹' Y.down.1) (by norm_num) (by linarith) (by linarith [ht.1])
        (fun x hx h => hne x hx (neg_injective h))
        fun x hx => Or.inr ⟨neg_lt_neg_iff.1 hx, (hI x).2⟩
      exact ⟨Y, V, a, b, d, T.surjective_mfldFunctor_map _ H hinj hH₀ fun x =>
        ⟨⟨H (x, 1), (hH₁ x).symm.imp (fun h => ⟨(hI _).1, neg_lt_neg_iff.1 h⟩)
          fun h => ⟨neg_neg_iff_pos.1 h, (hI _).2⟩⟩, rfl⟩⟩

end Gluing

/-- The map of an invariant at infinity sends a cocone of manifolds and embeddings to the nerve of
the cocone of the values, viewed in the underlying ∞-category of the families of types. -/
theorem nerveCocone_comp_toNerve {J : Type 1} [Category.{0} J] {G : J ⥤ Mfld.{0} n}
    (c : Limits.Cocone G) : nerveCocone c ≫ MfldOp.ofNerve n ≫ T.toNerve =
      (nerveCocone (T.mfldFunctor.mapCocone c) ≫ TypeProd.underlyingIso.hom) ≫
        (underlying TypeProd.proj).ι := by
  rw [T.ofNerve_comp_toNerve, Category.assoc, TypeProd.underlyingIso_hom_ι,
    nerveCocone_comp_nerveMap, nerveCocone_comp_nerveMap]
  rfl

/-- The map of an invariant at infinity satisfies ⊗-excision. -/
theorem isExcisive_toNerve : IsExcisive n TypeProd.proj T.toNerve :=
  ⟨T.isSymMonFunctor_toNerve, fun _ _ hf h₁ h₂ h₀ => ⟨_, _, (T.nerveCocone_comp_toNerve _).symm,
    ((isColimitCocone_nerveCocone_iff _).2
      (T.nonempty_isColimit_preimageCocone hf h₁ h₂ h₀)).comp_iso TypeProd.underlyingIso⟩⟩

end InfinityTheory

end Disproofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
