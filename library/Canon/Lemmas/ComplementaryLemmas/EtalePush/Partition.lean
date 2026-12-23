import Canon.Lemmas.ComplementaryLemmas.EtalePush.Finite
import Canon.Lemmas.ComplementaryLemmas.EtalePush.GeometricFibre
import Canon.Lemmas.ComplementaryLemmas.EtalePush.Trace

/-!
# Étale covers of schemes that are finite over a base

Let `q : Y ⟶ X` be finite. An étale cover of `V ×_X Y` has a section, after an étale base change of
`V`, on each part of a finite partition (`ComplementaryLemmas.exists_partition`).
-/

universe u

open CategoryTheory Limits Opposite

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace ComplementaryLemmas

open AlgebraicGeometry AlgebraicGeometry.Scheme

variable {X Y : Scheme.{u}}

/-- For a map `V ⟶ W` of étale `X`-schemes, `V ×_X Y` is the pull-back of `W ×_X Y`. -/
lemma isPullback_etaleBaseChange_map (q : Y ⟶ X) {V W : X.Etale} (f : V ⟶ W) :
    IsPullback (q.etaleBaseChange.map f).left (pullback.fst V.hom q) (pullback.fst W.hom q)
      f.left :=
  isPullback_fst_fst (MorphismProperty.Over.w f) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

/-- A covering sieve on an affine étale scheme contains a finite cover by affine schemes. -/
lemma exists_finite_affine_cover (U : Y.Etale) [IsAffine U.left] {R : Sieve U}
    (hR : R ∈ Y.smallEtaleTopology U) :
    ∃ (ι : Type u) (_ : Finite ι) (A : ι → Y.Etale) (b : ∀ i, A i ⟶ U),
      (∀ i, IsAffine (A i).left) ∧ (∀ i, R (b i)) ∧ ⋃ i, Set.range (b i).left = .univ := by
  choose Z g hg z hz using (mem_smallEtaleTopology_iff _).1 hR
  choose V hV hzV using fun u ↦ exists_isAffineOpen_mem_and_subset (U := ⊤) (x := z u) trivial
  let A (u : U.left) : Y.Etale := Etale.mk ((V u).ι ≫ (Z u).hom)
  let a (u : U.left) : A u ⟶ Z u := MorphismProperty.Over.homMk (V u).ι
  have hb (u : U.left) : u ∈ Set.range (a u ≫ g u).left := ⟨⟨z u, (hzV u).1⟩, hz u⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _
    (fun u ↦ (a u ≫ g u).left.isOpenMap.isOpen_range) fun u _ ↦ Set.mem_iUnion.2 ⟨u, hb u⟩
  refine ⟨t, inferInstance, fun i ↦ A i, fun i ↦ a i ≫ g i, fun i ↦ hV i,
    fun i ↦ R.downward_closed (hg i) _, Set.eq_univ_of_forall fun u ↦ ?_⟩
  obtain ⟨i, hi, hu⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ u))
  exact Set.mem_iUnion.2 ⟨⟨i, hi⟩, hu⟩

/-- Let `q : Y ⟶ X` be finite, `V` étale over `X` and `R` a covering sieve on `V ×_X Y`. Near every
point of `V` there is an étale `V`-scheme `V'` such that `V' ×_X Y` is a finite disjoint union of
open parts on which the map to `V ×_X Y` lies in `R`. -/
theorem exists_partition (q : Y ⟶ X) [IsFinite q] (V : X.Etale)
    {R : Sieve (q.etaleBaseChange.obj V)} (hR : R ∈ Y.smallEtaleTopology _) (v : V.left) :
    ∃ (V' : X.Etale) (e : V' ⟶ V) (ι : Type u) (_ : Finite ι)
      (W : ι → (q.etaleBaseChange.obj V').left.Opens), v ∈ Set.range e.left ∧ ⨆ i, W i = ⊤ ∧
        Pairwise (Function.onFun Disjoint W) ∧
          ∀ i, R (etaleOpen.ι _ (W i) ≫ q.etaleBaseChange.map e) := by
  obtain ⟨V₀, hV₀, hx, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := v) trivial
  let V₁ : X.Etale := Etale.mk (V₀.ι ≫ V.hom)
  let i : V₁ ⟶ V := MorphismProperty.Over.homMk V₀.ι
  let U : Y.Etale := q.etaleBaseChange.obj V₁
  have : IsAffine V₁.left := hV₀
  let r : U.left ⟶ V₁.left := pullback.fst V₁.hom q
  have : IsFinite r := MorphismProperty.pullback_fst V₁.hom q ‹_›
  have : IsAffine U.left := isAffine_of_isAffineHom r
  obtain ⟨ι, _, A, b, hA, hb, hcov⟩ := exists_finite_affine_cover U
    (Y.smallEtaleTopology.pullback_stable (q.etaleBaseChange.map i) hR)
  let B (i : ι) : Scheme.{u} := (A i).left
  let π : ∐ B ⟶ U.left := Sigma.desc fun i ↦ (b i).left
  have : Etale π := IsZariskiLocalAtSource.sigmaDesc fun i ↦ inferInstance
  have : Surjective π := Surjective.sigmaDesc_of_union_range_eq_univ hcov
  obtain ⟨V', e, he, ⟨x', hx'⟩, hlift⟩ := exists_etale_comp_eq r π ⟨v, hx⟩
  let V₂ : X.Etale := Etale.mk (e ≫ V₁.hom)
  let c : V₂ ⟶ V₁ := MorphismProperty.Over.homMk e
  obtain ⟨m, hm⟩ := hlift (pullback.fst V₂.hom q) (q.etaleBaseChange.map c).left
    (pullback.lift_fst _ _ _).symm
  let W (i : ι) : (q.etaleBaseChange.obj V₂).left.Opens := m ⁻¹ᵁ (Sigma.ι B i).opensRange
  let k (i : ι) : (W i).toScheme ⟶ B i := IsOpenImmersion.lift (Sigma.ι B i) ((W i).ι ≫ m) (by
    rintro _ ⟨x, rfl⟩
    exact x.2)
  have hk (i : ι) : k i ≫ (b i).left = (W i).ι ≫ (q.etaleBaseChange.map c).left :=
    ((congrArg (k i ≫ ·) (Sigma.ι_desc (fun i ↦ (b i).left) i)).symm.trans
      (Category.assoc _ _ _).symm).trans ((congrArg (· ≫ π) (IsOpenImmersion.lift_fac _ _ _)).trans
        ((Category.assoc _ _ _).trans (congrArg ((W i).ι ≫ ·) hm)))
  let k' (i : ι) : etaleOpen _ (W i) ⟶ A i := MorphismProperty.Over.homMk (k i)
    ((congrArg (k i ≫ ·) (MorphismProperty.Over.w (b i))).symm.trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ U.hom) (hk i)).trans
        ((Category.assoc _ _ _).trans (congrArg ((W i).ι ≫ ·)
          (MorphismProperty.Over.w (q.etaleBaseChange.map c)))))))
  have hk' (i : ι) : k' i ≫ b i = etaleOpen.ι _ (W i) ≫ q.etaleBaseChange.map c :=
    MorphismProperty.Over.Hom.ext (hk i)
  refine ⟨V₂, c ≫ i, ι, inferInstance, W, ⟨x', congrArg V₀.ι hx'⟩, ?_, fun i j hij ↦ ?_,
    fun j ↦ ?_⟩
  · refine top_unique fun x _ ↦ ?_
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 ((sigmaOpenCover B).iUnion_range.ge (Set.mem_univ (m x)))
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨j, hj⟩
  · refine disjoint_iff.2 (bot_unique fun x hx ↦ ?_)
    exact (disjoint_iff.1 (disjoint_opensRange_sigmaι B i j hij)).le hx
  · rw [Functor.map_comp, ← Category.assoc, ← hk']
    exact R.downward_closed (hb j) (k' j)

end ComplementaryLemmas
