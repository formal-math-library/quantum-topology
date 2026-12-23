/-
Pairs of embeddings of shrinkable spaces are modelled by covers.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Conical.EmbeddingCover
import Canon.Other.Proofs.Lemmas.HigherCategory.HomotopyPullback.Invariance

/-!
# Pairs of embeddings of shrinkable spaces are modelled by covers

The pairs of simplices of embeddings of `D` and of `D'` in `M` that send finitely many centres
into one open subset are modelled by covers, as the single simplices are: a parameter is near one
where both finite sets of centres go into one member.  If both spaces shrink around their centres
these pairs are weakly equivalent to the pairs with images in the open subset.

## Main definitions

* `FactorizationHomology.pairIn A A'`: the pairs with entries in the values of two families.

## Main results

* `FactorizationHomology.Conical.isModelledByCovers_pairIn_centresIn`.
* `FactorizationHomology.Conical.models_pairIn_imageIn`: models of pairs of centres give models
  of pairs of images.

See more: Ayala, Francis, Tanaka, *Factorization homology of stratified spaces*, section 2.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Topology TopologicalSpace
open CartesianMonoidalCategory (fst snd lift)

noncomputable section

namespace FactorizationHomology

/-- The pairs whose entries lie in the values of two families at one open subset. -/
abbrev pairIn {M : Type} [TopologicalSpace M] {K K' : SSet.{0}} (A : Opens M → K.Subcomplex)
    (A' : Opens M → K'.Subcomplex) (V : Opens M) : (K ⊗ K').Subcomplex :=
  (A V).preimage (fst K K') ⊓ (A' V).preimage (snd K K')

/-- The pairs of two monotone families form a monotone family. -/
theorem monotone_pairIn {M : Type} [TopologicalSpace M] {K K' : SSet.{0}}
    {A : Opens M → K.Subcomplex} {A' : Opens M → K'.Subcomplex} (hA : Monotone A)
    (hA' : Monotone A') : Monotone (pairIn A A') :=
  fun _ _ h m _ hx => ⟨hA h m hx.1, hA' h m hx.2⟩

/-- The pairs with entries in two weakly equivalent pairs of subcomplexes are weakly
equivalent. -/
theorem isWeakEquivalence_homOfLE_pair {K K' : SSet.{0}} {A B : K.Subcomplex}
    {A' B' : K'.Subcomplex} (hA : A ≤ B) (hA' : A' ≤ B')
    (h : Canon.IsWeakEquivalence (SSet.Subcomplex.homOfLE hA))
    (h' : Canon.IsWeakEquivalence (SSet.Subcomplex.homOfLE hA'))
    (hle : A.preimage (fst K K') ⊓ A'.preimage (snd K K') ≤
      B.preimage (fst K K') ⊓ B'.preimage (snd K K')) :
    Canon.IsWeakEquivalence (SSet.Subcomplex.homOfLE hle) := by
  let P : (K ⊗ K').Subcomplex := A.preimage (fst K K') ⊓ A'.preimage (snd K K')
  let Q : (K ⊗ K').Subcomplex := B.preimage (fst K K') ⊓ B'.preimage (snd K K')
  let p : (P : SSet.{0}) ⟶
      (A : SSet.{0}) ⊗ (A' : SSet.{0}) :=
    { app := fun _ => ↾fun z => (⟨z.1.1, z.2.1⟩, ⟨z.1.2, z.2.2⟩)
      naturality := fun _ _ _ => rfl }
  let q : (B : SSet.{0}) ⊗ (B' : SSet.{0}) ⟶
      (Q : SSet.{0}) :=
    { app := fun _ => ↾fun z => ⟨(z.1.1, z.2.1), z.1.2, z.2.2⟩
      naturality := fun _ _ _ => rfl }
  have : IsIso p := ⟨⟨
    { app := fun _ => ↾fun z => ⟨(z.1.1, z.2.1), z.1.2, z.2.2⟩
      naturality := fun _ _ _ => rfl }, rfl, rfl⟩⟩
  have : IsIso q := ⟨⟨
    { app := fun _ => ↾fun z => (⟨z.1.1, z.2.1⟩, ⟨z.1.2, z.2.2⟩)
      naturality := fun _ _ _ => rfl }, rfl, rfl⟩⟩
  rw [show SSet.Subcomplex.homOfLE hle =
      p ≫ (SSet.Subcomplex.homOfLE hA ⊗ₘ SSet.Subcomplex.homOfLE hA') ≫ q from
    SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl]
  exact (Canon.IsWeakEquivalence.of_isIso p).comp
    ((h.tensorHom h').comp (Canon.IsWeakEquivalence.of_isIso q))

namespace Conical

variable {D D' M : ConicallySmoothStratifiedSpace} {C : Set D.carrier} {C' : Set D'.carrier}

/-- Affine pullbacks of the pairs sending the centres into an open subset. -/
def pairCentresPullback (C : Set D.carrier) (C' : Set D'.carrier) (U : Opens M.carrier) :
    Canon.AffinePullback
      (pairIn (centresIn (M := M) C) (centresIn C') U : SSet.{0}) where
  pull x σ :=
    ⟨(((centresPullback C U).pull x ⟨σ.1.1, σ.2.1⟩).1,
        ((centresPullback C' U).pull x ⟨σ.1.2, σ.2.2⟩).1),
      ((centresPullback C U).pull x ⟨σ.1.1, σ.2.1⟩).2,
      ((centresPullback C' U).pull x ⟨σ.1.2, σ.2.2⟩).2⟩
  pull_face α σ := Subtype.ext (Prod.ext
    (congrArg Subtype.val ((centresPullback C U).pull_face α ⟨σ.1.1, σ.2.1⟩))
    (congrArg Subtype.val ((centresPullback C' U).pull_face α ⟨σ.1.2, σ.2.2⟩)))
  pull_pull y x σ := Subtype.ext (Prod.ext
    (congrArg Subtype.val ((centresPullback C U).pull_pull y x ⟨σ.1.1, σ.2.1⟩))
    (congrArg Subtype.val ((centresPullback C' U).pull_pull y x ⟨σ.1.2, σ.2.2⟩)))

/-- **The pairs sending finitely many centres into one open subset are modelled by covers.** -/
theorem isModelledByCovers_pairIn_centresIn (hC : C.Finite) (hC' : C'.Finite) :
    IsModelledByCovers (pairIn (centresIn (M := M) C) (centresIn C')) := by
  have hmono : Monotone (pairIn (centresIn (M := M) C) (centresIn C')) :=
    monotone_pairIn monotone_centresIn monotone_centresIn
  refine ⟨hmono, fun U 𝒮 hsub hmeet hfin => ⟨fun V hV => hmono (hsub V hV), ?_⟩⟩
  let F : Opens M.carrier → (embeddingSpace D M ⊗ embeddingSpace D' M).Subcomplex :=
    pairIn (centresIn C) (centresIn C')
  let L : (embeddingSpace D M ⊗ embeddingSpace D' M).Subcomplex := ⨆ V : 𝒮, F V.1
  have hL : ∀ V : 𝒮, F V.1 ≤ L := le_iSup fun V : 𝒮 => F V.1
  have hLU : L ≤ F U := iSup_le fun V => hmono (hsub V.1 V.2)
  have h₁ : Canon.IsWeakEquivalence (SSet.mappingSimplex.toUnion (T := CategoryTheory.nerve 𝒮)
      (fun t => F (t.obj 0).1) L fun t => hL (t.obj 0)) := by
    refine SSet.mappingSimplex.isWeakEquivalence_toUnion _ _ _ fun {n} x hx => ?_
    rw [Subfunctor.iSup_obj, mem_iUnion] at hx
    obtain ⟨d, hd⟩ := hx
    exact SSet.isWeakEquivalence_terminal_nerve_part
      (fun a : 𝒮 => x ∈ (F a.1).obj _) (fun a => ⟨a.1 ⊓ d.1, hmeet _ a.2 _ d.2⟩) d hd
      (fun a ha => ⟨⟨fun t ht c hc => ⟨ha.1 t ht c hc, hd.1 t ht c hc⟩,
          fun t ht c hc => ⟨ha.2 t ht c hc, hd.2 t ht c hc⟩⟩,
        Subtype.coe_le_coe.1 inf_le_left, Subtype.coe_le_coe.1 inf_le_right⟩)
      fun a b _ _ hab => Subtype.coe_le_coe.1 (inf_le_inf_right d.1 hab)
  let L' : (F U : SSet.{0}).Subcomplex := L.preimage (F U).ι
  have h₂ : Canon.IsWeakEquivalence L'.ι := by
    refine (pairCentresPullback C C' U).isWeakEquivalence_of_local (fun {m n} x σ hσ => ?_)
      fun n σ => ?_
    · change _ ∈ (L : (embeddingSpace D M ⊗ embeddingSpace D' M).Subcomplex).obj _
      change σ.1 ∈ L.obj _ at hσ
      rw [Subfunctor.iSup_obj, mem_iUnion] at hσ ⊢
      obtain ⟨V, hV⟩ := hσ
      exact ⟨V, fun t ht c hc => hV.1 _ (affineParam_mem (fun j => (x j).2) ht) c hc,
        fun t ht c hc => hV.2 _ (affineParam_mem (fun j => (x j).2) ht) c hc⟩
    · obtain ⟨δ, hδ, hδσ⟩ := lebesgue_number_lemma_of_metric (isCompact_paramSimplex n)
        (c := fun V : 𝒮 => {t | ∀ c ∈ C, σ.1.1.1 (t, c) ∈ V.1} ∩
          {t | ∀ c ∈ C', σ.1.2.1 (t, c) ∈ V.1})
        (fun V => (isOpen_setOf_centres hC σ.1.1 V.1).inter
          (isOpen_setOf_centres hC' σ.1.2 V.1)) fun t ht => by
          obtain ⟨V, hV, hPV⟩ := hfin _
            ((hC.image fun c => σ.1.1.1 (t, c)).union (hC'.image fun c => σ.1.2.1 (t, c)))
            (union_subset (image_subset_iff.2 fun c hc => σ.2.1 t ht c hc)
              (image_subset_iff.2 fun c hc => σ.2.2 t ht c hc))
          exact mem_iUnion.2 ⟨⟨V, hV⟩, fun c hc => hPV (Or.inl (mem_image_of_mem _ hc)),
            fun c hc => hPV (Or.inr (mem_image_of_mem _ hc))⟩
      refine ⟨δ, hδ, fun m x hx => ?_⟩
      let p : Fin (m + 1) → Fin n → ℝ := fun j i => (x j).1 i.succ
      have hp : ∀ j, p j ∈ paramSimplex n := fun j a => by
        rw [barycentric_tail (x j).2.2]
        exact (x j).2.1 a
      obtain ⟨V, hV⟩ := hδσ (p 0) (hp 0)
      have hball : ∀ t ∈ paramSimplex m, affineParam (fun j => (x j).1) t ∈
          Metric.ball (p 0) δ := fun t ht => by
        have e : affineParam (fun j => (x j).1) t = ∑ j, barycentric t j • p j := by
          funext i
          simp [affineParam, p, Finset.sum_apply]
        rw [e]
        refine (convex_ball _ _).sum_mem (fun j _ => ht j) (sum_barycentric t) fun j _ => ?_
        refine Metric.mem_ball.2
          (lt_of_le_of_lt ((dist_pi_le_iff dist_nonneg).2 fun i => ?_) (hx j 0))
        exact dist_le_pi_dist (x j).1 (x 0).1 i.succ
      change _ ∈ (L : (embeddingSpace D M ⊗ embeddingSpace D' M).Subcomplex).obj _
      rw [Subfunctor.iSup_obj, mem_iUnion]
      exact ⟨V, fun t ht c hc => (hV (hball t ht)).1 c hc,
        fun t ht c hc => (hV (hball t ht)).2 c hc⟩
  let e : (L : SSet.{0}) ⟶ (L' : SSet.{0}) :=
    SSet.Subcomplex.lift (SSet.Subcomplex.homOfLE hLU) fun m _ ⟨y, hy⟩ => hy ▸ y.2
  have : IsIso e := ⟨SSet.Subcomplex.lift (L'.ι ≫ (F U).ι) fun m _ ⟨y, hy⟩ => hy ▸ y.2,
    rfl, rfl⟩
  exact (h₁.comp ((Canon.IsWeakEquivalence.of_isIso e).comp h₂) :)

/-- The pairs with images in an open subset are the pairs sending the centres into it, up to weak
equivalence, for two spaces shrinking around the centres. -/
theorem isWeakEquivalence_pairIn {s : ℝ × D.carrier → D.carrier}
    (hs : IsShrinking D C s) {s' : ℝ × D'.carrier → D'.carrier} (hs' : IsShrinking D' C' s')
    [SSet.KanComplex (embeddingSpace D M)] [SSet.KanComplex (embeddingSpace D' M)]
    (U : Opens M.carrier) [SSet.KanComplex (imageIn D U : SSet.{0})]
    [SSet.KanComplex (imageIn D' U : SSet.{0})]
    (h : pairIn (imageIn D) (imageIn D') U ≤ pairIn (centresIn (M := M) C) (centresIn C') U) :
    Canon.IsWeakEquivalence (SSet.Subcomplex.homOfLE h) :=
  isWeakEquivalence_homOfLE_pair (imageIn_le_centresIn U) (imageIn_le_centresIn U)
    (isWeakEquivalence_imageIn_centresIn hs U) (isWeakEquivalence_imageIn_centresIn hs' U) h

/-- A class modelling the pairs sending the centres into an open subset models the pairs with
images in it, if the images form Kan complexes on the class and at that open subset. -/
theorem models_pairIn_imageIn {s : ℝ × D.carrier → D.carrier} (hs : IsShrinking D C s)
    {s' : ℝ × D'.carrier → D'.carrier} (hs' : IsShrinking D' C' s')
    [SSet.KanComplex (embeddingSpace D M)] [SSet.KanComplex (embeddingSpace D' M)]
    {𝒮 : Set (Opens M.carrier)} {U : Opens M.carrier}
    (hKan : ∀ V ∈ 𝒮, SSet.KanComplex (imageIn D V : SSet.{0}))
    (hKan' : ∀ V ∈ 𝒮, SSet.KanComplex (imageIn D' V : SSet.{0}))
    [SSet.KanComplex (imageIn D U : SSet.{0})] [SSet.KanComplex (imageIn D' U : SSet.{0})]
    (h : Models (pairIn (centresIn C) (centresIn C')) 𝒮
      (pairIn (centresIn C) (centresIn C') U)) (hsub : ∀ V ∈ 𝒮, V ≤ U) :
    Models (pairIn (imageIn D) (imageIn D')) 𝒮 (pairIn (imageIn D) (imageIn D') U) := by
  have hI : Monotone (pairIn (imageIn D (M := M)) (imageIn D')) :=
    monotone_pairIn monotone_imageIn monotone_imageIn
  have hC : Monotone (pairIn (centresIn (M := M) C) (centresIn C')) :=
    monotone_pairIn monotone_centresIn monotone_centresIn
  have hle : ∀ V : Opens M.carrier,
      pairIn (imageIn D) (imageIn D') V ≤ pairIn (centresIn (M := M) C) (centresIn C') V :=
    fun V m _ hx => ⟨imageIn_le_centresIn V m hx.1, imageIn_le_centresIn V m hx.2⟩
  refine ⟨fun V hV => hI (hsub V hV), ?_⟩
  obtain ⟨_, h⟩ := h
  exact HomologyTheories.isWeakEquivalence_toUnion_of_map (T := CategoryTheory.nerve 𝒮) (g := 𝟙 _)
    (fun t => hle (t.obj 0).1)
    (fun e => hI (leOfHom (e.map' 0 1)))
    (fun e => hC (leOfHom (e.map' 0 1))) _ _
    (SSet.Subcomplex.homOfLE (hle U)) rfl
    (fun t => by
      have := hKan _ (t.obj 0).2
      have := hKan' _ (t.obj 0).2
      exact isWeakEquivalence_pairIn hs hs' (t.obj 0).1 (hle _))
    (isWeakEquivalence_pairIn hs hs' U (hle U)) h

end Conical

end FactorizationHomology

end
