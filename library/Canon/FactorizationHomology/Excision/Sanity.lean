/-
Tests for ⊗-excision: the disc-like open subsets of the interval, the diagram of preimages
(under the hypotheses of excision every disc-like set has a finitary preimage, so that the
diagram is indexed by all of them), examples and non-examples, the formula for invariants with
values in truth values, connected components, an excisive functor with values in sets under
disjoint union, the maps with values in the symmetric monoidal groupoid of an abelian
group, a target whose tensor product is not a coproduct, and, in the section `Products`, the
excisive functor `M ↦ (π₀ M →₀ A)` of a commutative monoid `A`, with values in sets with the
cartesian product as tensor product (there ⊗-excision sends disjoint unions to products and
the empty manifold to a point; the value on a glued manifold is the relative tensor product of
the values on the two pieces over the value on the collar, and not their pushout,
`isFinsuppRelTensor_components_preimageCocone` and the test after it), and the failure for it
of excision over the connected disc-like sets alone, which is a pushout.
-/
import Canon.FactorizationHomology.CollarGluing.Sanity
import Canon.FactorizationHomology.Excision
import Canon.FactorizationHomology.FramedExcision
import Canon.FactorizationHomology.Manifold.Sanity
import Canon.FactorizationHomology.Models.ComponentsConnected
import Canon.FactorizationHomology.Models.ComponentsFinsupp
import Canon.FactorizationHomology.Models.ComponentsMonoidal
import Canon.FactorizationHomology.Models.ComponentsProduct
import Canon.FactorizationHomology.Models.EmptyUnit
import Canon.FactorizationHomology.Models.FinsuppTensor
import Canon.FactorizationHomology.Models.Invariant
import Canon.FactorizationHomology.Models.SumTensor
import Canon.InfinityCat.Models.DeloopFamiliesMonoidal
import Canon.InfinityCat.Models.TensorObject
import Canon.Lemmas.InfinityCat.TypeFamiliesMonoidal
import Canon.InfinityCat.Models.TypeProductsCoCartesian
import Canon.Lemmas.ComplementaryLemmas.FramingTheory.NoStructure
import Canon.Lemmas.FactorizationHomology.Clopen
import Canon.Lemmas.FactorizationHomology.ComponentsGluing
import Canon.Lemmas.FactorizationHomology.ComponentsPushout
import Canon.Lemmas.FactorizationHomology.FinsuppPushout
import Canon.Lemmas.FactorizationHomology.MfldOperad
import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.ColimitUnique
import Canon.Lemmas.InfinityCat.NerveGroupoid
import Canon.Lemmas.InfinityCat.SymmetricMonoidal
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

namespace FactorizationHomology

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat

namespace IsExcisive

/-- A basic subinterval lies in `[-1, 1]`. -/
theorem IsCollarInterval.subset_Icc {J : Set ℝ} (h : IsCollarInterval J) :
    J ⊆ Set.Icc (-1 : ℝ) 1 := by
  rcases h with ⟨a, h1, h2, rfl⟩ | ⟨a, b, h1, h2, h3, rfl⟩ | ⟨b, h1, h2, rfl⟩
  · exact fun x hx => ⟨hx.1, hx.2.le.trans h2⟩
  · exact fun x hx => ⟨h1.trans hx.1.le, hx.2.le.trans h3⟩
  · exact fun x hx => ⟨h1.trans hx.1.le, hx.2⟩

/-- A basic subinterval is not empty. -/
theorem IsCollarInterval.nonempty {J : Set ℝ} (h : IsCollarInterval J) : J.Nonempty := by
  rcases h with ⟨a, h1, h2, rfl⟩ | ⟨a, b, h1, h2, h3, rfl⟩ | ⟨b, h1, h2, rfl⟩
  · exact ⟨-1, le_rfl, h1⟩
  · exact Set.nonempty_Ioo.2 h2
  · exact ⟨1, h2, le_rfl⟩

/-- A basic subinterval is open in `[-1, 1]`: it is the trace of an open set of the line. -/
theorem IsCollarInterval.exists_isOpen {J : Set ℝ} (h : IsCollarInterval J) :
    ∃ W : Set ℝ, IsOpen W ∧ J = W ∩ Set.Icc (-1 : ℝ) 1 := by
  rcases h with ⟨a, h1, h2, rfl⟩ | ⟨a, b, h1, h2, h3, rfl⟩ | ⟨b, h1, h2, rfl⟩
  · refine ⟨Set.Iio a, isOpen_Iio, ?_⟩
    ext x
    simp only [Set.mem_Ico, Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc]
    exact ⟨fun hx => ⟨hx.2, hx.1, hx.2.le.trans h2⟩, fun hx => ⟨hx.2.1, hx.1⟩⟩
  · refine ⟨Set.Ioo a b, isOpen_Ioo, ?_⟩
    ext x
    simp only [Set.mem_Ioo, Set.mem_inter_iff, Set.mem_Icc]
    exact ⟨fun hx => ⟨hx, h1.trans hx.1.le, hx.2.le.trans h3⟩, fun hx => hx.1⟩
  · refine ⟨Set.Ioi b, isOpen_Ioi, ?_⟩
    ext x
    simp only [Set.mem_Ioc, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc]
    exact ⟨fun hx => ⟨hx.1, h1.trans hx.1.le, hx.2⟩, fun hx => ⟨hx.1, hx.2.2⟩⟩

/-- A basic subinterval is an interval: it is order connected. -/
theorem IsCollarInterval.ordConnected {J : Set ℝ} (h : IsCollarInterval J) : J.OrdConnected := by
  rcases h with ⟨a, h1, h2, rfl⟩ | ⟨a, b, h1, h2, h3, rfl⟩ | ⟨b, h1, h2, rfl⟩
  · exact Set.ordConnected_Ico
  · exact Set.ordConnected_Ioo
  · exact Set.ordConnected_Ioc

/-- The whole interval `[-1, 1]` is not a basic subinterval. -/
theorem not_isCollarInterval_Icc : ¬ IsCollarInterval (Set.Icc (-1 : ℝ) 1) := by
  rintro (⟨a, h1, h2, h⟩ | ⟨a, b, h1, h2, h3, h⟩ | ⟨b, h1, h2, h⟩)
  · have : (1 : ℝ) ∈ Set.Ico (-1 : ℝ) a := h ▸ ⟨by norm_num, le_rfl⟩
    exact absurd this.2 (not_lt.2 h2)
  · have : (-1 : ℝ) ∈ Set.Ioo a b := h ▸ ⟨le_rfl, by norm_num⟩
    exact absurd this.1 (not_lt.2 h1)
  · have : (-1 : ℝ) ∈ Set.Ioc b 1 := h ▸ ⟨le_rfl, by norm_num⟩
    exact absurd this.1 (not_lt.2 h1)

/-- The empty set is disc-like: the empty union. -/
theorem isDiscLike_empty : IsDiscLike (∅ : Set ℝ) :=
  ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩

/-- A basic subinterval is disc-like. -/
theorem IsCollarInterval.isDiscLike {J : Set ℝ} (h : IsCollarInterval J) : IsDiscLike J :=
  ⟨1, fun _ => J, fun _ => h, fun i j hij => (hij (Subsingleton.elim i j)).elim,
    (Set.iUnion_const J).symm⟩

/-- The two pieces of the interval: `[-1, 1)` and `(-1, 1]` are disc-like. -/
theorem isDiscLike_Ico : IsDiscLike (Set.Ico (-1 : ℝ) 1) :=
  IsCollarInterval.isDiscLike (Or.inl ⟨1, by norm_num, le_rfl, rfl⟩)

theorem isDiscLike_Ioc : IsDiscLike (Set.Ioc (-1 : ℝ) 1) :=
  IsCollarInterval.isDiscLike (Or.inr (Or.inr ⟨-1, le_rfl, by norm_num, rfl⟩))

/-- Their overlap, the open interval `(-1, 1)`, is disc-like. -/
theorem isDiscLike_Ioo : IsDiscLike (Set.Ioo (-1 : ℝ) 1) :=
  IsCollarInterval.isDiscLike (Or.inr (Or.inl ⟨-1, 1, le_rfl, by norm_num, le_rfl, rfl⟩))

/-- A collar of the left end point is disc-like. -/
theorem isDiscLike_Ico_zero : IsDiscLike (Set.Ico (-1 : ℝ) 0) :=
  IsCollarInterval.isDiscLike (Or.inl ⟨0, by norm_num, by norm_num, rfl⟩)

/-- Two disjoint basic subintervals form a disc-like set. -/
theorem isDiscLike_union {J J' : Set ℝ} (h : IsCollarInterval J) (h' : IsCollarInterval J')
    (hd : Disjoint J J') : IsDiscLike (J ∪ J') := by
  refine ⟨2, ![J, J'], fun i => ?_, fun i j hij => ?_, ?_⟩
  · fin_cases i
    · exact h
    · exact h'
  · fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hd
    · exact hd.symm
    · exact (hij rfl).elim
  · ext x
    simp only [Set.mem_union, Set.mem_iUnion, Fin.exists_fin_two]
    rfl

/-- The interval with its midpoint removed is disc-like: collars of the two end points whose
closures touch. -/
theorem isDiscLike_Ico_union_Ioc : IsDiscLike (Set.Ico (-1 : ℝ) 0 ∪ Set.Ioc 0 1) :=
  isDiscLike_union (Or.inl ⟨0, by norm_num, by norm_num, rfl⟩)
    (Or.inr (Or.inr ⟨0, by norm_num, by norm_num, rfl⟩))
    (Set.disjoint_left.2 fun x hx hx' => absurd hx.2 (not_lt.2 hx'.1.le))

/-- A disc-like set stays disc-like when a basic subinterval disjoint from it is added. -/
theorem IsDiscLike.union {U J : Set ℝ} (hU : IsDiscLike U) (hJ : IsCollarInterval J)
    (hd : Disjoint U J) : IsDiscLike (U ∪ J) := by
  obtain ⟨k, I, hI, hdis, rfl⟩ := hU
  have hdJ : ∀ i, Disjoint (I i) J := fun i => hd.mono_left (Set.subset_iUnion I i)
  refine ⟨k + 1, Fin.snoc (α := fun _ => Set ℝ) I J, fun i => ?_, fun i j hij => ?_, ?_⟩
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [Fin.snoc_last]
      exact hJ
    · rw [Fin.snoc_castSucc]
      exact hI i
  · change Disjoint (Fin.snoc (α := fun _ => Set ℝ) I J i) (Fin.snoc (α := fun _ => Set ℝ) I J j)
    revert hij
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
    · exact fun h => (h rfl).elim
    · intro _
      rw [Fin.snoc_last, Fin.snoc_castSucc]
      exact (hdJ j).symm
    · intro _
      rw [Fin.snoc_last, Fin.snoc_castSucc]
      exact hdJ i
    · intro h
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact hdis fun hij => h (congrArg Fin.castSucc hij)
  · ext x
    simp only [Set.mem_union, Set.mem_iUnion, Fin.exists_fin_succ', Fin.snoc_castSucc,
      Fin.snoc_last]

/-- A disc-like set with three members, one basic subinterval of each kind. -/
theorem isDiscLike_three :
    IsDiscLike (Set.Ico (-1 : ℝ) (-1 / 2) ∪ Set.Ioc (1 / 2) 1 ∪ Set.Ioo (-1 / 4) (1 / 4)) := by
  refine (isDiscLike_union (Or.inl ⟨-1 / 2, by norm_num, by norm_num, rfl⟩)
    (Or.inr (Or.inr ⟨1 / 2, by norm_num, by norm_num, rfl⟩))
    (Set.disjoint_left.2 fun x hx hx' => by linarith [hx.2, hx'.1])).union
    (Or.inr (Or.inl ⟨-1 / 4, 1 / 4, by norm_num, by norm_num, by norm_num, rfl⟩))
    (Set.disjoint_left.2 fun x hx hx' => ?_)
  rcases hx with hx | hx
  · linarith [hx.2, hx'.1]
  · linarith [hx.1, hx'.2]

/-- A disc-like set lies in `[-1, 1]`. -/
theorem IsDiscLike.subset_Icc {U : Set ℝ} (h : IsDiscLike U) : U ⊆ Set.Icc (-1 : ℝ) 1 := by
  obtain ⟨k, I, hI, -, rfl⟩ := h
  exact Set.iUnion_subset fun i => (hI i).subset_Icc

/-- A disc-like set is open in `[-1, 1]`. -/
theorem IsDiscLike.exists_isOpen {U : Set ℝ} (h : IsDiscLike U) :
    ∃ W : Set ℝ, IsOpen W ∧ U = W ∩ Set.Icc (-1 : ℝ) 1 := by
  obtain ⟨k, I, hI, -, rfl⟩ := h
  choose W hW hIW using fun i => (hI i).exists_isOpen
  refine ⟨⋃ i, W i, isOpen_iUnion hW, ?_⟩
  rw [Set.iUnion_inter]
  exact Set.iUnion_congr hIW

/-- The whole interval `[-1, 1]` is not disc-like: it is connected, and is not one of the
basic subintervals. -/
theorem not_isDiscLike_Icc : ¬ IsDiscLike (Set.Icc (-1 : ℝ) 1) := by
  rintro ⟨k, I, hI, hd, hU⟩
  have hm1 : (-1 : ℝ) ∈ ⋃ i, I i := hU ▸ ⟨le_rfl, by norm_num⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hm1
  -- the member containing `-1` is clopen in the union, hence everything
  have hsub : Set.Icc (-1 : ℝ) 1 ⊆ I i := by
    obtain ⟨W, hW, hIW⟩ := (hI i).exists_isOpen
    choose W' hW' hIW' using fun j => (hI j).exists_isOpen
    have hpre : _root_.IsPreconnected (Set.Icc (-1 : ℝ) 1) := isPreconnected_Icc
    by_contra hns
    obtain ⟨y, hy, hyi⟩ := Set.not_subset.1 hns
    have hy' : y ∈ ⋃ j, I j := hU ▸ hy
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hy'
    have hji : j ≠ i := fun hji => hyi (hji ▸ hj)
    obtain ⟨z, hz, hzW, hzW'⟩ := hpre W (⋃ j ∈ {j | j ≠ i}, W' j) hW
      (isOpen_biUnion fun j _ => hW' j)
      (by
        intro x hx
        have hx' : x ∈ ⋃ j, I j := hU ▸ hx
        obtain ⟨l, hl⟩ := Set.mem_iUnion.1 hx'
        by_cases hli : l = i
        · subst hli
          exact Or.inl ((hIW ▸ hl : x ∈ W ∩ Set.Icc (-1 : ℝ) 1).1)
        · exact Or.inr (Set.mem_biUnion hli
            ((hIW' l ▸ hl : x ∈ W' l ∩ Set.Icc (-1 : ℝ) 1).1)))
      ⟨-1, ⟨le_rfl, by norm_num⟩,
        (hIW ▸ hi : (-1 : ℝ) ∈ W ∩ Set.Icc (-1 : ℝ) 1).1⟩
      ⟨y, hy, Set.mem_biUnion hji ((hIW' j ▸ hj : y ∈ W' j ∩ Set.Icc (-1 : ℝ) 1).1)⟩
    obtain ⟨l, hl, hzl⟩ := Set.mem_iUnion₂.1 hzW'
    have h1 : z ∈ I i := by rw [hIW]; exact ⟨hzW, hz⟩
    have h2 : z ∈ I l := by rw [hIW' l]; exact ⟨hzl, hz⟩
    exact Set.disjoint_left.1 (hd hl) h2 h1
  have : I i = Set.Icc (-1 : ℝ) 1 := Set.Subset.antisymm (hI i).subset_Icc hsub
  exact not_isCollarInterval_Icc (this ▸ hI i)

section Pieces

open Set

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {f : C(M, ℝ)}

/-- Under the hypotheses of excision on a collar-gluing (the two pieces and the product of the
level set with the line are finitary manifolds), the preimage of every basic open subinterval
of `[-1, 1]` is a finitary manifold: it is homeomorphic to one of the two pieces or to the
collar. -/
theorem _root_.FactorizationHomology.IsCollarGluing.isFinitaryManifold_preimage_of_isCollarInterval
    (hf : IsCollarGluing n f) (h1 : IsFinitaryManifold n (f ⁻¹' Ico (-1 : ℝ) 1))
    (h2 : IsFinitaryManifold n (f ⁻¹' Ioc (-1 : ℝ) 1))
    (h0 : IsFinitaryManifold n ((f ⁻¹' {(0 : ℝ)}) × ℝ)) {I : Set ℝ}
    (hI : IsExcisive.IsCollarInterval I) : IsFinitaryManifold n (f ⁻¹' I) := by
  rcases hI with ⟨a, ha, ha1, rfl⟩ | ⟨a, b, ha, hab, hb, rfl⟩ | ⟨b, hb, hb1, rfl⟩
  · obtain ⟨e⟩ := hf.nonempty_homeomorph_preimage_Ico ha ha1
    exact h1.of_homeomorph e
  · obtain ⟨e⟩ := hf.nonempty_homeomorph_preimage_Ioo ha hab hb
    obtain ⟨e'⟩ := hf.nonempty_homeomorph_prod_real
    exact h0.of_homeomorph (e'.symm.trans e)
  · obtain ⟨e⟩ := hf.neg.nonempty_homeomorph_preimage_Ico (a := -b) (by linarith) (by linarith)
    have e1 : f ⁻¹' Ioc (-1 : ℝ) 1 = (-f) ⁻¹' Ico (-1 : ℝ) 1 := by
      ext x
      simp only [mem_preimage, mem_Ioc, mem_Ico, ContinuousMap.coe_neg, Pi.neg_apply]
      constructor <;> rintro ⟨p, q⟩ <;> constructor <;> linarith
    have e2 : (-f) ⁻¹' Ico (-1 : ℝ) (-b) = f ⁻¹' Ioc b 1 := by
      ext x
      simp only [mem_preimage, mem_Ioc, mem_Ico, ContinuousMap.coe_neg, Pi.neg_apply]
      constructor <;> rintro ⟨p, q⟩ <;> constructor <;> linarith
    exact h2.of_homeomorph ((Homeomorph.setCongr e1).trans (e.trans (Homeomorph.setCongr e2)))

/-- Under the hypotheses of excision on a collar-gluing of a Hausdorff space (the two pieces and
the product of the level set with the line are finitary manifolds), the preimage of every
disc-like open subset of `[-1, 1]` is a finitary manifold: a finite disjoint union of copies
of the two pieces and of the collar. -/
theorem _root_.FactorizationHomology.IsCollarGluing.isFinitaryManifold_preimage_of_isDiscLike
    [T2Space M]
    (hf : IsCollarGluing n f) (h1 : IsFinitaryManifold n (f ⁻¹' Ico (-1 : ℝ) 1))
    (h2 : IsFinitaryManifold n (f ⁻¹' Ioc (-1 : ℝ) 1))
    (h0 : IsFinitaryManifold n ((f ⁻¹' {(0 : ℝ)}) × ℝ)) {U : Set ℝ}
    (hU : IsExcisive.IsDiscLike U) : IsFinitaryManifold n (f ⁻¹' U) := by
  obtain ⟨k, I, hI, hdisj, rfl⟩ := hU
  refine isFinitaryManifold_of_disjoint_cover
    (fun i : Fin k => (Subtype.val ⁻¹' (f ⁻¹' I i) : Set (f ⁻¹' ⋃ i, I i))) (fun i => ?_)
    (fun i j hij => ?_) ?_ fun i => ?_
  · exact (IsExcisive.isOpen_preimage_of_isCollarInterval hf.2.1 (hI i)).preimage
      continuous_subtype_val
  · exact Disjoint.preimage _ (Disjoint.preimage f (hdisj hij))
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 x.2
    exact mem_iUnion.2 ⟨i, hi⟩
  · refine (hf.isFinitaryManifold_preimage_of_isCollarInterval h1 h2 h0 (hI i)).of_homeomorph
      { toFun := fun y => ⟨⟨y.1, mem_iUnion.2 ⟨i, y.2⟩⟩, y.2⟩
        invFun := fun x => ⟨x.1.1, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }

end Pieces

section Index

variable (n : ℕ) {M : Mfld.{u} n} (f : C(M, ℝ))

/-- The index category is a preorder: there is at most one morphism between two disc-like
sets. -/
theorem DiscLikeIndex.subsingleton_hom (X Y : DiscLikeIndex n f) : Subsingleton (X ⟶ Y) :=
  ⟨fun ⟨⟨_⟩⟩ ⟨⟨_⟩⟩ => rfl⟩

/-- There is a morphism between two disc-like sets exactly when the first lies in the
second. -/
theorem DiscLikeIndex.nonempty_hom_iff (X Y : DiscLikeIndex n f) :
    Nonempty (X ⟶ Y) ↔ X.down.1 ⊆ Y.down.1 :=
  ⟨fun ⟨a⟩ => a.down.down, fun h => ⟨⟨⟨h⟩⟩⟩⟩

/-- The empty set is an object of the index category, for every function `f`. -/
theorem DiscLikeIndex.exists_eq_empty : ∃ X : DiscLikeIndex n f, X.down.1 = ∅ :=
  haveI : IsEmpty (f ⁻¹' (∅ : Set ℝ)) := ⟨fun x => x.2⟩
  ⟨⟨⟨∅, isDiscLike_empty, isFinitaryManifold_of_isEmpty n _⟩⟩, rfl⟩

/-- The whole interval is never an object of the index category: the manifold `M` itself is
not a member of the diagram. -/
theorem DiscLikeIndex.ne_Icc (X : DiscLikeIndex n f) : X.down.1 ≠ Set.Icc (-1 : ℝ) 1 :=
  fun h => not_isDiscLike_Icc (h ▸ X.down.2.1)

/-- The collar is seen by the diagram: under the hypotheses of ⊗-excision, every point of the
open interval `(-1, 1)` lies in an open interval that is an object of the index category; its
preimage is a product of the level set over `0` with an interval. -/
theorem DiscLikeIndex.exists_eq_Ioo (hf : IsCollarGluing n f)
    (h₀ : IsFinitaryManifold n ((f ⁻¹' {(0 : ℝ)}) × ℝ)) {t : ℝ}
    (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    ∃ (X : DiscLikeIndex n f) (a b : ℝ), X.down.1 = Set.Ioo a b ∧ t ∈ Set.Ioo a b := by
  obtain ⟨a, b, ha, hab, hb, hta, hfin⟩ := hf.exists_Ioo_isFinitaryManifold h₀ ht
  exact ⟨⟨⟨Set.Ioo a b, IsCollarInterval.isDiscLike (Or.inr (Or.inl ⟨a, b, ha, hab, hb, rfl⟩)),
    hfin⟩⟩, a, b, rfl, hta⟩

/-- Under the hypotheses of ⊗-excision the index category is the poset of all disc-like open
subsets of `[-1, 1]`: the preimage of every disc-like set is a finitary manifold, a finite
disjoint union of copies of the two pieces and of the collar.  So no disc-like set is left out
of the diagram. -/
theorem DiscLikeIndex.exists_eq_of_isDiscLike (hf : IsCollarGluing n f)
    (h₁ : IsFinitaryManifold n (f ⁻¹' Set.Ico (-1 : ℝ) 1))
    (h₂ : IsFinitaryManifold n (f ⁻¹' Set.Ioc (-1 : ℝ) 1))
    (h₀ : IsFinitaryManifold n ((f ⁻¹' {(0 : ℝ)}) × ℝ)) {U : Set ℝ} (hU : IsDiscLike U) :
    ∃ X : DiscLikeIndex n f, X.down.1 = U :=
  haveI : T2Space M := M.2.1
  ⟨⟨⟨U, hU, hf.isFinitaryManifold_preimage_of_isDiscLike h₁ h₂ h₀ hU⟩⟩, rfl⟩

/-- The value of the diagram at `U` is the subspace `f ⁻¹' U` of `M`. -/
theorem preimageFunctor_obj (X : DiscLikeIndex n f) :
    ((preimageFunctor n f).obj X : Type u) = (f ⁻¹' X.down.1) :=
  rfl

/-- The diagram sends an inclusion of disc-like sets to the inclusion of the preimages. -/
theorem preimageFunctor_map_apply {X Y : DiscLikeIndex n f} (a : X ⟶ Y) (x : f ⁻¹' X.down.1) :
    (show f ⁻¹' Y.down.1 from ((preimageFunctor n f).map a).1 x).1 = x.1 :=
  rfl

/-- The vertex of the cocone is the manifold `M`. -/
theorem preimageCocone_pt : (preimageCocone n f).pt = M :=
  rfl

/-- The legs of the cocone are the inclusions of the preimages in `M`. -/
theorem preimageCocone_ι_app_apply (X : DiscLikeIndex n f) (x : f ⁻¹' X.down.1) :
    ((preimageCocone n f).ι.app X).1 x = (x : M) :=
  rfl

end Index

end IsExcisive

open IsExcisive

/-- A simplicial set with at most one simplex in each dimension receives at most one map from
any simplicial set. -/
theorem hom_subsingleton_of_obj_subsingleton {X T : SSet.{u}} (hT : ∀ k, Subsingleton (T.obj k))
    (a b : X ⟶ T) : a = b := by
  ext k x
  exact (hT k).elim _ _

/-- The fibre of the identity of a simplicial set over a vertex has exactly one simplex in each
dimension. -/
theorem subsingleton_fibre_id {S : SSet.{u}} (s : S _⦋0⦌) (k : SimplexCategoryᵒᵖ) :
    Subsingleton ((fibre (𝟙 S) s : SSet.{u}).obj k) := by
  refine ⟨fun a b => Subtype.ext ?_⟩
  obtain ⟨fa, ha⟩ := (Subcomplex.mem_ofSimplex_obj_iff s _).1 a.2
  obtain ⟨fb, hb⟩ := (Subcomplex.mem_ofSimplex_obj_iff s _).1 b.2
  have hab : fa = fb := Subsingleton.elim _ _
  change S.map fa.op s = a.1 at ha
  change S.map fb.op s = b.1 at hb
  rw [← ha, ← hb, hab]

/-- In a simplicial set with at most one simplex in each dimension every cocone with a vertex is
a colimit cocone. -/
theorem isColimitCocone_of_obj_subsingleton {K T : SSet.{u}}
    (hT : ∀ k, Subsingleton (T.obj k)) (h : K ⊗ Δ[1] ⟶ T) (x : T _⦋0⦌) :
    IsColimitCocone h x := by
  refine ⟨hom_subsingleton_of_obj_subsingleton hT _ _, fun m σ _ => ?_⟩
  have hs : ∀ k, Subsingleton ((altSlice (ι₀ ≫ h)).obj k) := fun k =>
    ⟨fun a b => Subtype.ext (Prod.ext (hom_subsingleton_of_obj_subsingleton hT _ _)
      (hom_subsingleton_of_obj_subsingleton hT _ _))⟩
  exact ⟨SSet.const (altSlice.coconeVertex h x (hom_subsingleton_of_obj_subsingleton hT _ _)),
    hom_subsingleton_of_obj_subsingleton hs _ _⟩

/-- Example (the zero theory): with values in the one-point symmetric monoidal ∞-category,
presented by the identity of `N(Fin_*)`, the structure map of `MfldOp n` satisfies
⊗-excision. -/
theorem isExcisive_proj (n : ℕ) : IsExcisive n (𝟙 NFin.{u+1}) (MfldOp.proj.{u} n) := by
  refine ⟨⟨Category.comp_id _, fun _ _ => isCoCartesianEdge_id _⟩, fun M f _ _ _ _ => ?_⟩
  have hc : (nerveCocone (preimageCocone n f) ≫ MfldOp.ofNerve n ≫ MfldOp.proj n) ≫
      𝟙 NFin.{u+1} = SSet.const (NFin.pt 1) := by
    rw [Category.comp_id, MfldOp.ofNerve_comp_proj, comp_const]
  refine ⟨Subcomplex.lift _ (range_le_fibre _ _ _ hc),
    ⟨NFin.pt 1, (vertex_mem_fibre_iff _ _ _).2 rfl⟩, Subcomplex.lift_ι _ _, ?_⟩
  exact isColimitCocone_of_obj_subsingleton (subsingleton_fibre_id _) _ _

/-- Property: a map that satisfies ⊗-excision is a symmetric monoidal functor; for other maps
the notion is false. -/
theorem IsExcisive.isSymMonFunctor {n : ℕ} {V : SSet.{u+1}} {q : V ⟶ NFin.{u+1}}
    [IsSymmetricMonoidal q] {F : MfldOp.{u} n ⟶ V} (h : IsExcisive n q F) :
    IsSymMonFunctor (MfldOp.proj n) q F :=
  h.1

/-- Property, for every target: a map that satisfies ⊗-excision sends an empty manifold to a
unit object of `V`, that is, to the target of a coCartesian edge of `V` whose source lies over
`⟨0⟩`.  The empty manifold is the unit of the disjoint union, and a symmetric monoidal functor
preserves coCartesian edges. -/
theorem IsExcisive.exists_isCoCartesianEdge_app_pt_of_isEmpty {n : ℕ} {V : SSet.{u+1}}
    {q : V ⟶ NFin.{u+1}} [IsSymmetricMonoidal q] {F : MfldOp.{u} n ⟶ V}
    (h : IsExcisive n q F) (M : Mfld.{u} n) [IsEmpty M] :
    ∃ e : V _⦋1⦌, IsCoCartesianEdge q e ∧ V.δ 0 e = F.app _ (MfldOp.pt M) ∧
      q.app _ (V.δ 1 e) = NFin.pt 0 := by
  obtain ⟨e, he, h0, h1⟩ := MfldOp.exists_isCoCartesianEdge_pt_of_isEmpty M
  refine ⟨F.app _ e, h.1.2 e he, ?_, ?_⟩
  · rw [← h0]
    exact (SSet.δ_naturality_apply F 0 e).symm
  · rw [← h1, ← h.1.1, ← SSet.δ_naturality_apply F 1 e]
    rfl

/-- Property, for every target: a map that satisfies ⊗-excision sends a disjoint union to a
tensor product.  For two manifolds `M` and `N`, the objects `F(M)` and `F(N)` of `V` have
`F(M ⊔ N)` as a tensor product: there is an object of `V` over `⟨2⟩` with coCartesian edges to
`F(M)` over `ρ¹`, to `F(N)` over `ρ²`, and to `F(M ⊔ N)` over the map `⟨2⟩ → ⟨1⟩` that sends
both points to the point. -/
theorem IsExcisive.isTensorProductOf_app_pt_sum {n : ℕ} {V : SSet.{u+1}}
    {q : V ⟶ NFin.{u+1}} [IsSymmetricMonoidal q] {F : MfldOp.{u} n ⟶ V}
    (h : IsExcisive n q F) (M N : Mfld.{u} n) :
    IsTensorProductOf q (F.app _ (MfldOp.pt M)) (F.app _ (MfldOp.pt N))
      (F.app _ (MfldOp.pt ⟨TopCat.of (M ⊕ N), M.2.sum N.2⟩)) := by
  obtain ⟨e, e₁, e₂, he, he₁, he₂, h1, h2, hp, hp₁, hp₂, h0, h0₁, h0₂⟩ :=
    MfldOp.exists_isCoCartesianEdge_pt_sum M N
  have hδ : ∀ (i : Fin 2) (a : (MfldOp.{u} n) _⦋1⦌),
      V.δ i (F.app _ a) = F.app _ ((MfldOp.{u} n).δ i a) :=
    fun i a => (SSet.δ_naturality_apply F i a).symm
  have hq : ∀ a : (MfldOp.{u} n) _⦋1⦌, q.app _ (F.app _ a) = (MfldOp.proj n).app _ a :=
    fun a => congrArg (fun φ : MfldOp.{u} n ⟶ NFin.{u+1} => φ.app _ a) h.1.1
  unfold IsTensorProductOf
  refine ⟨F.app _ e, F.app _ e₁, F.app _ e₂, h.1.2 e he, h.1.2 e₁ he₁, h.1.2 e₂ he₂,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hδ, hδ, h1]
  · rw [hδ, hδ, h2]
  · rw [hq, hp]
  · rw [hq, hp₁]
  · rw [hq, hp₂]
  · rw [hδ, h0]
  · rw [hδ, h0₁]
  · rw [hδ, h0₂]

/-- Two distinct vertices of the nerve of pointed finite sets. -/
theorem pt_zero_ne_pt_one : NFin.pt.{u} 0 ≠ NFin.pt 1 := fun h => by
  have := congrArg (fun x => (nerveEquiv x).down) h
  simp [NFin.pt] at this

/-- Non-example: a map that sends the manifolds to an object that does not lie in the
underlying ∞-category, here the constant map at the vertex `⟨0⟩` for the identity of
`N(Fin_*)`, does not satisfy ⊗-excision: already the empty manifold has no value. -/
theorem not_isExcisive_const (n : ℕ) :
    ¬ IsExcisive n (𝟙 NFin.{u+1}) (SSet.const (NFin.pt 0) : MfldOp.{u} n ⟶ NFin.{u+1}) := by
  intro h
  let M : Mfld.{u} n := ⟨TopCat.of PEmpty, isFinitaryManifold_of_isEmpty n PEmpty⟩
  let f : C(M, ℝ) := ⟨fun x => PEmpty.elim x, continuous_of_discreteTopology⟩
  have hM : IsEmpty M := inferInstanceAs (IsEmpty PEmpty)
  have hcg : IsCollarGluing n f :=
    isCollarGluing_of_homeomorph f M.2.isManifold (fun x => hM.elim x) ⟨ChartedSpace.empty _ _⟩
      (@Homeomorph.empty _ _ _ _ ⟨fun x => hM.elim x.1⟩ ⟨fun p => hM.elim p.2.1⟩)
      (fun x => hM.elim x.1)
  obtain ⟨h', -, he, -⟩ := h.2 M f hcg (isFinitaryManifold_of_isEmpty n _)
    (isFinitaryManifold_of_isEmpty n _) (isFinitaryManifold_of_isEmpty n _)
  obtain ⟨X, -⟩ := DiscLikeIndex.exists_eq_empty n f
  let v : (nerve (DiscLikeIndex n f) ⊗ Δ[1] : SSet.{u+1}) _⦋0⦌ :=
    (nerveEquiv.symm X, stdSimplex.obj₀Equiv.symm 0)
  have h1 := congrArg (fun g => g.app (op ⦋0⦌) v) he
  have h2 := (vertex_mem_fibre_iff (𝟙 NFin.{u+1}) (NFin.pt 1) _).1 (h'.app (op ⦋0⦌) v).2
  exact pt_zero_ne_pt_one (h1.symm.trans h2)

/-- Non-example: a map that is not a symmetric monoidal functor does not satisfy ⊗-excision,
whatever its values are.  For the identity of `N(Fin_*)` the underlying ∞-category is a point,
in which every cocone is a colimit cocone, and the constant map at the vertex `⟨1⟩` has all of
its values there; but it does not commute with the structure maps, since the empty family of
manifolds lies over `⟨0⟩`. -/
theorem not_isExcisive_const_one (n : ℕ) :
    ¬ IsExcisive n (𝟙 NFin.{u+1}) (SSet.const (NFin.pt 1) : MfldOp.{u} n ⟶ NFin.{u+1}) := by
  intro h
  let e : (MfldOp.{u} n) _⦋0⦌ :=
    (CoherentNerve.ofNerve (MfldOp.Fam.{u} n)).app _ (nerveEquiv.symm ⟨0, Fin.elim0⟩)
  have h0 : NFin.pt.{u+1} 1 = (MfldOp.proj n).app _ e :=
    congrArg (fun φ : MfldOp.{u} n ⟶ NFin.{u+1} => φ.app (op ⦋0⦌) e) h.1.1
  rw [MfldOp.proj_app_vertex] at h0
  have h10 : (1 : ℕ) = 0 := NFin.pt_injective h0
  exact absurd h10 (by decide)

/-- Example in a target whose tensor product is not a coproduct: with values in the symmetric
monoidal groupoid of an abelian group (one object, the elements of the group as its
automorphisms, the group law as tensor product), every map from `MfldOp n` over the nerve of
pointed finite sets satisfies ⊗-excision.  The underlying ∞-category is the nerve of a
groupoid, where every cocone on a diagram with an initial object is a colimit cocone, and the
empty set is the least disc-like open set. -/
theorem isExcisive_of_comp_proj_deloop {n : ℕ} {A : Type} [AddCommGroup A]
    (F : MfldOp.{0} n ⟶ nerve (DeloopFam A)) (hF : F ≫ DeloopFam.proj = MfldOp.proj n) :
    IsExcisive n DeloopFam.proj F := by
  refine ⟨DeloopFam.isSymMonFunctor_of_comp_proj _ F hF, fun M f _ _ _ _ => ?_⟩
  have hc : (nerveCocone (preimageCocone n f) ≫ MfldOp.ofNerve n ≫ F) ≫ DeloopFam.proj =
      SSet.const (NFin.pt 1) := by
    rw [Category.assoc, Category.assoc, hF, MfldOp.ofNerve_comp_proj, comp_const]
  let h : nerve (DiscLikeIndex n f) ⊗ Δ[1] ⟶
      (underlying (DeloopFam.proj (A := A)) : SSet.{1}) :=
    Subcomplex.lift _ (range_le_fibre _ _ _ hc)
  have he : h ≫ (underlying DeloopFam.proj).ι =
      nerveCocone (preimageCocone n f) ≫ MfldOp.ofNerve n ≫ F := Subcomplex.lift_ι _ _
  have hpt : F.app _ (MfldOp.pt M) ∈ (underlying (DeloopFam.proj (A := A))).obj (op ⦋0⦌) :=
    (vertex_mem_fibre_iff _ _ _).2 ((congrArg (fun φ => φ.app _ (MfldOp.pt M)) hF).trans
      (MfldOp.proj_app_pt M))
  let x : (underlying (DeloopFam.proj (A := A)) : SSet.{1}) _⦋0⦌ := ⟨_, hpt⟩
  have h1 : ι₁ ≫ h = SSet.const x := by
    rw [← cancel_mono (underlying (DeloopFam.proj (A := A))).ι, Category.assoc, he,
      ι₁_nerveCocone_assoc]
    have e1 : (SSet.const (nerveEquiv.symm (preimageCocone n f).pt) :
        nerve (DiscLikeIndex n f) ⟶ _) ≫ MfldOp.ofNerve n ≫ F =
        SSet.const (F.app _ (MfldOp.pt M)) := const_comp _ _
    have e2 : (SSet.const x : nerve (DiscLikeIndex n f) ⟶ _) ≫
        (underlying (DeloopFam.proj (A := A))).ι = SSet.const (F.app _ (MfldOp.pt M)) :=
      const_comp _ _
    exact e1.trans e2.symm
  obtain ⟨X, hX⟩ := DiscLikeIndex.exists_eq_empty n f
  refine ⟨h, x, he, (isColimitCocone_comp_iso_iff DeloopFam.underlyingIso.inv h x).1
    (isColimitCocone_nerve_of_isGroupoid _ _ ?_ (nerveEquiv.symm X) fun k => ?_)⟩
  · rw [← Category.assoc, h1, const_comp]
  · obtain ⟨Y, rfl⟩ := nerveEquiv.symm.surjective k
    exact ⟨nerve.edgeMk (⟨⟨hX ▸ Set.empty_subset _⟩⟩ : X ⟶ Y)⟩

/-- Property, for every target: ⊗-excision determines the value on a glued manifold up to
equivalence.  If two maps that satisfy ⊗-excision agree on the diagram `U ↦ f ⁻¹' U` of a
collar-gluing `f` of `M` with finitary pieces, then their values at `M` are joined by an
invertible edge of `V`: both are vertices of colimit cocones on the same diagram. -/
theorem IsExcisive.exists_isInvertibleEdge {n : ℕ} {V : SSet.{u+1}} {q : V ⟶ NFin.{u+1}}
    [IsSymmetricMonoidal q] {F G : MfldOp.{u} n ⟶ V} (hF : IsExcisive n q F)
    (hG : IsExcisive n q G) {M : Mfld.{u} n} (f : C(M, ℝ)) (hf : IsCollarGluing n f)
    (h₁ : IsFinitaryManifold n (f ⁻¹' Set.Ico (-1 : ℝ) 1))
    (h₂ : IsFinitaryManifold n (f ⁻¹' Set.Ioc (-1 : ℝ) 1))
    (h₀ : IsFinitaryManifold n ((f ⁻¹' {(0 : ℝ)}) × ℝ))
    (hFG : nerveMap (preimageFunctor n f) ≫ MfldOp.ofNerve n ≫ F =
      nerveMap (preimageFunctor n f) ≫ MfldOp.ofNerve n ≫ G) :
    ∃ e : Edge (F.app _ (MfldOp.pt M)) (G.app _ (MfldOp.pt M)), IsInvertibleEdge e := by
  obtain ⟨h, x, hd, hcol⟩ := hF.2 M f hf h₁ h₂ h₀
  obtain ⟨h', y, hd', hcol'⟩ := hG.2 M f hf h₁ h₂ h₀
  have hp : ι₀ ≫ h = ι₀ ≫ h' := by
    rw [← cancel_mono (underlying q).ι, Category.assoc, Category.assoc, hd, hd',
      ι₀_nerveCocone_assoc, ι₀_nerveCocone_assoc, hFG]
  obtain ⟨X, -⟩ := DiscLikeIndex.exists_eq_empty n f
  have key : ∀ {H : MfldOp.{u} n ⟶ V}
      {k : nerve (DiscLikeIndex n f) ⊗ Δ[1] ⟶ (underlying q : SSet.{u+1})}
      {z : (underlying q : SSet.{u+1}) _⦋0⦌},
      k ≫ (underlying q).ι = nerveCocone (preimageCocone n f) ≫ MfldOp.ofNerve n ≫ H →
      IsColimitCocone k z → z.1 = H.app _ (MfldOp.pt M) := by
    intro H k z hk hz
    obtain ⟨hz1, -⟩ := id hz
    have e1 : (ι₁ ≫ k ≫ (underlying q).ι).app (op ⦋0⦌) (nerveEquiv.symm X) = z.1 := by
      rw [← Category.assoc, hz1, const_comp]
      exact InfinityCat.const_app_vertex _ _
    have e2 : (ι₁ ≫ k ≫ (underlying q).ι).app (op ⦋0⦌) (nerveEquiv.symm X) =
        H.app _ (MfldOp.pt M) := by
      rw [hk, ι₁_nerveCocone_assoc]
      rfl
    exact e1.symm.trans e2
  have hx := key hd hcol
  have hy := key hd' hcol'
  obtain ⟨e, he⟩ := hcol.exists_isInvertibleEdge hcol' hp
  have he' := he.map (underlying q).ι
  revert he'
  generalize e.map (underlying q).ι = b
  revert b
  change ∀ b : Edge x.1 y.1, IsInvertibleEdge b → _
  rw [hx, hy]
  exact fun b hb => ⟨b, hb⟩

section Source

open CartesianMonoidalCategory

variable {n : ℕ} {V : SSet.{u+1}} {q : V ⟶ NFin.{u+1}} [IsSymmetricMonoidal q]
  {F : MfldOp.{u} n ⟶ V}

omit [IsSymmetricMonoidal q] in
/-- A symmetric monoidal functor sends the inclusions of the preimages in `M` to a cocone in the
underlying ∞-category with vertex `F(M)`. -/
theorem IsExcisive.exists_underlying_preimageCocone (hF : IsSymMonFunctor (MfldOp.proj n) q F)
    {M : Mfld.{u} n} (f : C(M, ℝ)) :
    ∃ (c : nerve (DiscLikeIndex n f) ⊗ Δ[1] ⟶ (underlying q : SSet.{u+1}))
      (b : (underlying q : SSet.{u+1}) _⦋0⦌),
      c ≫ (underlying q).ι = nerveCocone (preimageCocone n f) ≫ MfldOp.ofNerve n ≫ F ∧
        ι₁ ≫ c = SSet.const b ∧ b.1 = F.app _ (MfldOp.pt M) := by
  have hc : (nerveCocone (preimageCocone n f) ≫ MfldOp.ofNerve n ≫ F) ≫ q =
      SSet.const (NFin.pt 1) := by
    rw [Category.assoc, Category.assoc, hF.1, MfldOp.ofNerve_comp_proj, comp_const]
  have hb : F.app _ (MfldOp.pt M) ∈ (underlying q).obj (op ⦋0⦌) :=
    (vertex_mem_fibre_iff _ _ _).2 ((congrArg (fun φ => φ.app _ (MfldOp.pt M)) hF.1).trans
      (MfldOp.proj_app_pt M))
  refine ⟨Subcomplex.lift _ (range_le_fibre _ _ _ hc), ⟨_, hb⟩, Subcomplex.lift_ι _ _, ?_, rfl⟩
  rw [← cancel_mono (underlying q).ι, Category.assoc, Subcomplex.lift_ι, ι₁_nerveCocone_assoc]
  exact (const_comp _ _).trans (const_comp (⟨_, hb⟩ : (underlying q : SSet.{u+1}) _⦋0⦌)
    (underlying q).ι).symm

/-- **The condition of the source.**  When the underlying ∞-category of `V` has the colimits
that define the relative tensor products, as it does in the source's setting, a symmetric
monoidal functor satisfies ⊗-excision exactly when, for every collar-gluing `f` of a manifold `M`
with finitary pieces and every relative tensor product `a` of the values on the pieces (a colimit
of the values on the preimages), the morphism from `a` to `F(M)` that commutes with the
inclusions is an equivalence.  Such a morphism always exists
(`InfinityCat.IsColimitCocone.exists_edge_coconeVertexOf`). -/
theorem isExcisive_iff_forall_isInvertibleEdge (hF : IsSymMonFunctor (MfldOp.proj n) q F)
    (hV : ∀ (M : Mfld.{u} n) (f : C(M, ℝ)), IsCollarGluing n f →
      HasColimitsOfShape (nerve (DiscLikeIndex n f)) (underlying q : SSet.{u+1})) :
    IsExcisive n q F ↔
      ∀ (M : Mfld.{u} n) (f : C(M, ℝ)), IsCollarGluing n f →
        IsFinitaryManifold n (f ⁻¹' Set.Ico (-1 : ℝ) 1) →
        IsFinitaryManifold n (f ⁻¹' Set.Ioc (-1 : ℝ) 1) →
        IsFinitaryManifold n ((f ⁻¹' {(0 : ℝ)}) × ℝ) →
        ∀ (h c : nerve (DiscLikeIndex n f) ⊗ Δ[1] ⟶ (underlying q : SSet.{u+1}))
          (a b : (underlying q : SSet.{u+1}) _⦋0⦌) (ha : ι₁ ≫ h = SSet.const a)
          (hc : ι₀ ≫ c = ι₀ ≫ h) (hb : ι₁ ≫ c = SSet.const b),
          c ≫ (underlying q).ι = nerveCocone (preimageCocone n f) ≫ MfldOp.ofNerve n ≫ F →
          IsColimitCocone h a →
          ∀ e : Edge (altSlice.coconeVertex h a ha) (altSlice.coconeVertexOf c b hc hb),
            IsInvertibleEdge (e.map (altSlice.forget (ι₀ ≫ h))) := by
  constructor
  · intro hE M f hf h₁ h₂ h₀ h c a b ha hc hb hcF hh e
    obtain ⟨c', x, hc', hcol⟩ := hE.2 M f hf h₁ h₂ h₀
    obtain rfl : c' = c := (cancel_mono (underlying q).ι).1 (hc'.trans hcF.symm)
    obtain ⟨hx, -⟩ := id hcol
    obtain ⟨X, -⟩ := DiscLikeIndex.exists_eq_empty n f
    obtain rfl : x = b := by
      have := congrArg (fun φ => φ.app (op ⦋0⦌) (nerveEquiv.symm X)) (hx.symm.trans hb)
      exact (InfinityCat.const_app_vertex _ _).symm.trans
        (this.trans (InfinityCat.const_app_vertex _ _))
    exact (hh.iff_isInvertibleEdge ha hc hb e).1 hcol
  · intro H
    refine ⟨hF, fun M f hf h₁ h₂ h₀ => ?_⟩
    obtain ⟨c, b, hcF, hb, -⟩ := IsExcisive.exists_underlying_preimageCocone hF f
    obtain ⟨h, a, hp, hh⟩ := hV M f hf (ι₀ ≫ c)
    obtain ⟨ha, ⟨e⟩⟩ := hh.exists_edge_coconeVertexOf hp.symm hb
    exact ⟨c, b, hcF, (hh.iff_isInvertibleEdge ha hp.symm hb e).2
      (H M f hf h₁ h₂ h₀ h c a b ha hp.symm hb hcF hh e)⟩

/-- The case of no tangential structure: ⊗-excision is that of manifolds with framings, for the
framings that are no datum. -/
theorem isExcisive_iff_exists_isFramedExcisive_id :
    IsExcisive n q F ↔ ∃ hπ : IsFramingTheory n (MfldOp.proj.{u} n) (𝟙 _),
      IsFramedExcisive n (MfldOp.proj n) (𝟙 _) q hπ F := by
  constructor
  · intro h
    refine ⟨⟨inferInstance, ⟨Category.id_comp _, fun _ he => he⟩,
      fun _ _ _ σ₀ τ hh => ⟨τ, hh.symm.trans (Category.comp_id σ₀), Category.comp_id τ⟩,
      ComplementaryLemmas.hasLocalFramings_id n⟩, h.1, fun M Mf hMf f hf h₁ h₂ h₀ L hL => ?_⟩
    obtain rfl : L = nerveCocone (preimageCocone n f) ≫ MfldOp.ofNerve n :=
      (Category.comp_id L).symm.trans hL.1
    simpa only [Category.assoc] using h.2 M f hf h₁ h₂ h₀
  · rintro ⟨hπ, h⟩
    refine ⟨h.1, fun M f hf h₁ h₂ h₀ => ?_⟩
    simpa only [Category.assoc] using h.2 M (MfldOp.pt M) rfl f hf h₁ h₂ h₀
      (nerveCocone (preimageCocone n f) ≫ MfldOp.ofNerve n)
      ⟨Category.comp_id _, by rw [ι₁_nerveCocone_assoc]; exact const_comp _ _⟩

/-- A homology theory of all manifolds gives one of manifolds with any framings, oriented or
framed ones for instance: composed with the functor that forgets the framings, it is
⊗-excisive on framed manifolds. -/
theorem _root_.FactorizationHomology.IsExcisive.isFramedExcisive_comp (h : IsExcisive n q F)
    {D : SSet.{u+1}} {p : D ⟶ NFin.{u+1}} {π : D ⟶ MfldOp.{u} n}
    (hπ : IsFramingTheory n p π) : IsFramedExcisive n p π q hπ (π ≫ F) := by
  refine ⟨⟨by rw [Category.assoc, h.1.1, hπ.2.choose.1], fun e he => h.1.2 _ (hπ.2.choose.2 e he)⟩,
    fun M Mf _ f hf h₁ h₂ h₀ L hL => ?_⟩
  obtain ⟨c, x, hc, hcol⟩ := h.2 M f hf h₁ h₂ h₀
  exact ⟨c, x, by rw [hc, ← Category.assoc L, hL.1, Category.assoc], hcol⟩

end Source

section Invariant

variable {n : ℕ} (P : Mfld.{u} n → Prop)
  (hP : ∀ ⦃M N : Mfld.{u} n⦄, (M ⟶ N) → P M → P N)

/-- ⊗-excision with values in truth values, where the tensor product is disjunction and
colimits are disjunctions.  A property `P` of manifolds that is inherited along embeddings
gives the map `(M_i) ↦ (P M_i)` from `MfldOp n` to the symmetric monoidal ∞-category of truth
values; when this map is a symmetric monoidal functor, it satisfies ⊗-excision exactly when,
for every collar-gluing `f` of a manifold `M` with finitary pieces, `M` has the property only
if the preimage of some disc-like open subset of the interval has it. -/
theorem isExcisive_ofInvariant_iff
    (hmon : IsSymMonFunctor (MfldOp.proj n) PropFam.proj.{u+1} (MfldOp.ofInvariant P hP)) :
    IsExcisive n PropFam.proj.{u+1} (MfldOp.ofInvariant P hP) ↔
      ∀ (M : Mfld.{u} n) (f : C(M, ℝ)), IsCollarGluing n f →
        IsFinitaryManifold n (f ⁻¹' Set.Ico (-1 : ℝ) 1) →
        IsFinitaryManifold n (f ⁻¹' Set.Ioc (-1 : ℝ) 1) →
        IsFinitaryManifold n ((f ⁻¹' {(0 : ℝ)}) × ℝ) →
        P M → ∃ X : DiscLikeIndex n f, P ((preimageFunctor n f).obj X) :=
  (and_iff_right hmon).trans <| forall_congr' fun _ => forall_congr' fun f =>
    imp_congr_right fun _ => imp_congr_right fun hIco => imp_congr_right fun _ =>
      imp_congr_right fun _ => exists_isColimitCocone_ofInvariant_iff P hP (preimageCocone n f)
        ⟨⟨_, isDiscLike_Ico, hIco⟩⟩

end Invariant

section Additive

variable {n : ℕ} (P : Mfld.{u} n → Prop)
  (hP : ∀ ⦃M N : Mfld.{u} n⦄, (M ⟶ N) → P M → P N)

/-- ⊗-excision for a symmetric monoidal functor to truth values is the formula of the source.
Let `P` be a property of manifolds inherited along embeddings such that a disjoint union has
it only if one of the two summands has it, and such that the map `(M_i) ↦ (P M_i)` is a
symmetric monoidal functor: it takes disjoint unions to disjunctions.  It satisfies ⊗-excision
exactly when, for every collar-gluing `f` of a manifold `M` with finitary pieces, `M` has the
property only if one of the two pieces `f ⁻¹' [-1, 1)` and `f ⁻¹' (-1, 1]` has it: the
preimage of a disc-like subset of the interval is a disjoint union of open subsets of `M`,
each of them inside one of the two pieces. -/
theorem isExcisive_ofInvariant_iff_or
    (hmon : IsSymMonFunctor (MfldOp.proj n) PropFam.proj.{u+1} (MfldOp.ofInvariant P hP))
    (hadd : ∀ M N : Mfld.{u} n, P ⟨TopCat.of (M ⊕ N), M.2.sum N.2⟩ → P M ∨ P N) :
    IsExcisive n PropFam.proj.{u+1} (MfldOp.ofInvariant P hP) ↔
      ∀ (M : Mfld.{u} n) (f : C(M, ℝ)), IsCollarGluing n f →
        ∀ (h₁ : IsFinitaryManifold n (f ⁻¹' Set.Ico (-1 : ℝ) 1))
          (h₂ : IsFinitaryManifold n (f ⁻¹' Set.Ioc (-1 : ℝ) 1)),
          IsFinitaryManifold n ((f ⁻¹' {(0 : ℝ)}) × ℝ) →
          P M → P ⟨TopCat.of (f ⁻¹' Set.Ico (-1 : ℝ) 1), h₁⟩ ∨
            P ⟨TopCat.of (f ⁻¹' Set.Ioc (-1 : ℝ) 1), h₂⟩ := by
  rw [isExcisive_ofInvariant_iff P hP hmon]
  refine forall_congr' fun M => forall_congr' fun f => imp_congr_right fun hf =>
    forall_congr' fun h₁ => forall_congr' fun h₂ => imp_congr_right fun _ =>
      imp_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨⟨U, ⟨k, I, hI, hd, rfl⟩, hU⟩, hX⟩
    have hsub : ∀ {A B : Set M} (hA : IsFinitaryManifold n A) (hB : IsFinitaryManifold n B),
        A ⊆ B → P ⟨TopCat.of A, hA⟩ → P ⟨TopCat.of B, hB⟩ := fun _ _ h =>
      hP ⟨⟨Set.inclusion h, by fun_prop⟩, Topology.IsEmbedding.inclusion h⟩
    have hopen : ∀ i, IsOpen (f ⁻¹' I i) := fun i => by
      obtain ⟨W, hW, hIW⟩ := (hI i).exists_isOpen
      have : f ⁻¹' I i = f ⁻¹' W := by
        ext x
        rw [Set.mem_preimage, Set.mem_preimage, hIW]
        exact ⟨fun hx => hx.1, fun hx => ⟨hx, hf.2.1 x⟩⟩
      exact this ▸ hW.preimage f.continuous
    have key : ∀ s : Finset (Fin k), ∀ hs : IsFinitaryManifold n (f ⁻¹' ⋃ i ∈ s, I i),
        P ⟨TopCat.of (f ⁻¹' ⋃ i ∈ s, I i), hs⟩ →
          P ⟨TopCat.of (f ⁻¹' Set.Ico (-1 : ℝ) 1), h₁⟩ ∨
            P ⟨TopCat.of (f ⁻¹' Set.Ioc (-1 : ℝ) 1), h₂⟩ := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro hs hPs
        exact Or.inl (hsub hs h₁ (by simp) hPs)
      | insert j t hjt ih =>
        intro hs hPs
        have hBo : IsOpen (f ⁻¹' ⋃ i ∈ t, I i) := by
          rw [Set.preimage_iUnion₂]
          exact isOpen_biUnion fun i _ => hopen i
        have hdisj : Disjoint (f ⁻¹' I j) (f ⁻¹' ⋃ i ∈ t, I i) := by
          refine Disjoint.preimage f (Set.disjoint_iUnion₂_right.2 fun i hi => hd ?_)
          rintro rfl
          exact hjt hi
        have hset : (f ⁻¹' ⋃ i ∈ insert j t, I i) = f ⁻¹' I j ∪ f ⁻¹' ⋃ i ∈ t, I i := by
          rw [Finset.set_biUnion_insert, Set.preimage_union]
        have hAB : IsFinitaryManifold n (f ⁻¹' I j ∪ f ⁻¹' ⋃ i ∈ t, I i : Set M) := hset ▸ hs
        have hA := hAB.of_union_left (hopen j) hBo hdisj
        have hB := (Set.union_comm _ _ ▸ hAB).of_union_left hBo (hopen j) hdisj.symm
        obtain ⟨φ⟩ := nonempty_homeomorph_union_sum (hopen j) hBo hdisj
        have hsum : P ⟨TopCat.of ((f ⁻¹' I j) ⊕ (f ⁻¹' ⋃ i ∈ t, I i)), hA.sum hB⟩ :=
          hP ⟨⟨fun x => φ (Set.inclusion hset.subset x),
            φ.continuous.comp (continuous_inclusion hset.subset)⟩,
            φ.isEmbedding.comp (Topology.IsEmbedding.inclusion hset.subset)⟩ hPs
        rcases hadd ⟨TopCat.of (f ⁻¹' I j), hA⟩ ⟨TopCat.of (f ⁻¹' ⋃ i ∈ t, I i), hB⟩ hsum
          with h | h
        · rcases hI j with ⟨a, h1, h2, hJ⟩ | ⟨a, b, h1, h2, h3, hJ⟩ | ⟨b, h1, h2, hJ⟩
          · exact Or.inl (hsub hA h₁ (Set.preimage_mono (hJ ▸ Set.Ico_subset_Ico_right h2)) h)
          · exact Or.inl (hsub hA h₁
              (Set.preimage_mono (hJ ▸ fun x hx => ⟨h1.trans hx.1.le, hx.2.trans_le h3⟩)) h)
          · exact Or.inr (hsub hA h₂ (Set.preimage_mono (hJ ▸ Set.Ioc_subset_Ioc_left h1)) h)
        · exact ih hB h
    have huniv : (f ⁻¹' ⋃ i ∈ (Finset.univ : Finset (Fin k)), I i) = f ⁻¹' ⋃ i, I i := by simp
    exact key Finset.univ (huniv ▸ hU) (hsub hU _ huniv.ge hX)
  · rintro (h | h)
    · exact ⟨⟨⟨_, isDiscLike_Ico, h₁⟩⟩, h⟩
    · exact ⟨⟨⟨_, isDiscLike_Ioc, h₂⟩⟩, h⟩

end Additive

/-- Example: the property of being non-empty, with values in truth values, satisfies
⊗-excision: a non-empty manifold glued from two pieces has a non-empty piece. -/
theorem isExcisive_ofInvariant_nonempty (n : ℕ) :
    IsExcisive n PropFam.proj.{u+1}
      (MfldOp.ofInvariant (fun M : Mfld.{u} n => Nonempty M)
        fun _ _ g h => h.map fun x => g.1 x) := by
  rw [isExcisive_ofInvariant_iff _ _
    (isSymMonFunctor_ofInvariant _ _ fun _ _ _ _ ⟨⟨i, x⟩⟩ => ⟨i.1, i.2, ⟨x⟩⟩)]
  rintro M f hf hIco hIoc - ⟨x⟩
  rcases lt_or_ge (f x) 1 with h | h
  · exact ⟨⟨⟨_, isDiscLike_Ico, hIco⟩⟩, ⟨⟨x, (hf.2.1 x).1, h⟩⟩⟩
  · exact ⟨⟨⟨_, isDiscLike_Ioc, hIoc⟩⟩,
      ⟨⟨x, lt_of_lt_of_le (by norm_num) h, (hf.2.1 x).2⟩⟩⟩

section Circle

/-- The complement of a point of the circle `ℝ/ℤ` is homeomorphic to `ℝ^1`. -/
theorem nonempty_homeomorph_compl_singleton (x : AddCircle (1 : ℝ)) :
    Nonempty (({x}ᶜ : Set (AddCircle (1 : ℝ))) ≃ₜ EuclideanSpace ℝ (Fin 1)) := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
  let φ := (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).toHomeomorphSourceTarget.symm
  obtain ⟨e⟩ := nonempty_homeomorph_Ioo (a := a) (b := a + 1) (by linarith)
  exact nonempty_homeomorph_euclidean_one (φ.trans e)

/-- The height function on the circle takes every value of `[-1, 1]`. -/
theorem exists_circleHeight_eq {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ p : AddCircle (1 : ℝ), circleHeight p = t := by
  refine ⟨(((t + 1) / 4 : ℝ) : AddCircle (1 : ℝ)), ?_⟩
  rw [circleHeight_coe ⟨by linarith [ht.1], by linarith [ht.2]⟩,
    abs_of_nonneg (by linarith [ht.1])]
  ring

/-- The height function of the circle is one of the collar-gluings over which ⊗-excision
quantifies: its two pieces, the complements of the top point and of the bottom point, and the
product of its level set at `0`, two points, with the line are finitary manifolds of
dimension `1`. -/
theorem isFinitaryManifold_circleHeight_preimage :
    IsFinitaryManifold 1 (circleHeight ⁻¹' Set.Ico (-1 : ℝ) 1) ∧
      IsFinitaryManifold 1 (circleHeight ⁻¹' Set.Ioc (-1 : ℝ) 1) ∧
        IsFinitaryManifold 1 ((circleHeight ⁻¹' {(0 : ℝ)}) × ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [circleHeight_preimage_Ico]
    obtain ⟨e⟩ := nonempty_homeomorph_compl_singleton ((1 / 2 : ℝ) : AddCircle (1 : ℝ))
    exact (isFinitaryManifold_euclidean 1).of_homeomorph e.symm
  · rw [circleHeight_preimage_Ioc]
    obtain ⟨e⟩ := nonempty_homeomorph_compl_singleton (0 : AddCircle (1 : ℝ))
    exact (isFinitaryManifold_euclidean 1).of_homeomorph e.symm
  · have hfin : Finite (circleHeight ⁻¹' {(0 : ℝ)}) := by
      rw [circleHeight_preimage_zero]
      exact Set.finite_coe_iff.2 (Set.toFinite _)
    obtain ⟨e⟩ := nonempty_homeomorph_euclidean_one (Homeomorph.refl ℝ)
    exact (isFinitaryManifold_fin_prod_euclidean
      (Nat.card (circleHeight ⁻¹' {(0 : ℝ)})) 1).of_homeomorph
      (Homeomorph.prodCongr (Finite.equivFin _).toHomeomorphOfDiscrete e).symm

/-- Example (the circle cut into two arcs).  Let `P` be a property of `1`-manifolds inherited
along embeddings such that a disjoint union has it only if one of the two summands has it.  If
the invariant `P` satisfies ⊗-excision and the circle has the property, then the line has it:
the height function of the circle is a collar-gluing, and its two pieces are open arcs. -/
theorem ofInvariant_euclidean_of_isExcisive_of_addCircle (P : Mfld.{0} 1 → Prop)
    (hP : ∀ ⦃M N : Mfld.{0} 1⦄, (M ⟶ N) → P M → P N)
    (hadd : ∀ M N : Mfld.{0} 1, P ⟨TopCat.of (M ⊕ N), M.2.sum N.2⟩ → P M ∨ P N)
    (h : IsExcisive 1 PropFam.proj.{1} (MfldOp.ofInvariant P hP))
    (hS : P ⟨TopCat.of (AddCircle (1 : ℝ)), isFinitaryManifold_addCircle⟩) :
    P ⟨TopCat.of (EuclideanSpace ℝ (Fin 1)), isFinitaryManifold_euclidean 1⟩ := by
  obtain ⟨hIco, hIoc, hprod⟩ := isFinitaryManifold_circleHeight_preimage
  rcases (isExcisive_ofInvariant_iff_or P hP h.1 hadd).1 h
    ⟨TopCat.of (AddCircle (1 : ℝ)), isFinitaryManifold_addCircle⟩ circleHeight
    isCollarGluing_circleHeight.1 hIco hIoc hprod hS with h1 | h1
  · obtain ⟨e⟩ := nonempty_homeomorph_compl_singleton ((1 / 2 : ℝ) : AddCircle (1 : ℝ))
    let ψ := (Homeomorph.setCongr circleHeight_preimage_Ico).trans e
    exact hP ⟨⟨ψ, ψ.continuous⟩, ψ.isEmbedding⟩ h1
  · obtain ⟨e⟩ := nonempty_homeomorph_compl_singleton (0 : AddCircle (1 : ℝ))
    let ψ := (Homeomorph.setCongr circleHeight_preimage_Ioc).trans e
    exact hP ⟨⟨ψ, ψ.continuous⟩, ψ.isEmbedding⟩ h1

/-- Non-example: the property of admitting no injective continuous real function does not
satisfy ⊗-excision.  The circle has the property; its height function is a collar-gluing with
finitary pieces; but the preimage of a disc-like subset of `[-1, 1]` misses a point of the
circle, and the complement of a point embeds in the line. -/
theorem not_isExcisive_ofInvariant_noInjection :
    ¬ IsExcisive 1 PropFam.proj.{1}
      (MfldOp.ofInvariant (fun M : Mfld.{0} 1 => ¬ ∃ g : C(M, ℝ), Function.Injective g)
        fun _ _ e h ⟨g, hg⟩ => h ⟨g.comp e.1, hg.comp e.2.injective⟩) := by
  intro h
  let S : Mfld.{0} 1 := ⟨TopCat.of (AddCircle (1 : ℝ)), isFinitaryManifold_addCircle⟩
  let f : C(S, ℝ) := circleHeight
  obtain ⟨hIco, hIoc, hprod⟩ := isFinitaryManifold_circleHeight_preimage
  obtain ⟨X, hX⟩ := (isExcisive_ofInvariant_iff _ _ h.1).1 h S f isCollarGluing_circleHeight.1
    hIco hIoc hprod not_exists_injective_addCircle
  obtain ⟨t, ht, htU⟩ : ∃ t ∈ Set.Icc (-1 : ℝ) 1, t ∉ X.down.1 := by
    by_contra hall
    exact DiscLikeIndex.ne_Icc 1 f X (Set.Subset.antisymm X.down.2.1.subset_Icc
      fun t ht => by_contra fun htU => hall ⟨t, ht, htU⟩)
  obtain ⟨p, hp⟩ := exists_circleHeight_eq ht
  obtain ⟨g, hg⟩ := exists_isEmbedding_compl_singleton p
  have hmem : ∀ y : f ⁻¹' X.down.1, (y : AddCircle (1 : ℝ)) ∈ ({p}ᶜ : Set (AddCircle (1 : ℝ))) :=
    fun y hy => htU (by rw [← hp, ← Set.mem_singleton_iff.1 hy]; exact y.2)
  refine hX ⟨⟨fun y => g ⟨y.1, hmem y⟩, g.continuous.comp (by fun_prop)⟩, fun y z hyz => ?_⟩
  exact Subtype.ext (congrArg (fun q : ({p}ᶜ : Set (AddCircle (1 : ℝ))) => q.1)
    (hg.injective hyz))

/-- Non-example among symmetric monoidal functors: with values in truth values, the property
of a `1`-manifold of admitting no injective continuous real function is a symmetric monoidal
functor that does not satisfy ⊗-excision. -/
theorem isSymMonFunctor_and_not_isExcisive_ofInvariant_noInjection :
    IsSymMonFunctor (MfldOp.proj 1) PropFam.proj.{1}
        (MfldOp.ofInvariant (fun M : Mfld.{0} 1 => ¬ ∃ g : C(M, ℝ), Function.Injective g)
          fun _ _ e h ⟨g, hg⟩ => h ⟨g.comp e.1, hg.comp e.2.injective⟩) ∧
      ¬ IsExcisive 1 PropFam.proj.{1}
        (MfldOp.ofInvariant (fun M : Mfld.{0} 1 => ¬ ∃ g : C(M, ℝ), Function.Injective g)
          fun _ _ e h ⟨g, hg⟩ => h ⟨g.comp e.1, hg.comp e.2.injective⟩) :=
  ⟨isSymMonFunctor_ofInvariant_noInjection 1, not_isExcisive_ofInvariant_noInjection⟩

end Circle

section Components

/-- Example with values in sets (the diagram of preimages).  For every collar-gluing `f` of a
manifold `M` with finitary pieces and finitary collar, the functor of connected components
turns the diagram `U ↦ f ⁻¹' U` and its cocone to `M` into a colimit cocone of sets: the
components of `M` are the components of the two pieces, glued along the components of the
collar. -/
theorem isColimit_components_preimageCocone {n : ℕ} {M : Mfld.{u} n} (f : C(M, ℝ))
    (hf : IsCollarGluing n f) (h₁ : IsFinitaryManifold n (f ⁻¹' Set.Ico (-1 : ℝ) 1))
    (h₂ : IsFinitaryManifold n (f ⁻¹' Set.Ioc (-1 : ℝ) 1))
    (h₀ : IsFinitaryManifold n ((f ⁻¹' {(0 : ℝ)}) × ℝ)) :
    Nonempty (Limits.IsColimit ((Mfld.components n).mapCocone (preimageCocone n f))) :=
  nonempty_isColimit_components_preimageCocone f hf h₁ h₂ h₀

/-- Example with a target that is not a poset (`TypeFam.exists_hom_ne`): connected components,
with values in sets and disjoint union as tensor product, satisfy ⊗-excision in every
dimension. -/
theorem isExcisive_components (n : ℕ) : IsExcisive n TypeFam.proj (MfldOp.components n) := by
  refine ⟨isSymMonFunctor_components n, fun M f hf h₁ h₂ h₀ => ?_⟩
  have : Nonempty (DiscLikeIndex n f) := (DiscLikeIndex.exists_eq_empty n f).nonempty
  exact (exists_isColimitCocone_components_iff _).2
    (isColimit_components_preimageCocone f hf h₁ h₂ h₀)

/-- The source's formula, in sets with disjoint union.  There an algebra is a set `C`, a module
over it is a set with a map from `C`, and the relative tensor product of two modules over `C`
is their pushout along `C`.  For a collar-gluing `f` of `M` with finitary pieces, the legs of
the cocone of connected components at the two pieces `f ⁻¹' [-1, 1)` and `f ⁻¹' (-1, 1]`
exhibit the set of components of `M` as the pushout of the sets of components of the two
pieces along the set of components of their intersection, the collar `f ⁻¹' (-1, 1)`. -/
theorem isPushout_components_preimageCocone {n : ℕ} {M : Mfld.{u} n} (f : C(M, ℝ))
    (hf : IsCollarGluing n f) (h₁ : IsFinitaryManifold n (f ⁻¹' Set.Ico (-1 : ℝ) 1))
    (h₂ : IsFinitaryManifold n (f ⁻¹' Set.Ioc (-1 : ℝ) 1)) :
    IsPushout
      (↾(continuous_inclusion (Set.inter_subset_left :
        f ⁻¹' Set.Ico (-1 : ℝ) 1 ∩ f ⁻¹' Set.Ioc (-1 : ℝ) 1 ⊆ _)).connectedComponentsMap)
      (↾(continuous_inclusion (Set.inter_subset_right :
        f ⁻¹' Set.Ico (-1 : ℝ) 1 ∩ f ⁻¹' Set.Ioc (-1 : ℝ) 1 ⊆ _)).connectedComponentsMap)
      (((Mfld.components n).mapCocone (preimageCocone n f)).ι.app
        ⟨⟨Set.Ico (-1 : ℝ) 1, isDiscLike_Ico, h₁⟩⟩)
      (((Mfld.components n).mapCocone (preimageCocone n f)).ι.app
        ⟨⟨Set.Ioc (-1 : ℝ) 1, isDiscLike_Ioc, h₂⟩⟩) := by
  refine isPushout_connectedComponentsMap
    (isOpen_preimage_of_isCollarInterval hf.2.1 (Or.inl ⟨1, by norm_num, le_rfl, rfl⟩))
    (isOpen_preimage_of_isCollarInterval hf.2.1 (Or.inr (Or.inr ⟨-1, le_rfl, by norm_num, rfl⟩)))
    (Set.eq_univ_of_forall fun x => ?_) h₁.exists_isOpen_isPreconnected
    h₂.exists_isOpen_isPreconnected
  rcases lt_or_ge (f x) 1 with h | h
  · exact Or.inl ⟨(hf.2.1 x).1, h⟩
  · exact Or.inr ⟨lt_of_lt_of_le (by norm_num) h, (hf.2.1 x).2⟩

/-- The source's formula, in sets with the cartesian product.  There an algebra is a monoid, a
module over it is a set on which the monoid acts, and the relative tensor product of two
modules is the quotient of their product by the equivalence relation generated by
`(a · c, b) ∼ (a, c · b)`.  Let `f` be a collar-gluing of `M` and `A` a commutative monoid, and
let `X₀`, `X₁`, `X₂` be the objects of the diagram of preimages at the collar `(-1, 1)` and at
the two pieces `[-1, 1)` and `(-1, 1]`.  The legs at `X₁` and `X₂` of the cocone of connected
components exhibit the set `π₀ M →₀ A` of finitely supported functions as the relative tensor
product of the sets `π₀ (f ⁻¹' [-1, 1)) →₀ A` and `π₀ (f ⁻¹' (-1, 1]) →₀ A` over the
commutative monoid `π₀ (f ⁻¹' (-1, 1)) →₀ A`: every element is a sum of pushforwards from the
two pieces, and two pairs have the same sum exactly when they are related by the equivalence
relation generated by moving a function on the collar from one entry to the other.  In the
universe of small sets these are the values of the excisive functor of
`isExcisive_components_free`, in the section `Products` below. -/
theorem isFinsuppRelTensor_components_preimageCocone {n : ℕ} {M : Mfld.{u} n} (f : C(M, ℝ))
    (hf : IsCollarGluing n f) (A : Type u) [AddCommMonoid A] {X₀ X₁ X₂ : DiscLikeIndex n f}
    (h₀ : X₀.down.1 = Set.Ioo (-1 : ℝ) 1) (h₁ : X₁.down.1 = Set.Ico (-1 : ℝ) 1)
    (h₂ : X₂.down.1 = Set.Ioc (-1 : ℝ) 1) (a₁ : X₀ ⟶ X₁) (a₂ : X₀ ⟶ X₂) :
    IsFinsuppRelTensor ((Mfld.components n).map ((preimageFunctor n f).map a₁))
      ((Mfld.components n).map ((preimageFunctor n f).map a₂))
      (((Mfld.components n).mapCocone (preimageCocone n f)).ι.app X₁)
      (((Mfld.components n).mapCocone (preimageCocone n f)).ι.app X₂) A := by
  obtain ⟨⟨U₀, hd₀, hfin₀⟩⟩ := X₀
  obtain ⟨⟨U₁, hd₁, hfin₁⟩⟩ := X₁
  obtain ⟨⟨U₂, hd₂, hfin₂⟩⟩ := X₂
  dsimp only at h₀ h₁ h₂
  subst h₀ h₁ h₂
  have hsub : f ⁻¹' Set.Ioo (-1 : ℝ) 1 ⊆ f ⁻¹' Set.Ico (-1 : ℝ) 1 ∩ f ⁻¹' Set.Ioc (-1 : ℝ) 1 :=
    fun x hx => ⟨⟨hx.1.le, hx.2⟩, ⟨hx.1, hx.2.le⟩⟩
  have he : Function.Surjective (continuous_inclusion hsub).connectedComponentsMap := by
    intro c
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
    exact ⟨ConnectedComponents.mk ⟨z.1, ⟨z.2.2.1, z.2.1.2⟩⟩, rfl⟩
  refine (isFinsuppRelTensor_of_isPushout
    (i₁ := (continuous_subtype_val : Continuous (Subtype.val :
      f ⁻¹' Set.Ico (-1 : ℝ) 1 → M)).connectedComponentsMap)
    (i₂ := (continuous_subtype_val : Continuous (Subtype.val :
      f ⁻¹' Set.Ioc (-1 : ℝ) 1 → M)).connectedComponentsMap)
    (isPushout_components_preimageCocone f hf hfin₁ hfin₂) A).of_surjective he
      (fun c => ?_) (fun c => ?_)
  · exact Quotient.inductionOn c fun z => rfl
  · exact Quotient.inductionOn c fun z => rfl

/-- In sets with the cartesian product the source's formula is not a pushout.  Let `f` be a
real function on `M` with the two values `-1` and `1` only, both taken: a collar-gluing with
empty collar, which cuts `M` into two disjoint non-empty open pieces.  Let `A` be a commutative
monoid with more than one element, and let `X₁`, `X₂` be the objects of the diagram of
preimages at the two pieces `[-1, 1)` and `(-1, 1]`.  Whatever object `X₀` of the diagram is
taken as corner, the sets of finitely supported `A`-valued functions on the components of the
preimage of `X₀`, of the two pieces and of `M` do not form a pushout square of sets: a function
with a non-zero value on a component of each piece comes from neither piece.  With the collar
as corner the same square is a relative tensor product
(`isFinsuppRelTensor_components_preimageCocone`). -/
theorem isCollarGluing_and_not_isPushout_finsupp_components_preimageCocone {n : ℕ}
    {M : Mfld.{u} n} (f : C(M, ℝ)) (h : ∀ z, f z = -1 ∨ f z = 1) {x y : M} (hx : f x = -1)
    (hy : f y = 1) (A : Type u) [AddCommMonoid A] [Nontrivial A] {X₀ X₁ X₂ : DiscLikeIndex n f}
    (h₁ : X₁.down.1 = Set.Ico (-1 : ℝ) 1) (h₂ : X₂.down.1 = Set.Ioc (-1 : ℝ) 1) (a₁ : X₀ ⟶ X₁)
    (a₂ : X₀ ⟶ X₂) :
    IsCollarGluing n f ∧ ¬ IsPushout
      (↾(Finsupp.mapDomain (M := A) ((Mfld.components n).map ((preimageFunctor n f).map a₁))))
      (↾(Finsupp.mapDomain (M := A) ((Mfld.components n).map ((preimageFunctor n f).map a₂))))
      (↾(Finsupp.mapDomain (M := A)
        (((Mfld.components n).mapCocone (preimageCocone n f)).ι.app X₁)))
      (↾(Finsupp.mapDomain (M := A)
        (((Mfld.components n).mapCocone (preimageCocone n f)).ι.app X₂))) := by
  refine ⟨isCollarGluing_of_forall_eq_or n f M.2.isManifold h, fun hpo => ?_⟩
  obtain ⟨⟨U₁, hd₁, hfin₁⟩⟩ := X₁
  obtain ⟨⟨U₂, hd₂, hfin₂⟩⟩ := X₂
  dsimp only at h₁ h₂
  subst h₁ h₂
  obtain ⟨z, hz₁, hz₂⟩ := exists_forall_mapDomain_ne_of_forall_eq_or f h hx hy A
  rcases exists_eq_or_exists_eq_of_isPushout hpo z with ⟨p, hp⟩ | ⟨p, hp⟩
  · exact hz₁ p hp
  · exact hz₂ p hp

/-- The circle `ℝ/ℤ` is connected. -/
theorem connectedSpace_addCircle : ConnectedSpace (AddCircle (1 : ℝ)) :=
  (QuotientAddGroup.mk_surjective).connectedSpace continuous_quotient_mk'

/-- The complement of a point of the circle is connected. -/
theorem connectedSpace_compl_singleton (x : AddCircle (1 : ℝ)) :
    ConnectedSpace ({x}ᶜ : Set (AddCircle (1 : ℝ))) := by
  obtain ⟨e⟩ := nonempty_homeomorph_compl_singleton x
  exact e.symm.surjective.connectedSpace e.symm.continuous

/-- The connected components of the product of a finite Hausdorff space `F` with the line
correspond to the points of `F`. -/
theorem card_connectedComponents_prod_real (F : Type*) [TopologicalSpace F] [T2Space F]
    [Finite F] : Nat.card (ConnectedComponents (F × ℝ)) = Nat.card F := by
  have hq : Continuous (Prod.fst : F × ℝ → F) := continuous_fst
  refine Nat.card_congr (Equiv.ofBijective hq.connectedComponentsLift ⟨?_, fun m => ?_⟩)
  · intro a b hab
    obtain ⟨⟨m, t⟩, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨⟨m', t'⟩, rfl⟩ := ConnectedComponents.surjective_coe b
    obtain rfl : m = m' := hab
    have hpre : IsPreconnected (Set.range fun s : ℝ => (m, s)) :=
      isPreconnected_range (by fun_prop)
    exact ConnectedComponents.coe_eq_coe'.2
      (hpre.subset_connectedComponent ⟨t', rfl⟩ ⟨t, rfl⟩)
  · exact ⟨ConnectedComponents.mk (m, 0), rfl⟩

/-- Values on the circle cut into two arcs.  The circle has one component, each of the two
arcs has one component, and the collar, two points times the line, has two.  So the set of
components of the circle is the union of two one-point sets glued along a two-point set, the
relative tensor product of the source in sets with disjoint union; their disjoint union,
which forgets the collar, would have two points. -/
theorem card_connectedComponents_circle :
    Nat.card (ConnectedComponents (AddCircle (1 : ℝ))) = 1 ∧
      Nat.card (ConnectedComponents (circleHeight ⁻¹' Set.Ico (-1 : ℝ) 1)) = 1 ∧
      Nat.card (ConnectedComponents (circleHeight ⁻¹' Set.Ioc (-1 : ℝ) 1)) = 1 ∧
      Nat.card (ConnectedComponents ((circleHeight ⁻¹' {(0 : ℝ)}) × ℝ)) = 2 := by
  have := connectedSpace_addCircle
  refine ⟨Nat.card_eq_one_iff_unique.2 ⟨inferInstance, inferInstance⟩, ?_, ?_, ?_⟩
  · rw [circleHeight_preimage_Ico]
    have := connectedSpace_compl_singleton ((1 / 2 : ℝ) : AddCircle (1 : ℝ))
    exact Nat.card_eq_one_iff_unique.2 ⟨inferInstance, inferInstance⟩
  · rw [circleHeight_preimage_Ioc]
    have := connectedSpace_compl_singleton (0 : AddCircle (1 : ℝ))
    exact Nat.card_eq_one_iff_unique.2 ⟨inferInstance, inferInstance⟩
  · have : Finite (circleHeight ⁻¹' {(0 : ℝ)}) := by
      rw [circleHeight_preimage_zero]
      exact Set.finite_coe_iff.2 (Set.toFinite _)
    rw [card_connectedComponents_prod_real, circleHeight_preimage_zero, Nat.card_coe_set_eq,
      Set.ncard_pair]
    have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
    rw [Ne, AddCircle.coe_eq_coe_iff_of_mem_Ico (a := -1 / 2) (by constructor <;> norm_num)
      (by constructor <;> norm_num)]
    norm_num

end Components

section Products

/-- Example with values in sets and the cartesian product (the diagram of preimages).  For a
commutative monoid `A` and every collar-gluing `f` of a manifold `M` with finitary pieces and
finitary collar, the sets `π₀ (f ⁻¹' U) →₀ A` of finitely supported functions from the
connected components of the preimages of the disc-like sets `U` to `A`, with the maps that add
the values along the fibres, have the set `π₀ M →₀ A` as their colimit.  This colimit is the
relative tensor product of the values on the two pieces over the value on the collar, a
quotient of their product (`isFinsuppRelTensor_components_preimageCocone`); it is not the
pushout of the sets of the two pieces
(`isCollarGluing_and_not_isPushout_finsupp_components_preimageCocone`). -/
theorem isColimit_finsupp_components_preimageCocone (A : Type) [AddCommMonoid A] {n : ℕ}
    {M : Mfld.{0} n} (f : C(M, ℝ)) (hf : IsCollarGluing n f)
    (h₁ : IsFinitaryManifold n (f ⁻¹' Set.Ico (-1 : ℝ) 1))
    (h₂ : IsFinitaryManifold n (f ⁻¹' Set.Ioc (-1 : ℝ) 1))
    (h₀ : IsFinitaryManifold n ((f ⁻¹' {(0 : ℝ)}) × ℝ)) :
    Nonempty (Limits.IsColimit ((finsuppFunctor A).mapCocone
      ((Mfld.components n).mapCocone (preimageCocone n f)))) :=
  haveI : T2Space M := M.2.t2Space
  nonempty_isColimit_finsupp_components_preimageCocone (f := f) A hf.2.1
    (fun hU => hf.isFinitaryManifold_preimage_of_isDiscLike h₁ h₂ h₀ hU)
    (fun X => X.down.2.1.subset_Icc) (DiscLikeIndex.ne_Icc n f)
    hf.bijective_connectedComponentsMap_Ico hf.bijective_connectedComponentsMap_Ioc
    hf.bijective_connectedComponentsMap_Ioo

/-- Example with a target whose tensor product is not the coproduct and which is not thin: for
every commutative monoid `A`, the map `M ↦ (π₀ M →₀ A)` with values in sets, with the cartesian
product as tensor product, satisfies ⊗-excision in every dimension.  It sends the disjoint
union of two manifolds to the product of their values, and an embedding to the map that adds
the values along the fibres of the map of connected components. -/
theorem isExcisive_components_free (n : ℕ) (A : Type) [AddCommMonoid A] :
    IsExcisive n TypeProd.proj (MfldOp.components n ≫ nerveMap (TypeProd.free A)) := by
  refine ⟨isSymMonFunctor_components_comp_nerveMap_free n A, fun M f hf h₁ h₂ h₀ => ?_⟩
  have : Nonempty (DiscLikeIndex n f) := (DiscLikeIndex.exists_eq_empty n f).nonempty
  exact (exists_isColimitCocone_components_comp_nerveMap_free_iff A _).2
    (isColimit_finsupp_components_preimageCocone A f hf h₁ h₂ h₀)

/-- Property, with values in sets and the cartesian product: a map that satisfies ⊗-excision
sends a disjoint union to a product.  If `F` takes the values `X` and `Y` on two manifolds `M`
and `N` and the value `Z` on their disjoint union, then `Z` is in bijection with `X × Y`: the
tensor product of the target, and not its coproduct, computes the value on `M ⊔ N`. -/
theorem IsExcisive.nonempty_prod_equiv_of_app_pt_sum {n : ℕ} {F : MfldOp.{0} n ⟶ nerve TypeProd}
    (h : IsExcisive n TypeProd.proj F) (M N : Mfld.{0} n) {X Y Z : Type}
    (hX : F.app _ (MfldOp.pt M) = nerveEquiv.symm (TypeProd.single.obj X))
    (hY : F.app _ (MfldOp.pt N) = nerveEquiv.symm (TypeProd.single.obj Y))
    (hZ : F.app _ (MfldOp.pt ⟨TopCat.of (M ⊕ N), M.2.sum N.2⟩) =
      nerveEquiv.symm (TypeProd.single.obj Z)) : Nonempty (X × Y ≃ Z) := by
  obtain ⟨e, e₁, e₂, he, he₁, he₂, h1, h2, hp, hp₁, hp₂, h0, h0₁, h0₂⟩ :=
    h.isTensorProductOf_app_pt_sum M N
  exact TypeProd.nonempty_prod_equiv_of_isCoCartesianEdge e e₁ e₂ he he₁ he₂ h1 h2 hp hp₁ hp₂
    (h0.trans hZ) (h0₁.trans hX) (h0₂.trans hY)

/-- Property, with values in sets and the cartesian product: a map that satisfies ⊗-excision
sends an empty manifold to a set with exactly one element, the unit of the cartesian
product. -/
theorem IsExcisive.nonempty_equiv_punit_of_app_pt_of_isEmpty {n : ℕ}
    {F : MfldOp.{0} n ⟶ nerve TypeProd} (h : IsExcisive n TypeProd.proj F) (M : Mfld.{0} n)
    [IsEmpty M] {Z : Type}
    (hZ : F.app _ (MfldOp.pt M) = nerveEquiv.symm (TypeProd.single.obj Z)) :
    Nonempty (Z ≃ PUnit.{1}) := by
  obtain ⟨e, he, h0, h1⟩ := h.exists_isCoCartesianEdge_app_pt_of_isEmpty M
  exact TypeProd.nonempty_equiv_punit_of_isCoCartesianEdge e he (h0.trans hZ) h1

/-- Non-example, with values in sets and the cartesian product: a map that sends the empty
manifold to a set with two elements does not satisfy ⊗-excision, whatever its other values
are. -/
theorem not_isExcisive_of_app_pt_empty_eq_single_bool {n : ℕ} {F : MfldOp.{0} n ⟶ nerve TypeProd}
    (hF : F.app _ (MfldOp.pt ⟨TopCat.of PEmpty, isFinitaryManifold_of_isEmpty n PEmpty⟩) =
      nerveEquiv.symm (TypeProd.single.obj Bool)) : ¬ IsExcisive n TypeProd.proj F := by
  intro h
  have hM : IsEmpty (⟨TopCat.of PEmpty, isFinitaryManifold_of_isEmpty n PEmpty⟩ : Mfld.{0} n) :=
    inferInstanceAs (IsEmpty PEmpty)
  obtain ⟨e⟩ := h.nonempty_equiv_punit_of_app_pt_of_isEmpty _ hF
  exact absurd (e.injective (Subsingleton.elim (e true) (e false))) (by decide)

/-- Value, from ⊗-excision: for a commutative monoid `A`, the finitely supported functions on
the connected components of a disjoint union `M ⊔ N` are in bijection with the pairs of such
functions on the components of `M` and of `N`. -/
theorem nonempty_prod_finsupp_components_equiv_sum (n : ℕ) (A : Type) [AddCommMonoid A]
    (M N : Mfld.{0} n) :
    Nonempty ((ConnectedComponents M →₀ A) × (ConnectedComponents N →₀ A) ≃
      (ConnectedComponents (M ⊕ N) →₀ A)) :=
  (isExcisive_components_free n A).nonempty_prod_equiv_of_app_pt_sum M N
    (components_comp_nerveMap_free_app_pt n A M) (components_comp_nerveMap_free_app_pt n A N)
    (components_comp_nerveMap_free_app_pt n A ⟨TopCat.of (M ⊕ N), M.2.sum N.2⟩)

/-- Value, from ⊗-excision: for a commutative monoid `A`, the only finitely supported function
on the connected components of an empty manifold is zero. -/
theorem nonempty_finsupp_components_equiv_punit_of_isEmpty (n : ℕ) (A : Type) [AddCommMonoid A]
    (M : Mfld.{0} n) [IsEmpty M] : Nonempty ((ConnectedComponents M →₀ A) ≃ PUnit.{1}) :=
  (isExcisive_components_free n A).nonempty_equiv_punit_of_app_pt_of_isEmpty M
    (components_comp_nerveMap_free_app_pt n A M)

/-- Non-example, why the disjoint unions of intervals are in the diagram of ⊗-excision: over
the connected disc-like sets alone, the single basic subintervals, the colimit is a pushout of
the values on the two pieces over the value on the collar, not their relative tensor product.
Let `A` be a non-trivial commutative monoid and take the two-point manifold with the
collar-gluing that cuts it into its points.  The functor `M ↦ (π₀ M →₀ A)` with values in
sets with the cartesian product satisfies ⊗-excision (`isExcisive_components_free`), and its
value on the two-point manifold is `A × A`; but its cocone restricted to the single basic
subintervals is not a colimit cocone of the underlying ∞-category: the values there are `A`
over each end and a point over the empty collar, their pushout is two copies of `A` joined at
zero, and no pair with two non-zero entries is reached. -/
theorem isCollarGluing_twoPointsCut_and_not_exists_isColimitCocone_connected (A : Type)
    [AddCommMonoid A] [Nontrivial A] :
    IsCollarGluing 0 twoPointsCut ∧
      ¬ ∃ (h : nerve (connectedIndex 0 twoPointsCut).FullSubcategory ⊗ Δ[1] ⟶
            (underlying TypeProd.proj : SSet.{1}))
          (x : (underlying TypeProd.proj : SSet.{1}) _⦋0⦌),
          h ≫ (underlying TypeProd.proj).ι =
            nerveCocone ((preimageCocone 0 twoPointsCut).whisker
              (connectedIndex 0 twoPointsCut).ι) ≫
              MfldOp.ofNerve 0 ≫ MfldOp.components 0 ≫ nerveMap (TypeProd.free A) ∧
            IsColimitCocone h x := by
  refine ⟨isCollarGluing_twoPointsCut, fun hex => ?_⟩
  have := nonempty_connectedIndex_twoPointsCut
  obtain ⟨hc⟩ := (exists_isColimitCocone_components_comp_nerveMap_free_iff A _).1 hex
  exact (isEmpty_isColimit_finsupp_components_connected A).false hc

end Products

end FactorizationHomology
