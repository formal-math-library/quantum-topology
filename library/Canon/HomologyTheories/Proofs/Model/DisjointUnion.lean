/-
Empty manifolds and disjoint unions in the topological category of finitary manifolds.
-/
import Canon.FactorizationHomology.Models.Push
import Canon.HomologyTheories.Proofs.Model.Category
import Canon.Lemmas.FactorizationHomology.SumTopology
import Canon.Lemmas.InfinityCat.DisjointUnion

/-!
# Disjoint unions of manifolds

Embeddings with pairwise disjoint images that cover their target exhibit it as a disjoint union
of their sources in the category of finitary `n`-manifolds.  This category has an empty object
and binary disjoint unions, and the disjoint unions of disks are closed under these.

* `HomologyTheories.isInducing_comp_of_cover`: the compact-open topology on the maps out of a
  space covered by finitely many closed pieces is induced by the restrictions to the pieces.
* `HomologyTheories.MfldCat.isDisjointUnion_of_cover`: the criterion.
* `HomologyTheories.MfldCat.exists_empty`, `HomologyTheories.MfldCat.exists_sum`,
  `HomologyTheories.MfldCat.exists_sum_of_isDiskUnion`.
-/

universe u

open CategoryTheory Set Topology FactorizationHomology InfinityCat

noncomputable section

namespace HomologyTheories

/-- When finitely many closed embeddings cover a space `W`, the compact-open topology on the
continuous maps out of `W` is induced by their restrictions along the embeddings. -/
theorem isInducing_comp_of_cover {ι : Type*} [Finite ι] {W Z : Type*} {X : ι → Type*}
    [TopologicalSpace W] [TopologicalSpace Z] [∀ i, TopologicalSpace (X i)]
    (a : ∀ i, C(X i, W)) (ha : ∀ i, IsClosedEmbedding (a i)) (hc : ⋃ i, range (a i) = univ) :
    IsInducing fun (g : C(W, Z)) (i : ι) => g.comp (a i) := by
  refine ⟨le_antisymm (continuous_iff_le_induced.1
    (continuous_pi fun i => ContinuousMap.continuous_precomp (a i))) ?_⟩
  rw [ContinuousMap.compactOpen_eq]
  refine le_generateFrom ?_
  rintro _ ⟨K, hK, U, hU, rfl⟩
  change IsOpen[TopologicalSpace.induced (fun (g : C(W, Z)) (i : ι) => g.comp (a i))
    Pi.topologicalSpace] {g : C(W, Z) | MapsTo g K U}
  have h : {g : C(W, Z) | MapsTo g K U} = (fun (g : C(W, Z)) (i : ι) => g.comp (a i)) ⁻¹'
      (⋂ i, (fun F : ∀ i, C(X i, Z) => F i) ⁻¹' {g | MapsTo g (a i ⁻¹' K) U}) := by
    ext g
    refine ⟨fun hg => mem_iInter.2 fun i x hx => hg hx, fun hg w hw => ?_⟩
    obtain ⟨i, x, rfl⟩ := mem_iUnion.1 (hc.symm ▸ mem_univ w : w ∈ ⋃ i, range (a i))
    exact mem_iInter.1 hg i hw
  rw [h]
  exact isOpen_induced (isOpen_iInter_of_finite fun i =>
    (ContinuousMap.isOpen_setOfPred_mapsTo ((ha i).isCompact_preimage hK) hU).preimage
      (continuous_apply i))

/-- The disjoint union of `a` and `b` copies of a space is `a + b` copies of it. -/
theorem nonempty_homeomorph_fin_prod_sum {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {a b : ℕ} (φ : X ≃ₜ Fin a × Z)
    (ψ : Y ≃ₜ Fin b × Z) : Nonempty ((X ⊕ Y) ≃ₜ Fin (a + b) × Z) :=
  ⟨(φ.sumCongr ψ).trans (Homeomorph.sumProdDistrib.symm.trans
    (finSumFinEquiv.toHomeomorphOfDiscrete.prodCongr (Homeomorph.refl Z)))⟩

namespace MfldCat

variable {n : ℕ}

/-- The disjoint union of two finitary manifolds. -/
def sum (A B : MfldCat.{u} n) : MfldCat.{u} n :=
  ⟨TopCat.of ((A : Type u) ⊕ (B : Type u)), IsFinitaryManifold.sum A.2 B.2⟩

/-- The inclusion of the left summand. -/
def sumInl (A B : MfldCat.{u} n) : A ⟶ A.sum B :=
  homOfInjective (M := A) (N := A.sum B) ⟨Sum.inl, continuous_inl⟩ Sum.inl_injective

/-- The inclusion of the right summand. -/
def sumInr (A B : MfldCat.{u} n) : B ⟶ A.sum B :=
  homOfInjective (M := B) (N := A.sum B) ⟨Sum.inr, continuous_inr⟩ Sum.inr_injective

/-- An empty manifold has exactly one embedding in every manifold. -/
theorem nonempty_unique_hom_of_isEmpty (M Z : MfldCat.{u} n) [IsEmpty M] :
    Nonempty (Unique (M ⟶ Z)) :=
  ⟨{ default := ⟨⟨fun x => isEmptyElim x, continuous_of_discreteTopology⟩,
      IsEmbedding.of_subsingleton _⟩
     uniq := fun _ => Hom.ext fun x => isEmptyElim x }⟩

/-- Embeddings with pairwise disjoint images that cover a finitary manifold exhibit it as a
disjoint union of their sources. -/
theorem isDisjointUnion_of_cover {ι : Type} [Finite ι] {M : ι → MfldCat.{u} n}
    {S : MfldCat.{u} n}
    (k : ∀ i, M i ⟶ S) (hd : Pairwise fun i j => Disjoint (range (k i).1) (range (k j).1))
    (hc : ⋃ i, range (k i).1 = univ) : IsDisjointUnion (forget n) M S k := by
  have hcl : ∀ i, IsClosedEmbedding (k i).1 := fun i => by
    refine ⟨(k i).2, ?_⟩
    have he : range (k i).1 = (⋃ j ∈ {j | j ≠ i}, range (k j).1)ᶜ := by
      ext x
      refine ⟨fun hx hx' => ?_, fun hx => ?_⟩
      · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx'
        exact disjoint_left.1 (hd hj) hxj hx
      · obtain ⟨j, hj⟩ := mem_iUnion.1 (hc.symm ▸ mem_univ x : x ∈ ⋃ j, range (k j).1)
        by_cases hji : j = i
        · exact hji ▸ hj
        · exact absurd (mem_iUnion₂.2 ⟨j, hji, hj⟩) hx
    rw [he]
    exact (isOpen_biUnion fun j _ => (Hom.isOpenEmbedding (k j)).isOpen_range).isClosed_compl
  have hc' : ∀ x, ∃ i y, (k i).1 y = x := fun x =>
    mem_iUnion.1 (hc.symm ▸ mem_univ x : x ∈ ⋃ i, range (k i).1)
  refine ⟨fun i => (k i).2.injective, hd, hc, fun Z => ?_, fun Z f hf hfd => ?_⟩
  · have hφ : Continuous fun (g : S ⟶ Z) (i : ι) => k i ≫ g :=
      continuous_pi fun i =>
        (continuous_comp _ _ _).comp (continuous_const.prodMk continuous_id)
    refine ⟨IsInducing.of_comp hφ (continuous_pi fun i =>
      (continuous_val (M i) Z).comp (continuous_apply i))
      ((isInducing_comp_of_cover (fun i => (k i).1) hcl hc).comp ⟨rfl⟩), fun g g' h => ?_⟩
    refine Hom.ext fun x => ?_
    obtain ⟨i, y, rfl⟩ := hc' x
    exact congrArg (fun u => u.1 y) (congrFun h i)
  · let e : (Σ i, (M i : Type u)) ≃ₜ (S : Type u) :=
      (Equiv.ofBijective (fun p : Σ i, (M i : Type u) => (k p.1).1 p.2) ⟨by
          rintro ⟨i, x⟩ ⟨j, y⟩ h
          obtain rfl : i = j := by
            by_contra hij
            exact disjoint_left.1 (hd hij) ⟨x, rfl⟩ ⟨y, h.symm⟩
          exact congrArg (Sigma.mk i) ((k i).2.injective h),
        fun x => let ⟨i, y, h⟩ := hc' x; ⟨⟨i, y⟩, h⟩⟩).toHomeomorphOfContinuousOpen
        (continuous_sigma fun i => (k i).1.continuous)
        (isOpenMap_sigma.2 fun i => (Hom.isOpenEmbedding (k i)).isOpenMap)
    let h₀ : C(S, Z) := ⟨fun x => (f (e.symm x).1).1 (e.symm x).2,
      (continuous_sigma (f := fun p : Σ i, (M i : Type u) => (f p.1).1 p.2)
        fun i => (f i).1.continuous).comp e.symm.continuous⟩
    have key : ∀ p, h₀ (e p) = (f p.1).1 p.2 := fun p =>
      congrArg (fun q : Σ i, (M i : Type u) => (f q.1).1 q.2) (e.symm_apply_apply p)
    refine ⟨homOfInjective h₀ fun x y h => e.symm.injective ?_,
      fun i => Hom.ext fun x => key ⟨i, x⟩⟩
    obtain ⟨⟨i, a⟩, rfl⟩ := e.surjective x
    obtain ⟨⟨j, b⟩, rfl⟩ := e.surjective y
    rw [key, key] at h
    obtain rfl : i = j := by
      by_contra hij
      exact disjoint_left.1 (hfd hij) ⟨a, rfl⟩ ⟨b, h.symm⟩
    rw [show a = b from hf i h]

/-- The disjoint union of two manifolds is one in the sense of the operadic nerve. -/
theorem isBinaryDisjointUnion_sum (A B : MfldCat.{u} n) :
    IsBinaryDisjointUnion (forget n) A B (A.sum B) (A.sumInl B) (A.sumInr B) := by
  refine ⟨⟨(A.sumInl B).2.injective, (A.sumInr B).2.injective⟩,
    isCompl_range_inl_range_inr.disjoint, range_inl_union_range_inr, fun Z => ?_,
    fun Z f g hf hg hfg => ?_⟩
  · have hφ : Continuous fun k : A.sum B ⟶ Z => (A.sumInl B ≫ k, A.sumInr B ≫ k) :=
      ((continuous_comp _ _ _).comp (continuous_const.prodMk continuous_id)).prodMk
        ((continuous_comp _ _ _).comp (continuous_const.prodMk continuous_id))
    refine ⟨IsInducing.of_comp hφ ((continuous_val A Z).prodMap (continuous_val B Z))
      ((isInducing_comp_inl_inr (A : Type u) (B : Type u) (Z : Type u)).comp ⟨rfl⟩),
      fun k k' h => Hom.ext ?_⟩
    rintro (x | y)
    · exact congrArg (fun u => u.1 x) (congrArg Prod.fst h)
    · exact congrArg (fun u => u.1 y) (congrArg Prod.snd h)
  · exact ⟨homOfInjective (M := A.sum B) ⟨Sum.elim f.1 g.1,
      f.1.continuous.sumElim g.1.continuous⟩
      (Function.Injective.sumElim hf hg fun a b h => disjoint_left.1 hfg ⟨a, rfl⟩ ⟨b, h.symm⟩),
      Hom.ext fun _ => rfl, Hom.ext fun _ => rfl⟩

/-- There is an empty finitary manifold; it has exactly one embedding in every other one, and it
is a disjoint union of no disks. -/
theorem exists_empty (n : ℕ) :
    ∃ S₀ : MfldCat.{u} n, S₀.IsDiskUnion ∧ IsEmpty ((forget n).obj S₀) ∧
      ∀ Z : MfldCat.{u} n, Nonempty (Unique (S₀ ⟶ Z)) :=
  let S₀ : MfldCat.{u} n := ⟨TopCat.of PEmpty.{u + 1}, isFinitaryManifold_pempty n⟩
  have : IsEmpty S₀ := inferInstanceAs (IsEmpty PEmpty)
  ⟨S₀, ⟨0, ⟨Homeomorph.empty⟩⟩, this, fun Z => nonempty_unique_hom_of_isEmpty S₀ Z⟩

/-- Two finitary manifolds have a disjoint union. -/
theorem exists_sum (A B : MfldCat.{u} n) :
    ∃ (S : MfldCat.{u} n) (inl : A ⟶ S) (inr : B ⟶ S),
      IsBinaryDisjointUnion (forget n) A B S inl inr :=
  ⟨_, _, _, isBinaryDisjointUnion_sum A B⟩

/-- Two disjoint unions of disks have a disjoint union, which is a disjoint union of disks. -/
theorem exists_sum_of_isDiskUnion (A B : MfldCat.{u} n) (hA : A.IsDiskUnion)
    (hB : B.IsDiskUnion) :
    ∃ (S : MfldCat.{u} n) (inl : A ⟶ S) (inr : B ⟶ S), S.IsDiskUnion ∧
      IsBinaryDisjointUnion (forget n) A B S inl inr :=
  let ⟨a, ⟨φ⟩⟩ := hA
  let ⟨b, ⟨ψ⟩⟩ := hB
  ⟨_, _, _, ⟨a + b, nonempty_homeomorph_fin_prod_sum φ ψ⟩, isBinaryDisjointUnion_sum A B⟩

end MfldCat

end HomologyTheories

end
