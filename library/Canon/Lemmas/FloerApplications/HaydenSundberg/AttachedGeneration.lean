/-
First homology of a set with bores attached.
-/
import Canon.Lemmas.SingularHomology.AcyclicUnion
import Canon.Lemmas.SingularHomology.MayerVietorisNaturality
import Canon.Lemmas.SingularHomology.ZerothHomologyMap

/-!
# Generators for bores attached to a set

Let `A` and `B` be open, `B` without first homology, every bore (component of `B`) having two feet
in `A`, and let an open set `K` inside `A ∪ B` pass through the bores along finitely many strands.
Suppose that for each bore an integral combination of the strands passes it once and every other
bore zero times in total and closes up along the parts of `K` in `A`.  The classes of `A` and of
`K` then generate the first homology of `A ∪ B`: this is Mayer-Vietoris, the connecting morphism
of `K` already having all the values of that of `A ∪ B`.

## Main results

* `FarFloer.HaydenSundberg.exists_add_eq_of_passages`.
-/

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Set SingularHomology

noncomputable section

namespace FarFloer.HaydenSundberg

/-- The integers as a coefficient module. -/
private abbrev Z₀ : ModuleCat.{0} ℤ :=
  ModuleCat.of ℤ (ULift.{0} ℤ)

/-- Singular homology with integral coefficients. -/
private abbrev Hom' (n : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} ℤ :=
  (singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj Z₀

variable {S : Type} [TopologicalSpace S]

/-- The class of a point in zeroth homology. -/
private def pointClass {W : Set S} (x : S) (hx : x ∈ W) : (Hom' 0).obj (TopCat.of W) :=
  (singularHomologyZeroLinearEquiv Z₀ W).symm
    (Finsupp.single (ZerothHomotopy.mk ⟨x, hx⟩) (ULift.up 1))

private theorem map_pointClass {W W' : Set S} (h : W ⊆ W') {x : S} (hx : x ∈ W) :
    ((Hom' 0).map (subspaceInclusion h)).hom (pointClass x hx) = pointClass x (h hx) :=
  singularHomologyZeroLinearEquiv_symm_single_map Z₀
    (⟨Set.inclusion h, continuous_inclusion h⟩ : C(W, W')) ⟨x, hx⟩ (ULift.up 1)

private theorem pointClass_congr {W : Set S} {x y : S} (h : JoinedIn W x y) :
    pointClass x h.source_mem = pointClass y h.target_mem :=
  congrArg (fun c => (singularHomologyZeroLinearEquiv Z₀ W).symm
    (Finsupp.single c (ULift.up 1))) (Quotient.sound h.joined_subtype)

private theorem sum_zsmul_fibres {M : Type*} [AddCommGroup M] {σ L : Type*} [Fintype σ]
    [Fintype L] [DecidableEq L] (f : σ → L) (w : σ → ℤ) (r : L → M) :
    ∑ s, w s • r (f s) = ∑ l, (∑ s, (if f s = l then w s else 0)) • r l := by
  simp only [Finset.sum_smul, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  simp

/-- **The classes of a set and of loops through its bores generate.**  The strand `σ` of `K` runs
in the bore `bore σ` from the foot of `pre` to that of `post`; `src σ`, `tgt σ` are the labels of
the parts of `K` in `A` at its two ends; `w j` are the weights of the strands for the bore `j`. -/
theorem exists_add_eq_of_passages {A B K : Set S}
    (hA : IsOpen A) (hB : IsOpen B) (hK : IsOpen K) (hKU : K ⊆ A ∪ B)
    (hB₁ : Subsingleton ((Hom' 1).obj (TopCat.of B)))
    {ι σ L : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [Fintype L] [DecidableEq L]
    (pre post : ι → S) (hfeet : ∀ i, JoinedIn B (pre i) (post i))
    (hsep : ∀ i j, JoinedIn B (pre i) (pre j) → i = j)
    (hcover : ∀ x ∈ A ∩ B, ∃ i, JoinedIn (A ∩ B) x (pre i) ∨ JoinedIn (A ∩ B) x (post i))
    (bore : σ → ι) (p q : σ → S)
    (hp : ∀ s, p s ∈ K ∧ JoinedIn (A ∩ B) (p s) (pre (bore s)))
    (hq : ∀ s, q s ∈ K ∧ JoinedIn (A ∩ B) (q s) (post (bore s)))
    (hstrand : ∀ s, JoinedIn (K ∩ B) (p s) (q s))
    (rep : L → S) (src tgt : σ → L) (hsrc : ∀ s, JoinedIn (K ∩ A) (p s) (rep (src s)))
    (htgt : ∀ s, JoinedIn (K ∩ A) (q s) (rep (tgt s)))
    (w : ι → σ → ℤ)
    (hcount : ∀ i j, ∑ s, (if bore s = i then w j s else 0) = if i = j then 1 else 0)
    (hclose : ∀ j l, ∑ s, (if src s = l then w j s else 0) = ∑ s, (if tgt s = l then w j s else 0))
    (x : (Hom' 1).obj (TopCat.of ↥(A ∪ B))) :
    ∃ a b, ((Hom' 1).map (subspaceInclusion (subset_union_left : A ⊆ A ∪ B))).hom a +
      ((Hom' 1).map (subspaceInclusion hKU)).hom b = x := by
  classical
  let W := A ∩ B
  let C := (K ∩ A) ∩ (K ∩ B)
  have hCW : C ⊆ W := fun y hy => ⟨hy.1.2, hy.2.2⟩
  have hU : (K ∩ A) ∪ (K ∩ B) ⊆ A ∪ B := union_subset_union inter_subset_right inter_subset_right
  have hUK : (K ∩ A) ∪ (K ∩ B) ⊆ K := union_subset inter_subset_left inter_subset_left
  have hpC : ∀ s, p s ∈ C := fun s => ⟨(hsrc s).source_mem, (hstrand s).source_mem⟩
  have hqC : ∀ s, q s ∈ C := fun s => ⟨(htgt s).source_mem, (hstrand s).target_mem⟩
  let δ := unionMayerVietorisδ Z₀ A B hA hB 0
  let δK := unionMayerVietorisδ Z₀ (K ∩ A) (K ∩ B) (hK.inter hA) (hK.inter hB) 0
  -- a foot that meets `A`
  let u : ι → (Hom' 0).obj (TopCat.of W) := fun i =>
    if h : pre i ∈ W then pointClass (pre i) h else 0
  let v : ι → (Hom' 0).obj (TopCat.of W) := fun i =>
    if h : post i ∈ W then pointClass (post i) h else 0
  -- every class of the overlap is a combination of the feet
  have hspan : ∀ y : (Hom' 0).obj (TopCat.of W), ∃ c d : ι → ℤ,
      y = ∑ i, (c i • u i + d i • v i) := fun y => by
    obtain ⟨f, rfl⟩ := (singularHomologyZeroLinearEquiv Z₀ W).symm.surjective y
    induction f using Finsupp.induction_linear with
    | zero => exact ⟨0, 0, by simp⟩
    | add f g hf hg =>
      obtain ⟨c, d, hf⟩ := hf
      obtain ⟨c', d', hg⟩ := hg
      refine ⟨c + c', d + d', ?_⟩
      rw [map_add, hf, hg, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Pi.add_apply, Pi.add_apply, add_zsmul, add_zsmul]
        exact add_add_add_comm _ _ _ _
    | single k a =>
      obtain ⟨z, rfl⟩ := ZerothHomotopy.mk_surjective k
      have ha : (singularHomologyZeroLinearEquiv Z₀ W).symm
          (Finsupp.single (ZerothHomotopy.mk z) a) = a.down • pointClass z.1 z.2 := by
        rw [pointClass, ← map_zsmul, Finsupp.smul_single]
        congr 2
        exact ULift.ext _ _ (by simp)
      obtain ⟨i, hi | hi⟩ := hcover z z.2
      · refine ⟨Pi.single i a.down, 0, ?_⟩
        rw [ha, pointClass_congr hi, Finset.sum_eq_single i
          (fun j _ hji => by simp [Pi.single_eq_of_ne hji]) (by simp)]
        simp [u, dif_pos (show pre i ∈ W from hi.target_mem)]
      · refine ⟨0, Pi.single i a.down, ?_⟩
        rw [ha, pointClass_congr hi, Finset.sum_eq_single i
          (fun j _ hji => by simp [Pi.single_eq_of_ne hji]) (by simp)]
        simp [v, dif_pos (show post i ∈ W from hi.target_mem)]
  -- a bore that a weighted strand passes has both feet in `A`
  have hne : ∀ i, ∃ s, bore s = i := fun i => by
    by_contra hn
    have := hcount i i
    rw [Finset.sum_eq_zero (fun s _ => if_neg fun h => hn ⟨s, h⟩), if_pos rfl] at this
    exact zero_ne_one this
  have hpre : ∀ i, pre i ∈ W := fun i => by
    obtain ⟨s, rfl⟩ := hne i
    exact (hp s).2.target_mem
  have hpost : ∀ i, post i ∈ W := fun i => by
    obtain ⟨s, rfl⟩ := hne i
    exact (hq s).2.target_mem
  have hpreB : ∀ i, pre i ∈ B := fun i => (hfeet i).source_mem
  have hmk : ∀ {i j}, ZerothHomotopy.mk (⟨pre i, hpreB i⟩ : B) =
      ZerothHomotopy.mk ⟨pre j, hpreB j⟩ → i = j := fun {i j} h => by
    have hJ : Joined (⟨pre i, hpreB i⟩ : B) ⟨pre j, hpreB j⟩ := Quotient.exact h
    exact hsep i j ((joinedIn_iff_joined (hpreB i) (hpreB j)).2 hJ)
  obtain ⟨c, d, hcd⟩ := hspan (δ.hom x)
  -- in `B` the value vanishes, so the feet of a bore appear with opposite signs
  have hsum : ∀ i, c i + d i = 0 := by
    have h0 : ((Hom' 0).map (subspaceInclusion (inter_subset_right : W ⊆ B))).hom (δ.hom x) =
        0 := by
      have h := congrArg (fun φ => CategoryStruct.comp φ biprod.snd)
        (unionMayerVietorisδ_comp_lift Z₀ A B hA hB 0)
      simp only [Category.assoc, biprod.lift_snd, zero_comp] at h
      rw [← ModuleCat.comp_apply]
      exact congrArg (fun φ => φ.hom x) h
    rw [hcd, map_sum] at h0
    have h1 : ∑ i, Finsupp.single (ZerothHomotopy.mk (⟨pre i, hpreB i⟩ : B))
        (ULift.up (c i + d i) : ULift.{0} ℤ) = 0 := by
      rw [← (singularHomologyZeroLinearEquiv Z₀ B).map_zero, ← h0, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [u, v, dif_pos (hpre i), dif_pos (hpost i), map_add, map_zsmul]
      rw [map_pointClass, map_pointClass, ← pointClass_congr (hfeet i), pointClass,
        LinearEquiv.apply_symm_apply, ← add_zsmul, Finsupp.smul_single]
      congr 1
      exact ULift.ext _ _ (by simp)
    intro i
    have h2 := congrArg (fun f => (f (ZerothHomotopy.mk (⟨pre i, hpreB i⟩ : B))).down) h1
    simp only [Finsupp.finsetSum_apply, Finsupp.coe_zero, Pi.zero_apply] at h2
    rw [Finset.sum_eq_single i (fun j _ hji => Finsupp.single_eq_of_ne fun h => hji
        (hmk h.symm)) (by simp), Finsupp.single_eq_same] at h2
    simpa using h2
  -- the lift to the overlap in `K`
  let Y : (Hom' 0).obj (TopCat.of C) :=
    ∑ j, c j • ∑ s, w j s • (pointClass (p s) (hpC s) - pointClass (q s) (hqC s))
  have hY : ((Hom' 0).map (subspaceInclusion hCW)).hom Y = δ.hom x := by
    have hd : ∀ i, d i = - c i := fun i => by linarith [hsum i]
    simp only [Y, map_sum, map_zsmul, map_sub, map_pointClass]
    rw [hcd]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hd, neg_zsmul, ← sub_eq_add_neg, ← zsmul_sub]
    congr 1
    calc ∑ s, w j s • (pointClass (p s) (hCW (hpC s)) - pointClass (q s) (hCW (hqC s)))
        = ∑ s, w j s • (u (bore s) - v (bore s)) := Finset.sum_congr rfl fun s _ => by
          simp only [u, v, dif_pos (hpre _), dif_pos (hpost _)]
          rw [pointClass_congr (hp s).2, pointClass_congr (hq s).2]
      _ = ∑ i, (∑ s, (if bore s = i then w j s else 0)) • (u i - v i) :=
          sum_zsmul_fibres bore (w j) fun i => u i - v i
      _ = u j - v j := by
          rw [Finset.sum_eq_single j (fun i _ hij => by rw [hcount, if_neg hij, zero_zsmul])
            (by simp), hcount, if_pos rfl, one_zsmul]
  obtain ⟨z, hz⟩ : ∃ z, δK.hom z = Y := by
    refine (ShortComplex.moduleCat_exact_iff _).1
      (unionMayerVietoris_exact₁ Z₀ (K ∩ A) (K ∩ B) (hK.inter hA) (hK.inter hB) 0) Y ?_
    refine ModuleCat.biprod_ext_apply ?_ ?_
    · rw [map_zero, ← ModuleCat.comp_apply, biprod.lift_fst]
      simp only [Y, map_sum, map_zsmul, map_sub, map_pointClass]
      refine Finset.sum_eq_zero fun j _ => ?_
      let r : L → (Hom' 0).obj (TopCat.of ↥(K ∩ A)) := fun l =>
        if h : rep l ∈ K ∩ A then pointClass (rep l) h else 0
      have hr : ∀ (f : σ → L), ∑ s, w j s • r (f s) =
          ∑ l, (∑ s, (if f s = l then w j s else 0)) • r l := fun f => sum_zsmul_fibres f (w j) r
      rw [show ∑ s, w j s • (pointClass (p s) (hsrc s).source_mem -
          pointClass (q s) (htgt s).source_mem) =
          ∑ s, w j s • r (src s) - ∑ s, w j s • r (tgt s) by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [r, dif_pos (hsrc s).target_mem, dif_pos (htgt s).target_mem]
        rw [pointClass_congr (hsrc s), pointClass_congr (htgt s), zsmul_sub]]
      rw [hr, hr, Finset.sum_congr rfl (fun l _ => by rw [hclose j l]), sub_self, zsmul_zero]
    · rw [map_zero, ← ModuleCat.comp_apply, biprod.lift_snd]
      simp only [Y, map_sum, map_zsmul, map_sub, map_pointClass]
      exact Finset.sum_eq_zero fun j _ => by
        rw [Finset.sum_eq_zero (fun s _ => by rw [pointClass_congr (hstrand s), sub_self,
          zsmul_zero]), zsmul_zero]
  have hnat : δK ≫ (Hom' 0).map (subspaceInclusion hCW) =
      (Hom' 1).map (subspaceInclusion hU) ≫ δ :=
    unionMayerVietorisδ_naturality Z₀ (ContinuousMap.id S) (hK.inter hA) (hK.inter hB) hA hB
      hCW hU (inter_subset_right : K ∩ A ⊆ A) (inter_subset_right : K ∩ B ⊆ B) 0
  have hzero : δ.hom (x - ((Hom' 1).map (subspaceInclusion hU)).hom z) = 0 := by
    have h := congrArg (fun φ => φ.hom z) hnat
    simp only [ModuleCat.comp_apply] at h
    rw [map_sub, ← h]
    erw [hz]
    rw [hY, sub_self]
  -- what is left comes from `A`, for `B` has no classes
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1
    (unionMayerVietoris_exact₃ Z₀ A B hA hB 0) _ hzero
  refine ⟨(biprod.fst : (Hom' 1).obj (TopCat.of A) ⊞ (Hom' 1).obj (TopCat.of B) ⟶ _).hom y,
    ((Hom' 1).map (subspaceInclusion hUK)).hom z, ?_⟩
  have hK' : ((Hom' 1).map (subspaceInclusion hKU)).hom
      (((Hom' 1).map (subspaceInclusion hUK)).hom z) =
      ((Hom' 1).map (subspaceInclusion hU)).hom z := by
    rw [← ModuleCat.comp_apply, ← Functor.map_comp]
    rfl
  rw [hK', ← sub_add_cancel x (((Hom' 1).map (subspaceInclusion hU)).hom z)]
  congr 1
  rw [← hy]
  show _ = (biprod.desc ((Hom' 1).map (subspaceInclusion (subset_union_left : A ⊆ A ∪ B)))
    (-(Hom' 1).map (subspaceInclusion (subset_union_right : B ⊆ A ∪ B)))).hom y
  rw [biprod.desc_eq, ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.comp_apply,
    ModuleCat.comp_apply, Subsingleton.elim ((biprod.snd : (Hom' 1).obj (TopCat.of A) ⊞
      (Hom' 1).obj (TopCat.of B) ⟶ _).hom y) 0, map_zero, add_zero]

end FarFloer.HaydenSundberg

end
