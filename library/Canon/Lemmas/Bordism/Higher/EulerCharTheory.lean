import Canon.Lemmas.Bordism.Higher.FibreHomology
import Canon.Lemmas.Bordism.Higher.LabelTheory
import Canon.Lemmas.Bordism.Torus.ModelSimplex
import Canon.Lemmas.HigherCat.BarModular
import Canon.Lemmas.SingularHomology.EulerPartition

/-!
# The Euler field theory in any number of directions

The Euler characteristic of a bordism relative to its lower faces is additive under gluing in every
direction and under disjoint union, and constant in families.  So it is a symmetric monoidal functor
from the `n`-dimensional bordisms cut along `d` directions to the `d`-fold delooping of the
integers.  Its value at a closed `n`-manifold is the Euler characteristic.

## Main definitions and results

* `HigherBord.PBordGamma.eulerTrans n d`: the map of `Γ`-objects.
* `HigherBord.PBordGamma.eulerBox_eq_eulerCharacteristic`: its value at a bordism from the empty
  manifold.
-/

open CategoryTheory Simplicial Opposite Set Topology HigherCat AlgebraicTopology
open IntegralTransform.Surface (fibreAt exists_homeomorph_prod)

noncomputable section

/-- **Inclusion–exclusion** for the parts of a subset in two open sets. -/
theorem AlgebraicTopology.eulerCharacteristic_inter_union {Y : Type} [TopologicalSpace Y]
    {S U V : Set Y} (hU : IsOpen U) (hV : IsOpen V) (fU : ∃ N, IsHomologyFinite ↥(S ∩ U) N)
    (fV : ∃ N, IsHomologyFinite ↥(S ∩ V) N) (fI : ∃ N, IsHomologyFinite ↥(S ∩ (U ∩ V)) N) :
    eulerCharacteristic ↥(S ∩ (U ∪ V)) + eulerCharacteristic ↥(S ∩ (U ∩ V)) =
      eulerCharacteristic ↥(S ∩ U) + eulerCharacteristic ↥(S ∩ V) := by
  obtain ⟨N₁, h₁⟩ := fU
  obtain ⟨N₂, h₂⟩ := fV
  obtain ⟨N₃, h₃⟩ := fI
  let e : ∀ W : Set Y, ↥(Subtype.val ⁻¹' W : Set ↥S) ≃ₜ ↥(S ∩ W) := fun W =>
    SingularHomology.subspaceHomeomorph _ inter_subset_left fun x => (and_iff_right x.2).symm
  have h := (IsHomologyFinite.union_of_isOpen (hU.preimage continuous_subtype_val)
    (hV.preimage continuous_subtype_val) (N := N₁ + N₂ + N₃)
    ((h₁.mono (by omega)).of_homeomorph (e U).symm) ((h₂.mono (by omega)).of_homeomorph (e V).symm)
    ((h₃.mono (by omega)).of_homeomorph (e (U ∩ V)).symm)).2
  rw [← eulerCharacteristic_eq_of_homeomorph (e U), ← eulerCharacteristic_eq_of_homeomorph (e V),
    ← eulerCharacteristic_eq_of_homeomorph (e (U ∩ V)),
    ← eulerCharacteristic_eq_of_homeomorph (e (U ∪ V))]
  exact eq_sub_iff_add_eq.1 h

namespace HigherBord

variable {r n d m m' l l' : ℕ} {k k' : Fin d → ℕ}

/-- The total space of a simplex has the Euler characteristic of each of its fibres. -/
theorem PBordSimplex.eulerCharacteristic_fibreAt (ρ : PBordSimplex r n d k l) (s : ExtSimplex l) :
    eulerCharacteristic ↥(Total.toInf '' ρ.M) = eulerCharacteristic (fibreAt ρ.M s) := by
  obtain ⟨e, -⟩ := exists_homeomorph_prod ρ s
  have := ExtSimplex.contractibleSpace (l := l)
  rw [eulerCharacteristic_eq_of_homeomorph e]
  exact eulerCharacteristic_eq_of_homotopyEquiv (((ContinuousMap.HomotopyEquiv.refl _).prodCongr
    (ContractibleSpace.hequiv_unit (ExtSimplex l)).some).trans
      (Homeomorph.prodPUnit _).toHomotopyEquiv)

namespace StablePBordTuple

/-- The entries of a tuple have homology of finite type. -/
theorem exists_isHomologyFinite (p : StablePBordTuple n d m k l) (β : Fin m) :
    ∃ N, IsHomologyFinite ↥(p.1.2 β) N := by
  obtain ⟨⟨r, hr⟩, -⟩ := p.2
  obtain ⟨ρ, -, hM⟩ := hr β
  exact hM ▸ ρ.exists_isHomologyFinite

/-- The Euler characteristics of the entries do not depend on the parameter. -/
theorem eulerCharacteristic_spatial (p : StablePBordTuple n d m k l) (β : Fin m)
    (f : Fin (l' + 1) → Fin (l + 1)) :
    eulerCharacteristic ↥((p.spatial f).1.2 β) = eulerCharacteristic ↥(p.1.2 β) := by
  obtain ⟨⟨r, hr⟩, -⟩ := p.2
  obtain ⟨ρ, -, hM⟩ := hr β
  change eulerCharacteristic ↥(TotalInf.map f ⁻¹' p.1.2 β) = _
  rw [← hM, ← Total.toInf_image_preimage_map]
  exact ((ρ.spatial f).eulerCharacteristic_fibreAt (ExtSimplex.vertex 0)).trans
    (ρ.eulerCharacteristic_fibreAt (ExtSimplex.map f (ExtSimplex.vertex 0))).symm

/-- The entries of a tuple are separated by open sets. -/
theorem exists_isOpen_mem_iff (p : StablePBordTuple n d m k l) (β : Fin m) :
    ∃ W : Set (TotalInf d l), IsOpen W ∧ ∀ γ, ∀ x ∈ p.1.2 γ, x ∈ W ↔ x ∈ p.1.2 β := by
  obtain ⟨⟨r, hr⟩, hdisj⟩ := p.2
  choose σ hI hM using hr
  have key : ∀ x ∈ p.1.2 β, ∃ W : Set (TotalInf d l), IsOpen W ∧ x ∈ W ∧
      ∀ γ, ∀ z ∈ p.1.2 γ, z ∈ W → z ∈ p.1.2 β := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hM β ▸ hx
    obtain ⟨W, hW, hyW, he⟩ := PBordSimplex.exists_isOpen_iUnion_inter p.1.1 σ hI
      (fun γ γ' h => Disjoint.of_image (f := Total.toInf) (by rw [hM, hM]; exact hdisj h)) β y hy
    refine ⟨(fun z => (IntegralTransform.Surface.restrictInf r z).toAmbient) ⁻¹' W,
      hW.preimage (Total.continuous_toAmbient.comp
        IntegralTransform.Surface.continuous_restrictInf), ?_, fun γ z hz hzW => ?_⟩
    · rw [mem_preimage, IntegralTransform.Surface.restrictInf_toInf]
      exact hyW
    · obtain ⟨w, hw, rfl⟩ := hM γ ▸ hz
      rw [mem_preimage, IntegralTransform.Surface.restrictInf_toInf] at hzW
      obtain ⟨⟨w', hw', e⟩, -⟩ := he.superset ⟨⟨w, mem_iUnion.2 ⟨γ, hw⟩, rfl⟩, hzW⟩
      exact hM β ▸ ⟨w, Total.toAmbient_injective e ▸ hw', rfl⟩
  choose! W hW hxW hWβ using key
  refine ⟨⋃ x ∈ p.1.2 β, W x, isOpen_biUnion hW, fun γ z hz => ⟨fun h => ?_, fun h =>
    mem_biUnion h (hxW z h)⟩⟩
  obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 h
  exact hWβ x hx γ z hz hzx

/-- The Euler characteristic of a union of entries is the sum of theirs. -/
theorem eulerCharacteristic_gamma (p : StablePBordTuple n d m k l)
    (f : Fin (m + 1) → Fin (m' + 1)) (j : Fin m') :
    eulerCharacteristic ↥((p.gamma f).1.2 j) =
      gammaPush f (fun β => eulerCharacteristic ↥(p.1.2 β)) j := by
  let M : Set (TotalInf d l) := (p.gamma f).1.2 j
  have hsub : ∀ β, f β.succ = j.succ → p.1.2 β ⊆ M := fun β h x hx => mem_iUnion₂.2 ⟨β, h, hx⟩
  let e : ∀ β : {β : Fin m // f β.succ = j.succ},
      ↥(Subtype.val ⁻¹' p.1.2 β.1 : Set ↥M) ≃ₜ ↥(p.1.2 β.1) := fun β =>
    SingularHomology.subspaceHomeomorph _ (hsub _ β.2) fun _ => Iff.rfl
  refine (exists_isHomologyFinite_sum_of_partition
    (fun β : {β : Fin m // f β.succ = j.succ} => (Subtype.val ⁻¹' p.1.2 β.1 : Set ↥M))
    (fun β => ?_) (fun β β' h => ?_) (eq_univ_of_forall fun x => ?_) fun β => ?_).2.trans ?_
  · obtain ⟨W, hW, h⟩ := p.exists_isOpen_mem_iff β
    convert hW.preimage (continuous_subtype_val (p := (· ∈ M))) using 1
    ext x
    obtain ⟨γ, -, hx⟩ := mem_iUnion₂.1 x.2
    exact (h γ _ hx).symm
  · exact (p.2.2 fun h' => h (Subtype.ext h')).preimage _
  · obtain ⟨β, h, hx⟩ := mem_iUnion₂.1 x.2
    exact mem_iUnion.2 ⟨⟨β, h⟩, hx⟩
  · obtain ⟨N, hN⟩ := p.exists_isHomologyFinite β
    exact ⟨N, hN.of_homeomorph (e β).symm⟩
  · rw [gammaPush, ← Finset.sum_filter,
      Finset.sum_subtype (p := fun β : Fin m => f β.succ = j.succ) _ fun β => by simp]
    exact Finset.sum_congr rfl fun β _ => eulerCharacteristic_eq_of_homeomorph (e β)

/-! ### The parts between two intervals in each direction -/

/-- The selection of two intervals in each direction, the second not before the first. -/
def ends (x y : ∀ i, Fin (k i + 1)) : ∀ i, Fin (1 + 1) →o Fin (k i + 1) :=
  selectEnds (lo := x) (hi := fun i => x i ⊔ y i) fun _ => le_sup_left

/-- The Euler characteristic of the part of an entry between two intervals in each direction. -/
def eulerBetween (p : StablePBordTuple n d m k l) (β : Fin m) (x y : ∀ i, Fin (k i + 1)) : ℤ :=
  eulerCharacteristic ↥((p.reindex (ends x y)).1.2 β)

/-- **Inclusion–exclusion** for a cut in one direction. -/
theorem eulerBetween_add (p : StablePBordTuple n d m k l) (β : Fin m) (i : Fin d)
    (x y : ∀ i, Fin (k i + 1)) (z : Fin (k i + 1)) (hx : x i ≤ z) (hy : z ≤ y i) :
    p.eulerBetween β x y + p.eulerBetween β (Function.update x i z) (Function.update y i z) =
      p.eulerBetween β x (Function.update y i z) + p.eulerBetween β (Function.update x i z) y := by
  let B : (∀ i, Fin (k i + 1)) → (∀ i, Fin (k i + 1)) → Set (TotalInf d l) := fun x y =>
    Prod.snd ⁻¹' boxFamily fun i => (p.1.1 i).reindex (ends x y i)
  have hB : ∀ u w q, q ∈ B (Function.update x i u) (Function.update y i w) ↔
      (∀ j, j ≠ i → (p.1.1 j).a (x j) q.2.2 < q.2.1 j ∧ q.2.1 j < (p.1.1 j).b (x j ⊔ y j) q.2.2) ∧
        (p.1.1 i).a u q.2.2 < q.2.1 i ∧ q.2.1 i < (p.1.1 i).b (u ⊔ w) q.2.2 := fun u w q => by
    refine ⟨fun h => ⟨fun j hj => ?_, ?_⟩, fun h j => ?_⟩
    · simpa [ends, selectEnds, hj] using h j
    · simpa [ends, selectEnds] using h i
    · by_cases hj : j = i
      · subst hj
        simpa [ends, selectEnds] using h.2
      · simpa [ends, selectEnds, hj] using h.1 j hj
  have hB₁ := hB (x i) (y i)
  have hB₂ := hB (x i) z
  have hB₃ := hB z (y i)
  have hB₄ := hB z z
  simp only [Function.update_eq_self, sup_eq_right.2 (hx.trans hy), sup_eq_right.2 hx,
    sup_eq_right.2 hy, sup_idem] at hB₁ hB₂ hB₃ hB₄
  have h1 : B x y = B x (Function.update y i z) ∪ B (Function.update x i z) y := by
    ext q
    rw [mem_union, hB₁, hB₂, hB₃, ← and_or_left]
    refine and_congr_right fun _ => ⟨fun h => ?_, ?_⟩
    · rcases lt_or_ge (q.2.1 i) ((p.1.1 i).b z q.2.2) with h' | h'
      · exact Or.inl ⟨h.1, h'⟩
      · exact Or.inr ⟨((p.1.1 i).lt z q.2.2).trans_le h', h.2⟩
    · rintro (h | h)
      · exact ⟨h.1, h.2.trans_le ((p.1.1 i).b_mono _ _ hy _)⟩
      · exact ⟨((p.1.1 i).a_mono _ _ hx _).trans_lt h.1, h.2⟩
  have h2 : B (Function.update x i z) (Function.update y i z) =
      B x (Function.update y i z) ∩ B (Function.update x i z) y := by
    ext q
    rw [mem_inter_iff, hB₂, hB₃, hB₄, ← and_and_left]
    exact and_congr_right fun _ => ⟨fun h => ⟨⟨((p.1.1 i).a_mono _ _ hx _).trans_lt h.1, h.2⟩,
      h.1, h.2.trans_le ((p.1.1 i).b_mono _ _ hy _)⟩, fun h => ⟨h.2.1, h.1.2⟩⟩
  have hopen : ∀ x y, IsOpen (B x y) := fun x y => (isOpen_boxFamily _).preimage continuous_snd
  have hfin : ∀ x y, ∃ N, IsHomologyFinite ↥(p.1.2 β ∩ B x y) N := fun x y =>
    (p.reindex (ends x y)).exists_isHomologyFinite β
  have key := eulerCharacteristic_inter_union (hopen x (Function.update y i z))
    (hopen (Function.update x i z) y) (hfin _ _) (hfin _ _) (h2 ▸ hfin _ _)
  rw [← h1, ← h2] at key
  exact key

/-- The Euler characteristics between two intervals do not depend on the parameter. -/
theorem eulerBetween_spatial (p : StablePBordTuple n d m k l) (f : Fin (l' + 1) → Fin (l + 1)) :
    (p.spatial f).eulerBetween = p.eulerBetween :=
  funext fun β => funext fun x => funext fun y =>
    (congrArg (fun q : StablePBordTuple n d m _ l' => eulerCharacteristic ↥(q.1.2 β))
      (p.spatial_reindex f (ends x y)).symm).trans
        ((p.reindex (ends x y)).eulerCharacteristic_spatial β f)

/-- The Euler characteristics between selected intervals. -/
theorem eulerBetween_reindex (p : StablePBordTuple n d m k l)
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (β : Fin m) (x y : ∀ i, Fin (k' i + 1)) :
    (p.reindex g).eulerBetween β x y =
      p.eulerBetween β (fun i => g i (x i)) fun i => g i (y i) := by
  refine congrArg (fun q : StablePBordTuple n d m _ l => eulerCharacteristic ↥(q.1.2 β))
    ((p.reindex_comp g (ends x y)).trans (congrArg p.reindex (funext fun i => ?_)))
  ext t
  fin_cases t
  · rfl
  · exact congrArg Fin.val ((g i).monotone.map_sup _ _)

/-- The Euler characteristics of a union of entries are the sums of theirs. -/
theorem eulerBetween_gamma (p : StablePBordTuple n d m k l) (f : Fin (m + 1) → Fin (m' + 1))
    (j : Fin m') (x y : ∀ i, Fin (k i + 1)) :
    (p.gamma f).eulerBetween j x y = gammaPush f (fun β => p.eulerBetween β x y) j :=
  (congrArg (fun q : StablePBordTuple n d m' _ l => eulerCharacteristic ↥(q.1.2 j))
    (p.gamma_reindex f (ends x y)).symm).trans
      ((p.reindex (ends x y)).eulerCharacteristic_gamma f j)

end StablePBordTuple

/-! ### The theory -/

namespace PBordGamma

/-- The Euler characteristic of an entry relative to its lower faces, as a function of boxes. -/
def eulerBox {K : Fin d → SimplexCategory} (p : StablePBordTuple n d m (fun i => (K i).len) l)
    (β : Fin m) : boxSubmonoid ℤ K :=
  ⟨relativeSum (p.eulerBetween β), isBoxFunction_relativeSum (p.eulerBetween_add β)⟩

variable (n d) in
/-- **The Euler field theory** of `n`-dimensional bordisms cut along `d` directions: the map of
`Γ`-objects to the `d`-fold delooping of the integers that sends a bordism to its Euler
characteristic relative to its lower faces. -/
def eulerTrans : PBordGamma n d ⟶ (barGamma d).obj (AddCommMonCat.of ℤ) where
  app m :=
    { app := fun K =>
        { app := fun L => ↾fun p : StablePBordTuple n d m (fun i => (K.unop i).len) L.unop.len =>
            fun β => eulerBox p β
          naturality := fun L L' f => by
            ext p
            funext β
            refine Subtype.ext (funext fun x => funext fun y => ?_)
            exact congrArg (fun N => relativeSum (N β) x y) (p.eulerBetween_spatial _) }
      naturality := fun K K' g => by
        ext L p
        funext β
        refine Subtype.ext (funext fun x => funext fun y => ?_)
        refine (congrArg (fun N => relativeSum N x y) (funext fun x => funext fun y =>
          StablePBordTuple.eulerBetween_reindex p _ β x y)).trans ?_
        exact (relativeSum_map g.unop _ x y).symm }
  naturality m m' f := by
    ext K L p
    funext j
    refine Subtype.ext (funext fun x => funext fun y => ?_)
    have h := congrFun (gammaPush_map (boxSubmonoid.eval (A := ℤ) x y) f.hom.toFun
      (fun β => eulerBox p β)) j
    refine Eq.trans ?_ h.symm
    refine (congrArg (fun N => relativeSum N x y) (funext fun x => funext fun y =>
      StablePBordTuple.eulerBetween_gamma p f.hom.toFun j x y)).trans
        ((relativeSum_sum _ _ x y).trans (Finset.sum_congr rfl fun β _ => ?_))
    split_ifs
    · rfl
    · simp [relativeSum]

/-- If no point of a bordism lies over the first intervals, its value is its Euler characteristic.
-/
theorem eulerBox_eq_eulerCharacteristic {K : Fin d → SimplexCategory}
    (p : StablePBordTuple n d m (fun i => (K i).len) l) (β : Fin m)
    (h : ∀ x ∈ p.1.2 β, ∀ i, (p.1.1 i).b 0 x.2.2 ≤ x.2.1 i) :
    (eulerBox p β).1 0 (fun _ => Fin.last _) = eulerCharacteristic ↥(p.1.2 β) := by
  refine (relativeSum_eq_self (K := K) (N := p.eulerBetween β) (x := 0)
    (y := fun _ => Fin.last _) (fun _ => Fin.zero_le _) fun w ⟨i, hi⟩ => ?_).trans ?_
  · have : IsEmpty ↥((p.reindex (StablePBordTuple.ends 0 w)).1.2 β) := ⟨fun x => by
      have hx : x.1.2.1 i < (p.1.1 i).b (0 ⊔ w i) x.1.2.2 := (x.2.2 i).2
      rw [hi, Pi.zero_apply, sup_idem] at hx
      exact absurd (h x.1 x.2.1 i) hx.not_ge⟩
    exact eulerCharacteristic_of_isEmpty
  · refine congrArg (fun M : Set (TotalInf d l) => eulerCharacteristic ↥M)
      (inter_eq_left.2 fun x hx i => ?_)
    obtain ⟨r, hr⟩ := p.2.1
    obtain ⟨σ, hI, hM⟩ := hr β
    obtain ⟨y, hy, rfl⟩ := hM ▸ hx
    have hb := σ.subset_box y hy i
    rw [hI] at hb
    simpa [StablePBordTuple.ends, selectEnds, Total.toInf] using hb

end PBordGamma

end HigherBord
