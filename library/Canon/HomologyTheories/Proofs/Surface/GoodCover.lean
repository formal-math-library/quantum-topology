/-
Surfaces glued from planes along lines are finitary.
-/
import Canon.FactorizationHomology.Models.ComponentsConnected
import Canon.HomologyTheories.Proofs.Surface.Basic
import Canon.Lemmas.FactorizationHomology.ComponentsGluing
import Canon.Lemmas.FactorizationHomology.OrthantModels

/-!
# A good cover of a surface with a disk gluing

Let `f` be a collar-gluing of a surface `M` whose two pieces are finite disjoint unions of planes
and whose level set over `0` is a finite disjoint union of lines.  The planes over `[-1, 0)` and
over `(0, 1]` and the open bands over `(-1/2, 1/2)` form a good cover of `M`: two of its members
meet in a half band or not at all, and no three of them meet.

## Main results

* `HomologyTheories.isFinitaryManifold_of_two_families`
* `HomologyTheories.HasDiskGluing.isFinitaryManifold`
-/

universe u

open Set Topology TopologicalSpace FactorizationHomology

namespace HomologyTheories

/-- A Hausdorff space covered by two finite families of open copies of `ℝ^n`, each family
pairwise disjoint, in which every non-empty intersection of a member of the first family with a
member of the second is a copy of `ℝ^n`, is finitary. -/
theorem isFinitaryManifold_of_two_families {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M]
    {ι κ : Type*} [Finite ι] [Finite κ] (A : ι → Set M) (B : κ → Set M)
    (hAo : ∀ i, IsOpen (A i)) (hBo : ∀ j, IsOpen (B j))
    (hAd : Pairwise fun i i' => Disjoint (A i) (A i'))
    (hBd : Pairwise fun j j' => Disjoint (B j) (B j'))
    (hc : (⋃ i, A i) ∪ (⋃ j, B j) = univ)
    (hA : ∀ i, Nonempty (A i ≃ₜ EuclideanSpace ℝ (Fin n)))
    (hB : ∀ j, Nonempty (B j ≃ₜ EuclideanSpace ℝ (Fin n)))
    (hAB : ∀ i j, (A i ∩ B j).Nonempty →
      Nonempty ((A i ∩ B j : Set M) ≃ₜ EuclideanSpace ℝ (Fin n))) :
    IsFinitaryManifold n M := by
  let W : ι ⊕ κ → Opens M := Sum.elim (fun i => ⟨A i, hAo i⟩) (fun j => ⟨B j, hBo j⟩)
  refine isFinitaryManifold_of_finite_cover W ?_ ?_
  · refine top_unique fun x _ => Opens.mem_iSup.2 ?_
    rcases (hc ▸ mem_univ x : x ∈ (⋃ i, A i) ∪ ⋃ j, B j) with h | h
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact ⟨.inl i, hi⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact ⟨.inr j, hj⟩
  · rintro s ⟨k₀, hk₀⟩ hne
    obtain ⟨x, hx⟩ := hne
    have hxm : ∀ k ∈ s, x ∈ (W k : Set M) := fun k hk => mem_iInter₂.1 hx k hk
    have huA : ∀ i i', Sum.inl i ∈ s → Sum.inl i' ∈ s → i = i' := fun i i' h h' =>
      by_contra fun hne => Set.disjoint_left.1 (hAd hne) (hxm _ h) (hxm _ h')
    have huB : ∀ j j', Sum.inr j ∈ s → Sum.inr j' ∈ s → j = j' := fun j j' h h' =>
      by_contra fun hne => Set.disjoint_left.1 (hBd hne) (hxm _ h) (hxm _ h')
    by_cases h₁ : ∃ i, Sum.inl i ∈ s
    · obtain ⟨i, hi⟩ := h₁
      by_cases h₂ : ∃ j, Sum.inr j ∈ s
      · obtain ⟨j, hj⟩ := h₂
        have e : (⋂ k ∈ s, (W k : Set M)) = A i ∩ B j := by
          refine subset_antisymm (fun y hy =>
            ⟨mem_iInter₂.1 hy _ hi, mem_iInter₂.1 hy _ hj⟩) fun y hy => ?_
          refine mem_iInter₂.2 ?_
          rintro (i' | j') hk
          · exact huA i i' hi hk ▸ hy.1
          · exact huB j j' hj hk ▸ hy.2
        obtain ⟨φ⟩ := hAB i j ⟨x, e ▸ hx⟩
        exact ⟨(Homeomorph.setCongr e).trans φ⟩
      · have e : (⋂ k ∈ s, (W k : Set M)) = A i := by
          refine subset_antisymm (fun y hy => mem_iInter₂.1 hy _ hi) fun y hy => ?_
          refine mem_iInter₂.2 ?_
          rintro (i' | j') hk
          · exact huA i i' hi hk ▸ hy
          · exact absurd ⟨j', hk⟩ h₂
        obtain ⟨φ⟩ := hA i
        exact ⟨(Homeomorph.setCongr e).trans φ⟩
    · rcases k₀ with i | j
      · exact absurd ⟨i, hk₀⟩ h₁
      · have e : (⋂ k ∈ s, (W k : Set M)) = B j := by
          refine subset_antisymm (fun y hy => mem_iInter₂.1 hy _ hk₀) fun y hy => ?_
          refine mem_iInter₂.2 ?_
          rintro (i' | j') hk
          · exact absurd ⟨i', hk⟩ h₁
          · exact huB j j' hk₀ hk ▸ hy
        obtain ⟨φ⟩ := hB j
        exact ⟨(Homeomorph.setCongr e).trans φ⟩

/-- An open subset that is a finite disjoint union of copies of a space is cut into open copies
of that space, and a preconnected subset of it that meets one of them lies in it. -/
theorem exists_sheets {M F : Type*} [TopologicalSpace M] [TopologicalSpace F] {S : Set M}
    (hS : IsOpen S) {m : ℕ} (d : S ≃ₜ Fin m × F) :
    ∃ c : Fin m → F → M, (∀ j, IsOpenEmbedding (c j)) ∧
      (∀ j p, (d.symm (j, p) : M) = c j p) ∧
      Pairwise (fun j j' => Disjoint (range (c j)) (range (c j'))) ∧
      (⋃ j, range (c j)) = S ∧
      ∀ T ⊆ S, IsPreconnected T → ∀ j, (T ∩ range (c j)).Nonempty → T ⊆ range (c j) := by
  let c : Fin m → F → M := fun j p => (d.symm (j, p)).1
  have hc : ∀ j, IsOpenEmbedding (c j) := fun j =>
    (hS.isOpenEmbedding_subtypeVal.comp d.symm.isOpenEmbedding).comp
      (.of_continuous_injective_isOpenMap (Continuous.prodMk_right j) (Prod.mk_right_injective j)
        fun U hU => singleton_prod ▸ (isOpen_discrete _).prod hU)
  have hd : Pairwise fun j j' => Disjoint (range (c j)) (range (c j')) := fun j j' hne => by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨p', hp'⟩
    exact hne (congrArg Prod.fst (d.symm.injective (Subtype.ext hp'))).symm
  have hu : (⋃ j, range (c j)) = S := by
    refine subset_antisymm (iUnion_subset fun j => range_subset_iff.2 fun p => (d.symm _).2)
      fun x hx => ?_
    exact mem_iUnion.2 ⟨(d ⟨x, hx⟩).1, (d ⟨x, hx⟩).2, by simp [c]⟩
  refine ⟨c, hc, fun _ _ => rfl, hd, hu, fun T hT hTc j hj => ?_⟩
  refine hTc.subset_left_of_subset_union (hc j).isOpen_range
    (isOpen_biUnion (s := {j' | j' ≠ j}) fun j' _ => (hc j').isOpen_range)
    (disjoint_iUnion₂_right.2 fun j' h => hd (Ne.symm h)) (fun x hx => ?_) hj
  obtain ⟨j', hj'⟩ := mem_iUnion.1 (hu ▸ hT hx : x ∈ ⋃ j, range (c j))
  rcases eq_or_ne j' j with rfl | h
  · exact Or.inl hj'
  · exact Or.inr (mem_iUnion₂.2 ⟨j', h, hj'⟩)

variable {M : Type u} [TopologicalSpace M] {f : C(M, ℝ)}

/-- In a collar-gluing whose level set over `0` is a finite disjoint union of lines the collar is
cut into disjoint open strips such that the part of a strip over each open subinterval of `[-1, 1]`
is a preconnected plane. -/
theorem exists_strips (hf : IsCollarGluing 2 f) {m : ℕ}
    (d : f ⁻¹' {(0 : ℝ)} ≃ₜ Fin m × ℝ) :
    ∃ S : Fin m → Set M, (∀ i, IsOpen (S i)) ∧
      Pairwise (fun i i' => Disjoint (S i) (S i')) ∧
      (⋃ i, S i) = f ⁻¹' Ioo (-1 : ℝ) 1 ∧
      ∀ i (a b : ℝ), -1 ≤ a → a < b → b ≤ 1 → IsPreconnected (S i ∩ f ⁻¹' Ioo a b) ∧
        Nonempty ((S i ∩ f ⁻¹' Ioo a b : Set M) ≃ₜ EuclideanSpace ℝ (Fin 2)) := by
  obtain ⟨φ, hφ⟩ := hf.exists_homeomorph_prod_Ioo
  let ψ := φ.trans ((d.prodCongr (Homeomorph.refl _)).trans (Homeomorph.prodAssoc _ _ _))
  obtain ⟨e, he, hev, hed, heu, -⟩ := exists_sheets (isOpen_Ioo.preimage f.continuous) ψ
  refine ⟨fun i => range (e i), fun i => (he i).isOpen_range, hed, heu,
    fun i a b ha hab hb => ?_⟩
  have hheight : ∀ p, f (e i p) = p.2 := fun p => by
    rw [← hev, ← hφ (ψ.symm (i, p))]
    simp [ψ, Homeomorph.prodAssoc, Homeomorph.prodCongr]
  let g : ℝ × Ioo a b → M := fun p => e i (p.1, Set.inclusion (Ioo_subset_Ioo ha hb) p.2)
  have hg : IsEmbedding g :=
    (he i).isEmbedding.comp (IsEmbedding.id.prodMap (IsEmbedding.inclusion _))
  have hr : range g = range (e i) ∩ f ⁻¹' Ioo a b := by
    refine subset_antisymm (range_subset_iff.2 fun p => ⟨mem_range_self _, ?_⟩) ?_
    · rw [mem_preimage, hheight]
      exact p.2.2
    · rintro _ ⟨⟨⟨s, t⟩, rfl⟩, h⟩
      exact ⟨(s, ⟨t, hheight (s, t) ▸ h⟩), rfl⟩
  obtain ⟨l⟩ := nonempty_homeomorph_Ioo hab
  let E : (ℝ × Ioo a b) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    ((Homeomorph.refl ℝ).prodCongr l).trans euclideanTwoHomeo.symm
  have : ConnectedSpace (ℝ × Ioo a b) := E.symm.surjective.connectedSpace E.symm.continuous
  exact ⟨hr ▸ isPreconnected_range hg.continuous,
    ⟨(Homeomorph.setCongr hr).symm.trans (hg.toHomeomorph.symm.trans E)⟩⟩

/-- A surface with a disk gluing is finitary. -/
theorem HasDiskGluing.isFinitaryManifold {X : Type*} [TopologicalSpace X] (h : HasDiskGluing X) :
    IsFinitaryManifold 2 X := by
  obtain ⟨f, hf, ⟨m₁, ⟨d₁⟩⟩, ⟨m₂, ⟨d₂⟩⟩, ⟨m₀, ⟨d₀⟩⟩⟩ := h
  have := hf.1.1
  obtain ⟨c₁⟩ := hf.nonempty_homeomorph_preimage_Ico (a := 0) (by norm_num) zero_le_one
  obtain ⟨c₂⟩ := hf.neg.nonempty_homeomorph_preimage_Ico (a := 0) (by norm_num) zero_le_one
  have e₁ : f ⁻¹' Ioc (-1 : ℝ) 1 = (-f) ⁻¹' Ico (-1 : ℝ) 1 := by
    ext x
    simp [and_comm, neg_lt]
  have e₂ : (-f) ⁻¹' Ico (-1 : ℝ) 0 = f ⁻¹' Ioc (0 : ℝ) 1 := by
    ext x
    simp [and_comm]
  obtain ⟨L, hL, -, hLd, hLu, hLT⟩ :=
    exists_sheets (IsExcisive.isOpen_preimage_of_isCollarInterval hf.2.1
      (.inl ⟨0, by norm_num, zero_le_one, rfl⟩)) (c₁.symm.trans d₁)
  obtain ⟨R, hR, -, hRd, hRu, hRT⟩ :=
    exists_sheets (IsExcisive.isOpen_preimage_of_isCollarInterval hf.2.1
      (.inr (.inr ⟨0, by norm_num, zero_lt_one, rfl⟩)))
      ((Homeomorph.setCongr e₂).symm.trans (c₂.symm.trans
        ((Homeomorph.setCongr e₁).symm.trans d₂)))
  obtain ⟨S, hS, hSd, hSu, hSp⟩ := exists_strips hf d₀
  have hLmem : ∀ i x, x ∈ range (L i) → f x ∈ Ico (-1 : ℝ) 0 := fun i x hx =>
    (hLu ▸ mem_iUnion.2 ⟨i, hx⟩ : x ∈ f ⁻¹' Ico (-1 : ℝ) 0)
  have hRmem : ∀ i x, x ∈ range (R i) → f x ∈ Ioc (0 : ℝ) 1 := fun i x hx =>
    (hRu ▸ mem_iUnion.2 ⟨i, hx⟩ : x ∈ f ⁻¹' Ioc (0 : ℝ) 1)
  refine isFinitaryManifold_of_two_families (Sum.elim (fun i => range (L i)) fun i => range (R i))
    (fun j => S j ∩ f ⁻¹' Ioo (-1 / 2 : ℝ) (1 / 2)) ?_
    (fun j => (hS j).inter (isOpen_Ioo.preimage f.continuous)) ?_
    (fun j j' h => (hSd h).mono inter_subset_left inter_subset_left) ?_ ?_
    (fun j => (hSp j _ _ (by norm_num) (by norm_num) (by norm_num)).2) ?_
  · rintro (i | i)
    exacts [(hL i).isOpen_range, (hR i).isOpen_range]
  · rintro (i | i) (i' | i') h
    · exact hLd fun e => h (congrArg Sum.inl e)
    · exact Set.disjoint_left.2 fun x hx hx' =>
        (hLmem i x hx).2.not_gt (hRmem i' x hx').1
    · exact Set.disjoint_left.2 fun x hx hx' =>
        (hLmem i' x hx').2.not_gt (hRmem i x hx).1
    · exact hRd fun e => h (congrArg Sum.inr e)
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨h1, h2⟩ := hf.2.1 x
    rcases lt_trichotomy (f x) 0 with h | h | h
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hLu ▸ ⟨h1, h⟩ : x ∈ ⋃ i, range (L i))
      exact Or.inl (mem_iUnion.2 ⟨.inl i, hi⟩)
    · obtain ⟨j, hj⟩ := mem_iUnion.1
        (hSu ▸ ⟨by linarith, by linarith⟩ : x ∈ ⋃ j, S j)
      exact Or.inr (mem_iUnion.2 ⟨j, hj, by linarith, by linarith⟩)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hRu ▸ ⟨h, h2⟩ : x ∈ ⋃ i, range (R i))
      exact Or.inl (mem_iUnion.2 ⟨.inr i, hi⟩)
  · rintro (i | i)
    exacts [⟨(hL i).isEmbedding.toHomeomorph.symm⟩, ⟨(hR i).isEmbedding.toHomeomorph.symm⟩]
  · rintro (i | i) j ⟨x, hx, hxS, hxf⟩
    · obtain ⟨hT, hE⟩ := hSp j (-1 / 2) 0 (by norm_num) (by norm_num) zero_le_one
      have hxT : x ∈ S j ∩ f ⁻¹' Ioo (-1 / 2 : ℝ) 0 := ⟨hxS, hxf.1, (hLmem i x hx).2⟩
      have hsub := hLT _ (fun y hy => ⟨by linarith [hy.2.1], hy.2.2⟩) hT i ⟨x, hxT, hx⟩
      refine hE.map fun φ => (Homeomorph.setCongr ?_).trans φ
      refine subset_antisymm (fun y hy => ⟨hy.2.1, hy.2.2.1, (hLmem i y hy.1).2⟩)
        fun y hy => ⟨hsub hy, hy.1, hy.2.1, ?_⟩
      linarith [hy.2.2]
    · obtain ⟨hT, hE⟩ := hSp j 0 (1 / 2) (by norm_num) (by norm_num) (by norm_num)
      have hxT : x ∈ S j ∩ f ⁻¹' Ioo (0 : ℝ) (1 / 2) := ⟨hxS, (hRmem i x hx).1, hxf.2⟩
      have hsub := hRT _ (fun y hy => ⟨hy.2.1, by linarith [hy.2.2]⟩) hT i ⟨x, hxT, hx⟩
      refine hE.map fun φ => (Homeomorph.setCongr ?_).trans φ
      refine subset_antisymm (fun y hy => ⟨hy.2.1, (hRmem i y hy.1).1, hy.2.2.2⟩)
        fun y hy => ⟨hsub hy, hy.1, ?_, hy.2.2⟩
      linarith [hy.2.1]

end HomologyTheories
