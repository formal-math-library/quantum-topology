/-
The coproduct of chord diagrams is coassociative and multiplicative.
-/
import Canon.Lemmas.ChordDiagram.Coproduct
import Canon.ChordDiagram.Algebra
import Mathlib.RingTheory.Bialgebra.Basic

/-!
# The bialgebra of chord diagrams

The coproduct `ChordDiagram.comul` of the space of chord diagrams sends a diagram `D` to the sum
of `D_J ⊗ D_J̄` over the sets `J` of chords of `D`.

* `ChordDiagram.comul_coassoc`: the coproduct is coassociative. Both sides are the sum of
  `D_I ⊗ D_J ⊗ D_L` over the ways to split the chords of `D` into three sets.
* `ChordDiagram.comul_mul`: on one circle, the coproduct of a connected sum is the product of
  the coproducts. A set of chords of a connected sum is a set of chords of each summand.
* `ChordDiagram.Space.instBialgebra`: the space of chord diagrams on a circle modulo the
  four-term relations is a bialgebra.
-/

noncomputable section

open scoped TensorProduct

namespace ChordDiagram

/-! ### Sums over sets of chords -/

/-- Choosing a subset `J` of `S` and then a subset `I` of `J` is the same as choosing a subset
`I` of `S` and then a subset `J \ I` of the rest. -/
theorem sum_powerset_powerset_sdiff {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    (S : Finset α) (T : Finset α → Finset α → Finset α → M) :
    ∑ J ∈ S.powerset, ∑ I ∈ J.powerset, T I (J \ I) (S \ J)
      = ∑ J ∈ S.powerset, ∑ I ∈ (S \ J).powerset, T J I ((S \ J) \ I) := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ => ⟨x.2, x.1 \ x.2⟩) (fun x _ => ⟨x.1 ∪ x.2, x.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨J, I⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powerset] at h ⊢
    exact ⟨h.2.trans h.1, Finset.sdiff_subset_sdiff h.1 (le_refl _)⟩
  · rintro ⟨J, I⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powerset] at h ⊢
    exact ⟨Finset.union_subset h.1 (h.2.trans Finset.sdiff_subset), Finset.subset_union_left⟩
  · rintro ⟨J, I⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powerset] at h
    simp only [Finset.union_sdiff_of_subset h.2]
  · rintro ⟨J, I⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powerset] at h
    have hd : Disjoint J I := (Finset.subset_sdiff.mp h.2).2.symm
    simp only [Finset.union_sdiff_cancel_left hd]
  · rintro ⟨J, I⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powerset] at h
    have h1 : (S \ I) \ (J \ I) = S \ J := by
      ext x
      simp only [Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨hx, hxI⟩, hxJ⟩
        exact ⟨hx, fun hJ => hxJ ⟨hJ, hxI⟩⟩
      · rintro ⟨hx, hxJ⟩
        exact ⟨⟨hx, fun hI => hxJ (h.2 hI)⟩, fun hJ => hxJ hJ.1⟩
    simp only [h1]

variable {k : ℕ} (R : Type*) [CommRing R]

/-! ### Coassociativity -/

/-- The coproduct of the class of a Gauss code. -/
theorem comul_ofWords {w : Fin k → List ℕ} (hw : IsCode w) :
    comul R k (Space.ofWords R w) = comulWords R w := by
  rw [Space.ofWords_of_isCode R hw, comul_of, OnCircles.comulSum_mk R hw]

/-- The chords of the code that keeps a set `J` of the chords of a code are those of `J`. -/
theorem toFinset_flat_restrict {w : Fin k → List ℕ} {J : Finset ℕ}
    (hJ : J ⊆ (flat w).toFinset) : (flat (restrict w J)).toFinset = J := by
  have h1 : flat (restrict w J) = (flat w).filter (· ∈ J) := flat_filter _ w
  rw [h1]
  ext x
  rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hJ h), h⟩⟩

/-- Keeping the chords of `J` and then those of a subset `I` of `J` keeps the chords of `I`. -/
theorem restrict_restrict_of_subset (w : Fin k → List ℕ) {J I : Finset ℕ} (h : I ⊆ J) :
    restrict (restrict w J) I = restrict w I := by
  funext c
  unfold restrict
  rw [List.filter_filter]
  refine List.filter_congr fun x _ => ?_
  by_cases hx : x ∈ I
  · simp [hx, h hx]
  · simp [hx]

/-- The coproduct of chord diagrams is coassociative. -/
theorem comul_coassoc (x : Space R k) :
    TensorProduct.assoc R (Space R k) (Space R k) (Space R k)
        (LinearMap.rTensor (Space R k) (comul R k) (comul R k x))
      = LinearMap.lTensor (Space R k) (comul R k) (comul R k x) := by
  have h : (TensorProduct.assoc R (Space R k) (Space R k) (Space R k)).toLinearMap ∘ₗ
      LinearMap.rTensor (Space R k) (comul R k) ∘ₗ comul R k
        = LinearMap.lTensor (Space R k) (comul R k) ∘ₗ comul R k := by
    refine Space.hom_ext fun D => ?_
    obtain ⟨w, hw, rfl⟩ := D.exists_mk
    have hc : comul R k (Space.of R (OnCircles.mk w hw))
        = ∑ J ∈ (flat w).toFinset.powerset, Space.ofWords R (restrict w J)
            ⊗ₜ[R] Space.ofWords R (restrict w ((flat w).toFinset \ J)) := by
      rw [comul_of, OnCircles.comulSum_mk R hw]
      rfl
    have hJ : ∀ J ⊆ (flat w).toFinset, comul R k (Space.ofWords R (restrict w J))
        = ∑ I ∈ J.powerset, Space.ofWords R (restrict w I)
            ⊗ₜ[R] Space.ofWords R (restrict w (J \ I)) := by
      intro J hJ
      rw [comul_ofWords R (hw.restrict J)]
      unfold comulWords
      rw [toFinset_flat_restrict hJ]
      refine Finset.sum_congr rfl fun I hI => ?_
      rw [restrict_restrict_of_subset w (Finset.mem_powerset.mp hI),
        restrict_restrict_of_subset w Finset.sdiff_subset]
    have hL : ∀ J ∈ (flat w).toFinset.powerset,
        TensorProduct.assoc R (Space R k) (Space R k) (Space R k)
          (LinearMap.rTensor (Space R k) (comul R k) (Space.ofWords R (restrict w J)
            ⊗ₜ[R] Space.ofWords R (restrict w ((flat w).toFinset \ J))))
          = ∑ I ∈ J.powerset, Space.ofWords R (restrict w I) ⊗ₜ[R]
              (Space.ofWords R (restrict w (J \ I))
                ⊗ₜ[R] Space.ofWords R (restrict w ((flat w).toFinset \ J))) := by
      intro J hJm
      rw [LinearMap.rTensor_tmul, hJ J (Finset.mem_powerset.mp hJm), TensorProduct.sum_tmul,
        map_sum]
      rfl
    have hR : ∀ J ∈ (flat w).toFinset.powerset,
        LinearMap.lTensor (Space R k) (comul R k) (Space.ofWords R (restrict w J)
            ⊗ₜ[R] Space.ofWords R (restrict w ((flat w).toFinset \ J)))
          = ∑ I ∈ ((flat w).toFinset \ J).powerset, Space.ofWords R (restrict w J) ⊗ₜ[R]
              (Space.ofWords R (restrict w I)
                ⊗ₜ[R] Space.ofWords R (restrict w (((flat w).toFinset \ J) \ I))) := by
      intro J _
      rw [LinearMap.lTensor_tmul, hJ _ Finset.sdiff_subset, TensorProduct.tmul_sum]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, hc, map_sum, map_sum,
      map_sum]
    refine (Finset.sum_congr rfl hL).trans (Eq.trans ?_ (Finset.sum_congr rfl hR).symm)
    exact sum_powerset_powerset_sdiff (flat w).toFinset fun X Y Z =>
      Space.ofWords R (restrict w X) ⊗ₜ[R]
        (Space.ofWords R (restrict w Y) ⊗ₜ[R] Space.ofWords R (restrict w Z))
  exact LinearMap.congr_fun h x

/-! ### The coproduct of a connected sum -/

/-- A subset of the union of the images of `S` and `T` under two injective maps with disjoint
images is the union of the images of a subset of `S` and a subset of `T`. -/
theorem sum_powerset_union_image {α M : Type*} [DecidableEq α] [AddCommMonoid M] {f g : α → α}
    (hf : Function.Injective f) (hg : Function.Injective g) (hfg : ∀ x y, f x ≠ g y)
    (S T : Finset α) (F : Finset α → M) :
    ∑ J ∈ (S.image f ∪ T.image g).powerset, F J
      = ∑ J₁ ∈ S.powerset, ∑ J₂ ∈ T.powerset, F (J₁.image f ∪ J₂.image g) := by
  have key1 : ∀ A B A' B' : Finset α,
      A.image f ∪ B.image g = A'.image f ∪ B'.image g → A ⊆ A' := by
    intro A B A' B' h x hx
    have h0 : f x ∈ A'.image f ∪ B'.image g :=
      h ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem f hx)
    rcases Finset.mem_union.mp h0 with h1 | h1
    · obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp h1
      exact hf hyx ▸ hy
    · obtain ⟨y, _, hyx⟩ := Finset.mem_image.mp h1
      exact absurd hyx.symm (hfg x y)
  have key2 : ∀ A B A' B' : Finset α,
      A.image f ∪ B.image g = A'.image f ∪ B'.image g → B ⊆ B' := by
    intro A B A' B' h x hx
    have h0 : g x ∈ A'.image f ∪ B'.image g :=
      h ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem g hx)
    rcases Finset.mem_union.mp h0 with h1 | h1
    · obtain ⟨y, _, hyx⟩ := Finset.mem_image.mp h1
      exact absurd hyx (hfg y x)
    · obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp h1
      exact hg hyx ▸ hy
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => p.1.image f ∪ p.2.image g) ?_ ?_ ?_ ?_
  · rintro ⟨J₁, J₂⟩ h
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at h
    exact Finset.mem_powerset.mpr
      (Finset.union_subset_union (Finset.image_subset_image h.1) (Finset.image_subset_image h.2))
  · rintro ⟨J₁, J₂⟩ _ ⟨J₁', J₂'⟩ _ h
    exact Prod.ext (Finset.Subset.antisymm (key1 _ _ _ _ h) (key1 _ _ _ _ h.symm))
      (Finset.Subset.antisymm (key2 _ _ _ _ h) (key2 _ _ _ _ h.symm))
  · intro J hJ
    rw [Finset.mem_powerset] at hJ
    refine ⟨(S.filter fun x => f x ∈ J, T.filter fun x => g x ∈ J), ?_, ?_⟩
    · rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]
      exact ⟨Finset.filter_subset _ _, Finset.filter_subset _ _⟩
    · ext y
      constructor
      · intro hy
        rcases Finset.mem_union.mp hy with h1 | h1
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h1
          exact (Finset.mem_filter.mp hx).2
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h1
          exact (Finset.mem_filter.mp hx).2
      · intro hy
        rcases Finset.mem_union.mp (hJ hy) with h1 | h1
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h1
          exact Finset.mem_union_left _
            (Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨hx, hy⟩))
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h1
          exact Finset.mem_union_right _
            (Finset.mem_image_of_mem g (Finset.mem_filter.mpr ⟨hx, hy⟩))
  · intro p _
    rfl

/-- The complement of the union of the images of two subsets in the union of the images of two
sets, under two injective maps with disjoint images. -/
theorem image_union_image_sdiff {α : Type*} [DecidableEq α] {f g : α → α}
    (hf : Function.Injective f) (hg : Function.Injective g) (hfg : ∀ x y, f x ≠ g y)
    (S T J₁ J₂ : Finset α) :
    (S.image f ∪ T.image g) \ (J₁.image f ∪ J₂.image g)
      = (S \ J₁).image f ∪ (T \ J₂).image g := by
  ext y
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
  constructor
  · rintro ⟨h | h, h1, h2⟩
    · obtain ⟨x, hx, rfl⟩ := h
      exact Or.inl ⟨x, ⟨hx, fun hx' => h1 x hx' rfl⟩, rfl⟩
    · obtain ⟨x, hx, rfl⟩ := h
      exact Or.inr ⟨x, ⟨hx, fun hx' => h2 x hx' rfl⟩, rfl⟩
  · rintro (⟨x, ⟨hx, hx'⟩, rfl⟩ | ⟨x, ⟨hx, hx'⟩, rfl⟩)
    · exact ⟨Or.inl ⟨x, hx, rfl⟩, fun z hz hzx => hx' (hf hzx ▸ hz),
        fun z _ hzx => hfg x z hzx.symm⟩
    · exact ⟨Or.inr ⟨x, hx, rfl⟩, fun z _ hzx => hfg z x hzx,
        fun z hz hzx => hx' (hg hzx ▸ hz)⟩

/-- The chords of a spliced code of two codes on one circle. -/
theorem toFinset_flat_sumWords (u v : Fin 1 → List ℕ) :
    (flat (sumWords 0 u v)).toFinset
      = (flat u).toFinset.image (fun a => 2 * a + 1) ∪ (flat v).toFinset.image fun a => 2 * a := by
  rw [flat_fin_one, flat_fin_one, flat_fin_one]
  unfold sumWords spliceWords
  rw [prependAt_self, List.toFinset_append]
  have h : ∀ (l : List ℕ) (f : ℕ → ℕ), (l.map f).toFinset = l.toFinset.image f := by
    intro l f
    ext x
    rw [List.mem_toFinset, List.mem_map, Finset.mem_image]
    simp only [List.mem_toFinset]
  rw [h, h]

/-- Keeping chords in a spliced code of two codes on one circle is splicing the two codes with
their kept chords. -/
theorem restrict_sumWords (u v : Fin 1 → List ℕ) (J₁ J₂ : Finset ℕ) :
    restrict (sumWords 0 u v) (J₁.image (fun a => 2 * a + 1) ∪ J₂.image fun a => 2 * a)
      = sumWords 0 (restrict u J₁) (restrict v J₂) := by
  funext c
  obtain rfl : c = 0 := Subsingleton.elim _ _
  unfold restrict sumWords spliceWords
  rw [prependAt_self, prependAt_self, List.filter_append, List.filter_map, List.filter_map]
  congr 2
  · refine List.filter_congr fun x _ => ?_
    simp only [Function.comp_apply, decide_eq_decide, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (⟨a, ha, h⟩ | ⟨a, _, h⟩)
      · exact injective_two_mul_add_one h ▸ ha
      · exact absurd h.symm (two_mul_add_one_ne_two_mul x a)
    · exact fun hx => Or.inl ⟨x, hx, rfl⟩
  · refine List.filter_congr fun x _ => ?_
    simp only [Function.comp_apply, decide_eq_decide, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (⟨a, _, h⟩ | ⟨a, ha, h⟩)
      · exact absurd h (two_mul_add_one_ne_two_mul a x)
      · exact injective_two_mul h ▸ ha
    · exact fun hx => Or.inr ⟨x, hx, rfl⟩

/-- The product of the classes of two Gauss codes on a circle is the class of the spliced
code. -/
theorem Space.ofWords_mul_ofWords {u v : Fin 1 → List ℕ} (hu : IsCode u) (hv : IsCode v) :
    Space.ofWords R u * Space.ofWords R v = Space.ofWords R (sumWords 0 u v) := by
  rw [Space.ofWords_of_isCode R hu, Space.ofWords_of_isCode R hv]
  exact Space.connectedSum_of_mk 0 hu hv

/-- The coproduct of chord diagrams on a circle is multiplicative: the coproduct of a connected
sum is the product of the coproducts. -/
theorem comul_mul (x y : Space R 1) : comul R 1 (x * y) = comul R 1 x * comul R 1 y := by
  have h : (LinearMap.mul R (Space R 1)).compr₂ (comul R 1)
      = (LinearMap.mul R (Space R 1 ⊗[R] Space R 1)).compl₁₂ (comul R 1) (comul R 1) := by
    refine Space.hom_ext fun D => Space.hom_ext fun E => ?_
    obtain ⟨u, hu, rfl⟩ := D.exists_mk
    obtain ⟨v, hv, rfl⟩ := E.exists_mk
    rw [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
      LinearMap.mul_apply', ← Space.ofWords_of_isCode R hu, ← Space.ofWords_of_isCode R hv,
      Space.ofWords_mul_ofWords R hu hv, comul_ofWords R (hu.sumWords 0 hv), comul_ofWords R hu,
      comul_ofWords R hv]
    unfold comulWords
    rw [toFinset_flat_sumWords, sum_powerset_union_image injective_two_mul_add_one
      injective_two_mul two_mul_add_one_ne_two_mul, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun J₁ _ => Finset.sum_congr rfl fun J₂ _ => ?_
    rw [Algebra.TensorProduct.tmul_mul_tmul, restrict_sumWords,
      image_union_image_sdiff injective_two_mul_add_one injective_two_mul
        two_mul_add_one_ne_two_mul, restrict_sumWords,
      Space.ofWords_mul_ofWords R (hu.restrict _) (hv.restrict _),
      Space.ofWords_mul_ofWords R (hu.restrict _) (hv.restrict _)]
  exact LinearMap.congr_fun (LinearMap.congr_fun h x) y

/-! ### The bialgebra of chord diagrams -/

/-- The coproduct of the unit of the algebra of chord diagrams. -/
theorem comul_one : comul R 1 (1 : Space R 1) = (1 : Space R 1) ⊗ₜ[R] (1 : Space R 1) := by
  have h0 : (flat fun _ : Fin 1 => ([] : List ℕ)).toFinset = ∅ := by
    ext x
    simp [mem_flat]
  have h1 : ∀ J : Finset ℕ, restrict (fun _ : Fin 1 => ([] : List ℕ)) J = fun _ => [] :=
    fun J => rfl
  rw [Space.one_eq_of, comul_of_mk R isCode_empty, h0, Finset.powerset_empty,
    Finset.sum_singleton]
  simp only [h1]

/-- Applying a functional to the second factor is applying it to the first factor of the
exchanged tensor. -/
theorem lTensor_eq_comm_rTensor_comm {M : Type*} [AddCommMonoid M] [Module R M] (φ : M →ₗ[R] R)
    (z : M ⊗[R] M) :
    LinearMap.lTensor M φ z
      = TensorProduct.comm R R M (LinearMap.rTensor M φ (TensorProduct.comm R M M z)) := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | tmul a b => rfl

/-- The coalgebra of chord diagrams on a circle modulo the four-term relations: the coproduct is
`ChordDiagram.comul` and the counit is the one of `ChordDiagram.Space.unitCounit`. -/
instance Space.instCoalgebra : Coalgebra R (Space R 1) where
  comul := comul R 1
  counit := (Space.unitCounit R).2
  coassoc := LinearMap.ext fun x => comul_coassoc R x
  rTensor_counit_comp_comul := LinearMap.ext fun x => by
    rw [LinearMap.comp_apply, TensorProduct.mk_apply,
      ← (TensorProduct.lid R (Space R 1)).symm_apply_eq.mpr (lid_rTensor_counit_comul R x).symm]
    rfl
  lTensor_counit_comp_comul := LinearMap.ext fun x => by
    have h := (TensorProduct.lid R (Space R 1)).symm_apply_eq.mpr
      (lid_rTensor_counit_comul R x).symm
    rw [LinearMap.comp_apply, lTensor_eq_comm_rTensor_comm, comm_comul, ← h]
    rfl

/-- The bialgebra of chord diagrams on a circle modulo the four-term relations. -/
instance Space.instBialgebra : Bialgebra R (Space R 1) :=
  Bialgebra.mk' R (Space R 1) (Space.unitCounit_snd_one R)
    (fun {a b} => Space.unitCounit_snd_mul R a b) (comul_one R) (fun {a b} => comul_mul R a b)

end ChordDiagram

end
