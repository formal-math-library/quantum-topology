/-
Piecewise affine bijections built cell by cell.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Cell
import Canon.Other.Proofs.Lemmas.Manifold.PL.Glue
import Mathlib.Order.Preorder.Finite

/-!
# Families of cells and cones

Let finitely many compact sets, indexed by an ordered type, have disjoint open parts, the open part
of one being what is left after the sets below it are taken away.  If two such families are
indexed alike and their corresponding members are cells bounded by the members below, or both
cones over the members below from their centres, then a piecewise affine bijection of the unions
carries each member to its partner; on the cones it is linear along the rays.

## Main results

* `Canon.GluingSpines.exists_cellwise_bijection`
-/

noncomputable section

open Set Topology
open Canon.Ends

namespace Canon.GluingSpines

variable {ι : Type*} [PartialOrder ι] {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The union of the members below a given one. -/
def lowerPart (C : ι → Set E) (i : ι) : Set E :=
  ⋃ j ∈ Iio i, C j

/-- Compact sets with disjoint open parts, each containing the ones below it and a centre of
its own. -/
structure IsCellFamily (C : ι → Set E) (c : ι → E) : Prop where
  /-- The members are compact. -/
  isCompact : ∀ i, IsCompact (C i)
  /-- A member contains the ones below it. -/
  mono : Monotone C
  /-- The centre is in the open part. -/
  centre_mem : ∀ i, c i ∈ C i \ lowerPart C i
  /-- The open parts are disjoint. -/
  eq_of_mem : ∀ i j x, x ∈ C i \ lowerPart C i → x ∈ C j \ lowerPart C j → i = j

/-- A cone over `B` from `c`, with `c` in it also when `B` is empty, whose rays meet only at
`c`, the base lying on finitely many hyperplanes off `c`. -/
def IsConeCell (c : E) (B X : Set E) : Prop :=
  X = insert c (coneOver c B) ∧
    (∃ Λ : Set (E →ᴬ[ℝ] ℝ), Λ.Finite ∧ ∀ y ∈ B, ∃ ℓ ∈ Λ, ℓ c = 0 ∧ ℓ y = 1) ∧
    ∀ y ∈ B, ∀ z ∈ B, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1,
      c + s • (y - c) = c + t • (z - c) → y = z ∧ s = t

omit [NormedSpace ℝ E] in
/-- The part below a member lies in it. -/
theorem IsCellFamily.lowerPart_subset {C : ι → Set E} {c : ι → E} (h : IsCellFamily C c) (i : ι) :
    lowerPart C i ⊆ C i :=
  iUnion₂_subset fun _ hj ↦ h.mono (le_of_lt hj)

/-- A bijection of the bases of two cone cells extends linearly along the rays. -/
theorem IsConeCell.exists_extend {c : E} {B X : Set E} {c' : F} {B' X' : Set F}
    (h : IsConeCell c B X) (h' : IsConeCell c' B' X') (hB : IsCompact B) {φ : E → F}
    (hφ : IsPiecewiseAffineBijOn φ B B') :
    ∃ g, IsPiecewiseAffineBijOn g X X' ∧ EqOn g φ B ∧ g c = c' ∧
      ∀ y ∈ B, ∀ t ∈ Icc (0 : ℝ) 1, g (c + t • (y - c)) = c' + t • (φ y - c') := by
  obtain ⟨rfl, ⟨Λ, hΛ, hℓ⟩, huniq⟩ := h
  obtain ⟨rfl, ⟨Λ', -, hℓ'⟩, huniq'⟩ := h'
  rcases B.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · obtain rfl : B' = ∅ := by rw [← hφ.bijOn.image_eq, image_empty]
    refine ⟨fun _ ↦ c', ⟨(isPiecewiseAffineOn_continuousAffineMap
      (ContinuousAffineMap.const ℝ E c') _).congr fun _ _ ↦ rfl, ?_⟩, fun _ h ↦ h.elim, rfl,
      fun _ h ↦ h.elim⟩
    simp [coneOver, BijOn, MapsTo, InjOn, SurjOn]
  have hc : c ∈ coneOver c B := by
    simpa using add_smul_mem_coneOver (v := c) hy₀ (t := 0) ⟨le_rfl, zero_le_one⟩
  have hc' : c' ∈ coneOver c' B' := by
    simpa using add_smul_mem_coneOver (v := c') (hφ.bijOn.mapsTo hy₀) (t := 0) ⟨le_rfl, zero_le_one⟩
  rw [insert_eq_of_mem hc, insert_eq_of_mem hc']
  obtain ⟨g, hg, hval⟩ :=
    exists_isPiecewiseAffineOn_coneOver hB hφ.isPiecewiseAffineOn c c' hΛ hℓ huniq
  have hne : ∀ w ∈ B', w - c' ≠ 0 := fun w hw h ↦ by
    obtain ⟨ℓ, -, h0, h1⟩ := hℓ' w hw
    rw [sub_eq_zero.1 h, h0] at h1
    exact zero_ne_one h1
  refine ⟨g, ⟨hg, ?_, ?_, ?_⟩, fun y hy ↦ ?_, ?_, hval⟩
  · rintro _ ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
    show g (c + t • (y - c)) ∈ _
    rw [hval y hy t ht]
    exact add_smul_mem_coneOver (hφ.bijOn.mapsTo hy) ht
  · rintro _ ⟨⟨y, s⟩, ⟨hy, hs⟩, rfl⟩ _ ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩ h
    simp only at h hy hz hs ht ⊢
    rw [hval y hy s hs, hval z hz t ht] at h
    rcases hs.1.eq_or_lt with rfl | hs0 <;> rcases ht.1.eq_or_lt with rfl | ht0
    · simp
    · simp [hne _ (hφ.bijOn.mapsTo hz), ht0.ne'] at h
    · simp [hne _ (hφ.bijOn.mapsTo hy), hs0.ne'] at h
    · obtain ⟨hyz, rfl⟩ := huniq' _ (hφ.bijOn.mapsTo hy) _ (hφ.bijOn.mapsTo hz) s ⟨hs0, hs.2⟩
        t ⟨ht0, ht.2⟩ h
      rw [hφ.bijOn.injOn hy hz hyz]
  · rintro _ ⟨⟨w, t⟩, ⟨hw, ht⟩, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hφ.bijOn.surjOn hw
    exact ⟨_, add_smul_mem_coneOver hy ht, hval y hy t ht⟩
  · simpa using hval y hy 1 ⟨zero_le_one, le_rfl⟩
  · simpa using hval y₀ hy₀ 0 ⟨le_rfl, zero_le_one⟩

section Family

variable [Finite ι] {C : ι → Set E} {c : ι → E} {C' : ι → Set F} {c' : ι → F}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Every point of a member is in the open part of one at most as high. -/
theorem exists_le_mem_openPart {i : ι} {x : E} (hx : x ∈ C i) :
    ∃ j ≤ i, x ∈ C j \ lowerPart C j := by
  obtain ⟨j, ⟨hji, hj⟩, hmin⟩ :=
    Set.Finite.exists_minimal (toFinite {j | j ≤ i ∧ x ∈ C j}) ⟨i, le_rfl, hx⟩
  refine ⟨j, hji, hj, fun hlow ↦ ?_⟩
  obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 hlow
  exact (mem_Iio.1 hk).not_ge (hmin ⟨hk.le.trans hji, hxk⟩ hk.le)

omit [NormedSpace ℝ E] in
/-- A member containing a point contains the member whose open part has it. -/
theorem IsCellFamily.le_of_mem (h : IsCellFamily C c) {i j : ι} {x : E}
    (hi : x ∈ C i \ lowerPart C i) (hj : x ∈ C j) : i ≤ j := by
  obtain ⟨k, hk, hxk⟩ := exists_le_mem_openPart hj
  exact h.eq_of_mem i k x hi hxk ▸ hk

omit [NormedSpace ℝ E] in
/-- The part below a member is compact. -/
theorem IsCellFamily.isCompact_lowerPart (h : IsCellFamily C c) (i : ι) :
    IsCompact (lowerPart C i) :=
  (toFinite (Iio i)).isCompact_biUnion fun j _ ↦ h.isCompact j

/-- Corresponding families of cells and cones are matched by a piecewise affine bijection. -/
theorem exists_cellwise_bijection [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hC : IsCellFamily C c) (hC' : IsCellFamily C' c')
    (cones : Set ι)
    (hcone : ∀ i ∈ cones, IsConeCell (c i) (lowerPart C i) (C i) ∧
      IsConeCell (c' i) (lowerPart C' i) (C' i))
    (hcell : ∀ i ∉ cones, ∃ n, IsPLCell n (C i) (lowerPart C i) ∧
      IsPLCell n (C' i) (lowerPart C' i)) :
    ∃ g, IsPiecewiseAffineBijOn g (⋃ i, C i) (⋃ i, C' i) ∧
      (∀ i, g '' C i = C' i ∧ g (c i) = c' i) ∧
      ∀ i ∈ cones, ∀ y ∈ lowerPart C i, ∀ t ∈ Icc (0 : ℝ) 1,
          g (c i + t • (y - c i)) = c' i + t • (g y - c' i) := by
  classical
  have := Fintype.ofFinite ι
  let good : (E → F) → ι → Prop := fun g i ↦ IsPiecewiseAffineBijOn g (C i) (C' i) ∧
    g (c i) = c' i ∧
    (i ∈ cones → ∀ y ∈ lowerPart C i, ∀ t ∈ Icc (0 : ℝ) 1,
        g (c i + t • (y - c i)) = c' i + t • (g y - c' i))
  -- the partner of the open part is the open part
  have hopen : ∀ g : E → F, ∀ i, (∀ j ≤ i, g '' C j = C' j) → InjOn g (C i) →
      ∀ x ∈ C i \ lowerPart C i, g x ∈ C' i \ lowerPart C' i := by
    intro g i himg hinj x hx
    refine ⟨himg i le_rfl ▸ mem_image_of_mem g hx.1, fun hlow ↦ ?_⟩
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hlow
    obtain ⟨y, hy, hyx⟩ := (himg j hj.le).symm ▸ hxj
    exact hx.2 (mem_biUnion hj (hinj (hC.mono hj.le hy) hx.1 hyx ▸ hy))
  -- a bijection on the members below gives one of the parts below
  have hlower : ∀ g : E → F, ∀ i, (∀ j < i, good g j) →
      IsPiecewiseAffineBijOn g (lowerPart C i) (lowerPart C' i) := by
    intro g i hg
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine isPiecewiseAffineOn_of_finite_cover (s := fun j : Iio i ↦ C j)
        (fun j ↦ (hC.isCompact j).isClosed) (fun x hx ↦ ?_)
        fun j ↦ ((hg j j.2).1.isPiecewiseAffineOn).mono inter_subset_right
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx
      exact mem_iUnion.2 ⟨⟨j, hj⟩, hxj⟩
    · intro x hx
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx
      exact mem_biUnion hj ((hg j hj).1.bijOn.mapsTo hxj)
    · intro x hx y hy hxy
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx
      obtain ⟨k, hk, hyk⟩ := mem_iUnion₂.1 hy
      obtain ⟨j', hj', hxj'⟩ := exists_le_mem_openPart hxj
      obtain ⟨k', hk', hyk'⟩ := exists_le_mem_openPart hyk
      have hlt : ∀ {m m' : ι}, m ∈ Iio i → m' ≤ m → m' < i := fun h h' ↦ h'.trans_lt h
      have hjj := hopen g j' (fun m hm ↦ (hg m (hlt hj (hm.trans hj'))).1.bijOn.image_eq)
        (hg j' (hlt hj hj')).1.bijOn.injOn x hxj'
      have hkk := hopen g k' (fun m hm ↦ (hg m (hlt hk (hm.trans hk'))).1.bijOn.image_eq)
        (hg k' (hlt hk hk')).1.bijOn.injOn y hyk'
      obtain rfl := hC'.eq_of_mem _ _ _ hjj (hxy ▸ hkk)
      exact (hg j' (hlt hj hj')).1.bijOn.injOn hxj'.1 hyk'.1 hxy
    · intro z hz
      obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.1 hz
      obtain ⟨x, hx, rfl⟩ := (hg j hj).1.bijOn.surjOn hzj
      exact ⟨x, mem_biUnion hj hx, rfl⟩
  suffices h : ∀ S : Finset ι, (∀ i ∈ S, ∀ j ≤ i, j ∈ S) → ∃ g, ∀ i ∈ S, good g i by
    obtain ⟨g, hg⟩ := h Finset.univ fun _ _ _ _ ↦ Finset.mem_univ _
    replace hg := fun i ↦ hg i (Finset.mem_univ i)
    refine ⟨g, ⟨?_, ?_, ?_, ?_⟩, fun i ↦ ⟨(hg i).1.bijOn.image_eq, (hg i).2.1⟩,
      fun i ↦ (hg i).2.2⟩
    · exact isPiecewiseAffineOn_of_finite_cover (s := C) (fun i ↦ (hC.isCompact i).isClosed)
        subset_rfl fun i ↦ (hg i).1.isPiecewiseAffineOn.mono inter_subset_right
    · intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨i, (hg i).1.bijOn.mapsTo hi⟩
    · intro x hx y hy hxy
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      obtain ⟨j, hj⟩ := mem_iUnion.1 hy
      obtain ⟨i', -, hxi⟩ := exists_le_mem_openPart hi
      obtain ⟨j', -, hyj⟩ := exists_le_mem_openPart hj
      have hii := hopen g i' (fun m _ ↦ (hg m).1.bijOn.image_eq) (hg i').1.bijOn.injOn x hxi
      have hjj := hopen g j' (fun m _ ↦ (hg m).1.bijOn.image_eq) (hg j').1.bijOn.injOn y hyj
      obtain rfl := hC'.eq_of_mem _ _ _ hii (hxy ▸ hjj)
      exact (hg i').1.bijOn.injOn hxi.1 hyj.1 hxy
    · intro z hz
      obtain ⟨i, hi⟩ := mem_iUnion.1 hz
      obtain ⟨x, hx, rfl⟩ := (hg i).1.bijOn.surjOn hi
      exact ⟨x, mem_iUnion.2 ⟨i, hx⟩, rfl⟩
  intro S
  induction S using Finset.strongInduction with
  | _ S ih =>
    intro hS
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ ↦ 0, fun i hi ↦ absurd hi (Finset.notMem_empty i)⟩
    obtain ⟨i, hi, hmax⟩ := S.exists_maximal hne
    have hmax' : ∀ j ∈ S, i ≤ j → j = i := fun j hj hij ↦ le_antisymm (hmax hj hij) hij
    have hclosed : ∀ j ∈ S.erase i, ∀ k ≤ j, k ∈ S.erase i := fun j hj k hk ↦ by
      rw [Finset.mem_erase] at hj ⊢
      exact ⟨fun h ↦ hj.1 (hmax' j hj.2 (h ▸ hk)), hS j hj.2 k hk⟩
    obtain ⟨g, hg⟩ := ih _ (Finset.erase_ssubset hi) hclosed
    have hlt : ∀ j < i, good g j := fun j hj ↦
      hg j (Finset.mem_erase.2 ⟨hj.ne, hS i hi j hj.le⟩)
    have hlow := hlower g i hlt
    obtain ⟨h, hh, hhg, hhc, hline⟩ : ∃ h, IsPiecewiseAffineBijOn h (C i) (C' i) ∧
        EqOn h g (lowerPart C i) ∧ h (c i) = c' i ∧
        (i ∈ cones → ∀ y ∈ lowerPart C i, ∀ t ∈ Icc (0 : ℝ) 1,
            h (c i + t • (y - c i)) = c' i + t • (g y - c' i)) := by
      by_cases hn : i ∈ cones
      · obtain ⟨h₁, h₂⟩ := hcone i hn
        obtain ⟨h, hh, hhg, hhc, hline⟩ :=
          h₁.exists_extend h₂ (hC.isCompact_lowerPart i) hlow
        exact ⟨h, hh, hhg, hhc, fun _ ↦ hline⟩
      · obtain ⟨n, h₁, h₂⟩ := hcell i hn
        obtain ⟨h, hh, hhg, hhc⟩ := h₁.exists_extend h₂ hlow (hC.centre_mem i).1
          (hC.centre_mem i).2 (hC'.centre_mem i).1 (hC'.centre_mem i).2
        exact ⟨h, hh, hhg, hhc, fun h' ↦ absurd h' hn⟩
    let f : E → F := fun x ↦ if x ∈ C i then h x else g x
    have hfi : EqOn f h (C i) := fun x hx ↦ if_pos hx
    have hfg : ∀ j ∈ S.erase i, EqOn f g (C j) := fun j hj x hx ↦ by
      simp only [f]
      split_ifs with hxi
      · obtain ⟨m, hmi, hxm⟩ := exists_le_mem_openPart hxi
        have hmj : m ≤ j := hC.le_of_mem hxm hx
        have hm : m < i := hmi.lt_of_ne fun e ↦ (Finset.mem_erase.1 hj).1
          (hmax' j (Finset.mem_erase.1 hj).2 (e ▸ hmj))
        exact hhg (mem_biUnion hm hxm.1)
      · rfl
    refine ⟨f, fun j hj ↦ ?_⟩
    rcases eq_or_ne j i with rfl | hji
    · refine ⟨⟨hh.isPiecewiseAffineOn.congr hfi, hh.bijOn.congr hfi.symm⟩,
        (hfi (hC.centre_mem j).1).trans hhc, fun hn y hy t ht ↦ ?_⟩
      rw [hfi (by rw [(hcone j hn).1.1]; exact Or.inr (add_smul_mem_coneOver hy ht)),
        hline hn y hy t ht, hfi (hC.lowerPart_subset j hy), hhg hy]
    · have hj' := Finset.mem_erase.2 ⟨hji, hj⟩
      obtain ⟨h₁, h₂, h₃⟩ := hg j hj'
      refine ⟨⟨h₁.isPiecewiseAffineOn.congr (hfg j hj'), h₁.bijOn.congr (hfg j hj').symm⟩,
        (hfg j hj' (hC.centre_mem j).1).trans h₂, fun hn y hy t ht ↦ ?_⟩
      rw [hfg j hj' (by rw [(hcone j hn).1.1]; exact Or.inr (add_smul_mem_coneOver hy ht)),
        hfg j hj' (hC.lowerPart_subset j hy)]
      exact h₃ hn y hy t ht

end Family

end Canon.GluingSpines
