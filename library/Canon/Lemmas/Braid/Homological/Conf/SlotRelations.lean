import Canon.Lemmas.Braid.Homological.Config.SlotSections
import Canon.Lemmas.SingularHomology.EuclideanDegree

/-!
# Relations between the classes of planar slots

The class of planar slots is the intersection number with the lifted product of the zero sets of
the coordinates.  It does not change when the slots shrink around the zero sets or when the
coordinates keep their signs outside closed sets inside the slots; it splits with a slot; it
changes its sign with a coordinate and with a transposition of the slots; and the lift of a
homeomorphism pulls it back to the class of the preimage, moved by a covering transformation.

## Main definitions and results

* `Braid.Config.PlanarSlots.Restricts D' D`: smaller slots with the same branches.
* `Braid.SlotData.localClass_reindex`: other coordinates and shifted branches on the same
  configurations.
* `Braid.Config.PlanarSlots.localClass_eq_of_restricts`,
  `Braid.Config.PlanarSlots.localClass_eq_of_height`,
  `Braid.Config.PlanarSlots.localClass_eq_add`, `Braid.Config.PlanarSlots.localClass_eq_neg`,
  `Braid.Config.PlanarSlots.localClass_swap`, `Braid.Config.PlanarSlots.lift_comp_localClass`.
-/

open CategoryTheory Set Metric Function AlgebraicTopology UnorderedConfigurationSpace

open scoped Real

namespace LogCover

variable {C : Type*} [TopologicalSpace C] {ι : Type*} {g : ι → C → ℂ}

/-- A covering transformation as a continuous map. -/
noncomputable def deckMap (a : ι → ℤ) : C(Total g, Total g) :=
  ⟨deck a, continuous_deck a⟩

omit [TopologicalSpace C] in
/-- A covering transformation is injective. -/
theorem deck_injective (a : ι → ℤ) : Injective (deck a : Total g → Total g) := fun x y h => by
  simpa [← deck_add, deck_zero] using congrArg (deck (-a)) h

end LogCover

namespace Braid

namespace SlotData

variable {M : Type} [TopologicalSpace M] {n : ℕ} {κ : Type} [Finite κ]
  {g : κ → UnorderedConfigurationSpace (Fin n) M → ℂ} (R : Type) [CommRing R]

/-- **Other coordinates and shifted branches.**  If `D'` has the configurations of `D`, branches
moved by `2 π i a` and the coordinate vector of `D` followed by a map `f`, its class is that of `D`
after the covering transformation `-a`, followed by `f`. -/
theorem localClass_reindex (D D' : SlotData g) (a : κ → ℤ) (f : C(Fin n → ℝ, Fin n → ℝ))
    (hf : MapsTo f ({0}ᶜ : Set (Fin n → ℝ)) ({0}ᶜ : Set (Fin n → ℝ))) (hf0 : f 0 = 0)
    (hC : D'.Conf = D.Conf)
    (hb : ∀ k c (h : c ∈ D.Conf) (h' : c ∈ D'.Conf),
      D'.branch k ⟨c, h'⟩ = D.branch k ⟨c, h⟩ + a k * (2 * π * Complex.I))
    (hc : ∀ c (h : c ∈ D.Conf) (h' : c ∈ D'.Conf), D'.coordVec ⟨c, h'⟩ = f (D.coordVec ⟨c, h⟩))
    (k : ℕ) :
    D'.chart.localClass R k =
      HomologicalComplex.homologyMap (singularChainMap R (LogCover.deckMap (g := g) (-a))) k ≫
        D.chart.localClass R k ≫
          relativeHomology.map R f (subset_univ _) (subset_univ _) (mapsTo_univ _ _) hf k := by
  have hs : ∀ c (h' : c ∈ D'.Conf),
      LogCover.deck (-a) (D'.sheet ⟨c, h'⟩) = D.sheet ⟨c, hC.le h'⟩ := fun c h' =>
    LogCover.ext rfl fun i => by
      rw [LogCover.log_deck]
      show D'.branch i ⟨c, h'⟩ + _ = D.branch i ⟨c, _⟩
      rw [hb i c (hC.le h') h', Pi.neg_apply, Int.cast_neg]
      ring
  have hU : MapsTo (LogCover.deckMap (-a)) D'.chart.nhd D.chart.nhd := by
    rintro _ ⟨⟨c, hc'⟩, rfl⟩
    exact ⟨⟨c, hC.le hc'⟩, (hs c hc').symm⟩
  let c' : ZeroSetChart (LogCover.Total g) (Fin n → ℝ) :=
    { nhd := D'.chart.nhd
      isOpen_nhd := D'.chart.isOpen_nhd
      toMap := ⟨fun y => D.chart.toMap ⟨LogCover.deck (-a) y, hU y.2⟩,
        D.chart.toMap.continuous.comp
          (Continuous.subtype_mk ((LogCover.continuous_deck _).comp continuous_subtype_val) _)⟩
      isClosed_zeroSet := by
        have h := D.chart.isClosed_zeroSet.preimage (LogCover.continuous_deck (g := g) (-a))
        convert h using 1
        ext y
        constructor
        · rintro ⟨y', hy', rfl⟩
          exact ⟨⟨_, hU y'.2⟩, hy', rfl⟩
        · rintro ⟨⟨_, ⟨c, hc'⟩, rfl⟩, h0, he⟩
          have hy : D'.sheet ⟨c, hC.ge hc'⟩ = y :=
            LogCover.deck_injective (-a) ((hs c (hC.ge hc')).trans he)
          refine ⟨⟨y, hy ▸ mem_range_self _⟩, ?_, rfl⟩
          show D.chart.toMap ⟨_, _⟩ = 0
          simp only [← he]
          exact h0 }
  have h1 := D.chart.localClass_comp_map R c' (LogCover.deckMap (-a)) hU (fun y => rfl)
    (fun y hy => by
      obtain ⟨⟨c, hc'⟩, he⟩ := D.chart.zeroSet_subset hy
      exact ⟨⟨c, hC.ge hc'⟩,
        LogCover.deck_injective (-a) ((hs c (hC.ge hc')).trans he)⟩) k
  rw [← Category.assoc, h1]
  refine c'.localClass_postcomp R f hf D'.chart rfl ?_ hf0 k
  rintro ⟨_, ⟨c, hc'⟩, rfl⟩
  exact hc c (hC.le hc') hc'

end SlotData

namespace Config

namespace PlanarSlots

variable {P : Finset (ball (0 : ℂ) 1)} {n : ℕ} {D D' : PlanarSlots P n}

/-- The slots of `D'` lie in those of `D`, and the branches of `D'` are those of `D`. -/
structure Restricts (D' D : PlanarSlots P n) : Prop where
  /-- The slots lie in those of `D`. -/
  slot_subset : ∀ k, D'.slot k ⊆ D.slot k
  /-- The branches at the points agree. -/
  prodLog_eq : ∀ k, ∀ z ∈ D'.slot k, D'.prodLog k z.1 = D.prodLog k z.1
  /-- The branches at the pairs of points agree. -/
  sepLog_eq : ∀ k l, k < l → ∀ z ∈ D'.slot k, ∀ w ∈ D'.slot l,
    D'.sepLog k l z.1 w.1 = D.sepLog k l z.1 w.1

/-- Then the two branches agree. -/
theorem Restricts.branch_eq (h : Restricts D' D) (a : Fin 2) (c : Space P n)
    (hc : c ∈ D'.toSlotData.Conf) :
    D'.toSlotData.branch a ⟨c, hc⟩ =
      D.toSlotData.branch a ⟨c, slots_mono h.slot_subset hc⟩ := by
  obtain ⟨w, hw, rfl⟩ := hc
  fin_cases a
  · refine (D'.branch_zero_mk w hw).trans (Eq.trans ?_
      (D.branch_zero_mk w fun k => h.slot_subset k (hw k)).symm)
    exact Finset.sum_congr rfl fun k _ => h.prodLog_eq k _ (hw k)
  · refine (D'.branch_one_mk w hw).trans (Eq.trans ?_
      (D.branch_one_mk w fun k => h.slot_subset k (hw k)).symm)
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l hl =>
      h.sepLog_eq k l (Finset.mem_Ioi.1 hl) _ (hw k) _ (hw l)

variable (R : Type) [CommRing R]

/-- Shrinking the slots around the zero sets keeps the class. -/
theorem localClass_eq_of_restricts (h : Restricts D' D)
    (hf : ∀ k, ∀ z ∈ D'.slot k, D'.height k z.1 = D.height k z.1)
    (hZ : ∀ k, ∀ z ∈ D.slot k, D.height k z.1 = 0 → z ∈ D'.slot k) (m : ℕ) :
    D'.toSlotData.chart.localClass R m = D.toSlotData.chart.localClass R m :=
  D.toSlotData.localClass_eq_of_slot_subset R D'.toSlotData h.slot_subset
    (fun k z hz => hf k z hz) h.branch_eq (fun k z hz h0 => hZ k z hz h0) m

/-- Coordinates with the same sign outside closed sets inside the slots give the same class. -/
theorem localClass_eq_of_height (h : Restricts D' D) (hs : ∀ k, D.slot k ⊆ D'.slot k)
    (K : Fin n → Set (UnmarkedPoint P)) (hK : ∀ k, IsClosed (K k))
    (hKU : ∀ k, K k ⊆ D.slot k)
    (hsign : ∀ k, ∀ z ∈ D.slot k, z ∉ K k → 0 < D.height k z.1 * D'.height k z.1) (m : ℕ) :
    D'.toSlotData.chart.localClass R m = D.toSlotData.chart.localClass R m :=
  D.toSlotData.localClass_eq_of_mul_pos R D'.toSlotData
    (funext fun k => Subset.antisymm (h.slot_subset k) (hs k))
    (fun a c _ h' => h.branch_eq a c h') K hK hKU (fun k z hz _ hzK => hsign k z hz hzK) m

/-- **A slot that falls into two pieces splits the class.** -/
theorem localClass_eq_add {A B : PlanarSlots P n} (hA : Restricts A D) (hB : Restricts B D)
    (hfA : ∀ k, ∀ z ∈ A.slot k, A.height k z.1 = D.height k z.1)
    (hfB : ∀ k, ∀ z ∈ B.slot k, B.height k z.1 = D.height k z.1) (j : Fin n)
    (hoA : ∀ k, k ≠ j → D.slot k ⊆ A.slot k) (hoB : ∀ k, k ≠ j → D.slot k ⊆ B.slot k)
    (hu : D.slot j ⊆ A.slot j ∪ B.slot j) (hd : Disjoint (A.slot j) (B.slot j)) (m : ℕ) :
    D.toSlotData.chart.localClass R m =
      A.toSlotData.chart.localClass R m + B.toSlotData.chart.localClass R m :=
  D.toSlotData.localClass_split R A.toSlotData B.toSlotData j hA.slot_subset hB.slot_subset
    (fun k hk => Subset.antisymm (hA.slot_subset k) (hoA k hk))
    (fun k hk => Subset.antisymm (hB.slot_subset k) (hoB k hk)) hu hd
    (fun k z hz => hfA k z hz) (fun k z hz => hfB k z hz) hA.branch_eq hB.branch_eq m

/-- **Changing the sign of one coordinate** changes the sign of the class. -/
theorem localClass_eq_neg (h : Restricts D' D) (hs : ∀ k, D.slot k ⊆ D'.slot k) (j : Fin n)
    (hj : ∀ z ∈ D.slot j, D'.height j z.1 = -D.height j z.1)
    (hf : ∀ k, k ≠ j → ∀ z ∈ D.slot k, D'.height k z.1 = D.height k z.1) :
    D'.toSlotData.chart.localClass R n = -D.toSlotData.chart.localClass R n := by
  let f : C(Fin n → ℝ, Fin n → ℝ) :=
    ⟨fun x => update x j (-x j), continuous_id.update j (continuous_apply j).neg⟩
  have hf' : MapsTo f ({0}ᶜ : Set (Fin n → ℝ)) ({0}ᶜ : Set (Fin n → ℝ)) := fun x hx h0 => by
    refine hx (funext fun i => ?_)
    have h1 := congrFun (show update x j (-x j) = 0 from h0) i
    by_cases hi : i = j
    · subst hi
      simpa using h1
    · simpa [hi] using h1
  have hC : D'.toSlotData.Conf = D.toSlotData.Conf :=
    congrArg slots (funext fun k => Subset.antisymm (h.slot_subset k) (hs k))
  rw [D.toSlotData.localClass_reindex R D'.toSlotData 0 f hf'
    (funext fun i => by by_cases hi : i = j <;> simp [f, hi]) hC ?_ ?_ n]
  · have e : relativeHomology.map R f (subset_univ _) (subset_univ _) (mapsTo_univ _ _) hf' n =
        -𝟙 _ := by
      have := relativeHomology.map_neg_coord R j (fun _ => rfl) hf'
      rwa [Fintype.card_fin] at this
    rw [e, Preadditive.comp_neg, Category.comp_id, neg_zero,
      show LogCover.deckMap (0 : Fin 2 → ℤ) = ContinuousMap.id _ from
        ContinuousMap.ext LogCover.deck_zero,
      singularChainMap_id, HomologicalComplex.homologyMap_id, Category.id_comp]
  · intro a c hc hc'
    rw [h.branch_eq a c hc', Pi.zero_apply, Int.cast_zero, zero_mul, add_zero]
  · rintro _ ⟨w, hw, rfl⟩ h'
    have hw' : ∀ k, w.1 k ∈ D'.slot k := fun k => hs k (hw k)
    funext i
    show D'.toSlotData.coordVec ⟨mk w, _⟩ i =
      update (D.toSlotData.coordVec ⟨mk w, _⟩) j (-D.toSlotData.coordVec ⟨mk w, _⟩ j) i
    rw [D'.toSlotData.coordVec_mk w hw' i]
    by_cases hi : i = j
    · subst hi
      rw [update_self, D.toSlotData.coordVec_mk w hw i]
      exact hj _ (hw i)
    · rw [update_of_ne hi, D.toSlotData.coordVec_mk w hw i]
      exact hf i hi _ (hw i)

/-- **Exchanging two slots.**  If `D'` is `D` with the slots `j`, `l` exchanged and the branch of
the second function moved by `2 π i b`, its class is minus that of `D` after the covering
transformation `(0, -b)`. -/
theorem localClass_swap {j l : Fin n} (hjl : j ≠ l) (b : ℤ)
    (hs : ∀ k, D'.slot k = D.slot (Equiv.swap j l k))
    (hf : ∀ k, ∀ z ∈ D'.slot k, D'.height k z.1 = D.height (Equiv.swap j l k) z.1)
    (hp : ∀ k, ∀ z ∈ D'.slot k, D'.prodLog k z.1 = D.prodLog (Equiv.swap j l k) z.1)
    (hb : ∀ w : Tuples P n, (∀ k, w.1 k ∈ D'.slot k) →
      ∑ k, ∑ i ∈ Finset.Ioi k, D'.sepLog k i (point w k) (point w i) =
        ∑ k, ∑ i ∈ Finset.Ioi k,
          D.sepLog k i (point w (Equiv.swap j l k)) (point w (Equiv.swap j l i)) +
          b * (2 * π * Complex.I)) :
    D'.toSlotData.chart.localClass R n =
      -(HomologicalComplex.homologyMap
          (singularChainMap R (LogCover.deckMap (g := funs (P := P) (n := n)) (-![0, b]))) n ≫
        D.toSlotData.chart.localClass R n) := by
  let π' : Equiv.Perm (Fin n) := Equiv.swap j l
  have hπ : ∀ k, π' (π' k) = k := Equiv.swap_apply_self j l
  let f : C(Fin n → ℝ, Fin n → ℝ) :=
    ⟨fun x => x ∘ π', continuous_pi fun i => continuous_apply (π' i)⟩
  have hf' : MapsTo f ({0}ᶜ : Set (Fin n → ℝ)) ({0}ᶜ : Set (Fin n → ℝ)) := fun x hx h0 =>
    hx (funext fun i => by simpa [f, hπ] using congrFun (show x ∘ π' = 0 from h0) (π' i))
  have hperm : ∀ w : Tuples P n, mk (permute π' w) = mk w := mk_permute π'
  have hmem : ∀ {w : Tuples P n}, (∀ k, w.1 k ∈ D'.slot k) →
      ∀ k, (permute π' w).1 k ∈ D.slot k := fun {w} hw k => by
    show w.1 (π' k) ∈ D.slot k
    have := hs (π' k) ▸ hw (π' k)
    rwa [hπ] at this
  have hC : D'.toSlotData.Conf = D.toSlotData.Conf := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨w, hw, rfl⟩
      exact ⟨permute π' w, hmem hw, hperm w⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact ⟨permute π' w, fun k => show (permute π' w).1 k ∈ D'.slot k by rw [hs k]; exact hw (π'
          k), hperm w⟩
  have key : ∀ (w : Tuples P n) (hw : ∀ k, w.1 k ∈ D'.slot k)
      (h : mk w ∈ D.toSlotData.Conf),
      (⟨mk w, h⟩ : slots D.slot) = ⟨mk (permute π' w), mem_image_of_mem _ (hmem hw)⟩ :=
    fun w _ _ => Subtype.ext (hperm w).symm
  rw [D.toSlotData.localClass_reindex R D'.toSlotData ![0, b] f hf' rfl hC ?_ ?_ n]
  · have e : relativeHomology.map R f (subset_univ _) (subset_univ _) (mapsTo_univ _ _) hf' n =
        -𝟙 _ := by
      have h := relativeHomology.map_comp_perm R π' (fun _ => rfl) hf'
      rw [Fintype.card_fin, show Equiv.Perm.sign π' = -1 from Equiv.Perm.sign_swap hjl] at h
      rw [h]
      simp
    rw [e, Preadditive.comp_neg, Category.comp_id, Preadditive.comp_neg]
  · rintro a _ hc ⟨w, hw, rfl⟩
    refine Eq.trans ?_ (congrArg (fun c => D.toSlotData.branch a c + _) (key w hw hc)).symm
    fin_cases a
    · refine (D'.branch_zero_mk w hw).trans ?_
      show _ = D.toSlotData.branch 0 ⟨mk (permute π' w), mem_image_of_mem _ (hmem hw)⟩ +
        ((0 : ℤ) : ℂ) * _
      rw [D.branch_zero_mk _ (hmem hw), Int.cast_zero, zero_mul, add_zero]
      refine (Finset.sum_congr rfl fun k _ => hp k _ (hw k)).trans ?_
      refine (Fintype.sum_equiv π' _ _ fun k => ?_)
      show _ = D.prodLog (π' k) (point w (π' (π' k)))
      rw [hπ]
      rfl
    · refine (D'.branch_one_mk w hw).trans ?_
      show _ = D.toSlotData.branch 1 ⟨mk (permute π' w), mem_image_of_mem _ (hmem hw)⟩ +
        (b : ℂ) * _
      rw [D.branch_one_mk _ (hmem hw)]
      exact hb w hw
  · rintro _ hc ⟨w, hw, rfl⟩
    refine Eq.trans ?_ (congrArg (fun c => f (D.toSlotData.coordVec c)) (key w hw hc)).symm
    funext i
    show D'.toSlotData.coordVec ⟨mk w, _⟩ i =
      D.toSlotData.coordVec ⟨mk (permute π' w), mem_image_of_mem _ (hmem hw)⟩ (π' i)
    rw [D'.toSlotData.coordVec_mk w hw i, D.toSlotData.coordVec_mk _ (hmem hw) (π' i)]
    refine (hf i _ (hw i)).trans ?_
    show _ = D.height (π' i) ((permute π' w).1 (π' i)).1
    simp [permute, hπ]
    rfl

/-- **Pull back along a lift.**  If the lift `F` of `h` carries the sheet of `D` to the translate
by `a` of the sheet of `D'`, the coordinates of `D'` to those of `D`, and the zero sets of `D'`
come from the slots of `D`, then the class of `D` is that of `D'` after `F` and the covering
transformation `-a`. -/
theorem lift_comp_localClass {h : discHomeoGroup P}
    {F : C(LogCover.Total (funs (P := P) (n := n)), LogCover.Total (funs (P := P) (n := n)))}
    (hFp : ∀ x, LogCover.proj (F x) = mapFun h (LogCover.proj x))
    (hFd : ∀ a x, F (LogCover.deck a x) = LogCover.deck a (F x))
    (hmaps : ∀ k, MapsTo (pointMap h) (D.slot k) (D'.slot k)) (a : Fin 2 → ℤ)
    (hsheet : ∀ (w : Tuples P n) (hw : ∀ j, w.1 j ∈ D.slot j),
      F (D.toSlotData.sheet ⟨mk w, mem_image_of_mem _ hw⟩) =
        LogCover.deck a (D'.toSlotData.sheet
          ⟨mk ⟨pointMap h ∘ w.1, (pointMap_injective h).comp w.2⟩,
            mem_image_of_mem _ fun j => hmaps j (hw j)⟩))
    (hf : ∀ k, ∀ z ∈ D.slot k, D.height k z.1 = D'.height k (pointMap h z).1)
    (hZ : ∀ k z, pointMap h z ∈ D'.slot k → D'.height k (pointMap h z).1 = 0 → z ∈ D.slot k)
    (m : ℕ) :
    HomologicalComplex.homologyMap (singularChainMap R F) m ≫
      HomologicalComplex.homologyMap (singularChainMap R (LogCover.deckMap (-a))) m ≫
        D'.toSlotData.chart.localClass R m = D.toSlotData.chart.localClass R m := by
  rw [← Category.assoc, ← HomologicalComplex.homologyMap_comp, ← singularChainMap_comp]
  refine D'.toSlotData.localClass_comp_map R D.toSlotData _ (fun w hw => ?_) ?_ m
  · refine ⟨⟨pointMap h ∘ w.1, (pointMap_injective h).comp w.2⟩, fun j => hmaps j (hw j), ?_,
      fun j => hf j _ (hw j)⟩
    show LogCover.deck (-a) (F _) = _
    rw [hsheet w hw, ← LogCover.deck_add, neg_add_cancel, LogCover.deck_zero]
  · intro x hx
    obtain ⟨w', hw', h0, he⟩ := D'.toSlotData.mem_zeroSet_chart.1 hx
    obtain ⟨w, hw0⟩ := mk_surjective (LogCover.proj x)
    have hmk : mk w' = mk ⟨pointMap h ∘ w.1, (pointMap_injective h).comp w.2⟩ := by
      have h1 := congrArg LogCover.proj he
      change mk w' = LogCover.proj (LogCover.deck (-a) (F x)) at h1
      rw [LogCover.proj_deck, hFp, ← hw0] at h1
      exact h1
    obtain ⟨σ, hσ⟩ := mk_eq_mk_iff.1 hmk.symm
    have hσ' : ∀ j, w'.1 j = pointMap h (w.1 (σ j)) := fun j => congrFun hσ j
    have hw : ∀ j, (permute σ w).1 j ∈ D.slot j := fun j => by
      refine hZ j (w.1 (σ j)) ?_ ?_
      · rw [← hσ']; exact hw' j
      · rw [← hσ']; exact h0 j
    let s := D.toSlotData.sheet ⟨mk (permute σ w), mem_image_of_mem _ hw⟩
    have hps : LogCover.proj s = LogCover.proj x := (mk_permute σ w).trans hw0
    have hFs : F s = F x := by
      refine (hsheet _ hw).trans (LogCover.deck_injective (-a) ?_)
      rw [← LogCover.deck_add, neg_add_cancel, LogCover.deck_zero]
      refine Eq.trans ?_ he
      congr 1
      exact Subtype.ext (congrArg mk (Subtype.ext (funext fun j => (hσ' j).symm)))
    obtain ⟨b, hb⟩ := LogCover.exists_deck_eq hps
    have hb0 : b = 0 := LogCover.eq_zero_of_deck_eq (x := F s) (by rw [← hFd, hb, hFs])
    exact ⟨_, by rw [← hb, hb0, LogCover.deck_zero]⟩

end PlanarSlots

end Config

end Braid
