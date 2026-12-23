import Canon.CobordismLow.Framed.Bicategory
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.FirstPiece
import Canon.Lemmas.CobordismLow.SubmanifoldPaths

/-!
# Surfaces whose parts all reach the top

A surface reaches above when each of its points lies in a connected part with arbitrarily high
points. This property passes to equivalent surfaces, is kept by vertical composition and by
whiskering of closed bordisms, and holds for all invertible 2-cells. A composite of a cell that
reaches above with a connected cell is connected.

## Main definitions

* `CobordismLow.FramedSurface.ReachesAbove`: every point is joined to arbitrarily high points.
* `CobordismLow.FramedTwoCell.ReachesAbove`: the same for classes of 2-bordisms.
* `CobordismLow.FramedTwoCell.HasConnectedSurface`: the representatives are connected.

## Main results

* `CobordismLow.FramedTwoCell.ReachesAbove.comp`, `CobordismLow.FramedTwoCell.reachesAbove_of_isIso`
* `CobordismLow.FramedTwoCell.ReachesAbove.comp_hasConnectedSurface`
-/

open Set Filter Topology CategoryTheory
open scoped ContDiff

noncomputable section

namespace CobordismLow

namespace FramedSurface

/-- Every point of the surface lies in a connected part with arbitrarily high points. -/
def ReachesAbove (S : FramedSurface) : Prop :=
  ∀ p ∈ S.carrier, ∀ a : ℝ,
    ∃ A ⊆ S.carrier, IsPreconnected A ∧ p ∈ A ∧ ∃ q ∈ A, a < q.1

variable {S T : FramedSurface}

/-- A surface that is invariant under changes of height reaches above. -/
theorem IsHeightInvariant.reachesAbove (h : S.IsHeightInvariant) : S.ReachesAbove := by
  intro p hp a
  refine ⟨(fun s : ℝ ↦ ((s, p.2) : SurfaceSpace)) '' univ, ?_,
    isPreconnected_univ.image _ (by fun_prop), ⟨p.1, trivial, rfl⟩, (a + 1, p.2),
    ⟨a + 1, trivial, rfl⟩, lt_add_one a⟩
  rintro _ ⟨s, -, rfl⟩
  exact (h.mem_iff s p).1 hp

/-- Translation keeps the property of reaching above. -/
theorem ReachesAbove.translate (h : S.ReachesAbove) (c : ℝ) :
    (S.translate c 0).ReachesAbove := by
  intro p hp a
  obtain ⟨A, hAS, hA, hpA, q, hq, hqa⟩ := h _ (mem_translate.1 hp) (a - c)
  refine ⟨(fun x : SurfaceSpace ↦ ((x.1 + c, x.2) : SurfaceSpace)) '' A, ?_,
    hA.image _ (by fun_prop), ⟨_, hpA, by ext <;> simp⟩, (q.1 + c, q.2), ⟨q, hq, rfl⟩,
    show a < q.1 + c by linarith⟩
  rintro _ ⟨x, hx, rfl⟩
  exact mem_translate.2 (by simpa using hAS hx)

/-- An equivalent surface reaches above if the given one does. -/
theorem IsEquivalent.reachesAbove (h : S.IsEquivalent T) (hS : S.ReachesAbove) :
    T.ReachesAbove := by
  obtain ⟨K, hK, f, g, ⟨hf, hg, hinv⟩, ⟨hfs, -⟩, ⟨hfix, -⟩, -⟩ := h
  intro p hp a
  obtain ⟨b, hb⟩ := (hK.image continuous_fst).bddAbove
  obtain ⟨A, hAS, hA, hpA, q, hq, hqa⟩ := hS _ (hg hp) (max a b)
  rw [max_lt_iff] at hqa
  refine ⟨f '' A, ?_, hA.image f (hfs.continuousOn.mono hAS), ⟨g p, hpA, hinv.2 hp⟩, f q,
    ⟨q, hq, rfl⟩, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hf (hAS hx)
  · rw [hfix q (hAS hq) fun hqK ↦ (hb ⟨_, hqK, rfl⟩).not_gt hqa.2]
    exact hqa.1

/-- An equivalent surface is connected if the given one is. -/
theorem IsEquivalent.isPreconnected (h : S.IsEquivalent T) (hS : IsPreconnected S.carrier) :
    IsPreconnected T.carrier := by
  obtain ⟨K, -, f, g, ⟨hf, hg, hinv⟩, ⟨hfs, -⟩, -⟩ := h
  have himg : f '' S.carrier = T.carrier :=
    hf.image_subset.antisymm fun p hp ↦ ⟨g p, hg hp, hinv.2 hp⟩
  exact himg ▸ hS.image f hfs.continuousOn

end FramedSurface

namespace FramedTwoBordism

open FramedSurface

variable {X Y : FramedPoints} {M N P : FramedBordism X Y} {S : FramedTwoBordism M N}
  {T : FramedTwoBordism N P} {U : FramedTwoBordism M P}

/-- A vertical composite splits at a height `m`: below it is the lower factor, whose points above
`m` move down to it vertically, and above it is the upper factor moved up, whose points below `m`
move up to it vertically. -/
theorem IsVertComp.exists_split (h : IsVertComp S T U) :
    ∃ m c : ℝ,
      (∀ q, q.1 ≤ m → (q ∈ U.toSurface.carrier ↔ q ∈ S.toSurface.carrier)) ∧
      (∀ q, m ≤ q.1 →
        (q ∈ U.toSurface.carrier ↔ q ∈ (T.toSurface.translate c 0).carrier)) ∧
      (∀ q : SurfaceSpace, m ≤ q.1 → q ∈ S.toSurface.carrier →
        ∀ s, m ≤ s → ((s, q.2) : SurfaceSpace) ∈ S.toSurface.carrier) ∧
      ∀ q : SurfaceSpace, q.1 ≤ m → q ∈ (T.toSurface.translate c 0).carrier →
        ∀ s, s ≤ m → ((s, q.2) : SurfaceSpace) ∈ (T.toSurface.translate c 0).carrier := by
  obtain ⟨c, k₁, k₂, hk, hSN, hTN, hUS, hUT⟩ := h
  obtain ⟨m, hm₁, hm₂⟩ := exists_between hk
  exact ⟨m, c, fun q hq ↦ (hUS q (lt_of_le_of_lt hq hm₂)).1,
    fun q hq ↦ (hUT q (lt_of_lt_of_le hm₁ hq)).1,
    fun q hq hqS s hs ↦ (hSN _ (lt_of_lt_of_le hm₁ hs)).1.2
      ((N.isHeightInvariant.mem_iff s q).1 ((hSN q (lt_of_lt_of_le hm₁ hq)).1.1 hqS)),
    fun q hq hqT s hs ↦ (hTN _ (lt_of_le_of_lt hs hm₂)).1.2
      ((N.isHeightInvariant.mem_iff s q).1 ((hTN q (lt_of_le_of_lt hq hm₂)).1.1 hqT))⟩

/-- A vertical composite of surfaces reaching above reaches above. -/
theorem IsVertComp.reachesAbove (h : IsVertComp S T U) (hS : S.toSurface.ReachesAbove)
    (hT : T.toSurface.ReachesAbove) : U.toSurface.ReachesAbove := by
  obtain ⟨m, c, hlow, hhigh, hmoveS, hmoveT⟩ := h.exists_split
  let d : SurfaceSpace → SurfaceSpace := fun q ↦ (max q.1 m, q.2)
  have hd : MapsTo d (T.toSurface.translate c 0).carrier U.toSurface.carrier := fun q hq ↦ by
    refine (hhigh _ (le_max_right _ _)).2 ?_
    rcases le_total m q.1 with h | h
    · simpa [d, h] using hq
    · simpa [d, h] using hmoveT q h hq m le_rfl
  have hupper : ∀ p ∈ U.toSurface.carrier, m ≤ p.1 → ∀ a,
      ∃ A ⊆ U.toSurface.carrier, IsPreconnected A ∧ p ∈ A ∧ ∃ q ∈ A, a < q.1 := by
    intro p hp hm a
    obtain ⟨A, hAT, hA, hpA, q, hq, hqa⟩ := hT.translate c p ((hhigh p hm).1 hp) a
    exact ⟨d '' A, (hd.mono_left hAT).image_subset, hA.image d (by fun_prop),
      ⟨p, hpA, by simp [d, hm]⟩, d q, ⟨q, hq, rfl⟩, hqa.trans_le (le_max_left _ _)⟩
  intro p hp a
  rcases le_total m p.1 with hm | hm
  · exact hupper p hp hm a
  · obtain ⟨A, hAS, hA, hpA, q, hq, hqm⟩ := hS p ((hlow p hm).1 hp) m
    let e : SurfaceSpace → SurfaceSpace := fun q ↦ (min q.1 m, q.2)
    have he : MapsTo e A U.toSurface.carrier := fun x hx ↦ by
      refine (hlow _ (min_le_right _ _)).2 ?_
      rcases le_total m x.1 with h | h
      · simpa [e, h] using hmoveS x h (hAS hx) m le_rfl
      · simpa [e, h] using hAS hx
    have heq : e q = (m, q.2) := by simp [e, hqm.le]
    obtain ⟨B, hBU, hB, hqB, r, hr, hra⟩ := hupper (e q) (he hq) (by simp [heq]) a
    exact ⟨e '' A ∪ B, union_subset he.image_subset hBU,
      (hA.image e (by fun_prop)).union (e q) ⟨q, hq, rfl⟩ hqB hB,
      .inl ⟨p, hpA, by simp [e, hm]⟩, r, .inr hr, hra⟩

/-- If the lower factor reaches above and the upper one is connected, so is the composite. -/
theorem IsVertComp.isPreconnected (h : IsVertComp S T U) (hS : S.toSurface.ReachesAbove)
    (hT : IsPreconnected T.toSurface.carrier) : IsPreconnected U.toSurface.carrier := by
  obtain ⟨m, c, hlow, hhigh, hmoveS, hmoveT⟩ := h.exists_split
  let d : SurfaceSpace → SurfaceSpace := fun q ↦ (max (q.1 + c) m, q.2)
  let D := d '' T.toSurface.carrier
  have hmem : ∀ q ∈ T.toSurface.carrier,
      ((q.1 + c, q.2) : SurfaceSpace) ∈ (T.toSurface.translate c 0).carrier :=
    fun q hq ↦ mem_translate.2 (by simpa using hq)
  have hDU : D ⊆ U.toSurface.carrier := by
    rintro _ ⟨q, hq, rfl⟩
    refine (hhigh _ (le_max_right _ _)).2 ?_
    rcases le_total m (q.1 + c) with h | h
    · simpa [d, h] using hmem q hq
    · simpa [d, h] using hmoveT _ h (hmem q hq) m le_rfl
  have hDc : IsPreconnected D := hT.image d (by fun_prop)
  have hup : ∀ p ∈ U.toSurface.carrier, m ≤ p.1 → p ∈ D := fun p hp hm ↦
    ⟨_, mem_translate.1 ((hhigh p hm).1 hp), by ext <;> simp [d, hm]⟩
  have hjoin : ∀ p ∈ U.toSurface.carrier,
      ∃ A ⊆ U.toSurface.carrier, IsPreconnected A ∧ p ∈ A ∧ ∃ q ∈ A, q ∈ D := by
    intro p hp
    rcases le_total m p.1 with hm | hm
    · exact ⟨{p}, singleton_subset_iff.2 hp, isPreconnected_singleton, rfl, p, rfl, hup p hp hm⟩
    · obtain ⟨A, hAS, hA, hpA, q, hq, hqm⟩ := hS p ((hlow p hm).1 hp) m
      let e : SurfaceSpace → SurfaceSpace := fun q ↦ (min q.1 m, q.2)
      have he : MapsTo e A U.toSurface.carrier := fun x hx ↦ by
        refine (hlow _ (min_le_right _ _)).2 ?_
        rcases le_total m x.1 with h | h
        · simpa [e, h] using hmoveS x h (hAS hx) m le_rfl
        · simpa [e, h] using hAS hx
      exact ⟨e '' A, he.image_subset, hA.image e (by fun_prop), ⟨p, hpA, by simp [e, hm]⟩, e q,
        ⟨q, hq, rfl⟩, hup _ (he hq) (by simp [e, hqm.le])⟩
  refine isPreconnected_of_forall_pair fun x hx y hy ↦ ?_
  obtain ⟨A, hAU, hA, hxA, q, hq, hqD⟩ := hjoin x hx
  obtain ⟨B, hBU, hB, hyB, r, hr, hrD⟩ := hjoin y hy
  exact ⟨A ∪ D ∪ B, union_subset (union_subset hAU hDU) hBU, .inl (.inl hxA), .inr hyB,
    (hA.union q hq hqD hDc).union r (.inr hrD) hr hB⟩

/-- The lower factor of a composite that reaches above reaches above. -/
theorem IsVertComp.reachesAbove_lower (h : IsVertComp S T U) (hU : U.toSurface.ReachesAbove) :
    S.toSurface.ReachesAbove := by
  obtain ⟨m, c, hlow, -, hmoveS, -⟩ := h.exists_split
  have hup : ∀ q ∈ S.toSurface.carrier, m ≤ q.1 → ∀ a,
      ∃ A ⊆ S.toSurface.carrier, IsPreconnected A ∧ q ∈ A ∧ ∃ r ∈ A, a < r.1 := by
    intro q hq hm a
    refine ⟨(fun s : ℝ ↦ ((s, q.2) : SurfaceSpace)) '' Ici m, ?_,
      isPreconnected_Ici.image _ (by fun_prop), ⟨q.1, hm, rfl⟩, (max m a + 1, q.2),
      ⟨max m a + 1, by simp only [mem_Ici]; linarith [le_max_left m a], rfl⟩,
      show a < max m a + 1 by linarith [le_max_right m a]⟩
    rintro _ ⟨s, hs, rfl⟩
    exact hmoveS q hm hq s hs
  intro p hp a
  set C := connectedComponentIn S.toSurface.carrier p
  have hCS : C ⊆ S.toSurface.carrier := connectedComponentIn_subset _ _
  by_cases hC : ∃ q ∈ C, m ≤ q.1
  · obtain ⟨q, hqC, hm⟩ := hC
    obtain ⟨B, hBS, hB, hqB, r, hr, hra⟩ := hup q (hCS hqC) hm a
    exact ⟨C ∪ B, union_subset hCS hBS,
      isPreconnected_connectedComponentIn.union q hqC hqB hB,
      .inl (mem_connectedComponentIn hp), r, .inr hr, hra⟩
  -- otherwise the component of `p` is a piece of the composite that stays below `m`
  · push Not at hC
    exfalso
    have : LocallyPathConnectedSpace S.toSurface.carrier :=
      S.toSurface.isSubmanifold.locallyPathConnectedSpace
    have hCeq : C = Subtype.val '' connectedComponent (⟨p, hp⟩ : S.toSurface.carrier) :=
      connectedComponentIn_eq_image hp
    obtain ⟨O, hO, hOC⟩ := isOpen_induced_iff.1
      (isOpen_connectedComponent (x := (⟨p, hp⟩ : S.toSurface.carrier)))
    have hC' : C = S.toSurface.carrier ∩ O := by
      rw [hCeq, ← hOC, Subtype.image_preimage_coe]
    set O' := O ∩ {q : SurfaceSpace | q.1 < m}
    have hUO : U.toSurface.carrier ∩ O' = C := Set.ext fun q ↦
      ⟨fun hq ↦ hC'.symm ▸ ⟨(hlow q hq.2.2.le).1 hq.1, hq.2.1⟩,
        fun hq ↦ ⟨(hlow q (hC q hq).le).2 (hCS hq), (hC'.le hq).2, hC q hq⟩⟩
    have hcl : IsClosed C := by
      rw [hCeq]
      exact (isClosed_of_isCompact_inter S.isCompact_inter).isClosedEmbedding_subtypeVal.isClosedMap
        _ isClosed_connectedComponent
    obtain ⟨A, hAU, hA, hpA, q, hq, hqm⟩ :=
      hU p ((hlow p (hC p (mem_connectedComponentIn hp)).le).2 hp) m
    have hqO := (mem_iff_of_isPreconnected (hO.inter (isOpen_lt continuous_fst continuous_const))
      (hUO.symm ▸ hcl) hA hAU hpA hq).1 (hUO.ge (mem_connectedComponentIn hp)).2
    exact hqm.not_gt hqO.2

variable {M₁ M₂ L : FramedBordism FramedPoints.empty FramedPoints.empty}
  {R : FramedTwoBordism M₁ M₂}

/-- Whiskering on the left of closed bordisms keeps the property of reaching above. -/
theorem IsWhiskerLeft.reachesAbove {W : FramedTwoBordism (L.comp M₁) (L.comp M₂)}
    (h : IsWhiskerLeft L R W) (hR : R.toSurface.ReachesAbove) : W.toSurface.ReachesAbove := by
  obtain ⟨η, hη, hleft, hright⟩ := h
  obtain ⟨δ, hδ, hsheet⟩ := R.exists_left
  have htime : ∀ q ∈ R.toSurface.carrier, δ ≤ q.2.1 := fun q hq ↦
    not_lt.1 fun hlt ↦ Finset.notMem_empty _ ((hsheet q hlt).1.1 hq)
  intro p hp a
  by_cases ht : p.2.1 < L.length + η
  · have hsub : (fun s : ℝ ↦ ((s, p.2) : SurfaceSpace)) '' univ ⊆ W.toSurface.carrier := by
      rintro _ ⟨s, -, rfl⟩
      exact (hleft (s, p.2) ht).1.2 ((L.isHeightInvariant.mem_iff s p).1 ((hleft p ht).1.1 hp))
    exact ⟨_, hsub, isPreconnected_univ.image _ (by fun_prop), ⟨p.1, trivial, rfl⟩,
      (a + 1, p.2), ⟨a + 1, trivial, rfl⟩, lt_add_one a⟩
  · have hp' : p ∈ afterTime (L.length - η) := show L.length - η < p.2.1 by linarith
    obtain ⟨A, hAR, hA, hpA, q, hq, hqa⟩ :=
      hR _ (mem_translate.1 ((hright p hp').1.1 hp)) a
    refine ⟨(fun x : SurfaceSpace ↦ ((x.1, (x.2.1 + L.length, x.2.2)) : SurfaceSpace)) '' A, ?_,
      hA.image _ (by fun_prop), ⟨_, hpA, by ext <;> simp⟩, _, ⟨q, hq, rfl⟩, hqa⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (hright _ (show L.length - η < x.2.1 + L.length by linarith [htime x (hAR hx)])).1.2
      (mem_translate.2 (by simpa using hAR hx))

/-- Whiskering on the right of closed bordisms keeps the property of reaching above. -/
theorem IsWhiskerRight.reachesAbove {W : FramedTwoBordism (M₁.comp L) (M₂.comp L)}
    (h : IsWhiskerRight R L W) (hR : R.toSurface.ReachesAbove) : W.toSurface.ReachesAbove := by
  obtain ⟨c, μ, η, hη, hc, -, -, hsheet, hleft, hright⟩ := h
  have htime : ∀ q ∈ R.toSurface.carrier, q.2.1 ≤ c q.1 - η := fun q hq ↦
    not_lt.1 fun hlt ↦ Finset.notMem_empty _ ((hsheet q hlt).1.1 hq)
  intro p hp a
  by_cases ht : p.2.1 < c p.1 + η
  · obtain ⟨A, hAR, hA, hpA, hq⟩ := hR p ((hleft p ht).1.1 hp) a
    exact ⟨A, fun x hx ↦ (hleft x (show x.2.1 < c x.1 + η by linarith [htime x (hAR hx)])).1.2
      (hAR hx), hA, hpA, hq⟩
  · rw [not_lt] at ht
    have hp' : unshear c p ∈ L.toSurface.carrier :=
      (hright p (show c p.1 - η < p.2.1 by linarith)).1.1 hp
    have hcc : Continuous c := hc.contDiff.continuous
    refine ⟨(fun s : ℝ ↦ ((s, (p.2.1 - c p.1 + c s, p.2.2)) : SurfaceSpace)) '' univ, ?_,
      isPreconnected_univ.image _ (Continuous.continuousOn (by fun_prop)),
      ⟨p.1, trivial, by ext <;> simp⟩,
      (a + 1, (p.2.1 - c p.1 + c (a + 1), p.2.2)), ⟨a + 1, trivial, rfl⟩, lt_add_one a⟩
    rintro _ ⟨s, -, rfl⟩
    refine (hright _ (show c s - η < p.2.1 - c p.1 + c s by linarith)).1.2 ?_
    have := (L.isHeightInvariant.mem_iff s (unshear c p)).1 hp'
    simpa [unshear] using this

end FramedTwoBordism

namespace FramedTwoCell

variable {X Y : FramedPoints} {M N P : FramedBordism X Y}

/-- All representatives of the class reach above. -/
def ReachesAbove (x : FramedTwoCell M N) : Prop :=
  ∀ S, mk S = x → S.toSurface.ReachesAbove

/-- All representatives of the class have connected surfaces. -/
def HasConnectedSurface (x : FramedTwoCell M N) : Prop :=
  ∀ S, mk S = x → IsPreconnected S.toSurface.carrier

/-- One representative reaching above suffices. -/
theorem reachesAbove_mk {S : FramedTwoBordism M N} (h : S.toSurface.ReachesAbove) :
    (mk S).ReachesAbove := fun _ hT ↦
  FramedSurface.IsEquivalent.reachesAbove (mk_eq_mk_iff.1 hT.symm) h

/-- One connected representative suffices. -/
theorem hasConnectedSurface_mk {S : FramedTwoBordism M N}
    (h : IsPreconnected S.toSurface.carrier) : (mk S).HasConnectedSurface := fun _ hT ↦
  FramedSurface.IsEquivalent.isPreconnected (mk_eq_mk_iff.1 hT.symm) h

/-- Identities reach above. -/
theorem reachesAbove_id (M : FramedBordism X Y) : ReachesAbove (𝟙 M) :=
  reachesAbove_mk (S := FramedTwoBordism.id M) M.isHeightInvariant.reachesAbove

/-- Composites of classes reaching above reach above. -/
theorem ReachesAbove.comp {x : M ⟶ N} {y : N ⟶ P} (hx : ReachesAbove x) (hy : ReachesAbove y) :
    ReachesAbove (x ≫ y) := by
  obtain ⟨S, rfl⟩ := FramedTwoCell.exists_rep x
  obtain ⟨T, rfl⟩ := FramedTwoCell.exists_rep y
  obtain ⟨U, hU⟩ := FramedTwoBordism.exists_isVertComp S T
  change ReachesAbove ((mk S).vcomp (mk T))
  rw [vcomp_mk hU]
  exact reachesAbove_mk (hU.reachesAbove (hx S rfl) (hy T rfl))

/-- A class reaching above followed by a connected one is connected. -/
theorem ReachesAbove.comp_hasConnectedSurface {x : M ⟶ N} {y : N ⟶ P} (hx : ReachesAbove x)
    (hy : HasConnectedSurface y) : HasConnectedSurface (x ≫ y) := by
  obtain ⟨S, rfl⟩ := FramedTwoCell.exists_rep x
  obtain ⟨T, rfl⟩ := FramedTwoCell.exists_rep y
  obtain ⟨U, hU⟩ := FramedTwoBordism.exists_isVertComp S T
  change HasConnectedSurface ((mk S).vcomp (mk T))
  rw [vcomp_mk hU]
  exact hasConnectedSurface_mk (hU.isPreconnected (hx S rfl) (hy T rfl))

/-- Invertible classes reach above. -/
theorem reachesAbove_of_isIso (x : M ⟶ N) [IsIso x] : ReachesAbove x := by
  intro S hS
  obtain ⟨T, hT⟩ := FramedTwoCell.exists_rep (inv x)
  obtain ⟨U, hU⟩ := FramedTwoBordism.exists_isVertComp S T
  have hid : mk U = (𝟙 M : M ⟶ M) := by
    rw [← vcomp_mk hU, hS, hT]
    exact IsIso.hom_inv_id x
  exact hU.reachesAbove_lower (reachesAbove_id M U hid)

variable {M₁ M₂ L : FramedBordism FramedPoints.empty FramedPoints.empty}

/-- Whiskering on the left of closed bordisms keeps reaching above. -/
theorem ReachesAbove.whiskerLeft {x : M₁ ⟶ M₂} (hx : ReachesAbove x) :
    ReachesAbove (FramedTwoCell.whiskerLeft L x) := by
  obtain ⟨S, rfl⟩ := FramedTwoCell.exists_rep x
  obtain ⟨U, hU⟩ := FramedTwoBordism.exists_isWhiskerLeft L S
  rw [whiskerLeft_mk hU]
  exact reachesAbove_mk (hU.reachesAbove (hx S rfl))

/-- Whiskering on the right of closed bordisms keeps reaching above. -/
theorem ReachesAbove.whiskerRight {x : M₁ ⟶ M₂} (hx : ReachesAbove x) :
    ReachesAbove (FramedTwoCell.whiskerRight x L) := by
  obtain ⟨S, rfl⟩ := FramedTwoCell.exists_rep x
  obtain ⟨U, hU⟩ := FramedTwoBordism.exists_isWhiskerRight S L
  rw [whiskerRight_mk hU]
  exact reachesAbove_mk (hU.reachesAbove (hx S rfl))

end FramedTwoCell

end CobordismLow
