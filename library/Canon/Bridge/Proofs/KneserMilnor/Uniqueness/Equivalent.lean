/-
Any two decompositions of a compact manifold are equivalent.
-/
import Canon.Bridge.Proofs.KneserMilnor.Bound
import Canon.Bridge.Proofs.KneserMilnor.Parts
import Canon.Bridge.Proofs.KneserMilnor.Uniqueness.InnermostCut
import Canon.Bridge.Proofs.KneserMilnor.Uniqueness.Step

/-!
# Equivalence of decompositions

The interior of a compact manifold is a smooth manifold.  The spheres of a decomposition become
smooth by a homeomorphism supported near them, and may be slid along their collars; sliding them
both ways gives a system.  A system is cut at innermost circles until it misses given levels, and
decompositions with disjoint spheres are equivalent.

* `KneserMilnor.exists_interiorModel`: the interior as a smooth manifold.
* `KneserMilnor.IsDecomposition.image_of_fixed`: homeomorphisms fixed somewhere keep the class.
* `KneserMilnor.IsDecomposition.exists_smooth`, `KneserMilnor.IsDecomposition.exists_system`.
* `KneserMilnor.IsDecomposition.isEquivalent`: any two decompositions are equivalent.
-/

open Set Metric Filter Function Topology TopManifold Canon.Chartwise TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace KneserMilnor

universe u

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of space. -/
private abbrev S2 := ↥(sphere (0 : E3) 1)

private theorem isPreconnected_univ_S2 : IsPreconnected (univ : Set S2) := by
  rw [← IsInducing.subtypeVal.isPreconnected_image, image_univ, Subtype.range_coe]
  exact isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 1

/-- The spheres of the collars at given levels. -/
private def levelSpheres {N X : Type*} {m : ℕ} (ι : N → X) (c : Fin m → S2 × ℝ → N)
    (t : Fin m → ℝ) : Set (Set X) :=
  range fun j => ι '' range fun v => c j (v, t j)

/-- The component of a finite union of disjoint closed connected sets is one of them. -/
private theorem connectedComponentIn_iUnion_eq {X κ : Type*} [TopologicalSpace X] [Finite κ]
    {C : κ → Set X} (hC : ∀ k, IsClosed (C k) ∧ IsPreconnected (C k))
    (hd : Pairwise (Disjoint on C)) {k : κ} {x : X} (hx : x ∈ C k) :
    connectedComponentIn (⋃ i, C i) x = C k := by
  refine subset_antisymm (fun y hy => ?_)
    ((hC k).2.subset_connectedComponentIn hx (subset_iUnion C k))
  by_contra hyk
  obtain ⟨z, -, hz, hz'⟩ := isPreconnected_closed_iff.1
    (isPreconnected_connectedComponentIn (x := x) (F := ⋃ i, C i)) (C k)
    (⋃ i : {i // i ≠ k}, C i.1) (hC k).1 (isClosed_iUnion_of_finite fun i => (hC i.1).1)
    (fun z hz => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (connectedComponentIn_subset _ _ hz)
      by_cases hik : i = k
      · exact .inl (hik ▸ hi)
      · exact .inr (mem_iUnion.2 ⟨⟨i, hik⟩, hi⟩))
    ⟨x, mem_connectedComponentIn (mem_iUnion.2 ⟨k, hx⟩), hx⟩
    (by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (connectedComponentIn_subset _ _ hy)
      exact ⟨y, hy, mem_iUnion.2 ⟨⟨i, fun h => hyk (h ▸ hi)⟩, hi⟩⟩)
  obtain ⟨⟨i, hik⟩, hi⟩ := mem_iUnion.1 hz'
  exact disjoint_left.1 (hd hik) hi hz

variable {M : OrientedManifold.{u} 3}

/-- The interior of a compact manifold is a smooth manifold. -/
theorem exists_interiorModel (M : OrientedManifold.{u} 3) [CompactSpace M.carrier] :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace E3 N) (_ : IsManifold (𝓡 3) ∞ N)
      (_ : T2Space N) (_ : SigmaCompactSpace N) (ι : N → M.carrier),
      IsOpenEmbedding ι ∧ range ι = manifoldInterior 3 M.carrier := by
  have hM := M.isTopologicalManifold
  obtain ⟨P, _, _, _, _, _, g, hg, -, e, he⟩ := exists_compactSideModel hM.toOther
  let U : Opens P := ⟨{x | 0 < g x}, isOpen_lt continuous_const hg.contMDiff.continuous⟩
  let k : U → {x : P // 0 ≤ g x} := fun y => ⟨y, le_of_lt y.2⟩
  have hk : IsOpenEmbedding k := by
    refine ⟨IsEmbedding.of_comp (continuous_subtype_val.subtype_mk _) continuous_subtype_val
      IsEmbedding.subtypeVal, ?_⟩
    rw [show range k = Subtype.val ⁻¹' (U : Set P) from ext fun y =>
      ⟨fun ⟨z, hz⟩ => hz ▸ z.2, fun hy => ⟨⟨y, hy⟩, rfl⟩⟩]
    exact U.2.preimage continuous_subtype_val
  have : SecondCountableTopology P := ChartedSpace.secondCountable_of_sigmaCompact E3 P
  have : LocallyCompactSpace U := ChartedSpace.locallyCompactSpace E3 U
  have : SecondCountableTopology U :=
    IsInducing.subtypeVal.secondCountableTopology
  have : SigmaCompactSpace U := inferInstance
  refine ⟨U, inferInstance, inferInstance, inferInstance, inferInstance, this, e.symm ∘ k,
    e.symm.isOpenEmbedding.comp hk, ext fun x => ?_⟩
  rw [mem_manifoldInterior_iff, hM.boundary_eq_other, ← he]
  refine ⟨?_, fun hx => ?_⟩
  · rintro ⟨y, rfl⟩
    rw [comp_apply, e.apply_symm_apply]
    exact ne_of_gt y.2
  · exact ⟨⟨e x, lt_of_le_of_ne (e x).2 (Ne.symm hx)⟩, e.symm_apply_apply x⟩

variable [CompactSpace M.carrier] [ConnectedSpace M.carrier]

omit [CompactSpace M.carrier] in
/-- A homeomorphism fixed on a nonempty open set carries a decomposition to an equivalent one. -/
theorem IsDecomposition.image_of_fixed {F : Set (Set M.carrier)} (hF : IsDecomposition F)
    (Φ : M.carrier ≃ₜ M.carrier) {K : Set M.carrier} (hK : IsClosed K) (hne : Kᶜ.Nonempty)
    (hfix : ∀ y ∉ K, Φ y = y) :
    IsDecomposition ((Φ '' ·) '' F) ∧ IsEquivalent F ((Φ '' ·) '' F) := by
  have hM := M.isTopologicalManifold
  have hΦ : M.orientation.PreservesOn M.orientation Φ univ :=
    preservesOn_of_isPreconnected hM hM isOpen_univ isPreconnected_univ
      (Φ.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal) hK.isOpen_compl hne
      (subset_univ _) (preservesOn_congr (preservesOn_id hM _ hK.isOpen_compl)
        fun y hy => (hfix y hy).symm)
  obtain ⟨h1, h2, h3⟩ := hF.image Φ hΦ
  exact ⟨h1, h2.symm, fun Y _ => (h3 Y).symm⟩

variable {N : Type} [TopologicalSpace N] [T2Space N] {ι : N → M.carrier}

omit [T2Space N] [CompactSpace M.carrier] [ConnectedSpace M.carrier] in
/-- The spheres of a family have disjoint collars in the interior. -/
private theorem exists_collars (hι : IsOpenEmbedding ι)
    (hrange : range ι = manifoldInterior 3 M.carrier) {F : Set (Set M.carrier)}
    (hF : IsSphereFamily F) :
    ∃ (m : ℕ) (c : Fin m → S2 × ℝ → N), (∀ j, IsOpenEmbedding (c j)) ∧
      (Pairwise fun i j => Disjoint (range (c i)) (range (c j))) ∧
      levelSpheres ι c 0 = F := by
  classical
  have := M.isTopologicalManifold.t2Space
  have : Fintype F := hF.finite.fintype
  have hsep : ∀ S T : F, ∃ U V : Set M.carrier, IsOpen U ∧ IsOpen V ∧ (S : Set M.carrier) ⊆ U ∧
      (T : Set M.carrier) ⊆ V ∧ (S ≠ T → Disjoint U V) := fun S T => by
    by_cases h : S = T
    · exact ⟨univ, univ, isOpen_univ, isOpen_univ, subset_univ _, subset_univ _, absurd h⟩
    · obtain ⟨U, V, hU, hV, h1, h2, h3⟩ := SeparatedNhds.of_isCompact_isCompact
        (hF.isBicollared S S.2).isCompact (hF.isBicollared T T.2).isCompact
        (hF.pairwiseDisjoint S.2 T.2 fun e => h (Subtype.ext e))
      exact ⟨U, V, hU, hV, h1, h2, fun _ => h3⟩
  choose U V hU hV hSU hTV hUV using hsep
  choose d hd hdS hdW using fun S : F => (hF.isBicollared S S.2).exists_collar_subset
    (isOpen_iInter_of_finite fun T => (hU S T).inter (hV T S))
    (subset_iInter fun T => subset_inter (hSU S T) (hTV T S))
  obtain ⟨r, hr, -, -⟩ := Manifold3.RoundSphere.exists_isOpenEmbedding_radial E3
  have hint : ∀ S q, d S q ∈ range ι := fun S q => hrange ▸ fun {_} hb => by
    rw [mem_boundary_iff_of_isOpenEmbedding (hd S), ← mem_boundary_iff_of_isOpenEmbedding hr,
      boundary_euclideanSpace] at hb
    exact hb
  choose c₀ hc₀ using hint
  set ε := (Fintype.equivFin F).symm
  refine ⟨_, fun j => c₀ (ε j), fun j => ?_, fun i j hij => ?_, ?_⟩
  · exact IsOpenEmbedding.of_comp _ hι (show IsOpenEmbedding (ι ∘ c₀ (ε j)) by
      rw [show ι ∘ c₀ (ε j) = d (ε j) from funext (hc₀ _)]
      exact hd _)
  · refine disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    have h1 := mem_iInter.1 (hdW (ε i) ⟨p, rfl⟩) (ε j)
    have h2 := mem_iInter.1 (hdW (ε j) ⟨q, rfl⟩) (ε i)
    refine disjoint_left.1 (hUV (ε i) (ε j) (ε.injective.ne hij)) h1.1 ?_
    have e1 : d (ε i) p = d (ε j) q := by
      rw [← hc₀ (ε i) p, ← hc₀ (ε j) q]
      exact congrArg ι hq.symm
    rw [e1]
    exact h2.2
  · have hmid : ∀ S : F, (ι '' range fun v => c₀ S (v, 0)) = S := fun S => by
      rw [← range_comp, ← hdS S]
      exact congrArg range (funext fun v => hc₀ S (v, 0))
    refine subset_antisymm ?_ fun S hS => ⟨ε.symm ⟨S, hS⟩, ?_⟩
    · rintro _ ⟨j, rfl⟩
      show (ι '' range fun v => c₀ (ε j) (v, 0)) ∈ F
      rw [hmid]
      exact (ε j).2
    · simp only [Pi.zero_apply, Equiv.apply_symm_apply]
      exact hmid ⟨S, hS⟩

variable [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N]

omit [CompactSpace M.carrier] in
/-- A decomposition is equivalent to one with smooth collars. -/
theorem IsDecomposition.exists_smooth (hι : IsOpenEmbedding ι)
    (hrange : range ι = manifoldInterior 3 M.carrier) {F : Set (Set M.carrier)}
    (hF : IsDecomposition F) :
    ∃ (m : ℕ) (c : Fin m → S2 × ℝ → N), (∀ j, IsOpenEmbedding (c j)) ∧
      (Pairwise fun i j => Disjoint (range (c i)) (range (c j))) ∧
      (∀ j p, |p.2| ≤ 2 → IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (c j) p) ∧
      IsDecomposition (levelSpheres ι c 0) ∧ IsEquivalent F (levelSpheres ι c 0) := by
  have := M.isTopologicalManifold.t2Space
  obtain ⟨m, d, hd, hdd, hdF⟩ := exists_collars hι hrange hF.isSphereFamily
  set φ := orderIsoIooNegOneOne ℝ
  have h0 : (φ 0 : ℝ) = 0 := by simp [φ, orderIsoIooNegOneOne, Set.codRestrict]
  let c : Fin m → S2 × ℝ → N := fun j q => d j (q.1, φ q.2)
  have hc : ∀ j, IsOpenEmbedding (c j) := fun j => (hd j).comp (IsOpenEmbedding.id.prodMap
    (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp φ.toHomeomorph.isOpenEmbedding))
  have hcd : ∀ j, range (c j) ⊆ range (d j) := fun j => range_subset_iff.2 fun q => mem_range_self _
  have hcdis : Pairwise fun i j => Disjoint (range (c i)) (range (c j)) :=
    fun i j hij => (hdd hij).mono (hcd i) (hcd j)
  obtain ⟨Ψ, hΨ, hΨr⟩ := exists_smoothing_family hc hcdis Finset.univ
  set K : Set N := ⋃ j, d j '' univ ×ˢ Icc (-1) 1
  have hK : IsCompact K :=
    isCompact_iUnion fun j => (isCompact_univ.prod isCompact_Icc).image (hd j).continuous
  obtain ⟨Φ, hΦ, hΦfix⟩ := Canon.exists_homeomorph_extend hι Ψ hK fun y hy => hΨ y fun j _ hj => by
    obtain ⟨q, rfl⟩ := hj
    exact hy (mem_iUnion.2 ⟨j, _, ⟨mem_univ _, (φ q.2).2.1.le, (φ q.2).2.2.le⟩, rfl⟩)
  have hne : (ι '' K)ᶜ.Nonempty := by
    obtain ⟨v⟩ : Nonempty S2 := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
    rcases isEmpty_or_nonempty (Fin m) with hm | ⟨⟨j⟩⟩
    · simp [K]
    refine ⟨ι (d j (v, 5)), fun h => ?_⟩
    obtain ⟨i, ⟨w, s⟩, ⟨-, hs⟩, hws⟩ := mem_iUnion.1 (hι.injective.mem_set_image.1 h)
    obtain rfl : i = j :=
      by_contra fun hij => disjoint_left.1 (hdd hij) ⟨_, hws⟩ ⟨_, rfl⟩
    linarith [congrArg Prod.snd ((hd i).injective hws), hs.2]
  obtain ⟨hF', heq⟩ := hF.image_of_fixed Φ (hK.image hι.continuous).isClosed hne hΦfix
  have himg : levelSpheres ι (fun j => Ψ ∘ c j) 0 = (Φ '' ·) '' F := by
    rw [← hdF, levelSpheres, levelSpheres, ← range_comp]
    refine congrArg range (funext fun j => ?_)
    simp only [comp_apply, ← range_comp]
    exact congrArg range (funext fun v => by simp [c, h0, hΦ])
  refine ⟨m, fun j => Ψ ∘ c j, fun j => Ψ.isOpenEmbedding.comp (hc j), fun i j hij => ?_,
    fun j p hp => hΨr j (Finset.mem_univ j) p hp, himg ▸ hF', himg ▸ heq⟩
  show Disjoint (range (Ψ ∘ c i)) (range (Ψ ∘ c j))
  rw [range_comp, range_comp]
  exact disjoint_image_of_injective Ψ.injective (hcdis hij)

omit [CompactSpace M.carrier] [T2Space N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N] in
/-- The spheres slide along their collars to any levels. -/
private theorem IsDecomposition.slide (hι : IsOpenEmbedding ι) {m : ℕ}
    {c : Fin m → S2 × ℝ → N} (hc : ∀ j, IsOpenEmbedding (c j))
    (hdis : Pairwise fun i j => Disjoint (range (c i)) (range (c j)))
    (hF : IsDecomposition (levelSpheres ι c 0)) (t : Fin m → ℝ) :
    IsDecomposition (levelSpheres ι c t) ∧
      IsEquivalent (levelSpheres ι c 0) (levelSpheres ι c t) := by
  classical
  have := M.isTopologicalManifold.t2Space
  suffices key : ∀ s : Finset (Fin m),
      IsDecomposition (levelSpheres ι c fun j => if j ∈ s then t j else 0) ∧
      IsEquivalent (levelSpheres ι c 0) (levelSpheres ι c fun j => if j ∈ s then t j else 0) by
    simpa using key Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, if_false]
    exact ⟨hF, IsEquivalent.refl _⟩
  | @insert a s ha ih =>
    obtain ⟨ih1, ih2⟩ := ih
    set R := 2 * |t a| + 1
    have hR : 0 < R := by positivity
    let σ : ℝ → ℝ := fun x => x + t a * max 0 (1 - |x| / R)
    have hmono : StrictMono σ := fun x y hxy => by
      have h1 : |max 0 (1 - |y| / R) - max 0 (1 - |x| / R)| ≤ (y - x) / R := by
        refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
        rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
        rw [show 1 - |y| / R - (1 - |x| / R) = (|x| - |y|) / R by ring, abs_div, abs_of_pos hR]
        refine div_le_div_of_nonneg_right ?_ hR.le
        exact (abs_abs_sub_abs_le_abs_sub x y).trans (by rw [abs_sub_comm, abs_of_pos (by linarith)])
      have h2 : |t a * (max 0 (1 - |y| / R) - max 0 (1 - |x| / R))| < y - x := by
        rw [abs_mul]
        refine (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans_lt ?_
        rw [← mul_div_assoc, div_lt_iff₀ hR]
        nlinarith [abs_nonneg (t a)]
      have := (abs_lt.1 h2).1
      simp only [σ]
      linarith
    have hout : ∀ x, R ≤ |x| → σ x = x := fun x hx => by
      simp [σ, max_eq_left (sub_nonpos.2 ((one_le_div hR).2 hx))]
    have hsurj : Surjective σ := by
      refine Continuous.surjective (by fun_prop) ?_ ?_
      · refine tendsto_id.congr' ?_
        filter_upwards [eventually_ge_atTop R] with x hx
        exact (hout x (hx.trans (le_abs_self x))).symm
      · refine tendsto_id.congr' ?_
        filter_upwards [eventually_le_atBot (-R)] with x hx
        exact (hout x ((le_neg.1 hx).trans (neg_le_abs x))).symm
    obtain ⟨Φ, hΦ, hfix⟩ := Canon.exists_homeomorph_extend (hι.comp (hc a))
      ((Homeomorph.refl S2).prodCongr (hmono.orderIsoOfSurjective σ hsurj).toHomeomorph)
      (isCompact_univ.prod (isCompact_Icc (a := -R) (b := R))) fun p hp => by
        have : R ≤ |p.2| := le_of_not_gt fun h => hp ⟨trivial, abs_le.1 h.le⟩
        exact Prod.ext rfl (hout _ this)
    obtain ⟨v⟩ : Nonempty S2 := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
    obtain ⟨hF', heq⟩ := ih1.image_of_fixed Φ
      (((isCompact_univ.prod isCompact_Icc).image (hι.comp (hc a)).continuous).isClosed)
      ⟨ι (c a (v, R + 1)), by
        rintro ⟨⟨w, r⟩, ⟨-, hr⟩, h⟩
        linarith [congrArg Prod.snd ((hc a).injective (hι.injective h)), hr.2]⟩ hfix
    have himg : (Φ '' ·) '' levelSpheres ι c (fun j => if j ∈ s then t j else 0) =
        levelSpheres ι c fun j => if j ∈ Insert.insert a s then t j else 0 := by
      rw [levelSpheres, levelSpheres, ← range_comp]
      refine congrArg range (funext fun j => ?_)
      simp only [comp_apply, ← range_comp]
      refine congrArg range (funext fun w => ?_)
      rcases eq_or_ne j a with rfl | hja
      · simp only [comp_apply, ha, if_false, Finset.mem_insert, true_or, if_true]
        rw [show ι (c j (w, 0)) = (ι ∘ c j) (w, 0) from rfl, hΦ]
        simp [σ]
      · simp only [comp_apply, Finset.mem_insert, hja, false_or]
        refine hfix _ ?_
        rintro ⟨q, -, hq⟩
        exact disjoint_left.1 (hdis hja) ⟨_, rfl⟩ ⟨q, hι.injective hq⟩
    rw [himg] at hF' heq
    exact ⟨hF', ih2.trans heq⟩

omit [CompactSpace M.carrier] in
/-- A decomposition is equivalent to that of a system. -/
theorem IsDecomposition.exists_system (hι : IsOpenEmbedding ι)
    (hrange : range ι = manifoldInterior 3 M.carrier) {F : Set (Set M.carrier)}
    (hF : IsDecomposition F) :
    ∃ h : N → ℝ, IsSphereSystem h ∧ IsDecomposition (spheresOf ι h) ∧
      IsEquivalent F (spheresOf ι h) := by
  obtain ⟨m, c, hc, hdis, hsm, hF₀, heq⟩ := hF.exists_smooth hι hrange
  obtain ⟨h, hh, -, hzero⟩ := KneserMilnor.exists_system hc hdis hsm
  obtain ⟨h1, he1⟩ := hF₀.slide hι hc hdis fun _ => 1
  obtain ⟨h2, -⟩ := hF₀.slide hι hc hdis fun _ => -1
  set C : Fin m × Bool → Set N := fun k => range fun v => c k.1 (v, if k.2 then (1 : ℝ) else -1)
  have hd : Pairwise (Disjoint on C) := by
    rintro ⟨i, a⟩ ⟨j, b⟩ hne
    refine disjoint_left.2 ?_
    rintro _ ⟨v, rfl⟩ ⟨w, hw⟩
    obtain rfl : j = i := by_contra fun hji => disjoint_left.1 (hdis hji) ⟨_, hw⟩ ⟨_, rfl⟩
    have := congrArg Prod.snd ((hc j).injective hw)
    cases a <;> cases b <;> first | exact hne rfl | norm_num at this
  have hC : ∀ k, IsClosed (C k) ∧ IsPreconnected (C k) := fun k => by
    have hcont : Continuous fun v => c k.1 (v, if k.2 then (1 : ℝ) else -1) :=
      (hc k.1).continuous.comp (Continuous.prodMk_left _)
    refine ⟨(isCompact_range hcont).isClosed, ?_⟩
    show IsPreconnected (range _)
    rw [← image_univ]
    exact isPreconnected_univ_S2.image _ hcont.continuousOn
  obtain ⟨v₀⟩ : Nonempty S2 := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have hset : spheresOf ι h =
      levelSpheres ι c (fun _ => 1) ∪ levelSpheres ι c (fun _ => -1) := by
    have hmem : ∀ k, ι '' C k ∈ spheresOf ι h := fun k => by
      refine ⟨c k.1 (v₀, if k.2 then (1 : ℝ) else -1), hzero.superset (mem_iUnion.2 ⟨k, v₀, rfl⟩),
        congrArg (ι '' ·) ?_⟩
      rw [hzero]
      exact connectedComponentIn_iUnion_eq hC hd ⟨v₀, rfl⟩
    refine subset_antisymm ?_ (union_subset ?_ ?_)
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨⟨i, b⟩, hk⟩ := mem_iUnion.1 (hzero.subset hx)
      rw [hzero, connectedComponentIn_iUnion_eq (C := C) hC hd hk]
      cases b
      · exact .inr ⟨i, rfl⟩
      · exact .inl ⟨i, rfl⟩
    · rintro _ ⟨i, rfl⟩
      exact hmem (i, true)
    · rintro _ ⟨i, rfl⟩
      exact hmem (i, false)
  obtain ⟨hu, heu⟩ := h1.union h2.isSphereFamily fun S hS T hT hne => by
    obtain ⟨i, rfl⟩ := hS
    obtain ⟨j, rfl⟩ := hT
    refine (disjoint_image_iff hι.injective).2 (disjoint_left.2 ?_)
    rintro _ ⟨v, rfl⟩ ⟨w, hw⟩
    obtain rfl : j = i := by_contra fun hji => disjoint_left.1 (hdis hji) ⟨_, hw⟩ ⟨_, rfl⟩
    linarith [congrArg Prod.snd ((hc j).injective hw)]
  rw [← hset] at hu heu
  exact ⟨h, hh, hu, heq.trans (he1.trans heu)⟩

/-- **Any two decompositions of a compact connected manifold are equivalent.** -/
theorem IsDecomposition.isEquivalent {F G : Set (Set M.carrier)} (hF : IsDecomposition F)
    (hG : IsDecomposition G) : IsEquivalent F G := by
  have := M.isTopologicalManifold.t2Space
  obtain ⟨N, _, _, _, _, _, ι, hι, hrange⟩ := exists_interiorModel M
  obtain ⟨m, c, hc, hdis, hsm, hF₀, heqF⟩ := hF.exists_smooth hι hrange
  obtain ⟨h, hh, hH, heqG⟩ := hG.exists_system hι hrange
  obtain ⟨t, ht, htr⟩ := exists_transverseLevels hh hc hsm
  obtain ⟨hFt, heqt⟩ := hF₀.slide hι hc hdis t
  refine (heqF.trans heqt).trans (IsEquivalent.trans ?_ heqG.symm)
  obtain ⟨n, hn⟩ := exists_hasCircleCover hh hc hdis hsm ht htr
  clear heqG
  induction n using Nat.strong_induction_on generalizing h with
  | _ n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · obtain ⟨C, -, -, hCu⟩ := hn
      refine hFt.isEquivalent_of_disjoint hH ?_
      rintro S ⟨x, -, rfl⟩ T ⟨j, rfl⟩ -
      refine (disjoint_image_iff hι.injective).2 (disjoint_left.2 fun z hz hzj => ?_)
      have : z ∈ levelTrace h c t :=
        ⟨connectedComponentIn_subset {y | h y = 0} _ hz, mem_iUnion.2 ⟨j, hzj⟩⟩
      rw [← hCu] at this
      exact (mem_iUnion.1 this).elim fun k => k.elim0
    obtain ⟨σ, hσ, e, τ, h₁, he, hcut, -, htr₁, n', hn', hcov⟩ :=
      exists_innermost_cut hh hc hdis hsm ht htr hn hn0
    have hσh : IsSphereSystem (fun x => σ * h x) ∧
        spheresOf ι (fun x => σ * h x) = spheresOf ι h := by
      rcases hσ with rfl | rfl
      · simp [hh]
      · simp only [neg_mul, one_mul]
        exact ⟨hh.neg, spheresOf_neg⟩
    obtain ⟨h1, h2⟩ := isEquivalent_handleCut hι hrange hσh.1 (hσh.2 ▸ hH) he hcut
    rw [hσh.2] at h2
    exact (ih n' hn' h₁ (hσh.1.handleCut he hcut) h1 htr₁ hcov).trans h2.symm

end KneserMilnor
