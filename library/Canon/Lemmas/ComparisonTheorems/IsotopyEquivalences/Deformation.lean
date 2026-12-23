import Canon.Lemmas.ComparisonTheorems.RelativeTensor.EndsCofinal
import Canon.Lemmas.FactorizationHomology.CollarSlide
import Canon.Lemmas.FactorizationHomology.IntervalComponents
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.UnitInterval

/-!
# Deforming inclusions of disks in `[-1, 1]` to homeomorphisms

An inclusion of disc-like open subsets of `[-1, 1]` that is an isotopy equivalence can be deformed
to a homeomorphism through open embeddings: on each component an increasing affine map stretches the
smaller interval to the larger one.  Conversely, an inclusion that can be deformed to a
homeomorphism is bijective on connected components, and both subsets contain the same end points.

## Main results

* `ComparisonTheorems.IntervalModules.exists_isotopy`
* `ComparisonTheorems.IntervalModules.bijective_of_isotopy`
-/

open Set Topology Filter FactorizationHomology FactorizationHomology.IntervalOp

namespace ComparisonTheorems.IntervalModules

/-- The increasing affine bijection `x ↦ m x + c` of the line, for `m > 0`. -/
noncomputable def affineIso {m : ℝ} (hm : 0 < m) (c : ℝ) : ℝ ≃o ℝ :=
  (OrderIso.mulLeft₀ m hm).trans (OrderIso.addRight c)

/-- The values of this bijection. -/
theorem affineIso_apply {m : ℝ} (hm : 0 < m) (c x : ℝ) : affineIso hm c x = m * x + c :=
  rfl

/-- Two intervals of the line with given ends correspond under an increasing affine bijection. -/
theorem exists_affineIso {a b a' b' : ℝ} (h : a < b) (h' : a' < b') :
    ∃ (m : ℝ) (hm : 0 < m) (c : ℝ), affineIso hm c a = a' ∧ affineIso hm c b = b' := by
  have hba : b - a ≠ 0 := (sub_pos.2 h).ne'
  refine ⟨(b' - a') / (b - a), div_pos (sub_pos.2 h') (sub_pos.2 h), a' - (b' - a') / (b - a) * a,
    ?_, ?_⟩
  · rw [affineIso_apply]
    ring
  · rw [affineIso_apply]
    field_simp
    ring

variable {I I' : Set ℝ}

/-- A basic interval of `[-1, 1]` and a larger one with the same end points of `[-1, 1]` correspond
under an increasing affine bijection of the line. -/
theorem exists_affineIso_image (hI : IsBasic (Icc (-1) 1) I) (hI' : IsBasic (Icc (-1) 1) I')
    (h : I ⊆ I') (hend : ∀ x ∈ I', IsLeast (Icc (-1 : ℝ) 1) x ∨ IsGreatest (Icc (-1 : ℝ) 1) x →
      x ∈ I) : ∃ (m : ℝ) (hm : 0 < m) (c : ℝ), affineIso hm c '' I = I' := by
  have h₀ : (-1 : ℝ) ∈ I' → (-1 : ℝ) ∈ I := fun hx =>
    hend _ hx (Or.inl (isLeast_Icc (by norm_num)))
  have h₁ : (1 : ℝ) ∈ I' → (1 : ℝ) ∈ I := fun hx =>
    hend _ hx (Or.inr (isGreatest_Icc (by norm_num)))
  rcases isBasic_Icc_iff.1 hI with ⟨a, ha, -, rfl⟩ | ⟨a, b, ha, hab, hb, rfl⟩ | ⟨b, -, hb, rfl⟩
  · rcases isBasic_Icc_iff.1 hI' with ⟨a', ha', -, rfl⟩ | ⟨a', b', ha', -, -, rfl⟩ |
      ⟨b', hb', -, rfl⟩
    · obtain ⟨m, hm, c, h₂, h₃⟩ := exists_affineIso ha ha'
      exact ⟨m, hm, c, by rw [OrderIso.image_Ico, h₂, h₃]⟩
    · exact absurd (h ⟨le_rfl, ha⟩).1 (not_lt.2 ha')
    · exact absurd (h ⟨le_rfl, ha⟩).1 (not_lt.2 hb')
  · rcases isBasic_Icc_iff.1 hI' with ⟨a', ha', -, rfl⟩ | ⟨a', b', ha', hab', -, rfl⟩ |
      ⟨b', -, hb', rfl⟩
    · exact absurd (h₀ ⟨le_rfl, ha'⟩).1 (not_lt.2 ha)
    · obtain ⟨m, hm, c, h₂, h₃⟩ := exists_affineIso hab hab'
      exact ⟨m, hm, c, by rw [OrderIso.image_Ioo, h₂, h₃]⟩
    · exact absurd (h₁ ⟨hb', le_rfl⟩).2 (not_lt.2 hb)
  · rcases isBasic_Icc_iff.1 hI' with ⟨a', -, ha', rfl⟩ | ⟨a', b', -, -, hb', rfl⟩ |
      ⟨b', -, hb', rfl⟩
    · exact absurd (h ⟨hb, le_rfl⟩).2 (not_lt.2 ha')
    · exact absurd (h ⟨hb, le_rfl⟩).2 (not_lt.2 hb')
    · obtain ⟨m, hm, c, h₂, h₃⟩ := exists_affineIso hb hb'
      exact ⟨m, hm, c, by rw [OrderIso.image_Ioc, h₂, h₃]⟩

/-- An increasing bijection of the line that matches the end points of `[-1, 1]` at `x` carries the
neighbourhoods of `x` in `[-1, 1]` to those of its value. -/
theorem map_nhdsWithin_Icc (A : ℝ ≃o ℝ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1)
    (hA : A x ∈ Icc (-1 : ℝ) 1) (h₀ : A x = -1 ↔ x = -1) (h₁ : A x = 1 ↔ x = 1) :
    map A (𝓝[Icc (-1) 1] x) = 𝓝[Icc (-1) 1] (A x) := by
  refine (A.toHomeomorph.isEmbedding.map_nhdsWithin_eq _ _).trans ?_
  rw [OrderIso.coe_toHomeomorph, OrderIso.image_Icc]
  have h : A (-1) < A 1 := A.strictMono (by norm_num)
  rcases hx.1.eq_or_lt with rfl | hx₀
  · rw [h₀.2 rfl] at h ⊢
    rw [nhdsWithin_Icc_eq_nhdsGE h, nhdsWithin_Icc_eq_nhdsGE (by norm_num)]
  rcases hx.2.eq_or_lt with rfl | hx₁
  · rw [h₁.2 rfl] at h ⊢
    rw [nhdsWithin_Icc_eq_nhdsLE h, nhdsWithin_Icc_eq_nhdsLE (by norm_num)]
  · rw [nhdsWithin_eq_nhds.2 (Icc_mem_nhds (A.strictMono hx₀) (A.strictMono hx₁)),
      nhdsWithin_eq_nhds.2 (Icc_mem_nhds (lt_of_le_of_ne hA.1 fun h => hx₀.ne' (h₀.1 h.symm))
        (lt_of_le_of_ne hA.2 fun h => hx₁.ne (h₁.1 h)))]

variable {U V : Set ℝ}

/-- In a disc-like subset the neighbourhoods of a point are those in the whole interval. -/
theorem nhdsWithin_eq_of_isDiscLike {J : Set ℝ} (hU : IsDiscLike J U) {x : ℝ} (hx : x ∈ U) :
    𝓝[U] x = 𝓝[J] x := by
  obtain ⟨O, hO, rfl⟩ := hU.exists_isOpen
  exact nhdsWithin_eq_nhdsWithin hx.1 hO (by rw [inter_right_comm, inter_self, inter_comm])

/-- **An isotopy equivalence deforms to a homeomorphism** through open embeddings. -/
theorem exists_isotopy (h : IsIsotopyEquivalence (Icc (-1) 1) U V) :
    ∃ H : C(unitInterval × U, V), (∀ x, H (0, x) = Set.inclusion h.subset x) ∧
      (∀ t, IsOpenEmbedding fun x => H (t, x)) ∧ Function.Surjective fun x => H (1, x) := by
  have hUd := h.isDiscLike_left
  have hVd := h.isDiscLike_right
  obtain ⟨k, I, I', hI, hd, hU, hV⟩ := id h
  choose m hm c hφ using fun i => exists_affineIso_image (hI i).1 (hI i).2.1 (hI i).2.2.1
    (hI i).2.2.2
  have hex : ∀ x : U, ∃ i, (x : ℝ) ∈ I i := fun x => mem_iUnion.1 (hU.subset x.2)
  choose i hi using hex
  have hi' : ∀ {x : U} {j}, (x : ℝ) ∈ I j → i x = j := fun {x j} hx => by
    by_contra hne
    exact Set.disjoint_left.1 (hd hne) ((hI _).2.2.1 (hi x)) ((hI _).2.2.1 hx)
  have hic : Continuous i := continuous_discrete_rng.2 fun j => by
    obtain ⟨O, hO, hIO⟩ := (hI j).1.2.2.2.1
    refine (isOpen_induced_iff.2 ⟨O, hO, Set.ext fun x => ⟨fun hx => hi' (hIO.superset
      ⟨hx, hUd.subset x.2⟩), fun hx => ?_⟩⟩)
    have := hi x
    rw [show i x = j from hx, hIO] at this
    exact this.1
  have hpos : ∀ (t : unitInterval) j, 0 < (1 - (t : ℝ)) + t * m j := fun t j => by
    rcases t.2.2.eq_or_lt with ht | ht
    · rw [ht]
      simpa using hm j
    · nlinarith [hm j, t.2.1, mul_nonneg t.2.1 (hm j).le]
  let A : unitInterval → Fin k → ℝ ≃o ℝ := fun t j => affineIso (hpos t j) (t * c j)
  have hAeq : ∀ t j x, A t j x = (1 - (t : ℝ)) * x + t * affineIso (hm j) (c j) x := fun t j x => by
    simp only [A, affineIso_apply]
    ring
  have hmem : ∀ {t j x}, x ∈ I j → A t j x ∈ I' j := fun {t j x} hx => by
    rw [hAeq]
    exact (hI j).2.1.2.2.1.convex ((hI j).2.2.1 hx) ((hφ j).subset (mem_image_of_mem _ hx))
      (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel _ _)
  have hend₀ : ∀ {t j}, (-1 : ℝ) ∈ I j → A t j (-1) = -1 := fun {t j} hj => by
    obtain ⟨y, hy, hy'⟩ := (hφ j).superset ((hI j).2.2.1 hj)
    have h₁ : affineIso (hm j) (c j) (-1) ≤ -1 := by
      conv_rhs => rw [← hy']
      exact (affineIso (hm j) (c j)).monotone ((hI j).1.1 hy).1
    have h₂ := ((hI j).2.1.1 ((hφ j).subset (mem_image_of_mem _ hj))).1
    rw [hAeq, le_antisymm h₁ h₂]
    ring
  have hend₁ : ∀ {t j}, (1 : ℝ) ∈ I j → A t j 1 = 1 := fun {t j} hj => by
    obtain ⟨y, hy, hy'⟩ := (hφ j).superset ((hI j).2.2.1 hj)
    have h₁ : 1 ≤ affineIso (hm j) (c j) 1 := by
      conv_lhs => rw [← hy']
      exact (affineIso (hm j) (c j)).monotone ((hI j).1.1 hy).2
    have h₂ := ((hI j).2.1.1 ((hφ j).subset (mem_image_of_mem _ hj))).2
    rw [hAeq, le_antisymm h₂ h₁]
    ring
  have hA : ∀ {t j x}, x ∈ I j → map (A t j) (𝓝[Icc (-1) 1] x) = 𝓝[Icc (-1) 1] (A t j x) :=
    fun {t j x} hx => map_nhdsWithin_Icc _ ((hI j).1.1 hx) ((hI j).2.1.1 (hmem hx))
      ⟨fun hx' => (A t j).injective (hx'.trans (hend₀ ((hI j).2.2.2 _ (hx' ▸ hmem hx)
        (Or.inl (isLeast_Icc (by norm_num))))).symm), fun hx' => by subst hx'; exact hend₀ hx⟩
      ⟨fun hx' => (A t j).injective (hx'.trans (hend₁ ((hI j).2.2.2 _ (hx' ▸ hmem hx)
        (Or.inr (isGreatest_Icc (by norm_num))))).symm), fun hx' => by subst hx'; exact hend₁ hx⟩
  let H : C(unitInterval × U, V) :=
    { toFun := fun p => ⟨A p.1 (i p.2) p.2, hV.superset (mem_iUnion.2 ⟨_, hmem (hi p.2)⟩)⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have h₁ : Continuous fun p : unitInterval × U => m (i p.2) :=
          continuous_of_discreteTopology.comp (hic.comp continuous_snd)
        have h₂ : Continuous fun p : unitInterval × U => c (i p.2) :=
          continuous_of_discreteTopology.comp (hic.comp continuous_snd)
        simp only [A, affineIso_apply]
        fun_prop }
  refine ⟨H, fun x => Subtype.ext ?_, fun t => .of_continuous_injective_isOpenMap (by fun_prop)
    (fun x y hxy => ?_) (.of_nhds_le fun x => ?_), fun y => ?_⟩
  · change A 0 (i x) x = x
    rw [hAeq]
    simp
  · have h' : A t (i x) x = A t (i y) y := congrArg Subtype.val hxy
    have hij : i x = i y := by
      by_contra hne
      exact Set.disjoint_left.1 (hd hne) (hmem (hi x)) (h' ▸ hmem (hi y))
    rw [hij] at h'
    exact Subtype.ext ((A t _).injective h')
  · refine (Filter.map_le_map_iff Subtype.val_injective).1 (le_of_eq ?_)
    rw [map_nhds_subtype_val, Filter.map_map, nhdsWithin_eq_of_isDiscLike hVd (Subtype.mem _)]
    have hx : (Subtype.val ∘ fun x => H (t, x)) =ᶠ[𝓝 x] A t (i x) ∘ Subtype.val :=
      Filter.mem_of_superset (((isOpen_discrete {i x}).preimage hic).mem_nhds rfl) fun y hy =>
        congrArg (fun j => A t j y) hy
    rw [Filter.map_congr hx, ← Filter.map_map, map_nhds_subtype_val,
      nhdsWithin_eq_of_isDiscLike hUd x.2, hA (hi x)]
    rfl
  · obtain ⟨j, hj⟩ := mem_iUnion.1 (hV.subset y.2)
    obtain ⟨x, hx, hxy⟩ := (hφ j).superset hj
    refine ⟨⟨x, hU.superset (mem_iUnion.2 ⟨j, hx⟩)⟩, Subtype.ext ?_⟩
    change A 1 (i _) x = y
    rw [hi' hx, hAeq, hxy]
    simp

/-- A continuous injection of a disc-like subset in another one sends no interior point of `[-1, 1]`
to an end point. -/
theorem mem_Ioo_of_injective (hU : IsDiscLike (Icc (-1) 1) U) (hV : IsDiscLike (Icc (-1) 1) V)
    {f : U → V} (hf : Continuous f) (hf' : Function.Injective f) {x : U}
    (hx : (x : ℝ) ∈ Ioo (-1 : ℝ) 1) : (f x : ℝ) ∈ Ioo (-1 : ℝ) 1 := by
  obtain ⟨ε, hε, -, -, h⟩ := hU.exists_Ioo_subset x.2 hx.1 hx.2
  have hab : (x : ℝ) - ε / 2 ≤ x + ε / 2 := by linarith
  have hsub : Icc ((x : ℝ) - ε / 2) (x + ε / 2) ⊆ U :=
    (Icc_subset_Ioo (by linarith) (by linarith)).trans h
  let g : ℝ → ℝ := fun z => f (Set.inclusion hsub (projIcc _ _ hab z))
  have hg : ∀ z (hz : z ∈ Icc ((x : ℝ) - ε / 2) (x + ε / 2)), g z = f ⟨z, hsub hz⟩ := fun z hz =>
    congrArg (fun y => (f (Set.inclusion hsub y) : ℝ)) (projIcc_of_mem hab hz)
  have hgc : Continuous g := continuous_subtype_val.comp (hf.comp
    ((continuous_inclusion hsub).comp continuous_projIcc))
  have hgi : InjOn g (Icc ((x : ℝ) - ε / 2) (x + ε / 2)) := fun z hz z' hz' h => by
    rw [hg z hz, hg z' hz'] at h
    exact congrArg Subtype.val (hf' (Subtype.ext h))
  have h₀ : (x : ℝ) - ε / 2 ∈ Icc ((x : ℝ) - ε / 2) (x + ε / 2) := left_mem_Icc.2 hab
  have h₁ : (x : ℝ) + ε / 2 ∈ Icc ((x : ℝ) - ε / 2) (x + ε / 2) := right_mem_Icc.2 hab
  have hx' : (x : ℝ) ∈ Icc ((x : ℝ) - ε / 2) (x + ε / 2) := ⟨by linarith, by linarith⟩
  have hgJ : ∀ z, g z ∈ Icc (-1 : ℝ) 1 := fun z => hV.subset (Subtype.mem _)
  rw [← hg x hx']
  rcases hgc.continuousOn.strictMonoOn_of_injOn_Icc' hab hgi with hm | hm
  · exact ⟨(hgJ _).1.trans_lt (hm h₀ hx' (by linarith)),
      (hm hx' h₁ (by linarith)).trans_le (hgJ _).2⟩
  · exact ⟨(hgJ _).1.trans_lt (hm hx' h₁ (by linarith)),
      (hm h₀ hx' (by linarith)).trans_le (hgJ _).2⟩

/-- **An inclusion that deforms to a homeomorphism is bijective on components**, and it keeps the
end points of `[-1, 1]`. -/
theorem bijective_of_isotopy (hU : IsDiscLike (Icc (-1) 1) U) (hV : IsDiscLike (Icc (-1) 1) V)
    (h : U ⊆ V) (H : C(unitInterval × U, V)) (h₀ : ∀ x, H (0, x) = Set.inclusion h x)
    (hH : ∀ t, IsOpenEmbedding fun x => H (t, x)) (hs : Function.Surjective fun x => H (1, x)) :
    Function.Bijective (continuous_inclusion h).connectedComponentsMap ∧
      ∀ x ∈ V, IsLeast (Icc (-1 : ℝ) 1) x ∨ IsGreatest (Icc (-1 : ℝ) 1) x → x ∈ U := by
  have path : ∀ x t t', ConnectedComponents.mk (H (t, x)) = ConnectedComponents.mk (H (t', x)) :=
    fun x t t' => ConnectedComponents.coe_eq_coe'.2 ((isPreconnected_range
      (f := fun t => H (t, x)) (by fun_prop)).subset_connectedComponent ⟨t', rfl⟩ ⟨t, rfl⟩)
  obtain ⟨e, he⟩ := isHomeomorph_iff_exists_homeomorph.1
    (isHomeomorph_iff_isEmbedding_surjective.2 ⟨(hH 1).isEmbedding, hs⟩)
  have key : ∀ x, ConnectedComponents.mk (Set.inclusion h x) = ConnectedComponents.mk (e x) :=
    fun x => by rw [← h₀, he]; exact path x 0 1
  refine ⟨bijective_connectedComponentsMap_of_mk_eq _ e.symm.continuous (fun x => ?_) (fun y => ?_),
    fun x hx hx' => ?_⟩
  · have := congrArg e.symm.continuous.connectedComponentsMap (key x)
    simpa using this
  · rw [key, e.apply_symm_apply]
  · obtain ⟨y, hy⟩ := hs ⟨x, hx⟩
    replace hy : H (1, y) = ⟨x, hx⟩ := hy
    have hxe : x = -1 ∨ x = 1 := hx'.imp (fun h => h.unique (isLeast_Icc (by norm_num)))
      fun h => h.unique (isGreatest_Icc (by norm_num))
    have hyx : ¬ (y : ℝ) ∈ Ioo (-1 : ℝ) 1 := fun hy' => by
      have := mem_Ioo_of_injective hU hV (hH 1).continuous (hH 1).injective hy'
      rw [hy] at this
      rcases hxe with rfl | rfl
      exacts [lt_irrefl _ this.1, lt_irrefl _ this.2]
    have hye : (y : ℝ) = -1 ∨ (y : ℝ) = 1 := by
      have h' := hU.subset y.2
      by_contra! hne
      exact hyx ⟨lt_of_le_of_ne h'.1 hne.1.symm, lt_of_le_of_ne h'.2 hne.2⟩
    have hxy : uIcc (y : ℝ) x ⊆ V :=
      (connectedComponents_mk_eq_mk_iff (Set.inclusion h y) ⟨x, hx⟩).1
        (by rw [← h₀, ← hy]; exact path y 0 1)
    have hyV := h y.2
    rcases hxe with rfl | rfl <;> rcases hye with hye | hye
    · exact hye ▸ y.2
    · rw [hye] at hxy hyV
      exact absurd ((Ioo_subset_Icc_self.trans Icc_subset_uIcc').trans hxy)
        (RelativeTensor.not_Ioo_subset_of_mem hV hx hyV)
    · rw [hye] at hxy hyV
      exact absurd ((Ioo_subset_Icc_self.trans Icc_subset_uIcc).trans hxy)
        (RelativeTensor.not_Ioo_subset_of_mem hV hyV hx)
    · exact hye ▸ y.2

end ComparisonTheorems.IntervalModules
