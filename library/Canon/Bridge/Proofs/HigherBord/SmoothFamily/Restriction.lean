import Canon.Bridge.Proofs.HigherBord.SmoothFamily.Submanifold
import Canon.Bordism.Higher.Gamma
import Canon.Lemmas.Bordism.Higher.IntSimplex
import Canon.Other.Proofs.HigherCategory.Bordism.PBordOfDim
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.InclChart

/-!
# Restricting smooth families of bordisms to standard simplices

A family of bordisms over an extended simplex, smooth in the parameter, restricts to a family over
the topological simplex which varies continuously in the parameter.  The restriction of tuples of
disjoint bordisms commutes with the change of parameters, with the selection of intervals and with
the unions along maps of pointed sets.

## Main definitions

* `HigherBord.stdToExt`: the inclusion of the topological simplex in the extended one.
* `HigherBord.StablePBordTuple.toOfDim`: the restriction of a tuple of disjoint bordisms.

## Main results

* `HigherBord.StablePBordTuple.toOfDim_spatial`, `HigherBord.StablePBordTuple.toOfDim_reindex`,
  `HigherBord.StablePBordTuple.toOfDim_gamma`: the compatibilities.
-/

open CategoryTheory Set

namespace HigherBord

open Canon Canon.Bordism

variable {r n d l m m' : ℕ} {k k' : Fin d → ℕ}

/-- The topological simplex inside the extended simplex. -/
def stdToExt (s : TopologicalSimplex l) : ExtSimplex l := ⟨s.1, s.2.2⟩

theorem continuous_stdToExt : Continuous (stdToExt (l := l)) :=
  Continuous.subtype_mk continuous_subtype_val _

/-- The inclusion commutes with the affine maps of simplices. -/
theorem stdToExt_map {a b : SimplexCategory} (f : a ⟶ b) (s : TopologicalSimplex a.len) :
    stdToExt (TopologicalSimplex.map f s) = ExtSimplex.map f.toOrderHom (stdToExt s) := by
  refine ExtSimplex.ext (funext fun j ↦ ?_)
  rw [ExtSimplex.map_val, ExtSimplex.pushforward_apply]
  exact FunOnFinite.linearMap_apply_apply ℝ ℝ _ _ _

/-- A smooth function on an extended simplex is continuous. -/
theorem continuous_of_isSmooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ExtSimplex l → F} (hg : ExtSimplex.IsSmooth g) : Continuous g := by
  obtain ⟨G, hG, hGg⟩ := hg
  rw [show g = fun s ↦ G s.1 from funext fun s ↦ (hGg s).symm]
  exact hG.continuous.comp continuous_subtype_val

/-- The continuous family of intervals of a smooth one. -/
noncomputable def IntSimplex.toFamily {k : ℕ} (I : IntSimplex k l) : IntervalFamily k l where
  lo j s := I.a j (stdToExt s)
  hi j s := I.b j (stdToExt s)
  continuous_lo j := (continuous_of_isSmooth (I.smooth_a j)).comp continuous_stdToExt
  continuous_hi j := (continuous_of_isSmooth (I.smooth_b j)).comp continuous_stdToExt
  lo_lt_hi j _ := I.lt j _
  monotone_lo _ := fun i j h ↦ I.a_mono i j h _
  monotone_hi _ := fun i j h ↦ I.b_mono i j h _

/-- The continuous grid of smooth families of intervals. -/
noncomputable def toGrid (I : ∀ i : Fin d, IntSimplex (k i) l) : IntervalGrid k l :=
  fun i ↦ (I i).toFamily

theorem mem_box_toGrid {I : ∀ i : Fin d, IntSimplex (k i) l}
    {q : (Fin d → ℝ) × TopologicalSimplex l} :
    q ∈ (toGrid I).box ↔ (q.1, stdToExt q.2) ∈ boxFamily I :=
  Iff.rfl

/-- The part of a subset of `ℝ^∞ × ℝ^d × |Δ^l|_e` over the topological simplex. -/
def restrictStd (A : Set (TotalInf d l)) : Set (Point d l) :=
  {p | (p.1.1, p.1.2, stdToExt p.2) ∈ A}

/-- A point of a family embedded in `ℝ^r`, found from its image in `ℝ^∞`. -/
theorem inclPoint_preimage_restrictStd (M : Set (Total r d l)) :
    inclPoint r ⁻¹' restrictStd (Total.toInf '' M) =
      Prod.map id stdToExt ⁻¹' bundleSet M := by
  ext q
  constructor
  · rintro ⟨x, hx, hxq⟩
    obtain rfl : x = (q.1.1, q.1.2, stdToExt q.2) := Total.toInf_injective hxq
    exact hx
  · exact fun hq ↦ ⟨_, hq, rfl⟩

/-- A family of bordisms over the extended simplex restricts to one over the topological
simplex. -/
theorem isBordismFamilyOfDim_restrictStd (σ : PBordSimplex r n d k l) :
    IsBordismFamilyOfDim n (toGrid σ.I) (restrictStd (Total.toInf '' σ.M)) := by
  have hzero : ∀ p ∈ restrictStd (Total.toInf '' σ.M), ∀ j, r ≤ j → p.1.1 j = 0 := by
    rintro p ⟨x, -, hxp⟩ j hj
    rw [← congrFun (congrArg Prod.fst hxp) j]
    exact dif_neg (not_lt.2 hj)
  have hbox : ∀ p ∈ restrictStd (Total.toInf '' σ.M), timeParam p ∈ (toGrid σ.I).box := by
    rintro p ⟨x, hx, hxp⟩
    have h2 : x.2 = (p.1.2, stdToExt p.2) := congrArg Prod.snd hxp
    exact mem_box_toGrid.2 ((h2 ▸ σ.subset_box x hx : (p.1.2, stdToExt p.2) ∈ boxFamily σ.I))
  have hfam : IsFibrewiseSubmanifold n (inclPoint r ⁻¹' restrictStd (Total.toInf '' σ.M)) := by
    rw [inclPoint_preimage_restrictStd]
    exact (isFibrewiseSubmanifold_of_submersion σ.submersion).preimage continuous_stdToExt
  refine .intro hbox ⟨r, hzero, hfam⟩ ?_ ?_ ?_ ?_
  · intro p hp hpbox
    have hc : Continuous fun p : Point d l ↦ ((fun i : Fin r ↦ p.1.1 i, p.1.2, stdToExt p.2) :
        Total r d l) :=
      (continuous_pi fun i : Fin r ↦ (continuous_apply (i : ℕ)).comp
        (continuous_fst.comp continuous_fst)).prodMk
        ((continuous_snd.comp continuous_fst).prodMk (continuous_stdToExt.comp continuous_snd))
    have hM : ∀ q ∈ restrictStd (Total.toInf '' σ.M),
        ((fun i : Fin r ↦ q.1.1 i, q.1.2, stdToExt q.2) : Total r d l) ∈ σ.M := by
      intro q hq
      obtain ⟨v, rfl⟩ := exists_inclPoint (hzero q hq)
      have hv : v ∈ inclPoint r ⁻¹' restrictStd (Total.toInf '' σ.M) := hq
      rw [inclPoint_preimage_restrictStd] at hv
      simpa [inclPoint, bundleSet] using hv
    have hpz : ∀ j, r ≤ j → p.1.1 j = 0 := fun j hj ↦
      closure_minimal (fun q hq ↦ hzero q hq j hj)
        (isClosed_eq ((continuous_apply j).comp (continuous_fst.comp continuous_fst))
          continuous_const) hp
    have hpM := σ.isClosed _ (map_mem_closure hc hp hM) (mem_box_toGrid.1 hpbox)
    refine ⟨_, hpM, Prod.ext (funext fun j ↦ ?_) rfl⟩
    by_cases hj : j < r
    · exact dif_pos hj
    · exact (dif_neg hj).trans (hpz j (not_lt.1 hj)).symm
  · intro K hK hKbox
    have hK' : IsCompact (Prod.map id stdToExt '' K) :=
      hK.image (continuous_id.prodMap continuous_stdToExt)
    have hK'box : Prod.map id stdToExt '' K ⊆ boxFamily σ.I :=
      image_subset_iff.2 fun q hq ↦ mem_box_toGrid.1 (hKbox hq)
    have hc : Continuous fun x : ((Fin r → ℝ) × (Fin d → ℝ)) × TopologicalSimplex l ↦
        (inclPoint r x : Point d l) := continuous_inclPoint r
    have hL := σ.proper _ hK'box hK'
    have hsnd : Continuous fun x : Total r d l ↦ ((x.1, x.2.1) : (Fin r → ℝ) × (Fin d → ℝ)) :=
      continuous_fst.prodMk (continuous_fst.comp continuous_snd)
    let S : Set (((Fin r → ℝ) × (Fin d → ℝ)) × TopologicalSimplex l) :=
      {x | (x.1.2, x.2) ∈ K} ∩ Prod.map id stdToExt ⁻¹'
        {y | (y.1.1, y.1.2, y.2) ∈ σ.M ∩ Prod.snd ⁻¹' (Prod.map id stdToExt '' K)}
    have hSc : IsCompact S := by
      refine ((hL.image hsnd).prod (hK.image continuous_snd)).of_isClosed_subset ?_ ?_
      · exact (hK.isClosed.preimage
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).inter
          ((hL.isClosed.preimage
            ((continuous_fst.comp continuous_fst).prodMk
              ((continuous_snd.comp continuous_fst).prodMk continuous_snd))).preimage
            (continuous_id.prodMap continuous_stdToExt))
      · rintro x ⟨hxK, hx⟩
        exact ⟨⟨_, hx, rfl⟩, ⟨_, hxK, rfl⟩⟩
    have heq : restrictStd (Total.toInf '' σ.M) ∩ timeParam ⁻¹' K = inclPoint r '' S := by
      ext p
      constructor
      · rintro ⟨hp, hpK⟩
        obtain ⟨x, rfl⟩ := exists_inclPoint (hzero p hp)
        have hx : x ∈ inclPoint r ⁻¹' restrictStd (Total.toInf '' σ.M) := hp
        rw [inclPoint_preimage_restrictStd] at hx
        exact ⟨x, ⟨hpK, hx, _, hpK, rfl⟩, rfl⟩
      · rintro ⟨x, ⟨hxK, hx, -⟩, rfl⟩
        refine ⟨?_, hxK⟩
        show x ∈ inclPoint r ⁻¹' restrictStd (Total.toInf '' σ.M)
        rw [inclPoint_preimage_restrictStd]
        exact hx
    rw [heq]
    exact hSc.image hc
  · obtain ⟨C, hC⟩ := σ.isBounded.exists_norm_le
    refine (Bornology.forall_isBounded_image_eval_iff).1 fun j ↦ ?_
    refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := max C 0)).subset ?_
    rintro _ ⟨_, ⟨p, ⟨x, hx, hxp⟩, rfl⟩, rfl⟩
    rw [mem_closedBall_zero_iff]
    have hj : extendZero r x.1 j = p.1.1 j := congrFun (congrArg Prod.fst hxp) j
    show ‖p.1.1 j‖ ≤ max C 0
    rw [← hj]
    unfold extendZero
    split_ifs with h
    · exact (norm_le_pi_norm x.1 _).trans ((hC _ ⟨x, hx, rfl⟩).trans (le_max_left _ _))
    · simp
  · intro p hp i j hij w
    obtain ⟨q, rfl⟩ := exists_inclPoint (hzero p hp)
    have hq : q ∈ inclPoint r ⁻¹' restrictStd (Total.toInf '' σ.M) := hp
    rw [inclPoint_preimage_restrictStd] at hq
    set x : Total r d l := (q.1.1, q.1.2, stdToExt q.2) with hxdef
    have hx : x ∈ σ.M := hq
    obtain ⟨-, c, F, -, hF, -, hsub⟩ := σ.cut_submersive i j x hx hij.1 hij.2
    obtain ⟨e, he, hew⟩ := hsub (fun j ↦ w j.1, 0)
      ⟨Submodule.mem_top, Submodule.zero_mem _⟩
    have he2 : e.2.2 = 0 := congrArg Prod.snd hew
    have hev : (e.1, e.2.1) ∈ verticalSpace σ.M x := by
      show _ ∈ Submodule.comap _ _
      rw [Submodule.mem_comap, tangentSpace_eq_ker hF ⟨x, hx, rfl⟩]
      show fderiv ℝ F x.toAmbient (e.1, e.2.1, 0) = 0
      rw [show ((e.1, e.2.1, 0) : Ambient r d l) = e from Prod.ext rfl (Prod.ext rfl he2.symm)]
      exact he
    refine ⟨inclLinear d r (e.1, e.2.1), ?_, fun j' hj' ↦ ?_⟩
    · rw [verticalTangent_inclPoint hzero q]
      refine Submodule.mem_map_of_mem ?_
      have hset : {v | (v, q.2) ∈ inclPoint r ⁻¹' restrictStd (Total.toInf '' σ.M)} =
          {v | (v, x.2.2) ∈ bundleSet σ.M} := by
        rw [inclPoint_preimage_restrictStd]
        rfl
      rw [hset]
      exact (span_tangentConeAt_eq_verticalSpace hx (σ.submersion x hx)).ge hev
    · exact congrFun (congrArg Prod.fst hew) ⟨j', hj'⟩

/-- The restriction of a tuple of disjoint bordisms to the topological simplex. -/
noncomputable def StablePBordTuple.toOfDim (p : StablePBordTuple n d m k l) :
    BordismFamilyOfDim n d m k l where
  intervals := toGrid p.1.1
  part β := restrictStd (p.1.2 β)
  isBordismFamily β := by
    obtain ⟨r, h⟩ := p.2.1
    obtain ⟨σ, hI, hM⟩ := h β
    rw [← hI, ← hM]
    exact isBordismFamilyOfDim_restrictStd σ
  disjoint β β' h := Set.disjoint_left.2 fun _ hx hx' ↦
    Set.disjoint_left.1 (p.2.2 h) hx hx'

/-- The entries of a tuple of disjoint bordisms lie over the boxes. -/
theorem StablePBordTuple.mem_box (p : StablePBordTuple n d m k l) {β : Fin m}
    {x : TotalInf d l} (hx : x ∈ p.1.2 β) : x.2 ∈ boxFamily p.1.1 := by
  obtain ⟨r, h⟩ := p.2.1
  obtain ⟨σ, hI, hM⟩ := h β
  rw [← hM] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact hI ▸ σ.subset_box y hy

/-- Restriction commutes with the change of parameters. -/
theorem StablePBordTuple.toOfDim_spatial {a b : SimplexCategory} (f : a ⟶ b)
    (p : StablePBordTuple n d m k b.len) :
    (p.spatial f.toOrderHom).toOfDim = p.toOfDim.reindex some (fun _ ↦ OrderHom.id) f := by
  refine BordismFamilyOfDim.ext (funext fun i ↦ IntervalFamily.ext ?_ ?_) (funext fun β ↦ ?_)
  · funext j s
    exact congrArg _ (stdToExt_map f s).symm
  · funext j s
    exact congrArg _ (stdToExt_map f s).symm
  · ext x
    constructor
    · intro hx
      refine ⟨?_, β, rfl, ?_⟩
      · have := (p.spatial f.toOrderHom).mem_box hx
        simpa [IntervalGrid.reindex, IntervalFamily.reindex, IntervalGrid.box, boxFamily,
          toGrid, IntSimplex.toFamily, StablePBordTuple.toOfDim, StablePBordTuple.spatial,
          IntSimplex.spatial, stdToExt_map, timeParam] using this
      · show (x.1.1, x.1.2, stdToExt (TopologicalSimplex.map f x.2)) ∈ p.1.2 β
        rw [stdToExt_map]
        exact hx
    · rintro ⟨-, β', h, hx⟩
      obtain rfl := Option.some_injective _ h
      have hx' : (x.1.1, x.1.2, stdToExt (TopologicalSimplex.map f x.2)) ∈ p.1.2 β' := hx
      rw [stdToExt_map] at hx'
      exact hx'

/-- Restriction commutes with the selection of intervals. -/
theorem StablePBordTuple.toOfDim_reindex {a : SimplexCategory}
    (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1)) (p : StablePBordTuple n d m k a.len) :
    (p.reindex g).toOfDim = p.toOfDim.reindex some g (𝟙 a) := by
  refine BordismFamilyOfDim.ext (funext fun i ↦ IntervalFamily.ext ?_ ?_) (funext fun β ↦ ?_)
  · funext j s
    simp [toOfDim, reindex, toGrid, IntSimplex.toFamily, IntSimplex.reindex,
      BordismFamilyOfDim.reindex, IntervalGrid.reindex, IntervalFamily.reindex]
  · funext j s
    simp [toOfDim, reindex, toGrid, IntSimplex.toFamily, IntSimplex.reindex,
      BordismFamilyOfDim.reindex, IntervalGrid.reindex, IntervalFamily.reindex]
  · ext x
    simp only [BordismFamilyOfDim.reindex, reindexPart, TopologicalSimplex.map_id]
    constructor
    · rintro ⟨hx, hb⟩
      refine ⟨?_, β, rfl, hx⟩
      simpa [IntervalGrid.reindex, IntervalFamily.reindex, IntervalGrid.box, boxFamily,
          toGrid, IntSimplex.toFamily, toOfDim, IntSimplex.reindex, timeParam] using hb
    · rintro ⟨hb, β', h, hx⟩
      obtain rfl := Option.some_injective _ h
      refine ⟨hx, ?_⟩
      simpa [IntervalGrid.reindex, IntervalFamily.reindex, IntervalGrid.box, boxFamily,
          toGrid, IntSimplex.toFamily, toOfDim, IntSimplex.reindex, timeParam] using hb

/-- Restriction commutes with the unions along maps of pointed sets, `φ` giving the values of `f`
away from the base point. -/
theorem StablePBordTuple.toOfDim_gamma {a : SimplexCategory} (f : Fin (m + 1) → Fin (m' + 1))
    (φ : Fin m → Option (Fin m')) (hφ : ∀ β j, φ β = some j ↔ f β.succ = j.succ)
    (p : StablePBordTuple n d m k a.len) :
    (p.gamma f).toOfDim = p.toOfDim.reindex φ (fun _ ↦ OrderHom.id) (𝟙 a) := by
  refine BordismFamilyOfDim.ext p.toOfDim.intervals.reindex_id.symm (funext fun j ↦ ?_)
  ext x
  simp only [BordismFamilyOfDim.reindex, reindexPart, TopologicalSimplex.map_id,
    IntervalGrid.reindex_id]
  constructor
  · intro hx
    refine ⟨mem_box_toGrid.2 ((p.gamma f).mem_box hx), ?_⟩
    simp only [toOfDim, restrictStd, gamma, mem_ofPred_eq, mem_iUnion, exists_prop] at hx
    obtain ⟨β, hβ, hx⟩ := hx
    exact ⟨β, (hφ β j).2 hβ, hx⟩
  · rintro ⟨-, β, hβ, hx⟩
    simp only [toOfDim, restrictStd, gamma, mem_ofPred_eq, mem_iUnion, exists_prop]
    exact ⟨β, (hφ β j).1 hβ, hx⟩

end HigherBord
