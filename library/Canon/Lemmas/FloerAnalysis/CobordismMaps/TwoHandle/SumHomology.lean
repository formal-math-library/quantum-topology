/-
The sum of the homologies of the labels is the homology of the hat complex.
-/
import Canon.Lemmas.FloerAnalysis.CobordismMaps.TwoHandle.HatEntries

/-!
# The sum over the labels as the homology of the hat complex

When the differential of a hat complex keeps the labels, the sum of the homologies of the labels
is the homology of the complex, and the map of the sums of a labelled chain map is the map of
homology of the chain map.  So identities between maps of homology, as that of a slide, and exact
sequences hold for the maps of the sums.

## Main definitions

* `FloerAnalysis.TwoHandle.labelInclusion`: a chain on one label as a chain.
* `FloerAnalysis.TwoHandle.sumHomologyEquiv`: the identification.

## Main results

* `FloerAnalysis.TwoHandle.sumHomologyEquiv_sumMap`: the map of the sums.
* `FloerAnalysis.TwoHandle.sumMap_entryCoeff_congr`, `sumMap_entryCoeff_comp`,
  `exact_sumMap_entryCoeff`: equal maps, composites and exact sequences.
-/

noncomputable section

open scoped Polynomial DirectSum
open HeegaardFloer HeegaardFloer.PolynomialHomology Set

namespace FloerAnalysis.TwoHandle

open FlavourLevels

variable {G G' G'' ι ι' ι'' : Type*}

/-- A map by coefficients from a part, read off on a part. -/
theorem toBlock_levelMap_ofBlock [Finite G'] {f : G → G' → ℤ → ZMod 2} {L : Set ℤ}
    (hfin : IsSummable f L) (S : Set G) (S' : Set G') (v : S × L →₀ ZMod 2) :
    toBlock S' L (levelMap f L (ofBlock S L v)) = levelMap (restrictCoeff f S S') L v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single p r =>
    refine Finsupp.ext fun q => ?_
    rw [toBlock_apply, show ofBlock S L (Finsupp.single p r) = Finsupp.single (p.1.1, p.2) r from
      Finsupp.mapDomain_single, levelMap_single_apply hfin]
    exact (levelMap_single_apply (hfin.restrictCoeff S S') p.1 p.2 r q.1 q.2).symm

variable (σ : G → ι)

/-- A chain on the generators of one label as a chain of the hat complex. -/
def labelInclusion (s : ι) :
    ((σ ⁻¹' {s} : Set G) × Flavour.hat.levels →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2) :=
  (hatLevelEquiv (ZMod 2) (Equiv.refl G)).symm.toLinearMap ∘ₗ ofBlock _ _

/-- The part of a chain on one label. -/
def labelProjection (s : ι) :
    (G →₀ ZMod 2) →ₗ[ZMod 2] ((σ ⁻¹' {s} : Set G) × Flavour.hat.levels →₀ ZMod 2) :=
  toBlock _ _ ∘ₗ (hatLevelEquiv (ZMod 2) (Equiv.refl G)).toLinearMap

/-- The level of hat of the inclusion is the inclusion of the part. -/
theorem hatLevelEquiv_labelInclusion (s : ι)
    (v : (σ ⁻¹' {s} : Set G) × Flavour.hat.levels →₀ ZMod 2) :
    hatLevelEquiv (ZMod 2) (Equiv.refl G) (labelInclusion σ s v) = ofBlock _ _ v :=
  LinearEquiv.apply_symm_apply _ _

/-- The part on a label of a chain on that label. -/
theorem labelProjection_labelInclusion (s : ι)
    (v : (σ ⁻¹' {s} : Set G) × Flavour.hat.levels →₀ ZMod 2) :
    labelProjection σ s (labelInclusion σ s v) = v := by
  rw [labelProjection, LinearMap.comp_apply, LinearEquiv.coe_coe, hatLevelEquiv_labelInclusion,
    toBlock_ofBlock]

/-- The part on another label of a chain on one label. -/
theorem labelProjection_labelInclusion_of_ne {s t : ι} (h : t ≠ s)
    (v : (σ ⁻¹' {s} : Set G) × Flavour.hat.levels →₀ ZMod 2) :
    labelProjection σ t (labelInclusion σ s v) = 0 := by
  refine Finsupp.ext fun p => ?_
  rw [labelProjection, LinearMap.comp_apply, LinearEquiv.coe_coe, hatLevelEquiv_labelInclusion,
    toBlock_apply]
  exact Finsupp.mapDomain_of_notMem_range
    (f := fun q : (σ ⁻¹' {s} : Set G) × Flavour.hat.levels => (q.1.1, q.2)) v (p.1.1, p.2)
    (by
      rintro ⟨q, hq⟩
      have e : q.1.1 = p.1.1 := congrArg Prod.fst hq
      exact h ((show σ p.1.1 = t from p.1.2).symm.trans
        (e ▸ (show σ q.1.1 = s from q.1.2))))

variable [Finite G]

/-- A chain is the sum of its parts. -/
theorem sum_labelInclusion_labelProjection (u : G →₀ ZMod 2) :
    ∑ s ∈ labels σ, labelInclusion σ s (labelProjection σ s u) = u := by
  classical
  refine (hatLevelEquiv (ZMod 2) (Equiv.refl G)).injective (Finsupp.ext fun ⟨x, i⟩ => ?_)
  rw [map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single (σ x)]
  · rw [hatLevelEquiv_labelInclusion]
    exact (Finsupp.mapDomain_apply (Subtype.val_injective.prodMap Function.injective_id) _
      ((⟨x, rfl⟩ : (σ ⁻¹' {σ x} : Set G)), i)).trans rfl
  · intro s _ hs
    rw [hatLevelEquiv_labelInclusion]
    exact Finsupp.mapDomain_of_notMem_range
      (f := fun q : (σ ⁻¹' {s} : Set G) × Flavour.hat.levels => (q.1.1, q.2)) _ (x, i) (by
        rintro ⟨q, hq⟩
        exact hs ((show σ q.1.1 = s from q.1.2).symm.trans (congrArg σ (congrArg Prod.fst hq))))
  · exact fun h => absurd ((Set.finite_range σ).mem_toFinset.2 ⟨x, rfl⟩) h

variable {σ} {c : G → G → ℤ → ZMod 2} {d : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)}

/-- The differential of a hat complex that keeps labels. -/
structure IsLabelledDifferential (c : G → G → ℤ → ZMod 2) (σ : G → ι)
    (d : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)) : Prop where
  /-- The counts have no negative drops. -/
  neg : ∀ x y n, n < 0 → c x y n = 0
  /-- They keep labels. -/
  label : ∀ x y n, c x y n ≠ 0 → σ x = σ y
  /-- They are the entries of the differential. -/
  entries : ∀ x y, d (Finsupp.single x 1) y = c x y 0

variable (D : IsLabelledDifferential c σ d)

include D in
/-- The inclusion commutes with the differentials. -/
theorem IsLabelledDifferential.comm_inclusion (s : ι)
    (v : (σ ⁻¹' {s} : Set G) × Flavour.hat.levels →₀ ZMod 2) :
    d (labelInclusion σ s v) = labelInclusion σ s
      (levelDifferential (restrictCoeff c (σ ⁻¹' {s}) (σ ⁻¹' {s})) Flavour.hat.levels v) := by
  refine (hatLevelEquiv (ZMod 2) (Equiv.refl G)).injective ?_
  rw [← levelMap_hatLevelEquiv D.neg (Equiv.refl G) (Equiv.refl G) D.entries,
    hatLevelEquiv_labelInclusion, hatLevelEquiv_labelInclusion]
  exact levelMap_ofBlock (respectsBlock_of_label D.label {s}) (isSummable_hat_plus D.neg).1 v

include D in
/-- The parts commute with the differentials. -/
theorem IsLabelledDifferential.comm_projection (s : ι) (u : G →₀ ZMod 2) :
    labelProjection σ s (d u) =
      levelDifferential (restrictCoeff c (σ ⁻¹' {s}) (σ ⁻¹' {s})) Flavour.hat.levels
        (labelProjection σ s u) := by
  rw [labelProjection, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    ← levelMap_hatLevelEquiv D.neg (Equiv.refl G) (Equiv.refl G) D.entries]
  exact toBlock_levelMap (respectsBlock_of_label D.label {s}) (isSummable_hat_plus D.neg).1 _

include D in
/-- `U` commutes with the differential of a label. -/
theorem IsLabelledDifferential.commute (s : ι) :
    Commute (lowerLevel (ZMod 2) (σ ⁻¹' {s} : Set G) Flavour.hat.levels)
      (levelDifferential (restrictCoeff c (σ ⁻¹' {s}) (σ ⁻¹' {s})) Flavour.hat.levels) := by
  refine LinearMap.ext fun v => ?_
  change lowerLevel (ZMod 2) (σ ⁻¹' {s} : Set G) Flavour.hat.levels
      (levelMap (restrictCoeff c (σ ⁻¹' {s}) (σ ⁻¹' {s})) Flavour.hat.levels v) =
    levelMap (restrictCoeff c (σ ⁻¹' {s}) (σ ⁻¹' {s})) Flavour.hat.levels
      (lowerLevel (ZMod 2) (σ ⁻¹' {s} : Set G) Flavour.hat.levels v)
  exact lowerLevel_levelMap Flavour.hat
    (isSummable_hat_plus (c := restrictCoeff c (σ ⁻¹' {s}) (σ ⁻¹' {s}))
      fun x y => D.neg x.1 y.1).1 (fun x y => D.neg x.1 y.1) v

include D in
/-- The inclusion of a label acts on homology. -/
theorem IsLabelledDifferential.exists_inclusion (s : ι) :
    ∃ F : blockHomology c σ s →+ differentialHomology d,
      ∀ v hv hv', F (cycleClass (D.commute s) v hv) = homologyMk d ⟨labelInclusion σ s v, hv'⟩ := by
  choose rep hrep hrep' using exists_cycleClass_eq (D.commute s)
  have hcyc : ∀ v, levelDifferential _ Flavour.hat.levels v = 0 →
      labelInclusion σ s v ∈ LinearMap.ker d := fun v hv =>
    LinearMap.mem_ker.2 ((D.comm_inclusion s v).trans (by rw [hv, map_zero]))
  let g : blockHomology c σ s → differentialHomology d :=
    fun a => homologyMk d ⟨labelInclusion σ s (rep a), hcyc _ (hrep a)⟩
  have hg : ∀ v hv hv', g (cycleClass (D.commute s) v hv) =
      homologyMk d ⟨labelInclusion σ s v, hv'⟩ := fun v hv hv' => by
    obtain ⟨e, he⟩ := PolynomialHomology.sub_mem_range (D.commute s)
      (hrep' (cycleClass (D.commute s) v hv))
    exact homologyMk_eq_iff.2 ⟨labelInclusion σ s e, by rw [D.comm_inclusion, he, map_sub]⟩
  refine ⟨AddMonoidHom.mk' g fun a b => ?_, hg⟩
  refine (congrArg g ((congrArg₂ (· + ·) (hrep' a) (hrep' b)).symm.trans
    (PolynomialHomology.cycleClass_add (D.commute s) _ _ (hrep a) (hrep b)).symm)).trans
    ((hg _ _ (hcyc _ (by rw [map_add, hrep a, hrep b, add_zero]))).trans ?_)
  refine Eq.trans (congrArg (homologyMk d) (Subtype.ext ?_)) (map_add (homologyMk d) _ _)
  exact map_add (labelInclusion σ s) _ _

/-- The sum over the labels to the homology of the complex. -/
def toHomology [DecidableEq ι] : (⨁ s, blockHomology c σ s) →+ differentialHomology d :=
  DirectSum.toAddMonoid fun s => (D.exists_inclusion s).choose

/-- On the class of a cycle of one label. -/
theorem toHomology_lof [DecidableEq ι] (s : ι) (v) (hv) (hv') :
    toHomology D (DirectSum.lof (ZMod 2)[X] ι (fun s => blockHomology c σ s) s
      (cycleClass (D.commute s) v hv)) = homologyMk d ⟨labelInclusion σ s v, hv'⟩ := by
  exact (DirectSum.toAddMonoid_of (fun s => (D.exists_inclusion s).choose) s _).trans
    ((D.exists_inclusion s).choose_spec v hv hv')

include D in
/-- The group of a label without generators is zero. -/
theorem eq_zero_of_notMem_labels {s : ι} (hs : s ∉ labels σ) (a : blockHomology c σ s) :
    a = 0 := by
  obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq (D.commute s) a
  refine (cycleClass_eq_zero _).2 ?_
  rw [show v = 0 from Finsupp.ext fun p =>
    (hs ((Set.finite_range σ).mem_toFinset.2 ⟨p.1.1, p.1.2⟩)).elim]
  exact zero_mem _

/-- **The sum over the labels is the homology of the complex.** -/
theorem bijective_toHomology [DecidableEq ι] : Function.Bijective (toHomology D) := by
  refine ⟨(injective_iff_map_eq_zero (toHomology D)).2 fun x hx => ?_, fun a => ?_⟩
  · choose v hv hvx using fun s => exists_cycleClass_eq (D.commute s) (x s)
    have hcyc : ∀ s, labelInclusion σ s (v s) ∈ LinearMap.ker d := fun s =>
      LinearMap.mem_ker.2 ((D.comm_inclusion s _).trans (by rw [hv s, map_zero]))
    have hsum : x = ∑ s ∈ labels σ,
        DirectSum.lof (ZMod 2)[X] ι (fun s => blockHomology c σ s) s (x s) := by
      refine DFinsupp.ext fun t => ?_
      rw [DFinsupp.finsetSum_apply]
      by_cases ht : t ∈ labels σ
      · exact ((Finset.sum_eq_single_of_mem t ht fun s _ hne =>
          DirectSum.of_eq_of_ne (β := fun s => blockHomology c σ s) s t _ (Ne.symm hne)).trans
            (DirectSum.of_eq_same (β := fun s => blockHomology c σ s) t _)).symm
      · rw [eq_zero_of_notMem_labels D ht (x t)]
        exact (Finset.sum_eq_zero fun s hs =>
          DirectSum.of_eq_of_ne (β := fun s => blockHomology c σ s) s t _
            fun e => ht (e ▸ hs)).symm
    have h : toHomology D x =
        homologyMk d (∑ s ∈ labels σ, ⟨labelInclusion σ s (v s), hcyc s⟩) := by
      conv_lhs => rw [hsum]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← hvx s, toHomology_lof D s _ _ (hcyc s)]
    rw [h, homologyMk_eq_zero_iff] at hx
    obtain ⟨t, ht⟩ := hx
    rw [hsum]
    refine Finset.sum_eq_zero fun s hs => ?_
    refine (congrArg (DirectSum.lof (ZMod 2)[X] ι (fun s => blockHomology c σ s) s)
      ((hvx s).symm.trans ((cycleClass_eq_zero _).2 ?_))).trans (map_zero _)
    refine ⟨labelProjection σ s t, ?_⟩
    rw [← D.comm_projection, ht, Submodule.coe_sum, map_sum,
      Finset.sum_eq_single_of_mem s hs fun s' _ hne =>
        labelProjection_labelInclusion_of_ne σ (Ne.symm hne) _]
    exact labelProjection_labelInclusion σ s (v s)
  · obtain ⟨⟨u, hu⟩, rfl⟩ := homologyMk_surjective d a
    have hp : ∀ s, levelDifferential _ Flavour.hat.levels (labelProjection σ s u) = 0 := fun s => by
      rw [← D.comm_projection, LinearMap.mem_ker.1 hu, map_zero]
    refine ⟨∑ s ∈ labels σ, DirectSum.lof (ZMod 2)[X] ι (fun s => blockHomology c σ s) s
      (cycleClass (D.commute s) _ (hp s)), ?_⟩
    rw [map_sum, Finset.sum_congr rfl fun s _ => toHomology_lof D s _ (hp s)
      (LinearMap.mem_ker.2 ((D.comm_inclusion s _).trans (by rw [hp s, map_zero]))), ← map_sum]
    refine congrArg _ (Subtype.ext ?_)
    rw [Submodule.coe_sum]
    exact sum_labelInclusion_labelProjection σ u

/-- The identification of the sum over the labels with the homology of the complex. -/
def sumHomologyEquiv [DecidableEq ι] : (⨁ s, blockHomology c σ s) ≃+ differentialHomology d :=
  AddEquiv.ofBijective _ (bijective_toHomology D)

variable [Finite G'] [DecidableEq ι] {σ' : G' → ι'} [DecidableEq ι'] {c' : G' → G' → ℤ → ZMod 2}
  {d' : (G' →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)} (D' : IsLabelledDifferential c' σ' d')
  {φ φ' : (G →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)}

include D D' in
/-- **The map of the sums is the map of homology.** -/
theorem sumHomologyEquiv_sumMap (H : IsLabelledMap c c' (entryCoeff φ) σ σ')
    (hφ : φ ∘ₗ d = d' ∘ₗ φ) (x : ⨁ s, blockHomology c σ s) :
    sumHomologyEquiv D' (sumMap H x) = homologyMap φ hφ (sumHomologyEquiv D x) := by
  show toHomology D' (sumMap H x) = homologyMap φ hφ (toHomology D x)
  induction x using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | of s a =>
    obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq (D.commute s) a
    have hv₀ : labelInclusion σ s v ∈ LinearMap.ker d :=
      LinearMap.mem_ker.2 ((D.comm_inclusion s v).trans (by rw [hv, map_zero]))
    have hproj : ∀ t, levelMap (restrictCoeff (entryCoeff φ) (σ ⁻¹' {s}) (σ' ⁻¹' {t}))
        Flavour.hat.levels v = labelProjection σ' t (φ (labelInclusion σ s v)) := fun t => by
      rw [labelProjection, LinearMap.comp_apply, LinearEquiv.coe_coe,
        ← levelMap_hatLevelEquiv (fun x y n => entryCoeff_of_neg φ x y) (Equiv.refl G)
          (Equiv.refl G') (fun x y => (entryCoeff_zero φ x y).symm), hatLevelEquiv_labelInclusion,
        toBlock_levelMap_ofBlock
          (isSummable_hat_plus fun x y n => entryCoeff_of_neg φ x y).1]
    have hw : ∀ t, levelDifferential (restrictCoeff c' (σ' ⁻¹' {t}) (σ' ⁻¹' {t}))
        Flavour.hat.levels
          (levelMap (restrictCoeff (entryCoeff φ) (σ ⁻¹' {s}) (σ' ⁻¹' {t}))
            Flavour.hat.levels v) = 0 := fun t => by
      change levelMap _ _ (levelMap _ _ v) = 0
      rw [H.block_comm s t, show levelMap _ Flavour.hat.levels v = 0 from hv, map_zero]
    show toHomology D' (sumMap H (DirectSum.lof (ZMod 2)[X] ι (fun s => blockHomology c σ s) s
        (cycleClass (D.commute s) v hv))) = homologyMap φ hφ (toHomology D (DirectSum.lof
          (ZMod 2)[X] ι (fun s => blockHomology c σ s) s (cycleClass (D.commute s) v hv)))
    refine ((congrArg (toHomology D') (sumMap_lof H s (cycleClass (D.commute s) v hv))).trans
      (map_sum (toHomology D') _ _)).trans
      (Eq.trans ?_ (congrArg (homologyMap φ hφ) (toHomology_lof D s v hv hv₀)).symm)
    rw [homologyMap_homologyMk]
    rw [Finset.sum_congr rfl fun t _ =>
      (congrArg (fun b => toHomology D' (DirectSum.lof (ZMod 2)[X] ι'
          (fun t => blockHomology c' σ' t) t b))
        (blockMap_cycleClass H s t (D.commute s) (D'.commute t) v hv (hw t))).trans
        (toHomology_lof D' t _ (hw t)
          (LinearMap.mem_ker.2 ((D'.comm_inclusion t _).trans (by rw [hw t, map_zero])))),
      ← map_sum]
    refine congrArg _ (Subtype.ext ?_)
    rw [Submodule.coe_sum, Finset.sum_congr rfl fun t _ =>
      congrArg (labelInclusion σ' t) (hproj t)]
    exact sum_labelInclusion_labelProjection σ' _

include D D' in
/-- Chain maps with one map of homology have one map of the sums. -/
theorem sumMap_entryCoeff_congr (H : IsLabelledMap c c' (entryCoeff φ) σ σ')
    (H' : IsLabelledMap c c' (entryCoeff φ') σ σ') (hφ : φ ∘ₗ d = d' ∘ₗ φ)
    (hφ' : φ' ∘ₗ d = d' ∘ₗ φ') (h : homologyMap φ hφ = homologyMap φ' hφ') :
    sumMap H = sumMap H' :=
  LinearMap.ext fun x => (sumHomologyEquiv D').injective
    (by rw [sumHomologyEquiv_sumMap D D' H hφ, sumHomologyEquiv_sumMap D D' H' hφ', h])

variable [Finite G''] {σ'' : G'' → ι''} [DecidableEq ι''] {c'' : G'' → G'' → ℤ → ZMod 2}
  {d'' : (G'' →₀ ZMod 2) →ₗ[ZMod 2] (G'' →₀ ZMod 2)} (D'' : IsLabelledDifferential c'' σ'' d'')
  {ψ : (G' →₀ ZMod 2) →ₗ[ZMod 2] (G'' →₀ ZMod 2)}
  {χ : (G →₀ ZMod 2) →ₗ[ZMod 2] (G'' →₀ ZMod 2)}

include D D' D'' in
/-- A composite on homology is a composite of the maps of the sums. -/
theorem sumMap_entryCoeff_comp (H : IsLabelledMap c c' (entryCoeff φ) σ σ')
    (H' : IsLabelledMap c' c'' (entryCoeff ψ) σ' σ'')
    (H'' : IsLabelledMap c c'' (entryCoeff χ) σ σ'') (hφ : φ ∘ₗ d = d' ∘ₗ φ)
    (hψ : ψ ∘ₗ d' = d'' ∘ₗ ψ) (hχ : χ ∘ₗ d = d'' ∘ₗ χ)
    (h : homologyMap ψ hψ ∘ₗ homologyMap φ hφ = homologyMap χ hχ) :
    sumMap H' ∘ₗ sumMap H = sumMap H'' :=
  LinearMap.ext fun x => (sumHomologyEquiv D'').injective (by
    rw [LinearMap.comp_apply, sumHomologyEquiv_sumMap D' D'' H' hψ,
      sumHomologyEquiv_sumMap D D' H hφ, sumHomologyEquiv_sumMap D D'' H'' hχ, ← h,
      LinearMap.comp_apply])

include D D' D'' in
/-- An exact sequence on homology is an exact sequence of the sums. -/
theorem exact_sumMap_entryCoeff (H : IsLabelledMap c c' (entryCoeff φ) σ σ')
    (H' : IsLabelledMap c' c'' (entryCoeff ψ) σ' σ'') (hφ : φ ∘ₗ d = d' ∘ₗ φ)
    (hψ : ψ ∘ₗ d' = d'' ∘ₗ ψ) (h : Function.Exact (homologyMap φ hφ) (homologyMap ψ hψ)) :
    Function.Exact (sumMap H) (sumMap H') := by
  intro y
  rw [← (sumHomologyEquiv D'').map_eq_zero_iff, sumHomologyEquiv_sumMap D' D'' H' hψ, h]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨(sumHomologyEquiv D).symm a, (sumHomologyEquiv D').injective
      (by rw [sumHomologyEquiv_sumMap D D' H hφ, AddEquiv.apply_symm_apply, ha])⟩
  · rintro ⟨x, rfl⟩
    exact ⟨_, (sumHomologyEquiv_sumMap D D' H hφ x).symm⟩

end FloerAnalysis.TwoHandle

end
