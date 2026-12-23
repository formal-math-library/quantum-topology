import Canon.CobordismLow.Structured.Proofs.Opens.Fields
import Canon.Lemmas.CobordismSingularities.LeftInverse
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.InclChart
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.Transport

/-!
# Linear motions of the positions of bordisms

A family, continuous in the parameter, of injective linear maps of `ℝ^∞` which send the sequences
with `N` coordinates to sequences with boundedly many, uniformly in the parameter, moves families
of bordisms to families of bordisms over the same grid.  On a family it has a continuous inverse,
so fields of a kind with only admissible values are carried along, changed by a continuous map of
values.

## Main definitions

* `CobordismSingularities.Excision.PositionMove l`: the motions.
* `CobordismSingularities.Excision.PositionMove.moveFamily`, `moveField`: the moved families.

## Main results

* `CobordismSingularities.Excision.PositionMove.moveFamily_reindex`, `moveField_reindex`: moving
  commutes with reindexing.
-/

open CategoryTheory Set Filter Canon Canon.Bordism
open CobordismLow.Opens (value)
open scoped Topology ContDiff

noncomputable section

namespace CobordismSingularities.Excision

/-- A continuous family of injective linear maps of `ℝ^∞` which keeps the number of coordinates
bounded. -/
structure PositionMove (l : ℕ) where
  /-- The maps. -/
  map : TopologicalSimplex l → (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ)
  continuous_map : Continuous fun q : TopologicalSimplex l × (ℕ → ℝ) ↦ map q.1 q.2
  injective : ∀ s, Function.Injective (map s)
  exists_bound : ∀ N, ∃ R, ∀ s v, (∀ j, N ≤ j → v j = 0) → ∀ j, R ≤ j → map s v j = 0

namespace PositionMove

variable {n m l : ℕ} {k : Fin n → ℕ} (F : PositionMove l)

/-- The first coordinates of a sequence. -/
def cut (N : ℕ) : (ℕ → ℝ) →L[ℝ] (Fin N → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (i : ℕ)

/-- Finitely many coordinates as a sequence. -/
def pad (N : ℕ) : (Fin N → ℝ) →L[ℝ] (ℕ → ℝ) :=
  ContinuousLinearMap.pi fun j ↦ if h : j < N then ContinuousLinearMap.proj ⟨j, h⟩ else 0

/-- The padded coordinates. -/
theorem pad_apply (N : ℕ) (v : Fin N → ℝ) (j : ℕ) :
    pad N v j = if h : j < N then v ⟨j, h⟩ else 0 := by
  by_cases h : j < N <;> simp [pad, h]

/-- A sequence with `N` coordinates is that of its first `N`. -/
theorem pad_cut {N : ℕ} {v : ℕ → ℝ} (h : ∀ j, N ≤ j → v j = 0) : pad N (cut N v) = v := by
  funext j
  rw [pad_apply]
  split_ifs with hj
  · rfl
  · exact (h j (not_lt.1 hj)).symm

/-- The maps in finitely many coordinates. -/
def chart (N R : ℕ) (s : TopologicalSimplex l) : (Fin N → ℝ) →L[ℝ] (Fin R → ℝ) :=
  LinearMap.toContinuousLinearMap ((cut R).toLinearMap ∘ₗ F.map s ∘ₗ (pad N).toLinearMap)

/-- The maps in finitely many coordinates are continuous in the parameter. -/
theorem continuous_chart (N R : ℕ) : Continuous (F.chart N R) :=
  continuous_clm_apply.2 fun _ ↦
    (cut R).continuous.comp (F.continuous_map.comp (continuous_id.prodMk continuous_const))

variable {F} in
/-- In enough coordinates the maps in finitely many are injective. -/
theorem injective_chart {N R : ℕ}
    (hR : ∀ s v, (∀ j, N ≤ j → v j = 0) → ∀ j, R ≤ j → F.map s v j = 0)
    (s : TopologicalSimplex l) : Function.Injective (F.chart N R s) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  have hz : ∀ j, N ≤ j → pad N v j = 0 := fun j hj ↦ by simp [pad_apply, not_lt.2 hj]
  have : F.map s (pad N v) = 0 := funext fun j ↦ by
    rcases lt_or_ge j R with hj | hj
    · exact congrFun hv ⟨j, hj⟩
    · exact hR s _ hz j hj
  have h0 := F.injective s (this.trans (map_zero _).symm)
  funext i
  simpa [pad_apply] using congrFun h0 (i : ℕ)

/-- The moved point. -/
def apply (p : Point n l) : Point n l := ((F.map p.2 p.1.1, p.1.2), p.2)

/-- The moved vector. -/
def tangentMap (s : TopologicalSimplex l) : Ambient n →ₗ[ℝ] Ambient n :=
  (F.map s).prodMap LinearMap.id

/-- The moved vectors depend continuously on the parameter and the vector. -/
theorem continuous_tangentMap :
    Continuous fun q : TopologicalSimplex l × Ambient n ↦ F.tangentMap q.1 q.2 :=
  (F.continuous_map.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
    (continuous_snd.comp continuous_snd)

/-- The moved point is continuous. -/
theorem continuous_apply' : Continuous (F.apply (n := n)) :=
  ((F.continuous_map.comp (continuous_snd.prodMk (continuous_fst.comp continuous_fst))).prodMk
    (continuous_snd.comp continuous_fst)).prodMk continuous_snd

/-- Moving points is injective. -/
theorem apply_injective : Function.Injective (F.apply (n := n)) := fun p q h ↦ by
  have hs : p.2 = q.2 := (congrArg Prod.snd h :)
  refine Prod.ext (Prod.ext (F.injective p.2 ?_) (congrArg (fun x : Point n l ↦ x.1.2) h :)) hs
  refine (congrArg (fun x : Point n l ↦ x.1.1) h).trans ?_
  rw [hs]
  rfl

/-- The moved vertical tangent vectors are vertical tangent vectors of the moved set. -/
theorem map_verticalTangent_le (M : Set (Point n l)) (p : Point n l) :
    (verticalTangent M p).map (F.tangentMap p.2) ≤
      verticalTangent (F.apply '' M) (F.apply p) := by
  refine (Submodule.map_span_le _ _ _).2 fun y hy ↦ ?_
  obtain ⟨α, G, _, r, δ, hδ, hmem, hlim⟩ := exists_fun_of_mem_tangentConeAt hy
  have hS : Continuous (F.tangentMap (n := n) p.2) :=
    F.continuous_tangentMap.comp (continuous_const.prodMk continuous_id)
  refine Submodule.subset_span (mem_tangentConeAt_of_seq G r (fun t ↦ F.tangentMap p.2 (δ t))
    ((map_zero (F.tangentMap (n := n) p.2) ▸ (hS.tendsto 0)).comp hδ) ?_ ?_)
  · filter_upwards [hmem] with t ht
    refine ⟨(p.1 + δ t, p.2), ht, Prod.ext (Prod.ext ?_ rfl) rfl⟩
    exact map_add (F.map p.2) p.1.1 (δ t).1
  · simpa [Function.comp_def] using (hS.tendsto y).comp hlim

variable {I : IntervalGrid k l} {M : Set (Point n l)}

/-- Sets with boundedly many coordinates have a continuous inverse of the motion. -/
theorem exists_back (N : ℕ) : ∃ g : C(Point n l, Point n l),
    ∀ p : Point n l, (∀ j, N ≤ j → p.1.1 j = 0) → g (F.apply p) = p := by
  obtain ⟨R, hR⟩ := F.exists_bound N
  obtain ⟨L, hL, hLA⟩ :=
    exists_continuous_leftInverse (F.continuous_chart N R) (injective_chart hR)
  refine ⟨⟨fun q ↦ ((pad N (L q.2 (cut R q.1.1)), q.1.2), q.2), ?_⟩, fun p hp ↦ ?_⟩
  · exact (((pad N).continuous.comp ((hL.comp continuous_snd).clm_apply
      ((cut R).continuous.comp (continuous_fst.comp continuous_fst)))).prodMk
        (continuous_snd.comp continuous_fst)).prodMk continuous_snd
  · refine Prod.ext (Prod.ext ?_ rfl) rfl
    show pad N (L p.2 (cut R (F.map p.2 p.1.1))) = p.1.1
    have h := hLA p.2 (cut N p.1.1)
    rw [show F.chart N R p.2 (cut N p.1.1) =
      cut R (F.map p.2 (pad N (cut N p.1.1))) from rfl, pad_cut hp] at h
    rw [h, pad_cut hp]

/-- The moved set has a chart in finitely many coordinates. -/
theorem exists_chart_image (hM : IsBordismFamily I M) :
    ∃ N : ℕ, (∀ p ∈ F.apply '' M, ∀ j, N ≤ j → p.1.1 j = 0) ∧
      IsFibrewiseSubmanifold n (inclPoint N ⁻¹' (F.apply '' M)) := by
  obtain ⟨N, hN⟩ := hM.exists_chart_le
  obtain ⟨R₀, hR₀⟩ := F.exists_bound N
  obtain ⟨R, hR, hNR⟩ : ∃ R, R₀ ≤ R ∧ N ≤ R := ⟨max R₀ N, le_max_left _ _, le_max_right _ _⟩
  have hbound : ∀ s v, (∀ j, N ≤ j → v j = 0) → ∀ j, R ≤ j → F.map s v j = 0 :=
    fun s v hv j hj ↦ hR₀ s v hv j (hR.trans hj)
  have hz : ∀ p ∈ M, ∀ j, N ≤ j → p.1.1 j = 0 := (hN N le_rfl).1
  refine ⟨R + N, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩ j hj
    exact hbound p.2 _ (hz p hp) j (by omega)
  obtain ⟨L, hL, hLA⟩ :=
    exists_continuous_leftInverse (F.continuous_chart N R) (injective_chart hbound)
  let ι : (Fin N → ℝ) →L[ℝ] (Fin R → ℝ) := (cut R).comp (pad N)
  let π : (Fin R → ℝ) →L[ℝ] (Fin N → ℝ) := (cut N).comp (pad R)
  let e : ((Fin R → ℝ) × (Fin N → ℝ)) ≃L[ℝ] (Fin (R + N) → ℝ) :=
    LinearEquiv.toContinuousLinearEquiv
      { Fin.appendEquiv R N with
        map_add' := fun v w ↦ funext <| Fin.addCases (by simp) (by simp)
        map_smul' := fun c v ↦ funext <| Fin.addCases (by simp) (by simp) }
  let fwd : ((Fin (R + N) → ℝ) × (Fin n → ℝ)) ×
      (((Fin N → ℝ) →L[ℝ] (Fin R → ℝ)) × ((Fin R → ℝ) →L[ℝ] (Fin N → ℝ))) →
        (Fin (R + N) → ℝ) × (Fin n → ℝ) := fun x ↦
    let z := (e.symm x.1.1).2 + π (e.symm x.1.1).1
    let y := (e.symm x.1.1).1 + x.2.1 z - ι z
    (e (y, z - x.2.2 y), x.1.2)
  let bwd : ((Fin (R + N) → ℝ) × (Fin n → ℝ)) ×
      (((Fin N → ℝ) →L[ℝ] (Fin R → ℝ)) × ((Fin R → ℝ) →L[ℝ] (Fin N → ℝ))) →
        (Fin (R + N) → ℝ) × (Fin n → ℝ) := fun x ↦
    let z := (e.symm x.1.1).2 + x.2.2 (e.symm x.1.1).1
    let y := (e.symm x.1.1).1 - x.2.1 z + ι z
    (e (y, z - π y), x.1.2)
  have he : ContDiff ℝ ∞ e := e.contDiff
  have he' : ContDiff ℝ ∞ e.symm := e.symm.contDiff
  have hfwd : ContDiff ℝ ∞ fwd := by fun_prop
  have hbwd : ContDiff ℝ ∞ bwd := by fun_prop
  let par : TopologicalSimplex l →
      ((Fin N → ℝ) →L[ℝ] (Fin R → ℝ)) × ((Fin R → ℝ) →L[ℝ] (Fin N → ℝ)) := fun s ↦
      (F.chart N R s, L s)
  have hpar : Continuous par := (F.continuous_chart N R).prodMk hL
  have hcancel : ∀ a b c : Fin R → ℝ, a + b - c - b + c = a ∧ a - b + c + b - c = a :=
    fun a b c ↦ ⟨by abel, by abel⟩
  let G : (((Fin (R + N) → ℝ) × (Fin n → ℝ)) × TopologicalSimplex l) ≃ₜ
      ((Fin (R + N) → ℝ) × (Fin n → ℝ)) × TopologicalSimplex l :=
    { toFun := fun q ↦ (fwd (q.1, par q.2), q.2)
      invFun := fun q ↦ (bwd (q.1, par q.2), q.2)
      left_inv := fun q ↦ by simp [fwd, bwd, -map_add, -map_sub, hcancel]
      right_inv := fun q ↦ by simp [fwd, bwd, -map_add, -map_sub, hcancel]
      continuous_toFun := (hfwd.continuous.comp
        (continuous_fst.prodMk (hpar.comp continuous_snd))).prodMk continuous_snd
      continuous_invFun := (hbwd.continuous.comp
        (continuous_fst.prodMk (hpar.comp continuous_snd))).prodMk continuous_snd }
  have key : ∀ q : ((Fin (R + N) → ℝ) × (Fin n → ℝ)) × TopologicalSimplex l,
      (∀ j, N ≤ j → (inclPoint (R + N) q).1.1 j = 0) →
        F.apply (inclPoint (R + N) q) = inclPoint (R + N) (G q) := by
    intro q hq
    set v : Fin N → ℝ := cut N (inclPoint (R + N) q).1.1
    have hv : pad N v = (inclPoint (R + N) q).1.1 := pad_cut hq
    have hsymm : e.symm q.1.1 = (ι v, 0) := by
      refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
      · show q.1.1 (Fin.castAdd N i) = pad N v i
        have := i.isLt
        simp [hv, inclPoint, show (i : ℕ) < R + N by omega]
        rfl
      · show q.1.1 (Fin.natAdd R i) = 0
        exact (dif_pos (show R + (i : ℕ) < R + N by omega)).symm.trans (hq (R + i) (by omega))
    have hπι : π (ι v) = v := by
      funext i
      have := i.isLt
      simp [π, ι, cut, pad_apply, show (i : ℕ) < R by omega]
    have hG : G q = ((e (F.chart N R q.2 v, 0), q.1.2), q.2) := by
      show (fwd (q.1, par q.2), q.2) = _
      simp [fwd, par, hsymm, hπι, hLA]
    rw [hG]
    refine Prod.ext (Prod.ext (funext fun j ↦ ?_) rfl) rfl
    show F.map q.2 (inclPoint (R + N) q).1.1 j =
      if h : j < R + N then e (F.chart N R q.2 v, 0) ⟨j, h⟩ else 0
    rw [← hv]
    rcases lt_or_ge j R with hj | hj
    · rw [dif_pos (by omega),
        show (⟨j, by omega⟩ : Fin (R + N)) = Fin.castAdd N ⟨j, hj⟩ from rfl]
      exact (Fin.append_left (F.chart N R q.2 v) 0 ⟨j, hj⟩).symm
    · have h0 := hbound q.2 (pad N v) (fun i hi ↦ by simp [pad_apply, not_lt.2 hi]) j hj
      rw [h0]
      split_ifs with h
      · rw [show (⟨j, h⟩ : Fin (R + N)) = Fin.natAdd R ⟨j - R, by omega⟩ from
          Fin.ext (by simp; omega)]
        exact (Fin.append_right (F.chart N R q.2 v) 0 _).symm
      · rfl
  convert ((hN (R + N) (by omega)).2).image_openPartialHomeomorph G.toOpenPartialHomeomorph
    (subset_univ _) (fun _ _ ↦ rfl) (IsSmoothAlongFibres.of_contDiff_param hfwd hpar univ)
    (IsSmoothAlongFibres.of_contDiff_param hbwd hpar univ) using 1
  ext q
  constructor
  · rintro ⟨p, hp, hpq⟩
    have hp' := inclPoint_projLinear (N := R + N) (p := p) fun j hj ↦ hz p hp j (by omega)
    refine ⟨(projLinear n (R + N) p.1, p.2), (congrArg (· ∈ M) hp').mpr hp,
      inclPoint_injective ?_⟩
    show inclPoint (R + N) (G _) = inclPoint (R + N) q
    rw [← key _ fun j hj ↦ by rw [hp']; exact hz p hp j hj, hp', hpq]
  · rintro ⟨q', hq', rfl⟩
    exact ⟨_, hq', key q' (hz _ hq')⟩

/-- A motion carries families of bordisms to families of bordisms. -/
theorem isBordismFamily_image (hM : IsBordismFamily I M) :
    IsBordismFamily I (F.apply '' M) where
  mem_box := by
    rintro _ ⟨p, hp, rfl⟩
    exact hM.mem_box p hp
  exists_chart := F.exists_chart_image hM
  isClosed q hq hb := by
    obtain ⟨N, hN⟩ := hM.exists_chart_le
    obtain ⟨g, hg⟩ := F.exists_back (n := n) N
    have hgM : ∀ p ∈ M, g (F.apply p) = p := fun p hp ↦ hg p ((hN N le_rfl).1 p hp)
    have hC : IsClosed {y : Point n l | F.apply (g y) = y} :=
      isClosed_eq (F.continuous_apply'.comp g.continuous) continuous_id
    have hfix : F.apply (g q) = q := closure_minimal
      (by rintro _ ⟨p, hp, rfl⟩; exact congrArg F.apply (hgM p hp)) hC hq
    refine ⟨g q, hM.isClosed _ (map_mem_closure g.continuous hq ?_) ?_, hfix⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact (hgM p hp).symm ▸ hp
    · exact (congrArg timeParam hfix :) ▸ hb
  proper K hK hKI := by
    convert (hM.proper K hK hKI).image F.continuous_apply' using 1
    exact (image_inter_preimage F.apply M (timeParam ⁻¹' K)).symm
  bounded := by
    have hb := Bornology.forall_isBounded_image_eval_iff.2 hM.bounded
    let S : Set (ℕ → ℝ) :=
      Set.univ.pi fun j ↦ closure (Function.eval j '' ((fun p : Point n l ↦ p.1.1) '' M))
    have hcs : CompactSpace (TopologicalSimplex l) :=
      isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin (l + 1)))
    have hS : IsCompact ((univ : Set (TopologicalSimplex l)) ×ˢ S) :=
      isCompact_univ.prod (isCompact_univ_pi fun j ↦ (hb j).isCompact_closure)
    refine Bornology.forall_isBounded_image_eval_iff.1 fun j ↦
      ((hS.image ((continuous_apply j).comp F.continuous_map)).isBounded).subset ?_
    rintro _ ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
    exact ⟨(p.2, p.1.1), ⟨trivial, fun i _ ↦ subset_closure ⟨_, ⟨p, hp, rfl⟩, rfl⟩⟩, rfl⟩
  submersive := by
    rintro _ ⟨p, hp, rfl⟩ i j hij w
    obtain ⟨e, he, hew⟩ := hM.submersive p hp i j hij w
    exact ⟨F.tangentMap p.2 e, F.map_verticalTangent_le M p ⟨e, he, rfl⟩, hew⟩

/-- The moved family. -/
def moveFamily (σ : BordismFamily n m k l) : BordismFamily n m k l where
  intervals := σ.intervals
  part β := F.apply '' σ.part β
  isBordismFamily β := F.isBordismFamily_image (σ.isBordismFamily β)
  disjoint _ _ hne := (disjoint_image_iff F.apply_injective).2 (σ.disjoint hne)

/-- The points of the moved family. -/
theorem total_moveFamily (σ : BordismFamily n m k l) :
    (F.moveFamily σ).total = F.apply '' σ.total :=
  image_iUnion.symm

/-- A motion that moves nothing leaves a family unchanged. -/
theorem moveFamily_eq_self (σ : BordismFamily n m k l) (h : ∀ p : Point n l, F.apply p = p) :
    F.moveFamily σ = σ :=
  BordismFamily.ext rfl (funext fun _ ↦ (image_congr fun p _ ↦ h p).trans (image_id' _))

/-- The motion has a continuous inverse on a family. -/
theorem exists_back_total (σ : BordismFamily n m k l) : ∃ g : C(Point n l, Point n l),
    ∀ p ∈ σ.total, g (F.apply p) = p := by
  choose N hN using fun β ↦ (σ.isBordismFamily β).exists_chart_le
  obtain ⟨g, hg⟩ := F.exists_back (n := n) (Finset.univ.sup N)
  refine ⟨g, fun p hp ↦ hg p fun j hj ↦ ?_⟩
  obtain ⟨β, hβ⟩ := mem_iUnion.1 hp
  exact (hN β _ le_rfl).1 p hβ j ((Finset.le_sup (Finset.mem_univ β)).trans hj)

variable {D : FieldType n}

section Field

variable {a : SimplexCategory} (F : PositionMove a.len)
  (v : C(TopologicalSimplex a.len × D.Value, D.Value)) (hD : ∀ W x, D.IsAdmissible W x)

/-- A family with field moved, its values changed by a map of values at each parameter. -/
def moveField (σ : StructuredFamily (fieldStructure D) m k a) :
    StructuredFamily (fieldStructure D) m k a :=
  have hmem : ∀ y : (F.moveFamily σ.family).total,
      (F.exists_back_total σ.family).choose y.1 ∈ σ.family.total := fun y ↦ by
    obtain ⟨p, hp, hpy⟩ := (F.total_moveFamily σ.family).le y.2
    rw [← hpy, (F.exists_back_total σ.family).choose_spec p hp]
    exact hp
  ⟨F.moveFamily σ.family, ({
    value := fun y ↦ v (y.1.2, value σ ⟨(F.exists_back_total σ.family).choose y.1, hmem y⟩)
    continuous_value := v.continuous.comp ((continuous_snd.comp continuous_subtype_val).prodMk
      ((σ.str : TangentField D σ.family.total).continuous_value.comp
        (((F.exists_back_total σ.family).choose.continuous.comp
          continuous_subtype_val).subtype_mk _)))
    isAdmissible := fun _ ↦ hD _ _ } : TangentField D (F.moveFamily σ.family).total)⟩

variable {F v}

/-- The value at a moved point. -/
theorem value_moveField (σ : StructuredFamily (fieldStructure D) m k a)
    (p : σ.family.total) (h : F.apply p.1 ∈ (F.moveField v hD σ).family.total) :
    value (F.moveField v hD σ) ⟨F.apply p.1, h⟩ = v (p.1.2, value σ p) := by
  show v (p.1.2, value σ ⟨(F.exists_back_total σ.family).choose (F.apply p.1), _⟩) = _
  exact congrArg (fun x ↦ v (p.1.2, value σ x))
    (Subtype.ext ((F.exists_back_total σ.family).choose_spec p.1 p.2))

/-- A point of the moved family comes from one with the changed value. -/
theorem exists_oldPoint (σ : StructuredFamily (fieldStructure D) m k a) {β : Fin m}
    {y : Point n a.len} (hy : y ∈ (F.moveField v hD σ).family.part β) :
    ∃ p : σ.family.total, p.1 ∈ σ.family.part β ∧ F.apply p.1 = y ∧
      value (F.moveField v hD σ) ⟨y, (F.moveField v hD σ).family.mem_total_of_mem_part hy⟩ =
        v (p.1.2, value σ p) := by
  obtain ⟨p, hp, rfl⟩ := hy
  exact ⟨⟨p, σ.family.mem_total_of_mem_part hp⟩, hp, rfl,
    value_moveField (F := F) (v := v) hD σ ⟨p, σ.family.mem_total_of_mem_part hp⟩ _⟩

/-- A motion that changes nothing leaves a family with field unchanged. -/
theorem moveField_eq_self (σ : StructuredFamily (fieldStructure D) m k a)
    (h : ∀ p : Point n a.len, F.apply p = p) (hv : ∀ s x, v (s, x) = x) :
    F.moveField v hD σ = σ := by
  refine StructuredFamily.eq_of_value_eq (F.moveFamily_eq_self _ h) fun p hp hp' ↦ ?_
  refine Eq.trans ?_ (hv p.2 _)
  refine Eq.trans ?_ (value_moveField hD σ ⟨p, hp'⟩ ((h p).symm ▸ hp))
  exact TangentField.value_congr _ (h p).symm _ _

variable {b : SimplexCategory} {m' : ℕ} {k' : Fin n → ℕ} {G : PositionMove b.len}
  {w : C(TopologicalSimplex b.len × D.Value, D.Value)}

/-- Moving commutes with reindexing. -/
theorem moveFamily_reindex (f : a ⟶ b)
    (hF : ∀ s, F.map s = G.map (TopologicalSimplex.map f s)) (σ : BordismFamily n m k b.len)
    (φ : Fin m → Option (Fin m')) (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) :
    F.moveFamily (σ.reindex φ g f) = (G.moveFamily σ).reindex φ g f := by
  refine BordismFamily.ext rfl (funext fun γ ↦ Set.ext fun p ↦ ?_)
  constructor
  · rintro ⟨q, ⟨hb, β, hφ, hq⟩, rfl⟩
    exact ⟨hb, β, hφ, _, hq, by simp only [apply, hF]⟩
  · rintro ⟨hb, β, hφ, ⟨⟨x, t⟩, s⟩, hq, hpq⟩
    obtain rfl : s = TopologicalSimplex.map f p.2 := congrArg Prod.snd hpq
    obtain rfl : t = p.1.2 := congrArg (fun y : Point n b.len ↦ y.1.2) hpq
    refine ⟨((x, p.1.2), p.2), ⟨hb, β, hφ, hq⟩, Prod.ext (Prod.ext ?_ rfl) rfl⟩
    show F.map p.2 x = p.1.1
    rw [hF]
    exact (congrArg (fun y : Point n b.len ↦ y.1.1) hpq :)

/-- Moving fields commutes with reindexing. -/
theorem moveField_reindex (f : a ⟶ b)
    (hF : ∀ s, F.map s = G.map (TopologicalSimplex.map f s))
    (hv : ∀ s x, v (s, x) = w (TopologicalSimplex.map f s, x))
    (σ : StructuredFamily (fieldStructure D) m k b) (φ : Fin m → Option (Fin m'))
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) :
    F.moveField v hD (σ.reindex φ g f) = (G.moveField w hD σ).reindex φ g f := by
  refine StructuredFamily.eq_of_value_eq (moveFamily_reindex f hF σ.family φ g)
    fun y hy hy' ↦ ?_
  obtain ⟨γ, hγ⟩ := mem_iUnion.1 hy
  obtain ⟨p, -, rfl, hp⟩ := exists_oldPoint hD (σ.reindex φ g f) hγ
  refine hp.trans ((hv _ _).trans ?_)
  let p₀ := CobordismLow.Opens.basePoint σ φ g f p
  have h₀ : G.apply p₀.1 ∈ (G.moveField w hD σ).family.total :=
    (G.total_moveFamily σ.family).ge (mem_image_of_mem _ p₀.2)
  refine Eq.trans ?_ (TangentField.value_congr
    ((G.moveField w hD σ).str : TangentField D (G.moveField w hD σ).family.total) ?_ h₀
    (CobordismLow.Opens.basePoint (G.moveField w hD σ) φ g f ⟨_, hy'⟩).2)
  · exact (value_moveField hD σ p₀ h₀).symm
  · show G.apply p₀.1 = ((F.apply p.1).1, TopologicalSimplex.map f (F.apply p.1).2)
    simp only [apply, hF]
    rfl

end Field

end PositionMove

end CobordismSingularities.Excision
