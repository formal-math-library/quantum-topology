import Canon.Lemmas.CobordismSingularities.ConeSpace
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# The neighbourhood of a stratum in the glued space

In the space glued from a configuration of strata the stratum of codimension `i + 1` has an open
neighbourhood that is the quotient of `(0, 1] × W`, `W` the wall over it, together with the
stratum itself: the map is an open embedding off `{1} × W`, is the projection of the wall to the
stratum at `1`, and is a quotient map by itself when every fibre of the wall is inhabited.

## Main definitions

* `CobordismSingularities.ConeSpace.IsCollarHeight h i ε`: below `ε` the radial coordinate is
  free.
* `CobordismSingularities.ConeSpace.nearHomeo hε`: the points below `ε` are the wall times the
  heights below `ε`.
* `CobordismSingularities.ConeSpace.collarSet h i ε`: the neighbourhood of the stratum.
* `CobordismSingularities.ConeSpace.collarMap hε`: the collar from `(0, 1] × W`.

## Main results

* `CobordismSingularities.ConeSpace.isOpen_collarSet`: it is open.
* `CobordismSingularities.ConeSpace.collarMap_one`: at `1` it is the projection.
* `CobordismSingularities.ConeSpace.isOpenEmbedding_collarMap`: off `1` it is an open embedding.
* `CobordismSingularities.ConeSpace.isQuotientMap_collar`: the neighbourhood has the quotient
  topology.
* `CobordismSingularities.ConeSpace.isQuotientMap_collarMap`: no fibre empty, the collar alone
  gives it.
-/

open HigherBord Topology Set

namespace CobordismSingularities.ConeSpace

/-- A function on a part of a space is continuous when it is so on each of a family of open
pieces that cover the space. -/
theorem continuous_of_isOpenEmbedding {ι X Z : Type*} {A : ι → Type*} [TopologicalSpace X]
    [TopologicalSpace Z] [∀ j, TopologicalSpace (A j)] (e : ∀ j, A j → X)
    (he : ∀ j, IsOpenEmbedding (e j)) (hcov : ∀ x, ∃ j a, e j a = x) {s : Set X} {f : s → Z}
    (hf : ∀ j, Continuous (f ∘ s.restrictPreimage (e j))) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨j, a, ha⟩ := hcov x.1
  have hx : s.restrictPreimage (e j) ⟨a, show e j a ∈ s from ha ▸ x.2⟩ = x := Subtype.ext ha
  rw [← hx]
  exact ((Set.restrictPreimage_isOpenEmbedding s (he j)).continuousAt_iff).1
    (hf j).continuousAt

/-- A quotient map times a locally compact space is a quotient map. -/
theorem isQuotientMap_id_prodMap {X X' Y : Type*} [TopologicalSpace X] [TopologicalSpace X']
    [TopologicalSpace Y] [LocallyCompactSpace Y] {f : X' → X} (hf : IsQuotientMap f) :
    IsQuotientMap (Prod.map id f : Y × X' → Y × X) := by
  refine (isQuotientMap_iff _).2 ⟨⟨?_⟩, Function.surjective_id.prodMap hf.surjective⟩
  refine le_antisymm (fun s hs => ?_)
    (continuous_iff_coinduced_le.1 (continuous_id.prodMap hf.continuous))
  rw [isOpen_iff_continuous_mem]
  exact hf.continuous_lift_prod_right (isOpen_iff_continuous_mem.1 hs)

/-- A quotient map restricts to a quotient map over a closed set. -/
theorem isQuotientMap_restrictPreimage_isClosed {X X' : Type*} [TopologicalSpace X]
    [TopologicalSpace X'] {f : X' → X} (hf : IsQuotientMap f) {s : Set X} (hs : IsClosed s) :
    IsQuotientMap (s.restrictPreimage f) := by
  refine isQuotientMap_iff_isClosed.2 ⟨hf.surjective.restrictPreimage _, fun t => ?_⟩
  refine ⟨fun ht => ht.preimage hf.continuous.restrictPreimage, fun ht => ?_⟩
  rw [hs.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed, ← hf.isClosed_preimage,
    ← Set.image_val_preimage_restrictPreimage]
  exact (hs.preimage hf.continuous).isClosedEmbedding_subtypeVal.isClosedMap _ ht

variable {n k l : ℕ} {P : Fin (k + 1) → Set (TotalInf n l)}
  {B : Set ((Fin n → ℝ) × ExtSimplex l)} (h : IsConfiguration P B) (i : Fin k)

/-- Below `ε` the radial coordinate of codimension `i + 1` is free. -/
structure IsCollarHeight (ε : (Fin n → ℝ) × ExtSimplex l → ℝ) : Prop where
  /-- The height is continuous. -/
  continuousOn : ContinuousOn ε B
  /-- The height is positive. -/
  pos : ∀ q ∈ B, 0 < ε q
  /-- Below it the radial coordinate can be given every value below it. -/
  free : ∀ j : Fin (k + 1), (j : ℕ) ≤ i → ∀ x ∈ P j, radial i x < ε x.2 →
    ∀ a, 0 ≤ a → a < ε x.2 → setRadial i a x ∈ P j

include h in
/-- Every codimension of a configuration has such a height. -/
theorem exists_isCollarHeight :
    ∃ ε, IsCollarHeight (P := P) (B := B) i ε :=
  (h.collar i).imp fun _ h' => ⟨h'.1, h'.2.1, h'.2.2⟩

variable {h i} {ε : (Fin n → ℝ) × ExtSimplex l → ℝ}

/-- The height at a point of the glued space. -/
theorem IsCollarHeight.continuous_height (hε : IsCollarHeight (P := P) (B := B) i ε) {c : ℕ} :
    Continuous fun a : Space h c => ε (time h a) :=
  hε.continuousOn.comp_continuous (continuous_time h) (time_mem h)

variable (h i ε)

/-- The points below the height. -/
def nearSet : Set (Space h (i : ℕ)) := {a | radialOn h i a < ε (time h a)}

/-- The heights below `ε` over the wall. -/
def domainSet : Set (Ici (0 : ℝ) × Wall h i) := {p | (p.1 : ℝ) < ε (time h p.2.1)}

variable {h i ε}

/-- The points below the height form an open set. -/
theorem isOpen_nearSet (hε : IsCollarHeight (P := P) (B := B) i ε) : IsOpen (nearSet h i ε) :=
  isOpen_lt (continuous_radialOn h le_rfl) hε.continuous_height

/-- The heights below `ε` form an open set. -/
theorem isOpen_domainSet (hε : IsCollarHeight (P := P) (B := B) i ε) :
    IsOpen (domainSet h i ε) :=
  isOpen_lt (continuous_subtype_val.comp continuous_fst)
    (hε.continuous_height.comp (continuous_subtype_val.comp continuous_snd))

/-- Gluing the shallower walls commutes with changing the radial coordinate. -/
theorem glue_setRadial (a : ℝ) (b : Pieces P (i : ℕ)) (hb : setRadial i a b.2.1 ∈ P b.1.1) :
    (glue h (⟨b.1, setRadial i a b.2.1, hb⟩ : Pieces P (i : ℕ))).idx = (glue h b).idx ∧
      (glue h (⟨b.1, setRadial i a b.2.1, hb⟩ : Pieces P (i : ℕ))).point =
        setRadial i a (glue h b).point := by
  have hw : wallsAt (⟨b.1, setRadial i a b.2.1, hb⟩ : Pieces P (i : ℕ)) = wallsAt b := by
    ext i'
    simp only [mem_wallsAt]
    refine and_congr_right fun _ => and_congr_right fun hlt => ?_
    rw [radial_setRadial (fun he => by subst he; exact lt_irrefl _ hlt)]
  unfold glue
  by_cases hS : (wallsAt b).Nonempty
  · rw [dif_pos hS, dif_pos (hw ▸ hS)]
    refine ⟨?_, ?_⟩ <;> simp only [hw]
    exact (setRadial_stratumPoint
      (Fin.lt_def.2 (mem_wallsAt.1 ((wallsAt b).max'_mem hS)).2.1) a b.2.1).symm
  · rw [dif_neg hS, dif_neg (hw ▸ hS)]
    exact ⟨rfl, rfl⟩

variable (hε : IsCollarHeight (P := P) (B := B) i ε)
include hε

/-- A point of the wall moved to a height below `ε`. -/
noncomputable def shift (p : domainSet h i ε) : nearSet h i ε :=
  ⟨{ idx := p.1.2.1.idx
     idx_le := p.1.2.1.idx_le
     point := setRadial i p.1.1 p.1.2.1.point
     mem := hε.free _ p.1.2.1.idx_le _ p.1.2.1.mem
      (p.1.2.2.trans_lt (hε.pos _ (time_mem h p.1.2.1))) _ p.1.1.2 p.2
     offWalls := fun i' h1 h2 => by
      rw [radial_setRadial (fun he => by subst he; exact lt_irrefl _ h2)]
      exact p.1.2.1.offWalls i' h1 h2 },
    show radial i (setRadial i p.1.1 p.1.2.1.point) < _ by
      rw [radial_setRadial_self]
      exact p.2⟩

/-- A point below `ε` as its height and the point of the wall at height `0`. -/
noncomputable def flatten (a : nearSet h i ε) : domainSet h i ε :=
  ⟨(⟨radialOn h i a.1, radialOn_nonneg h le_rfl a.1⟩,
    ⟨{ idx := a.1.idx
       idx_le := a.1.idx_le
       point := setRadial i 0 a.1.point
       mem := hε.free _ a.1.idx_le _ a.1.mem a.2 0 le_rfl (hε.pos _ (time_mem h a.1))
       offWalls := fun i' h1 h2 => by
        rw [radial_setRadial (fun he => by subst he; exact lt_irrefl _ h2)]
        exact a.1.offWalls i' h1 h2 },
      radial_setRadial_self i 0 _⟩), a.2⟩

/-- The flattening is continuous. -/
theorem continuous_flatten : Continuous (flatten (h := h) hε) := by
  rw [((isQuotientMap_glue h).restrictPreimage_isOpen (isOpen_nearSet hε)).continuous_iff]
  refine continuous_of_isOpenEmbedding (fun j => Sigma.mk j) (fun _ => IsOpenEmbedding.sigmaMk)
    (fun x => ⟨x.1, x.2, rfl⟩) fun j => ?_
  refine Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk ?_ _)
    (Continuous.subtype_mk ?_ _)) _
  · refine ((continuous_radial i).comp (continuous_subtype_val.comp continuous_subtype_val)).congr
      fun x => ?_
    exact (radialOn_glue h le_rfl (⟨j, x.1⟩ : Pieces P (i : ℕ))).symm
  · have hz : ∀ x : Sigma.mk j ⁻¹' (glue h ⁻¹' nearSet h i ε), setRadial i 0 x.1.1 ∈ P j.1 := by
      intro x
      refine hε.free _ j.2 _ x.1.2 ?_ 0 le_rfl (hε.pos _ (h.subset_box _ _ x.1.2))
      have hx : radialOn h i (glue h ⟨j, x.1⟩) < ε (time h (glue h ⟨j, x.1⟩)) := x.2
      rwa [radialOn_glue h le_rfl, time_glue] at hx
    refine ((isQuotientMap_glue h).continuous.comp
      (continuous_sigmaMk.comp (Continuous.subtype_mk ((continuous_setRadial i).comp
        (continuous_const.prodMk (continuous_subtype_val.comp continuous_subtype_val))) hz))).congr
      fun x => ?_
    exact space_ext h (glue_setRadial 0 ⟨j, x.1⟩ (hz x)).1 (glue_setRadial 0 ⟨j, x.1⟩ (hz x)).2

/-- Moving the wall to heights below `ε` is continuous. -/
theorem continuous_shift : Continuous (shift (h := h) hε) := by
  refine Continuous.subtype_mk ?_ _
  have : LocallyCompactSpace (Ici (0 : ℝ)) := isClosed_Ici.locallyCompactSpace
  have hq : IsQuotientMap (Prod.map (id : Ici (0 : ℝ) → Ici (0 : ℝ))
      ({a | radialOn h i a = 0}.restrictPreimage (glue h))) :=
    isQuotientMap_id_prodMap (isQuotientMap_restrictPreimage_isClosed (isQuotientMap_glue h)
      (isClosed_eq (continuous_radialOn h le_rfl) continuous_const))
  rw [(hq.restrictPreimage_isOpen (isOpen_domainSet hε)).continuous_iff]
  refine continuous_of_isOpenEmbedding
    (fun j => Prod.map id ((glue h ⁻¹' {a | radialOn h i a = 0}).restrictPreimage (Sigma.mk j)))
    (fun j => IsOpenEmbedding.id.prodMap
      (Set.restrictPreimage_isOpenEmbedding _ IsOpenEmbedding.sigmaMk))
    (fun x => ⟨x.2.1.1, (x.1, ⟨x.2.1.2, x.2.2⟩), rfl⟩) fun j => ?_
  let D : Set (Ici (0 : ℝ) × (Sigma.mk j ⁻¹' (glue h ⁻¹' {a | radialOn h i a = 0}))) :=
    Prod.map id ((glue h ⁻¹' {a | radialOn h i a = 0}).restrictPreimage (Sigma.mk j)) ⁻¹'
      (Prod.map id ({a | radialOn h i a = 0}.restrictPreimage (glue h)) ⁻¹' domainSet h i ε)
  have hz : ∀ x : D, setRadial i x.1.1 x.1.2.1.1 ∈ P j.1 := by
    intro x
    have h0 : radialOn h i (glue h ⟨j, x.1.2.1⟩) = 0 := x.1.2.2
    rw [radialOn_glue h le_rfl] at h0
    have hlt : (x.1.1 : ℝ) < ε (time h (glue h ⟨j, x.1.2.1⟩)) := x.2
    rw [time_glue] at hlt
    exact hε.free _ j.2 _ x.1.2.1.2 (h0.trans_lt (hε.pos _ (h.subset_box _ _ x.1.2.1.2))) _
      x.1.1.2 hlt
  refine ((isQuotientMap_glue h).continuous.comp
    (continuous_sigmaMk.comp (Continuous.subtype_mk ((continuous_setRadial i).comp
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_subtype_val.comp (continuous_subtype_val.comp
          (continuous_snd.comp continuous_subtype_val))))) hz))).congr fun x => ?_
  exact space_ext h (glue_setRadial _ ⟨j, x.1.2.1⟩ (hz x)).1
    (glue_setRadial _ ⟨j, x.1.2.1⟩ (hz x)).2

/-- The points below `ε` are the wall times the heights below `ε`. -/
noncomputable def nearHomeo : domainSet h i ε ≃ₜ nearSet h i ε where
  toFun := shift hε
  invFun := flatten hε
  left_inv p := by
    refine Subtype.ext (Prod.ext (Subtype.ext (radial_setRadial_self i _ _))
      (Subtype.ext (space_ext h rfl ?_)))
    show setRadial i 0 (setRadial i (p.1.1 : ℝ) p.1.2.1.point) = p.1.2.1.point
    have h0 : radial i p.1.2.1.point = 0 := p.1.2.2
    rw [setRadial_setRadial]
    exact (congrArg (fun r => setRadial i r p.1.2.1.point) h0.symm).trans (setRadial_radial i _)
  right_inv a := by
    refine Subtype.ext (space_ext h rfl ?_)
    show setRadial i (radialOn h i a.1) (setRadial i 0 a.1.point) = a.1.point
    rw [setRadial_setRadial]
    exact setRadial_radial i _
  continuous_toFun := continuous_shift hε
  continuous_invFun := continuous_flatten hε

/-- `(0, 1]` times the wall as the heights below `ε`: `t` is the height `(1 - t) ε`. -/
noncomputable def paramHomeo : Ioc (0 : ℝ) 1 × Wall h i ≃ₜ domainSet h i ε where
  toFun p := ⟨(⟨(1 - p.1.1) * ε (time h p.2.1),
      mul_nonneg (sub_nonneg.2 p.1.2.2) (hε.pos _ (time_mem h _)).le⟩, p.2),
    show (1 - p.1.1) * ε (time h p.2.1) < ε (time h p.2.1) from
      mul_lt_of_lt_one_left (hε.pos _ (time_mem h _)) (sub_lt_self 1 p.1.2.1)⟩
  invFun q := (⟨1 - q.1.1.1 / ε (time h q.1.2.1),
      sub_pos.2 ((div_lt_one (hε.pos _ (time_mem h _))).2 q.2),
      sub_le_self 1 (div_nonneg q.1.1.2 (hε.pos _ (time_mem h _)).le)⟩, q.1.2)
  left_inv p := by
    refine Prod.ext (Subtype.ext ?_) rfl
    show 1 - (1 - p.1.1) * ε (time h p.2.1) / ε (time h p.2.1) = p.1.1
    rw [mul_div_cancel_right₀ _ (hε.pos _ (time_mem h _)).ne', sub_sub_cancel]
  right_inv q := by
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) rfl)
    show (1 - (1 - q.1.1.1 / ε (time h q.1.2.1))) * ε (time h q.1.2.1) = q.1.1.1
    rw [sub_sub_cancel, div_mul_cancel₀ _ (hε.pos _ (time_mem h _)).ne']
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk ?_ _) continuous_snd) _
    exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (hε.continuous_height.comp (continuous_subtype_val.comp continuous_snd))
  continuous_invFun := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _)
      (continuous_snd.comp continuous_subtype_val)
    exact continuous_const.sub ((continuous_subtype_val.comp
      (continuous_fst.comp continuous_subtype_val)).div
      (hε.continuous_height.comp (continuous_subtype_val.comp
        (continuous_snd.comp continuous_subtype_val)))
      fun q => (hε.pos _ (time_mem h _)).ne')

omit hε in
variable (h i ε) in
/-- The neighbourhood of the stratum: its points and the points below `ε`. -/
def collarSet : Set (Space h ((i : ℕ) + 1)) :=
  {b | b.idx = i.succ ∨ radial i b.point < ε b.point.2}

/-- A collapsed point is in the neighbourhood exactly when it is below `ε`. -/
theorem collapse_mem_collarSet_iff (a : Space h (i : ℕ)) :
    collapse h i a ∈ collarSet h i ε ↔ a ∈ nearSet h i ε := by
  by_cases h0 : radialOn h i a = 0
  · rw [collapse_wall h i ⟨a, h0⟩]
    exact iff_of_true (Or.inl rfl) (h0.trans_lt (hε.pos _ (time_mem h a)))
  · rw [collapse_of_ne_zero h i h0]
    refine or_iff_right fun he => ?_
    have := a.idx_le
    have he' : (a.idx : ℕ) = (i : ℕ) + 1 := congrArg Fin.val he
    omega

/-- The neighbourhood is open. -/
theorem isOpen_collarSet : IsOpen (collarSet h i ε) := by
  rw [← (isQuotientMap_glue h).isOpen_preimage, isOpen_sigma_iff]
  rintro ⟨j, hj⟩
  by_cases hji : (j : ℕ) ≤ i
  · have hN := (isOpen_nearSet (h := h) hε).preimage ((isQuotientMap_glue h).continuous.comp
      (continuous_sigmaMk (i := (⟨j, hji⟩ : {j : Fin (k + 1) // (j : ℕ) ≤ (i : ℕ)}))
        (σ := fun j : {j : Fin (k + 1) // (j : ℕ) ≤ (i : ℕ)} => P j.1)))
    convert hN using 1
    ext x
    refine Iff.trans ?_ (collapse_mem_collarSet_iff hε _)
    simp only [Function.comp_apply, collapse_glue]
    rfl
  · obtain rfl : j = i.succ := Fin.ext (by simp only [Fin.val_succ]; omega)
    convert isOpen_univ using 1
    refine Set.eq_univ_of_forall fun x => ?_
    show glue h _ ∈ collarSet h i ε
    rw [glue_stratum]
    exact Or.inl rfl

omit hε in
/-- The stratum lies in the neighbourhood. -/
theorem stratum_mem_collarSet (y : P i.succ) : stratum h i y ∈ collarSet h i ε := Or.inl rfl

/-- The collar: `(0, 1]` times the wall into the neighbourhood, `1` being the vertex. -/
noncomputable def collarMap (p : Ioc (0 : ℝ) 1 × Wall h i) : collarSet h i ε :=
  ⟨collapse h i (nearHomeo hε (paramHomeo hε p)).1,
    (collapse_mem_collarSet_iff hε _).2 (nearHomeo hε (paramHomeo hε p)).2⟩

/-- The collar is continuous. -/
theorem continuous_collarMap : Continuous (collarMap (h := h) hε) :=
  ((continuous_collapse h i).comp (continuous_subtype_val.comp
    ((nearHomeo hε).continuous.comp (paramHomeo hε).continuous))).subtype_mk _

/-- The height of the point given by the collar before collapsing. -/
theorem radialOn_nearHomeo (q : domainSet h i ε) : radialOn h i (nearHomeo hε q).1 = q.1.1 :=
  radial_setRadial_self i _ _

/-- At `1` the collar is the projection of the wall to the stratum. -/
theorem collarMap_one (a : Wall h i) :
    (collarMap hε (⟨1, zero_lt_one, le_rfl⟩, a)).1 = stratum h i (wallPoint h i a) := by
  have e : (nearHomeo hε (paramHomeo hε (⟨1, zero_lt_one, le_rfl⟩, a))).1 = a.1 := by
    refine space_ext h rfl ?_
    show setRadial i ((1 - 1) * ε (time h a.1)) a.1.point = a.1.point
    rw [sub_self, zero_mul]
    exact (congrArg (fun r => setRadial i r a.1.point) a.2.symm).trans (setRadial_radial i _)
  exact (congrArg (collapse h i) e).trans (collapse_wall h i a)

/-- Off `1` the collar is an open embedding, and avoids the stratum. -/
theorem isOpenEmbedding_collarMap :
    IsOpenEmbedding fun p : {p : Ioc (0 : ℝ) 1 × Wall h i // p.1.1 < 1} =>
      (collarMap hε p.1).1 := by
  have hne : ∀ p : {p : Ioc (0 : ℝ) 1 × Wall h i // p.1.1 < 1},
      radialOn h i (nearHomeo hε (paramHomeo hε p.1)).1 ≠ 0 := fun p => by
    rw [radialOn_nearHomeo hε]
    exact (mul_pos (sub_pos.2 p.2) (hε.pos _ (time_mem h _))).ne'
  have hopen : IsOpen {p : Ioc (0 : ℝ) 1 × Wall h i | p.1.1 < 1} :=
    isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const
  let f : {p : Ioc (0 : ℝ) 1 × Wall h i // p.1.1 < 1} → domainSet h i ε :=
    paramHomeo hε ∘ Subtype.val
  have hf : IsOpenEmbedding f :=
    (paramHomeo hε).isOpenEmbedding.comp hopen.isOpenEmbedding_subtypeVal
  let g : {p : Ioc (0 : ℝ) 1 × Wall h i // p.1.1 < 1} → Space h (i : ℕ) :=
    Subtype.val ∘ nearHomeo hε ∘ f
  have hmid : IsOpenEmbedding g :=
    (isOpen_nearSet hε).isOpenEmbedding_subtypeVal.comp ((nearHomeo hε).isOpenEmbedding.comp hf)
  have hcompl : IsOpen {a : Space h (i : ℕ) | radialOn h i a ≠ 0} :=
    isOpen_ne_fun (continuous_radialOn h le_rfl) continuous_const
  let g' : {p : Ioc (0 : ℝ) 1 × Wall h i // p.1.1 < 1} →
      {a : Space h (i : ℕ) // radialOn h i a ≠ 0} := fun p => ⟨g p, hne p⟩
  have hg : Subtype.val ∘ g' = g := rfl
  have hcod : IsOpenEmbedding g' :=
    IsOpenEmbedding.of_comp g' hcompl.isOpenEmbedding_subtypeVal (hg ▸ hmid)
  have e : (fun p : {p : Ioc (0 : ℝ) 1 × Wall h i // p.1.1 < 1} => (collarMap hε p.1).1) =
      (fun a : {a : Space h (i : ℕ) // radialOn h i a ≠ 0} => collapse h i a.1) ∘ g' :=
    funext fun p => by simp only [collarMap, g', g, f, Function.comp_apply]
  rw [e]
  exact (isOpenEmbedding_collapse_compl h i).comp hcod

/-- Off `1` the collar misses the stratum. -/
theorem collarMap_ne_stratum {p : Ioc (0 : ℝ) 1 × Wall h i} (hp : p.1.1 < 1) (y : P i.succ) :
    (collarMap hε p).1 ≠ stratum h i y := by
  have hne : radialOn h i (nearHomeo hε (paramHomeo hε p)).1 ≠ 0 := by
    rw [radialOn_nearHomeo hε]
    exact (mul_pos (sub_pos.2 hp) (hε.pos _ (time_mem h _))).ne'
  intro he
  exact (Set.ext_iff.1 (range_collapse_compl h i) _).1 ⟨⟨_, hne⟩, rfl⟩ ⟨y, he.symm⟩

/-- The neighbourhood consists of the stratum and the image of the collar. -/
theorem mem_range_collarMap_or (b : collarSet h i ε) :
    (∃ p, collarMap hε p = b) ∨ ∃ y, stratum h i y = b.1 := by
  by_cases hb : b.1.idx = i.succ
  · exact Or.inr ⟨⟨b.1.point, hb ▸ b.1.mem⟩, space_ext h hb.symm rfl⟩
  · have hb' : b.1 ∈ (Set.range (stratum h i))ᶜ := by
      rintro ⟨y, hy⟩
      exact hb (congrArg Space.idx hy).symm
    rw [← range_collapse_compl h i] at hb'
    obtain ⟨a, ha⟩ := hb'
    have hnear : a.1 ∈ nearSet h i ε :=
      (collapse_mem_collarSet_iff hε _).1 (by
        rw [show collapse h i a.1 = b.1 from ha]
        exact b.2)
    refine Or.inl ⟨(paramHomeo hε).symm ((nearHomeo hε).symm ⟨a.1, hnear⟩), Subtype.ext ?_⟩
    simp only [collarMap, Homeomorph.apply_symm_apply]
    exact ha

/-- The neighbourhood has the quotient topology of the collar and the stratum together: a stratum
point whose fibre is empty is there all the same. -/
theorem isQuotientMap_collar :
    IsQuotientMap (Sum.elim (collarMap hε) fun y : P i.succ =>
      (⟨stratum h i y, stratum_mem_collarSet y⟩ : collarSet h i ε)) := by
  have hcont : Continuous fun y : P i.succ =>
      (⟨stratum h i y, stratum_mem_collarSet y⟩ : collarSet h i ε) :=
    (isClosedEmbedding_stratum h i).continuous.subtype_mk _
  refine (isQuotientMap_iff _).2 ⟨⟨le_antisymm (fun s hs => ?_)
    (continuous_iff_coinduced_le.1 ((continuous_collarMap hε).sumElim hcont))⟩, fun b => ?_⟩
  · obtain ⟨hs1, hs2⟩ := isOpen_sum_iff.1 hs
    rw [(isOpen_collarSet hε).isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen,
      ← (isQuotientMap_glue h).isOpen_preimage, isOpen_sigma_iff]
    rintro ⟨j, hj⟩
    by_cases hji : (j : ℕ) ≤ i
    · have hO : IsOpen (Subtype.val ''
          ((fun a : nearSet h i ε => collarMap hε ((paramHomeo hε).symm ((nearHomeo hε).symm a)))
            ⁻¹' s)) :=
        (isOpen_nearSet hε).isOpenMap_subtype_val _ (hs1.preimage
          ((paramHomeo hε).symm.continuous.comp (nearHomeo hε).symm.continuous))
      have hO' := hO.preimage ((isQuotientMap_glue h).continuous.comp
        (continuous_sigmaMk (i := (⟨j, hji⟩ : {j : Fin (k + 1) // (j : ℕ) ≤ (i : ℕ)}))
          (σ := fun j : {j : Fin (k + 1) // (j : ℕ) ≤ (i : ℕ)} => P j.1)))
      convert hO' using 1
      ext x
      simp only [Set.mem_preimage, Set.mem_image, Function.comp_apply, Subtype.exists,
        exists_and_right, exists_eq_right]
      simp only [collarMap, Homeomorph.apply_symm_apply, collapse_glue]
      constructor
      · rintro ⟨hm, hms⟩
        exact ⟨(collapse_mem_collarSet_iff hε _).1 (by rw [collapse_glue]; exact hm), hms⟩
      · rintro ⟨hw, hms⟩
        refine ⟨?_, hms⟩
        have := (collapse_mem_collarSet_iff hε _).2 hw
        rwa [collapse_glue] at this
    · obtain rfl : j = i.succ := Fin.ext (by simp only [Fin.val_succ]; omega)
      convert hs2 using 1
      ext y
      simp only [Set.mem_preimage, glue_stratum, Set.mem_image, Subtype.exists, exists_and_right,
        exists_eq_right, Sum.elim_inr]
      exact ⟨fun ⟨_, hy⟩ => hy, fun hy => ⟨stratum_mem_collarSet y, hy⟩⟩
  · rcases mem_range_collarMap_or hε b with ⟨p, hp⟩ | ⟨y, hy⟩
    · exact ⟨Sum.inl p, hp⟩
    · exact ⟨Sum.inr y, Subtype.ext hy⟩

omit hε in
/-- The projection of the wall to the stratum is continuous. -/
theorem continuous_wallPoint : Continuous (wallPoint h i) := by
  refine (isClosedEmbedding_stratum h i).isEmbedding.continuous_iff.2 ?_
  exact ((continuous_collapse h i).comp continuous_subtype_val).congr (collapse_wall h i)

omit hε in
/-- The projection of the wall to the stratum is proper: the fibres are compact. -/
theorem isProperMap_wallPoint : IsProperMap (wallPoint h i) := by
  refine isProperMap_iff_isCompact_preimage.2 ⟨continuous_wallPoint, fun K hK => ?_⟩
  have hT : IsCompact ((fun y : P i.succ => y.1.2) '' K) :=
    hK.image (continuous_snd.comp continuous_subtype_val)
  have hTB : (fun y : P i.succ => y.1.2) '' K ⊆ B := by
    rintro _ ⟨y, -, rfl⟩
    exact h.subset_box _ _ y.2
  have hW : IsCompact ((Subtype.val : Wall h i → Space h (i : ℕ)) ⁻¹'
      (time h ⁻¹' ((fun y : P i.succ => y.1.2) '' K))) :=
    (isClosed_eq (continuous_radialOn h le_rfl) continuous_const).isClosedEmbedding_subtypeVal
      |>.isCompact_preimage (isCompact_preimage_time h hTB hT)
  exact hW.of_isClosed_subset (hK.isClosed.preimage continuous_wallPoint)
    fun a ha => ⟨wallPoint h i a, ha, rfl⟩

/-- When no fibre of the wall is empty the collar alone is a quotient map onto the
neighbourhood. -/
theorem isQuotientMap_collarMap (hne : Function.Surjective (wallPoint h i)) :
    IsQuotientMap (collarMap (h := h) hε) := by
  have hq : IsQuotientMap (wallPoint h i) :=
    isProperMap_wallPoint.isClosedMap.isQuotientMap continuous_wallPoint hne
  have hone : ∀ a : Wall h i, collarMap hε (⟨1, zero_lt_one, le_rfl⟩, a) =
      ⟨stratum h i (wallPoint h i a), stratum_mem_collarSet _⟩ := fun a =>
    Subtype.ext (collarMap_one hε a)
  refine (isQuotientMap_iff _).2 ⟨⟨le_antisymm (fun s hs => ?_)
    (continuous_iff_coinduced_le.1 (continuous_collarMap hε))⟩, fun b => ?_⟩
  · refine ((isQuotientMap_collar hε).isOpen_preimage).1 (isOpen_sum_iff.2 ⟨hs, ?_⟩)
    rw [← hq.isOpen_preimage]
    have hs' : IsOpen ((fun a : Wall h i => ((⟨1, zero_lt_one, le_rfl⟩, a) :
        Ioc (0 : ℝ) 1 × Wall h i)) ⁻¹' (collarMap hε ⁻¹' s)) :=
      (hs : IsOpen (collarMap hε ⁻¹' s)).preimage (continuous_const.prodMk continuous_id)
    convert hs' using 1
    ext a
    simp only [Set.mem_preimage, hone, Sum.elim_inr]
  · rcases mem_range_collarMap_or hε b with ⟨p, hp⟩ | ⟨y, hy⟩
    · exact ⟨p, hp⟩
    · obtain ⟨a, rfl⟩ := hne y
      exact ⟨_, (hone a).trans (Subtype.ext hy)⟩

end CobordismSingularities.ConeSpace
