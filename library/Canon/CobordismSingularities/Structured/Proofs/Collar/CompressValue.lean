import Canon.CobordismSingularities.Proofs.Excision.Compression
import Canon.CobordismSingularities.Structured.Proofs.Excision.ConfigMoved

/-!
# Doubling the coordinates of the deepest stratum in structured values

The coordinates of the deepest stratum are moved to those of twice their index, the vectors of
representatives with them.  Offsets of walls and radial vectors do not use these coordinates, so
moving commutes with the products with links and with the cones on them.

## Main definitions

* `CobordismSingularities.Collar.compressPoint u`, `compressEntry u`, `compressPair u`: moved
  folded points, with values and with representatives.
* `CobordismSingularities.Collar.compressConfigValue X u`: the map of values.

## Main results

* `CobordismSingularities.Collar.continuous_mapValueVec`: moved values are continuous.
* `CobordismSingularities.Collar.productSet_compress`, `coneSet_compress`: products and cones.
-/

open Set Canon Canon.Bordism
open CobordismSingularities.Excision (coordPart fold doubleTop doubleVector injective_doubleTop
  doublePositions coordPart_doublePositions doubleTop_fold doubleTop_eq_self doubleTop_single
  linkCoord_notMem_top radialCoord_lt)
open CobordismSingularities.Structured.Excision (ConfigShape StratumRep StratumValue ConfigValue
  Rep IsOver IsWalls mapClass mapValueVec mkValue codim exists_mapValueVec_eq addRadial_mapVec
  foldedCoord productSet coneSet)
open scoped Topology unitInterval

noncomputable section

namespace CobordismSingularities.Collar

variable {n k : ℕ}

section Continuity

variable {X : ConfigShape n k} {A : Type*} [TopologicalSpace A]
  {T : A → Ambient n →ₗ[ℝ] Ambient n}

/-- Moved classes depend continuously on the map and the class. -/
theorem continuous_mapClass (hT : Continuous fun q : A × Ambient n ↦ T q.1 q.2)
    (j : Fin (k + 1)) : Continuous fun q : A × StratumValue X j ↦ mapClass (T q.1) q.2 := by
  have hq : IsOpenQuotientMap (Quotient.mk _ : StratumRep X j → StratumValue X j) :=
    MulAction.isOpenQuotientMap_quotientMk
  rw [← ((IsOpenQuotientMap.id (X := A)).prodMap hq).continuous_comp_iff]
  have hfv := Rep.continuous_frame_vec (P := X.Frame j) (n := n) (c := (j : ℕ))
  exact hq.continuous.comp (Rep.continuous_iff.2 ⟨hfv.fst.comp continuous_snd,
    continuous_pi fun d ↦ hT.comp
      (continuous_fst.prodMk ((continuous_apply d).comp (hfv.snd.comp continuous_snd)))⟩)

/-- Moved values depend continuously on the map and the value. -/
theorem continuous_mapValueVec (hT : Continuous fun q : A × Ambient n ↦ T q.1 q.2) :
    Continuous fun q : A × ConfigValue X ↦ mapValueVec (T q.1) q.2 := by
  have hs : Continuous fun q : (Σ j, StratumValue X j) × A ↦ mapValueVec (T q.2) q.1 := by
    rw [← Homeomorph.sigmaProdDistrib.symm.comp_continuous_iff']
    exact continuous_sigma fun j ↦
      continuous_sigmaMk.comp ((continuous_mapClass hT j).comp continuous_swap)
  exact hs.comp continuous_swap

end Continuity

variable {X : ConfigShape n (k + 1)} {a : SimplexCategory}
  (u : C(Canon.TopologicalSimplex a.len, I))

/-- Moving vectors is continuous in the parameter and the vector. -/
theorem continuous_doubleVector :
    Continuous fun q : Canon.TopologicalSimplex a.len × Ambient n ↦
      doubleVector n k (u q.1) q.2 :=
  (Excision.continuous_doubleTop.comp ((continuous_subtype_val.comp
    (u.continuous.comp continuous_fst)).prodMk continuous_snd.fst)).prodMk continuous_snd.snd

variable (X) in
/-- The values moved at the times `u`. -/
def compressConfigValue :
    C(Canon.TopologicalSimplex a.len × ConfigValue X, ConfigValue X) :=
  ⟨fun q ↦ mapValueVec (doubleVector n k (u q.1)) q.2,
    continuous_mapValueVec (T := fun s ↦ doubleVector n k (u s)) (continuous_doubleVector u)⟩

/-- A point given by coordinates of doubles, moved. -/
def compressPoint (q : Point n a.len) : Point n a.len :=
  ((doubleTop k (u q.2) q.1.1, q.1.2), q.2)

/-- A folded point with value, moved. -/
def compressEntry (z : Point n a.len × ConfigValue X) : Point n a.len × ConfigValue X :=
  (compressPoint (k := k) u z.1, mapValueVec (doubleVector n k (u z.1.2)) z.2)

/-- A folded point with representative, moved. -/
def compressPair {j : Fin (k + 1 + 1)} (w : Point n a.len × StratumRep X j) :
    Point n a.len × StratumRep X j :=
  (compressPoint (k := k) u w.1, w.2.mapVec (doubleVector n k (u w.1.2)))

/-- Moving points is injective. -/
theorem injective_compressPoint : Function.Injective (compressPoint (n := n) (k := k) u) := by
  intro p q h
  simp only [compressPoint, Prod.ext_iff] at h
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h
  rw [h₃] at h₁
  exact Prod.ext (Prod.ext (injective_doubleTop _ h₁) h₂) h₃

/-- The folded coordinates of a moved point are the moved ones. -/
theorem foldedCoord_doublePositions (y : ℕ → ℝ) (t : ℝ) {v w : ConfigValue X}
    (h : codim w = codim v) :
    foldedCoord (doublePositions n k t y) w = doubleTop k t (foldedCoord y v) := by
  rw [foldedCoord, foldedCoord, coordPart_doublePositions, h, doubleTop_fold t (Nat.sub_le _ _)]

variable {i : Fin (k + 1)} {β : StratumRep X i.succ}

/-- The offsets of walls are not moved. -/
theorem doubleTop_offset (hβ : IsWalls i β) (t : ℝ) {j : ℕ}
    {w : ((ℕ → ℝ) × Ambient n) × ((ℕ → ℝ) × (ℕ → ℝ))} (hw : w ∈ β.walls j) :
    doubleTop k t w.2.1 = w.2.1 ∧
      doubleVector n k t (w.2.2, 0) = ((w.2.2, 0) : Ambient n) := by
  have hoff : ∀ p ∈ stratumCoords (k + 1) (k + 1), p ∉ range (linkCoord (k + 1) i) :=
    fun p hp ⟨q, hq⟩ ↦ linkCoord_notMem_top (Nat.lt_succ_iff.1 i.isLt) q (hq ▸ hp)
  exact ⟨doubleTop_eq_self t fun p hp ↦ (hβ.support j w hw p (hoff p hp)).1,
    Prod.ext (doubleTop_eq_self t fun p hp ↦ (hβ.support j w hw p (hoff p hp)).2) rfl⟩

/-- Putting in the radial vector commutes with the move. -/
theorem addRadial_compress {P : Type} {c : ℕ} (t : ℝ) (r : Rep P n c) :
    (r.mapVec (doubleVector n k t)).addRadial (k + 1) =
      (r.addRadial (k + 1)).mapVec (doubleVector n k t) :=
  addRadial_mapVec _ r
    (Prod.ext (doubleTop_single t (by simp only [radialCoord]; omega) 1) rfl)

variable {u}

/-- A product over moved points is the moved product. -/
theorem productSet_compress {W : Set (Point n a.len × StratumRep X i.succ)}
    (hW : ∀ w ∈ W, IsWalls i w.2) :
    productSet i (compressPair u '' W) = compressEntry u '' productSet i W := by
  have hadd : ∀ {t : ℝ} {pt x : ℕ → ℝ}, doubleTop k t pt = pt →
      pt + doubleTop k t x = doubleTop k t (pt + x) := fun h ↦ by rw [map_add, h]
  ext z
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, j, e, r, hE, pt, r', hover, h₁, h₂⟩
    have hfix := fun {v} ↦ doubleTop_offset (w := v) (hW w hw) (u w.1.2 : ℝ) (j := j)
    obtain ⟨r₀, hover₀, rfl⟩ :=
      IsOver.exists_of_mapVec hover fun v hv ↦ (hfix hv).2
    refine ⟨(((pt + w.1.1.1, w.1.1.2), w.1.2), mkValue _ r₀),
      ⟨w, hw, j, e, r, hE, pt, r₀, hover₀, rfl, rfl⟩, Prod.ext ?_ h₂.symm⟩
    refine Eq.trans ?_ h₁.symm
    exact Prod.ext (Prod.ext (hadd (hfix hover₀.offset).1).symm rfl) rfl
  · rintro ⟨z, ⟨w, hw, j, e, r, hE, pt, r', hover, h₁, h₂⟩, rfl⟩
    have hfix := fun {v} ↦ doubleTop_offset (w := v) (hW w hw) (u w.1.2 : ℝ) (j := j)
    refine ⟨_, mem_image_of_mem _ hw, j, e, r, hE, pt, _,
      hover.mapVec fun v hv ↦ (hfix hv).2, ?_, ?_⟩
    · simp only [compressEntry, h₁]
      exact Prod.ext (Prod.ext (hadd (hfix hover.offset).1).symm rfl) rfl
    · simp only [compressEntry, h₁, h₂]
      rfl

/-- The cone on moved strata is the moved cone. -/
theorem coneSet_compress {S : Set (Point n a.len × ConfigValue X)}
    (hS : ∀ z ∈ S, ∀ β, z.2 = mkValue i.succ β → IsWalls i β) :
    coneSet i (compressEntry u '' S) = compressEntry u '' coneSet i S := by
  have hsingle : ∀ (t b : ℝ) (x : ℕ → ℝ),
      Pi.single (radialCoord (k + 1) i) b + doubleTop k t x =
        doubleTop k t (Pi.single (radialCoord (k + 1) i) b + x) := fun t b x ↦ by
    rw [map_add, doubleTop_single t (radialCoord_lt i)]
  unfold coneSet
  rw [← productSet_compress (u := u) (W := _) ?_]
  · congr 1
    ext w
    constructor
    · rintro ⟨_, ⟨zS, hzS, rfl⟩, β', hβ', b, hb, rfl⟩
      obtain ⟨β, hβ, rfl⟩ := exists_mapValueVec_eq hβ'
      refine ⟨_, ⟨zS, hzS, β, hβ, b, hb, rfl⟩,
        Prod.ext ?_ (addRadial_compress _ β).symm⟩
      exact Prod.ext (Prod.ext (hsingle _ b _).symm rfl) rfl
    · rintro ⟨_, ⟨zS, hzS, β, hβ, b, hb, rfl⟩, rfl⟩
      refine ⟨_, mem_image_of_mem _ hzS, β.mapVec (doubleVector n k (u zS.1.2)), ?_, b, hb,
        Prod.ext (Prod.ext (Prod.ext (hsingle _ b _).symm rfl) rfl)
          (addRadial_compress _ β).symm⟩
      show mapValueVec _ zS.2 = _
      rw [hβ]
      rfl
  · rintro _ ⟨zS, hzS, β, hβ, b, -, rfl⟩
    exact (hS zS hzS β hβ).congr rfl rfl

end CobordismSingularities.Collar
