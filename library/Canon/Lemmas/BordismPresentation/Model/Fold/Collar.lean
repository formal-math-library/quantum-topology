/-
Maps of the product of the segment and a surface made from planar maps in the two collars.
-/
import Canon.Bordism.Basic
import Canon.Lemmas.Bordism.HalfLineMaps
import Canon.Lemmas.BordismPresentation.Model.Fold.Planar
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Planar maps spread over the collars

A bordism `S` is cut into its incoming collar up to the height one, its outgoing collar up to the
height one, and the core between them.  Two maps of the square with one affine band on the edge of
height one give a continuous map of `[0, 1] × S` to itself: the first in the incoming collar, the
second in the outgoing one, the band over the core.

## Main definitions

* `BordismPresentation.Fold.colIn`, `colOut`, `core`: the collars of height one and the core.
* `BordismPresentation.Fold.BandMap`: maps of the square which are a band on the edge `τ = 1`.
* `BordismPresentation.Fold.collarLift`: the map of `[0, 1] × S`.

## Main results

* `BordismPresentation.Fold.collarLift_eq_iff`: values of two such maps agree only at one level
  of one line of a collar, or at one point of the core.
-/

open scoped Manifold ContDiff
open Set Function BordismB
open Manifold (halfLineMk halfLineCoord)

noncomputable section

namespace BordismPresentation.Fold

variable {m : ℕ} {M N : ClosedOrientedManifold m} (S : BordismB M N)

/-- The incoming collar up to the height one. -/
def colIn (p : Icc (0 : ℝ) 1 × M.carrier) : S.carrier := S.inCollar (halfLineMk p.1, p.2)

/-- The outgoing collar up to the height one. -/
def colOut (p : Icc (0 : ℝ) 1 × N.carrier) : S.carrier := S.outCollar (halfLineMk p.1, p.2)

/-- The points outside the two collars of height below one. -/
def core : Set S.carrier :=
  (S.inCollar '' {q | halfLineCoord q.1 < 1} ∪ S.outCollar '' {q | halfLineCoord q.1 < 1})ᶜ

/-- The in-collar in the coordinates of the unit interval is continuous. -/
@[fun_prop]
theorem continuous_colIn : Continuous (colIn S) :=
  S.isLocalDiffeomorph_inCollar.contMDiff.continuous.comp
    ((Manifold.continuous_halfLineMk.comp (continuous_subtype_val.comp continuous_fst)).prodMk
      continuous_snd)

/-- The out-collar in the coordinates of the unit interval is continuous. -/
@[fun_prop]
theorem continuous_colOut : Continuous (colOut S) :=
  S.isLocalDiffeomorph_outCollar.contMDiff.continuous.comp
    ((Manifold.continuous_halfLineMk.comp (continuous_subtype_val.comp continuous_fst)).prodMk
      continuous_snd)

/-- The incoming collar of height one is injective. -/
theorem injective_colIn : Injective (colIn S) := fun p q h => by
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (S.injective_inCollar h)
  refine Prod.ext (Subtype.ext ?_) h₂
  simpa [max_eq_left, p.1.2.1, q.1.2.1] using congrArg halfLineCoord h₁

/-- The outgoing collar of height one is injective. -/
theorem injective_colOut : Injective (colOut S) := fun p q h => by
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (S.injective_outCollar h)
  refine Prod.ext (Subtype.ext ?_) h₂
  simpa [max_eq_left, p.1.2.1, q.1.2.1] using congrArg halfLineCoord h₁

/-- The two collars of height one are disjoint. -/
theorem colIn_ne_colOut (p : Icc (0 : ℝ) 1 × M.carrier) (q : Icc (0 : ℝ) 1 × N.carrier) :
    colIn S p ≠ colOut S q := fun h =>
  disjoint_left.1 S.disjoint_range ⟨_, rfl⟩ ⟨_, h.symm⟩

/-- A point of the incoming collar lies in the core exactly at the height one. -/
theorem colIn_mem_core_iff (p : Icc (0 : ℝ) 1 × M.carrier) :
    colIn S p ∈ core S ↔ (p.1 : ℝ) = 1 := by
  simp only [core, mem_compl_iff, mem_union, not_or]
  constructor
  · intro h
    refine le_antisymm p.1.2.2 (not_lt.1 fun hlt => h.1 ⟨(halfLineMk p.1, p.2), ?_, rfl⟩)
    simpa [max_eq_left p.1.2.1] using hlt
  · intro h
    refine ⟨?_, ?_⟩
    · rintro ⟨q, hq, he⟩
      obtain rfl := S.injective_inCollar he
      simp [h] at hq
    · rintro ⟨q, -, he⟩
      exact disjoint_left.1 S.disjoint_range ⟨_, rfl⟩ ⟨q, he⟩

/-- A point of the outgoing collar lies in the core exactly at the height one. -/
theorem colOut_mem_core_iff (p : Icc (0 : ℝ) 1 × N.carrier) :
    colOut S p ∈ core S ↔ (p.1 : ℝ) = 1 := by
  simp only [core, mem_compl_iff, mem_union, not_or]
  constructor
  · intro h
    refine le_antisymm p.1.2.2 (not_lt.1 fun hlt => h.2 ⟨(halfLineMk p.1, p.2), ?_, rfl⟩)
    simpa [max_eq_left p.1.2.1] using hlt
  · intro h
    refine ⟨?_, ?_⟩
    · rintro ⟨q, -, he⟩
      exact disjoint_left.1 S.disjoint_range ⟨q, he⟩ ⟨_, rfl⟩
    · rintro ⟨q, hq, he⟩
      obtain rfl := S.injective_outCollar he
      simp [h] at hq

/-- The core is closed. -/
theorem isClosed_core : IsClosed (core S) := by
  have ho : IsOpen {q : EuclideanHalfSpace 1 × M.carrier | halfLineCoord q.1 < 1} :=
    isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const
  have ho' : IsOpen {q : EuclideanHalfSpace 1 × N.carrier | halfLineCoord q.1 < 1} :=
    isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const
  exact ((S.isLocalDiffeomorph_inCollar.isOpenMap _ ho).union
    (S.isLocalDiffeomorph_outCollar.isOpenMap _ ho')).isClosed_compl

/-- Every point is a point of a collar below the height one or a point of the core. -/
theorem exists_colIn_or (p : S.carrier) :
    (∃ (t : Icc (0 : ℝ) 1) (x : M.carrier), (t : ℝ) < 1 ∧ p = colIn S (t, x)) ∨
      (∃ (t : Icc (0 : ℝ) 1) (y : N.carrier), (t : ℝ) < 1 ∧ p = colOut S (t, y)) ∨
      p ∈ core S := by
  by_cases hi : p ∈ S.inCollar '' {q | halfLineCoord q.1 < 1}
  · obtain ⟨⟨t, x⟩, ht, rfl⟩ := hi
    exact .inl ⟨⟨halfLineCoord t, Manifold.halfLineCoord_nonneg t, le_of_lt ht⟩, x, ht,
      by simp [colIn]⟩
  by_cases ho : p ∈ S.outCollar '' {q | halfLineCoord q.1 < 1}
  · obtain ⟨⟨t, y⟩, ht, rfl⟩ := ho
    exact .inr (.inl ⟨⟨halfLineCoord t, Manifold.halfLineCoord_nonneg t, le_of_lt ht⟩, y, ht,
      by simp [colOut]⟩)
  exact .inr (.inr fun h => h.elim hi ho)

/-- A map of the square to itself which is a band on the edge `τ = 1` and reaches the height one
only there. -/
structure BandMap where
  /-- The map, with arguments `(σ, τ)` and values `(s, t)`. -/
  toFun : ℝ × ℝ → ℝ × ℝ
  continuous_toFun : Continuous toFun
  mapsTo : MapsTo toFun unitSquare unitSquare
  /-- The band. -/
  band : ℝ → ℝ
  map_top : ∀ σ ∈ Icc (0 : ℝ) 1, toFun (σ, 1) = (band σ, 1)
  snd_eq_one : ∀ p ∈ unitSquare, (toFun p).2 = 1 → p.2 = 1

namespace BandMap

variable (b : BandMap)

attribute [local fun_prop] BandMap.continuous_toFun

/-- The band lies in the segment. -/
theorem band_mem (σ : Icc (0 : ℝ) 1) : b.band σ ∈ Icc (0 : ℝ) 1 := by
  have := (b.mapsTo (show ((σ : ℝ), (1 : ℝ)) ∈ unitSquare from ⟨σ.2, zero_le_one, le_rfl⟩)).1
  rwa [b.map_top σ σ.2] at this

/-- The map on the square of subtypes. -/
def square (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 :=
  (⟨_, (b.mapsTo (show ((p.1 : ℝ), (p.2 : ℝ)) ∈ unitSquare from ⟨p.1.2, p.2.2⟩)).1⟩,
    ⟨_, (b.mapsTo (show ((p.1 : ℝ), (p.2 : ℝ)) ∈ unitSquare from ⟨p.1.2, p.2.2⟩)).2⟩)

/-- The band as a map of the segment. -/
def bandIcc (σ : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 := ⟨b.band σ, b.band_mem σ⟩

/-- The map of the square of a band is continuous. -/
@[fun_prop]
theorem continuous_square : Continuous b.square := by
  have h := b.continuous_toFun.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp
      (continuous_snd : Continuous (Prod.snd : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → _))))
  exact (h.fst.subtype_mk _).prodMk (h.snd.subtype_mk _)

/-- The band map into the unit interval is continuous. -/
@[fun_prop]
theorem continuous_bandIcc : Continuous b.bandIcc := by
  have h : Continuous fun σ : Icc (0 : ℝ) 1 => (b.toFun ((σ : ℝ), 1)).1 :=
    (b.continuous_toFun.comp (continuous_subtype_val.prodMk continuous_const)).fst
  refine Continuous.subtype_mk (h.congr fun σ => ?_) _
  rw [b.map_top σ σ.2]

/-- The map on the edge `τ = 1` of the square of subtypes. -/
theorem square_of_eq_one {p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1} (hp : (p.2 : ℝ) = 1) :
    b.square p = (b.bandIcc p.1, ⟨1, right_mem_Icc.2 zero_le_one⟩) := by
  have h : b.toFun ((p.1 : ℝ), (p.2 : ℝ)) = (b.band p.1, 1) := by rw [hp, b.map_top _ p.1.2]
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

/-- The map stays below the height one below it. -/
theorem square_snd_lt {p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1} (hp : (p.2 : ℝ) < 1) :
    ((b.square p).2 : ℝ) < 1 :=
  lt_of_le_of_ne (b.square p).2.2.2 fun h =>
    hp.ne (b.snd_eq_one ((p.1 : ℝ), (p.2 : ℝ)) ⟨p.1.2, p.2.2⟩ h)

/-- The mirror image: the segment of the parameters and that of the values are both reversed. -/
def mirror : BandMap where
  toFun p := (1 - (b.toFun (1 - p.1, p.2)).1, (b.toFun (1 - p.1, p.2)).2)
  continuous_toFun := by
    have := b.continuous_toFun
    fun_prop
  mapsTo p hp := by
    have h := b.mapsTo (show (1 - p.1, p.2) ∈ unitSquare from
      ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩)
    exact ⟨⟨by linarith [h.1.2], by linarith [h.1.1]⟩, h.2⟩
  band σ := 1 - b.band (1 - σ)
  map_top σ hσ := by simp [b.map_top (1 - σ) ⟨by linarith [hσ.2], by linarith [hσ.1]⟩]
  snd_eq_one p hp h :=
    b.snd_eq_one (1 - p.1, p.2) ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩ h

end BandMap

attribute [local fun_prop] BandMap.continuous_toFun in
/-- Two band maps with one band give a continuous map of `[0, 1] × S`: the first on the incoming
collar, the second on the outgoing collar, the band over the core. -/
theorem exists_collarLift (b b' : BandMap) (h : ∀ σ, b.bandIcc σ = b'.bandIcc σ) :
    ∃ F : Icc (0 : ℝ) 1 × S.carrier → Icc (0 : ℝ) 1 × S.carrier, Continuous F ∧
      (∀ σ t x, F (σ, colIn S (t, x)) = ((b.square (σ, t)).1, colIn S ((b.square (σ, t)).2, x))) ∧
      (∀ σ t y, F (σ, colOut S (t, y)) =
        ((b'.square (σ, t)).1, colOut S ((b'.square (σ, t)).2, y))) ∧
      ∀ σ, ∀ p ∈ core S, F (σ, p) = (b.bandIcc σ, p) := by
  have : CompactSpace (core S) := isCompact_iff_compactSpace.1 (isClosed_core S).isCompact
  let P : (Icc (0 : ℝ) 1 × M.carrier) ⊕ ((Icc (0 : ℝ) 1 × N.carrier) ⊕ core S) → S.carrier :=
    Sum.elim (colIn S) (Sum.elim (colOut S) Subtype.val)
  have hPc : Continuous P :=
    (continuous_colIn S).sumElim ((continuous_colOut S).sumElim continuous_subtype_val)
  have hPs : Surjective P := fun p => by
    rcases exists_colIn_or S p with ⟨t, x, -, rfl⟩ | ⟨t, y, -, rfl⟩ | hp
    · exact ⟨.inl (t, x), rfl⟩
    · exact ⟨.inr (.inl (t, y)), rfl⟩
    · exact ⟨.inr (.inr ⟨p, hp⟩), rfl⟩
  let H : Icc (0 : ℝ) 1 × ((Icc (0 : ℝ) 1 × M.carrier) ⊕
      ((Icc (0 : ℝ) 1 × N.carrier) ⊕ core S)) → Icc (0 : ℝ) 1 × S.carrier := fun q =>
    Sum.elim (fun c => ((b.square (q.1, c.1)).1, colIn S ((b.square (q.1, c.1)).2, c.2)))
      (Sum.elim (fun c => ((b'.square (q.1, c.1)).1, colOut S ((b'.square (q.1, c.1)).2, c.2)))
        fun c => (b.bandIcc q.1, c.1)) q.2
  have hH : Continuous H := by
    have e : H = Sum.elim
        (fun c : Icc (0 : ℝ) 1 × (Icc (0 : ℝ) 1 × M.carrier) =>
          ((b.square (c.1, c.2.1)).1, colIn S ((b.square (c.1, c.2.1)).2, c.2.2)))
        (Sum.elim (fun c : Icc (0 : ℝ) 1 × (Icc (0 : ℝ) 1 × N.carrier) =>
          ((b'.square (c.1, c.2.1)).1, colOut S ((b'.square (c.1, c.2.1)).2, c.2.2)))
          (fun c : Icc (0 : ℝ) 1 × core S => (b.bandIcc c.1, (c.2 : S.carrier))) ∘
            (Homeomorph.prodSumDistrib)) ∘ Homeomorph.prodSumDistrib := by
      funext q
      rcases q with ⟨σ, c | c | c⟩ <;> rfl
    rw [e]
    exact (Continuous.sumElim (by fun_prop) ((Continuous.sumElim (by fun_prop)
      (by fun_prop)).comp (Homeomorph.continuous _))).comp (Homeomorph.continuous _)
  have hfac : FactorsThrough H (Prod.map id P) := by
    rintro ⟨σ, c⟩ ⟨σ', c'⟩ he
    obtain ⟨rfl, hP⟩ : σ = σ' ∧ P c = P c' := Prod.ext_iff.1 he
    have hci : ∀ (d : Icc (0 : ℝ) 1 × M.carrier) (e : core S), colIn S d = e →
        H (σ, .inl d) = H (σ, .inr (.inr e)) := fun d e hde => by
      have h1 : (d.1 : ℝ) = 1 := (colIn_mem_core_iff S d).1 (hde ▸ e.2)
      simp only [H, Sum.elim_inl, Sum.elim_inr, b.square_of_eq_one (p := (σ, d.1)) h1]
      rw [show (⟨1, right_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1) = d.1 from Subtype.ext h1.symm,
        hde]
    have hco : ∀ (d : Icc (0 : ℝ) 1 × N.carrier) (e : core S), colOut S d = e →
        H (σ, .inr (.inl d)) = H (σ, .inr (.inr e)) := fun d e hde => by
      have h1 : (d.1 : ℝ) = 1 := (colOut_mem_core_iff S d).1 (hde ▸ e.2)
      simp only [H, Sum.elim_inl, Sum.elim_inr, b'.square_of_eq_one (p := (σ, d.1)) h1]
      rw [show (⟨1, right_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1) = d.1 from Subtype.ext h1.symm,
        hde, h]
    rcases c with c | c | c <;> rcases c' with c' | c' | c' <;>
      simp only [P, Sum.elim_inl, Sum.elim_inr] at hP
    · rw [injective_colIn S hP]
    · exact (colIn_ne_colOut S c c' hP).elim
    · exact hci c c' hP
    · exact (colIn_ne_colOut S c' c hP.symm).elim
    · rw [injective_colOut S hP]
    · exact hco c c' hP
    · exact (hci c' c hP.symm).symm
    · exact (hco c' c hP.symm).symm
    · rw [Subtype.ext hP]
  have hq : Topology.IsQuotientMap (Prod.map id P :
      Icc (0 : ℝ) 1 × ((Icc (0 : ℝ) 1 × M.carrier) ⊕ ((Icc (0 : ℝ) 1 × N.carrier) ⊕ core S)) → _) :=
    (continuous_id.prodMap hPc).isClosedMap.isQuotientMap (continuous_id.prodMap hPc)
      (surjective_id.prodMap hPs)
  have hf : ∀ c, extend (Prod.map id P) H id (Prod.map id P c) = H c := hfac.extend_apply id
  refine ⟨extend (Prod.map id P) H id, hq.continuous_iff.2 ?_, fun σ t x => hf (σ, .inl (t, x)),
    fun σ t y => hf (σ, .inr (.inl (t, y))), fun σ p hp => hf (σ, .inr (.inr ⟨p, hp⟩))⟩
  exact hH.congr fun c => (hf c).symm

/-- The map of `[0, 1] × S` made of two band maps with one band. -/
def collarLift (b b' : BandMap) (h : ∀ σ, b.bandIcc σ = b'.bandIcc σ) :
    Icc (0 : ℝ) 1 × S.carrier → Icc (0 : ℝ) 1 × S.carrier :=
  Classical.choose (exists_collarLift S b b' h)

section Values

variable {S} {b b' : BandMap} {h : ∀ σ, b.bandIcc σ = b'.bandIcc σ}

/-- The lift of a band to the collars is continuous. -/
@[fun_prop]
theorem continuous_collarLift : Continuous (collarLift S b b' h) :=
  (Classical.choose_spec (exists_collarLift S b b' h)).1

/-- The values on the incoming collar. -/
theorem collarLift_colIn (σ t : Icc (0 : ℝ) 1) (x : M.carrier) :
    collarLift S b b' h (σ, colIn S (t, x)) =
      ((b.square (σ, t)).1, colIn S ((b.square (σ, t)).2, x)) :=
  (Classical.choose_spec (exists_collarLift S b b' h)).2.1 σ t x

/-- The values on the outgoing collar. -/
theorem collarLift_colOut (σ t : Icc (0 : ℝ) 1) (y : N.carrier) :
    collarLift S b b' h (σ, colOut S (t, y)) =
      ((b'.square (σ, t)).1, colOut S ((b'.square (σ, t)).2, y)) :=
  (Classical.choose_spec (exists_collarLift S b b' h)).2.2.1 σ t y

/-- The values on the core. -/
theorem collarLift_core (σ : Icc (0 : ℝ) 1) {p : S.carrier} (hp : p ∈ core S) :
    collarLift S b b' h (σ, p) = (b.bandIcc σ, p) :=
  (Classical.choose_spec (exists_collarLift S b b' h)).2.2.2 σ p hp

variable {c c' : BandMap} {h' : ∀ σ, c.bandIcc σ = c'.bandIcc σ}

/-- Two values of the maps agree only at one point of the core, or on one line of one collar where
the planar maps agree. -/
theorem collarLift_eq_iff (a a' : Icc (0 : ℝ) 1 × S.carrier) :
    collarLift S b b' h a = collarLift S c c' h' a' ↔
      (a.2 ∈ core S ∧ a'.2 = a.2 ∧ b.bandIcc a.1 = c.bandIcc a'.1) ∨
      (∃ t t' x, a.2 = colIn S (t, x) ∧ a'.2 = colIn S (t', x) ∧
        b.square (a.1, t) = c.square (a'.1, t')) ∨
      ∃ t t' y, a.2 = colOut S (t, y) ∧ a'.2 = colOut S (t', y) ∧
        b'.square (a.1, t) = c'.square (a'.1, t') := by
  obtain ⟨σ, p⟩ := a
  obtain ⟨σ', p'⟩ := a'
  constructor
  · intro he
    rcases exists_colIn_or S p with ⟨t, x, ht, rfl⟩ | ⟨t, y, ht, rfl⟩ | hp <;>
      rcases exists_colIn_or S p' with ⟨t', x', ht', rfl⟩ | ⟨t', y', ht', rfl⟩ | hp' <;>
      simp (disch := assumption) only [collarLift_colIn, collarLift_colOut, collarLift_core,
        Prod.mk.injEq] at he
    · obtain ⟨h2, rfl⟩ := Prod.ext_iff.1 (injective_colIn S he.2)
      exact .inr (.inl ⟨t, t', x, rfl, rfl, Prod.ext he.1 h2⟩)
    · exact (colIn_ne_colOut S _ _ he.2).elim
    · exact ((b.square_snd_lt (p := (σ, t)) ht).ne
        ((colIn_mem_core_iff S _).1 (he.2 ▸ hp'))).elim
    · exact (colIn_ne_colOut S _ _ he.2.symm).elim
    · obtain ⟨h2, rfl⟩ := Prod.ext_iff.1 (injective_colOut S he.2)
      exact .inr (.inr ⟨t, t', y, rfl, rfl, Prod.ext he.1 h2⟩)
    · exact ((b'.square_snd_lt (p := (σ, t)) ht).ne
        ((colOut_mem_core_iff S _).1 (he.2 ▸ hp'))).elim
    · exact ((c.square_snd_lt (p := (σ', t')) ht').ne
        ((colIn_mem_core_iff S _).1 (he.2.symm ▸ hp))).elim
    · exact ((c'.square_snd_lt (p := (σ', t')) ht').ne
        ((colOut_mem_core_iff S _).1 (he.2.symm ▸ hp))).elim
    · exact .inl ⟨hp, he.2.symm, he.1⟩
  · rintro (⟨hp, rfl, hσ⟩ | ⟨t, t', x, rfl, rfl, he⟩ | ⟨t, t', y, rfl, rfl, he⟩)
    · rw [collarLift_core σ hp, collarLift_core σ' hp, hσ]
    · rw [collarLift_colIn, collarLift_colIn, he]
    · rw [collarLift_colOut, collarLift_colOut, he]

end Values

end BordismPresentation.Fold
