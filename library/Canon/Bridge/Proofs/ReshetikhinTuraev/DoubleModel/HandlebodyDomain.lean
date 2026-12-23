/-
The rounded handlebody as a collared domain of space, as a filling of its surface, and its double.
-/
import Canon.Bridge.Proofs.Surface.ClosedModelOrientation
import Canon.Other.Proofs.Lemmas.Manifold.DomainComplement
import Canon.Other.Proofs.Lemmas.Manifold.ProductFactorOrientation
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Twist
import Canon.Other.Proofs.TQFT.BordismReversal
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# The standard filling of the surface of genus `g`

The points where the rounded profile of the disc with `g` holes is at least half the depth of the
standard collar form a compact collared domain of space.  With the orientation reversed it fills
the surface of genus `g`, and that filling glued to its mirror image is the double.

## Main definitions

* `Canon.DoubleModel.handlebody`, `Canon.DoubleModel.boundarySurface`,
  `Canon.DoubleModel.standardFilling`, `Canon.DoubleModel.standardDouble`.
-/

noncomputable section

open Set Function Filter Topology Module
open scoped Manifold ContDiff

namespace Canon.DoubleModel

open Canon.Manifold HandlebodyProfile RegularFunction StandardCollar

variable (g : ℕ)

/-- The level of the collar at a number. -/
def collarLevel (s : ℝ) : ℝ := StandardCollar.level g * Real.sigmoid s

/-- Collar levels lie strictly between `0` and the level of the standard collar. -/
theorem collarLevel_mem (s : ℝ) : collarLevel g s ∈ Ioo 0 (StandardCollar.level g) := by
  have h := (level_spec g).1
  exact ⟨mul_pos h (Real.sigmoid_pos s), mul_lt_of_lt_one_right h (Real.sigmoid_lt_one s)⟩

/-- The middle of the collar is at half its level. -/
theorem collarLevel_zero : collarLevel g 0 = StandardCollar.level g / 2 := by
  rw [collarLevel, Real.sigmoid_zero]; ring

/-- The collar level increases strictly. -/
theorem strictMono_collarLevel : StrictMono (collarLevel g) := fun _ _ h =>
  mul_lt_mul_of_pos_left (Real.sigmoid_strictMono h) (level_spec g).1

/-- The collar level is smooth. -/
theorem contDiff_collarLevel : ContDiff ℝ ∞ (collarLevel g) :=
  contDiff_const.mul (contDiff_sigmoid.of_le le_top)

/-- The collar level has positive derivative. -/
theorem deriv_collarLevel_pos (s : ℝ) : 0 < deriv (collarLevel g) s := by
  rw [show deriv (collarLevel g) s = StandardCollar.level g *
      (Real.sigmoid s * (1 - Real.sigmoid s)) from
    ((Real.hasDerivAt_sigmoid s).const_mul _).deriv]
  exact mul_pos (level_spec g).1
    (mul_pos (Real.sigmoid_pos s) (sub_pos.2 (Real.sigmoid_lt_one s)))

/-- The foot and value of a point of the collar. -/
def levelMap (p : Surface g × ℝ) : Surface g × ℝ := (p.1, collarLevel g p.2)

/-- The collar of the handlebody in space. -/
def spaceCollar (p : Surface g × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  normalMap g (sink g (levelMap g p))

/-- Along the collar in space the rounded profile is the collar level. -/
theorem rounded_spaceCollar (p : Surface g × ℝ) :
    rounded g (spaceCollar g p) = collarLevel g p.2 :=
  congrArg Prod.snd (sink_spec g (p := levelMap g p) (collarLevel_mem g p.2)).2

/-- The collar in space is injective. -/
theorem injective_spaceCollar : Injective (spaceCollar g) := fun a b h => by
  obtain ⟨ha, ea⟩ := sink_spec g (p := levelMap g a) (collarLevel_mem g a.2)
  obtain ⟨hb, eb⟩ := sink_spec g (p := levelMap g b) (collarLevel_mem g b.2)
  have e : levelMap g a = levelMap g b := by rw [← ea, ← eb, (width_spec g).2.1 ha hb h]
  exact Prod.ext (congrArg Prod.fst e :)
    ((strictMono_collarLevel g).injective (congrArg Prod.snd e :))

variable {g} in
/-- A point whose value is below the depth of the collar is on a normal line of its band. -/
theorem exists_normalMap_eq {q : EuclideanSpace ℝ (Fin 3)} (h0 : 0 ≤ rounded g q)
    (h : rounded g q < StandardCollar.level g) : ∃ y ∈ band g, normalMap g y = q := by
  by_contra! hq
  refine h.not_ge ((level_spec g).2 q h0 ?_)
  rintro ⟨y, hy, e⟩
  exact hq y ⟨hy.1, hy.2.1, hy.2.2.trans (by linarith [(width_spec g).1])⟩ e

variable {g} in
/-- Down to the surface there is a point of the band with a given foot and value. -/
theorem sink_spec_of_mem_Ico {p : Surface g × ℝ} (hp : p.2 ∈ Ico 0 (StandardCollar.level g)) :
    sink g p ∈ band g ∧ climb g (sink g p) = p := by
  rcases eq_or_ne p.2 0 with h | h
  · have hw := (width_spec g).1
    have hz : ∃ y ∈ band g, climb g y = p := ⟨(p.1, 0), ⟨mem_univ _, by linarith, by linarith⟩,
      Prod.ext rfl ((rounded_normalMap_zero g p.1).trans h.symm)⟩
    exact ⟨invFunOn_mem hz, invFunOn_eq hz⟩
  · exact sink_spec g ⟨hp.1.lt_of_ne h.symm, hp.2⟩

variable {g} in
/-- Down to the surface that point depends smoothly on its foot and value. -/
theorem contMDiffAt_sink_of_mem_Ico {p : Surface g × ℝ}
    (hp : p.2 ∈ Ico 0 (StandardCollar.level g)) :
    ContMDiffAt ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞ (sink g) p := by
  obtain ⟨hm, he⟩ := sink_spec_of_mem_Ico hp
  exact he ▸ (map_nhds_and_contMDiffAt_invFunOn (isOpen_band g) (contMDiff_climb g).contMDiffOn
    (injOn_climb g) hm (bijective_mfderiv_climb g hm)).2

/-- A point with a value below the depth is in the collar. -/
theorem exists_spaceCollar_eq {q : EuclideanSpace ℝ (Fin 3)} (h0 : 0 < rounded g q)
    (h : rounded g q < StandardCollar.level g) : ∃ p, spaceCollar g p = q := by
  obtain ⟨y, hy, rfl⟩ := exists_normalMap_eq h0.le h
  have hL := (level_spec g).1
  obtain ⟨s, hs⟩ : ∃ s, Real.sigmoid s = rounded g (normalMap g y) / StandardCollar.level g :=
    (Set.ext_iff.1 Real.range_sigmoid _).2 ⟨div_pos h0 hL, by rwa [div_lt_one hL]⟩
  refine ⟨(y.1, s), ?_⟩
  show normalMap g (invFunOn (climb g) (band g) _) = _
  rw [show levelMap g (y.1, s) = climb g y from Prod.ext rfl (by
    show StandardCollar.level g * Real.sigmoid s = rounded g (normalMap g y)
    rw [hs]; field_simp), (injOn_climb g).leftInvOn_invFunOn hy]

/-- The passage to levels is smooth. -/
theorem contMDiff_levelMap :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞ (levelMap g) :=
  contMDiff_fst.prodMk ((contDiff_collarLevel g).contMDiff.comp contMDiff_snd)

/-- The collar in space is a local diffeomorphism. -/
theorem isLocalDiffeomorph_spaceCollar :
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ (spaceCollar g) := by
  intro p
  have hl : IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞ (levelMap g) p := by
    refine ((Diffeomorph.refl (𝓡 2) (Surface g) ∞).isLocalDiffeomorph p.1).prodMap
      (g := collarLevel g) ?_
    refine isLocalDiffeomorphAt_of_injOn isOpen_univ (contDiff_collarLevel g).contMDiff.contMDiffOn
      (strictMono_collarLevel g).injective.injOn (fun y _ => ?_) (mem_univ _)
    have e : ∀ t : ℝ, fderiv ℝ (collarLevel g) y t = t * deriv (collarLevel g) y := fun t => by
      rw [fderiv_eq_smul_deriv, smul_eq_mul]
    rw [mfderiv_eq_fderiv]
    show Function.Bijective (fun t : ℝ => (fderiv ℝ (collarLevel g) y t : ℝ))
    refine ⟨fun a b h => mul_right_cancel₀ (deriv_collarLevel_pos g y).ne'
      ((e a).symm.trans (h.trans (e b))), fun b => ⟨b / deriv (collarLevel g) y, ?_⟩⟩
    exact (e _).trans (div_mul_cancel₀ b (deriv_collarLevel_pos g y).ne')
  obtain ⟨hb, he⟩ := sink_spec g (p := levelMap g p) (collarLevel_mem g p.2)
  have hs : IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞ (sink g) (levelMap g p) :=
    ⟨{ toFun := sink g
       invFun := climb g
       source := univ ×ˢ Ioo 0 (StandardCollar.level g)
       target := band g ∩ climb g ⁻¹' (univ ×ˢ Ioo 0 (StandardCollar.level g))
       map_source' := fun q hq => ⟨(sink_spec g hq.2).1, by
         rw [mem_preimage, (sink_spec g hq.2).2]; exact hq⟩
       map_target' := fun _ hq => hq.2
       left_inv' := fun q hq => (sink_spec g hq.2).2
       right_inv' := fun q hq => (injOn_climb g).leftInvOn_invFunOn hq.1
       open_source := isOpen_univ.prod isOpen_Ioo
       open_target := (isOpen_band g).inter
         ((isOpen_univ.prod isOpen_Ioo).preimage (contMDiff_climb g).continuous)
       contMDiffOn_toFun := fun q hq => (contMDiffAt_sink g hq.2).contMDiffWithinAt
       contMDiffOn_invFun := (contMDiff_climb g).contMDiffOn },
      ⟨mem_univ _, collarLevel_mem g p.2⟩, fun _ _ => rfl⟩
  exact (hl.comp _ _ hs).comp _ _ (isLocalDiffeomorphAt_of_injOn (isOpen_band g)
    (contMDiff_normalMap g).contMDiffOn (width_spec g).2.1 (width_spec g).2.2.1 hb)

/-- The rounded handlebody cut at half the depth of the collar. -/
def handlebody : CollaredDomain 2 (Surface g) where
  carrier := {q | StandardCollar.level g / 2 ≤ rounded g q}
  collarMap := spaceCollar g
  isCompact_carrier := Metric.isCompact_of_isClosed_isBounded
    (isClosed_le continuous_const (contDiff_rounded g).continuous)
    ((isBounded_rounded_nonneg g).subset fun q hq =>
      le_trans (half_pos (level_spec g).1).le hq)
  injective_collarMap := injective_spaceCollar g
  isLocalDiffeomorph_collarMap := isLocalDiffeomorph_spaceCollar g
  mem_carrier_iff p := by
    show _ ≤ rounded g _ ↔ _
    rw [rounded_spaceCollar, ← collarLevel_zero]
    exact (strictMono_collarLevel g).le_iff_le
  isOpen_diff := by
    have e : {q | StandardCollar.level g / 2 ≤ rounded g q} \
        spaceCollar g '' {p | p.2 = 0} = {q | StandardCollar.level g / 2 < rounded g q} := by
      ext q
      show (StandardCollar.level g / 2 ≤ rounded g q ∧ q ∉ spaceCollar g '' {p | p.2 = 0}) ↔
        StandardCollar.level g / 2 < rounded g q
      refine ⟨fun ⟨h, hn⟩ => lt_of_le_of_ne h fun e =>
          hn ?_, fun (h : StandardCollar.level g / 2 < rounded g q) => ⟨h.le, ?_⟩⟩
      · have hL := (level_spec g).1
        obtain ⟨p, rfl⟩ := exists_spaceCollar_eq g (q := q) (by linarith) (by linarith)
        rw [rounded_spaceCollar, ← collarLevel_zero] at e
        exact ⟨p, ((strictMono_collarLevel g).injective e).symm, rfl⟩
      · rintro ⟨⟨x, s⟩, (rfl : s = 0), rfl⟩
        exact h.ne' (by rw [rounded_spaceCollar, collarLevel_zero])
    rw [e]
    exact isOpen_lt continuous_const (contDiff_rounded g).continuous

/-- The surface has an orientation whose product with the line is pulled back from space by the
collar. -/
theorem exists_boundaryOrientation :
    ∃ o : ManifoldOrientation (𝓡 2) (Surface g), o.prod ManifoldOrientation.real =
      (standardOrientation 3).comap (spaceCollar g)
        ((isLocalDiffeomorph_spaceCollar g).contMDiff.of_le (by simp))
        (fun p => bijective_differential (isLocalDiffeomorph_spaceCollar g p) (by simp)) :=
  ManifoldOrientation.exists_prod_eq ManifoldOrientation.real (0 : ℝ)
    (fun s t u => by rw [tangentCoordChange, tangentBundleCore_coordChange_model_space])
    (fun _ => rfl) _

/-- The surface of genus `g` oriented as the boundary of the handlebody in space. -/
@[reducible] def boundarySurface : ClosedOrientedManifold 2 where
  carrier := Surface g
  orientation := (exists_boundaryOrientation g).choose

instance : ConnectedSpace (boundarySurface g).carrier :=
  inferInstanceAs (ConnectedSpace (Surface g))

/-- The handlebody over the carrier of the surface. -/
abbrev handlebodyDomain : CollaredDomain 2 (boundarySurface g).carrier := handlebody g

/-- The collar of the handlebody preserves orientation. -/
theorem isOrientationPreserving_spaceCollar :
    IsOrientationPreserving ((boundarySurface g).orientation.prod ManifoldOrientation.real)
      (standardOrientation 3) (handlebodyDomain g).collarMap := by
  show IsOrientationPreserving ((exists_boundaryOrientation g).choose.prod
    ManifoldOrientation.real) _ (spaceCollar g)
  rw [(exists_boundaryOrientation g).choose_spec]
  exact ManifoldOrientation.isOrientationPreserving_comap _ _ _ _

/-- The standard filling: the handlebody with its orientation reversed. -/
def standardFilling : Bordism (ClosedOrientedManifold.empty 2) (boundarySurface g) :=
  ((handlebodyDomain g).cofilling (isOrientationPreserving_spaceCollar g)).reverse

/-- The standard double. -/
def standardDouble : Bordism (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2) :=
  (standardFilling g).comp (standardFilling g).reverse

end Canon.DoubleModel

end
