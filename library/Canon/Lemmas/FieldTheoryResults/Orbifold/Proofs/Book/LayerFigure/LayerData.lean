/-
Weights of the collar of a region with the exponents of the layers on their tetrahedra.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.LayerCells
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.LayerChart
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.LayerExponents
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.JoinBookWeights

/-!
# The weights of the collar with the exponents of the layers

The exponents of the layers stay below what a band supplies, and reach it except at middles of
edges of the part under the roofs.  So exponents there supply the rest: the collar of a region has
weights with the shares of a band that are the exponents of the layers on their tetrahedra, and the
coupons of these tetrahedra are those of the crossings of a layer.

## Main definitions

* `FieldTheoryResults.Orbifold.layerTetrahedron`: the tetrahedron of a layer over a triangle on a sheet.

## Main results

* `FieldTheoryResults.Orbifold.exists_layerWeights`: the weights on the straight collar.
* `FieldTheoryResults.Orbifold.RegionCollar.exists_layerWeights`: the weights on a collar.
* `FieldTheoryResults.Orbifold.coupon_layerTetrahedron`: the coupons of the layers.
-/

open Set Function DefectTQFT
open DefectTQFT.TetraSystem (edgeMiddle edgeMiddle_apply map_edgeMiddle)
open CategoryTheory MonoidalCategory
open scoped Manifold
open Canon.StandardSurface (lift plane)
open Canon.RegularFunction (incl)
open Relation (EqvGen)

noncomputable section

universe w v u

namespace FieldTheoryResults.Orbifold

/-- The middle of the edge of a triangle opposite `l`. -/
def sideMiddle (l : Fin 3) : stdSimplex ℝ (Fin 3) :=
  edgeMiddle (l.succAbove 0) (l.succAbove 1)

/-- The coordinates of the middle of an edge of a triangle. -/
theorem sideMiddle_apply (l k : Fin 3) : sideMiddle l k = if k = l then 0 else 1 / 2 := by
  rw [sideMiddle, edgeMiddle_apply (Fin.succAbove_right_injective.ne (by decide))]
  fin_cases l <;> fin_cases k <;> simp [Fin.succAbove]

namespace SurfacePattern

variable {S : BordismB.ClosedOrientedManifold 2} (P : SurfacePattern S)

/-- **The middle of an edge is on this edge and the glued one alone.** -/
theorem eq_or_mate_of_middle {a a' : Fin P.card × Fin 3}
    (h : P.tri a.1 (sideMiddle a.2) = P.tri a'.1 (sideMiddle a'.2)) : a' = a ∨ a' = P.mate a := by
  let good : Fin P.card × stdSimplex ℝ (Fin 3) → Prop := fun z =>
    ∃ e, (e = a ∨ e = P.mate a) ∧ z = (e.1, sideMiddle e.2)
  have hstep : ∀ {z z'}, P.Step z z' → good z → good z' := by
    rintro z z' ⟨k, q, hq, rfl⟩ ⟨e, he, rfl⟩
    have h0 : sideMiddle e.2 k = 0 := by
      rw [show sideMiddle e.2 = _ from hq]
      exact coord_face_self k q
    obtain rfl : k = e.2 := by
      rw [sideMiddle_apply] at h0
      by_contra hne
      simp [hne] at h0
    have hm : sideMiddle e.2 = stdSimplex.map e.2.succAbove (edgeMiddle 0 1) :=
      (map_edgeMiddle _ _ _).symm
    have hq' : q = edgeMiddle 0 1 := stdSimplex.ext <| funext fun i => by
      have := congrArg (fun y : stdSimplex ℝ (Fin 3) => y (e.2.succAbove i))
        ((show sideMiddle e.2 = _ from hq).symm.trans hm)
      simpa [map_coord, Fin.succAbove_right_injective.eq_iff] using this
    refine ⟨P.mate e, ?_, Prod.ext rfl ?_⟩
    · rcases he with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (P.mate_mate a)
    · show stdSimplex.map _ q = _
      rw [hq', map_edgeMiddle]
      rfl
  have hiff : ∀ {z z'}, EqvGen P.Step z z' → (good z ↔ good z') := by
    intro z z' hz
    induction hz with
    | rel _ _ hs => exact ⟨hstep hs, hstep (P.step_symm hs)⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ i₁ i₂ => exact i₁.trans i₂
  obtain ⟨e, he, hz⟩ := (hiff (P.eqvGen_step (x := (a.1, sideMiddle a.2))
    (x' := (a'.1, sideMiddle a'.2)) h)).1 ⟨a, Or.inl rfl, rfl⟩
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hz
  have hl : a'.2 = e.2 := by
    have h0 : sideMiddle a'.2 e.2 = 0 := by
      rw [show sideMiddle a'.2 = _ from h₂, sideMiddle_apply, if_pos rfl]
    rw [sideMiddle_apply] at h0
    by_contra hne
    simp [Ne.symm hne] at h0
  rw [show a' = e from Prod.ext h₁ hl]
  exact he

end SurfacePattern

/-! ### Exponents on some of the tetrahedra -/

/-- **Exponents on chosen tetrahedra with given sums on the classes of their edges.** -/
theorem exists_centreShare_eq_on {W : Type} [TopologicalSpace W] {B : Set W}
    (T : TetraSystem W B) (p : Fin T.card → Prop) (f : W → ℕ) :
    ∃ w : Fin T.card → Fin 4 → Fin 4 → ℕ, (∀ t, ¬ p t → w t = 0) ∧ ∀ x,
      ((∃ t a b, p t ∧ a < b ∧ T.edgeCentre t a b = x) → centreShare T w x = f x) ∧
      ((¬ ∃ t a b, p t ∧ a < b ∧ T.edgeCentre t a b = x) → centreShare T w x = 0) := by
  classical
  let at' : W → Fin T.card × Fin 4 × Fin 4 → Prop := fun x s =>
    p s.1 ∧ s.2.1 < s.2.2 ∧ T.edgeCentre s.1 s.2.1 s.2.2 = x
  let chosen : Fin T.card × Fin 4 × Fin 4 → Prop := fun s =>
    ∃ x, ∃ h : ∃ s', at' x s', s = h.choose
  refine ⟨fun t a b => if chosen (t, a, b) then f (T.edgeCentre t a b) else 0,
    fun t ht => funext₂ fun a b => if_neg ?_, fun x => ?_⟩
  · rintro ⟨x, h, e⟩
    exact ht (Eq.subst (motive := fun s => p s) (congrArg Prod.fst e).symm h.choose_spec.1)
  have hsum : centreShare T (fun t a b => if chosen (t, a, b) then f (T.edgeCentre t a b) else 0)
      x = ∑ s : Fin T.card × Fin 4 × Fin 4, if at' x s ∧ chosen s then f x else 0 := by
    simp only [centreShare, centreShareAt, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => ?_
    by_cases h : a < b ∧ T.edgeCentre t a b = x
    · rw [if_pos h]
      refine if_congr ⟨fun hc => ⟨⟨?_, h⟩, hc⟩, fun hc => hc.2⟩ (congrArg f h.2) rfl
      obtain ⟨y, hy, e⟩ := hc
      exact Eq.subst (motive := fun s => p s) (congrArg Prod.fst e).symm hy.choose_spec.1
    · rw [if_neg h, if_neg fun hc => h hc.1.2]
  constructor
  · rintro ⟨t, a, b, hp, hab, he⟩
    have hx : ∃ s, at' x s := ⟨(t, a, b), hp, hab, he⟩
    rw [hsum, Fintype.sum_eq_single hx.choose fun s hs => if_neg ?_,
      if_pos ⟨hx.choose_spec, x, hx, rfl⟩]
    rintro ⟨hat, y, hy, rfl⟩
    obtain rfl : y = x := hy.choose_spec.2.2.symm.trans hat.2.2
    exact hs rfl
  · intro hx
    rw [hsum]
    exact Finset.sum_eq_zero fun s _ => if_neg fun h => hx ⟨_, _, _, h.1⟩

/-! ### The layers of the straight collar -/

variable {g : ℕ} {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)} {h₀ : 1 + g ≤ g + 2}
  {K : ℝ × ℝ × ℝ → ℂ} (hδ : IsRegionPattern g δ) (hK : IsRegionChart h₀ δ K)

/-- The corner at a pole of a triangle on that side. -/
def layerCorner (x : RegionIndex g) (c b : Bool) (h : regionAbove x = b) :
    (doublePattern hδ hK).CornersAt (doublePole g δ b) :=
  ⟨(doubleIndex g (x, c), poleIdx b), by subst h; exact doublePattern_vertex_pole hδ hK x c⟩

/-- **The tetrahedron of a layer over a triangle on a sheet.** -/
def layerTetrahedron (x : RegionIndex g) (c : Bool) : Fin (doubleCollar hδ hK).card :=
  if h : regionAbove x = true then
    (doublePattern hδ hK).layerIndex (doublePole g δ true)
      (T := (doublePattern hδ hK).innerLayer (doublePole g δ false))
      (.inr (layerCorner hδ hK x c true h))
  else
    (doublePattern hδ hK).layerIndex (doublePole g δ true)
      (T := (doublePattern hδ hK).innerLayer (doublePole g δ false))
      (.inl ((doublePattern hδ hK).layerIndex (doublePole g δ false)
        (T := (doublePattern hδ hK).flagCylinder)
        (.inr (layerCorner hδ hK x c false (eq_false_of_ne_true h)))))

/-- The tetrahedron over a triangle above is in the outer layer. -/
theorem layerTetrahedron_above {x : RegionIndex g} (h : regionAbove x = true) (c : Bool) :
    layerTetrahedron hδ hK x c = (doublePattern hδ hK).layerIndex (doublePole g δ true)
      (T := (doublePattern hδ hK).innerLayer (doublePole g δ false))
      (.inr (layerCorner hδ hK x c true h)) :=
  dif_pos h

/-- The tetrahedron over a triangle below is in the inner layer. -/
theorem layerTetrahedron_below {x : RegionIndex g} (h : regionAbove x = false) (c : Bool) :
    layerTetrahedron hδ hK x c = (doublePattern hδ hK).layerIndex (doublePole g δ true)
      (T := (doublePattern hδ hK).innerLayer (doublePole g δ false))
      (.inl ((doublePattern hδ hK).layerIndex (doublePole g δ false)
        (T := (doublePattern hδ hK).flagCylinder)
        (.inr (layerCorner hδ hK x c false h)))) :=
  dif_neg (by rw [h]; decide)

/-- The tetrahedron is straight at the pole of the side. -/
theorem cell_layerTetrahedron (x : RegionIndex g) (c : Bool) (y : stdSimplex ℝ (Fin 4)) :
    (doubleCollar hδ hK).cell (layerTetrahedron hδ hK x c) y =
      (doublePattern hδ hK).layerPoint (!regionAbove x)
        (doubleIndex g (x, c), poleIdx (regionAbove x)) y := by
  by_cases h : regionAbove x = true
  · rw [layerTetrahedron_above hδ hK h c]
    refine ((doublePattern hδ hK).cell_straightCollar_outer _ _ _ y).trans ?_
    simp only [layerCorner, h, Bool.not_true]
  · have h' := eq_false_of_ne_true h
    rw [layerTetrahedron_below hδ hK h' c]
    refine ((doublePattern hδ hK).cell_straightCollar_inner _ _ _ y).trans
      ((doublePattern_shrink_layerPoint hδ hK _ y).trans ?_)
    simp only [layerCorner, h', Bool.not_false]

/-- **Its sign.** -/
theorem positive_layerTetrahedron (x : RegionIndex g) (c : Bool) :
    (doubleCollar hδ hK).positive (layerTetrahedron hδ hK x c) = layerPositive x c := by
  by_cases h : regionAbove x = true
  · rw [layerTetrahedron_above hδ hK h c]
    show (doublePattern hδ hK).layerSign _ false
      ((doublePattern hδ hK).layerIndex _ (.inr _)) = _
    simp only [SurfacePattern.layerSign, Equiv.symm_apply_apply, Sum.elim_inr, layerCorner,
      doublePattern_positive]
    rcases x with ⟨k, b⟩ | ⟨k, b⟩ <;> obtain rfl : b = true := h <;> cases c <;>
      simp [regionClockwise, layerPositive, freshPosition, poleIdx]
  · rw [layerTetrahedron_below hδ hK (eq_false_of_ne_true h) c]
    show (doublePattern hδ hK).layerSign (T := (doublePattern hδ hK).innerLayer _) _ false
      ((doublePattern hδ hK).layerIndex _ (.inl _)) = _
    rw [SurfacePattern.layerSign, Equiv.symm_apply_apply]
    show (doublePattern hδ hK).layerSign (T := (doublePattern hδ hK).flagCylinder) _ true
      ((doublePattern hδ hK).layerIndex _ (.inr _)) = _
    simp only [SurfacePattern.layerSign, Equiv.symm_apply_apply, Sum.elim_inr, layerCorner,
      doublePattern_positive]
    rcases x with ⟨k, b⟩ | ⟨k, b⟩ <;> obtain rfl : b = false := eq_false_of_ne_true h <;>
      cases c <;> simp [regionClockwise, layerPositive, freshPosition, poleIdx]

/-- Different triangles on sheets have different tetrahedra. -/
theorem injective_layerTetrahedron :
    Function.Injective fun a : RegionIndex g × Bool => layerTetrahedron hδ hK a.1 a.2 := by
  rintro ⟨x, c⟩ ⟨x', c'⟩ e
  refine (doubleIndex g).injective ?_
  dsimp only at e
  have ii := ((doublePattern hδ hK).layerIndex (doublePole g δ true)
    (T := (doublePattern hδ hK).innerLayer (doublePole g δ false))).injective
  cases h : regionAbove x <;> cases h' : regionAbove x'
  · rw [layerTetrahedron_below hδ hK h, layerTetrahedron_below hδ hK h'] at e
    exact congrArg (fun a => a.1.1) (Sum.inr.inj (((doublePattern hδ hK).layerIndex _).injective
      (Sum.inl.inj (ii e))))
  · rw [layerTetrahedron_below hδ hK h, layerTetrahedron_above hδ hK h'] at e
    exact absurd (ii e) Sum.inl_ne_inr
  · rw [layerTetrahedron_above hδ hK h, layerTetrahedron_below hδ hK h'] at e
    exact absurd (ii e) Sum.inr_ne_inl
  · rw [layerTetrahedron_above hδ hK h, layerTetrahedron_above hδ hK h'] at e
    exact congrArg (fun a => a.1.1) (Sum.inr.inj (ii e))

/-- It is no tetrahedron under the roofs. -/
theorem layerTetrahedron_notCore (x : RegionIndex g) (c : Bool) :
    ¬ IsCollarCore hδ hK (layerTetrahedron hδ hK x c) := by
  rintro ⟨b, e⟩
  replace e := e.symm
  cases h : regionAbove x
  · rw [layerTetrahedron_below hδ hK h] at e
    exact absurd (((doublePattern hδ hK).layerIndex _).injective
      (Sum.inl.inj (((doublePattern hδ hK).layerIndex _).injective e))) Sum.inr_ne_inl
  · rw [layerTetrahedron_above hδ hK h] at e
    exact absurd (((doublePattern hδ hK).layerIndex _).injective e) Sum.inr_ne_inl

/-- Every other tetrahedron is one of a layer. -/
theorem exists_layerTetrahedron_eq (t : Fin (doubleCollar hδ hK).card)
    (ht : ¬ IsCollarCore hδ hK t) : ∃ x c, layerTetrahedron hδ hK x c = t := by
  obtain ⟨u, rfl⟩ := ((doublePattern hδ hK).layerIndex (doublePole g δ true)
    (T := (doublePattern hδ hK).innerLayer (doublePole g δ false))).surjective t
  rcases u with t | a
  · obtain ⟨u, rfl⟩ := ((doublePattern hδ hK).layerIndex (doublePole g δ false)
      (T := (doublePattern hδ hK).flagCylinder)).surjective t
    rcases u with b | a
    · exact absurd ⟨b, rfl⟩ ht
    · obtain ⟨x, c, ha, hx⟩ := doublePattern_cornersAt hδ hK a
      refine ⟨x, c, (layerTetrahedron_below hδ hK hx c).trans ?_⟩
      rw [show layerCorner hδ hK x c false hx = a from Subtype.ext ha.symm]
  · obtain ⟨x, c, ha, hx⟩ := doublePattern_cornersAt hδ hK a
    refine ⟨x, c, (layerTetrahedron_above hδ hK hx c).trans ?_⟩
    rw [show layerCorner hδ hK x c true hx = a from Subtype.ext ha.symm]

/-- Height and foot of the middle of an edge of a tetrahedron of a layer. -/
theorem layerTetrahedron_middle (x : RegionIndex g) (c : Bool) {a a' : Fin 4} (h : a ≠ a') :
    ((BordismB.cylinderDiffeomorph (atomSurface g).surface
        ((doubleCollar hδ hK).edgeCentre (layerTetrahedron hδ hK x c) a a')).1 : ℝ) =
      (if layerFresh (regionAbove x) = a ∨ layerFresh (regionAbove x) = a' then 3 / 4 else 1) ∧
    (BordismB.cylinderDiffeomorph (atomSurface g).surface
        ((doubleCollar hδ hK).edgeCentre (layerTetrahedron hδ hK x c) a a')).2 =
      (doublePattern hδ hK).tri (doubleIndex g (x, c))
        (edgeMiddle ((poleIdx (regionAbove x)).predAbove a)
          ((poleIdx (regionAbove x)).predAbove a')) := by
  have hf : freshPosition (!regionAbove x) (poleIdx (regionAbove x)) =
      layerFresh (regionAbove x) := by cases regionAbove x <;> rfl
  obtain ⟨h₁, h₂⟩ := (doublePattern hδ hK).cylinderDiffeomorph_layerPoint (!regionAbove x)
    (doubleIndex g (x, c), poleIdx (regionAbove x)) (edgeMiddle a a')
  rw [TetraSystem.edgeCentre, cell_layerTetrahedron]
  refine ⟨h₁.trans ?_, h₂.trans (congrArg _ (map_edgeMiddle _ _ _))⟩
  simp only [hf, edgeMiddle_apply h]
  split_ifs <;> norm_num

/-- The weight at a pole at the middle of an edge of a triangle. -/
theorem cornerWeight_sideMiddle (x : RegionIndex g) (c b : Bool) (l : Fin 3) :
    (doublePattern hδ hK).cornerWeight (doublePole g δ b)
        ((doublePattern hδ hK).tri (doubleIndex g (x, c)) (sideMiddle l)) =
      if b = regionAbove x ∧ l ≠ poleIdx b then 1 / 2 else 0 := by
  rw [doublePattern_cornerWeight]
  by_cases hb : b = regionAbove x
  · simp only [hb, if_true, sideMiddle_apply, true_and, ite_not, eq_comm (a := l)]
  · simp [hb]

/-- A middle of an edge of a triangle is no pole. -/
theorem sideMiddle_ne_pole (x : RegionIndex g) (c b : Bool) (l : Fin 3) :
    (doublePattern hδ hK).tri (doubleIndex g (x, c)) (sideMiddle l) ≠ doublePole g δ b := by
  intro e
  have h₁ := cornerWeight_sideMiddle hδ hK x c b l
  have h₂ : (doublePattern hδ hK).cornerWeight (doublePole g δ b) (doublePole g δ b) = 1 := by
    have hb : regionAbove (.inr (0, b) : RegionIndex g) = b := rfl
    have := (doublePattern hδ hK).cornerWeight_of_corner
      (doublePattern_vertex_pole hδ hK (.inr (0, b)) true) (stdSimplex.vertex (poleIdx b))
    simp only [hb] at this
    rw [show (doublePattern hδ hK).tri (doubleIndex g ((.inr (0, b) : RegionIndex g), true))
      (stdSimplex.vertex (poleIdx b)) = doublePole g δ b from
        doublePattern_vertex_pole hδ hK (.inr (0, b)) true] at this
    rw [this]
    simp
  rw [e, h₂] at h₁
  split_ifs at h₁ <;> norm_num at h₁

/-- **The height of the surface over the middle of an edge of the double vanishes exactly at an
outer edge.** -/
theorem surfaceHeight_sideMiddle (x : RegionIndex g) (c : Bool) (l : Fin 3) :
    surfaceHeight ((doublePattern hδ hK).tri (doubleIndex g (x, c)) (sideMiddle l)) = 0 ↔
      (regionAcross x l).isSome = false := by
  have hnn := hδ.profile_nonneg x (sideMiddle l)
  have hl : sideMiddle l l = 0 := by rw [sideMiddle_apply, if_pos rfl]
  have hsq : surfaceHeight ((doublePattern hδ hK).tri (doubleIndex g (x, c)) (sideMiddle l)) ^ 2 =
      planeProfile g (δ x (sideMiddle l)) := by
    rw [doublePattern_tri]
    refine (planeProfile_plane _).symm.trans (congrArg (planeProfile g) ?_)
    exact plane_sheet hnn
  rcases hx : regionAcross x l with _ | ⟨x', l'⟩
  · simp only [Option.isSome_none, iff_true]
    have h0 : planeProfile g (δ x (sideMiddle l)) = 0 := hnn.antisymm' <| not_lt.1 fun hp =>
      regionPoint_notMem_of_outer h₀ hx hl ((hK.profile_pos_iff x _).1 hp)
    exact eq_zero_of_pow_eq_zero (hsq.trans h0)
  · simp only [Option.isSome_some, Bool.true_eq_false, iff_false]
    intro h0
    have hp := (hK.profile_pos_iff x _).2 (regionPoint_mem_of_inner h₀ hx hl fun m hm => by
      rw [sideMiddle_apply, if_neg hm]; norm_num)
    rw [← hsq, h0] at hp
    norm_num at hp

/-- A middle of an edge at the roofs is one of a tetrahedron under them. -/
theorem exists_coreMiddle (x : RegionIndex g) (c : Bool) (l : Fin 3) :
    ∃ t a b, IsCollarCore hδ hK t ∧ a < b ∧
      ((BordismB.cylinderDiffeomorph (atomSurface g).surface
        ((doubleCollar hδ hK).edgeCentre t a b)).1 : ℝ) =
        (if l = poleIdx (regionAbove x) then 1 else 3 / 4) ∧
      (BordismB.cylinderDiffeomorph (atomSurface g).surface
        ((doubleCollar hδ hK).edgeCentre t a b)).2 =
        (doublePattern hδ hK).tri (doubleIndex g (x, c)) (sideMiddle l) := by
  set P := doublePattern hδ hK
  set f := P.flagTopFace (doubleIndex g (x, c))
  refine ⟨P.layerIndex (doublePole g δ true) (T := P.innerLayer (doublePole g δ false))
      (.inl (P.layerIndex (doublePole g δ false) (T := P.flagCylinder) (.inl f.1))),
    f.2.succAbove (l.succAbove 0), f.2.succAbove (l.succAbove 1), ⟨_, rfl⟩,
    Fin.strictMono_succAbove _ (Fin.strictMono_succAbove _ (by decide)), ?_⟩
  have hcell : (doubleCollar hδ hK).edgeCentre
      (P.layerIndex (doublePole g δ true) (T := P.innerLayer (doublePole g δ false))
        (.inl (P.layerIndex (doublePole g δ false) (T := P.flagCylinder) (.inl f.1))))
      (f.2.succAbove (l.succAbove 0)) (f.2.succAbove (l.succAbove 1)) =
      P.shrink (doublePole g δ true) (P.shrink (doublePole g δ false)
        (cylinderLevel (atomSurface g).surface
          (⟨1, right_mem_Icc.2 zero_le_one⟩, P.tri (doubleIndex g (x, c)) (sideMiddle l)))) := by
    simp only [TetraSystem.edgeCentre]
    rw [← map_edgeMiddle f.2.succAbove]
    refine (P.cell_straightCollar_core _ _ f.1 _).trans (congrArg _ (congrArg _ ?_))
    exact P.isTop_flagCylinder.cell_apply _ _
  obtain ⟨a₁, a₂⟩ := P.cylinderDiffeomorph_shrink (doublePole g δ true)
    (P.shrink (doublePole g δ false) (cylinderLevel (atomSurface g).surface
      (⟨1, right_mem_Icc.2 zero_le_one⟩, P.tri (doubleIndex g (x, c)) (sideMiddle l))))
  obtain ⟨b₁, b₂⟩ := P.cylinderDiffeomorph_shrink (doublePole g δ false)
    (cylinderLevel (atomSurface g).surface
      (⟨1, right_mem_Icc.2 zero_le_one⟩, P.tri (doubleIndex g (x, c)) (sideMiddle l)))
  rw [SurfacePattern.cylinderDiffeomorph_level] at b₁ b₂
  rw [hcell]
  refine ⟨?_, a₂.trans b₂⟩
  rw [a₁, b₁, b₂, SurfacePattern.roof, SurfacePattern.roof, cornerWeight_sideMiddle,
    cornerWeight_sideMiddle]
  cases regionAbove x <;> by_cases hl : l = poleIdx true <;> by_cases hl' : l = poleIdx false <;>
    simp_all [poleIdx] <;> norm_num

/-- Points of the cylinder with one height and foot are one. -/
theorem cylinder_ext {z z' : (BordismB.cylinder (atomSurface g).surface).carrier}
    (h₁ : ((BordismB.cylinderDiffeomorph (atomSurface g).surface z).1 : ℝ) =
      (BordismB.cylinderDiffeomorph (atomSurface g).surface z').1)
    (h₂ : (BordismB.cylinderDiffeomorph (atomSurface g).surface z).2 =
      (BordismB.cylinderDiffeomorph (atomSurface g).surface z').2) : z = z' :=
  (BordismB.cylinderDiffeomorph (atomSurface g).surface).injective
    (Prod.ext (Subtype.ext h₁) h₂)

/-- Height and foot of the middle of an edge over an edge of the triangle. -/
theorem layerPair_middle (x : RegionIndex g) (c : Bool) (l : Fin 3) (up : Bool) :
    ((BordismB.cylinderDiffeomorph (atomSurface g).surface
        ((doubleCollar hδ hK).edgeCentre (layerTetrahedron hδ hK x c)
          (layerPair (regionAbove x) l up).1 (layerPair (regionAbove x) l up).2)).1 : ℝ) =
      (if up = false ∧ l ≠ poleIdx (regionAbove x) then 3 / 4 else 1) ∧
    (BordismB.cylinderDiffeomorph (atomSurface g).surface
        ((doubleCollar hδ hK).edgeCentre (layerTetrahedron hδ hK x c)
          (layerPair (regionAbove x) l up).1 (layerPair (regionAbove x) l up).2)).2 =
      (doublePattern hδ hK).tri (doubleIndex g (x, c)) (sideMiddle l) := by
  obtain ⟨hlt, e₁, e₂, hf⟩ := layerPair_spec (regionAbove x) l up
  obtain ⟨h₁, h₂⟩ := layerTetrahedron_middle hδ hK x c hlt.ne
  rw [e₁, e₂] at h₂
  exact ⟨h₁.trans (if_congr hf rfl rfl), h₂⟩

/-- Height and foot of the middle of the edge under the pole. -/
theorem polePair_middle (x : RegionIndex g) (c : Bool) :
    ((BordismB.cylinderDiffeomorph (atomSurface g).surface
        ((doubleCollar hδ hK).edgeCentre (layerTetrahedron hδ hK x c)
          (polePair (regionAbove x)).1 (polePair (regionAbove x)).2)).1 : ℝ) = 3 / 4 ∧
    (BordismB.cylinderDiffeomorph (atomSurface g).surface
        ((doubleCollar hδ hK).edgeCentre (layerTetrahedron hδ hK x c)
          (polePair (regionAbove x)).1 (polePair (regionAbove x)).2)).2 =
      doublePole g δ (regionAbove x) := by
  obtain ⟨hlt, e₁, e₂, hf⟩ := polePair_spec (regionAbove x)
  obtain ⟨h₁, h₂⟩ := layerTetrahedron_middle hδ hK x c hlt.ne
  have hv : ∀ m : Fin 3, edgeMiddle m m = stdSimplex.vertex m := fun m => by
    rw [edgeMiddle, show (![m, m] : Fin 2 → Fin 3) = fun _ => m from
      funext fun i => by fin_cases i <;> rfl]
    exact stdSimplex.ext (funext fun i => by
      rw [map_coord, Fin.sum_univ_two]
      by_cases hi : m = i
      · subst hi
        simp only [if_true, stdSimplex.vertex_coe, Pi.single_eq_same]
        exact (Fin.sum_univ_two _).symm.trans (stdSimplex.sum_eq_one stdSimplex.barycenter)
      · simp [hi, Ne.symm hi])
  rw [e₁, e₂, hv] at h₂
  exact ⟨h₁.trans (if_pos hf), h₂.trans (doublePattern_vertex_pole hδ hK x c)⟩

open Classical in
/-- The edges of the layers with a given middle. -/
def layerSlotsAt (z : (BordismB.cylinder (atomSurface g).surface).carrier) :
    Finset ((RegionIndex g × Bool) × Fin 4 × Fin 4) :=
  Finset.univ.filter fun s => s.2.1 < s.2.2 ∧
    (doubleCollar hδ hK).edgeCentre (layerTetrahedron hδ hK s.1.1 s.1.2) s.2.1 s.2.2 = z

open Classical in
/-- **The share of the layers**: the exponents of their edges at the point. -/
theorem centreShare_layer (z : (BordismB.cylinder (atomSurface g).surface).carrier) :
    centreShare (doubleCollar hδ hK)
        (extend (fun a : RegionIndex g × Bool => layerTetrahedron hδ hK a.1 a.2)
          (fun a => layerExponent a.1 a.2) 0) z =
      ∑ s ∈ layerSlotsAt hδ hK z, layerExponent s.1.1 s.1.2 s.2.1 s.2.2 := by
  have hinj := injective_layerTetrahedron hδ hK
  rw [layerSlotsAt, Finset.sum_filter, Fintype.sum_prod_type, centreShare]
  refine (Fintype.sum_of_injective _ hinj _ _ (fun t ht => ?_) fun a => ?_).symm
  · rw [extend_apply' _ _ _ ht]
    exact Finset.sum_eq_zero fun _ _ => by simp
  · simp only [hinj.extend_apply]
    rfl

/-- The two triangles at a spoke have it under one name on one side. -/
theorem doubleMate_spoke (x : RegionIndex g) (c : Bool) {l : Fin 3}
    (hl : l ≠ poleIdx (regionAbove x)) :
    (doubleMate ((x, c), l)).2 = l ∧
      regionAbove (doubleMate ((x, c), l)).1.1 = regionAbove x := by
  rcases hx : regionAcross x l with _ | ⟨x', l'⟩
  · rw [doubleMate_none hx]
    exact ⟨rfl, rfl⟩
  · rw [doubleMate_some hx]
    exact regionAcross_spoke hx hl

/-- The glued triangle is another one. -/
theorem doubleMate_fst_ne (a : RegionIndex g × Bool) (l : Fin 3) :
    (doubleMate (a, l)).1 ≠ a := by
  obtain ⟨x, c⟩ := a
  rcases hx : regionAcross x l with _ | ⟨x', l'⟩
  · rw [doubleMate_none hx]
    simp
  · rw [doubleMate_some hx]
    simp [regionAcross_ne hx]

/-- An edge of a layer over the middle of an edge is over that edge or over the glued one. -/
theorem slot_cases_of_foot {s : (RegionIndex g × Bool) × Fin 4 × Fin 4} (hs : s.2.1 < s.2.2)
    {x : RegionIndex g} {c : Bool} {l : Fin 3}
    (h : (BordismB.cylinderDiffeomorph (atomSurface g).surface
        ((doubleCollar hδ hK).edgeCentre (layerTetrahedron hδ hK s.1.1 s.1.2) s.2.1 s.2.2)).2 =
      (doublePattern hδ hK).tri (doubleIndex g (x, c)) (sideMiddle l)) :
    ∃ l' up, (l' = poleIdx (regionAbove s.1.1) → up = true) ∧
      s.2 = layerPair (regionAbove s.1.1) l' up ∧
      ((s.1, l') = ((x, c), l) ∨ (s.1, l') = doubleMate ((x, c), l)) := by
  obtain ⟨⟨x', c'⟩, a, a'⟩ := s
  rcases pair_cases (regionAbove x') a a' hs with e | ⟨l', up, hup, e⟩
  · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    subst e₁ e₂
    exact absurd (h.symm.trans (polePair_middle hδ hK x' c').2) (sideMiddle_ne_pole hδ hK x c _ l)
  obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
  subst e₁ e₂
  refine ⟨l', up, hup, rfl, ?_⟩
  rcases (doublePattern hδ hK).eq_or_mate_of_middle
      (a := (doubleIndex g (x, c), l)) (a' := (doubleIndex g (x', c'), l'))
      (h.symm.trans (layerPair_middle hδ hK x' c' l' up).2) with he | he
  · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 he
    exact Or.inl (Prod.ext ((doubleIndex g).injective h₁) h₂)
  · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 he
    simp only [doublePattern, Equiv.symm_apply_apply] at h₁ h₂
    exact Or.inr (Prod.ext ((doubleIndex g).injective h₁) h₂)

/-- **At a spoke** the two triangles there are all. -/
theorem layerShare_spoke (x : RegionIndex g) (c : Bool) (l : Fin 3)
    (hl : l ≠ poleIdx (regionAbove x)) (up : Bool) :
    ∑ s ∈ layerSlotsAt hδ hK ((doubleCollar hδ hK).edgeCentre (layerTetrahedron hδ hK x c)
        (layerPair (regionAbove x) l up).1 (layerPair (regionAbove x) l up).2),
      layerExponent s.1.1 s.1.2 s.2.1 s.2.2 =
      if (regionAcross x l).isSome then 1 else bif up then 0 else 2 := by
  classical
  set p := layerPair (regionAbove x) l up
  obtain ⟨hl', hb⟩ := doubleMate_spoke x c hl
  set a₂ := (doubleMate ((x, c), l)).1
  have hmid : (doubleCollar hδ hK).edgeCentre (layerTetrahedron hδ hK a₂.1 a₂.2) p.1 p.2 =
      (doubleCollar hδ hK).edgeCentre (layerTetrahedron hδ hK x c) p.1 p.2 := by
    obtain ⟨h₁, h₂⟩ := layerPair_middle hδ hK x c l up
    obtain ⟨g₁, g₂⟩ := layerPair_middle hδ hK a₂.1 a₂.2 l up
    rw [hb] at g₁ g₂
    refine cylinder_ext (g₁.trans h₁.symm) (g₂.trans (Eq.trans ?_ h₂.symm))
    have he := (doublePattern hδ hK).tri_edge (doubleIndex g (x, c), l) (edgeMiddle 0 1)
    simp only [map_edgeMiddle] at he
    refine Eq.trans ?_ he.symm
    simp [doublePattern, a₂, hl', sideMiddle]
  have hset : layerSlotsAt hδ hK ((doubleCollar hδ hK).edgeCentre (layerTetrahedron hδ hK x c)
      p.1 p.2) = {((x, c), p), (a₂, p)} := by
    ext s
    simp only [layerSlotsAt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hlt, e⟩
      obtain ⟨h₁, h₂⟩ := layerPair_middle hδ hK x c l up
      obtain ⟨⟨x', c'⟩, q⟩ := s
      obtain ⟨l', up', -, hq, hcase⟩ := slot_cases_of_foot hδ hK (s := ((x', c'), q))
        (x := x) (c := c) (l := l) hlt (by rw [e, h₂])
      obtain ⟨rfl, hx'⟩ : l' = l ∧ regionAbove x' = regionAbove x := by
        rcases hcase with hc | hc
        · simp only [Prod.mk.injEq] at hc
          exact ⟨hc.2, by rw [hc.1.1]⟩
        · exact ⟨(congrArg Prod.snd hc).trans hl',
            (congrArg (fun z => regionAbove z.1.1) hc).trans hb⟩
      obtain rfl : up' = up := by
        obtain ⟨g₁, -⟩ := layerPair_middle hδ hK x' c' l' up'
        dsimp only at hq e
        rw [← hq, e, h₁, hx'] at g₁
        cases up <;> cases up' <;> simp [hl] at g₁ ⊢ <;> norm_num at g₁
      have hp : q = p := hq.trans (by rw [hx'])
      rcases hcase with hc | hc
      · exact Or.inl (Prod.ext (Prod.ext_iff.1 hc).1 hp)
      · exact Or.inr (Prod.ext (Prod.ext_iff.1 hc).1 hp)
    · rintro (rfl | rfl)
      · exact ⟨(layerPair_spec _ l up).1, rfl⟩
      · exact ⟨(layerPair_spec _ l up).1, hmid⟩
  rw [hset, Finset.sum_pair fun e => doubleMate_fst_ne (x, c) l (congrArg Prod.fst e).symm]
  exact layerExponent_spoke x c l hl up

/-- **At an outer line** the layers give nothing. -/
theorem layerShare_outer (x : RegionIndex g) (c up : Bool) :
    ∑ s ∈ layerSlotsAt hδ hK ((doubleCollar hδ hK).edgeCentre (layerTetrahedron hδ hK x c)
        (layerPair (regionAbove x) (poleIdx (regionAbove x)) up).1
        (layerPair (regionAbove x) (poleIdx (regionAbove x)) up).2),
      layerExponent s.1.1 s.1.2 s.2.1 s.2.2 = 0 := by
  classical
  refine Finset.sum_eq_zero fun s hs => ?_
  simp only [layerSlotsAt, Finset.mem_filter, Finset.mem_univ, true_and] at hs
  obtain ⟨⟨x', c'⟩, q⟩ := s
  obtain ⟨l', up', -, hq, hcase⟩ := slot_cases_of_foot hδ hK (s := ((x', c'), q)) (x := x)
    (c := c) (l := poleIdx (regionAbove x)) hs.1
    (by rw [hs.2, (layerPair_middle hδ hK x c (poleIdx (regionAbove x)) up).2])
  have hl : l' = poleIdx (regionAbove x') := by
    rcases hcase with hc | hc
    · simp only [Prod.mk.injEq] at hc
      rw [hc.2, hc.1.1]
    · rcases hx : regionAcross x (poleIdx (regionAbove x)) with _ | ⟨x₂, l₂⟩
      · rw [doubleMate_none hx] at hc
        simp only [Prod.mk.injEq] at hc
        rw [hc.2, hc.1.1]
      · rw [doubleMate_some hx] at hc
        simp only [Prod.mk.injEq] at hc
        rw [hc.2, hc.1.1, regionAcross_outer hx]
  dsimp only at hq ⊢
  rw [hq, hl]
  exact layerExponent_outer x' c' up'

/-- **Under a pole** the layers give two. -/
theorem layerShare_pole (x : RegionIndex g) (c : Bool) :
    ∑ s ∈ layerSlotsAt hδ hK ((doubleCollar hδ hK).edgeCentre (layerTetrahedron hδ hK x c)
        (polePair (regionAbove x)).1 (polePair (regionAbove x)).2),
      layerExponent s.1.1 s.1.2 s.2.1 s.2.2 = 2 := by
  classical
  obtain ⟨h₁, h₂⟩ := polePair_middle hδ hK x c
  have hset : layerSlotsAt hδ hK ((doubleCollar hδ hK).edgeCentre (layerTetrahedron hδ hK x c)
      (polePair (regionAbove x)).1 (polePair (regionAbove x)).2) =
      (Finset.univ.filter fun a : RegionIndex g × Bool => regionAbove a.1 = regionAbove x).image
        fun a => (a, polePair (regionAbove x)) := by
    ext s
    simp only [layerSlotsAt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    obtain ⟨⟨x', c'⟩, q⟩ := s
    constructor
    · rintro ⟨hlt, e⟩
      rcases pair_cases (regionAbove x') q.1 q.2 hlt with hq | ⟨l', up, -, hq⟩ <;>
        dsimp only at hq e ⊢
      · obtain rfl : q = polePair (regionAbove x') := hq
        obtain ⟨-, g₂⟩ := polePair_middle hδ hK x' c'
        rw [e, h₂] at g₂
        have hb : regionAbove x = regionAbove x' :=
          (doublePattern_vertex_eq_pole hδ hK
            ((doublePattern_vertex_pole hδ hK x' c').trans g₂.symm)).1
        exact ⟨(x', c'), hb.symm, by rw [hb]⟩
      · obtain rfl : q = layerPair (regionAbove x') l' up := hq
        obtain ⟨-, g₂⟩ := layerPair_middle hδ hK x' c' l' up
        rw [e, h₂] at g₂
        exact absurd g₂.symm (sideMiddle_ne_pole hδ hK x' c' _ l')
    · rintro ⟨a, hb, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ e
      obtain ⟨g₁, g₂⟩ := polePair_middle hδ hK x' c'
      dsimp only at hb ⊢
      rw [hb] at g₁ g₂
      exact ⟨(polePair_spec _).1, cylinder_ext (g₁.trans h₁.symm) (g₂.trans h₂.symm)⟩
  rw [hset, Finset.sum_image fun a _ a' _ e => congrArg Prod.fst e, Finset.sum_filter]
  exact sum_layerExponent_pole (regionAbove x)

/-- What a band supplies inside is two. -/
theorem collarShare_inner {z : (BordismB.cylinder (atomSurface g).surface).carrier} {r : ℝ}
    (hz : ((BordismB.cylinderDiffeomorph (atomSurface g).surface z).1 : ℝ) = r)
    (h0 : r ≠ 0) (h1 : r ≠ 1) : collarShare g z = 2 := by
  rw [collarShare_of_height_ne_one (by rw [cylinderHeight, hz]; exact h1), pointWeight, if_neg]
  intro hb
  have e := (BordismB.cylinderDiffeomorph (atomSurface g).surface).symm_apply_apply z
  rw [← e] at hb
  rcases (cylinderLevel_mem_boundary_iff _ _).1 hb with h | h
  · exact h0 (hz.symm.trans h)
  · exact h1 (hz.symm.trans h)

/-- **The layers at a middle of one of their edges**: what a band supplies, or no more and the
point is a middle under the roofs. -/
theorem layerShare_cases (x : RegionIndex g) (c : Bool) {a a' : Fin 4} (h : a < a') :
    (∑ s ∈ layerSlotsAt hδ hK
        ((doubleCollar hδ hK).edgeCentre (layerTetrahedron hδ hK x c) a a'),
      layerExponent s.1.1 s.1.2 s.2.1 s.2.2) =
      collarShare g ((doubleCollar hδ hK).edgeCentre (layerTetrahedron hδ hK x c) a a') ∨
    (∑ s ∈ layerSlotsAt hδ hK
        ((doubleCollar hδ hK).edgeCentre (layerTetrahedron hδ hK x c) a a'),
      layerExponent s.1.1 s.1.2 s.2.1 s.2.2) ≤
      collarShare g ((doubleCollar hδ hK).edgeCentre (layerTetrahedron hδ hK x c) a a') ∧
      ∃ t b b', IsCollarCore hδ hK t ∧ b < b' ∧ (doubleCollar hδ hK).edgeCentre t b b' =
        (doubleCollar hδ hK).edgeCentre (layerTetrahedron hδ hK x c) a a' := by
  rcases pair_cases (regionAbove x) a a' h with e | ⟨l, up, hup, e⟩ <;>
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e <;> subst e₁ e₂
  · left
    rw [layerShare_pole, collarShare_inner (polePair_middle hδ hK x c).1 (by norm_num)
      (by norm_num)]
  obtain ⟨g₁, g₂⟩ := layerPair_middle hδ hK x c l up
  obtain ⟨t, b, b', hc, hbb, t₁, t₂⟩ := exists_coreMiddle hδ hK x c l
  by_cases hl : l = poleIdx (regionAbove x)
  · subst hl
    refine Or.inr ⟨?_, t, b, b', hc, hbb, cylinder_ext ?_ (t₂.trans g₂.symm)⟩
    · rw [layerShare_outer]
      exact Nat.zero_le _
    · rw [t₁, g₁]
      simp
  cases up
  · refine Or.inr ⟨?_, t, b, b', hc, hbb, cylinder_ext ?_ (t₂.trans g₂.symm)⟩
    · rw [layerShare_spoke hδ hK x c l hl,
        collarShare_inner (g₁.trans (if_pos ⟨rfl, hl⟩)) (by norm_num) (by norm_num)]
      split_ifs <;> simp
    · rw [t₁, g₁]
      simp [hl]
  · left
    rw [layerShare_spoke hδ hK x c l hl, collarShare, cylinderHeight,
      if_pos (g₁.trans (if_neg (by simp))), g₂]
    have hs := surfaceHeight_sideMiddle hδ hK x c l
    cases hx : (regionAcross x l).isSome <;> simp [hx] at hs ⊢ <;> simp [hs]

/-- **Weights of the straight collar** with the shares of a band and the exponents of the layers
on their tetrahedra. -/
theorem exists_layerWeights :
    ∃ v : Fin (doubleCollar hδ hK).card → Fin 4 → Fin 4 → ℕ,
      (∀ x c, v (layerTetrahedron hδ hK x c) = layerExponent x c) ∧
      ∀ z ∈ (doubleCollar hδ hK).edgeCentres,
        centreShare (doubleCollar hδ hK) v z = collarShare g z := by
  classical
  set T := doubleCollar hδ hK
  set u : Fin T.card → Fin 4 → Fin 4 → ℕ :=
    extend (fun a : RegionIndex g × Bool => layerTetrahedron hδ hK a.1 a.2)
      (fun a => layerExponent a.1 a.2) 0
  obtain ⟨w, hw0, hw⟩ := exists_centreShare_eq_on T (IsCollarCore hδ hK)
    fun z => collarShare g z - centreShare T u z
  refine ⟨u + w, fun x c => ?_, fun z hz => ?_⟩
  · rw [Pi.add_apply, hw0 _ (layerTetrahedron_notCore hδ hK x c), add_zero]
    exact (injective_layerTetrahedron hδ hK).extend_apply _ _ (x, c)
  have hadd : centreShare T (u + w) z = centreShare T u z + centreShare T w z := by
    simp only [centreShare, centreShareAt, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      split_ifs <;> rfl
  have key : ∀ x c (a a' : Fin 4), a < a' →
      T.edgeCentre (layerTetrahedron hδ hK x c) a a' = z →
      centreShare T u z = collarShare g z ∨ centreShare T u z ≤ collarShare g z ∧
        ∃ t b b', IsCollarCore hδ hK t ∧ b < b' ∧ T.edgeCentre t b b' = z := by
    rintro x c a a' h rfl
    rw [centreShare_layer hδ hK]
    exact layerShare_cases hδ hK x c h
  have hle : centreShare T u z ≤ collarShare g z := by
    by_contra hlt
    rw [centreShare_layer hδ hK] at hlt
    obtain ⟨s, hs⟩ : (layerSlotsAt hδ hK z).Nonempty := by
      by_contra he
      rw [Finset.not_nonempty_iff_eq_empty.1 he, Finset.sum_empty] at hlt
      exact hlt (Nat.zero_le _)
    simp only [layerSlotsAt, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    rw [← centreShare_layer hδ hK] at hlt
    rcases key _ _ _ _ hs.1 hs.2 with h | ⟨h, -⟩
    exacts [hlt h.le, hlt h]
  rw [hadd]
  by_cases hc : ∃ t b b', IsCollarCore hδ hK t ∧ b < b' ∧ T.edgeCentre t b b' = z
  · rw [(hw z).1 hc]
    exact Nat.add_sub_cancel' hle
  rw [(hw z).2 hc, add_zero]
  obtain ⟨t, a, a', haa, he⟩ := T.mem_edgeCentres.1 hz
  obtain ⟨x, c, rfl⟩ := exists_layerTetrahedron_eq hδ hK t
    fun ht => hc ⟨t, a, a', ht, haa, he⟩
  exact (key x c a a' haa he).resolve_right fun h => hc h.2

/-- **The coupon of a tetrahedron of a layer**, at weights with the exponents of the layers. -/
theorem coupon_layerTetrahedron {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C]
    [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
    (D : SpecialOrbifoldDatum k θ)
    (e : (BordismB.cylinder (atomSurface g).surface).carrier ≃ₜ
      (BordismB.cylinder (atomSurface g).surface).carrier)
    (he : e '' (𝓡∂ (2 + 1)).boundary (BordismB.cylinder (atomSurface g).surface).carrier =
      (𝓡∂ (2 + 1)).boundary (BordismB.cylinder (atomSurface g).surface).carrier)
    (v : Fin (doubleCollar hδ hK).card → Fin 4 → Fin 4 → ℕ) {x : RegionIndex g} {c : Bool}
    (hv : v (layerTetrahedron hδ hK x c) = layerExponent x c) :
    (datumData D ((doubleCollar hδ hK).map e he) v).coupon (layerTetrahedron hδ hK x c) =
      datumCoupon D (layerPositive x c) (layerExponent x c) := by
  show datumCoupon D ((doubleCollar hδ hK).positive _) (v _) = _
  rw [positive_layerTetrahedron, hv]

/-- **Weights of a collar** with the shares of a band and the exponents of the layers. -/
theorem RegionCollar.exists_layerWeights {hδ : IsRegionPattern g δ} {hK : IsRegionChart h₀ δ K}
    (A : RegionCollar hδ hK) :
    ∃ v : Fin A.system.card → Fin 4 → Fin 4 → ℕ,
      (∀ x c, v (layerTetrahedron hδ hK x c) = layerExponent x c) ∧
      ∀ z ∈ A.system.edgeCentres, centreShare A.system v z = collarShare g z := by
  obtain ⟨v, hlayer, hshare⟩ := FieldTheoryResults.Orbifold.exists_layerWeights hδ hK
  refine ⟨v, hlayer, fun z hz => ?_⟩
  obtain ⟨y, rfl⟩ := A.map.surjective z
  have hy : y ∈ (doubleCollar hδ hK).edgeCentres := by
    obtain ⟨t, a, b, hab, e⟩ := A.system.mem_edgeCentres.1 hz
    exact (doubleCollar hδ hK).mem_edgeCentres.2 ⟨t, a, b, hab, A.map.injective e⟩
  refine ((centreShare_map (doubleCollar hδ hK) A.map A.map_boundary v y).trans
    (hshare y hy)).trans ?_
  have htop : ∀ s, A.map ((BordismB.cylinder (atomSurface g).surface).outEnd s) =
      (BordismB.cylinder (atomSurface g).surface).outEnd s := fun s =>
    (A.motion.apply_one _).symm.trans (A.motion_outEnd 1 s)
  have hlevel : ∀ w, cylinderHeight (atomSurface g).surface w = 1 →
      ∃ s, (BordismB.cylinder (atomSurface g).surface).outEnd s = w := fun w hw => by
    refine ⟨(BordismB.cylinderDiffeomorph (atomSurface g).surface w).2, ?_⟩
    refine (cylinderLevel_one _).symm.trans ?_
    refine Eq.trans (congrArg (cylinderLevel _) (Prod.ext (Subtype.ext hw.symm) rfl))
      ((BordismB.cylinderDiffeomorph (atomSurface g).surface).symm_apply_apply w)
  by_cases h1 : cylinderHeight (atomSurface g).surface y = 1
  · obtain ⟨s, rfl⟩ := hlevel y h1
    rw [htop]
  have h1' : cylinderHeight (atomSurface g).surface (A.map y) ≠ 1 := fun h => by
    obtain ⟨s, hs⟩ := hlevel _ h
    obtain rfl : (BordismB.cylinder (atomSurface g).surface).outEnd s = y :=
      A.map.injective ((htop s).trans hs)
    rw [htop] at h
    exact h1 h
  rw [collarShare_of_height_ne_one h1, collarShare_of_height_ne_one h1']
  classical
  unfold pointWeight
  refine if_congr (Iff.symm ?_) rfl rfl
  conv_lhs => rw [← A.map_boundary]
  exact A.map.injective.mem_set_image

end FieldTheoryResults.Orbifold

end
