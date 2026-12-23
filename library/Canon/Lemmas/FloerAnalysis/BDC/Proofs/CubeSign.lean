/-
Signs on the generators of a code that carries the resolutions of a diagram.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.GluedSquares
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CoverCode
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.DiagramHomology
import Canon.Lemmas.FloerAnalysis.BDC.SignedCrossings
import Canon.Lemmas.Burau.ColouringGroupCard
import Canon.Lemmas.Knot.BranchedCoverHomology
import Canon.Lemmas.LinkPoly.JonesExactValues
import Canon.Lemmas.LinkPoly.JonesNegOneClosure
import Canon.Lemmas.LinkPoly.JonesTrivialLink

/-!
# The signs of the cube

Orient the circles of a code with strips.  The two ends of a rung have equal local signs, so moving
the point of a generator across a strip keeps its sign; hence the differential in the changed
basis still changes signs.  Resolving strips keeps the orientation, and the signed count of the
generators of a resolution is the determinant of a presentation of the first homology of the
double cover: it vanishes when the resolved diagram presents a trivial link of two components.

Ozsváth and Szabó, *On the Heegaard Floer homology of branched double-covers*, proof of
Proposition 6.2, where a merge after a split vanishes.

## Main results

* `FloerAnalysis.BDC.exists_endOrientation_of_isDartCode`: the circles of a code can be oriented.
* `FloerAnalysis.BDC.CarriesResolutions.exists_cubeSign`: the signs of the cube.
-/

open Finset Function Manifold3 Diagram HeegaardFloer
open scoped Manifold Matrix

namespace FloerAnalysis.BDC

open CodeDarts (IsDartCode codeMap endColour)
open Gadget (Gen IsStrip pt pos corner keptSet deleteEdge liftDart liftGen MeetsCircles cubeMatrix
  cubePos changeBasis changeBasisAll crossMatrix countMatrix)

variable {m g : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)}

/-! ### Orientations of the circles of a code -/

/-- **The circles of a code can be oriented.** -/
theorem exists_endOrientation_of_isDartCode (hc : IsDartCode edge circ) :
    ∃ s, IsEndOrientation edge s := by
  classical
  let key : Fin m × ZMod 4 → Bool × Fin g := fun d => (endColour d, circ (d.1, endColour d))
  let rep : Fin m × ZMod 4 → Fin m × ZMod 4 := fun d =>
    (⟨d, rfl⟩ : ∃ u, key u = key d).choose
  have hrep : ∀ d, key (rep d) = key d := fun d =>
    (⟨d, rfl⟩ : ∃ u, key u = key d).choose_spec
  have hcongr : ∀ {d d'}, key d' = key d → rep d' = rep d := fun {d d'} e => by
    simp only [rep, e]
  set ρ := (codeMap hc).east
  let s : Fin m × ZMod 4 → ℤˣ := fun d => if ρ.SameCycle (rep d) d then 1 else -1
  have heast : ∀ d, key (ρ d) = key d := fun d => by
    obtain ⟨h₁, h₂⟩ := CodeDarts.circ_east_iterate hc d 1
    rw [iterate_one] at h₁ h₂
    refine Prod.ext h₂ ?_
    show circ ((ρ d).1, endColour (ρ d)) = circ (d.1, endColour d)
    rw [h₂]
    exact h₁
  have hsE : ∀ d, s (ρ d) = s d := fun d => by
    simp only [s, hcongr (heast d), Equiv.Perm.sameCycle_apply_right]
  have hnot : ∀ d, ¬ ρ.SameCycle d (Gadget.turn d) := fun d h => by
    obtain ⟨n, -, hn⟩ := h.exists_pow_eq'
    rw [← Equiv.Perm.iterate_eq_pow] at hn
    rcases n with - | n
    · exact Gadget.turn_ne d hn.symm
    · rw [iterate_succ_apply', Gadget.east_eq] at hn
      exact Gadget.edge_iterate_east_ne hc n d (by simpa using congrArg Gadget.turn hn)
  have hone : ∀ d, ρ.SameCycle (rep d) d ∨ ρ.SameCycle (rep d) (Gadget.turn d) := fun d => by
    obtain ⟨h₁, h₂⟩ : endColour (rep d) = endColour d ∧
        circ ((rep d).1, endColour (rep d)) = circ (d.1, endColour d) :=
      ⟨congrArg Prod.fst (hrep d), congrArg Prod.snd (hrep d)⟩
    obtain ⟨k, hk⟩ := hc.exists_iterate (rep d) d.1 (by rw [h₁] at h₂ ⊢; exact h₂.symm)
    rw [show (fun e => ((edge e).1, (edge e).2 + 2)) = ⇑ρ from
      funext fun e => (CodeDarts.codeMap_east hc e).symm] at hk
    have hk' : ρ.SameCycle (rep d) (ρ^[k] (rep d)) :=
      ⟨k, by rw [zpow_natCast, Equiv.Perm.iterate_eq_pow]⟩
    rcases Gadget.eq_or_eq_turn hk.symm ((CodeDarts.circ_east_iterate hc _ k).2.trans h₁).symm
      with e | e
    exacts [Or.inl (Eq.subst (motive := fun u => ρ.SameCycle (rep d) u) e hk'),
      Or.inr (Eq.subst (motive := fun u => ρ.SameCycle (rep d) u) e hk')]
  have hturn : ∀ d, s (Gadget.turn d) = -s d := fun d => by
    have hr : rep (Gadget.turn d) = rep d :=
      hcongr (by simp only [key, Gadget.endColour_turn]; rfl)
    simp only [s, hr]
    rcases hone d with h | h
    · rw [if_pos h, if_neg fun h' => hnot d (h.symm.trans h')]
    · rw [if_pos h, if_neg fun h' => hnot d (h'.symm.trans h), neg_neg]
  refine ⟨s, fun d => ?_, fun p j => hturn (p, j)⟩
  rw [← Gadget.turn_turn (edge d), ← Gadget.east_eq hc, hturn, hsE]

/-- A sign of the ends is constant along a circle. -/
theorem IsEndOrientation.apply_east_iterate {s : Fin m × ZMod 4 → ℤˣ}
    (hs : IsEndOrientation edge s) (hc : IsDartCode edge circ) (d : Fin m × ZMod 4) (k : ℕ) :
    s ((codeMap hc).east^[k] d) = s d := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply', CodeDarts.codeMap_east, hs.neg_opposite, hs.neg_edge, ih, neg_neg]

/-- **Two orientations give crossing matrices that are singular together.** -/
theorem det_crossingMatrix_eq_zero_iff (hc : IsDartCode edge circ)
    {s t : Fin m × ZMod 4 → ℤˣ} (hs : IsEndOrientation edge s) (ht : IsEndOrientation edge t) :
    (crossingMatrix circ (crossingSign s)).det = 0 ↔
      (crossingMatrix circ (crossingSign t)).det = 0 := by
  classical
  let u : Fin m × ZMod 4 → ℤˣ := fun d => s d * t d
  have hu2 : ∀ d, u (Gadget.turn d) = u d := fun d => by
    simp [u, Gadget.turn, hs.neg_opposite, ht.neg_opposite]
  have huE : ∀ d k, u ((codeMap hc).east^[k] d) = u d := fun d k => by
    simp [u, hs.apply_east_iterate hc, ht.apply_east_iterate hc]
  let c : Bool → Fin g → ℤˣ := fun b i =>
    if h : ∃ d, endColour d = b ∧ circ (d.1, b) = i then u h.choose else 1
  have hcu : ∀ d, c (endColour d) (circ (d.1, endColour d)) = u d := fun d => by
    have h : ∃ d', endColour d' = endColour d ∧
        circ (d'.1, endColour d) = circ (d.1, endColour d) := ⟨d, rfl, rfl⟩
    obtain ⟨h₁, h₂⟩ := h.choose_spec
    obtain ⟨k, hk⟩ := hc.exists_iterate d h.choose.1 h₂
    rw [show (fun e => ((edge e).1, (edge e).2 + 2)) = ⇑(codeMap hc).east from
      funext fun e => (CodeDarts.codeMap_east hc e).symm] at hk
    rw [show c (endColour d) (circ (d.1, endColour d)) = u h.choose from dif_pos h, ← huE d k]
    rcases Gadget.eq_or_eq_turn hk ((CodeDarts.circ_east_iterate hc d k).2.trans h₁.symm) with e | e
    · rw [e]
    · rw [e, hu2]
  have hst : ∀ p, crossingSign s p =
      c false (circ (p, false)) * (c true (circ (p, true)) * crossingSign t p) := fun p => by
    have e₀ := hcu (p, 0)
    have e₁ := hcu (p, 1)
    simp only [show endColour (p, (0 : ZMod 4)) = false from rfl,
      show endColour (p, (1 : ZMod 4)) = true from rfl] at e₀ e₁
    rw [e₀, e₁, crossingSign, crossingSign]
    simp only [u]
    calc s (p, 0) * s (p, 1) = s (p, 0) * s (p, 1) * (t (p, 0) * t (p, 0)) *
        (t (p, 1) * t (p, 1)) := by simp [Int.units_mul_self]
      _ = _ := by ac_rfl
  have hM : crossingMatrix circ (crossingSign s) = Matrix.of fun i j =>
      (c false i : ℤ) * Matrix.of (fun i j => (c true j : ℤ) *
        crossingMatrix circ (crossingSign t) i j) i j := by
    ext i j
    simp only [Matrix.of_apply, crossingMatrix_apply, mul_sum]
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨h₁, h₂⟩ := (mem_filter.1 hp).2
    rw [hst, h₁, h₂, Units.val_mul, Units.val_mul]
  rw [hM, Matrix.det_mul_column, Matrix.det_mul_row]
  simp [mul_eq_zero, prod_eq_zero_iff]

/-! ### Signs across the strips -/

section Strip

variable {hc : IsDartCode edge circ} {s : Fin m × ZMod 4 → ℤˣ}

/-- The local sign at a crossing from a dart on its lower circle. -/
theorem crossingSign_eq_mul (hs : IsEndOrientation edge s) {d : Fin m × ZMod 4}
    (hd : endColour d = false) : crossingSign s d.1 = s d * s (d.1, d.2 + 1) := by
  obtain ⟨p, j⟩ := d
  have : ∀ j : ZMod 4, decide (j = 1 ∨ j = 3) = false →
      j = 0 ∧ j + 1 = 1 ∨ j = 0 + 2 ∧ j + 1 = 1 + 2 := by decide
  rcases this j hd with ⟨rfl, e⟩ | ⟨rfl, e⟩
  · rw [e]
    rfl
  · show crossingSign s p = s (p, 0 + 2) * s (p, (0 + 2 + 1 : ZMod 4))
    rw [e, hs.neg_opposite, hs.neg_opposite, neg_mul_neg]
    rfl

variable {o : Fin m × ZMod 4} {L k N : ℕ}

/-- **The two ends of a rung have one sign.** -/
theorem crossingSign_rung (hs : IsEndOrientation edge s) (h : IsStrip hc o P L k N) {i : ℕ}
    (hi : i ≤ N) : crossingSign s (pt hc o (k + i)) = crossingSign s (pt hc o i) := by
  have key : ∀ n, crossingSign s (pt hc o n) = s o * s (corner hc o n 1) := fun n => by
    rw [← hs.apply_east_iterate hc o n]
    exact crossingSign_eq_mul hs ((Gadget.colour_pos hc o n).trans h.colour)
  have e := congrArg s (h.rung i hi)
  rw [hs.neg_edge, show corner hc o i 3 = ((corner hc o i 1).1, (corner hc o i 1).2 + 2) from
    Prod.ext rfl (by
      show (pos hc o i).2 + 3 = (pos hc o i).2 + 1 + 2
      rw [add_assoc]
      rfl)] at e
  rw [hs.neg_opposite, neg_inj, Prod.mk.eta] at e
  rw [key, key, e]

/-- The change of basis of a strip joins generators of one sign. -/
theorem eq_of_changeBasis_ne_zero (hs : IsEndOrientation edge s) (h : IsStrip hc o P L k N)
    {sg : Gen circ → ℤˣ}
    (hsg : ∀ (x : Gen circ) (c : Fin g → Fin m) (σ : Equiv.Perm (Fin g)),
      (∀ i, c i ∈ x.1 ∧ circ (c i, true) = i ∧ circ (c i, false) = σ i) →
        sg x = Equiv.Perm.sign σ * ∏ p ∈ x.1, crossingSign s p)
    {x y : Gen circ} (hxy : changeBasis h x y ≠ 0) : sg y = sg x := by
  classical
  rcases eq_or_ne x y with rfl | hne
  · rfl
  simp only [changeBasis, Matrix.add_apply, Matrix.one_apply_ne hne, zero_add, crossMatrix] at hxy
  split_ifs at hxy with e
  swap
  · exact absurd rfl hxy
  obtain ⟨hx, hy⟩ := e
  set a := Gadget.point h x
  set p := pt hc o a
  set q := pt hc o (Gadget.across k a)
  have hax := Gadget.isAt_point h x
  have hp : p ∈ x.1 := (hax.2 a hax.1).2 rfl
  have hlow : circ (q, false) = circ (p, false) := (h.circ_pt _).trans (h.circ_pt _).symm
  have hup : circ (q, true) = circ (p, true) := Gadget.circ_across h hx
  have hε : crossingSign s q = crossingSign s p := by
    rcases eq_or_ne a k with e | e
    · simp only [q, p, Gadget.across, e, if_pos]
      exact (crossingSign_rung hs h (Nat.zero_le N)).symm
    · simp only [q, p, Gadget.across, if_neg e]
      exact crossingSign_rung hs h (hx.resolve_left e).2
  have hq : q ∉ x.1.erase p := fun hq => (mem_erase.1 hq).1
    (CodeDarts.eq_of_circ_eq x.2 hp (mem_erase.1 hq).2 (hlow : circ (q, false) = circ (p, false)))
  obtain ⟨⟨c, σ⟩, hσ, -⟩ := existsUnique_tuple x.2
  have hyσ : ∀ i, (if c i = p then q else c i) ∈ y.1 ∧
      circ ((if c i = p then q else c i), true) = i ∧
        circ ((if c i = p then q else c i), false) = σ i := fun i => by
    rw [hy, Gadget.move]
    split_ifs with hi
    · exact ⟨mem_insert_self _ _, by rw [hup, ← hi]; exact (hσ i).2.1,
        by rw [hlow, ← hi]; exact (hσ i).2.2⟩
    · exact ⟨mem_insert_of_mem (mem_erase.2 ⟨hi, (hσ i).1⟩), (hσ i).2⟩
  rw [hsg x c σ hσ, hsg y _ σ hyσ, hy, Gadget.move, prod_insert hq, hε, mul_prod_erase _ _ hp]

end Strip

section Cube

variable {hc : IsDartCode edge circ} {ι : Type*} {o : ι → Fin m × ZMod 4} {L k N : ι → ℕ}
  (h : ∀ i, IsStrip hc (o i) P (L i) (k i) (N i))
  (hdist : Injective fun i => circ ((o i).1, false)) {s : Fin m × ZMod 4 → ℤˣ}
  (hs : IsEndOrientation edge s) {sg : Gen circ → ℤˣ}
  (hsg : ∀ (x : Gen circ) (c : Fin g → Fin m) (σ : Equiv.Perm (Fin g)),
    (∀ i, c i ∈ x.1 ∧ circ (c i, true) = i ∧ circ (c i, false) = σ i) →
      sg x = Equiv.Perm.sign σ * ∏ p ∈ x.1, crossingSign s p)

include hs hsg

/-- The change of basis at all strips joins generators of one sign. -/
theorem eq_of_changeBasisAll_ne_zero {T : Finset ι} {x y : Gen circ}
    (hxy : changeBasisAll h hdist T x y ≠ 0) : sg y = sg x := by
  classical
  induction T using Finset.induction_on generalizing x with
  | empty =>
    rcases eq_or_ne x y with rfl | hne
    · rfl
    · exact absurd (by simp [changeBasisAll, Matrix.one_apply_ne hne]) hxy
  | insert j T hj ih =>
    rw [Gadget.changeBasisAll_insert h hdist hj, Matrix.mul_apply] at hxy
    obtain ⟨z, -, hz⟩ := exists_ne_zero_of_sum_ne_zero hxy
    rw [ih (right_ne_zero_of_mul hz),
      eq_of_changeBasis_ne_zero hs (h j) hsg (left_ne_zero_of_mul hz)]

/-- **The differential in the changed basis changes the sign.** -/
theorem eq_neg_of_cubeMatrix_ne_zero [Fintype ι] (hgood : Gadget.IsRigidBase edge P)
    {x y : Gen circ} (hxy : cubeMatrix h hdist x y ≠ 0) : sg y = -sg x := by
  rw [cubeMatrix, Matrix.mul_apply] at hxy
  obtain ⟨w, -, hw⟩ := exists_ne_zero_of_sum_ne_zero hxy
  have hxw := left_ne_zero_of_mul hw
  rw [Matrix.mul_apply] at hxw
  obtain ⟨z, -, hz⟩ := exists_ne_zero_of_sum_ne_zero hxw
  rw [eq_of_changeBasisAll_ne_zero h hdist hs hsg (right_ne_zero_of_mul hw),
    ← eq_of_changeBasisAll_ne_zero h hdist hs hsg (left_ne_zero_of_mul hz)]
  obtain ⟨D, hD⟩ : (Gadget.indexOne hc P z.1 w.1).Nonempty := by
    by_contra h0
    refine right_ne_zero_of_mul hz ?_
    simp [countMatrix, Set.not_nonempty_iff_eq_empty.1 h0]
  obtain ⟨S, -, hS⟩ :=
    CodeDarts.exists_polygon hc hgood.faces z.2 w.2 hgood.jumps hD.1 hD.2.1 hD.2.2
  obtain ⟨⟨c, σ⟩, hσ, -⟩ := existsUnique_tuple z.2
  obtain ⟨⟨d, τ⟩, hτ, -⟩ := existsUnique_tuple w.2
  rw [hsg z c σ hσ, hsg w d τ hτ,
    sign_ne_of_isEmptyPolygon hc hgood.faces hs z.2 w.2 hS hσ hτ, neg_neg]

end Cube

/-! ### Resolved strips -/

/-- Deleting crossings keeps an orientation. -/
theorem IsEndOrientation.deleteEdge {hc : IsDartCode edge circ} {s : Fin m × ZMod 4 → ℤˣ}
    (hs : IsEndOrientation edge s) {m' : ℕ} (e : Fin m' → Fin m)
    (hR : MeetsCircles circ (Set.range e)) :
    IsEndOrientation (Gadget.deleteEdge e hR (hc := hc)) (s ∘ liftDart e) := by
  refine ⟨fun d => ?_, fun p j => hs.neg_opposite (e p) j⟩
  show s (_, _) = -s (liftDart e d)
  rw [Gadget.lift_deleteEdge, Gadget.far, hs.neg_edge, Gadget.last, hs.apply_east_iterate]
  rfl

/-- The signed count of the generators at kept crossings is the determinant there. -/
theorem det_crossingMatrix_comp {ε : Fin m → ℤˣ} {sg : Gen circ → ℤˣ}
    (hsg : ∀ (x : Gen circ) (c : Fin g → Fin m) (σ : Equiv.Perm (Fin g)),
      (∀ i, c i ∈ x.1 ∧ circ (c i, true) = i ∧ circ (c i, false) = σ i) →
        sg x = Equiv.Perm.sign σ * ∏ p ∈ x.1, ε p)
    {m' : ℕ} {e : Fin m' → Fin m} (he : Injective e) :
    (crossingMatrix (fun p => circ (e p.1, p.2)) (ε ∘ e)).det =
      ∑ x ∈ univ.map ⟨liftGen he, Gadget.liftGen_injective he⟩, (sg x : ℤ) := by
  classical
  obtain ⟨sg', hsg', hdet⟩ := exists_generatorSign (fun p => circ (e p.1, p.2)) (ε ∘ e)
  rw [hdet, sum_map]
  refine sum_congr rfl fun x _ => ?_
  obtain ⟨⟨c, σ⟩, hσ, -⟩ := existsUnique_tuple x.2
  rw [Embedding.coeFn_mk, hsg' x c σ hσ, hsg (liftGen he x) (e ∘ c) σ
    fun i => ⟨mem_image_of_mem e (hσ i).1, (hσ i).2⟩]
  congr 2
  exact (prod_image he.injOn).symm

/-! ### The cover of a trivial link of two components -/

/-- The first homology of a double cover of a trivial link of two components is infinite. -/
theorem natCard_abelianization_eq_zero_of_unlink
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}
    {R : PD} {o : R.Orientation} (hR : R.IsDiagramOfSphere o K)
    (hK : K.IsotopicB (Knot.unlink 2).toSphere) {Y : Type*} [TopologicalSpace Y]
    {π : Y → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hπ : IsDoubleBranchedCover π K.carrier) (y₀ : Y) :
    Nat.card (Additive (Abelianization (FundamentalGroup Y y₀))) = 0 := by
  obtain ⟨n, w, L', hRL, hQ, -, hiso⟩ :=
    Knot.Link.exists_closureDiagram_addEquiv_abelianization two_pos hR hπ
  obtain ⟨E⟩ := hiso y₀
  set x : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
  have hV : LinkPoly.jonesAt x R o = 0 := by
    rw [← LinkPoly.eval₂_jones_eq_jonesAt,
      LinkPoly.jones_of_isDiagramOf_unlink (hR.isDiagramOf hK)]
    simp [x, Complex.inv_I]
  have h := LinkPoly.norm_jonesAt_closureDiagram_of_sq_eq_neg_one w x Complex.I_sq
  rw [← LinkPoly.jonesAt_eq_of_isDiagramOf x hRL hQ, hV, norm_zero, eq_comm, Nat.cast_eq_zero,
    Int.natAbs_eq_zero] at h
  have := (Burau.natCard_quotient_colouringRelations _).2 h
  rw [Nat.card_congr E.toEquiv, Nat.card_eq_zero_of_infinite]

variable {D : PD} {hc : IsDartCode edge circ} {o : D.Crossing → Fin m × ZMod 4}
  {L k N : D.Crossing → ℕ}

/-- **The signs of the cube.**  On a code that carries the resolutions of a diagram the generators
have signs that the differential in the changed basis changes, and their signed count vanishes on
the generators at the resolutions that present a trivial link of two components. -/
theorem CarriesResolutions.exists_cubeSign (hC : CarriesResolutions D hc P o L k N) :
    ∃ ε : Gen circ → ℤˣ,
      (∀ x y, cubeMatrix hC.strip hC.dist x y ≠ 0 → ε y ≠ ε x) ∧
      ∀ (S : Finset D.Crossing) (s : D.State) (R : PD),
        D.IsResolution (fun c => if c ∈ S then some (s c) else none) R →
      ∀ (o' : R.Orientation)
        (Lk : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2),
        R.IsDiagramOfSphere o' Lk → Lk.IsotopicB (Knot.unlink 2).toSphere →
          ∑ᶠ x ∈ cubePos hC.strip ⁻¹' {v | ∀ j ∈ S, v j = s j}, (ε x : ℤ) = 0 := by
  classical
  obtain ⟨t, ht⟩ := exists_endOrientation_of_isDartCode hc
  obtain ⟨sg, hsg, -⟩ := exists_generatorSign circ (crossingSign t)
  refine ⟨sg, fun x y hxy => ?_, fun S s R hR o' Lk hLk hU => ?_⟩
  · rw [eq_neg_of_cubeMatrix_ne_zero hC.strip hC.dist ht hsg hC.rigid hxy]
    exact fun h => units_ne_neg_self (sg x) h.symm
  obtain ⟨m', e, he, hr⟩ : ∃ (m' : ℕ) (e : Fin m' → Fin m), Injective e ∧
      Set.range e = keptSet hc o L k S s :=
    ⟨_, Subtype.val ∘ (Fintype.equivFin (keptSet hc o L k S s)).symm,
      Subtype.val_injective.comp (Equiv.injective _),
      by rw [EquivLike.range_comp, Subtype.range_coe]⟩
  have hK : MeetsCircles circ (Set.range e) := hr ▸ hC.meets S s
  obtain ⟨Y, _, _, π, hπ, H₁, H₂, a, b, w, hd, hcode⟩ :=
    hC.cover S s R hR o' Lk hLk e he hK hr
  obtain ⟨t', ht', hcard⟩ := exists_endOrientation_natCard_eq hd hcode
  obtain ⟨x₀, -⟩ := hd.isHeegaardSplitting.inter_nonempty
  have h0 := (hcard x₀).symm.trans (natCard_abelianization_eq_zero_of_unlink hLk hU hπ x₀)
  rw [Int.natAbs_eq_zero, det_crossingMatrix_eq_zero_iff (Gadget.isDartCode_deleteEdge e hK he) ht'
    (ht.deleteEdge e hK)] at h0
  have hsum := (det_crossingMatrix_comp hsg he).symm.trans h0
  refine Eq.trans ?_ hsum
  refine Eq.trans (congrArg (fun T : Set (Gen circ) => ∑ᶠ x ∈ T, (sg x : ℤ)) (Set.ext fun x => ?_))
    (finsum_mem_coe_finset _ _)
  rw [Set.mem_preimage, Set.mem_ofPred_eq, ← Gadget.subset_keptSet_iff hC.strip, ← hr,
    ← Gadget.mem_range_liftGen he]
  simp

end FloerAnalysis.BDC
