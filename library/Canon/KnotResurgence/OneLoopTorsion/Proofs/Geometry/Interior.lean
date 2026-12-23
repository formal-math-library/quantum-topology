/-
The space of an ideal triangulation without its truncation triangles.
-/
import Canon.Bridge.Proofs.TuraevViro.FigureEightTruncation
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Geometry.Placement
import Canon.Lemmas.SpineCalculus.CuspTorus
import Canon.Lemmas.ThreeDIndex.Gluing
import Mathlib.Topology.CompactOpen

/-!
# The interior of an ideal triangulation

Moving the weights of a point towards the corner where one of them exceeds one half stretches the
truncated tetrahedra without their truncation triangles onto the tetrahedra without their
vertices.  So the complement of the cusp tori is the space of ideal tetrahedra glued along their
faces, and the space retracts into this complement by a homotopy that leaves it there and fixes
every point with all weights at most one half.

## Main results

* `SpineCalculus.gluedInteriorHomeomorph`: the complement of the cusp tori as glued ideal
  tetrahedra.
* `SpineCalculus.pushInward`: the homotopy.
* `SpineCalculus.interiorHom`: the homomorphism of fundamental groups it gives.
-/

noncomputable section

open Set Topology TuraevViro Canon Canon.IdealTetrahedron
open Canon.UpperHalfSpace3.FigureEight (reweigh cornerShare reweigh_comp reweigh_eq_zero
  reweigh_mem reweigh_reweigh reweigh_of_le_half reweigh_of_half_lt le_half_of_half_lt)
open scoped MatrixGroups unitInterval

namespace SpineCalculus

open GluedTetrahedra

/-! ### Weights moved linearly -/

/-- The weight `t` moved away from one half by the factor `1 + κ`. -/
def cornerScale (κ t : ℝ) : ℝ :=
  t + κ * (t - 1 / 2)

/-- The share moved to a corner is continuous in the weight and the factor, away from weight
one. -/
theorem cornerShare_cornerScale (κ t : ℝ) :
    cornerShare (cornerScale κ) t = κ * (max 0 (t - 1 / 2) / (1 - t)) := by
  unfold cornerShare cornerScale
  split_ifs with h
  · rw [max_eq_right (by linarith)]
    ring
  · rw [max_eq_left (by linarith), zero_div, mul_zero]

/-- Moving weights is continuous in the weights and the factor. -/
theorem continuousOn_reweigh :
    ContinuousOn (fun q : ℝ × (Fin 4 → ℝ) => reweigh (cornerScale q.1) q.2)
      {q | ∀ k, q.2 k ≠ 1} := by
  refine continuousOn_pi.2 fun j => ?_
  simp only [reweigh, cornerShare_cornerScale]
  have hk : ∀ k, ContinuousOn (fun q : ℝ × (Fin 4 → ℝ) => q.1 * (max 0 (q.2 k - 1 / 2) /
      (1 - q.2 k))) {q | ∀ k, q.2 k ≠ 1} := fun k =>
    continuous_fst.continuousOn.mul <| ContinuousOn.div (Continuous.continuousOn (by fun_prop))
      (Continuous.continuousOn (by fun_prop)) fun q hq => sub_ne_zero.2 (Ne.symm (hq k))
  exact ((Continuous.continuousOn (by fun_prop : Continuous fun q : ℝ × (Fin 4 → ℝ) => q.2 j)).mul
    (continuousOn_const.sub (continuousOn_finsetSum _ fun k _ => hk k))).add (hk j)

/-- The factor zero moves nothing. -/
theorem reweigh_cornerScale_zero (x : Fin 4 → ℝ) : reweigh (cornerScale 0) x = x := by
  funext j
  simp [reweigh, cornerShare_cornerScale]

/-- Moved weights stay weights, with a bound above one half. -/
theorem reweigh_cornerScale_mem {κ b : ℝ} (hκ : -1 < κ) (hb : 1 / 2 ≤ b) (hb1 : b ≤ 1)
    {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) (hx1 : ∀ k, x k ≠ 1)
    (hle : ∀ k, 1 / 2 < x k → cornerScale κ (x k) ≤ b) :
    reweigh (cornerScale κ) x ∈ stdSimplex ℝ (Fin 4) ∧ ∀ j, reweigh (cornerScale κ) x j ≤ b := by
  refine reweigh_mem hb hx hx1 fun k hk => ⟨?_, le_min (hle k hk) ((hle k hk).trans hb1)⟩
  unfold cornerScale
  nlinarith

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-! ### Points of the space -/

variable (T) in
/-- The point of the space of a point of a truncated tetrahedron. -/
def spacePoint (p : Σ t : T.Tet, truncatedTetrahedron (T.ideal t)) : M :=
  T.homeo (Quot.mk _ p)

/-- The points of the truncated tetrahedra cover the space as a quotient. -/
theorem isQuotientMap_spacePoint : IsQuotientMap (spacePoint T) :=
  T.homeo.isQuotientMap.comp isQuotientMap_quot_mk

/-- A point of a tetrahedron with all vertices ideal has no weight one. -/
theorem weight_ne_one (h : T.IsOrientedIdeal) (p : Σ t : T.Tet, truncatedTetrahedron (T.ideal t))
    (k : Fin 4) : (p.2 : Fin 4 → ℝ) k ≠ 1 :=
  fun e => absurd (e ▸ p.2.2.2 k (h.1 _ k)) (by norm_num)

/-- A point is on a truncation triangle or on none, in all tetrahedra glued there. -/
theorem exists_eq_two_thirds_iff {p q : Σ t : T.Tet, truncatedTetrahedron (T.ideal t)}
    (hpq : GlueStep T.side T.perm T.ideal p q) :
    (∃ a, (p.2 : Fin 4 → ℝ) a = 2 / 3) ↔ ∃ a, (q.2 : Fin 4 → ℝ) a = 2 / 3 := by
  obtain ⟨f, -, -, -, hq⟩ := hpq
  simp only [hq, Function.comp_apply]
  exact ⟨fun ⟨a, ha⟩ => ⟨T.perm f a, by simpa using ha⟩, fun ⟨a, ha⟩ => ⟨_, ha⟩⟩

/-- The cusp tori are the points with a weight two thirds. -/
theorem spacePoint_mem_iff (h : T.IsOrientedIdeal)
    (p : Σ t : T.Tet, truncatedTetrahedron (T.ideal t)) :
    spacePoint T p ∈ (⋃ h, T.cuspTorus h)ᶜ ↔ ∀ a, (p.2 : Fin 4 → ℝ) a < 2 / 3 := by
  have hle : ∀ a, (p.2 : Fin 4 → ℝ) a ≤ 2 / 3 := fun a => p.2.2.2 a (h.1 _ a)
  simp only [mem_compl_iff, mem_iUnion, mem_cuspTorus_iff]
  constructor
  · exact fun hn a => (hle a).lt_of_ne fun e => hn ⟨_, p.1, p.2, a, h.1 _ a, rfl, e, rfl⟩
  · rintro hall ⟨-, t, r, a, -, -, hr, he⟩
    have := congrArg (Quot.lift (fun q : Σ t : T.Tet, truncatedTetrahedron (T.ideal t) =>
      ∃ a, (q.2 : Fin 4 → ℝ) a = 2 / 3) fun _ _ hq => propext (exists_eq_two_thirds_iff hq))
      (T.homeo.injective he)
    obtain ⟨b, hb⟩ := (Eq.to_iff this).1 ⟨a, hr⟩
    exact (hall b).ne hb

/-- The complement of the cusp tori is open. -/
theorem isOpen_interior (h : T.IsOrientedIdeal) : IsOpen (⋃ h, T.cuspTorus h)ᶜ := by
  rw [← isQuotientMap_spacePoint.isOpen_preimage,
    show spacePoint T ⁻¹' (⋃ h, T.cuspTorus h)ᶜ =
      ⋂ a, {p | (p.2 : Fin 4 → ℝ) a < 2 / 3} by ext p; simpa using spacePoint_mem_iff h p]
  refine isOpen_iInter_of_finite fun a => isOpen_lt ?_ continuous_const
  exact continuous_sigma fun t => (continuous_apply a).comp continuous_subtype_val

/-- A point of an ideal tetrahedron in its truncated tetrahedron. -/
def shrunkPoint (u : IdealGluing.WeightedPoint T.Tet) :
    Σ t : T.Tet, truncatedTetrahedron (T.ideal t) :=
  ⟨u.1.1, reweigh (cornerScale (-2 / 3)) u.1.2, by
    have hu := u.2
    have := reweigh_cornerScale_mem (κ := -2 / 3) (b := 2 / 3) (by norm_num) (by norm_num)
      (by norm_num) hu.1 hu.2 fun k hk => by
        have := hu.1.1
        have hle : u.1.2 k ≤ 1 := hu.1.2 ▸ Finset.single_le_sum (fun l _ => hu.1.1 l)
          (Finset.mem_univ k)
        unfold cornerScale
        linarith
    exact ⟨this.1, fun a _ => this.2 a⟩⟩

/-- The shrunk points are off the truncation triangles. -/
theorem shrunkPoint_lt (u : IdealGluing.WeightedPoint T.Tet) (a : Fin 4) :
    ((shrunkPoint u).2 : Fin 4 → ℝ) a < 2 / 3 := by
  show reweigh (cornerScale (-2 / 3)) u.1.2 a < 2 / 3
  have hu := u.2
  by_cases h : ∀ j, u.1.2 j ≤ 1 / 2
  · rw [reweigh_of_le_half h]
    linarith [h a]
  push Not at h
  obtain ⟨k, hk⟩ := h
  have hle : u.1.2 k < 1 := lt_of_le_of_ne (hu.1.2 ▸ Finset.single_le_sum (fun l _ => hu.1.1 l)
    (Finset.mem_univ k)) (hu.2 k)
  have hlo : cornerScale (-2 / 3) (u.1.2 k) < 2 / 3 := by unfold cornerScale; linarith
  have hhi : 1 / 2 < cornerScale (-2 / 3) (u.1.2 k) := by unfold cornerScale; linarith
  rw [reweigh_of_half_lt _ hu.1 hk (hu.2 k)]
  split_ifs with ha
  · exact hlo
  · have h1 : u.1.2 a ≤ 1 - u.1.2 k := by
      have := Finset.add_le_sum (f := u.1.2) (s := Finset.univ) (fun l _ => hu.1.1 l)
        (Finset.mem_univ a) (Finset.mem_univ k) ha
      rw [hu.1.2] at this
      linarith
    calc u.1.2 a * ((1 - cornerScale (-2 / 3) (u.1.2 k)) / (1 - u.1.2 k))
        ≤ (1 - u.1.2 k) * ((1 - cornerScale (-2 / 3) (u.1.2 k)) / (1 - u.1.2 k)) :=
          mul_le_mul_of_nonneg_right h1 (div_nonneg (by linarith) (by linarith))
      _ = 1 - cornerScale (-2 / 3) (u.1.2 k) := mul_div_cancel₀ _ (by linarith)
      _ < 2 / 3 := by linarith

/-- Shrinking is continuous. -/
theorem continuous_shrunkPoint [TopologicalSpace T.Tet] [DiscreteTopology T.Tet] :
    Continuous (shrunkPoint (T := T)) := by
  have hi : Continuous fun r : IdealGluing.WeightedPoint T.Tet => r.1.1 :=
    continuous_fst.comp continuous_subtype_val
  refine continuous_iff_continuousAt.2 fun q => ?_
  have hev : ∀ᶠ r : IdealGluing.WeightedPoint T.Tet in 𝓝 q, r.1.1 = q.1.1 :=
    ((isOpen_discrete ({q.1.1} : Set T.Tet)).preimage hi).mem_nhds rfl
  let U : Set (IdealGluing.WeightedPoint T.Tet) := {r | r.1.1 = q.1.1}
  have hU : IsOpen U := (isOpen_discrete ({q.1.1} : Set T.Tet)).preimage hi
  refine (ContinuousOn.continuousAt ?_ (hU.mem_nhds rfl))
  rw [continuousOn_iff_continuous_domRestrict]
  have e : U.domRestrict (shrunkPoint (T := T)) = Sigma.mk q.1.1 ∘ fun r : U =>
      (⟨reweigh (cornerScale (-2 / 3)) r.1.1.2,
        (r.2 : r.1.1.1 = q.1.1) ▸ (shrunkPoint r.1).2.2⟩ :
          truncatedTetrahedron (T.ideal q.1.1)) := by
    funext r
    obtain ⟨⟨⟨t, u⟩, hu⟩, rfl : t = q.1.1⟩ := r
    rfl
  rw [e]
  refine continuous_sigmaMk.comp (Continuous.subtype_mk ?_ _)
  exact continuousOn_reweigh.comp_continuous (continuous_const.prodMk
    (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))) fun r => r.1.2.2

/-- A point off the truncation triangles as a point of an ideal tetrahedron. -/
def stretchedPoint (p : Σ t : T.Tet, truncatedTetrahedron (T.ideal t))
    (hp : ∀ a, (p.2 : Fin 4 → ℝ) a < 2 / 3) : IdealGluing.WeightedPoint T.Tet :=
  ⟨(p.1, reweigh (cornerScale 2) p.2), by
    have := reweigh_mem (c := cornerScale 2) (b := 1) (by norm_num) p.2.2.1
      (fun k e => absurd (e ▸ hp k) (by norm_num)) fun k hk => by
        have := hp k
        unfold cornerScale
        exact ⟨by linarith, le_min (by linarith) (by linarith)⟩
    refine ⟨this.1, fun k hk => ?_⟩
    change reweigh (cornerScale 2) p.2 k = 1 at hk
    by_cases h : ∀ j, (p.2 : Fin 4 → ℝ) j ≤ 1 / 2
    · rw [reweigh_of_le_half h] at hk
      exact absurd (hk ▸ h k) (by norm_num)
    push Not at h
    obtain ⟨i, hi⟩ := h
    have hval := reweigh_of_half_lt (cornerScale 2) p.2.2.1 hi
        (fun e => absurd (e ▸ hp i) (by norm_num))
    have hci : cornerScale 2 ((p.2 : Fin 4 → ℝ) i) < 1 := by
      have := hp i
      unfold cornerScale
      linarith
    have hci' : 1 / 2 < cornerScale 2 ((p.2 : Fin 4 → ℝ) i) := by unfold cornerScale; linarith
    by_cases hki : k = i
    · subst hki
      rw [hval, if_pos rfl] at hk
      linarith
    · have hi' : reweigh (cornerScale 2) p.2 i = cornerScale 2 ((p.2 : Fin 4 → ℝ) i) := by
        rw [hval, if_pos rfl]
      have := le_half_of_half_lt this.1 (hi'.symm ▸ hci') hki
      linarith⟩

/-- Shrinking undoes stretching. -/
theorem shrunkPoint_stretchedPoint (p : Σ t : T.Tet, truncatedTetrahedron (T.ideal t))
    (hp : ∀ a, (p.2 : Fin 4 → ℝ) a < 2 / 3) : shrunkPoint (stretchedPoint p hp) = p := by
  obtain ⟨t, x, hx⟩ := p
  refine congrArg (Sigma.mk t) (Subtype.ext ?_)
  refine reweigh_reweigh hx.1 (fun k e => ?_) fun k hk => ?_
  · have : x k < 2 / 3 := hp k
    linarith
  have : x k < 2 / 3 := hp k
  unfold cornerScale
  exact ⟨by linarith, by linarith, by ring⟩

/-- Stretching undoes shrinking. -/
theorem stretchedPoint_shrunkPoint (u : IdealGluing.WeightedPoint T.Tet) :
    stretchedPoint (shrunkPoint u) (shrunkPoint_lt u) = u := by
  refine Subtype.ext (Prod.ext rfl ?_)
  refine reweigh_reweigh u.2.1 u.2.2 fun k hk => ?_
  have hle : u.1.2 k ≤ 1 := u.2.1.2 ▸ Finset.single_le_sum (fun l _ => u.2.1.1 l)
    (Finset.mem_univ k)
  unfold cornerScale
  exact ⟨by linarith, by linarith, by ring⟩

variable {z : T.Tet → ℂ} {g : T.Tet → SL(2, ℂ)} {c : T.Tet → Fin 4 → ℂ}

/-- Glued ideal points are glued in the space. -/
theorem spacePoint_shrunkPoint_eq {u u' : IdealGluing.WeightedPoint T.Tet}
    (h : (idealGluing T z g c).Glue u u') :
    spacePoint T (shrunkPoint u) = spacePoint T (shrunkPoint u') := by
  obtain ⟨a, ha, he⟩ := h
  obtain ⟨⟨t, x⟩, hx⟩ := u
  obtain ⟨⟨t', x'⟩, hx'⟩ := u'
  change (t', x') = ((T.neighbourSide t a).1, x ∘ (T.gluingPerm t a).symm) at he
  obtain ⟨⟨f, b⟩, hf⟩ : ∃ q, T.side q = (t, a) := T.side.surjective (t, a)
  obtain rfl : t = (T.side (f, b)).1 := (congrArg Prod.fst hf).symm
  obtain rfl : a = (T.side (f, b)).2 := (congrArg Prod.snd hf).symm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  refine congrArg T.homeo ?_
  cases b with
  | false =>
    refine Quot.sound ⟨f, rfl, reweigh_eq_zero ha, ?_, ?_⟩
    · exact congrArg Prod.fst (neighbourSide_side_false T f)
    · show reweigh _ (x ∘ (T.gluingPerm (T.side (f, false)).1 (T.side (f, false)).2).symm) =
        reweigh _ x ∘ _
      rw [gluingPerm_side_false, reweigh_comp]
  | true =>
    refine (Quot.sound ⟨f, ?_, ?_, rfl, ?_⟩).symm
    · exact congrArg Prod.fst (neighbourSide_side_true T f)
    · refine reweigh_eq_zero ?_
      show x ((T.gluingPerm (T.side (f, true)).1 (T.side (f, true)).2).symm _) = 0
      rw [gluingPerm_side_true, Equiv.symm_symm, T.perm_apex]
      exact ha
    · show reweigh _ x =
        reweigh _ (x ∘ (T.gluingPerm (T.side (f, true)).1 (T.side (f, true)).2).symm) ∘ _
      rw [← reweigh_comp, gluingPerm_side_true, Equiv.symm_symm, Function.comp_assoc,
        Equiv.self_comp_symm, Function.comp_id]

/-- Points glued in the space are glued ideal points. -/
theorem eqvGen_glue_of_spacePoint_eq {u u' : IdealGluing.WeightedPoint T.Tet}
    (h : spacePoint T (shrunkPoint u) = spacePoint T (shrunkPoint u')) :
    Relation.EqvGen (idealGluing T z g c).Glue u u' := by
  classical
  let ψ : (Σ t : T.Tet, truncatedTetrahedron (T.ideal t)) →
      Option (Quot (idealGluing T z g c).Glue) := fun p =>
    if hp : ∀ a, (p.2 : Fin 4 → ℝ) a < 2 / 3 then some (Quot.mk _ (stretchedPoint p hp)) else none
  have hψ : ∀ p q, GlueStep T.side T.perm T.ideal p q → ψ p = ψ q := by
    rintro ⟨t, x⟩ ⟨t', x'⟩ ⟨f, ht, hp0, ht', hq⟩
    obtain rfl : t = (T.side (f, false)).1 := ht
    obtain rfl : t' = (T.side (f, true)).1 := ht'
    change x.1 _ = 0 at hp0
    have hiff : (∀ a, x.1 a < 2 / 3) ↔ ∀ a, x'.1 a < 2 / 3 := by
      rw [hq]
      exact ⟨fun hx a => hx _, fun hx a => by simpa using hx (T.perm f a)⟩
    by_cases hp : ∀ a, x.1 a < 2 / 3
    · simp only [ψ]
      rw [dif_pos hp, dif_pos (hiff.1 hp)]
      refine congrArg some (Quot.sound ⟨_, reweigh_eq_zero hp0, Prod.ext ?_ ?_⟩)
      · exact (congrArg Prod.fst (neighbourSide_side_false T f)).symm
      · show reweigh _ x'.1 = reweigh _ x.1 ∘ _
        rw [← reweigh_comp, hq]
        exact congrArg (fun (τ : Equiv.Perm (Fin 4)) => reweigh _ (x.1 ∘ τ.symm))
          (gluingPerm_side_false T f).symm
    · simp only [ψ]
      rw [dif_neg hp, dif_neg (hiff.not.1 hp)]
  have := congrArg (Quot.lift ψ hψ) (T.homeo.injective h)
  change ψ (shrunkPoint u) = ψ (shrunkPoint u') at this
  simp only [ψ, dif_pos (shrunkPoint_lt u), dif_pos (shrunkPoint_lt u'), Option.some.injEq,
    stretchedPoint_shrunkPoint] at this
  exact Quot.eqvGen_exact this

/-- The point of the complement of the cusp tori at a point of an ideal tetrahedron. -/
def interiorPoint (h : T.IsOrientedIdeal) (u : IdealGluing.WeightedPoint T.Tet) :
    ↥(⋃ h, T.cuspTorus h)ᶜ :=
  ⟨spacePoint T (shrunkPoint u), (spacePoint_mem_iff h _).2 (shrunkPoint_lt u)⟩

/-- The ideal tetrahedra cover the complement of the cusp tori as a quotient. -/
theorem isQuotientMap_interiorPoint [TopologicalSpace T.Tet] [DiscreteTopology T.Tet]
    (h : T.IsOrientedIdeal) : IsQuotientMap (interiorPoint h) := by
  have hcont : Continuous (interiorPoint h) :=
    (isQuotientMap_spacePoint.continuous.comp continuous_shrunkPoint).subtype_mk _
  set Y := spacePoint T ⁻¹' (⋃ h, T.cuspTorus h)ᶜ
  let e : Y → IdealGluing.WeightedPoint T.Tet := fun p =>
    stretchedPoint p.1 ((spacePoint_mem_iff h p.1).1 p.2)
  have he : Continuous e := by
    refine Continuous.subtype_mk (((continuous_sigma fun t => continuous_const).comp
      continuous_subtype_val).prodMk ?_) _
    exact continuousOn_reweigh.comp_continuous (continuous_const.prodMk
      ((continuous_sigma (f := fun p : Σ t : T.Tet, truncatedTetrahedron (T.ideal t) => p.2.1)
        fun t => continuous_subtype_val).comp continuous_subtype_val))
      fun p => weight_ne_one h p.1
  refine IsQuotientMap.of_comp he hcont ?_
  convert isQuotientMap_spacePoint.restrictPreimage_isOpen (isOpen_interior h) using 1
  funext p
  exact Subtype.ext (congrArg (spacePoint T) (shrunkPoint_stretchedPoint _ _))

/-- **The complement of the cusp tori** is the space of ideal tetrahedra glued along their
faces. -/
def gluedInteriorHomeomorph [TopologicalSpace T.Tet] [DiscreteTopology T.Tet]
    (h : T.IsOrientedIdeal) (z : T.Tet → ℂ) (g : T.Tet → SL(2, ℂ)) (c : T.Tet → Fin 4 → ℂ) :
    Quot (idealGluing T z g c).Glue ≃ₜ ↥(⋃ h, T.cuspTorus h)ᶜ :=
  let f : Quot (idealGluing T z g c).Glue → ↥(⋃ h, T.cuspTorus h)ᶜ :=
    Quot.lift (interiorPoint h) fun _ _ he => Subtype.ext (spacePoint_shrunkPoint_eq he)
  have hbij : Function.Bijective f := ⟨by
    rintro ⟨u⟩ ⟨u'⟩ he
    exact Quot.eqvGen_sound (eqvGen_glue_of_spacePoint_eq (congrArg Subtype.val he)),
    fun x => by
      obtain ⟨u, hu⟩ := (isQuotientMap_interiorPoint h).surjective x
      exact ⟨Quot.mk _ u, hu⟩⟩
  { toEquiv := Equiv.ofBijective f hbij
    continuous_toFun := continuous_quot_lift _ (isQuotientMap_interiorPoint h).continuous
    continuous_invFun := by
      refine (isQuotientMap_interiorPoint h).continuous_iff.2 ?_
      convert continuous_quot_mk using 1
      funext u
      exact (Equiv.ofBijective f hbij).symm_apply_apply (Quot.mk _ u) }

/-! ### Pushing inward -/

/-- The weights of a point moved inward at time `s`. -/
def inwardPoint (h : T.IsOrientedIdeal) (s : I)
    (p : Σ t : T.Tet, truncatedTetrahedron (T.ideal t)) :
    Σ t : T.Tet, truncatedTetrahedron (T.ideal t) :=
  ⟨p.1, reweigh (cornerScale (-(s : ℝ) / 2)) p.2, by
    have h1 := s.2.2
    have := reweigh_cornerScale_mem (κ := -(s : ℝ) / 2) (b := 2 / 3) (by linarith) (by norm_num)
      (by norm_num) p.2.2.1 (weight_ne_one h p) fun k hk => by
        have := p.2.2.2 k (h.1 _ k)
        have := s.2.1
        unfold cornerScale
        nlinarith
    exact ⟨this.1, fun a _ => this.2 a⟩⟩

/-- Moving inward respects the gluing. -/
theorem inwardPoint_glueStep (h : T.IsOrientedIdeal) (s : I)
    {p q : Σ t : T.Tet, truncatedTetrahedron (T.ideal t)}
    (hpq : GlueStep T.side T.perm T.ideal p q) :
    GlueStep T.side T.perm T.ideal (inwardPoint h s p) (inwardPoint h s q) := by
  obtain ⟨f, hp, hp0, hq, hqx⟩ := hpq
  exact ⟨f, hp, reweigh_eq_zero hp0, hq, (congrArg (reweigh _) hqx).trans (reweigh_comp _ _ _)⟩

/-- The **homotopy** that moves the space inward, into the complement of the cusp tori. -/
def pushInward (h : T.IsOrientedIdeal) : C(I × M, M) where
  toFun q := T.homeo (Quot.map (inwardPoint h q.1) (fun _ _ => inwardPoint_glueStep h q.1)
    (T.homeo.symm q.2))
  continuous_toFun := by
    refine (isQuotientMap_spacePoint (T := T)).continuous_lift_prod_right ?_
    let f : (Σ t : T.Tet, truncatedTetrahedron (T.ideal t) × I) → M := fun q =>
      spacePoint T (inwardPoint h q.2.2 ⟨q.1, q.2.1⟩)
    have hf : Continuous f := by
      refine isQuotientMap_spacePoint.continuous.comp (continuous_sigma fun t => ?_)
      have hc : Continuous fun q : truncatedTetrahedron (T.ideal t) × I =>
          reweigh (cornerScale (-(q.2 : ℝ) / 2)) q.1 :=
        continuousOn_reweigh.comp_continuous ((Continuous.div_const
          (continuous_subtype_val.comp continuous_snd).neg 2).prodMk
          (continuous_subtype_val.comp continuous_fst)) fun q => weight_ne_one h ⟨t, q.1⟩
      have hm : ∀ q : truncatedTetrahedron (T.ideal t) × I,
          reweigh (cornerScale (-(q.2 : ℝ) / 2)) q.1 ∈ truncatedTetrahedron (T.ideal t) :=
        fun q => (inwardPoint h q.2 ⟨t, q.1⟩).2.2
      exact continuous_sigmaMk.comp (hc.subtype_mk hm)
    convert (hf.comp Homeomorph.sigmaProdDistrib.continuous).comp continuous_swap using 1
    funext q
    exact congrArg (fun y => T.homeo (Quot.map (inwardPoint h q.1)
      (fun _ _ => inwardPoint_glueStep h q.1) y)) (T.homeo.symm_apply_apply _)

/-- The value of the homotopy at a point of a tetrahedron. -/
theorem pushInward_spacePoint (h : T.IsOrientedIdeal) (s : I)
    (p : Σ t : T.Tet, truncatedTetrahedron (T.ideal t)) :
    pushInward h (s, spacePoint T p) = spacePoint T (inwardPoint h s p) := by
  exact congrArg (fun y => T.homeo (Quot.map (inwardPoint h s)
    (fun _ _ => inwardPoint_glueStep h s) y)) (T.homeo.symm_apply_apply _)

/-- The homotopy starts at the identity. -/
theorem pushInward_zero (h : T.IsOrientedIdeal) (x : M) : pushInward h (0, x) = x := by
  obtain ⟨p, rfl⟩ := (isQuotientMap_spacePoint (T := T)).surjective x
  rw [pushInward_spacePoint]
  refine congrArg (spacePoint T) (congrArg (Sigma.mk p.1) (Subtype.ext ?_))
  simp [reweigh_cornerScale_zero]

/-- Points with weights at most one half stay. -/
theorem pushInward_of_le_half (h : T.IsOrientedIdeal) (s : I)
    (p : Σ t : T.Tet, truncatedTetrahedron (T.ideal t)) (hp : ∀ a, (p.2 : Fin 4 → ℝ) a ≤ 1 / 2) :
    pushInward h (s, spacePoint T p) = spacePoint T p := by
  rw [pushInward_spacePoint]
  exact congrArg (spacePoint T) (congrArg (Sigma.mk p.1) (Subtype.ext (reweigh_of_le_half hp)))

/-- The complement of the cusp tori stays in itself, and at the end everything lies there. -/
theorem pushInward_mem (h : T.IsOrientedIdeal) (s : I) (x : M)
    (hx : s = 1 ∨ x ∈ (⋃ h, T.cuspTorus h)ᶜ) :
    pushInward h (s, x) ∈ (⋃ h, T.cuspTorus h)ᶜ := by
  obtain ⟨p, rfl⟩ := (isQuotientMap_spacePoint (T := T)).surjective x
  rw [pushInward_spacePoint, spacePoint_mem_iff h]
  obtain ⟨b, hb, hb', hle⟩ : ∃ b, 1 / 2 ≤ b ∧ b < 2 / 3 ∧ ∀ k, 1 / 2 < (p.2 : Fin 4 → ℝ) k →
      cornerScale (-(s : ℝ) / 2) ((p.2 : Fin 4 → ℝ) k) ≤ b := by
    rcases hx with rfl | hx
    · refine ⟨7 / 12, by norm_num, by norm_num, fun k hk => ?_⟩
      have := p.2.2.2 k (h.1 _ k)
      unfold cornerScale
      norm_num
      linarith
    · have hlt := (spacePoint_mem_iff h p).1 hx
      refine ⟨max (1 / 2) (Finset.univ.sup' Finset.univ_nonempty (p.2 : Fin 4 → ℝ)),
        le_max_left _ _, max_lt (by norm_num)
          ((Finset.sup'_lt_iff _).2 fun k _ => hlt k), fun k hk => ?_⟩
      refine le_trans ?_ ((Finset.le_sup' _ (Finset.mem_univ k)).trans (le_max_right _ _))
      have := s.2.1
      unfold cornerScale
      nlinarith
  exact fun a => ((reweigh_cornerScale_mem (by linarith [s.2.2]) hb (by linarith)
    p.2.2.1 (weight_ne_one h p) hle).2 a).trans_lt hb'

/-- The space retracted into the complement of the cusp tori. -/
def retractInterior (h : T.IsOrientedIdeal) : C(M, ↥(⋃ h, T.cuspTorus h)ᶜ) :=
  ⟨fun x => ⟨pushInward h (1, x), pushInward_mem h 1 x (Or.inl rfl)⟩,
    ((pushInward h).continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩

/-- The retraction fixes points that the homotopy fixes. -/
theorem retractInterior_eq (h : T.IsOrientedIdeal) (x : ↥(⋃ h, T.cuspTorus h)ᶜ)
    (hx : ∀ s, pushInward h (s, x.1) = x.1) : retractInterior h x.1 = x :=
  Subtype.ext (hx 1)

/-- A path of the complement with fixed ends is homotopic there to its retraction. -/
theorem homotopic_map_retractInterior (h : T.IsOrientedIdeal) {a b : ↥(⋃ h, T.cuspTorus h)ᶜ}
    (ha : ∀ s, pushInward h (s, a.1) = a.1) (hb : ∀ s, pushInward h (s, b.1) = b.1)
    (γ : Path a b) :
    Path.Homotopic γ (((γ.map continuous_subtype_val).map (retractInterior h).continuous).cast
      (retractInterior_eq h a ha).symm (retractInterior_eq h b hb).symm) := by
  refine ⟨{
    toFun := fun q => ⟨pushInward h (q.1, (γ q.2).1), pushInward_mem h q.1 _ (Or.inr (γ q.2).2)⟩
    continuous_toFun := ((pushInward h).continuous.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp (γ.continuous.comp continuous_snd)))).subtype_mk _
    map_zero_left := fun t => Subtype.ext (pushInward_zero h _)
    map_one_left := fun t => rfl
    prop' := fun s t ht => ?_ }⟩
  rcases ht with rfl | rfl
  · exact Subtype.ext ((congrArg (fun y => pushInward h (s, y))
      (congrArg Subtype.val γ.source)).trans
      ((ha s).trans (congrArg Subtype.val γ.source).symm))
  · exact Subtype.ext ((congrArg (fun y => pushInward h (s, y))
      (congrArg Subtype.val γ.target)).trans
      ((hb s).trans (congrArg Subtype.val γ.target).symm))

/-- The homomorphism to the fundamental group of the complement that the retraction gives. -/
def interiorHom (h : T.IsOrientedIdeal) {a : ↥(⋃ h, T.cuspTorus h)ᶜ}
    (ha : ∀ s, pushInward h (s, a.1) = a.1) :
    FundamentalGroup M a.1 →* FundamentalGroup ↥(⋃ h, T.cuspTorus h)ᶜ a :=
  FundamentalGroup.mapOfEq (retractInterior h) (retractInterior_eq h a ha)

/-- It undoes the inclusion on the loops of the complement. -/
theorem interiorHom_map (h : T.IsOrientedIdeal) {a : ↥(⋃ h, T.cuspTorus h)ᶜ}
    (ha : ∀ s, pushInward h (s, a.1) = a.1) (x : FundamentalGroup ↥(⋃ h, T.cuspTorus h)ᶜ a) :
    interiorHom h ha (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ a x) = x := by
  rw [interiorHom, FundamentalGroup.mapOfEq_apply]
  induction x using Quotient.inductionOn with
  | h γ => exact (Quotient.sound (homotopic_map_retractInterior h ha ha γ)).symm

end SpineCalculus

end
