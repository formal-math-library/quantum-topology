import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ForgetExamples
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ForgetUnder
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ArcCells
import Canon.Lemmas.CobordismLow.Arcs
import Canon.Lemmas.CobordismLow.CurveFraming
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.Zigzag

/-!
# Zigzags of framed arcs are connected

The arcs over a bijection run straight from each point to its image. A zigzag of two bordisms
without circles, built with such arcs, has no circle; from one point to one point it is connected.

## Main definitions

* `CobordismLow.IsStraight A f`: `A` is made of arcs running from each point to its image by `f`.

## Main results

* `CobordismLow.FramedBordism.isStraight_arcs`, `CobordismLow.FramedBordism.isArcs_of_reachesEnds`.
* `CobordismLow.FramedBordism.isPreconnected_zigzagFst`, `isPreconnected_zigzagSnd`: the zigzags of
  one point are connected.
-/

open Set Filter Topology

noncomputable section

namespace CobordismLow

open Canon (BordismPoints MooreBordism BordismAmbient pointTags)
open Canon.MooreBordism (Joins joins_id isArcs_id)

variable {X' Y' Z' : BordismPoints ℤˣ}

/-- A bordism of arcs in which every point of the source runs to its image under `f`, which
covers the target. -/
structure IsStraight (A : MooreBordism X' Y') (f : BordismAmbient → BordismAmbient) : Prop where
  isArcs : A.IsArcs
  joins : ∀ u ∈ X'.toSubmanifold.carrier, A.Joins (0, u) (A.length, f u)
  surjOn : SurjOn f X'.toSubmanifold.carrier Y'.toSubmanifold.carrier

namespace IsStraight

variable {f : BordismAmbient → BordismAmbient}

/-- A straight bordism before one of arcs gives arcs. -/
theorem comp_isArcs {A : MooreBordism X' Y'} (hA : IsStraight A f) {B : MooreBordism Y' Z'}
    (hB : B.IsArcs) : (A.comp B).IsArcs :=
  hA.isArcs.comp hB fun y hy ↦ by
    obtain ⟨u, hu, rfl⟩ := hA.surjOn hy
    exact ⟨(0, u), ((hA.joins u hu).comp_left A.length_nonneg le_rfl B).symm,
      fun h ↦ lt_irrefl _ h.1⟩

/-- A straight bordism after one of arcs whose targets all run on gives arcs. -/
theorem isArcs_comp {A : MooreBordism X' Y'} (hA : A.IsArcs) {B : MooreBordism Y' Z'}
    (hB : IsStraight B f) : (A.comp B).IsArcs :=
  hA.comp hB.isArcs fun y hy ↦ ⟨(B.length + A.length, f y),
    by simpa [Joins] using (hB.joins y hy).comp_right le_rfl B.length_nonneg A,
    fun h ↦ h.2.not_ge (le_of_eq (add_comm _ _))⟩

end IsStraight

variable {a b : BordismPoints ℤˣ} {e : MooreBordism (a.disjUnion b) BordismPoints.empty}

/-- A zigzag on the first object, with straight pieces for the structural bijections, is made of
arcs. -/
theorem isArcs_zigzagFst_of_isStraight {c : MooreBordism BordismPoints.empty (b.disjUnion a)}
    (he : e.IsArcs) (hc : c.IsArcs) (hb : b.toSubmanifold.carrier.Subsingleton)
    {P : MooreBordism a (a.disjUnion BordismPoints.empty)}
    {Q : MooreBordism (a.disjUnion (b.disjUnion a)) ((a.disjUnion b).disjUnion a)}
    {R : MooreBordism (BordismPoints.empty.disjUnion a) a}
    {f g h : BordismAmbient → BordismAmbient}
    (hP : IsStraight P f) (hQ : IsStraight Q g) (hR : IsStraight R h)
    (hf : ∀ x ∈ a.toSubmanifold.carrier, f x = pointTags.left.toFun x)
    (hg : ∀ z ∈ a.toSubmanifold.carrier,
      g (pointTags.right.toFun (pointTags.right.toFun z)) = pointTags.right.toFun z)
    (hh : ∀ z ∈ a.toSubmanifold.carrier, h (pointTags.right.toFun z) = z) :
    (P.comp (((MooreBordism.id a).disjUnion c).comp
      (Q.comp ((e.disjUnion (MooreBordism.id a)).comp R)))).IsArcs := by
  set A := P.comp ((MooreBordism.id a).disjUnion c)
  set L := (e.disjUnion (MooreBordism.id a)).comp R
  set B := Q.comp L
  rw [← MooreBordism.comp_assoc]
  refine (hP.comp_isArcs ((isArcs_id a).disjUnion hc)).comp
    (hQ.comp_isArcs (IsStraight.isArcs_comp (he.disjUnion (isArcs_id a)) hR)) fun y hy ↦ ?_
  have hA : ((MooreBordism.id a).disjUnion c).length = c.length := max_eq_right c.length_nonneg
  have hlen : (A.comp B).length = A.length + B.length := rfl
  have key : ∀ z ∈ a.toSubmanifold.carrier,
      (A.comp B).Joins (A.length, pointTags.right.toFun (pointTags.right.toFun z))
        ((A.comp B).length, z) := by
    intro z hz
    have h₁ := hQ.joins (pointTags.right.toFun (pointTags.right.toFun z))
      (Or.inr ⟨_, Or.inr ⟨z, hz, rfl⟩, rfl⟩)
    have h₂ := ((joins_id hz 0 (e.disjUnion (MooreBordism.id a)).length).disjUnion_right e
      ).comp_left (e.disjUnion (MooreBordism.id a)).length_nonneg le_rfl R
    have h₃ := (hR.joins (pointTags.right.toFun z) (Or.inr ⟨z, hz, rfl⟩)).comp_right le_rfl
      (MooreBordism.length_nonneg _) (e.disjUnion (MooreBordism.id a))
    simp only [zero_add, hh z hz] at h₃
    have h₄ := (h₂.trans h₃).comp_right le_rfl (add_nonneg (MooreBordism.length_nonneg _)
      (e.disjUnion (MooreBordism.id a)).length_nonneg) Q
    have h₅ := h₁.comp_left (MooreBordism.length_nonneg _) le_rfl L
    simp only [zero_add] at h₄
    rw [hg z hz] at h₅
    have h₆ := (h₅.trans h₄).comp_right le_rfl
      (add_nonneg (add_nonneg (MooreBordism.length_nonneg _)
        (e.disjUnion (MooreBordism.id a)).length_nonneg) (MooreBordism.length_nonneg _)) A
    simp only [zero_add] at h₆
    convert h₆ using 2
    rw [hlen]
    change A.length + (Q.length + ((e.disjUnion (MooreBordism.id a)).length + R.length)) = _
    ring
  rcases hy with ⟨x, hx, rfl⟩ | ⟨u, ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩, rfl⟩
  · refine ⟨(0, x), Joins.symm ?_, fun h ↦ lt_irrefl _ h.1⟩
    have h₁ := (hP.joins x hx).comp_left P.length_nonneg le_rfl ((MooreBordism.id a).disjUnion c)
    have h₂ := ((joins_id hx 0 c.length).disjUnion_left c).comp_right le_rfl c.length_nonneg P
    simp only [zero_add] at h₂
    rw [hf x hx] at h₁
    have h₃ := h₁.trans h₂
    rw [add_comm c.length, ← hA] at h₃
    exact h₃.comp_left A.length_nonneg le_rfl B
  · obtain ⟨y', hy', hne, hj⟩ := c.exists_joins_ne (y := pointTags.left.toFun w)
      (Or.inl ⟨w, hw, rfl⟩)
    rcases hy' with ⟨w', hw', rfl⟩ | ⟨z, hz, rfl⟩
    · exact absurd (congrArg pointTags.left.toFun (hb hw' hw)) hne
    · refine ⟨_, Joins.trans ?_ (key z hz), fun h ↦ h.2.ne rfl⟩
      have h₂ := (hj.disjUnion_right (MooreBordism.id a)).comp_right c.length_nonneg
        c.length_nonneg P
      rw [add_comm c.length, ← hA] at h₂
      exact h₂.comp_left le_rfl le_rfl B
  · exact ⟨_, key w hw, fun h ↦ h.2.ne rfl⟩

/-- A zigzag on the second object, with straight pieces for the structural bijections, is made of
arcs. -/
theorem isArcs_zigzagSnd_of_isStraight {c : MooreBordism BordismPoints.empty (b.disjUnion a)}
    (he : e.IsArcs) (hc : c.IsArcs) (ha : a.toSubmanifold.carrier.Subsingleton)
    {P : MooreBordism b (BordismPoints.empty.disjUnion b)}
    {Q : MooreBordism ((b.disjUnion a).disjUnion b) (b.disjUnion (a.disjUnion b))}
    {R : MooreBordism (b.disjUnion BordismPoints.empty) b}
    {f g h : BordismAmbient → BordismAmbient}
    (hP : IsStraight P f) (hQ : IsStraight Q g) (hR : IsStraight R h)
    (hf : ∀ x ∈ b.toSubmanifold.carrier, f x = pointTags.right.toFun x)
    (hg : ∀ z ∈ b.toSubmanifold.carrier,
      g (pointTags.left.toFun (pointTags.left.toFun z)) = pointTags.left.toFun z)
    (hh : ∀ z ∈ b.toSubmanifold.carrier, h (pointTags.left.toFun z) = z) :
    (P.comp ((c.disjUnion (MooreBordism.id b)).comp
      (Q.comp (((MooreBordism.id b).disjUnion e).comp R)))).IsArcs := by
  set A := P.comp (c.disjUnion (MooreBordism.id b))
  set L := ((MooreBordism.id b).disjUnion e).comp R
  set B := Q.comp L
  rw [← MooreBordism.comp_assoc]
  refine (hP.comp_isArcs (hc.disjUnion (isArcs_id b))).comp
    (hQ.comp_isArcs (IsStraight.isArcs_comp ((isArcs_id b).disjUnion he) hR)) fun y hy ↦ ?_
  have hA : (c.disjUnion (MooreBordism.id b)).length = c.length := max_eq_left c.length_nonneg
  have hlen : (A.comp B).length = A.length + B.length := rfl
  have key : ∀ z ∈ b.toSubmanifold.carrier,
      (A.comp B).Joins (A.length, pointTags.left.toFun (pointTags.left.toFun z))
        ((A.comp B).length, z) := by
    intro z hz
    have h₁ := hQ.joins (pointTags.left.toFun (pointTags.left.toFun z))
      (Or.inl ⟨_, Or.inl ⟨z, hz, rfl⟩, rfl⟩)
    have h₂ := ((joins_id hz 0 ((MooreBordism.id b).disjUnion e).length).disjUnion_left e
      ).comp_left ((MooreBordism.id b).disjUnion e).length_nonneg le_rfl R
    have h₃ := (hR.joins (pointTags.left.toFun z) (Or.inl ⟨z, hz, rfl⟩)).comp_right le_rfl
      (MooreBordism.length_nonneg _) ((MooreBordism.id b).disjUnion e)
    simp only [zero_add, hh z hz] at h₃
    have h₄ := (h₂.trans h₃).comp_right le_rfl (add_nonneg (MooreBordism.length_nonneg _)
      ((MooreBordism.id b).disjUnion e).length_nonneg) Q
    have h₅ := h₁.comp_left (MooreBordism.length_nonneg _) le_rfl L
    simp only [zero_add] at h₄
    rw [hg z hz] at h₅
    have h₆ := (h₅.trans h₄).comp_right le_rfl
      (add_nonneg (add_nonneg (MooreBordism.length_nonneg _)
        ((MooreBordism.id b).disjUnion e).length_nonneg) (MooreBordism.length_nonneg _)) A
    simp only [zero_add] at h₆
    convert h₆ using 2
    rw [hlen]
    change A.length + (Q.length + (((MooreBordism.id b).disjUnion e).length + R.length)) = _
    ring
  rcases hy with ⟨u, ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩, rfl⟩ | ⟨x, hx, rfl⟩
  · exact ⟨_, key w hw, fun h ↦ h.2.ne rfl⟩
  · obtain ⟨y', hy', hne, hj⟩ := c.exists_joins_ne (y := pointTags.right.toFun w)
      (Or.inr ⟨w, hw, rfl⟩)
    rcases hy' with ⟨z, hz, rfl⟩ | ⟨w', hw', rfl⟩
    · refine ⟨_, Joins.trans ?_ (key z hz), fun h ↦ h.2.ne rfl⟩
      have h₂ := (hj.disjUnion_left (MooreBordism.id b)).comp_right c.length_nonneg
        c.length_nonneg P
      rw [add_comm c.length, ← hA] at h₂
      exact h₂.comp_left le_rfl le_rfl B
    · exact absurd (congrArg pointTags.right.toFun (ha hw' hw)) hne
  · refine ⟨(0, x), Joins.symm ?_, fun h ↦ lt_irrefl _ h.1⟩
    have h₁ := (hP.joins x hx).comp_left P.length_nonneg le_rfl (c.disjUnion (MooreBordism.id b))
    have h₂ := ((joins_id hx 0 c.length).disjUnion_right c).comp_right le_rfl c.length_nonneg P
    simp only [zero_add] at h₂
    rw [hf x hx] at h₁
    have h₃ := h₁.trans h₂
    rw [add_comm c.length, ← hA] at h₃
    exact h₃.comp_left A.length_nonneg le_rfl B

namespace FramedBordism

variable {X Y Z : FramedPoints}

/-- The points of the oriented bordism are those of the curve. -/
theorem carrier_oriented_eq_curve (M : FramedBordism X Y) :
    M.oriented.toSubmanifold.carrier = M.curve :=
  Set.ext fun _ ↦ M.mem_oriented

/-- A framed bordism which reaches its ends has no oriented circle. -/
theorem isArcs_of_reachesEnds {M : FramedBordism X Y} (h : M.toSurface.ReachesEnds) :
    M.oriented.IsArcs := by
  refine Canon.MooreBordism.isArcs_iff_reaches.2 fun p hp ↦ ?_
  obtain ⟨C, hC, hCM, hpC, hCs, q, hqC, hq⟩ := h (0, p) (M.mem_oriented.1 hp) M.length
  refine ⟨q.2, (hC.image _ continuous_snd.continuousOn).subset_connectedComponentIn
    ⟨(0, p), hpC, rfl⟩ ?_ ⟨q, hqC, rfl⟩, fun h ↦ ?_⟩
  · rintro _ ⟨r, hr, rfl⟩
    have h0 : r.1 = 0 := hCs r hr
    exact M.mem_oriented.2 (h0 ▸ hCM hr)
  · rw [abs_of_pos h.1] at hq
    exact lt_asymm h.2 hq

/-- The oriented arcs over a bijection are straight. -/
theorem isStraight_arcs (e : X.Bijection Y) : IsStraight (arcs e).oriented e.toFun := by
  have hmem : ∀ (t : ℝ), ∀ u ∈ X.carrier,
      ((t, arcsPos e.toFun (t, u)) : ℝ × Ambient) ∈ (arcs e).oriented.toSubmanifold.carrier := by
    intro t u hu
    refine (arcs e).mem_oriented.2 ?_
    rw [← Relabelling.pos_arcs e]
    exact (Relabelling.arcs e).isFramedMap.mapsTo (x := (0, (t, u))) hu
  have hline : ∀ u ∈ X.carrier, ∀ t : ℝ, (arcs e).oriented.Joins (0, u)
      (t, arcsPos e.toFun (t, u)) := fun u hu t ↦ by
    refine (isPreconnected_univ.image (fun r : ℝ ↦ ((r, arcsPos e.toFun (r, u)) : ℝ × Ambient))
      ?_).subset_connectedComponentIn ⟨0, trivial, ?_⟩ ?_ ⟨t, trivial, rfl⟩
    · refine (continuous_id.prodMk ?_).continuousOn
      have := contDiff_arcsSpread.continuous
      have := contDiff_arcsProgress.continuous
      simp only [arcsPos, interpolate]
      fun_prop
    · simp [arcsPos_of_le e.toFun (p := ((0 : ℝ), u)) (by norm_num)]
    · rintro _ ⟨r, -, rfl⟩
      exact hmem r u hu
  refine ⟨Canon.MooreBordism.isArcs_iff_reaches.2 fun p hp ↦ ?_, fun u hu ↦ ?_, fun y hy ↦ ?_⟩
  · have hu := (Relabelling.arcs e).isFramedMap_inv.mapsTo ((arcs e).mem_oriented.1 hp)
    have hr := (Relabelling.arcs e).right_inv ((arcs e).mem_oriented.1 hp)
    set u := (Relabelling.arcs e).posInv p
    have hu' : u ∈ X.carrier := hu
    have hp' : p = (p.1, arcsPos e.toFun (p.1, u)) := by
      rw [← Relabelling.pos_arcs e]
      exact (congrArg Prod.snd hr).symm
    refine ⟨(0, u), ?_, fun h ↦ lt_irrefl _ h.1⟩
    rw [hp']
    exact (hline u hu' p.1).symm
  · have h := hline u hu (arcs e).oriented.length
    rwa [arcsPos_of_ge e.toFun (by rw [length_oriented, length_arcs]; norm_num)] at h
  · exact ⟨e.symm.toFun y, e.symm.mapsTo_toFun hy, e.toFun_symm_toFun hy⟩

/-- An oriented bordism under a given framed one between given signed points, with the same
arcs. -/
theorem exists_underlies (M : FramedBordism X Y) (hX : X'.sheet = X.sheet.orientation)
    (hY : Y'.sheet = Y.sheet.orientation) :
    ∃ A : MooreBordism X' Y', M.Underlies A ∧ (M.oriented.IsArcs → A.IsArcs) ∧
      ∀ f, IsStraight M.oriented f → IsStraight A f := by
  obtain rfl := X.eq_orientedPoints hX
  obtain rfl := Y.eq_orientedPoints hY
  exact ⟨M.oriented, .oriented M, id, fun _ h ↦ h⟩

/-- A framed bordism without circles, followed by arcs, has no circle. -/
theorem isArcs_oriented_comp_arcs {M : FramedBordism X Y} (h : M.oriented.IsArcs)
    (e : Y.Bijection Z) : (M.comp (arcs e)).oriented.IsArcs := by
  rw [oriented_comp]
  exact IsStraight.isArcs_comp h (isStraight_arcs e)

/-- The sheet of a union of signed points under a union of framed points. -/
theorem sheet_orientedPoints_disjUnion {X' Y' : BordismPoints ℤˣ}
    (hX : X'.sheet = X.sheet.orientation) (hY : Y'.sheet = Y.sheet.orientation) :
    (X'.disjUnion Y').sheet = (X.disjUnion Y).sheet.orientation := by
  rw [Canon.BordismPoints.sheet_disjUnion, hX, hY, FramedPoints.sheet_disjUnion,
    FramedSurface.orientation_disjUnion]

/-- A bordism of arcs from a point to itself is connected. -/
theorem isPreconnected_curve_of_isArcs {x : Ambient} (hX : X.carrier = {x})
    {M : FramedBordism X X} (hM : M.oriented.IsArcs) :
    IsPreconnected M.curve ∧ M.curve.Nonempty := by
  have hs : X.orientedPoints.toSubmanifold.carrier = {x} := by
    rw [show X.orientedPoints.toSubmanifold.carrier = (X.carrier : Set Ambient) from
      X.carrier_orientedPoints, hX, Finset.coe_singleton]
  obtain ⟨φ, -⟩ := Canon.MooreBordism.exists_diffeo_id_of_isArcs
    (hs ▸ subsingleton_singleton) hM
  have hid : (MooreBordism.id X.orientedPoints).toSubmanifold.carrier = univ ×ˢ {x} :=
    congrArg (fun S ↦ (univ : Set ℝ) ×ˢ S) hs
  have heq : φ.invFun '' (MooreBordism.id X.orientedPoints).toSubmanifold.carrier =
      M.oriented.toSubmanifold.carrier :=
    Subset.antisymm φ.isSignedMap_invFun.1.image_subset
      fun p hp ↦ ⟨φ.toFun p, φ.isSignedMap_toFun.1 hp, φ.left_inv hp⟩
  rw [← carrier_oriented_eq_curve, ← heq]
  refine ⟨?_, ?_⟩
  · refine IsPreconnected.image ?_ _ φ.isSignedMap_invFun.2.1.continuousOn
    rw [hid]
    exact isPreconnected_univ.prod isPreconnected_singleton
  · rw [hid]
    exact (univ_nonempty.prod (singleton_nonempty x)).image _

variable {a b : FramedPoints} {e : FramedBordism (a.disjUnion b) FramedPoints.empty}
  {c : FramedBordism FramedPoints.empty (b.disjUnion a)}

/-- The first zigzag of two elbows without circles, on one point, is connected. -/
theorem isPreconnected_zigzagFst {x y : Ambient} (ha : a.carrier = {x}) (hb : b.carrier = {y})
    (he : e.oriented.IsArcs) (hc : c.oriented.IsArcs)
    {r : a.Bijection (a.disjUnion FramedPoints.empty)}
    {s : (a.disjUnion (b.disjUnion a)).Bijection ((a.disjUnion b).disjUnion a)}
    {l : (FramedPoints.empty.disjUnion a).Bijection a}
    (hr : r.toFun x = pointTag 0 x)
    (hs : s.toFun (pointTag 1 (pointTag 1 x)) = pointTag 1 x)
    (hl : l.toFun (pointTag 1 x) = x) :
    IsPreconnected ((arcs r).comp (((FramedBordism.id a).disjUnion c).comp ((arcs s).comp
        ((e.disjUnion (FramedBordism.id a)).comp (arcs l))))).curve ∧
      ((arcs r).comp (((FramedBordism.id a).disjUnion c).comp ((arcs s).comp
        ((e.disjUnion (FramedBordism.id a)).comp (arcs l))))).curve.Nonempty := by
  have ha' := a.orientation_sheet.symm
  have hb' := b.orientation_sheet.symm
  have h0 : BordismPoints.empty.sheet = FramedPoints.empty.sheet.orientation :=
    FramedPoints.orientedPoints_empty ▸ FramedPoints.empty.orientation_sheet.symm
  obtain ⟨E, hE, hE', -⟩ := exists_underlies e (sheet_orientedPoints_disjUnion ha' hb') h0
  obtain ⟨C, hC, hC', -⟩ := exists_underlies c h0 (sheet_orientedPoints_disjUnion hb' ha')
  obtain ⟨P, hP, -, hP'⟩ := exists_underlies (arcs r) ha' (sheet_orientedPoints_disjUnion ha' h0)
  obtain ⟨Q, hQ, -, hQ'⟩ := exists_underlies (arcs s)
    (sheet_orientedPoints_disjUnion ha' (sheet_orientedPoints_disjUnion hb' ha'))
    (sheet_orientedPoints_disjUnion (sheet_orientedPoints_disjUnion ha' hb') ha')
  obtain ⟨R, hR, -, hR'⟩ := exists_underlies (arcs l) (sheet_orientedPoints_disjUnion h0 ha') ha'
  have hU := hP.comp (((Underlies.id ha').disjUnion hC).comp
    (hQ.comp ((hE.disjUnion (Underlies.id ha')).comp hR)))
  refine isPreconnected_curve_of_isArcs ha ?_
  rw [← hU.eq]
  have hmem : ∀ z ∈ a.orientedPoints.toSubmanifold.carrier, z = x := fun z hz ↦ by
    rw [show a.orientedPoints.toSubmanifold.carrier = (a.carrier : Set Ambient) from
      a.carrier_orientedPoints, ha, Finset.coe_singleton] at hz
    exact hz
  refine isArcs_zigzagFst_of_isStraight (hE' he) (hC' hc) ?_
    (hP' _ (isStraight_arcs r)) (hQ' _ (isStraight_arcs s)) (hR' _ (isStraight_arcs l)) ?_ ?_ ?_
  · rw [show b.orientedPoints.toSubmanifold.carrier = (b.carrier : Set Ambient) from
      b.carrier_orientedPoints, hb, Finset.coe_singleton]
    exact subsingleton_singleton
  all_goals intro z hz; obtain rfl := hmem z hz
  exacts [hr, hs, hl]

/-- The second zigzag of two elbows without circles, on one point, is connected. -/
theorem isPreconnected_zigzagSnd {x y : Ambient} (ha : a.carrier = {x}) (hb : b.carrier = {y})
    (he : e.oriented.IsArcs) (hc : c.oriented.IsArcs)
    {r : b.Bijection (FramedPoints.empty.disjUnion b)}
    {s : ((b.disjUnion a).disjUnion b).Bijection (b.disjUnion (a.disjUnion b))}
    {l : (b.disjUnion FramedPoints.empty).Bijection b}
    (hr : r.toFun y = pointTag 1 y)
    (hs : s.toFun (pointTag 0 (pointTag 0 y)) = pointTag 0 y)
    (hl : l.toFun (pointTag 0 y) = y) :
    IsPreconnected ((arcs r).comp ((c.disjUnion (FramedBordism.id b)).comp ((arcs s).comp
        (((FramedBordism.id b).disjUnion e).comp (arcs l))))).curve ∧
      ((arcs r).comp ((c.disjUnion (FramedBordism.id b)).comp ((arcs s).comp
        (((FramedBordism.id b).disjUnion e).comp (arcs l))))).curve.Nonempty := by
  have ha' := a.orientation_sheet.symm
  have hb' := b.orientation_sheet.symm
  have h0 : BordismPoints.empty.sheet = FramedPoints.empty.sheet.orientation :=
    FramedPoints.orientedPoints_empty ▸ FramedPoints.empty.orientation_sheet.symm
  obtain ⟨E, hE, hE', -⟩ := exists_underlies e (sheet_orientedPoints_disjUnion ha' hb') h0
  obtain ⟨C, hC, hC', -⟩ := exists_underlies c h0 (sheet_orientedPoints_disjUnion hb' ha')
  obtain ⟨P, hP, -, hP'⟩ := exists_underlies (arcs r) hb' (sheet_orientedPoints_disjUnion h0 hb')
  obtain ⟨Q, hQ, -, hQ'⟩ := exists_underlies (arcs s)
    (sheet_orientedPoints_disjUnion (sheet_orientedPoints_disjUnion hb' ha') hb')
    (sheet_orientedPoints_disjUnion hb' (sheet_orientedPoints_disjUnion ha' hb'))
  obtain ⟨R, hR, -, hR'⟩ := exists_underlies (arcs l) (sheet_orientedPoints_disjUnion hb' h0) hb'
  have hU := hP.comp ((hC.disjUnion (Underlies.id hb')).comp
    (hQ.comp (((Underlies.id hb').disjUnion hE).comp hR)))
  refine isPreconnected_curve_of_isArcs hb ?_
  rw [← hU.eq]
  have hmem : ∀ z ∈ b.orientedPoints.toSubmanifold.carrier, z = y := fun z hz ↦ by
    rw [show b.orientedPoints.toSubmanifold.carrier = (b.carrier : Set Ambient) from
      b.carrier_orientedPoints, hb, Finset.coe_singleton] at hz
    exact hz
  refine isArcs_zigzagSnd_of_isStraight (hE' he) (hC' hc) ?_
    (hP' _ (isStraight_arcs r)) (hQ' _ (isStraight_arcs s)) (hR' _ (isStraight_arcs l)) ?_ ?_ ?_
  · rw [show a.orientedPoints.toSubmanifold.carrier = (a.carrier : Set Ambient) from
      a.carrier_orientedPoints, ha, Finset.coe_singleton]
    exact subsingleton_singleton
  all_goals intro z hz; obtain rfl := hmem z hz
  exacts [hr, hs, hl]

end FramedBordism

end CobordismLow
