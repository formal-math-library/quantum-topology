import Canon.Bridge.Proofs.ShadowStateSum.Rows.GermVectors
import Canon.Bridge.Proofs.ShadowStateSum.ShapeValues.Closed
import Canon.Bridge.Proofs.ShadowStateSum.ShapeValues.Vertex

/-!
# Shapes closed by vectors on legs

Where the ends at the sides of a block are those of legs in colours, and its sides are closed by
dual functionals and mirrors of vectors on the legs, a theta reads a coordinate of a vector, a
cross that of the transposed vector with the roots of the twists, and a theta between two mirrors
the pairing of their vectors.

## Main results

* `Canon.ShadowRow.thetaValue_repr`, `Canon.ShadowRow.crossLowValue_repr`,
  `Canon.ShadowRow.crossHighValue_repr`, `Canon.ShadowRow.midValue_repr`: a coordinate.
* `Canon.ShadowRow.thetaValue_pairing`: the pairing.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.ShadowRow

open SlicedTangle TensorCat.Shadow StateSum
open TensorCat (negLeg multiplicitySpace multiplicityPairing)
open ChainMail (closeRow)

universe w v u z t

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C]

omit [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C] [RibbonCategory C] in
/-- A vector on legs is one on their ends. -/
theorem legsEquiv_comp_legsThree {a b c : SimpleClass C × Bool}
    (f : multiplicitySpace colourObj a b c) :
    legsEquiv k (s := [legEnd a, legEnd b, legEnd c]) rfl f ≫
      (legsThree colourObj a b c).hom = f := by
  rw [legsEquiv_apply]
  exact (congrArg (· ≫ (legsThree colourObj a b c).hom)
    (congrArg (f ≫ ·) (Category.comp_id (legsThree colourObj a b c).inv))).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (f ≫ ·) (Iso.inv_hom_id (legsThree colourObj a b c))).trans
          (Category.comp_id f)))

variable [IsFiniteSemisimpleSpherical k C] [TensorCat.IsFusion k C]

omit [TensorCat.IsFusion k C] in
/-- A vector closed by a dual functional is its coordinate. -/
theorem endScalar_comp_traceDual {Y : C} {ι : Type t} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι k (𝟙_ C ⟶ Y)) (v : 𝟙_ C ⟶ Y) (i : ι) :
    endScalar k (v ≫ traceDual b i) = b.repr v i := by
  refine Eq.trans ?_ (pairing_apply_pairingDualBasis (homTracePairing k (𝟙_ C) Y)
    (homTracePairing_flip_bijective k (𝟙_ C) Y) b v i)
  rw [homTracePairing_apply, traceScalar_apply, catTrace_unit]

variable {β : Type z} (ends : β → List (TangleEnd C))
  (φ : ∀ x, endsObject (fun Z : C => Z) (ends x) ⟶ 𝟙_ C)

omit [Abelian C] [MonoidalPreadditive C] in
/-- The mirror of a vector at the opposite bundle, closed on a vector. -/
theorem comp_mirror_comm (x y z : TangleEnd C) (h : [x, y, z] = dualEnds [z.flip, y.flip, x.flip])
    (f : 𝟙_ C ⟶ endsObject (fun Z : C => Z) [x, y, z])
    (g : 𝟙_ C ⟶ endsObject (fun Z : C => Z) [z.flip, y.flip, x.flip]) :
    f ≫ eqToHom (congrArg (endsObject fun Z : C => Z) h) ≫
        mirrorFunctional (Coupon := NoCoupon C) (fun Z : C => Z) (noCouponMap _) g =
      g ≫ mirrorFunctional (Coupon := NoCoupon C) (fun Z : C => Z) (noCouponMap _) f := by
  rw [comp_mirror_flip_three_eq_legs (fun Z : C => Z) x y z h, comp_mirror_three_eq_legs]

/-- A dual functional is the mirror of a vector. -/
theorem exists_mirror_three (x y z : TangleEnd C)
    (h : [x, y, z] = dualEnds [z.flip, y.flip, x.flip]) {ι : Type t} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι k (𝟙_ C ⟶ endsObject (fun Z : C => Z) [x, y, z])) (i : ι) :
    ∃ g : 𝟙_ C ⟶ endsObject (fun Z : C => Z) [z.flip, y.flip, x.flip],
      traceDual b i = eqToHom (congrArg (endsObject fun Z : C => Z) h) ≫
        mirrorFunctional (Coupon := NoCoupon C) (fun Z : C => Z) (noCouponMap _) g := by
  obtain ⟨b', -, hδ⟩ := exists_dual_multiplicityPairing (fun Z : C => Z) k twistIso
    (b.map (Linear.homCongr k (Iso.refl _) (legsThree (fun Z : C => Z) x y z)))
  refine ⟨b' i ≫ (legsThree (fun Z : C => Z) z.flip y.flip x.flip).inv,
    traceDual_eq_mirror_three (fun Z : C => Z) x y z h b i _ fun j => ?_⟩
  have := (hδ i (b' i)).2 rfl j
  rw [multiplicityPairing_eq_pairForm] at this
  erw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine Eq.trans (congrArg (fun w => pairForm k _ w (b' i)) ?_) this
  rw [Module.Basis.map_apply]
  exact (congrArg (· ≫ (legsThree (fun Z : C => Z) x y z).hom) (Category.id_comp (b j))).symm

variable {a b c : β}

/-- The functional at the side `x` is the mirror of a vector on given legs. -/
abbrev IsLegMirrorAt (x : β) {p q s : SimpleClass C × Bool}
    (f : multiplicitySpace colourObj p q s) : Prop :=
  IsMirrorAt (fun Z : C => Z) ends φ x (legsEquiv k (s := [legEnd p, legEnd q, legEnd s]) rfl f)

/-- The functional at the side `x` is dual in a basis of vectors on given legs. -/
def IsLegDualAt (x : β) {p q s : SimpleClass C × Bool} {ι : Type t} [Fintype ι] [DecidableEq ι]
    (B : Module.Basis ι k (multiplicitySpace colourObj p q s)) (i : ι) : Prop :=
  ∃ h : ends x = [legEnd p, legEnd q, legEnd s], φ x = traceDual (B.map (legsEquiv k h)) i

variable {ι : Type t} [Fintype ι] [DecidableEq ι] {p q s : SimpleClass C × Bool}
  {B : Module.Basis ι k (multiplicitySpace colourObj p q s)} {i : ι}

omit [TensorCat.IsFusion k C] in
/-- A vector on legs closed by a dual functional is its coordinate. -/
theorem endScalar_comp_legDual (h : IsLegDualAt ends φ a B i)
    (v : 𝟙_ C ⟶ endsObject (fun Z : C => Z) [legEnd p, legEnd q, legEnd s]) :
    ∃ h' : ends a = [legEnd p, legEnd q, legEnd s],
      endScalar k (v ≫ eqToHom (congrArg (endsObject fun Z : C => Z) h'.symm) ≫ φ a) =
        B.repr (v ≫ (legsThree colourObj p q s).hom) i := by
  obtain ⟨h, e⟩ := h
  refine ⟨h, ?_⟩
  rw [e, ← Category.assoc, endScalar_comp_traceDual, Module.Basis.map_repr,
    LinearEquiv.trans_apply]
  refine congrArg (fun w => B.repr w i) ((LinearEquiv.symm_apply_eq _).2 ?_)
  rw [legsEquiv_apply]
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact congrArg (v ≫ ·) (Iso.hom_inv_id_assoc (legsThree colourObj p q s) _).symm

omit [TensorCat.IsFusion k C] in
/-- **A theta between a dual functional and a mirror.** -/
theorem thetaValue_repr (d : SlicedTangle C (NoCoupon C) [] ([a, b].flatMap ends))
    (hd : d.slices = cupsWord [legEnd p, legEnd q, legEnd s]) (ha : IsLegDualAt ends φ a B i)
    {f : multiplicitySpace colourObj p q s} (hb : IsLegMirrorAt (k := k) ends φ b f) :
    endScalar k (X := 𝟙_ C) (d.eval (fun Z => Z) (noCouponMap _) ≫ closeRow (fun Z : C => Z) ends φ [a, b]) =
      B.repr f i := by
  obtain ⟨h, e⟩ := endScalar_comp_legDual ends φ ha (legsEquiv k rfl f)
  refine (congrArg (endScalar k (X := 𝟙_ C))
    (closeRow_theta (fun Z : C => Z) ends φ d hd h hb)).trans (e.trans ?_)
  rw [legsEquiv_comp_legsThree]

omit [TensorCat.IsFusion k C] in
/-- **A cross of the last two legs between a dual functional and a mirror.** -/
theorem crossLowValue_repr {r : SimpleClass C → k} (hr : ∀ a, r a ≠ 0)
    (d : SlicedTangle C (NoCoupon C) [] ([a, b].flatMap ends))
    (hd : d.slices = crossLowSlices (legEnd p) (legEnd q) (legEnd s))
    (ha : IsLegDualAt ends φ a B i)
    {f : multiplicitySpace colourObj p s q} (hb : IsLegMirrorAt (k := k) ends φ b f) :
    endScalar k (X := 𝟙_ C) (d.eval (fun Z => Z) (noCouponMap _) ≫ closeRow (fun Z : C => Z) ends φ [a, b]) =
      r p.1 / (r s.1 * r q.1) * B.repr (TensorCat.swapLast k colourObj r f) i := by
  obtain ⟨h, e⟩ := endScalar_comp_legDual ends φ ha
    (legsEquiv k (s := [legEnd p, legEnd s, legEnd q]) rfl f ≫
      crossLast (fun Z : C => Z) (legEnd p) (legEnd q) (legEnd s))
  refine (congrArg (endScalar k (X := 𝟙_ C))
    (closeRow_crossLow (fun Z : C => Z) ends φ d hd h hb)).trans (e.trans ?_)
  refine (congrArg (fun w => B.repr w i) ((crossLast_eq_swapLast colourObj r hr p q s
    (legsEquiv k (s := [legEnd p, legEnd s, legEnd q]) rfl f)).trans
      (congrArg (fun w => _ • TensorCat.swapLast k colourObj r w)
        (legsEquiv_comp_legsThree f)))).trans ?_
  simp

omit [TensorCat.IsFusion k C] in
/-- **A cross of the first two legs between a dual functional and a mirror.** -/
theorem crossHighValue_repr {r : SimpleClass C → k} (hr : ∀ a, r a ≠ 0)
    (d : SlicedTangle C (NoCoupon C) [] ([a, b].flatMap ends))
    (hd : d.slices = crossHighSlices (legEnd p) (legEnd q) (legEnd s))
    (ha : IsLegDualAt ends φ a B i)
    {f : multiplicitySpace colourObj q p s} (hb : IsLegMirrorAt (k := k) ends φ b f) :
    endScalar k (X := 𝟙_ C) (d.eval (fun Z => Z) (noCouponMap _) ≫ closeRow (fun Z : C => Z) ends φ [a, b]) =
      r s.1 / (r q.1 * r p.1) * B.repr (TensorCat.swapFirst k colourObj r f) i := by
  obtain ⟨h, e⟩ := endScalar_comp_legDual ends φ ha
    (legsEquiv k (s := [legEnd q, legEnd p, legEnd s]) rfl f ≫
      crossFirst (fun Z : C => Z) (legEnd p) (legEnd q) (legEnd s))
  refine (congrArg (endScalar k (X := 𝟙_ C))
    (closeRow_crossHigh (fun Z : C => Z) ends φ d hd h hb)).trans (e.trans ?_)
  refine (congrArg (fun w => B.repr w i) ((crossFirst_eq_swapFirst colourObj r hr p q s
    (legsEquiv k (s := [legEnd q, legEnd p, legEnd s]) rfl f)).trans
      (congrArg (fun w => _ • TensorCat.swapFirst k colourObj r w)
        (legsEquiv_comp_legsThree f)))).trans ?_
  simp

/-- **A theta with a maximum on an outer arc between a mirror and a dual functional.** -/
theorem midValue_repr (d : SlicedTangle C (NoCoupon C) [] ([a, b, c].flatMap ends))
    (hd : d.slices = thetaMidSlices (legEnd s).flip (legEnd q).flip (legEnd p).flip (legEnd p).flip)
    {f : multiplicitySpace colourObj p q s} (ha : IsLegMirrorAt (k := k) ends φ a f)
    (hb : IsMaximumAt (fun Z : C => Z) ends φ b (legEnd p).flip.flip)
    (hc : IsLegDualAt ends φ c B i) :
    endScalar k (X := 𝟙_ C)
        (d.eval (fun Z => Z) (noCouponMap _) ≫ closeRow (fun Z : C => Z) ends φ [a, b, c]) =
      B.repr f i := by
  obtain ⟨ha, hu⟩ := ha
  obtain ⟨hc, hw⟩ := hc
  have hd2 : ∀ x : SimpleClass C × Bool, (legEnd x).flip.flip = legEnd x := by
    rintro ⟨_, _ | _⟩ <;> rfl
  have hs : [legEnd p, legEnd q, legEnd s] =
      dualEnds [(legEnd s).flip, (legEnd q).flip, (legEnd p).flip] := by
    simp [dualEnds, hd2]
  obtain ⟨g, hg⟩ := exists_mirror_three (legEnd p) (legEnd q) (legEnd s) hs
    (B.map (legsEquiv k rfl)) i
  have hmir : IsMirrorAt (fun Z : C => Z) ends φ c g := by
    refine ⟨hc.trans hs, hw.trans ?_⟩
    have key : ∀ {l : List (TangleEnd C)} (hl : l = [legEnd p, legEnd q, legEnd s]),
        traceDual (B.map (legsEquiv k hl)) i =
          eqToHom (congrArg (endsObject fun Z : C => Z) hl) ≫
            traceDual (B.map (legsEquiv k (rfl : [legEnd p, legEnd q, legEnd s] = _))) i := by
      rintro _ rfl
      exact (Category.id_comp _).symm
    rw [key hc, hg, eqToHom_trans_assoc]
  refine (congrArg (endScalar k (X := 𝟙_ C))
    (closeRow_thetaMid (fun Z : C => Z) ends φ d hd ha hb hmir)).trans ?_
  rw [hu]
  erw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    ← comp_mirror_comm (legEnd p) (legEnd q) (legEnd s) hs, ← hg,
    endScalar_comp_traceDual]
  rw [Module.Basis.map_repr, LinearEquiv.trans_apply]
  exact congrArg (fun w => B.repr w i) (LinearEquiv.symm_apply_apply _ f)

/-- The mirror of a vector on legs closed on another is their pairing. -/
theorem endScalar_comp_mirror_legs {x y z : SimpleClass C × Bool}
    (f : multiplicitySpace colourObj x y z)
    (g : multiplicitySpace colourObj (negLeg z) (negLeg y) (negLeg x)) :
    endScalar k (X := 𝟙_ C)
        (legsEquiv k (s := [legEnd (negLeg z), legEnd (negLeg y), legEnd (negLeg x)]) rfl g ≫
          mirrorFunctional (Coupon := NoCoupon C) (r := [legEnd x, legEnd y, legEnd z])
            (fun Z : C => Z) (noCouponMap _) (legsEquiv k rfl f)) =
      multiplicityPairing k twistIso colourObj f g := by
  rw [multiplicityPairing_eq_pairForm]
  have key : ∀ (f' : 𝟙_ C ⟶ endsObject colourObj [x, y, z])
      (g' : 𝟙_ C ⟶ endsObject colourObj [negLeg z, negLeg y, negLeg x]),
      endScalar k (X := 𝟙_ C) (g' ≫ mirrorFunctional (Coupon := NoCoupon C)
          (r := [legEnd x, legEnd y, legEnd z]) (fun Z : C => Z) (noCouponMap _) f') =
        pairForm k (tripleCap (TensorCat.legPairing twistIso colourObj x)
            (TensorCat.legPairing twistIso colourObj y) (TensorCat.legPairing twistIso colourObj z))
          (f' ≫ (legsThree colourObj x y z).hom)
          (g' ≫ (legsThree colourObj (negLeg z) (negLeg y) (negLeg x)).hom) := by
    obtain ⟨x, _ | _⟩ := x <;> obtain ⟨y, _ | _⟩ := y <;> obtain ⟨z, _ | _⟩ := z <;>
      exact fun f' g' => endScalar_comp_mirror_three colourObj _ _ _ f' g'
  refine (key _ _).trans ?_
  exact congrArg₂ (fun v w => pairForm k _ v w) (legsEquiv_comp_legsThree f)
    (legsEquiv_comp_legsThree g)

/-- **A theta between two mirrors.** -/
theorem thetaValue_pairing {x y z : SimpleClass C × Bool}
    (d : SlicedTangle C (NoCoupon C) [] ([a, b].flatMap ends))
    (hd : d.slices = cupsWord [(legEnd z).flip, (legEnd y).flip, (legEnd x).flip])
    {f : multiplicitySpace colourObj x y z} (ha : IsLegMirrorAt (k := k) ends φ a f)
    {g : multiplicitySpace colourObj (negLeg z) (negLeg y) (negLeg x)}
    (hb : IsLegMirrorAt (k := k) ends φ b g) :
    endScalar k (X := 𝟙_ C) (d.eval (fun Z => Z) (noCouponMap _) ≫ closeRow (fun Z : C => Z) ends φ [a, b]) =
      multiplicityPairing k twistIso colourObj f g := by
  obtain ⟨ha, hu⟩ := ha
  refine (congrArg (endScalar k (X := 𝟙_ C))
    (closeRow_theta (fun Z : C => Z) ends φ d hd ha hb)).trans ?_
  rw [hu]
  erw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  exact endScalar_comp_mirror_legs f g

end Canon.ShadowRow

end
