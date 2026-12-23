import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ForgetPoints
import Canon.Lemmas.CobordismLow.Glue
import Canon.Lemmas.CobordismLow.Slice

/-!
# The oriented bordisms underlying framed bordisms

A framed surface invariant in height is the product of the line with a curve, and the curve is
oriented so that the height followed by its direction is a positive frame of the surface. This
gives the oriented 1- and 2-bordisms underlying framed ones.

## Main definitions

* `CobordismLow.FramedSurface.orientedCurve`: the curve of a height-invariant framed surface.
* `CobordismLow.FramedBordism.oriented`: the oriented 1-bordism of a framed one.
* `CobordismLow.FramedTwoBordism.oriented`: the oriented 2-bordism of a framed one.
-/

open Set Topology Filter
open scoped ContDiff

noncomputable section

namespace CobordismLow

/-- A frame of a base has the sign of the frame of the cylinder made from it. -/
theorem hasSign_cylinder_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ}
    {ε : Type*} [InvolutiveNeg ε] (M : Canon.SignedSubmanifold ε d V) {t : ℝ} {q : V}
    {v : Fin d → V} {a : ε} :
    M.HasSign q v a ↔ Canon.IsTangentFrame M.carrier q v ∧
      M.cylinder.HasSign (t, q) (Canon.cylinderFrame v) a := by
  refine ⟨fun h ↦ ⟨M.isTangentFrame h, M.hasSign_cylinderFrame h t⟩, fun ⟨hv, h⟩ ↦ ?_⟩
  obtain ⟨b, hb, -⟩ := M.existsUnique_hasSign hv
  rwa [Canon.SignedSubmanifold.hasSign_unique h (M.hasSign_cylinderFrame hb t)]

namespace FramedSurface

variable {S T : FramedSurface}

/-- A height-invariant surface is a product with the line. -/
theorem IsHeightInvariant.carrier_eq (hS : S.IsHeightInvariant) :
    S.carrier = (univ : Set ℝ) ×ˢ {q | ((0 : ℝ), q) ∈ S.carrier} :=
  Set.ext fun q ↦ ⟨fun h ↦ ⟨trivial, (hS.mem_iff 0 q).1 h⟩, fun h ↦ (hS.mem_iff 0 q).2 h.2⟩

/-- The orientation of a height-invariant surface is the same at all heights. -/
theorem IsHeightInvariant.hasSign_iff (hS : S.IsHeightInvariant) (s : ℝ) {q : SurfaceSpace}
    {v : Fin 2 → SurfaceSpace} {a : ℤˣ} :
    S.orientation.HasSign q v a ↔ S.orientation.HasSign (s, q.2) v a :=
  show (q ∈ S.carrier ∧ _) ↔ ((s, q.2) ∈ S.carrier ∧ _) by
    rw [← hS.mem_iff s q, ← hS.frame_eq s q]

/-- On a height-invariant surface a tangent frame of the level zero gives one of the cylinder. -/
theorem isTangentFrame_cylinderFrame (hS : S.IsHeightInvariant) {q : ℝ × Ambient}
    {v : Fin 1 → ℝ × Ambient}
    (hv : Canon.IsTangentFrame {q | ((0 : ℝ), q) ∈ S.carrier} q v) :
    Canon.IsTangentFrame S.carrier ((0 : ℝ), q) (Canon.cylinderFrame v) := by
  rw [hS.carrier_eq]
  exact hv.cylinder 0

/-- The curve of a height-invariant framed surface: a tangent vector is positive if the height
followed by it is a positive frame of the surface. -/
def orientedCurve (S : FramedSurface) (hS : S.IsHeightInvariant) :
    Canon.SignedSubmanifold ℤˣ 1 (ℝ × Ambient) where
  carrier := {q | ((0 : ℝ), q) ∈ S.carrier}
  HasSign q v a := Canon.IsTangentFrame {q | ((0 : ℝ), q) ∈ S.carrier} q v ∧
    S.orientation.HasSign ((0 : ℝ), q) (Canon.cylinderFrame v) a
  isSubmanifold := (isSubmanifold_one_slice S.isSubmanifold fun s q h ↦
    (hS.mem_iff 0 (s, q)).2 h).toSignedModel
  isTangentFrame h := h.1
  existsUnique_hasSign hv := by
    obtain ⟨a, ha, hu⟩ :=
      S.orientation.existsUnique_hasSign (isTangentFrame_cylinderFrame hS hv)
    exact ⟨a, ⟨hv, ha⟩, fun b hb ↦ hu b hb.2⟩
  hasSign_of_det_pos {q v a A} h hA := by
    refine ⟨⟨h.1.1, Canon.linearIndependent_frameComb h.1.2.1 hA.ne',
      fun _ ↦ Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (h.1.2.2 j)⟩, ?_⟩
    rw [Canon.cylinderFrame_frameComb]
    exact S.orientation.hasSign_of_det_pos h.2 (by rwa [Canon.det_cylinderMatrix])
  hasSign_of_det_neg {q v a A} h hA := by
    refine ⟨⟨h.1.1, Canon.linearIndependent_frameComb h.1.2.1 hA.ne,
      fun _ ↦ Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (h.1.2.2 j)⟩, ?_⟩
    rw [Canon.cylinderFrame_frameComb]
    exact S.orientation.hasSign_of_det_neg h.2 (by rwa [Canon.det_cylinderMatrix])
  eventually_hasSign {q v a} h := by
    have hcont : Continuous fun x : (ℝ × Ambient) × (Fin 1 → ℝ × Ambient) ↦
        ((((0 : ℝ), x.1) : SurfaceSpace), Canon.cylinderFrame x.2) := by
      refine (continuous_const.prodMk continuous_fst).prodMk (continuous_pi fun i ↦ ?_)
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simpa only [Canon.cylinderFrame, Fin.cons_zero] using continuous_const
      · simp only [Canon.cylinderFrame, Fin.cons_succ]
        fun_prop
    have hev := eventually_nhdsWithin_iff.1 (S.orientation.eventually_hasSign h.2)
    rw [eventually_nhdsWithin_iff]
    filter_upwards [(hcont.tendsto (q, v)).eventually hev] with x hx hxv
    exact ⟨hxv, hx (isTangentFrame_cylinderFrame hS hxv)⟩

/-- The orientation of a height-invariant surface is the cylinder on its curve. -/
theorem cylinder_orientedCurve (hS : S.IsHeightInvariant) :
    (S.orientedCurve hS).cylinder = S.orientation := by
  refine Canon.SignedSubmanifold.eq_of_agreeOn_univ (Canon.SignedSubmanifold.agreeOn_of_hasSign
    isOpen_univ (fun q _ ↦ ?_) fun q _ hq ↦ ?_)
  · exact (Set.ext_iff.1 hS.carrier_eq q).symm
  · obtain ⟨v, a, hv⟩ := (S.orientedCurve hS).exists_hasSign hq.2
    exact ⟨_, a, (S.orientedCurve hS).hasSign_cylinderFrame hv q.1,
      (hS.hasSign_iff 0).2 hv.2⟩

/-- Surfaces with agreeing orientations have agreeing curves. -/
theorem agreeOn_orientedCurve (hS : S.IsHeightInvariant)
    {M : Canon.SignedSubmanifold ℤˣ 1 (ℝ × Ambient)} {U : Set (ℝ × Ambient)} (hU : IsOpen U)
    {W : Set SurfaceSpace} (hUW : ∀ q ∈ U, ((0 : ℝ), q) ∈ W)
    (h : Canon.SignedSubmanifold.AgreeOn W S.orientation M.cylinder) :
    Canon.SignedSubmanifold.AgreeOn U (S.orientedCurve hS) M := by
  have hmem : ∀ q ∈ U, q ∈ (S.orientedCurve hS).carrier ↔ q ∈ M.carrier := fun q hq ↦
    (h _ (hUW q hq)).1.trans ⟨fun h ↦ h.2, fun h ↦ ⟨trivial, h⟩⟩
  refine fun q hq ↦ ⟨hmem q hq, fun v a ↦ ?_⟩
  change (_ ∧ _) ↔ _
  rw [hasSign_cylinder_iff M (t := 0), (h _ (hUW q hq)).2]
  exact and_congr_left fun _ ↦ Canon.isTangentFrame_congr (mem_of_superset (hU.mem_nhds hq) hmem)

end FramedSurface

open FramedSurface

namespace FramedBordism

variable {X Y : FramedPoints}

/-- The oriented 1-bordism underlying a framed one. -/
def oriented (M : FramedBordism X Y) :
    Canon.MooreBordism X.orientedPoints Y.orientedPoints where
  length := M.length
  toSubmanifold := M.toSurface.orientedCurve M.isHeightInvariant
  length_nonneg := M.length_nonneg
  isCompact_slab := by
    convert M.isCompact_slab.image (continuous_snd : Continuous (Prod.snd : SurfaceSpace → _))
      using 1
    ext ⟨t, u⟩
    constructor
    · rintro ⟨h, ht, -⟩
      exact ⟨((0 : ℝ), (t, u)), ⟨h, rfl, ht⟩, rfl⟩
    · rintro ⟨⟨s, q⟩, ⟨h, hs, ht⟩, rfl⟩
      exact ⟨(M.isHeightInvariant.mem_iff 0 _).1 h, ht, trivial⟩
  exists_collar := by
    obtain ⟨δ, hδ, hl, hr⟩ := M.exists_collar
    refine ⟨δ, hδ, ?_, ?_⟩
    · exact agreeOn_orientedCurve _ (isOpen_Iio.prod isOpen_univ) (fun q hq ↦ hq.1)
        (X.orientation_sheet ▸ hl.orientation)
    · exact agreeOn_orientedCurve _ (isOpen_Ioi.prod isOpen_univ) (fun q hq ↦ hq.1)
        (Y.orientation_sheet ▸ hr.orientation)

/-- The oriented bordism has the same length. -/
@[simp]
theorem length_oriented (M : FramedBordism X Y) : M.oriented.length = M.length := rfl

/-- The curve of the oriented bordism is the level zero of the framed surface. -/
theorem mem_oriented (M : FramedBordism X Y) {q : ℝ × Ambient} :
    q ∈ M.oriented.toSubmanifold.carrier ↔ ((0 : ℝ), q) ∈ M.toSurface.carrier := Iff.rfl

/-- The cylinder on the oriented bordism is the orientation of the framed surface. -/
theorem cylinder_oriented (M : FramedBordism X Y) :
    M.oriented.toSubmanifold.cylinder = M.toSurface.orientation :=
  cylinder_orientedCurve M.isHeightInvariant

end FramedBordism

namespace FramedTwoBordism

variable {X Y : FramedPoints} {M N : FramedBordism X Y}

/-- The oriented 2-bordism underlying a framed one. -/
def oriented (S : FramedTwoBordism M N) : Canon.TwoBordism M.oriented N.oriented where
  toSubmanifold := S.toSurface.orientation
  isCompact_inter K hK := S.isCompact_inter K hK
  exists_bottom := by
    obtain ⟨a, ha⟩ := S.exists_bottom
    exact ⟨a, M.cylinder_oriented.symm ▸ ha.orientation.mono fun q hq ↦ hq.1⟩
  exists_top := by
    obtain ⟨b, hb⟩ := S.exists_top
    exact ⟨b, N.cylinder_oriented.symm ▸ hb.orientation.mono fun q hq ↦ hq.1⟩
  exists_left := by
    obtain ⟨δ, hδ, h⟩ := S.exists_left
    exact ⟨δ, hδ, X.orientation_sheet ▸ h.orientation.mono fun q hq ↦ hq.2.1⟩
  exists_right := by
    obtain ⟨R, h⟩ := S.exists_right
    exact ⟨R, Y.orientation_sheet ▸ h.orientation.mono fun q hq ↦ hq.2.1⟩

/-- The oriented 2-bordism is the oriented surface. -/
@[simp]
theorem toSubmanifold_oriented (S : FramedTwoBordism M N) :
    S.oriented.toSubmanifold = S.toSurface.orientation := rfl

/-- Equivalent framed 2-bordisms have equivalent oriented 2-bordisms. -/
theorem IsEquivalent.oriented {S T : FramedTwoBordism M N} (h : S.IsEquivalent T) :
    Canon.TwoBordism.IsEquivalent S.oriented T.oriented :=
  FramedSurface.IsEquivalent.isDiffeomorphicRel h

end FramedTwoBordism

end CobordismLow
