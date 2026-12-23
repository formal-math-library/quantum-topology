/-
Extended morphisms of extended surfaces and the equivalence of their weighted mapping cylinders.
-/
import Canon.Lemmas.Bordism.ExtendedMorphismLaws
import Canon.Lemmas.CGP.CylinderIsotopy
import Canon.Lemmas.Surface.MarkedIsotopy.Proofs.Directions

/-!
# Extended morphisms and weighted mapping cylinders

A diffeomorphism `f` from a closed oriented surface to a surface `N` has a mapping cylinder, the
cylinder over `N` whose incoming end is identified with the first surface by `f`.  The mapping
cylinders of two diffeomorphisms are equivalent, relative to the ends, exactly when the
diffeomorphisms are isotopic.

The same holds for surfaces with coloured marked points, each with a direction.  Over a marked point
the cylinder then contains a ribbon, and an equivalence has to carry ribbons to ribbons.  So the
extended morphisms of `BordismB.ExtendedMorphism`, pairs of an isotopy class and an integer, are the
mapping cylinders with a weight, up to equivalence.

## Main definitions

* `BordismB.IsEquivBy W W' ψ`: the diffeomorphism `ψ` makes the bordisms `W` and `W'` equivalent.
* `FurtherNotions.MarkedExtendedSurface.ribbons Y c`: the ribbons of colour `c` over the marked points.

## Main results

* `BordismB.isotopic_iff_equiv_mappingCylinder`: mapping cylinders without marked points.
* `FurtherNotions.MarkedExtendedSurface.isotopic_iff_exists_isEquivBy`: mapping cylinders with ribbons.
* `BordismB.ExtendedMorphism.mk_eq_mk_iff_exists_isEquivBy`: extended morphisms.
-/

open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

open ClosedOrientedManifold

/-- The model vector space of a cylinder over a surface. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)

/-- The model with corners of a cylinder over a surface. -/
private abbrev I₃ :
    ModelWithCorners ℝ E₃ (ModelProd (EuclideanHalfSpace 1) (EuclideanSpace ℝ (Fin 2))) :=
  (𝓡∂ 1).prod (𝓡 2)

/-- **From cylinders to isotopies.**  Let `Θ` be a diffeomorphism of the cylinder over a closed
surface which is `φ` on one end and the identity on the other, and which keeps the segments over
marked points, with directions along the surface.  Then `φ` is isotopic to the identity by an
isotopy that keeps the marked points and the directions. -/
theorem exists_isotopy_of_cylinder {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N] [IsManifold (𝓡 2) ∞ N] [CompactSpace N] [T2Space N]
    (o : Manifold.Orientation (𝓡 2) N) {P : Set N} (hP : P.Finite)
    {v : N → EuclideanSpace ℝ (Fin 2)} (hv : ∀ p ∈ P, v p ≠ 0) {φ : N ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N}
    (ho : o.Preserves o φ) {Θ : Icc (0 : ℝ) 1 × N → Icc (0 : ℝ) 1 × N} (hΘ : ContMDiff I₃ I₃ ∞ Θ)
    (hΘi : Injective Θ) (h0 : ∀ x, Θ (0, x) = (0, φ x)) (h1 : ∀ x, Θ (1, x) = (1, x))
    (hΘP : ∀ s, ∀ p ∈ P, (Θ (s, p)).2 = p ∧ ∃ c > (0 : ℝ),
      (mfderiv I₃ I₃ Θ (s, p) ((0, v p) : E₃) : E₃).2 = c • v p) :
    ∃ Ψ : ℝ → N ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun z : ℝ × N => Ψ z.1 z.2) ∧
      Ψ 0 = Diffeomorph.refl (𝓡 2) N ∞ ∧ Ψ 1 = φ ∧ ∀ t, Surface.KeepsDirections P v (Ψ t) := by
  -- the height at the time `t`
  let σ : ℝ → Icc (0 : ℝ) 1 := fun t => projIcc 0 1 zero_le_one (Real.smoothTransition (1 - t))
  have hσ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ σ := contMDiffOn_projIcc.comp_contMDiff
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).contMDiff
    fun t => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hσ0 : σ 0 = 1 := Subtype.ext (by simp [σ, projIcc])
  have hσ1 : σ 1 = 0 := Subtype.ext (by simp [σ, projIcc])
  refine Surface.exists_isotopy_keeping_directions o hP hv ho (F := fun z => (Θ (σ z.1, z.2)).2)
    (contMDiff_snd.comp (hΘ.comp ((hσ.comp contMDiff_fst).prodMk contMDiff_snd)))
    (fun x => ?_) (fun x => ?_) (fun t x hx h => ?_) fun t p hp => ⟨(hΘP (σ t) p hp).1, ?_⟩
  · show (Θ (σ 0, x)).2 = x
    rw [hσ0, h1]
  · show (Θ (σ 1, x)).2 = φ x
    rw [hσ1, h0]
  · -- a segment over a marked point is mapped onto itself
    set p := (Θ (σ t, x)).2 with hp
    have hc : Continuous fun s : Icc (0 : ℝ) 1 => (Θ (s, p)).1 :=
      (hΘ.continuous.comp (Continuous.prodMk_left p)).fst
    obtain ⟨s, hs⟩ : (Θ (σ t, x)).1 ∈ range fun s : Icc (0 : ℝ) 1 => (Θ (s, p)).1 := by
      refine mem_range_of_exists_le_of_exists_ge hc ⟨0, ?_⟩ ⟨1, ?_⟩
      · show (Θ (0, p)).1 ≤ _
        rw [h0]
        exact Subtype.coe_le_coe.1 (Θ (σ t, x)).1.2.1
      · show _ ≤ (Θ (1, p)).1
        rw [h1]
        exact Subtype.coe_le_coe.1 (Θ (σ t, x)).1.2.2
    have h2 : Θ (s, p) = Θ (σ t, x) := Prod.ext hs (hΘP s p h).1
    have h3 : x = p := (congrArg Prod.snd (hΘi h2)).symm
    exact hx (h3 ▸ h)
  · obtain ⟨c, hc, h⟩ := (hΘP (σ t) p hp).2
    refine ⟨c, hc, ?_⟩
    rw [← h]
    have hΘs : MDifferentiableAt (𝓡 2) I₃ (fun y : N => Θ (σ t, y)) p :=
      (hΘ.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp) p
    have h2 := mfderiv_comp_apply p (g := (Prod.snd : Icc (0 : ℝ) 1 × N → N))
      (f := fun y : N => Θ (σ t, y)) mdifferentiableAt_snd hΘs (v p)
    have h3 := mfderiv_comp_apply p (g := Θ) (f := fun y : N => (σ t, y))
      (hΘ.mdifferentiable (by simp) _) (mdifferentiableAt_const.prodMk mdifferentiableAt_id) (v p)
    rw [mfderiv_snd] at h2
    rw [mfderiv_prod_right] at h3
    exact h2.trans (congrArg (fun w : E₃ => w.2) h3)

variable {M N : ClosedOrientedManifold 2}

/-- The diffeomorphism `ψ` makes the bordisms `W` and `W'` equivalent: it preserves the orientation
and agrees with the collars near the boundary, as in `BordismB.Equiv`. -/
def IsEquivBy (W W' : BordismB M N)
    (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.carrier) : Prop :=
  W.orientation.Preserves W'.orientation ψ ∧
    (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      ψ (W.inCollar p) = W'.inCollar p) ∧
    (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      ψ (W.outCollar p) = W'.outCollar p)

/-- A map of the cylinder over a surface, read in the product of the segment and the surface. -/
def readCylinder (ψ : (cylinder N).carrier → (cylinder N).carrier) :
    Icc (0 : ℝ) 1 × N.carrier → Icc (0 : ℝ) 1 × N.carrier :=
  cylinderDiffeomorph N ∘ ψ ∘ (cylinderDiffeomorph N).symm

/-- **From isotopies to cylinders.** -/
theorem exists_isEquivBy_of_isotopy {f g : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N.carrier}
    (hf : M.orientation.Preserves N.orientation f) (hg : M.orientation.Preserves N.orientation g)
    {H : ℝ → N.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N.carrier}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × N.carrier => H p.1 p.2)
    (h0 : ∀ x, H 0 x = x) (h1 : ∀ x, H 1 (f x) = g x) :
    ∃ ψ : (cylinder N).carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ (cylinder N).carrier,
      IsEquivBy ((cylinder N).relabelIn f hf) ((cylinder N).relabelIn g hg) ψ ∧
        readCylinder ψ = fun p => (p.1, H (CGP.isotopyTime p.1) p.2) := by
  obtain ⟨Φ, hΦ, -, hΦo⟩ := CGP.exists_cylinderTrack N H hH h0
  have hprof : ∀ q : EuclideanHalfSpace 1, q.1 0 < 1 / 3 →
      collarProfile (Manifold.halfLineCoord q) ≤ 1 / 3 := fun q hq =>
    (collarProfile_le_self (Manifold.halfLineCoord_nonneg q)).trans hq.le
  refine ⟨((cylinderDiffeomorph N).trans Φ).trans (cylinderDiffeomorph N).symm, ⟨?_,
    ⟨1 / 3, by norm_num, fun p hp => ?_⟩, ⟨1 / 3, by norm_num, fun p hp => ?_⟩⟩, funext hΦ⟩
  · exact ((preserves_cylinderDiffeomorph N).diffeomorph_trans hΦo).diffeomorph_trans
      (preserves_cylinderDiffeomorph_symm N)
  · refine congrArg (cylinderDiffeomorph N).symm ((hΦ _).trans (Prod.ext rfl ?_))
    show H (CGP.isotopyTime (cylinderInCollar N.carrier (p.1, f p.2)).1) (f p.2) = g p.2
    rw [CGP.isotopyTime_of_le ((cylinderInCollar_fst (p.1, f p.2)).trans_le (hprof p.1 hp)), h1]
  · refine congrArg (cylinderDiffeomorph N).symm ((hΦ _).trans (Prod.ext rfl ?_))
    show H (CGP.isotopyTime (cylinderOutCollar N.carrier p).1) p.2 = p.2
    have h2 : 2 / 3 ≤ ((cylinderOutCollar N.carrier p).1 : ℝ) := by
      have h3 : ((cylinderOutCollar N.carrier p).1 : ℝ) =
          1 - collarProfile (Manifold.halfLineCoord p.1) := cylinderOutCollar_fst _
      have h4 := hprof p.1 hp
      linarith
    rw [CGP.isotopyTime_of_ge h2, h0]

/-- An equivalence of mapping cylinders, read in the product of the segment and the surface, is the
identity on one end and the ratio of the two maps on the other. -/
theorem IsEquivBy.ends {f g : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N.carrier}
    {hf : M.orientation.Preserves N.orientation f} {hg : M.orientation.Preserves N.orientation g}
    {ψ : (cylinder N).carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ (cylinder N).carrier}
    (h : IsEquivBy ((cylinder N).relabelIn f hf) ((cylinder N).relabelIn g hg) ψ)
    (x : N.carrier) : readCylinder ψ (0, x) = (0, (f.symm.trans g) x) ∧
      readCylinder ψ (1, x) = (1, x) := by
  obtain ⟨-, ⟨ε, hε, h0⟩, ⟨δ, hδ, h1⟩⟩ := h
  have hz : (Manifold.halfLineMk 0).1 0 = 0 := by simp [Manifold.halfLineMk]
  constructor
  · have h2 := h0 (Manifold.halfLineMk 0, f.symm x) (by rw [hz]; exact hε)
    have h3 : (cylinderDiffeomorph N).symm (0, x) =
        ((cylinder N).relabelIn f hf).inCollar (Manifold.halfLineMk 0, f.symm x) := by
      refine (cylinderDiffeomorph N).injective
        (((cylinderDiffeomorph N).apply_symm_apply _).trans ?_)
      refine Eq.trans ?_ (cylinderDiffeomorph_inCollar_zero (f (f.symm x))).symm
      rw [f.apply_symm_apply]
      rfl
    show cylinderDiffeomorph N (ψ ((cylinderDiffeomorph N).symm (0, x))) = _
    rw [h3]
    exact (congrArg (cylinderDiffeomorph N) h2).trans
      (cylinderDiffeomorph_inCollar_zero (g (f.symm x)))
  · have h2 := h1 (Manifold.halfLineMk 0, x) (by rw [hz]; exact hδ)
    have h3 : (cylinderDiffeomorph N).symm (1, x) =
        ((cylinder N).relabelIn f hf).outCollar (Manifold.halfLineMk 0, x) :=
      (cylinderDiffeomorph N).injective (((cylinderDiffeomorph N).apply_symm_apply _).trans
        (cylinderDiffeomorph_outCollar_zero x).symm)
    show cylinderDiffeomorph N (ψ ((cylinderDiffeomorph N).symm (1, x))) = _
    rw [h3]
    exact (congrArg (cylinderDiffeomorph N) h2).trans (cylinderDiffeomorph_outCollar_zero x)

/-- **Mapping cylinders and isotopies.**  The mapping cylinders of two diffeomorphisms of closed
oriented surfaces are equivalent exactly when the diffeomorphisms are isotopic. -/
theorem isotopic_iff_equiv_mappingCylinder (f g : ClosedOrientedManifold.OrientedDiffeo M N) :
    f.Isotopic g ↔
      ((cylinder N).relabelIn f.1 f.2).Equiv ((cylinder N).relabelIn g.1 g.2) := by
  constructor
  · rintro ⟨F, hF, rfl, rfl⟩
    obtain ⟨ψ, hψ, -⟩ := exists_isEquivBy_of_isotopy (F 0).2 (F 1).2
      (H := fun t => (F 0).1.symm.trans (F t).1)
      (hF.comp (contMDiff_fst.prodMk ((F 0).1.symm.contMDiff.comp contMDiff_snd)))
      (fun x => (F 0).1.apply_symm_apply x) fun x => congrArg (F 1).1 ((F 0).1.symm_apply_apply x)
    exact ⟨ψ, hψ⟩
  · rintro ⟨ψ, hψ⟩
    have h := IsEquivBy.ends (f := f.1) (g := g.1) (hf := f.2) (hg := g.2) hψ
    obtain ⟨Ψ, hΨ, hΨ0, hΨ1, -⟩ := exists_isotopy_of_cylinder N.orientation finite_empty
      (v := fun _ => 0) (fun p hp => hp.elim) (φ := f.1.symm.trans g.1)
      (f.2.diffeomorph_symm.diffeomorph_trans g.2) (Θ := readCylinder ψ)
      ((cylinderDiffeomorph N).contMDiff.comp (ψ.contMDiff.comp
        (cylinderDiffeomorph N).symm.contMDiff))
      ((cylinderDiffeomorph N).injective.comp (ψ.injective.comp
        (cylinderDiffeomorph N).symm.injective))
      (fun x => (h x).1) (fun x => (h x).2) fun _ p hp => hp.elim
    refine ⟨fun t => f.trans ⟨Ψ t, N.orientation.preserves_of_diffeomorph_family Ψ hΨ hΨ0 t⟩,
      hΨ.comp (contMDiff_fst.prodMk (f.1.contMDiff.comp contMDiff_snd)), ?_, ?_⟩
    · refine OrientedDiffeo.ext fun x => ?_
      show Ψ 0 (f.1 x) = f.1 x
      rw [hΨ0]
      rfl
    · refine OrientedDiffeo.ext fun x => ?_
      show Ψ 1 (f.1 x) = g.1 x
      rw [hΨ1]
      exact congrArg g.1 (f.1.symm_apply_apply x)

end BordismB

namespace FurtherNotions.MarkedExtendedSurface

open BordismB BordismB.ClosedOrientedManifold

/-- The *ribbons* of colour `c` in the cylinder over the surface of `Y`, with its coloured marked
points: the tangent vectors of the cylinder at points over marked points of colour `c` whose
component along the surface has the direction of the marked point. -/
def ribbons (Y : MarkedExtendedSurface) (c : ℕ) :
    Set (TangentBundle ((𝓡∂ 1).prod (𝓡 2)) (Icc (0 : ℝ) 1 × Y.surface.carrier)) :=
  {V | ∃ p : Y.points, Y.colour p = c ∧ V.proj.2 = p ∧
    ∃ h : (V.snd : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)).2 ≠ 0,
      rayOfNeZero ℝ _ h = (Y.ray p : Module.Ray ℝ (EuclideanSpace ℝ (Fin 2)))}

variable {Y Y₁ Y₂ : MarkedExtendedSurface}

/-- Vectors in the directions of the marked points. -/
theorem exists_markVector (Y : MarkedExtendedSurface) :
    ∃ v : Y.surface.carrier → EuclideanSpace ℝ (Fin 2), ∀ p : Y.points, ∃ h : v p ≠ 0,
      rayOfNeZero ℝ _ h = (Y.ray p : Module.Ray ℝ (EuclideanSpace ℝ (Fin 2))) := by
  classical
  have h : ∀ r : Module.Ray ℝ (EuclideanSpace ℝ (Fin 2)), ∃ w, ∃ h : w ≠ 0, rayOfNeZero ℝ w h = r :=
    fun r => ⟨_, r.someVector_ne_zero, r.someVector_ray⟩
  choose w hw using fun p : Y.points => h (Y.ray p)
  refine ⟨fun x => if h : x ∈ Y.points then w ⟨x, h⟩ else 0, fun p => ?_⟩
  dsimp only
  rw [dif_pos p.2]
  exact hw p

/-- The colour and the ray at a marked point do not change when the point is replaced by an equal
one. -/
theorem mark_congr {p q : Y.surface.carrier} (hp : p ∈ Y.points) (hq : q ∈ Y.points) (h : p = q) :
    Y.colour ⟨p, hp⟩ = Y.colour ⟨q, hq⟩ ∧
      (Y.ray ⟨p, hp⟩ : Module.Ray ℝ (EuclideanSpace ℝ (Fin 2))) = Y.ray ⟨q, hq⟩ := by
  subst h
  exact ⟨rfl, rfl⟩

/-- A diffeomorphism which fixes the marked points is marked when it preserves the orientation and
keeps the directions. -/
theorem isMarkedDiffeo_iff_keepsDirections {v : Y.surface.carrier → EuclideanSpace ℝ (Fin 2)}
    (hv : ∀ p : Y.points, ∃ h : v p ≠ 0,
      rayOfNeZero ℝ _ h = (Y.ray p : Module.Ray ℝ (EuclideanSpace ℝ (Fin 2))))
    {φ : Y.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Y.surface.carrier} :
    (IsMarkedDiffeo Y Y φ ∧ ∀ p ∈ Y.points, φ p = p) ↔
      Y.surface.orientation.Preserves Y.surface.orientation φ ∧
        Surface.KeepsDirections Y.points v φ := by
  -- the images of the rays
  have hne : ∀ p : Y.points, v p ≠ 0 → mfderiv (𝓡 2) (𝓡 2) φ p (v p) ≠ 0 := fun p h h' =>
    h ((φ.mfderivToContinuousLinearEquiv (by simp) p).map_eq_zero_iff.1 h')
  have key : ∀ (p : Y.points) (h : v p ≠ 0), rayOfNeZero ℝ _ h =
      (Y.ray p : Module.Ray ℝ (EuclideanSpace ℝ (Fin 2))) → Module.Ray.map
        (φ.mfderivToContinuousLinearEquiv (by simp) p).toLinearEquiv (Y.ray p) =
          rayOfNeZero ℝ _ (hne p h) := fun p h hp => by
    have hp' : Y.ray p = rayOfNeZero ℝ (v p : TangentSpace (𝓡 2) (p : Y.surface.carrier)) h :=
      hp.symm
    rw [hp']
    exact Module.Ray.map_apply _ _ _
  rw [isMarkedDiffeo_iff]
  constructor
  · rintro ⟨⟨ho, -, hm⟩, hfix⟩
    refine ⟨ho, fun p hp => ⟨hfix p hp, ?_⟩⟩
    obtain ⟨hp', -, hr⟩ := hm ⟨p, hp⟩
    obtain ⟨h0, h1⟩ := hv ⟨p, hp⟩
    have h2 := (h1.trans ((mark_congr hp hp' (hfix p hp).symm).2.trans hr)).trans
      (key ⟨p, hp⟩ h0 h1)
    obtain ⟨r, hr, h3⟩ := ((ray_eq_iff _ _).1 h2).exists_pos_left h0 (hne ⟨p, hp⟩ h0)
    exact ⟨r, hr, h3.symm⟩
  · rintro ⟨ho, hk⟩
    refine ⟨⟨ho, fun q hq => ?_, fun p => ?_⟩, fun p hp => (hk p hp).1⟩
    · rwa [φ.injective ((φ.apply_symm_apply q).trans (hk q hq).1.symm)]
    · obtain ⟨h0, h1⟩ := hv p
      obtain ⟨h2, c, hc, h3⟩ := hk p p.2
      have hp : φ p ∈ Y.points := by
        rw [h2]
        exact p.2
      refine ⟨hp, (mark_congr hp p.2 h2).1, (mark_congr hp p.2 h2).2.trans ?_⟩
      refine h1.symm.trans (Eq.trans ?_ (key p h0 h1).symm)
      refine (ray_eq_iff _ _).2 ?_
      rw [h3]
      exact SameRay.sameRay_pos_smul_right _ hc

/-- The marked points do not move during an isotopy. -/
theorem apply_eq_of_isotopy {F : ℝ → MarkedDiffeo Y₁ Y₂}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × Y₁.surface.carrier => (F p.1).1 p.2)
    (t : ℝ) (p : Y₁.points) : (F t).1 p = (F 0).1 p := by
  have hc : Continuous fun t : ℝ => (F t).1 p :=
    hF.continuous.comp (continuous_id.prodMk continuous_const)
  exact isPreconnected_univ.constant_of_mapsTo Y₂.points.finite_toSet.isDiscrete hc.continuousOn
    (fun t _ => ((isMarkedDiffeo_iff.1 (F t).2).2.2 p).1) (mem_univ t) (mem_univ 0)

/-- The track of an isotopy which keeps the marked points and the directions carries ribbons to
ribbons. -/
theorem mapsTo_ribbons_track {v : Y.surface.carrier → EuclideanSpace ℝ (Fin 2)}
    (hv : ∀ p : Y.points, ∃ h : v p ≠ 0,
      rayOfNeZero ℝ _ h = (Y.ray p : Module.Ray ℝ (EuclideanSpace ℝ (Fin 2))))
    {H : ℝ → Y.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Y.surface.carrier}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × Y.surface.carrier => H p.1 p.2)
    (hk : ∀ t, Surface.KeepsDirections Y.points v (H t)) (c : ℕ) :
    MapsTo (tangentMap ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2))
      fun p : Icc (0 : ℝ) 1 × Y.surface.carrier => (p.1, H (CGP.isotopyTime p.1) p.2))
      (Y.ribbons c) (Y.ribbons c) := by
  rintro ⟨⟨s, x⟩, a, u⟩ ⟨p, hp, hx, hu, hr⟩
  dsimp only at hx
  subst hx
  obtain ⟨h0, h1⟩ := hv p
  obtain ⟨h2, d, hd, h3⟩ := hk (CGP.isotopyTime s) p p.2
  obtain ⟨r, hr0, rfl⟩ := ((ray_eq_iff h0 hu).1 (h1.trans hr.symm)).exists_pos_left h0 hu
  -- the component of the differential along the surface
  have hK : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) (𝓡 2) ∞
      fun z : Icc (0 : ℝ) 1 × Y.surface.carrier => H (CGP.isotopyTime z.1) z.2 :=
    hH.comp (((CGP.contDiff_isotopyTime.contMDiff.comp contMDiff_subtypeVal_Icc).comp
      contMDiff_fst).prodMk contMDiff_snd)
  have h4 := mfderiv_comp_apply (s, (p : Y.surface.carrier))
    (g := (Prod.snd : Icc (0 : ℝ) 1 × Y.surface.carrier → Y.surface.carrier))
    (f := fun z : Icc (0 : ℝ) 1 × Y.surface.carrier => (z.1, H (CGP.isotopyTime z.1) z.2))
    mdifferentiableAt_snd ((contMDiff_fst.prodMk hK).mdifferentiable (by simp) _)
    ((a, r • v p) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2))
  have h5 := mfderiv_prod_eq_add_apply (hK.mdifferentiable (by simp) (s, (p : Y.surface.carrier)))
    (v := ((a, r • v p) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)))
  have h6 : (fun z : Icc (0 : ℝ) 1 => H (CGP.isotopyTime z) (p : Y.surface.carrier)) =
      fun _ => (p : Y.surface.carrier) := funext fun z => (hk _ p p.2).1
  rw [mfderiv_snd] at h4
  have h7 : (mfderiv (𝓡∂ 1) (𝓡 2) (fun z : Icc (0 : ℝ) 1 =>
      H (CGP.isotopyTime z) (p : Y.surface.carrier)) s a : EuclideanSpace ℝ (Fin 2)) = 0 := by
    refine (congrArg (fun f : Icc (0 : ℝ) 1 → Y.surface.carrier =>
      (mfderiv (𝓡∂ 1) (𝓡 2) f s a : EuclideanSpace ℝ (Fin 2))) h6).trans ?_
    rw [mfderiv_const]
    rfl
  have h8 : (mfderiv ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2))
      (fun z : Icc (0 : ℝ) 1 × Y.surface.carrier => (z.1, H (CGP.isotopyTime z.1) z.2)) (s, ↑p)
      ((a, r • v p) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) :
        EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)).2 = (r * d) • v p := by
    refine h4.symm.trans (h5.trans ((congrArg₂ (fun x y : EuclideanSpace ℝ (Fin 2) => x + y) h7
      (((mfderiv (𝓡 2) (𝓡 2) (H (CGP.isotopyTime s)) p).map_smul r (v p)).trans
        (congrArg (fun x : EuclideanSpace ℝ (Fin 2) => r • x) h3))).trans ?_))
    exact (zero_add (r • d • v p)).trans (smul_smul r d (v p))
  have h9 : (r * d) • v p ≠ 0 := smul_ne_zero (mul_pos hr0 hd).ne' h0
  refine ⟨p, hp, h2, h8 ▸ h9, Eq.trans ((ray_eq_iff _ h0).2 ?_) h1⟩
  exact (congrArg (fun x : EuclideanSpace ℝ (Fin 2) => SameRay ℝ x (v p)) h8).mpr
    (SameRay.sameRay_pos_smul_left _ (mul_pos hr0 hd))

/-- **Mapping cylinders with ribbons.**  Two marked diffeomorphisms are isotopic exactly when their
mapping cylinders are equivalent by a diffeomorphism that carries ribbons to ribbons of the same
colour. -/
theorem isotopic_iff_exists_isEquivBy (f g : MarkedDiffeo Y₁ Y₂) :
    f.Isotopic g ↔ ∃ ψ : (cylinder Y₂.surface).carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯
        (cylinder Y₂.surface).carrier,
      IsEquivBy ((cylinder Y₂.surface).relabelIn f.1 f.forget.2)
        ((cylinder Y₂.surface).relabelIn g.1 g.forget.2) ψ ∧
      ∀ c, MapsTo (tangentMap ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) (readCylinder ψ))
        (Y₂.ribbons c) (Y₂.ribbons c) := by
  obtain ⟨v, hv⟩ := exists_markVector Y₂
  constructor
  · rintro ⟨F, hF, rfl, rfl⟩
    have hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
        fun p : ℝ × Y₂.surface.carrier => ((F 0).symm.trans (F p.1)).1 p.2 :=
      hF.comp (contMDiff_fst.prodMk ((F 0).1.symm.contMDiff.comp contMDiff_snd))
    obtain ⟨ψ, hψ, hψr⟩ := exists_isEquivBy_of_isotopy (F 0).forget.2 (F 1).forget.2
      (H := fun t => ((F 0).symm.trans (F t)).1) hH (fun x => (F 0).1.apply_symm_apply x)
      fun x => congrArg (F 1).1 ((F 0).1.symm_apply_apply x)
    refine ⟨ψ, hψ, fun c => ?_⟩
    rw [hψr]
    refine mapsTo_ribbons_track hv hH (fun t => ((isMarkedDiffeo_iff_keepsDirections hv).1
      ⟨((F 0).symm.trans (F t)).2, fun p hp => ?_⟩).2) c
    have h := apply_eq_of_isotopy hF t ⟨(F 0).1.symm p, (isMarkedDiffeo_iff.1 (F 0).2).2.1 p hp⟩
    exact h.trans ((F 0).1.apply_symm_apply p)
  · rintro ⟨ψ, hψ, hr⟩
    have h := IsEquivBy.ends (f := f.1) (g := g.1) (hf := f.forget.2) (hg := g.forget.2) hψ
    have hs : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞ (readCylinder ψ) :=
      (cylinderDiffeomorph Y₂.surface).contMDiff.comp (ψ.contMDiff.comp
        (cylinderDiffeomorph Y₂.surface).symm.contMDiff)
    obtain ⟨Ψ, hΨ, hΨ0, hΨ1, hΨk⟩ := exists_isotopy_of_cylinder Y₂.surface.orientation
      Y₂.points.finite_toSet (v := v) (fun p hp => (hv ⟨p, hp⟩).1) (φ := f.1.symm.trans g.1)
      (f.forget.2.diffeomorph_symm.diffeomorph_trans g.forget.2) hs
      ((cylinderDiffeomorph Y₂.surface).injective.comp (ψ.injective.comp
        (cylinderDiffeomorph Y₂.surface).symm.injective))
      (fun x => (h x).1) (fun x => (h x).2) fun s p hp => by
        obtain ⟨h0, h1⟩ := hv ⟨p, hp⟩
        have hmem : ∀ s : Icc (0 : ℝ) 1, ∃ q : Y₂.points, (readCylinder ψ (s, p)).2 = q ∧
            ∃ h : (mfderiv ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) (readCylinder ψ) (s, p)
              ((0, v p) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) :
              EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)).2 ≠ 0,
            rayOfNeZero ℝ _ h = (Y₂.ray q : Module.Ray ℝ (EuclideanSpace ℝ (Fin 2))) := fun s => by
          obtain ⟨q, -, h2⟩ := hr (Y₂.colour ⟨p, hp⟩)
            (show (⟨(s, p), (0, v p)⟩ : TangentBundle ((𝓡∂ 1).prod (𝓡 2))
              (Icc (0 : ℝ) 1 × Y₂.surface.carrier)) ∈ _ from ⟨⟨p, hp⟩, rfl, rfl, h0, h1⟩)
          exact ⟨q, h2⟩
        have hc : Continuous fun s : Icc (0 : ℝ) 1 => (readCylinder ψ (s, p)).2 :=
          (hs.continuous.comp (Continuous.prodMk_left p)).snd
        have hp' : (readCylinder ψ (s, p)).2 = p := by
          refine (isPreconnected_univ.constant_of_mapsTo Y₂.points.finite_toSet.isDiscrete
            hc.continuousOn (fun s _ => ?_) (mem_univ s) (mem_univ 1)).trans ?_
          · obtain ⟨q, hq, -⟩ := hmem s
            rw [hq]
            exact q.2
          · rw [(h p).2]
        obtain ⟨q, hq, h2, h3⟩ := hmem s
        obtain ⟨r, hr, h4⟩ := ((ray_eq_iff h0 h2).1 (h1.trans
          ((mark_congr hp q.2 (hp'.symm.trans hq)).2.trans h3.symm))).exists_pos_left h0 h2
        exact ⟨hp', r, hr, h4.symm⟩
    refine ⟨fun t => f.trans ⟨Ψ t, ((isMarkedDiffeo_iff_keepsDirections hv).2
      ⟨Y₂.surface.orientation.preserves_of_diffeomorph_family Ψ hΨ hΨ0 t, hΨk t⟩).1⟩,
      hΨ.comp (contMDiff_fst.prodMk (f.1.contMDiff.comp contMDiff_snd)), ?_, ?_⟩
    · refine MarkedDiffeo.ext fun x => ?_
      show Ψ 0 (f.1 x) = f.1 x
      rw [hΨ0]
      rfl
    · refine MarkedDiffeo.ext fun x => ?_
      show Ψ 1 (f.1 x) = g.1 x
      rw [hΨ1]
      exact congrArg g.1 (f.1.symm_apply_apply x)

/-- Two marked diffeomorphisms have the same class only if they are isotopic. -/
theorem isotopic_of_mk_eq_mk {f g : MarkedDiffeo Y₁ Y₂} (h : MarkedClass.mk f = MarkedClass.mk g) :
    f.Isotopic g := by
  replace h := Quot.eqvGen_exact h
  induction h with
  | rel f g h => exact h
  | refl f => exact ⟨fun _ => f, f.1.contMDiff.comp contMDiff_snd, rfl, rfl⟩
  | symm f g _ ih =>
    obtain ⟨F, hF, rfl, rfl⟩ := ih
    have h1 : ContDiff ℝ ∞ fun t : ℝ => 1 - t := contDiff_const.sub contDiff_id
    exact ⟨fun t => F (1 - t), hF.comp ((h1.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd),
      by simp, by simp⟩
  | trans f g h _ _ ih₁ ih₂ =>
    obtain ⟨F, hF, rfl, rfl⟩ := ih₁
    obtain ⟨G, hG, hG0, rfl⟩ := ih₂
    refine ⟨fun t => (F t).trans ((F 1).symm.trans (G t)),
      hG.comp (contMDiff_fst.prodMk ((F 1).1.symm.contMDiff.comp hF)), ?_, ?_⟩
    · refine MarkedDiffeo.ext fun x => ?_
      show (G 0).1 ((F 1).1.symm ((F 0).1 x)) = _
      rw [hG0, (F 1).1.apply_symm_apply]
    · exact MarkedDiffeo.ext fun x => congrArg (G 1).1 ((F 1).1.symm_apply_apply x)

end FurtherNotions.MarkedExtendedSurface

namespace BordismB.ExtendedMorphism

open FurtherNotions FurtherNotions.MarkedExtendedSurface

/-- **Extended morphisms are weighted mapping cylinders.**  The extended morphisms `(f, m)` and
`(g, n)` are equal exactly when the mapping cylinders of `f` and `g`, with the weights `m` and `n`,
are equivalent: the weights agree, and a diffeomorphism preserves the orientation, agrees with the
collars near the ends and carries ribbons to ribbons of the same colour. -/
theorem mk_eq_mk_iff_exists_isEquivBy {Y₁ Y₂ : MarkedExtendedSurface} (f g : MarkedDiffeo Y₁ Y₂)
    (m n : ℤ) : ((MarkedClass.mk f, m) : ExtendedMorphism Y₁ Y₂) = (MarkedClass.mk g, n) ↔
      m = n ∧ ∃ ψ : (cylinder Y₂.surface).carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯
          (cylinder Y₂.surface).carrier,
        IsEquivBy (ExtendedBordismB.mappingCylinder f.1 f.forget.2).toBordismB
          (ExtendedBordismB.mappingCylinder g.1 g.forget.2).toBordismB ψ ∧
        ∀ c, MapsTo (tangentMap ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) (readCylinder ψ))
          (Y₂.ribbons c) (Y₂.ribbons c) := by
  constructor
  · intro h
    obtain ⟨h1, rfl⟩ := Prod.ext_iff.1 h
    exact ⟨rfl, (isotopic_iff_exists_isEquivBy f g).1 (isotopic_of_mk_eq_mk h1)⟩
  · rintro ⟨rfl, h⟩
    exact congrArg (·, m) (Quot.sound ((isotopic_iff_exists_isEquivBy f g).2 h))

end BordismB.ExtendedMorphism
