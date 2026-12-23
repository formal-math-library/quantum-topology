/-
A standard handle in a ball on a cylinder over any link acts by a dot.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Handle.RimBall

/-!
# A handle in a ball of a cylinder

Let a diagram be, outside a ball, the cylinder over a framed link and in the ball the standard
handle.  Up to an isotopy, and a half turn of the ball, it crosses the sphere of the ball along
the round unknot, so it is cut there into the handle and a dotted cylinder.  If the algebra
ignores the framing of the link, its map is that of the dot, times the value of the handle.

## Main results

* `Lasagna.Diagram.exists_crosses_turned_ball`: the crossing.
* `Lasagna.Theory.totalMap_eq_smul_dotMap_of_ball`: the map.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function Bundle
open Lasagna.StandardHandle (rimPoint rimPoint_apply)
open FoamCat.KirbyColour (flatHandle flatHandle_eq_carrier flatHandle_subset
  flipCoord_mem_flatHandle)

noncomputable section

namespace Lasagna

attribute [local instance] optionOrder

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The half turn in the second and the last coordinate. -/
private def halfTurn : E4 →L[ℝ] E4 := (flipCoord 1).comp (flipCoord 3)

private theorem norm_halfTurn (x : E4) : ‖halfTurn x‖ = ‖x‖ := by
  simp [halfTurn, norm_flipCoord]

private theorem halfTurn_halfTurn (x : E4) : halfTurn (halfTurn x) = x := by
  ext j
  simp only [halfTurn, ContinuousLinearMap.comp_apply, flipCoord_apply]
  fin_cases j <;> simp

/-- A ball composed with the half turn is a ball. -/
private theorem exists_halfTurned (b : Ball (Manifold.Orientation.euclidean 4)) :
    ∃ b' : Ball (Manifold.Orientation.euclidean 4), b'.toFun = fun x => b.toFun (halfTurn x) := by
  obtain ⟨U, hU, hUc, hb, hinj, hor, -⟩ := b.exists_open'
  have hR : ContMDiff (𝓡 4) (𝓡 4) ∞ halfTurn := halfTurn.contDiff.contMDiff
  refine ⟨⟨fun x => b.toFun (halfTurn x), halfTurn ⁻¹' U, hU.preimage halfTurn.continuous,
    fun x hx => hUc ?_, hb.comp hR.contMDiffOn (mapsTo_preimage _ _),
    fun x hx y hy h => ?_, fun p hp => ?_,
    fun _ _ => BoundarylessManifold.isInteriorPoint⟩, rfl⟩
  · rwa [mem_closedBall_zero_iff, norm_halfTurn, ← mem_closedBall_zero_iff]
  · rw [← halfTurn_halfTurn x, hinj hx hy h, halfTurn_halfTurn]
  · refine Manifold.Orientation.PreservesAt.comp (g := b.toFun) (f := halfTurn) (hor _ hp)
      (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_)
      (((hb _ hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp))
      ((hR p).mdifferentiableAt (by simp))
    rw [halfTurn.fderiv]
    exact one_pos.trans_eq (det_flipCoord_pair 1 3).symm

variable {K : SphereLink}

/-- The boundary of a diagram with a centred ball of radius `1/2` lies over the link. -/
private theorem exists_of_mem_boundary {E : Diagram (fun _ : Unit => K) K}
    (hE : ∀ q ∈ closedBall (0 : E4) 1, (E.ball ()).toFun q = (1 / 2 : ℝ) • q) {y : E4}
    (hy : y ∈ E.surface.boundary) :
    ∃ q ∈ K.carrier, ∃ t : ℝ, (t = 1 ∨ t = 1 / 2) ∧ y = t • (q : E4) := by
  rw [E.boundary_eq'] at hy
  rcases hy with ⟨q, hq, rfl⟩ | hy
  · exact ⟨q, hq, 1, .inl rfl, (one_smul ℝ _).symm⟩
  · obtain ⟨⟨⟩, q, hq, rfl⟩ := mem_iUnion.1 hy
    exact ⟨q, hq, 1 / 2, .inr rfl, hE q (sphere_subset_closedBall q.2)⟩

/-- On the boundary the framing is the rayed field of the link. -/
private theorem mem_normal_of_rayField {E : Diagram (fun _ : Unit => K) K}
    (hE : ∀ q ∈ closedBall (0 : E4) 1, (E.ball ()).toFun q = (1 / 2 : ℝ) • q) {O : Set E4}
    {u : E4 → E4} (hu : ∀ q ∈ K.carrier, ∀ t : ℝ, 0 < t → t • (q : E4) ∈ O ∧
      ∃ v ∈ K.framing, v.proj = q ∧ u (t • (q : E4)) = t • sphereVec v)
    {y : E4} (hy : y ∈ E.surface.boundary) :
    y ∈ O ∧ (⟨y, u y⟩ : TangentBundle (𝓡 4) E4) ∈ E.surface.normal := by
  have hstd : ∀ q ∈ closedBall (0 : E4) 1, Ball.standard.toFun q = (1 : ℝ) • q :=
    fun q _ => (one_smul ℝ q).symm
  obtain ⟨q, hq, t, ht, rfl⟩ := exists_of_mem_boundary hE hy
  obtain ⟨hyO, v, hv, rfl, huv⟩ := hu q hq t (by rcases ht with rfl | rfl <;> norm_num)
  refine ⟨hyO, ?_⟩
  rw [huv]
  rcases ht with rfl | rfl
  · exact (E.crosses_standard'.exists_centred one_pos hstd).2 v hv
  · exact ((E.crosses' ()).exists_centred (by norm_num) hE).2 v hv

/-- **The ball is crossed along the round unknot**, after a half turn of it, by an isotopic
diagram with the same points. -/
theorem Diagram.exists_crosses_turned_ball (E : Diagram (fun _ : Unit => K) K)
    (hE : ∀ q ∈ closedBall (0 : E4) 1, (E.ball ()).toFun q = (1 / 2 : ℝ) • q)
    (b₁ : Ball (Manifold.Orientation.euclidean 4)) (hb : b₁.image ⊆ Metric.ball 0 1)
    (hfar : ∀ y ∈ b₁.image, 1 / 2 < ‖y‖)
    (hin : E.surface.carrier ∩ b₁.image = b₁.toFun '' flatHandle) :
    ∃ (b : Ball (Manifold.Orientation.euclidean 4)) (E' : Diagram (fun _ : Unit => K) K),
      E'.ball = E.ball ∧ E'.surface.carrier = E.surface.carrier ∧ E.IsIsotopicRel E' ∧
      E'.surface.Crosses b roundUnknot ∧ b.image = b₁.image ∧
      b.toFun '' flatHandle = b₁.toFun '' flatHandle ∧
      b.toFun '' flatDisc = b₁.toFun '' flatDisc ∧
      b.toFun '' Metric.ball 0 1 = b₁.toFun '' Metric.ball 0 1 ∧ b.toFun 0 = b₁.toFun 0 := by
  obtain ⟨b₂, hb₂⟩ := exists_halfTurned b₁
  have himage : ∀ {s : Set E4}, (∀ x ∈ s, halfTurn x ∈ s) → b₂.toFun '' s = b₁.toFun '' s := by
    intro s hs
    rw [hb₂]
    refine Subset.antisymm ?_ ?_ <;> rintro _ ⟨x, hx, rfl⟩
    · exact mem_image_of_mem b₁.toFun (hs x hx)
    · exact ⟨halfTurn x, hs x hx, congrArg b₁.toFun (halfTurn_halfTurn x)⟩
  have hrim : halfTurn (rimPoint 1) = rimPoint 1 ∧
      halfTurn (rimPoint Complex.I) = -rimPoint Complex.I := by
    constructor <;> ext j <;>
      simp only [halfTurn, ContinuousLinearMap.comp_apply, flipCoord_apply, rimPoint_apply] <;>
      fin_cases j <;> simp
  obtain ⟨b, ⟨hbi, hbH, hbD, hbO, hb0⟩, hor⟩ : ∃ b : Ball (Manifold.Orientation.euclidean 4),
      (b.image = b₁.image ∧ b.toFun '' flatHandle = b₁.toFun '' flatHandle ∧
        b.toFun '' flatDisc = b₁.toFun '' flatDisc ∧
        b.toFun '' Metric.ball 0 1 = b₁.toFun '' Metric.ball 0 1 ∧ b.toFun 0 = b₁.toFun 0) ∧
      ((⟨b.toFun (rimPoint 1), fderiv ℝ b.toFun (rimPoint 1) (rimPoint 1)⟩ :
          TangentBundle (𝓡 4) E4),
        (⟨b.toFun (rimPoint 1), fderiv ℝ b.toFun (rimPoint 1) (rimPoint Complex.I)⟩ :
          TangentBundle (𝓡 4) E4)) ∈ E.surface.frames := by
    have hsub : b₁.toFun '' StandardHandle.carrier ⊆ E.surface.carrier := by
      rw [← flatHandle_eq_carrier, ← hin]
      exact inter_subset_left
    rcases E.surface.rim_mem_frames_or b₁ hsub _ rfl with h | h
    · exact ⟨b₁, ⟨rfl, rfl, rfl, rfl, rfl⟩, h⟩
    refine ⟨b₂, ⟨himage ?_, himage ?_, himage ?_, himage ?_, by rw [hb₂]; simp⟩, ?_⟩
    · exact fun x hx => by simpa [norm_halfTurn] using hx
    · exact fun x hx => (flipCoord_mem_flatHandle (.inl rfl) _).2
        ((flipCoord_mem_flatHandle (.inr rfl) x).2 hx)
    · exact fun x hx => ⟨(norm_halfTurn x).trans_le hx.1,
        by simp [halfTurn, flipCoord_apply, hx.2.1], by simp [halfTurn, flipCoord_apply, hx.2.2]⟩
    · exact fun x hx => by simpa [norm_halfTurn] using hx
    obtain ⟨U, hU, hUc, hsm, -⟩ := b₁.exists_open'
    have hd : DifferentiableAt ℝ b₁.toFun (halfTurn (rimPoint 1)) := by
      rw [hrim.1]
      exact ((contMDiffOn_iff_contDiffOn.1 hsm).contDiffAt (hU.mem_nhds (hUc
        (mem_closedBall_zero_iff.2 (by rw [StandardHandle.norm_rimPoint, norm_one]))))
        ).differentiableAt (by simp)
    have e : b₂.toFun (rimPoint 1) = b₁.toFun (rimPoint 1) := by rw [hb₂]; simp only [hrim.1]
    rw [e, hb₂, show (fun x => b₁.toFun (halfTurn x)) = b₁.toFun ∘ halfTurn from rfl,
      fderiv_comp _ hd halfTurn.differentiableAt, halfTurn.fderiv]
    simp only [ContinuousLinearMap.comp_apply, hrim.1, hrim.2, map_neg]
    exact h
  obtain ⟨O, u, hO, hu, huK⟩ := K.exists_rayField
  obtain ⟨E', hEb, hEc, -, hiso, hX⟩ := E.exists_crosses_rim b
    (by rw [← flatHandle_eq_carrier, hbi, hbH]; exact hin)
    (disjoint_left.2 fun y hy hyb => by
      rw [hbi] at hy
      obtain ⟨q, -, t, ht, rfl⟩ := exists_of_mem_boundary hE hyb
      have h1 := mem_ball_zero_iff.1 (hb hy)
      have h2 := hfar _ hy
      rw [norm_smul, norm_eq_of_mem_sphere, mul_one] at h1 h2
      rcases ht with rfl | rfl <;> [norm_num at h1; norm_num at h2])
    hO hu (fun y hy => mem_normal_of_rayField hE huK hy) hor
  exact ⟨b, E', hEb, hEc, hiso, hX, hbi, hbH, hbD, hbO, hb0⟩

variable {k : Type} [CommRing k] {N : ℕ} {p : ℤ × ℤ}

/-- **A handle in a ball is a dot.**  If the algebra ignores the framing of the link and gives
every diagram of the standard handle the value `c • x`, a diagram that is a cylinder outside a
ball and the handle in it has the map `c` times that of a dot in the same part of the cylinder. -/
theorem Theory.totalMap_eq_smul_dotMap_of_ball (A : Theory.{0} k N) (hI : A.IgnoresFraming K)
    (x : A.space roundUnknot p) (c : k)
    (hcap : ∀ U : Diagram (fun e : Empty => (e.elim : SphereLink)) roundUnknot,
      U.surface.carrier = flatHandle →
      DirectSum.of (fun q => A.space roundUnknot q) (U.surface.degree N fun e : Empty => e.elim)
          (A.evaluate U (fun e : Empty => e.elim) fun e => e.elim) =
        c • DirectSum.of (fun q => A.space roundUnknot q) p x)
    {E : Diagram (fun _ : Unit => K) K}
    (hE : ∀ q ∈ closedBall (0 : E4) 1, (E.ball ()).toFun q = (1 / 2 : ℝ) • q)
    (b : Ball (Manifold.Orientation.euclidean 4)) (hb : b.image ⊆ Metric.ball 0 1)
    (hfar : ∀ y ∈ b.image, 1 / 2 < ‖y‖) (hcross : E.surface.Crosses b roundUnknot)
    (hin : E.surface.carrier ∩ b.image = b.toFun '' flatHandle)
    (hdisc : K.cone (1 / 2) ∩ b.image = b.toFun '' flatDisc)
    (hout : K.cone (1 / 2) \ b.toFun '' Metric.ball 0 1 =
      E.surface.carrier \ b.toFun '' Metric.ball 0 1)
    {I : Diagram (fun _ : Unit => K) K}
    (hIb : ∀ q ∈ closedBall (0 : E4) 1, (I.ball ()).toFun q = (1 / 2 : ℝ) • q)
    (hIc : I.surface.carrier = K.cone (1 / 2))
    {F : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => K) K} (hF : I.IsDottedOn F)
    {Z : Set E4} (hZ : IsPreconnected Z) (hZS : Z ⊆ I.surface.carrier \ I.surface.boundary)
    (hZn : Z.Nontrivial) (hbZ : b.toFun 0 ∈ Z) (hFZ : (F.ball none).toFun 0 ∈ Z) :
    A.totalMap E = c • A.dotMap F x := by
  have hdis : Disjoint (E.ball ()).image b.image := by
    refine disjoint_left.2 ?_
    rintro _ ⟨q, hq, rfl⟩ hy
    have h := hfar _ hy
    rw [hE q hq, norm_smul, Real.norm_of_nonneg (by norm_num)] at h
    linarith [mem_closedBall_zero_iff.1 hq]
  obtain ⟨D₁, D₂, hins, hD₂b, hD₂s, hD₂c, -, -, hD₁, -, -⟩ :=
    E.exists_insertion_of_crosses_outer b roundUnknot hb (fun _ => hdis) hcross
  obtain ⟨U, -, hUb, -, hinj, -, -⟩ := b.exists_open'
  have hD₁c : D₁.surface.carrier = flatHandle :=
    ((hinj.mono hUb).image_eq_image_iff D₁.carrier_subset' flatHandle_subset).1 (hD₁.trans hin)
  -- the outer part is a dotted cylinder
  obtain ⟨O, u, hO, hu, huK⟩ := K.exists_rayField
  have hstd : ∀ q ∈ closedBall (0 : E4) 1, Ball.standard.toFun q = (1 : ℝ) • q :=
    fun q _ => (one_smul ℝ q).symm
  obtain ⟨C, G, hCb, hCc, hCbd, -, hCG, hGb, hiso⟩ := I.exists_dotted_of_points D₂
    (fun _ q hq => by rw [hD₂s, hE q hq, hIb q hq])
    (by rw [hD₂b, hIc, inter_comm]; exact hdisc)
    (by rw [hD₂b, hD₂c, hIc, hout])
    (fun y hy => by
      rw [hIc] at hy ⊢
      obtain ⟨q, hq, t, ht, rfl⟩ := hy
      refine ⟨(q : E4), ?_, ?_⟩
      · refine (isPreconnected_Icc.image (fun s : ℝ => s • (q : E4))
          (continuous_id.smul continuous_const).continuousOn).subset_connectedComponentIn
          (mem_image_of_mem _ ht) ?_ ⟨1, ⟨by norm_num, le_rfl⟩, one_smul ℝ _⟩
        rintro _ ⟨s, hs, rfl⟩
        exact ⟨q, hq, s, hs, rfl⟩
      · rw [I.boundary_eq']
        exact .inl ⟨q, hq, rfl⟩)
    hO (fun y hy => (mem_normal_of_rayField hIb huK hy).1) hu
    (fun y hy => by
      refine ⟨(mem_normal_of_rayField hIb huK hy).2, ?_⟩
      obtain ⟨q, hq, t, ht, rfl⟩ := exists_of_mem_boundary hIb hy
      obtain ⟨-, v, hv, rfl, huv⟩ := huK q hq t (by rcases ht with rfl | rfl <;> norm_num)
      rw [huv]
      rcases ht with rfl | rfl
      · exact (D₂.crosses_standard'.exists_centred one_pos hstd).2 v hv
      · exact ((D₂.crosses' (some ())).exists_centred (by norm_num)
          (fun q hq => by rw [hD₂s, hE q hq])).2 v hv)
  have hdot : ∀ {p' : ℤ × ℤ} (y : A.space roundUnknot p'), A.dotMap D₂ y = A.dotMap F y :=
    fun {p'} y => by
    have hsame : A.dotMap D₂ y = A.dotMap G y :=
      DirectSum.linearMap_ext k fun d => LinearMap.ext fun w => by
        simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, Theory.dotMap_of]
        exact A.evaluate_isotopic' G D₂ hiso _ _
    rw [hsame]
    exact A.dotMap_eq_of_cylinder hI (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      (fun q hq => by rw [hCb, hIb q hq]) hIb (hCc.trans hIc) hIc hCG hF hZ
      (by rw [hCc, hCbd]; exact hZS) (by rw [hGb, hD₂b]; exact hbZ) hFZ hZn y
  refine DirectSum.linearMap_ext k fun d => LinearMap.ext fun w => ?_
  simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, LinearMap.smul_apply, Theory.totalMap_of]
  refine (A.of_evaluate_eq_of_insertion_outer D₁ D₂ E hins (fun _ => d) fun _ => w).trans ?_
  -- the label of the new ball is the value of the handle
  have hval := hcap D₁ hD₁c
  rw [← DirectSum.of_smul] at hval
  have hlabel : ∀ (q : ℤ × ℤ) (y : A.space roundUnknot q),
      DirectSum.of (fun r => A.space roundUnknot r) q y =
        DirectSum.of (fun r => A.space roundUnknot r) p (c • x) →
      A.dotMap D₂ y = A.dotMap D₂ (c • x) := fun q y hqy => by
    rcases (DFinsupp.single_eq_single_iff _ _ _ _).1 hqy with ⟨rfl, hyx⟩ | ⟨hy₀, hx₀⟩
    · rw [eq_of_heq hyx]
    · refine DirectSum.linearMap_ext k fun d => LinearMap.ext fun w => ?_
      simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, Theory.dotMap_of]
      rw [MultilinearMap.map_coord_zero _ none hy₀, MultilinearMap.map_coord_zero _ none hx₀,
        map_zero, map_zero]
  have hval' := congrFun (congrArg DFunLike.coe (hlabel _ _ hval))
    (DirectSum.of (fun r => A.space K r) d w)
  rw [Theory.dotMap_of] at hval'
  refine Eq.trans ?_ (hval'.trans ?_)
  · congr 2
    funext b
    rcases b with _ | ⟨⟩ <;> rfl
  rw [A.dotMap_smul, hdot x]
  rfl

end Lasagna

end
