/-
Tests of surgery on bordisms relative to the boundary: the empty link, equivalent bordisms, the
boundary, and an example along a knot in the 3-sphere.
-/
import Canon.Export.TQFT.BordismSurgery
import Canon.Bordism.Monoidal
import Canon.Knot.Sphere
import Canon.Knot.Standard
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Export.CGP.SphereGluing.Twist
import Canon.Lemmas.Knot.TubeExistenceCompact
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Lemmas.Manifold3.SurgeryLinkingHomology
import Canon.Clasper.FramedSurgery.Sanity

/-!
# Tests for surgery on a bordism relative to its boundary

* Every bordism is the result of the surgery on itself along the empty link, by the identity, and
  so is every equivalent bordism, by the diffeomorphism of the equivalence.
* A surgery keeps the identification of each end: it carries the boundary point of a point of the
  surface to the boundary point of the same point.  So the identity does not present a bordism
  with one end reparametrised by a diffeomorphism other than the identity.
* The open solid tori around the link and the new open solid tori avoid the boundary.
* The identity presents no surgery on a bordism along a link with a component.
* A bordism without points has no surgery onto one with a point.
* The surgery on the 3-sphere along a framed unknot, as bordisms between empty surfaces, exists.
* The framing decides the result: the surgery on the 3-sphere along the unknot framed `k` gives the
  3-sphere again exactly when `k = 1` or `k = -1`.
* A surgery stays one beside any further bordism; so surgeries along a knot exist between bordisms
  whose ends have points.
-/

noncomputable section

namespace Export.BordismSurgerySanity

open scoped Manifold ContDiff

variable {M N : BordismB.ClosedOrientedManifold 2} {W W' : BordismB M N}

/-- The origin of the half-line. -/
def start : EuclideanHalfSpace 1 := ⟨0, le_rfl⟩

/-- A bordism is the result of surgery on itself along the empty link. -/
theorem isSurgeryRelBoundary_refl (W : BordismB M N) :
    IsSurgeryRelBoundary W W (fun x : Fin 0 => x.elim0) id (fun x : Fin 0 => x.elim0) := by
  refine ⟨(Clasper.isFramedSurgery_iff_of_isEmpty _ _ _).2
    ⟨contMDiff_id, Function.bijective_id, fun x => W.orientation.preservesAt_id x⟩,
    fun x => x.elim0, ⟨1, one_pos, fun _ _ => rfl⟩,
    ⟨1, one_pos, fun _ _ => rfl⟩⟩

/-- Equivalent bordisms are results of surgery on one another along the empty link. -/
theorem exists_isSurgeryRelBoundary_of_equiv (h : W.Equiv W') :
    ∃ f, IsSurgeryRelBoundary W W' (fun x : Fin 0 => x.elim0) f (fun x : Fin 0 => x.elim0) := by
  obtain ⟨ψ, hψ, hin, hout⟩ := h
  exact ⟨ψ, (Clasper.isFramedSurgery_iff_of_isEmpty _ _ _).2 ⟨ψ.contMDiff, ψ.bijective, hψ⟩,
    fun x => x.elim0, hin, hout⟩

/-- The identification of the incoming boundary is kept. -/
theorem map_inEnd {ι : Type} {κ : ι → ℝ × ℂ → W.carrier} {f : W.carrier → W'.carrier}
    {ν : ι → ℝ × ℂ → W'.carrier} (h : IsSurgeryRelBoundary W W' κ f ν) (x : M.carrier) :
    f (W.inCollar (start, x)) = W'.inCollar (start, x) := by
  obtain ⟨ε, hε, hf⟩ := h.map_inCollar
  exact hf _ (by simpa [start] using hε)

/-- The identification of the outgoing boundary is kept. -/
theorem map_outEnd {ι : Type} {κ : ι → ℝ × ℂ → W.carrier} {f : W.carrier → W'.carrier}
    {ν : ι → ℝ × ℂ → W'.carrier} (h : IsSurgeryRelBoundary W W' κ f ν) (y : N.carrier) :
    f (W.outCollar (start, y)) = W'.outCollar (start, y) := by
  obtain ⟨ε, hε, hf⟩ := h.map_outCollar
  exact hf _ (by simpa [start] using hε)

/-- The identity does not present a bordism with the incoming end reparametrised by a
diffeomorphism other than the identity. -/
theorem not_isSurgeryRelBoundary_relabelIn (W : BordismB M N)
    (g : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M.carrier) (hg : M.orientation.Preserves M.orientation g)
    {x : M.carrier} (hx : g x ≠ x) :
    ¬ IsSurgeryRelBoundary W (W.relabelIn g hg) (fun x : Fin 0 => x.elim0) id
      (fun x : Fin 0 => x.elim0) := fun h => hx (by
  have := W.injective_inCollar (map_inEnd h x)
  exact (congrArg Prod.snd this).symm)

/-- The identity does not present a bordism with the outgoing end reparametrised by a
diffeomorphism other than the identity. -/
theorem not_isSurgeryRelBoundary_relabelOut (W : BordismB M N)
    (g : N.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N.carrier) (hg : N.orientation.Preserves N.orientation g)
    {y : N.carrier} (hy : g.symm y ≠ y) :
    ¬ IsSurgeryRelBoundary W (W.relabelOut g hg) (fun x : Fin 0 => x.elim0) id
      (fun x : Fin 0 => x.elim0) := fun h => hy (by
  have := W.injective_outCollar (map_outEnd h y)
  exact (congrArg Prod.snd this).symm)

/-- A surface with a diffeomorphism other than the identity: two copies of one surface, exchanged.
So the two tests on reparametrised ends are not empty. -/
theorem exists_sumComm_ne (S : BordismB.ClosedOrientedManifold 2) [Nonempty S.carrier] :
    ∃ x, BordismB.ClosedOrientedManifold.sumComm S S x ≠ x :=
  ⟨Sum.inl (Classical.arbitrary S.carrier), fun h => Sum.inr_ne_inl h⟩

/-- The open solid tori around the link avoid the boundary. -/
theorem tube_isInteriorPoint {ι : Type} {κ : ι → ℝ × ℂ → W.carrier}
    {f : W.carrier → W'.carrier} {ν : ι → ℝ × ℂ → W'.carrier}
    (h : IsSurgeryRelBoundary W W' κ f ν) (x : ι) {q : ℝ × ℂ} (hq : ‖q.2‖ < 1) :
    (𝓡∂ (2 + 1)).IsInteriorPoint (κ x q) := by
  obtain ⟨⟨-, hs, ho, -⟩, -⟩ := h.isFramedSurgery
  have hmem : q ∈ (Set.univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1 := ⟨trivial, by simpa using hq⟩
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) (κ x) q :=
    (((hs x).mono (Set.prod_mono le_rfl Metric.ball_subset_closedBall)).contMDiffAt
      ((isOpen_univ.prod Metric.isOpen_ball).mem_nhds hmem)).mdifferentiableAt (by simp)
  obtain ⟨B, hB, -⟩ := ho x q hmem
  exact hd.isInteriorPoint_of_surjective_mfderiv
    (fun w => (B.surjective w).imp fun v hv => (hB v).symm.trans hv)
    BoundarylessManifold.isInteriorPoint

/-- The new open solid tori avoid the boundary. -/
theorem newTube_isInteriorPoint {ι : Type} {κ : ι → ℝ × ℂ → W.carrier}
    {f : W.carrier → W'.carrier} {ν : ι → ℝ × ℂ → W'.carrier}
    (h : IsSurgeryRelBoundary W W' κ f ν) (x : ι) {q : ℝ × ℂ} (hq : ‖q.2‖ < 1) :
    (𝓡∂ (2 + 1)).IsInteriorPoint (ν x q) := by
  obtain ⟨-, -, -, -, hs, ho, -⟩ := h.isFramedSurgery
  have hmem : q ∈ (Set.univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1 := ⟨trivial, by simpa using hq⟩
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) (ν x) q :=
    ((hs x).contMDiffAt ((isOpen_univ.prod Metric.isOpen_ball).mem_nhds hmem)).mdifferentiableAt
      (by simp)
  obtain ⟨B, hB, -⟩ := ho x q hmem
  exact hd.isInteriorPoint_of_surjective_mfderiv
    (fun w => (B.surjective w).imp fun v hv => (hB v).symm.trans hv)
    BoundarylessManifold.isInteriorPoint

/-- The identity presents no surgery along a link with a component. -/
theorem not_isSurgeryRelBoundary_id {ι : Type} [Nonempty ι] (W : BordismB M N)
    (κ ν : ι → ℝ × ℂ → W.carrier) : ¬ IsSurgeryRelBoundary W W κ id ν := fun h =>
  Clasper.not_isFramedSurgery_id κ ν h.isFramedSurgery

/-- A bordism without points has no surgery onto a bordism with a point. -/
theorem not_isSurgeryRelBoundary_of_isEmpty [IsEmpty W.carrier] [Nonempty W'.carrier] {ι : Type}
    (κ : ι → ℝ × ℂ → W.carrier) (f : W.carrier → W'.carrier) (ν : ι → ℝ × ℂ → W'.carrier) :
    ¬ IsSurgeryRelBoundary W W' κ f ν := fun h => by
  have : IsEmpty ι := ⟨fun x => IsEmpty.false (κ x (0, 0))⟩
  obtain ⟨-, hb, -⟩ := (Clasper.isFramedSurgery_iff_of_isEmpty _ _ _).1 h.isFramedSurgery
  obtain ⟨p, -⟩ := hb.2 (Classical.arbitrary W'.carrier)
  exact IsEmpty.false p

section Example

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y]
  [IsManifold I ∞ Y] {o : Manifold.Orientation I Y}
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {Y₁ : Type*} [TopologicalSpace Y₁] [ChartedSpace H₁ Y₁]
  [IsManifold I₁ ∞ Y₁] {o₁ : Manifold.Orientation I₁ Y₁}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {Y' : Type*} [TopologicalSpace Y'] [ChartedSpace H' Y']
  [IsManifold I' 1 Y'] {o' : Manifold.Orientation I' Y'} {ι : Type*}

/-- A diffeomorphism of the manifold that is operated on carries a surgery to a surgery. -/
theorem isFramedSurgery_source_diffeomorph [T2Space Y] {κ : ι → ℝ × ℂ → Y} {f : Y → Y'}
    {ν : ι → ℝ × ℂ → Y'} (h : Clasper.IsFramedSurgery o κ o' f ν)
    (Φ : Y ≃ₘ^∞⟮I, I₁⟯ Y₁) (hΦ : o.Preserves o₁ Φ) (hΦ' : o₁.Preserves o Φ.symm) :
    Clasper.IsFramedSurgery o₁ (fun x => Φ ∘ κ x) o' (f ∘ Φ.symm) ν := by
  obtain ⟨⟨hfin, hκs, hκo, hκi⟩, hf, hinj, hor, hν, hνor, hνinj, hcore, hcover, hswap⟩ := h
  have hcl : IsClosed (Clasper.GraphClasper.tubeCores κ) :=
    (Clasper.IsFramedTubes.isCompact_tubeCores ⟨hfin, hκs, hκo, hκi⟩).isClosed
  have hball : IsOpen ((Set.univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1) :=
    isOpen_univ.prod Metric.isOpen_ball
  have hmem : ∀ p, p ∈ (Clasper.GraphClasper.tubeCores fun x => Φ ∘ κ x)ᶜ ↔
      Φ.symm p ∈ (Clasper.GraphClasper.tubeCores κ)ᶜ := fun p => by
    refine not_congr ?_
    simp only [Clasper.GraphClasper.tubeCores, Set.mem_iUnion, Set.mem_range, Function.comp_apply]
    exact exists_congr fun x => exists_congr fun t =>
      ⟨fun e => by rw [← e, Φ.symm_apply_apply], fun e => by rw [e, Φ.apply_symm_apply]⟩
  have himage : (f ∘ Φ.symm) '' (Clasper.GraphClasper.tubeCores fun x => Φ ∘ κ x)ᶜ =
      f '' (Clasper.GraphClasper.tubeCores κ)ᶜ := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, (hmem p).1 hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨Φ p, (hmem _).2 (by rwa [Φ.symm_apply_apply]), by simp⟩
  refine ⟨⟨hfin, fun x => Φ.contMDiff.comp_contMDiffOn (hκs x), fun x q hq => ?_,
    fun x x' q hq q' hq' => Φ.injective.eq_iff.trans (hκi x x' q hq q' hq')⟩,
    hf.comp Φ.symm.contMDiff.contMDiffOn fun p hp => (hmem p).1 hp,
    fun p hp q hq e => Φ.symm.injective (hinj ((hmem p).1 hp) ((hmem q).1 hq) e),
    fun p hp => ?_, hν, hνor, hνinj, fun x s => by rw [himage]; exact hcore x s,
    by rw [himage]; exact hcover, fun x t φ r hr => by simpa using hswap x t φ r hr⟩
  · exact (hΦ _).comp (hκo x q hq) (Φ.contMDiff.mdifferentiable (by simp) _)
      (((hκs x).mono (Set.prod_mono le_rfl Metric.ball_subset_closedBall)).contMDiffAt
        (hball.mem_nhds hq) |>.mdifferentiableAt (by simp))
  · exact (hor _ ((hmem p).1 hp)).comp (hΦ' p)
      ((hf.contMDiffAt (hcl.isOpen_compl.mem_nhds ((hmem p).1 hp))).mdifferentiableAt (by simp))
      (Φ.symm.contMDiff.mdifferentiable (by simp) _)

end Example

/-- The 3-sphere with its standard orientation. -/
def threeSphere : BordismB.ClosedOrientedManifold 3 where
  carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
  orientation := Manifold.sphereOrientation 3

open Clasper in
/-- A surgery keeps to its component: with any further bordism placed beside both, it is still a
surgery relative to the boundary, now with the ends of the further bordism too. -/
theorem isSurgeryRelBoundary_sum {P Q : BordismB.ClosedOrientedManifold 2} {ι : Type}
    {κ : ι → ℝ × ℂ → W.carrier} {f : W.carrier → W'.carrier} {ν : ι → ℝ × ℂ → W'.carrier}
    (h : IsSurgeryRelBoundary W W' κ f ν) (V : BordismB P Q) :
    IsSurgeryRelBoundary (W.sum V) (W'.sum V) (fun x => Sum.inl ∘ κ x) (Sum.map f id)
      (fun x => Sum.inl ∘ ν x) := by
  obtain ⟨⟨⟨hfin, hκs, hκo, hκi⟩, hf, hinj, hor, hν, hνor, hνinj, hcore, hcover, hswap⟩, hint,
    ⟨ε, hε, hin⟩, ⟨δ, hδ, hout⟩⟩ := h
  have hl : ∀ p : W.carrier, (Sum.inl p : W.carrier ⊕ V.carrier) ∈
      GraphClasper.tubeCores (fun x => Sum.inl ∘ κ x) ↔ p ∈ GraphClasper.tubeCores κ :=
    fun p => by simp [GraphClasper.tubeCores]
  have hr : ∀ v : V.carrier, (Sum.inr v : W.carrier ⊕ V.carrier) ∉
      GraphClasper.tubeCores (fun x => Sum.inl ∘ κ x) :=
    fun v => by simp [GraphClasper.tubeCores]
  have hcl : IsClosed (GraphClasper.tubeCores κ) :=
    (IsFramedTubes.isCompact_tubeCores ⟨hfin, hκs, hκo, hκi⟩).isClosed
  refine ⟨⟨⟨hfin, fun x => ContMDiff.inl.comp_contMDiffOn (hκs x),
      fun x q hq => (Manifold.Orientation.preservesAt_inl_comp_iff _ _ _ _ _).2 (hκo x q hq),
      fun x x' q hq q' hq' => Sum.inl_injective.eq_iff.trans (hκi x x' q hq q' hq')⟩,
      ?_, ?_, ?_, fun x => ContMDiff.inl.comp_contMDiffOn (hν x),
      fun x q hq => (Manifold.Orientation.preservesAt_inl_comp_iff _ _ _ _ _).2 (hνor x q hq),
      fun x x' q hq q' hq' => Sum.inl_injective.eq_iff.trans (hνinj x x' q hq q' hq'),
      ?_, ?_, fun x t φ r hr => congrArg Sum.inl (hswap x t φ r hr)⟩,
    fun x t => ?_, ⟨min ε 1, lt_min hε one_pos, ?_⟩, ⟨min δ 1, lt_min hδ one_pos, ?_⟩⟩
  · rintro (p | v) hp
    · have hp' : p ∈ (GraphClasper.tubeCores κ)ᶜ := fun hc => hp ((hl p).2 hc)
      refine ContMDiffAt.contMDiffWithinAt ?_
      have hret : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞
          (Sum.elim id (fun _ : V.carrier => p)) := contMDiff_id.sumElim contMDiff_const
      refine ((ContMDiff.inl.contMDiffAt.comp p (hf.contMDiffAt (hcl.isOpen_compl.mem_nhds hp'))).comp
        (Sum.inl p) hret.contMDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_range_inl.mem_nhds ⟨p, rfl⟩] with w hw
      obtain ⟨q, rfl⟩ := hw
      rfl
    · refine ContMDiffAt.contMDiffWithinAt ?_
      have hret : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞
          (Sum.elim (fun _ : W.carrier => v) id) := contMDiff_const.sumElim contMDiff_id
      refine (ContMDiff.inr.comp hret).contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_range_inr.mem_nhds ⟨v, rfl⟩] with w hw
      obtain ⟨q, rfl⟩ := hw
      rfl
  · rintro (p | v) hp (q | w) hq e
    · exact congrArg Sum.inl (hinj (fun hc => hp ((hl p).2 hc)) (fun hc => hq ((hl q).2 hc))
        (Sum.inl_injective e))
    · exact (Sum.inl_ne_inr e).elim
    · exact (Sum.inr_ne_inl e).elim
    · exact congrArg Sum.inr (Sum.inr_injective e)
  · rintro (p | v) hp
    · exact (Manifold.Orientation.preservesAt_sumMap_inl_iff _ _ _ _ _ _ _).2
        (hor p fun hc => hp ((hl p).2 hc))
    · exact (Manifold.Orientation.preservesAt_sumMap_inr_iff _ _ _ _ _ _ _).2
        (V.orientation.preservesAt_id v)
  · rintro x s ⟨(p | v), hp, e⟩
    · exact hcore x s ⟨p, fun hc => hp ((hl p).2 hc), Sum.inl_injective e⟩
    · exact Sum.inr_ne_inl e
  · refine Set.eq_univ_of_forall ?_
    rintro (q | v)
    · rcases (hcover.symm ▸ Set.mem_univ q :) with ⟨p, hp, rfl⟩ | hq
      · exact Or.inl ⟨Sum.inl p, fun hc => hp ((hl p).1 hc), rfl⟩
      · obtain ⟨x, z, hz, rfl⟩ := Set.mem_iUnion.1 hq
        exact Or.inr (Set.mem_iUnion.2 ⟨x, z, hz, rfl⟩)
    · exact Or.inl ⟨Sum.inr v, hr v, rfl⟩
  · exact ModelWithCorners.interiorPoint_inl _ (hint x t)
  · rintro ⟨t, y | y⟩ ht
    · exact congrArg Sum.inl (hin (t, y) (lt_of_lt_of_le ht (min_le_left _ _)))
    · rfl
  · rintro ⟨t, y | y⟩ ht
    · exact congrArg Sum.inl (hout (t, y) (lt_of_lt_of_le ht (min_le_left _ _)))
    · rfl

/-- The 2-sphere with its standard orientation. -/
def twoSphere : BordismB.ClosedOrientedManifold 2 where
  carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  orientation := Manifold.sphereOrientation 2

/-- Example: surgery on the 3-sphere along a framed unknot, as closed bordisms between empty
surfaces. -/
theorem exists_isSurgeryRelBoundary_unknot :
    ∃ (W W' : BordismB (BordismB.ClosedOrientedManifold.empty 2) (BordismB.ClosedOrientedManifold.empty 2))
      (κ : Fin 1 → ℝ × ℂ → W.carrier) (f : W.carrier → W'.carrier)
      (ν : Fin 1 → ℝ × ℂ → W'.carrier), IsSurgeryRelBoundary W W' κ f ν := by
  obtain ⟨T, hT⟩ := Knot.Link.exists_tube_of_compactSpace
    Knot.unknot.toSphere (Manifold.sphereOrientation 3)
  obtain ⟨N, f, ν, h⟩ := Clasper.exists_isFramedSurgery_of_tube threeSphere T hT
  let ΦY := Manifold.OverHalfSpace.diffeomorph 3 threeSphere.carrier ∞
  let ΦN := Manifold.OverHalfSpace.diffeomorph 3 N.carrier ∞
  obtain ⟨oY, hoY, -⟩ :=
    Manifold.Orientation.existsUnique_preserves_diffeomorph (by simp) threeSphere.orientation ΦY
  obtain ⟨oN, hoN, -⟩ :=
    Manifold.Orientation.existsUnique_preserves_diffeomorph (by simp) N.orientation ΦN
  have h₂ := isFramedSurgery_source_diffeomorph (h.comp_diffeomorph ΦN hoN) ΦY hoY
    hoY.diffeomorph_symm
  refine ⟨BordismB.ofClosed _ oY, BordismB.ofClosed _ oN, _, _, _, h₂, ?_,
    ⟨1, one_pos, fun q => isEmptyElim q.2⟩, ⟨1, one_pos, fun q => isEmptyElim q.2⟩⟩
  intro x t
  exact BoundarylessManifold.isInteriorPoint (I := 𝓡∂ 3)
    (M := Manifold.OverHalfSpace 3 threeSphere.carrier)

/-- Surgery on the 3-sphere, as a bordism between empty surfaces, along the unknot with the
framing `k` gives the 3-sphere again exactly when `k` is `1` or `-1`: the parallels of the solid
torus, and not its meridians, bound discs afterwards. -/
theorem exists_isSurgeryRelBoundary_sphere_iff (k : ℤ) :
    (∃ (f : (BordismB.sphere 2).carrier → (BordismB.sphere 2).carrier)
      (ν : Fin 1 → ℝ × ℂ → (BordismB.sphere 2).carrier),
      IsSurgeryRelBoundary (BordismB.sphere 2) (BordismB.sphere 2)
        (fun i q => Knot.SphereTube.tube k i q) f ν) ↔ k = 1 ∨ k = -1 := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
  let Φ : S ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ (BordismB.sphere 2).carrier := Manifold.OverHalfSpace.diffeomorph 3 S ∞
  have hΦ : (Manifold.sphereOrientation 3).Preserves (BordismB.sphere 2).orientation Φ :=
    Manifold.ModelChange.preserves_equiv _ _ _
  have hΦ' : (BordismB.sphere 2).orientation.Preserves (Manifold.sphereOrientation 3) Φ.symm :=
    hΦ.diffeomorph_symm
  constructor
  · rintro ⟨f, ν, h⟩
    have h1 := isFramedSurgery_source_diffeomorph
      (h.isFramedSurgery.comp_diffeomorph Φ.symm hΦ') Φ.symm hΦ' hΦ
    have h2 := (Clasper.exists_isFramedSurgery_iff_isOrientedDehnSurgery
      (Knot.SphereTube.tube k)).1 ⟨_, _, h1⟩
    have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
    obtain ⟨x⟩ : Nonempty S := inferInstance
    obtain ⟨e⟩ := h2.nonempty_abelianization_mulEquiv_zmod_sphereLinkingNumber x
    rw [Knot.SphereTube.sphereLinkingNumber_corePair_tube, zero_add, one_mul] at e
    have : Subsingleton (Abelianization (FundamentalGroup S x)) :=
      (QuotientGroup.mk_surjective (s := commutator _)).subsingleton
    have h3 : Subsingleton (ZMod k.natAbs) :=
      (e.toEquiv.trans Multiplicative.toAdd).symm.subsingleton
    rwa [ZMod.subsingleton_iff, Int.natAbs_eq_iff] at h3
  · intro hk
    obtain ⟨f, ν, h⟩ := (Clasper.exists_isFramedSurgery_iff_isOrientedDehnSurgery
      (Knot.SphereTube.tube k)).2
        (Export.SphereGluing.isSurgeryMap_circleTwist hk).isOrientedDehnSurgery
    exact ⟨_, _, isFramedSurgery_source_diffeomorph (h.comp_diffeomorph Φ hΦ) Φ hΦ hΦ',
      fun x t => BoundarylessManifold.isInteriorPoint (I := 𝓡∂ 3) (M := Manifold.OverHalfSpace 3 S),
      ⟨1, one_pos, fun q => isEmptyElim q.2⟩, ⟨1, one_pos, fun q => isEmptyElim q.2⟩⟩

/-- Example: a surgery along a knot in a bordism whose two ends have points, the 3-sphere beside
the cylinder on the 2-sphere. -/
theorem exists_isSurgeryRelBoundary_ends :
    ∃ (M N : BordismB.ClosedOrientedManifold 2) (W W' : BordismB M N)
      (κ : Fin 1 → ℝ × ℂ → W.carrier) (f : W.carrier → W'.carrier)
      (ν : Fin 1 → ℝ × ℂ → W'.carrier),
      Nonempty M.carrier ∧ Nonempty N.carrier ∧ IsSurgeryRelBoundary W W' κ f ν := by
  obtain ⟨W, W', κ, f, ν, h⟩ := exists_isSurgeryRelBoundary_unknot
  obtain ⟨y⟩ : Nonempty twoSphere.carrier :=
    (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
  exact ⟨_, _, _, _, _, _, _, ⟨Sum.inr y⟩, ⟨Sum.inr y⟩,
    isSurgeryRelBoundary_sum h (BordismB.cylinder twoSphere)⟩

end Export.BordismSurgerySanity

end
