/-
Reversed parallels of a tube and the gl₂ maps of collared diagrams between them.
-/
import Canon.Bridge.Proofs.Lasagna.CableBraid.Assembly.CableRecord
import Canon.Lasagna.KhovanovTheory.Proofs.Recolour.Shells
import Canon.Lasagna.SphereProduct.Proofs.Shapes.Flipped
import Canon.Lasagna.SphereProduct.Proofs.Shapes.TubeTransport
import Canon.Lemmas.Lasagna.CableBraid.Model.EveryTube
import Canon.Lemmas.Lasagna.GlTwo.Framing.VerticalNumber
import Canon.Lemmas.Lasagna.SphereSquare.Cut.EndLink
import Canon.Lemmas.Lasagna.Twist.ShellTransport
import Canon.Lemmas.Lasagna.Twist.Shells.OfCollars

/-!
# Reversed parallels in a tube

Two links made of the parallels of a tube at the same real places of the open disc, with
independent directions, have isomorphic gl₂ homology, the bidegree moved by half the change of
the framing number.  Collared diagrams in the cone over the tube with equal points commute with
the isomorphisms up to one sign: the end of an isotopy carries the tube to a narrow model tube,
where the links are mirrors of drawn links and the diagrams shells of cobordisms.

## Main definitions and results

* `Lasagna.flipNumber K K'`: half the change of the framing number.
* `Lasagna.Theory.IsKhRTwo.exists_tubeFlips`: the isomorphisms and the squares.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Filter

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The sphere `S³`. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- Half the change of the framing number. -/
def flipNumber (K K' : SphereLink) : ℤ :=
  (GlTwo.framingNumber K' - GlTwo.framingNumber K) / 2

/-- Cobordisms with the same surface between links with the same points have the same points. -/
theorem carrier_eq_of_surface_eq {n₀ n₁ n₀' n₁' : ℕ} {X : Knot.Link (𝓡 3) E3 n₀}
    {Y : Knot.Link (𝓡 3) E3 n₁} {X' : Knot.Link (𝓡 3) E3 n₀'} {Y' : Knot.Link (𝓡 3) E3 n₁'}
    (S : Knot.LinkCobordism X Y) (S' : Knot.LinkCobordism X' Y') (hX : X'.carrier = X.carrier)
    (hY : Y'.carrier = Y.carrier) (h : S'.surface = S.surface) : S'.carrier = S.carrier := by
  obtain ⟨ε, hε, hb⟩ := S.bottom'
  obtain ⟨ε', hε', hb'⟩ := S'.bottom'
  obtain ⟨η, hη, ht⟩ := S.top'
  obtain ⟨η', hη', ht'⟩ := S'.top'
  ext ⟨x, t⟩
  rcases lt_or_ge t 0 with h0 | h0
  · rw [(hb t (h0.trans hε)).1, (hb' t (h0.trans hε')).1, hX]
  rcases lt_or_ge 1 t with h1 | h1
  · rw [(ht t (by linarith)).1, (ht' t (by linarith)).1, hY]
  · exact ⟨fun hx => (h.subset ⟨hx, h0, h1⟩).1, fun hx => (h.symm.subset ⟨hx, h0, h1⟩).1⟩

/-- Vertical mirrors with the same points are mirrors of links with the same points. -/
theorem IsVerticalMirror.link_carrier_eq {n n' : ℕ} {K K' : SphereLink}
    {X : Knot.Link (𝓡 3) E3 n} {X' : Knot.Link (𝓡 3) E3 n'} (hK : IsVerticalMirror K X)
    (hK' : IsVerticalMirror K' X') (h : K'.carrier = K.carrier) : X'.carrier = X.carrier := by
  ext x
  rw [← stereoInv_mirrorMap_mem_iff hK, ← stereoInv_mirrorMap_mem_iff hK', h]

section Carried

variable {L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Knot.Tube L}
  {T' : Knot.Tube L'} {Ξ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}

/-- Links placed in carried tubes are carried. -/
theorem Shape.IsPlaced.of_isMappedTo
    (hT : ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → Ξ (T i (t, w)) = T' i (t, w)) {K K₁ : SphereLink}
    (h : K.IsMappedTo Ξ K₁) {σ : Type} {cmp : σ → Fin m} {place : σ → ℂ} {dir : σ → ℝ}
    (hK : IsPlaced T K cmp place dir) (hin : ∀ a, ‖place a‖ < 1) :
    IsPlaced T' K₁ cmp place dir := by
  have hcurve : ∀ a, (Ξ ∘ fun s : ℝ => T (cmp a) (dir a * s, place a)) =
      fun s => T' (cmp a) (dir a * s, place a) := fun a => funext fun s => hT _ _ _ (hin a).le
  have hd : ∀ a t, MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3)
      (fun s : ℝ => T (cmp a) (dir a * s, place a)) t := fun a t =>
    ((T.contMDiff (cmp a)).mdifferentiable (by simp) _).comp t
      ((differentiableAt_id.const_mul (dir a)).mdifferentiableAt.prodMk mdifferentiableAt_const)
  have key : ∀ a t (c : ℝ), tangentMap (𝓡 3) (𝓡 3) Ξ ⟨T (cmp a) (dir a * t, place a),
        c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => T (cmp a) (dir a * s, place a)) t (1 : ℝ)⟩ =
      ⟨T' (cmp a) (dir a * t, place a),
        c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => T' (cmp a) (dir a * s, place a)) t (1 : ℝ)⟩ := by
    intro a t c
    refine Bundle.TotalSpace.ext (congrFun (hcurve a) t) (heq_of_eq ?_)
    rw [← hcurve a, mfderiv_comp t (Ξ.mdifferentiable (by simp) _) (hd a t)]
    exact map_smul _ _ _
  refine ⟨hK.dir_sq, hK.place_injective, ?_, ?_⟩
  · rw [← h.1, hK.tangents_eq]
    ext v
    constructor
    · rintro ⟨_, ⟨a, t, c, hc, rfl⟩, rfl⟩
      exact ⟨a, t, c, hc, key a t c⟩
    · rintro ⟨a, t, c, hc, rfl⟩
      exact ⟨_, ⟨a, t, c, hc, rfl⟩, key a t c⟩
  · rw [← h.2, hK.framing_eq]
    ext v
    constructor
    · rintro ⟨_, ⟨a, t, rfl⟩, rfl⟩
      exact ⟨a, t, tangentMap_parallelField hT (hin a) _ _ _⟩
    · rintro ⟨a, t, rfl⟩
      exact ⟨_, ⟨a, t, rfl⟩, tangentMap_parallelField hT (hin a) _ _ _⟩

variable {W : CableBraid.Winding m} {ε : ℝ}

/-- **Tubular shells are carried to shells of cobordisms** in a model tube; their maps correspond
and their points are the images of the points along the rays. -/
theorem Diagram.IsTubularShell.exists_shell (hmod : W.IsModelTube ε T')
    (hi : Manifold.IsSmoothlyIsotopicRefl Ξ)
    (hT : ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → Ξ (T i (t, w)) = T' i (t, w))
    {K M K₁ M₁ : SphereLink} {E : Diagram (fun _ : Unit => K) M} (hE : E.IsTubularShell T)
    (hK : K.IsMappedTo Ξ K₁) (hM : M.IsMappedTo Ξ M₁) {n n' : ℕ}
    {X : Knot.Link (𝓡 3) E3 n} {Y : Knot.Link (𝓡 3) E3 n'}
    (hX : IsVerticalMirror K₁ X) (hY : IsVerticalMirror M₁ Y) :
    ∃ (S : Knot.LinkCobordism X Y) (E₁ : Diagram (fun _ : Unit => K₁) M₁),
      E₁.IsShellOf S ∧
      (∀ y, y ∈ E₁.surface.carrier ↔
        ∃ p : S3, ∃ r ∈ Icc (1 / 2 : ℝ) 1, r • (p : E4) ∈ E.surface.carrier ∧
          y = r • (Ξ p : E4)) ∧
      ∀ {R : Type} [CommRing R] {N : ℕ} (A : Theory.{0} R N),
        A.totalMap E₁ ∘ₗ (A.transportSum Ξ (preserves_of_isotopicRefl hi) K K₁ hK).toLinearMap =
          (A.transportSum Ξ (preserves_of_isotopicRefl hi) M M₁ hM).toLinearMap ∘ₗ
            A.totalMap E := by
  obtain ⟨Φ, E₁, hn, hΦ, hb, hcar, hev⟩ := E.exists_carried_radial hi hK hM hE.ball_eq
  have hpolar : ∀ z : E4, z ≠ 0 → ∃ p : S3, z = ‖z‖ • (p : E4) := fun z hz =>
    ⟨⟨‖z‖⁻¹ • z, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]⟩,
      by simp [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hz)]⟩
  have hpts : ∀ y, y ∈ E₁.surface.carrier ↔
      ∃ p : S3, ∃ r ∈ Icc (1 / 2 : ℝ) 1, r • (p : E4) ∈ E.surface.carrier ∧
        y = r • (Ξ p : E4) := fun y => by
    rw [hcar]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨hr, -⟩ := norm_mem_of_mem_carrier hE.ball_eq hz
      obtain ⟨p, e⟩ := hpolar z (fun h => by rw [h, norm_zero] at hr; linarith [hr.1])
      exact ⟨p, ‖z‖, hr, e ▸ hz, (congrArg Φ e).trans (hΦ p _ hr.1)⟩
    · rintro ⟨p, r, hr, hz, rfl⟩
      exact ⟨_, hz, hΦ p r hr.1⟩
  have hpole : ∀ y ∈ E₁.surface.carrier, y 3 ≠ ‖y‖ := by
    intro y hy
    obtain ⟨p, r, hr, hz, rfl⟩ := (hpts y).1 hy
    obtain ⟨i, t, w, hw, e⟩ := hE.mem_tube _ hz
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (by linarith [hr.1])] at e
    have hp : p = T i (t, w) :=
      Subtype.ext (smul_right_injective E4 (show r ≠ 0 by linarith [hr.1]) e)
    rw [hp, hT i t w hw, hmod.2, norm_smul, norm_eq_of_mem_sphere, mul_one,
      Real.norm_of_nonneg (by linarith [hr.1]), PiLp.smul_apply, smul_eq_mul]
    intro h
    exact Knot.stereoInv_apply_three_ne_one (W.tubePoint ε i (t, w))
      (mul_left_cancel₀ (show r ≠ 0 by linarith [hr.1]) (h.trans (mul_one r).symm))
  have hmem : ∀ (q : S3) (r : ℝ), r ∈ Icc (1 / 2 : ℝ) 1 →
      (r • (q : E4) ∈ E₁.surface.carrier ↔ r • (Ξ.symm q : E4) ∈ E.surface.carrier) := by
    intro q r hr
    rw [hpts]
    constructor
    · rintro ⟨p, u, hu, hz, e⟩
      have e' := congrArg norm e
      rw [norm_smul, norm_smul, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one, mul_one,
        Real.norm_of_nonneg (by linarith [hr.1]), Real.norm_of_nonneg (by linarith [hu.1])] at e'
      subst e'
      have hq : q = Ξ p :=
        Subtype.ext (smul_right_injective E4 (show r ≠ 0 by linarith [hr.1]) e)
      rwa [hq, Ξ.symm_apply_apply]
    · exact fun h => ⟨Ξ.symm q, r, hr, h, by rw [Ξ.apply_symm_apply]⟩
  have himg : ∀ {J J₁ : SphereLink}, J.IsMappedTo Ξ J₁ → ∀ q : S3,
      (q ∈ J₁.carrier ↔ Ξ.symm q ∈ J.carrier) := fun {J J₁} hJ q => by
    rw [OrientedFramedLink.carrier_eq_image hJ]
    exact ⟨fun ⟨p, hp, e⟩ => e ▸ (Ξ.symm_apply_apply p).symm ▸ hp,
      fun h => ⟨_, h, Ξ.apply_symm_apply q⟩⟩
  obtain ⟨δ, hδ, hin⟩ := hE.collar_in
  obtain ⟨δ', hδ', hout⟩ := hE.collar_out
  set d := min (min δ δ') (1 / 4 : ℝ) with hd
  have d1 : d ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have d2 : d ≤ δ' := (min_le_left _ _).trans (min_le_right _ _)
  have d3 : d ≤ 1 / 4 := min_le_right _ _
  obtain ⟨S, hS⟩ := Diagram.IsShellOf.exists_of_collars hX hY E₁
    (fun p hp => hb.symm ▸ hE.ball_eq p hp) hpole
    (δ := d) (lt_min (lt_min hδ hδ') (by norm_num))
    (fun q r hr => by
      rw [hmem q r ⟨hr.1, by linarith [hr.2]⟩, hin _ r ⟨hr.1, by linarith [hr.2]⟩, himg hK])
    (fun q r hr => by
      rw [hmem q r ⟨by linarith [hr.1], hr.2⟩, hout _ r ⟨by linarith [hr.1], hr.2⟩, himg hM])
  refine ⟨S, E₁, hS, hpts, fun A => DirectSum.linearMap_ext _ fun p => LinearMap.ext fun x => ?_⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, DirectSum.lof_eq_of,
    Theory.transportSum_of, Theory.totalMap_of]
  exact hev A p x

end Carried

/-- Isomorphisms that move the degree, together. -/
theorem exists_shiftedSum {R : Type} [CommRing R] {ι : Type} [DecidableEq ι]
    {V W : ι → Type} [∀ p, AddCommGroup (V p)] [∀ p, Module R (V p)]
    [∀ p, AddCommGroup (W p)] [∀ p, Module R (W p)] (e : ι ≃ ι)
    (θ : ∀ p, V p ≃ₗ[R] W (e p)) :
    ∃ Θ : (⨁ p, V p) ≃ₗ[R] ⨁ p, W p,
      ∀ p v, Θ (DirectSum.of V p v) = DirectSum.of W (e p) (θ p v) := by
  let f : (⨁ p, V p) →ₗ[R] ⨁ p, W p :=
    DirectSum.toModule R ι _ fun p => (DirectSum.lof R ι W (e p)).comp (θ p).toLinearMap
  have hf : ∀ p v, f (DirectSum.of V p v) = DirectSum.of W (e p) (θ p v) := fun p v => by
    show DirectSum.toModule R ι _ _ (DirectSum.lof R ι V p v) = _
    rw [DirectSum.toModule_lof]
    rfl
  have hcomp : ∀ (v : ⨁ p, V p) p, f v (e p) = θ p (v p) := fun v p => by
    induction v using DirectSum.induction_on with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | of q w =>
      rw [hf]
      rcases eq_or_ne q p with rfl | h
      · rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
      · rw [DirectSum.of_eq_of_ne _ _ _ (fun h' => h (e.injective h'.symm)),
          DirectSum.of_eq_of_ne _ _ _ (Ne.symm h), map_zero]
  refine ⟨LinearEquiv.ofBijective f ⟨fun a b hab => DFinsupp.ext fun p => ?_, fun w => ?_⟩, hf⟩
  · show a p = b p
    exact (θ p).injective (by rw [← hcomp, ← hcomp, hab])
  · induction w using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | add a b ha hb =>
      obtain ⟨x, rfl⟩ := ha
      obtain ⟨y, rfl⟩ := hb
      exact ⟨x + y, map_add _ _ _⟩
    | of q w =>
      obtain ⟨p, rfl⟩ := e.surjective q
      exact ⟨DirectSum.of V p ((θ p).symm w), by rw [hf, LinearEquiv.apply_symm_apply]⟩

namespace Theory

variable {k : Type} [CommRing k] [Module.Flat ℤ k] {A : Theory.{0} k 2}

/-- **Reversed parallels.**  Links made of the parallels of a tube at the same real places have
isomorphic homologies, the bidegree moved by half the change of the framing number, and collared
diagrams in the cone over the tube with equal points commute with these up to one sign. -/
theorem IsKhRTwo.exists_tubeFlips (hA : A.IsKhRTwo) (so : StateOrders) (T : Knot.Tube L) :
    ∃ θ : ∀ K K', IsFlippedPair T K K' →
        ((⨁ p, A.space K p) ≃ₗ[k] ⨁ p, A.space K' p),
      (∀ K K' (h : IsFlippedPair T K K') p (x : A.space K p), ∃ w,
        θ K K' h (DirectSum.of (fun p => A.space K p) p x) =
          DirectSum.of (fun p => A.space K' p) (flipDegree (flipNumber K K') p) w) ∧
      ∀ K K' M M' (hK : IsFlippedPair T K K') (hM : IsFlippedPair T M M')
        (E : Diagram (fun _ : Unit => K) M) (E' : Diagram (fun _ : Unit => K') M'),
        E.IsTubularShell T → E'.IsTubularShell T → E'.surface.carrier = E.surface.carrier →
          ∃ s : k, (s = 1 ∨ s = -1) ∧
            ∀ v, A.totalMap E' (θ K K' hK v) = s • θ M M' hM (A.totalMap E v) := by
  classical
  obtain ⟨W, hW, hgen, hev⟩ := CableBraid.exists_isModelTube_carried T
  obtain ⟨ε₀, hε₀, hrec⟩ := W.exists_record_placed hgen hW
  obtain ⟨ε, ⟨L', T', Ξ, hi, hmod, hT⟩, hε⟩ :=
    (hev.and (Ioo_mem_nhdsGT hε₀)).exists
  choose img himg using fun K : SphereLink => OrientedFramedLink.exists_isMappedTo K Ξ
  have hΞ := preserves_of_isotopicRefl hi
  have hdata : ∀ K K', IsFlippedPair T K K' → ∃ (X : DrawnRecord) (a : Fin X.frame.n → Bool),
      IsVerticalMirror (img K) X.link ∧ IsVerticalMirror (img K') (X.flipRecord a).link ∧
        X.flipShift a = flipNumber K K' := by
    rintro K K' ⟨σ, _, cmp, place, dir, dir', him, hin, hK, hK'⟩
    have hK₁ := hK.of_isMappedTo hT (himg K) hin
    have hK₁' := hK'.of_isMappedTo hT (himg K') hin
    obtain ⟨X, e, he, hX⟩ := hrec ε hε T' hmod (img K) cmp place dir hK₁ him
    refine ⟨X, fun i => decide (dir (e i) ≠ dir' (e i)), hX, ?_⟩
    have hX' : IsVerticalMirror (img K')
        (X.flipRecord fun i => decide (dir (e i) ≠ dir' (e i))).link := by
      refine hmod.isVerticalMirror_placed hK₁' him e _ fun i t => ?_
      show Knot.mirrorMap (X.link i (Knot.Link.flip _ t)) = _
      refine (he i _).trans (congrArg (fun u => W.tubePoint ε (cmp (e i)) (u, place (e i))) ?_)
      rcases mul_self_eq_one_iff.1 (hK.dir_sq (e i)) with h | h <;>
        rcases mul_self_eq_one_iff.1 (hK'.dir_sq (e i)) with h' | h' <;>
          simp [h, h', Knot.Link.flip]
      all_goals norm_num
    refine ⟨hX', ?_⟩
    have f₁ := GlTwo.framingNumber_eq_of_isVerticalMirror X.frame hX
    have f₂ := GlTwo.framingNumber_eq_of_isVerticalMirror (X.flipRecord _).frame hX'
    rw [← GlTwo.framingNumber_mapped hΞ (himg K)] at f₁
    rw [← GlTwo.framingNumber_mapped hΞ (himg K')] at f₂
    have h₁ := (X.flipRecord fun i => decide (dir (e i) ≠ dir' (e i))).diagram
      |>.numPositive_add_numNegative
    have h₂ := X.diagram.numPositive_add_numNegative
    have h₃ : (X.flipRecord fun i => decide (dir (e i) ≠ dir' (e i))).diagram.numCrossings =
      X.diagram.numCrossings := rfl
    rw [flipNumber, f₁, f₂, DrawnRecord.flipShift]
    omega
  choose X a hX hX' hshift using hdata
  obtain ⟨θ₀, hθ₀⟩ := hA.exists_flipEquivs so
  have hsum : ∀ K K' (h : IsFlippedPair T K K'),
      ∃ Θ : (⨁ p, A.space (img K) p) ≃ₗ[k] ⨁ p, A.space (img K') p, ∀ p v,
        Θ (DirectSum.of (fun p => A.space (img K) p) p v) =
          DirectSum.of (fun p => A.space (img K') p)
            (flipDegree ((X K K' h).flipShift (a K K' h)) p) (θ₀ _ _ _ _ (hX K K' h) (hX' K K' h) p v) := fun K K' h =>
    exists_shiftedSum (W := fun p => A.space (img K') p)
      (Equiv.addRight (-(X K K' h).flipShift (a K K' h), (X K K' h).flipShift (a K K' h)))
      fun p => θ₀ _ _ _ _ (hX K K' h) (hX' K K' h) p
  choose Θ hΘ using hsum
  refine ⟨fun K K' h => (A.transportSum Ξ hΞ K (img K) (himg K)).trans ((Θ K K' h).trans
    (A.transportSum Ξ hΞ K' (img K') (himg K')).symm), fun K K' h p x => ?_, ?_⟩
  · refine ⟨(A.transport Ξ hΞ K' (img K') (himg K') _).symm
      (LinearEquiv.cast (R := k) (M := fun q => A.space (img K') q)
        (congrArg (fun d => flipDegree d p) (hshift K K' h))
        (θ₀ _ _ _ _ (hX K K' h) (hX' K K' h) p (A.transport Ξ hΞ K (img K) (himg K) p x))), ?_⟩
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, Theory.transportSum_of, hΘ,
      LinearEquiv.symm_apply_eq, Theory.transportSum_of, LinearEquiv.apply_symm_apply]
    generalize (θ₀ _ _ _ _ (hX K K' h) (hX' K K' h) p (A.transport Ξ hΞ K (img K) (himg K) p x)) = y
    generalize congrArg (fun d => flipDegree d p) (hshift K K' h) = e
    revert e y
    generalize flipDegree (flipNumber K K') p = q
    rintro y rfl
    rfl
  · intro K K' M M' hK hM E E' hE hE' hcar
    obtain ⟨S, E₁, hS, hp₁, hsq⟩ :=
      hE.exists_shell hmod hi hT (himg K) (himg M) (hX K K' hK) (hX M M' hM)
    obtain ⟨S', E₁', hS', hp₁', hsq'⟩ :=
      hE'.exists_shell hmod hi hT (himg K') (himg M') (hX' K K' hK) (hX' M M' hM)
    have hcar₁ : E₁'.surface.carrier = E₁.surface.carrier := by
      ext y
      rw [hp₁, hp₁', hcar]
    have hsurf : S'.surface = S.surface := by
      have h := hS'.2.symm.trans (hcar₁.trans hS.2)
      have key : ∀ {A' B : Set (E3 × ℝ)}, (∀ q ∈ A', 0 ≤ q.2) → (∀ q ∈ B, 0 ≤ q.2) →
          shellPoint '' A' ⊆ shellPoint '' B → A' ⊆ B := fun hA' hB hsub q hq => by
        obtain ⟨q', hq', e⟩ := hsub (mem_image_of_mem _ hq)
        rwa [← shellSource_shellPoint (q := q) (by linarith [hA' q hq]), ← e,
          shellSource_shellPoint (by linarith [hB q' hq'])]
      exact Subset.antisymm (key (fun q hq => hq.2.1) (fun q hq => hq.2.1) h.subset)
        (key (fun q hq => hq.2.1) (fun q hq => hq.2.1) h.symm.subset)
    have hpt : ∀ {J J' : SphereLink}, IsFlippedPair T J J' → (img J').carrier = (img J).carrier :=
      fun {J J'} hJ => by
        rw [OrientedFramedLink.carrier_eq_image (himg J'),
          OrientedFramedLink.carrier_eq_image (himg J), hJ.carrier_eq]
    obtain ⟨-, s, hs, hsq₀⟩ := hθ₀ _ _ _ _ _ _ _ _ (hX K K' hK) (hX M M' hM) (hX' K K' hK)
      (hX' M M' hM) S S' E₁ E₁' (carrier_eq_of_surface_eq S S'
        ((hX K K' hK).link_carrier_eq (hX' K K' hK) (hpt hK))
        ((hX M M' hM).link_carrier_eq (hX' M M' hM) (hpt hM)) hsurf) hS hS'
    have hflip : (A.totalMap E₁').comp (Θ K K' hK).toLinearMap =
        s • ((Θ M M' hM).toLinearMap.comp (A.totalMap E₁)) :=
      DirectSum.linearMap_ext _ fun p => LinearMap.ext fun x => by
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_coe,
          DirectSum.lof_eq_of, hΘ, Theory.totalMap_of]
        exact hsq₀ p x
    refine ⟨s, hs, fun v => ?_⟩
    set u := A.transportSum Ξ hΞ K (img K) (himg K) v
    apply (A.transportSum Ξ hΞ M' (img M') (himg M')).injective
    refine (LinearMap.congr_fun (hsq' A) _).symm.trans ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply, map_smul]
    refine (LinearMap.congr_fun hflip u).trans ?_
    exact congrArg (fun z => s • Θ M M' hM z) (LinearMap.congr_fun (hsq A) v)

end Theory

end Lasagna

end
