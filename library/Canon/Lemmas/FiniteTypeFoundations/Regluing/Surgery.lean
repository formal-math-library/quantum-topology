import Canon.Lemmas.FiniteTypeFoundations.Regluing.Interior
import Canon.Lemmas.FiniteTypeFoundations.Regluing.TubeImageOn
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.Manifold3.OrientedSurgeryCountable
import Canon.Lemmas.Manifold3.SurgeryMap

/-!
# Following the gluing by a twist is a surgery

Let `N` be a regluing by `ψ` and let a twist model for `τ` be given.  The knot of the model sits
in the first piece, hence in `N`, and the surgery on it with coefficient `1 / q` is a regluing by
`ψ ∘ τ`: the first piece is read through the turn of the model, which extends over the core of
the new solid torus.

## Main definitions

* `IsRegluingData.knot`, `IsRegluingData.tube`: the knot of a model and its tube in the reglued
  manifold.

## Main results

* `IsRegluingData.exists_surgery`: the surgery on it is the regluing by the composed map.
-/

open Set Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.Regluing

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N]
  {oM : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N} {H₁ H₂ : Set M}
  {ψ τ : ↥(H₁ ∩ H₂) → ↥(H₁ ∩ H₂)} {j₁ j₂ : M → N}

omit [T2Space M] [T2Space N] in
/-- The first map of a regluing is injective on the first piece. -/
theorem IsRegluingData.injOn_fst (h : IsRegluingData oM H₁ H₂ ψ oN j₁ j₂) : InjOn j₁ H₁ :=
  injOn_iff_injective.2 h.isClosedEmbedding_fst.injective

omit [T2Space M] [T2Space N] in
/-- The first map of a regluing is continuous on the first piece. -/
theorem IsRegluingData.continuousOn_fst (h : IsRegluingData oM H₁ H₂ ψ oN j₁ j₂) :
    ContinuousOn j₁ H₁ :=
  continuousOn_iff_continuous_domRestrict.2 h.isClosedEmbedding_fst.continuous

omit [T2Space M] [T2Space N] in
/-- The second map of a regluing is injective on the second piece. -/
theorem IsRegluingData.injOn_snd (h : IsRegluingData oM H₁ H₂ ψ oN j₁ j₂) : InjOn j₂ H₂ :=
  injOn_iff_injective.2 h.isClosedEmbedding_snd.injective

omit [T2Space M] [T2Space N] in
/-- The second map of a regluing is continuous on the second piece. -/
theorem IsRegluingData.continuousOn_snd (h : IsRegluingData oM H₁ H₂ ψ oN j₁ j₂) :
    ContinuousOn j₂ H₂ :=
  continuousOn_iff_continuous_domRestrict.2 h.isClosedEmbedding_snd.continuous

omit [T2Space M] [T2Space N] in
/-- The first map of a regluing is a local diffeomorphism inside the first piece. -/
theorem IsRegluingData.isLocalDiffeomorphAt_fst (h : IsRegluingData oM H₁ H₂ ψ oN j₁ j₂) {x : M}
    (hx : x ∈ interior H₁) : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ j₁ x :=
  (h.preservesAt x hx).isLocalDiffeomorphAt (BoundarylessManifold.isInteriorPoint' x)
    (eventually_of_mem (isOpen_interior.mem_nhds hx) h.smooth_fst)

omit [T2Space M] in
/-- The tube of a twist model lies inside the first piece. -/
theorem TwistModel.tube_mem (D : TwistModel oM H₁ H₂ τ) (i : Fin 1) (p : ℝ × ℂ) :
    D.tube i p ∈ interior H₁ := by
  rw [Subsingleton.elim i 0]
  exact D.range_subset (mem_range_self p)

omit [T2Space M] in
/-- The knot of a twist model lies inside the first piece. -/
theorem TwistModel.carrier_subset (D : TwistModel oM H₁ H₂ τ) :
    D.knot.carrier ⊆ interior H₁ := by
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  obtain ⟨t, rfl⟩ := hi
  rw [← D.tube.core i t]
  exact D.tube_mem i _

omit [T2Space M] in
/-- A point of the tube of a twist model is on the knot only at the core. -/
theorem TwistModel.tube_notMem_carrier (D : TwistModel oM H₁ H₂ τ) (t : ℝ) {w : ℂ}
    (hw : w ≠ 0) : D.tube 0 (t, w) ∉ D.knot.carrier := by
  intro hx
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  obtain ⟨s, hs⟩ := hi
  rw [← D.tube.core i s, Subsingleton.elim i 0] at hs
  exact hw (D.tube.disc_eq_of_apply_eq hs).symm

/-- The knot of a twist model in the reglued manifold. -/
def IsRegluingData.knot (h : IsRegluingData oM H₁ H₂ ψ oN j₁ j₂) (D : TwistModel oM H₁ H₂ τ) :
    Knot.Link (𝓡 3) N 1 :=
  linkImage (U := interior H₁) D.knot (fun i t => D.tube.core i t ▸ D.tube_mem i (t, 0))
    (fun _ hx => h.isLocalDiffeomorphAt_fst hx) (h.injOn_fst.mono interior_subset)

/-- The tube of a twist model in the reglued manifold. -/
def IsRegluingData.tube (h : IsRegluingData oM H₁ H₂ ψ oN j₁ j₂) (D : TwistModel oM H₁ H₂ τ) :
    Knot.Tube (h.knot D) :=
  tubeImage D.tube D.tube_mem (fun _ hx => h.isLocalDiffeomorphAt_fst hx)
    (h.injOn_fst.mono interior_subset)

omit [T2Space M] in
@[simp]
theorem IsRegluingData.tube_apply (h : IsRegluingData oM H₁ H₂ ψ oN j₁ j₂)
    (D : TwistModel oM H₁ H₂ τ) (i : Fin 1) (p : ℝ × ℂ) : h.tube D i p = j₁ (D.tube i p) :=
  rfl

omit [T2Space M] in
/-- The knot in the reglued manifold is the image of the knot. -/
theorem IsRegluingData.carrier_knot (h : IsRegluingData oM H₁ H₂ ψ oN j₁ j₂)
    (D : TwistModel oM H₁ H₂ τ) : (h.knot D).carrier = j₁ '' D.knot.carrier := by
  ext y
  constructor
  · intro hy
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hy
    exact ⟨D.knot i t, mem_iUnion.2 ⟨i, mem_range_self t⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨i, t, rfl⟩

omit [T2Space M] in
/-- A point of the first piece off the knot goes off the knot. -/
theorem IsRegluingData.fst_mem_complement (h : IsRegluingData oM H₁ H₂ ψ oN j₁ j₂)
    (D : TwistModel oM H₁ H₂ τ) {x : M} (hx : x ∈ H₁) (hx' : x ∉ D.knot.carrier) :
    j₁ x ∈ (h.knot D).complement := by
  change j₁ x ∉ (h.knot D).carrier
  rw [h.carrier_knot]
  rintro ⟨z, hz, hzx⟩
  exact hx' (h.injOn_fst (interior_subset (D.carrier_subset hz)) hx hzx ▸ hz)

omit [T2Space M] in
/-- A point of the second piece goes off the knot. -/
theorem IsRegluingData.snd_mem_complement (h : IsRegluingData oM H₁ H₂ ψ oN j₁ j₂)
    (hs : Manifold3.IsTwoSidedSplitting H₁ H₂) (D : TwistModel oM H₁ H₂ τ) {x : M} (hx : x ∈ H₂) :
    j₂ x ∈ (h.knot D).complement := by
  change j₂ x ∉ (h.knot D).carrier
  rw [h.carrier_knot]
  rintro ⟨z, hz, hzx⟩
  have hz1 := D.carrier_subset hz
  obtain ⟨u, hu, huz⟩ := (h.inter_eq.subset ⟨⟨z, interior_subset hz1, rfl⟩, ⟨x, hx, hzx.symm⟩⟩ :
    j₁ z ∈ j₁ '' (H₁ ∩ H₂))
  obtain rfl := h.injOn_fst hu.1 (interior_subset hz1) huz
  exact notMem_snd_of_mem_interior_fst hs hz1 hu.2

omit [T2Space M] in
/-- The tube in the reglued manifold is positive. -/
theorem IsRegluingData.preservesOrientation_tube (h : IsRegluingData oM H₁ H₂ ψ oN j₁ j₂)
    (D : TwistModel oM H₁ H₂ τ) : (h.tube D).PreservesOrientation oN :=
  preservesOrientation_tubeImage D.tube D.tube_mem _ _ D.preservesOrientation h.preservesAt

/-- The shear of the solid torus which turns the disc by `a` times the longitude. -/
def discShear (a : ℝ) : (ℝ × ℂ) ≃ₘ⟮𝓘(ℝ, ℝ × ℂ), 𝓘(ℝ, ℝ × ℂ)⟯ (ℝ × ℂ) where
  toFun p := (p.1, p.2 * Complex.exp (((a * p.1 : ℝ) : ℂ) * Complex.I))
  invFun p := (p.1, p.2 * Complex.exp ((((-a) * p.1 : ℝ) : ℂ) * Complex.I))
  left_inv p := by
    ext1
    · rfl
    · simp [mul_assoc, ← Complex.exp_add]
  right_inv p := by
    ext1
    · rfl
    · simp [mul_assoc, ← Complex.exp_add]
  contMDiff_toFun := ContDiff.contMDiff (contDiff_fst.prodMk (contDiff_snd.mul
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst)).mul
      contDiff_const).cexp))
  contMDiff_invFun := ContDiff.contMDiff (contDiff_fst.prodMk (contDiff_snd.mul
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst)).mul
      contDiff_const).cexp))

theorem discShear_apply (a : ℝ) (t : ℝ) (w : ℂ) :
    discShear a (t, w) = (t, w * Complex.exp (((a * t : ℝ) : ℂ) * Complex.I)) :=
  rfl

/-- **Following the gluing by a twist is a surgery.** The surgery with coefficient `1 / q` on the
knot of a twist model for `τ`, in a regluing by `ψ`, is a regluing by `ψ ∘ τ`. -/
theorem IsRegluingData.exists_surgery [CompactSpace M] [SecondCountableTopology N]
    (h : IsRegluingData oM H₁ H₂ ψ oN j₁ j₂) (hs : Manifold3.IsTwoSidedSplitting H₁ H₂)
    (hτ : Function.Surjective τ) (D : TwistModel oM H₁ H₂ τ) :
    ∃ (N' : Manifold.OrientedManifold.{0} (𝓡 3)) (j₁' j₂' : M → N'.carrier),
      Manifold3.IsOrientedDehnSurgery oN (h.tube D) (fun _ => 1) (fun _ => D.q) N'.orientation ∧
        IsRegluingData oM H₁ H₂ (ψ ∘ τ) N'.orientation j₁' j₂' := by
  classical
  obtain ⟨N', hN'⟩ := Manifold3.exists_orientedManifold_isOrientedDehnSurgery
    { carrier := N, orientation := oN } (h.tube D) (h.preservesOrientation_tube D)
    (p := fun _ => 1) (q := fun _ => D.q) (fun _ => isCoprime_one_left)
  obtain ⟨g, hg⟩ := (Manifold3.isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ _ _ _).1 hN'
  have hginj : InjOn g ((h.knot D).complement : Set N) := hg.injOn
  have hgcont : ContinuousOn g ((h.knot D).complement : Set N) := hg.continuousOn
  obtain ⟨-, -, G, r, s, -, hgs, ⟨oU, hoU, hoUg⟩, hGs, hGo, hcov, hdet, hglue, hGinj, hcore⟩ :=
    hg
  have hgsm : ∀ y ∈ (h.knot D).complement, ContMDiffAt (𝓡 3) (𝓡 3) ∞ g y := fun y hy =>
    (contMDiffAt_subtype_iff (U := (h.knot D).complement) (x := ⟨y, hy⟩)).1 (hgs _)
  have hgo : ∀ y ∈ (h.knot D).complement, oN.PreservesAt N'.orientation g y := fun y hy =>
    Manifold.Orientation.PreservesAt.of_comp_right (j := Subtype.val) (w := ⟨y, hy⟩) (hoU _)
      (hoUg _) ((hgsm y hy).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞) _).mdifferentiableAt (by simp))
  have hGper : ∀ t w, G 0 (t + 2 * Real.pi, w) = G 0 (t, w) :=
    Manifold3.SurgeryData.apply_add_two_pi (T := h.tube D) (e := fun y : (h.knot D).complement =>
      g y) (fun i => (hGs i).continuous) hglue 0
  have hrs : (s 0 : ℝ) - (D.q : ℝ) * r 0 = 1 := by
    have := hdet 0
    rw [mul_one] at this
    exact_mod_cast this
  set K := D.knot.carrier with hK
  have hKint : K ⊆ interior H₁ := D.carrier_subset
  have hH₁K : ∀ x ∈ H₁, x ∉ K → D.turn x ∈ H₁ ∧ D.turn x ∉ K := fun x hx hx' =>
    D.bijOn.mapsTo ⟨hx, hx'⟩
  -- the map on the first piece
  let par : M → ℝ := fun x => if hx : ∃ t, D.knot 0 t = x then hx.choose else 0
  let f₁ : M → N'.carrier := fun x => if x ∈ K then G 0 (par x, 0) else g (j₁ (D.turn x))
  let f₂ : M → N'.carrier := g ∘ j₂
  have hmemK : ∀ t, D.knot 0 t ∈ K := fun t => mem_iUnion.2 ⟨0, mem_range_self t⟩
  have hKeq : ∀ x ∈ K, ∃ t, D.knot 0 t = x := by
    intro x hx
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    exact ⟨t, by rw [Subsingleton.elim i 0]⟩
  have hpar : ∀ t, G 0 (par (D.knot 0 t), 0) = G 0 (t, 0) := by
    intro t
    have he : ∃ t', D.knot 0 t' = D.knot 0 t := ⟨t, rfl⟩
    obtain ⟨-, k, hk⟩ := D.knot.injective he.choose_spec
    simp only [par, dif_pos he]
    rw [show he.choose = t + k * (2 * Real.pi) by linarith]
    exact (Function.Periodic.int_mul (f := fun s => G 0 (s, (0 : ℂ)))
      (fun s => hGper s 0) k) t
  -- in the tube the map is the parametrisation of the new solid torus, sheared
  have hkey : ∀ p, f₁ (D.tube 0 p) = G 0 (discShear (-(r 0 : ℝ)) p) := by
    rintro ⟨t, w⟩
    by_cases hw : w = 0
    · subst hw
      rw [discShear_apply, zero_mul, D.tube.core]
      simp only [f₁, if_pos (hmemK t), hpar]
    · obtain ⟨u, θ, rfl⟩ := Manifold3.SurgeryData.exists_exp_eq hw
      have hnK : D.tube 0 (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) ∉ K :=
        D.tube_notMem_carrier t hw
      simp only [f₁, if_neg hnK]
      have hy := h.fst_mem_complement D
        (hH₁K _ (interior_subset (D.tube_mem 0 _)) hnK).1
        (hH₁K _ (interior_subset (D.tube_mem 0 _)) hnK).2
      have := hglue 0 ⟨_, hy⟩ t u (θ - r 0 * t) (by
        change j₁ (D.turn _) = j₁ _
        rw [D.turn_tube]
        congr 3
        · linear_combination (-t) * hrs
        · push_cast
          ring_nf)
      rw [this, discShear_apply, ← Complex.exp_add]
      congr 3
      push_cast
      ring
  have hGl : ∀ p, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (G 0) p := fun p =>
    (hGo 0 p).isLocalDiffeomorphAt (BoundarylessManifold.isInteriorPoint' p)
      (Eventually.of_forall fun y => hGs 0 y)
  have hf₁T : ∀ p, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f₁ (D.tube 0 p) := fun p => by
    refine Manifold.isLocalDiffeomorphAt_of_comp_right (D.tube.isLocalDiffeomorphAt_self 0 p) ?_
    rw [show f₁ ∘ D.tube 0 = G 0 ∘ discShear (-(r 0 : ℝ)) from funext hkey]
    exact IsLocalDiffeomorphAt.comp (𝓡 3) N'.carrier
      ((discShear (-(r 0 : ℝ))).isLocalDiffeomorph p) (g := G 0) (hGl _)
  have hnear : ∀ x ∈ interior H₁ \ K, f₁ =ᶠ[𝓝 x] g ∘ j₁ ∘ D.turn := fun x hx =>
    eventually_of_mem (D.knot.isClosed_carrier.isOpen_compl.mem_nhds hx.2)
      fun y (hy : y ∉ K) => if_neg hy
  have hturn : ∀ x ∈ interior H₁ \ K, D.turn x ∈ interior H₁ := by
    intro x hx
    rw [interior_fst_eq hs]
    refine ⟨(hH₁K x (interior_subset hx.1) hx.2).1, fun h2 => ?_⟩
    obtain ⟨z, hz⟩ := hτ ⟨D.turn x, (hH₁K x (interior_subset hx.1) hx.2).1, h2⟩
    have hzK : (z : M) ∉ K := fun hh => notMem_snd_of_mem_interior_fst hs (hKint hh) z.2.2
    have := D.bijOn.injOn ⟨z.2.1, hzK⟩ ⟨interior_subset hx.1, hx.2⟩
      ((D.turn_surface z).trans (congrArg Subtype.val hz))
    exact notMem_snd_of_mem_interior_fst hs hx.1 (this ▸ z.2.2)
  have hoff : ∀ x ∈ interior H₁ \ K, ContMDiffAt (𝓡 3) (𝓡 3) ∞ f₁ x ∧
      oM.PreservesAt N'.orientation f₁ x := by
    intro x hx
    have h1 := D.smooth x hx
    have h2 := h.smooth_fst _ (hturn x hx)
    have hy := h.fst_mem_complement D (interior_subset (hturn x hx))
      (hH₁K x (interior_subset hx.1) hx.2).2
    have h3 := hgsm _ hy
    refine ⟨(h3.comp x (h2.comp x h1)).congr_of_eventuallyEq (hnear x hx), ?_⟩
    refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq ?_ (hnear x hx).symm
    exact (hgo _ hy).comp (f := j₁ ∘ D.turn) (x := x)
      ((h.preservesAt _ (hturn x hx)).comp (D.preservesAt x hx)
      (h2.mdifferentiableAt (by simp)) (h1.mdifferentiableAt (by simp)))
      (h3.mdifferentiableAt (by simp)) ((h2.comp x h1).mdifferentiableAt (by simp))
  have hsmooth : ∀ x ∈ interior H₁, ContMDiffAt (𝓡 3) (𝓡 3) ∞ f₁ x := by
    intro x hx
    by_cases hxK : x ∈ K
    · obtain ⟨t, rfl⟩ := hKeq x hxK
      rw [← D.tube.core]
      exact (hf₁T _).contMDiffAt
    · exact (hoff x ⟨hx, hxK⟩).1
  have hpres : ∀ x ∈ interior H₁, oM.PreservesAt N'.orientation f₁ x := by
    intro x hx
    by_cases hxK : x ∈ K
    · obtain ⟨t, rfl⟩ := hKeq x hxK
      rw [← D.tube.core]
      refine Manifold.Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt (by simp)
        (hf₁T _) ?_
      have hcl : ((t, (0 : ℂ)) : ℝ × ℂ) ∈ closure ({t} ×ˢ ({0}ᶜ : Set ℂ)) := by
        rw [closure_prod_eq, (dense_compl_singleton (0 : ℂ)).closure_eq]
        exact ⟨subset_closure rfl, mem_univ _⟩
      refine map_mem_closure (D.tube.contMDiff_self 0).continuous hcl ?_
      rintro ⟨t', w⟩ ⟨-, hw⟩
      exact (hoff _ ⟨D.tube_mem 0 _, D.tube_notMem_carrier t' hw⟩).2
    · exact (hoff x ⟨hx, hxK⟩).2
  have hcont₁ : ContinuousOn f₁ H₁ := by
    intro x hx
    by_cases hxi : x ∈ interior H₁
    · exact (hsmooth x hxi).continuousAt.continuousWithinAt
    · have hxK : x ∉ K := fun hh => hxi (hKint hh)
      have hn : Kᶜ ∈ 𝓝 x := D.knot.isClosed_carrier.isOpen_compl.mem_nhds hxK
      rw [← continuousWithinAt_inter hn]
      refine ContinuousWithinAt.congr ?_ (fun y (hy : y ∈ H₁ ∧ y ∉ K) => if_neg hy.2)
        (if_neg hxK)
      exact hgcont.comp (h.continuousOn_fst.comp D.continuousOn fun y hy =>
        (D.bijOn.mapsTo hy).1) (fun y hy => h.fst_mem_complement D
          (D.bijOn.mapsTo hy).1 (D.bijOn.mapsTo hy).2) x ⟨hx, hxK⟩
  have hinj₁ : InjOn f₁ H₁ := by
    intro x hx y hy hxy
    by_cases hxK : x ∈ K <;> by_cases hyK : y ∈ K
    · simp only [f₁, if_pos hxK, if_pos hyK] at hxy
      obtain ⟨t, rfl⟩ := hKeq x hxK
      obtain ⟨t', rfl⟩ := hKeq y hyK
      rw [hpar, hpar] at hxy
      obtain ⟨-, -, k, hk⟩ := hGinj 0 0 _ _ _ _ hxy
      rw [show t = t' + k * (2 * Real.pi) by linarith]
      exact (D.knot.periodic 0).int_mul k t'
    · simp only [f₁, if_pos hxK, if_neg hyK] at hxy
      exact absurd ⟨⟨_, h.fst_mem_complement D (hH₁K y hy hyK).1 (hH₁K y hy hyK).2⟩, hxy.symm⟩
        (hcore 0 (par x))
    · simp only [f₁, if_neg hxK, if_pos hyK] at hxy
      exact absurd ⟨⟨_, h.fst_mem_complement D (hH₁K x hx hxK).1 (hH₁K x hx hxK).2⟩, hxy⟩
        (hcore 0 (par y))
    · simp only [f₁, if_neg hxK, if_neg hyK] at hxy
      exact D.bijOn.injOn ⟨hx, hxK⟩ ⟨hy, hyK⟩ (h.injOn_fst (hH₁K x hx hxK).1 (hH₁K y hy hyK).1
        (hginj (h.fst_mem_complement D (hH₁K x hx hxK).1 (hH₁K x hx hxK).2)
          (h.fst_mem_complement D (hH₁K y hy hyK).1 (hH₁K y hy hyK).2) hxy))
  have hcont₂ : ContinuousOn f₂ H₂ :=
    hgcont.comp h.continuousOn_snd fun x hx => h.snd_mem_complement hs D hx
  have hinj₂ : InjOn f₂ H₂ := fun x hx y hy hxy => h.injOn_snd hx hy
    (hginj (h.snd_mem_complement hs D hx) (h.snd_mem_complement hs D hy) hxy)
  have hcompl : CompactSpace ↥H₁ := isCompact_iff_compactSpace.1 hs.1.isCompact
  have hcomp2 : CompactSpace ↥H₂ := isCompact_iff_compactSpace.1 hs.2.1.isCompact
  have hglue' : ∀ x : ↥(H₁ ∩ H₂), f₁ x = f₂ (ψ (τ x)) := by
    intro x
    have hxK : (x : M) ∉ K := fun hh => notMem_snd_of_mem_interior_fst hs (hKint hh) x.2.2
    simp only [f₁, f₂, if_neg hxK, Function.comp_apply, D.turn_surface]
    rw [h.glue]
  refine ⟨N', f₁, f₂, hN', ⟨?_, ?_, ?_, ?_, hglue', ?_, hsmooth, hpres, ?_⟩⟩
  · exact (continuousOn_iff_continuous_domRestrict.1 hcont₁).isClosedEmbedding
      (injOn_iff_injective.1 hinj₁)
  · exact (continuousOn_iff_continuous_domRestrict.1 hcont₂).isClosedEmbedding
      (injOn_iff_injective.1 hinj₂)
  · refine eq_univ_of_forall fun m => ?_
    have hout : m ∈ g '' ((h.knot D).complement : Set N) ∨ ∃ t, m = G 0 (t, 0) := by
      rcases hcov ▸ mem_univ m with ⟨y, rfl⟩ | hm
      · exact Or.inl ⟨y, y.2, rfl⟩
      · obtain ⟨i, ⟨t, w⟩, rfl⟩ := mem_iUnion.1 hm
        obtain rfl := Subsingleton.elim i 0
        by_cases hw : w = 0
        · exact Or.inr ⟨t, by rw [hw]⟩
        · obtain ⟨y, t₁, w₁, hy, -⟩ :=
            Manifold3.SurgeryData.exists_tube_eq hglue 0 (x := (t, w)) hw
          exact Or.inl ⟨y, y.2, hy.symm⟩
    rcases hout with ⟨y, hy, rfl⟩ | ⟨t, rfl⟩
    · rcases (h.cover ▸ mem_univ y : y ∈ j₁ '' H₁ ∪ j₂ '' H₂) with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · have hxK : x ∉ K := fun hh => hy (h.carrier_knot D ▸ ⟨x, hh, rfl⟩)
        obtain ⟨z, hz, rfl⟩ := D.bijOn.surjOn ⟨hx, hxK⟩
        exact Or.inl ⟨z, hz.1, if_neg hz.2⟩
      · exact Or.inr ⟨x, hx, rfl⟩
    · exact Or.inl ⟨D.knot 0 t, interior_subset (hKint (hmemK t)),
        by simp only [f₁, if_pos (hmemK t), hpar]⟩
  · refine Subset.antisymm ?_ ?_
    · rintro m ⟨⟨x, hx, rfl⟩, z, hz, hzx⟩
      by_cases hxK : x ∈ K
      · simp only [f₁, f₂, if_pos hxK, Function.comp_apply] at hzx
        exact absurd ⟨⟨_, h.snd_mem_complement hs D hz⟩, hzx⟩ (hcore 0 (par x))
      · simp only [f₁, f₂, if_neg hxK, Function.comp_apply] at hzx
        have heq := hginj (h.snd_mem_complement hs D hz)
          (h.fst_mem_complement D (hH₁K x hx hxK).1 (hH₁K x hx hxK).2) hzx
        obtain ⟨u, hu, hux⟩ :=
          h.inter_eq.subset ⟨⟨_, (hH₁K x hx hxK).1, rfl⟩, z, hz, heq⟩
        obtain ⟨v, hv⟩ := hτ ⟨u, hu⟩
        have hvK : (v : M) ∉ K := fun hh => notMem_snd_of_mem_interior_fst hs (hKint hh) v.2.2
        have := D.bijOn.injOn ⟨v.2.1, hvK⟩ ⟨hx, hxK⟩
          ((D.turn_surface v).trans ((congrArg Subtype.val hv).trans
            (h.injOn_fst hu.1 (hH₁K x hx hxK).1 hux)))
        exact ⟨x, this ▸ v.2, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx.1, rfl⟩, _, (ψ (τ ⟨x, hx⟩)).2.2, (hglue' ⟨x, hx⟩).symm⟩
  · intro x hx
    exact (hgsm _ (h.snd_mem_complement hs D (interior_subset hx))).comp x (h.smooth_snd x hx)
  · intro x hx
    have hy := h.snd_mem_complement hs D (interior_subset hx)
    exact (hgo _ hy).comp (h.preservesAt_snd x hx) ((hgsm _ hy).mdifferentiableAt (by simp))
      ((h.smooth_snd x hx).mdifferentiableAt (by simp))

end FiniteTypeFoundations.Regluing

end
