/-
Diffeomorphisms of fillings read in lenses.
-/
import Canon.Lemmas.Bordism.Collar
import Canon.Lemmas.CGP.DiffeomorphicEquivalence
import Canon.Lemmas.Manifold.ImplantFamily
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.LensInside
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.LensReading
import Canon.DGGPR.DecoratedCobordism

/-!
# Diffeomorphisms of fillings read in lenses

An identification of a collared bordism with itself moves a compact part of the interior only.
So when fillings are read injectively in a closed manifold with disjoint images of their
interiors, such identifications act together as one diffeomorphism of the manifold, which rests
near all points outside the images.  The interior of a filling that is read as the rounded
handlebody is read in a book through a lens in this way.

## Main definitions

* `FieldTheoryResults.Orbifold.lensRead`: the straight reading of the inside of a lens.

## Main results

* `FieldTheoryResults.Orbifold.exists_compact_support_of_isBordismEquiv`: the support.
* `FieldTheoryResults.Orbifold.exists_diffeomorph_fillings`: the diffeomorphism.
* `FieldTheoryResults.Orbifold.IsLensFamily.lensRead_properties`: the reading in a lens.
-/

open Set Function Filter Topology Manifold RibbonGraphB CategoryTheory MonoidalCategory
open scoped Manifold ContDiff
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (bookSchedule bookWord slots monodromy_bookWord)
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (bookChart toSpace straightPoint straightDomain)

universe w' v' v u

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- An identification of a collared bordism with itself fixes all points outside a compact part
of the interior. -/
theorem exists_compact_support_of_isBordismEquiv {A B : BordismB.ClosedOrientedManifold 2}
    {W : BordismB A B} {ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.carrier}
    (h : CGP.IsBordismEquiv W W ψ) :
    ∃ C, IsCompact C ∧ C ⊆ (𝓡∂ (2 + 1)).interior W.carrier ∧ ∀ x ∉ C, ψ x = x := by
  obtain ⟨-, ⟨ε, hε, hin⟩, ⟨δ, hδ, hout⟩⟩ := h
  have hheight : Continuous fun p : EuclideanHalfSpace 1 => p.1 0 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).comp continuous_subtype_val
  have ho : IsOpen (W.inCollar '' {p | p.1.1 0 < ε} ∪ W.outCollar '' {p | p.1.1 0 < δ}) :=
    (W.isOpenEmbedding_inCollar.isOpenMap _
      (isOpen_lt (hheight.comp continuous_fst) continuous_const)).union
      (W.isOpenEmbedding_outCollar.isOpenMap _
        (isOpen_lt (hheight.comp continuous_fst) continuous_const))
  refine ⟨_, ho.isClosed_compl.isCompact, ?_, fun x hx => ?_⟩
  · rw [← ModelWithCorners.compl_boundary, compl_subset_compl, W.boundary_eq]
    exact union_subset_union (image_mono fun p (hp : p.1.1 0 = 0) => hp.trans_lt hε)
      (image_mono fun p (hp : p.1.1 0 = 0) => hp.trans_lt hδ)
  · rcases not_not.1 hx with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    exacts [hin p hp, hout p hp]

/-- A diffeomorphism of a manifold with boundary keeps the interior. -/
theorem mem_interior_iff_of_diffeomorph {A B : BordismB.ClosedOrientedManifold 2}
    {W : BordismB A B} (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.carrier) (x : W.carrier) :
    ψ x ∈ (𝓡∂ (2 + 1)).interior W.carrier ↔ x ∈ (𝓡∂ (2 + 1)).interior W.carrier := by
  rw [← ModelWithCorners.compl_boundary, mem_compl_iff, mem_compl_iff, not_iff_not]
  conv_lhs => rw [← ψ.image_boundary (by simp)]
  exact ψ.injective.mem_set_image

/-- **Identifications of fillings as one diffeomorphism.**  Fillings are read in a manifold by
injective oriented local diffeomorphisms of their interiors with disjoint images; identifications
of the fillings with themselves give one oriented diffeomorphism that follows them and rests near
all other points. -/
theorem exists_diffeomorph_fillings {ι : Type} [Finite ι]
    {B₀ B₁ : BordismB.ClosedOrientedManifold 2} (M : BordismB B₀ B₁)
    {A B : ι → BordismB.ClosedOrientedManifold 2} {N : ∀ i, BordismB (A i) (B i)}
    {q : ∀ i, (N i).carrier → M.carrier}
    (hq : ∀ i, ∀ x ∈ (𝓡∂ (2 + 1)).interior (N i).carrier,
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ (q i) x ∧
        (N i).orientation.PreservesAt M.orientation (q i) x)
    (hinj : ∀ i, InjOn (q i) ((𝓡∂ (2 + 1)).interior (N i).carrier))
    (hdisj : Pairwise fun i j => Disjoint (q i '' (𝓡∂ (2 + 1)).interior (N i).carrier)
      (q j '' (𝓡∂ (2 + 1)).interior (N j).carrier))
    {ψ : ∀ i, (N i).carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ (N i).carrier}
    (hψ : ∀ i, CGP.IsBordismEquiv (N i) (N i) (ψ i)) :
    ∃ Θ : M.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ M.carrier,
      M.orientation.Preserves M.orientation Θ ∧
      (∀ i, ∀ x ∈ (𝓡∂ (2 + 1)).interior (N i).carrier, Θ (q i x) = q i (ψ i x)) ∧
      ∀ y ∉ ⋃ i, q i '' (𝓡∂ (2 + 1)).interior (N i).carrier, ∀ᶠ y' in 𝓝 y, Θ y' = y' := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  choose K hKc hKi hK using fun i => exists_compact_support_of_isBordismEquiv (hψ i)
  have hcl : ∀ i, IsClosed (q i '' K i) := fun i => ((hKc i).image_of_continuousOn
    fun x hx => (hq i x (hKi i hx)).1.contMDiffAt.continuousAt.continuousWithinAt).isClosed
  -- one filling
  have hone : ∀ i, ∃ T : M.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ M.carrier,
      M.orientation.Preserves M.orientation T ∧
      (∀ x ∈ (𝓡∂ (2 + 1)).interior (N i).carrier, T (q i x) = q i (ψ i x)) ∧
      ∀ y ∉ q i '' K i, T y = y := by
    intro i
    set U := (𝓡∂ (2 + 1)).interior (N i).carrier
    by_cases hne : Nonempty (N i).carrier
    swap
    · exact ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.Preserves.id _,
        fun x _ => absurd ⟨x⟩ hne, fun _ _ => rfl⟩
    have hUo : IsOpen U := (𝓡∂ (2 + 1)).isOpen_interior (n := ∞) (by simp)
    let f := Manifold.implantFamily (fun _ : Unit => q i) U
    have hinj' : ∀ _ : Unit, InjOn (q i) U := fun _ => hinj i
    have hdisj' : Pairwise fun _ _ : Unit => Disjoint (q i '' U) (q i '' U) :=
      fun _ _ h => absurd rfl h
    have hinv : ∀ k l : (N i).carrier → (N i).carrier, (∀ z, k (l z) = z) → MapsTo l U U →
        ∀ x, f k (f l x) = x := fun k l e hl x => by
      by_cases hx : x ∈ q i '' U
      · obtain ⟨z, hz, rfl⟩ := hx
        simp only [f, Manifold.implantFamily_apply hinj' hdisj' l () hz,
          Manifold.implantFamily_apply hinj' hdisj' k () (hl hz), e]
      · simp only [f, Manifold.implantFamily_of_notMem _ fun _ => hx]
    have hsm : ∀ k : (N i).carrier → (N i).carrier, ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ k →
        (∀ z ∉ K i, k z = z) → MapsTo k U U →
        ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ (f k) := fun k hk hid hmaps =>
      Manifold.contMDiff_implantFamily hUo (fun _ z hz => (hq i z hz).1) hinj' hdisj' (hKi i)
        (by simpa only [iUnion_const] using hcl i) (fun z _ => hk z) hid hmaps
    have hmaps : MapsTo (ψ i) U U := fun x => (mem_interior_iff_of_diffeomorph _ x).2
    have hmaps' : MapsTo (ψ i).symm U U := fun x => (mem_interior_iff_of_diffeomorph _ x).2
    have hK' : ∀ z ∉ K i, (ψ i).symm z = z := fun z hz => by
      conv_lhs => rw [← hK i z hz]
      exact (ψ i).symm_apply_apply z
    let T : M.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ M.carrier :=
      { toFun := f (ψ i)
        invFun := f (ψ i).symm
        left_inv := hinv _ _ (ψ i).symm_apply_apply hmaps
        right_inv := hinv _ _ (ψ i).apply_symm_apply hmaps'
        contMDiff_toFun := hsm _ (ψ i).contMDiff (hK i) hmaps
        contMDiff_invFun := hsm _ (ψ i).symm.contMDiff hK' hmaps' }
    have hTq : ∀ x ∈ U, T (q i x) = q i (ψ i x) := fun x hx =>
      Manifold.implantFamily_apply (q := fun _ : Unit => q i) hinj' hdisj' _ () hx
    have hid : ∀ y ∉ q i '' K i, T y = y := fun y hy =>
      Manifold.implantFamily_of_notMem_image (q := fun _ : Unit => q i) hinj' hdisj' (hK i)
        fun _ => hy
    refine ⟨T, fun y => ?_, hTq, hid⟩
    by_cases hy : y ∈ q i '' K i
    · obtain ⟨x, hx, rfl⟩ := hy
      have hxi := hKi i hx
      have hev : q i ∘ ψ i =ᶠ[𝓝 x] T ∘ q i := by
        filter_upwards [hUo.mem_nhds hxi] with z hz using (hTq z hz).symm
      refine Manifold.Orientation.PreservesAt.of_comp_right (hq i x hxi).2 ?_
        (T.contMDiff.mdifferentiableAt (by simp)) ((hq i x hxi).1.mdifferentiableAt (by simp))
      exact (((hq i _ ((mem_interior_iff_of_diffeomorph _ _).2 hxi)).2.comp ((hψ i).1 x)
        ((hq i _ ((mem_interior_iff_of_diffeomorph _ _).2 hxi)).1.mdifferentiableAt (by simp))
        ((ψ i).contMDiff.mdifferentiableAt (by simp)))).congr_of_eventuallyEq hev
    · exact (M.orientation.preservesAt_id y).congr_of_eventuallyEq
        (eventually_of_mem ((hcl i).isOpen_compl.mem_nhds hy) fun z hz => (hid z hz).symm)
  choose T hTo hTq hTid using hone
  suffices ∀ s : Finset ι, ∃ Θ : M.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ M.carrier,
      M.orientation.Preserves M.orientation Θ ∧
      (∀ i ∈ s, ∀ x ∈ (𝓡∂ (2 + 1)).interior (N i).carrier, Θ (q i x) = q i (ψ i x)) ∧
      ∀ y, (∀ i ∈ s, y ∉ q i '' K i) → Θ y = y by
    obtain ⟨Θ, h₁, h₂, h₃⟩ := this Finset.univ
    refine ⟨Θ, h₁, fun i => h₂ i (Finset.mem_univ i), fun y hy => ?_⟩
    filter_upwards [(isClosed_iUnion_of_finite hcl).isOpen_compl.mem_nhds
      (show y ∉ ⋃ i, q i '' K i from
        fun h => hy (iUnion_mono (fun i => image_mono (hKi i)) h))] with y' hy'
    exact h₃ y' fun i _ h => hy' (mem_iUnion_of_mem i h)
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.Preserves.id _, by simp,
      fun _ _ => rfl⟩
  | @insert c s hc ih =>
    obtain ⟨Θ, h₁, h₂, h₃⟩ := ih
    have hoff : ∀ i j, i ≠ j → ∀ x ∈ (𝓡∂ (2 + 1)).interior (N i).carrier,
        q i x ∉ q j '' K j := fun i j hij x hx h =>
      disjoint_left.1 (hdisj hij) (mem_image_of_mem _ hx) (image_mono (hKi j) h)
    refine ⟨Θ.trans (T c), h₁.diffeomorph_trans (hTo c), fun i hi x hx => ?_, fun y hy => ?_⟩
    · rw [Diffeomorph.coe_trans, comp_apply]
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [h₃ _ fun j hj => hoff i j (fun e => hc (e ▸ hj)) x hx, hTq i x hx]
      · rw [h₂ i hi x hx, hTid c _ (hoff i c (fun e => hc (e ▸ hi)) _
          ((mem_interior_iff_of_diffeomorph _ _).2 hx))]
    · rw [Diffeomorph.coe_trans, comp_apply, h₃ y fun i hi => hy i (Finset.mem_insert_of_mem hi),
        hTid c y (hy c (Finset.mem_insert_self c s))]

section Lens

variable {n : ℕ} {ι : Type} {X : Type v'} [TopologicalSpace X] {x₀ : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x₀ ≃* G}
  {B₀ B₁ : BordismB.ClosedOrientedManifold 2} {V : BordismB B₀ B₁} {γ : C(V.carrier, X)}
  {w : List (Fin (n - 1) × Bool)} {t : Fin n → G} {d : ReshetikhinTuraev.Component w → G}
  {g a : ι → ℕ} {δ : ∀ j, RegionIndex (g j) → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)}
  {K : ι → ℝ × ℝ × ℝ → ℂ}

/-- The straight reading of the inside of a lens of depth `κ` in the book. -/
def lensRead (P : Presentation φ w t d V.orientation γ) (κ : ℝ) (K : ℝ × ℝ × ℝ → ℂ)
    (p : ℝ × ℝ × ℝ) : V.carrier :=
  bookChart P.quot (bookWord w) (bookSchedule w).time (toSpace (K p) (-(κ * p.2.2)))

variable {P : Presentation φ w t d V.orientation γ} {hL : IsRegionLayout w g a} {b κ : ℝ}
  {ρ : C(page n, ℝ)} {Φ : ∀ j, C(closedRounded (g j), V.carrier)}

/-- **The reading of a lens inside**: an injective oriented local diffeomorphism onto the inside
of the lens. -/
theorem IsLensFamily.lensRead_properties (hΦ : IsLensFamily P hL δ K b κ ρ Φ) (i : ι) :
    (∀ p ∈ openRounded (g i),
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (lensRead P κ (K i)) p ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt V.orientation
        (lensRead P κ (K i)) p) ∧
    InjOn (lensRead P κ (K i)) (openRounded (g i)) ∧
    lensRead P κ (K i) '' openRounded (g i) = Φ i '' {y | y.1 ∈ openRounded (g i)} := by
  have hval : ∀ p (hp : p ∈ openRounded (g i)),
      Φ i ⟨p, le_of_lt (α := ℝ) hp⟩ = lensRead P κ (K i) p := fun p hp =>
    hΦ.apply_inside i _ hp
  have himage : lensRead P κ (K i) '' openRounded (g i) =
      Φ i '' {y | y.1 ∈ openRounded (g i)} := by
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, le_of_lt (α := ℝ) hp⟩, hp, hval p hp⟩
    · rintro ⟨⟨p, hc⟩, hp, rfl⟩
      exact ⟨p, hp, (hval p hp).symm⟩
  refine ⟨fun p hp => ?_, fun p hp p' hp' e => congrArg Subtype.val (hΦ.injective i
    ((hval p hp).trans (e.trans (hval p' hp').symm))), himage⟩
  obtain ⟨F, hF, hFd⟩ := hΦ.exists_isLocalDiffeomorphAt i hp
  have hev : F =ᶠ[𝓝 p] lensRead P κ (K i) := by
    filter_upwards [hF, (isOpen_openRounded (g i)).mem_nhds hp] with q hq hq'
    exact (hq (le_of_lt (α := ℝ) hq')).symm.trans (hval q hq')
  refine ⟨hFd.congr_of_eventuallyEq hev.symm, ?_⟩
  -- the chart and the depth reverse, and so do the straight coordinates
  set S : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun q => toSpace (K i q) (-(κ * q.2.2))
  have hS : HasFDerivAt S ((Complex.reCLM.comp (fderiv ℝ (K i) p)).prod
      ((Complex.imCLM.comp (fderiv ℝ (K i) p)).prod (-(κ •
        (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))) p := by
    have hKd := (((hΦ.isChart i).contDiffOn.contDiffAt
      ((isOpen_openRounded (g i)).mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    exact (Complex.reCLM.hasFDerivAt.comp p hKd).prodMk
      ((Complex.imCLM.hasFDerivAt.comp p hKd).prodMk
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.const_mul κ).neg)
  have hdet : (fderiv ℝ S p).det < 0 := by
    have hκ := mul_pos hΦ.depth_pos ((hΦ.isChart i).cross_pos p hp)
    rw [clm_det_eq_det3, hS.fderiv]
    simp only [det3, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', neg_apply, smul_apply, smul_eq_mul, Complex.reCLM_apply,
      Complex.imCLM_apply]
    nlinarith
  obtain ⟨x, q, ex, -, hin⟩ := hΦ.exists_of_mem_openRounded (j := i)
    (y := ⟨p, le_of_lt (α := ℝ) hp⟩) hp
  have hb := abs_lt.1 (hΦ.depth_mul_abs_lt (j := i) ⟨p, le_of_lt (α := ℝ) hp⟩)
  have hb4 := hΦ.margin_le
  have hdom : straightPoint (S p) ∈
      straightDomain (centres (bookWord w) ((bookSchedule w).time (Int.fract (S p).2.2))) := by
    have h₀ : straightPoint (S p) ∈ straightDomain (centres (bookWord w) 0) := by
      rw [show straightPoint (S p) = K i p from Complex.ext rfl rfl, ← ex,
        show centres (bookWord w) 0 = slots n from funext fun k => Braid.strand_zero _ k]
      exact hin.2
    have ht : (S p).2.2 = -(κ * p.2.2) := rfl
    rcases le_or_gt 0 (S p).2.2 with h | h
    · rwa [Int.fract_eq_self.2 ⟨h, by linarith⟩, hΦ.time_start _ (by linarith)]
    · have e : Int.fract (S p).2.2 = (S p).2.2 + 1 := by
        rw [← Int.fract_add_one, Int.fract_eq_self.2 ⟨by linarith, by linarith⟩]
      rwa [e, hΦ.time_end _ (by linarith), Cell.centres_length, Cell.straightDomain_comp]
  obtain ⟨hchart, hor⟩ := Cell.isLocalDiffeomorphAt_bookChart P (monodromy_bookWord w) (δ := b)
    (by linarith) hΦ.time_start hΦ.time_end (Stages.contDiff_staircase _ _) hdom
  exact hor.comp (Manifold.Orientation.preservesAt_neg_of_det_mfderiv_neg rfl rfl
    (D := fderiv ℝ S p) mfderiv_eq_fderiv hdet) (hchart.mdifferentiableAt (by simp))
    hS.differentiableAt.mdifferentiableAt

end Lens

end FieldTheoryResults.Orbifold

end
