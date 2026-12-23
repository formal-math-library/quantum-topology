/-
The group of a surgery on a framed link, read on a closed braid.
-/
import Canon.Bridge.Proofs.Lescop.KnotExteriorOrder
import Canon.Bridge.Proofs.Lescop.KnotPresentation
import Canon.Bridge.Proofs.Lescop.LoopWordExponent
import Canon.Lemmas.Lescop.CycleRowsClosed
import Canon.Lemmas.Lescop.KernelForm
import Canon.Lemmas.Manifold3.FreeFirstHomology
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange

/-!
# The group of a surgery on a closed braid

Let the closed oriented manifold `M` be surgery on a framed link `L` of the sphere.  Read on a
closed braid with the framings as writhes, its group is presented by the Artin relators and the
loop words of all components, the loop words have the rows of the linking matrix `E` as exponent
sums, and the homomorphisms of first homology to `ℤ` are the kernel of `E`: so the first Betti
number is the nullity of `E`, and when `E` kills the vector of ones some homomorphism is `-1` at
every generator.

These are auxiliary facts for the proof of the theorem on Lescop's invariant with positive first
Betti number; none of them is a notion of a source.

## Main results

* `Lescop.exists_monoidHom_kernel_parallels`: the group of a surgery, from that of the link.
* `Lescop.exists_surgeryGroup`: the presentation, with the colours and the rank.
-/

noncomputable section

open scoped Manifold ContDiff Matrix
open Metric FundamentalGroup

/-- The rank of an integer matrix is its rank as a real matrix. -/
theorem Matrix.rank_map_intCast_real {ι κ : Type*} [Fintype ι] [Fintype κ] (E : Matrix ι κ ℤ) :
    (E.map (Int.cast : ℤ → ℝ)).rank = E.rank := by
  let φ : (ι → ℤ) →ₗ[ℤ] ι → ℝ := (Algebra.linearMap ℤ ℝ).compLeft ι
  have hspan : ∀ s : Set (ι → ℤ),
      Submodule.span ℝ (φ '' Submodule.span ℤ s) = Submodule.span ℝ (φ '' s) := fun s => by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono
      (Set.image_mono Submodule.subset_span))
    rw [← Submodule.map_coe, Submodule.map_span]
    exact Submodule.span_subset_span ℤ ℝ _
  set S := Submodule.span ℤ (Set.range E.col) with hS
  let b := Module.finBasis ℤ S
  have hb : Submodule.span ℤ (Set.range (S.subtype ∘ b)) = S := by
    rw [Set.range_comp, Submodule.span_image, b.span_eq, Submodule.map_subtype_top]
  have hli : LinearIndependent ℝ fun i => φ (S.subtype (b i)) :=
    (linearIndependent_algebraMap_comp_iff (R := ℤ) (S := ℝ)).2
      (b.linearIndependent.map' S.subtype S.ker_subtype)
  have hcol : Set.range (E.map (Int.cast : ℤ → ℝ)).col = φ '' Set.range E.col := by
    rw [← Set.range_comp]
    rfl
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols, hcol, ← hspan, ← hS]
  conv_lhs => rw [← hb, hspan, ← Set.range_comp]
  exact (finrank_span_eq_card hli).trans (Fintype.card_fin _)

namespace Lescop

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- **The group of a surgery.**  The group of the link maps onto that of the manifold, every
parallel dies, and the kernel lies in that of every homomorphism that kills all parallels. -/
theorem exists_monoidHom_kernel_parallels {n : ℕ} {L : Knot.IntFramedLink (𝓡 3) S3 (n + 1)}
    {M : BordismB.ClosedOrientedManifold 3} [ConnectedSpace M.carrier]
    (hL : Kirby.IsSurgery L M.carrier M.orientation) (x₀ : M.carrier) :
    ∃ (T : Knot.Tube L.toLink) (_ : ∀ i, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i)
      (b : L.toLink.complement)
      (ρ : FundamentalGroup L.toLink.complement b →* FundamentalGroup M.carrier x₀),
      Function.Surjective ρ ∧
      (∀ i (γ : C(Circle, L.toLink.complement)),
        (∀ t : ℝ, (γ (Circle.exp t) : S3) = T i (t, 1)) → KillsLoop ρ γ) ∧
      ∀ {G : Type} [Group G] (φ : FundamentalGroup L.toLink.complement b →* G),
        (∀ i (γ : C(Circle, L.toLink.complement)),
          (∀ t : ℝ, (γ (Circle.exp t) : S3) = T i (t, 1)) → KillsLoop φ γ) → ρ.ker ≤ φ.ker := by
  have : PathConnectedSpace M.carrier :=
    ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) M.carrier
  obtain ⟨T, hT, hlk⟩ := Knot.Tube.exists_preservesOrientation_sphereLinkingNumber_eq
    L.toLink L.framing
  obtain ⟨N, hN⟩ := Manifold3.exists_closed_isOrientedDehnSurgery
    { carrier := S3, orientation := Manifold.sphereOrientation 3 } T hT
    (p := fun _ => 0) (q := fun _ => 1) fun _ => isCoprime_one_right
  have hS : Kirby.IsSurgery L N.carrier N.orientation :=
    isSurgery_of_isOrientedDehnSurgery_tube hN fun i => by rw [add_zero]; exact hlk i
  obtain ⟨E, hE'⟩ := hS.areOrientedHomeomorphic hL
  have : ConnectedSpace N.carrier := E.symm.surjective.connectedSpace E.symm.continuous
  obtain ⟨Φ, hΦ⟩ := Canon.exists_diffeomorph_of_homeomorph _ _ E hE'
  obtain ⟨g₀, hg₀⟩ := (Manifold3.isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ _ _ _).1 hN
  obtain ⟨-, -, e, h, r, s, he, -, -, hhs, hho, hcov, hdet, hglue⟩ :=
    (Manifold3.isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ _ _ _).2 ⟨_, hg₀.comp_diffeomorph Φ
      ((Manifold.Orientation.preserves_toOther_iff _ _ Φ).1 hΦ)⟩
  have hbh : ∀ i x, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (h i) x) := fun i x =>
    Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)
  -- the two readings of a parallel loop
  have harg : ∀ {i} {γ : C(Circle, L.toLink.complement)},
      (∀ t : ℝ, (γ (Circle.exp t) : S3) = T i (t, 1)) ↔
        ∀ z : Circle, (γ z : S3) = T i ((z : ℂ).arg, 1) := fun {i γ} =>
    ⟨fun hγ z => by simpa [Circle.exp_arg] using hγ (z : ℂ).arg,
      fun hγ t => (hγ _).trans (T.apply_arg_exp i t 1)⟩
  set b := T.basePoint 0
  let p : Path (e b) x₀ := PathConnectedSpace.somePath _ _
  let ec : C(L.toLink.complement, M.carrier) := ⟨e, he.continuous⟩
  let ρ := (fundamentalGroupMulEquivOfPath p).toMonoidHom.comp (FundamentalGroup.map ec b)
  refine ⟨T, hlk, b, ρ, fun c => ?_, fun i γ hγ c hc => ?_, fun {G} _ φ hφ c hc => ?_⟩
  · obtain ⟨c₁, rfl⟩ := (fundamentalGroupMulEquivOfPath p).surjective c
    obtain ⟨c₀, rfl⟩ := Manifold3.SurgeryData.map_surjective_of_pathConnectedSpace he.isEmbedding
      hhs hbh hcov hdet hglue b c₁
    exact ⟨c₀, rfl⟩
  · refine (congrArg (fundamentalGroupMulEquivOfPath p) ?_).trans (map_one _)
    exact Manifold3.SurgeryData.killsLoop_map_of_parallel he.continuous
      (fun i => (hhs i).continuous) hglue i rfl rfl (hdet i) one_ne_zero γ (harg.1 hγ) b c hc
  · obtain ⟨ψ, hψ⟩ := Manifold3.SurgeryData.exists_monoidHom_comp_map_of_killsLoop_parallel
      he.isEmbedding hhs hbh hcov hdet hglue (fun _ => rfl) (fun _ => rfl) b φ
      fun i γ hγ => hφ i γ (harg.2 hγ)
    rw [MonoidHom.mem_ker] at hc ⊢
    rw [← DFunLike.congr_fun hψ c, MonoidHom.comp_apply,
      (fundamentalGroupMulEquivOfPath p).injective (hc.trans (map_one _).symm), map_one]

/-- **The group of a surgery, read on a closed braid.**  There is a labelled closed braid of the
link with the framings as writhes whose Artin relators and loop words present the group of the
manifold; some homomorphism of first homology modulo torsion is `-1` at every generator, as the
linking matrix kills the vector of ones; and the rank of first homology is the nullity of the
linking matrix. -/
theorem exists_surgeryGroup {n : ℕ} {L : Knot.IntFramedLink (𝓡 3) S3 (n + 1)}
    {M : BordismB.ClosedOrientedManifold 3} [ConnectedSpace M.carrier]
    (hL : Kirby.IsSurgery L M.carrier M.orientation) (x₀ : M.carrier)
    (h1 : L.toLink.linkingMatrix L.framing *ᵥ 1 = 0) :
    ∃ (N : ℕ) (w : List (Fin (N + 1 - 1) × Bool))
      (L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (n + 1))
      (v : Fin (n + 1) → ℝ → EuclideanSpace ℝ (Fin 3))
      (hv : ∀ c, Canon.IsFraming (L₀.toPeriodOne.curve c) (v c))
      (g : Fin (N + 1) → Fin (n + 1)) (f : Fin (n + 1) → Fin (N + 1))
      (π : FreeGroup (Fin (N + 1)) →* FundamentalGroup M.carrier x₀)
      (ψ : Manifold3.FreeFirstHomology M.carrier x₀ →+ ℤ),
      L.toLink.IsotopicB L₀.toSphere ∧
      Canon.BraidGroup.IsLabelledClosure (Canon.BraidGroup.ofWord w) ⟨L₀.toPeriodOne, v, hv⟩ g ∧
      IsLabelledWord w g f ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)) ∧
      f (g (Fin.last N)) = Fin.last N ∧
      Function.Surjective π ∧
      π.ker = Subgroup.normalClosure
        (Set.range (Sum.elim (Braid.artinRelator w) fun i => Dichromatic.loopWord w (f i))) ∧
      (∀ r, ψ (Manifold3.deckClass M.carrier x₀ (π (FreeGroup.of r))).toAdd = -1) ∧
      Module.finrank ℤ (Manifold3.FreeFirstHomology M.carrier x₀) +
        ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).rank = n + 1 := by
  obtain ⟨T, hlk, b, ρ, hρ, hρkill, hρker⟩ := exists_monoidHom_kernel_parallels hL x₀
  obtain ⟨N', w, e, he⟩ := L.exists_isFramedClosure
  obtain ⟨E, hmer, hpar⟩ := he.exists_mulEquiv_peripheral T hlk b
  obtain ⟨f₀, L₀, hf₀, hiso, he', hfr⟩ := id he
  obtain ⟨N, rfl⟩ : ∃ N, N' = N + 1 := ⟨N' - 1, by have := (f₀ 0).pos; omega⟩
  obtain ⟨v, hv, g, hg, hlab, -⟩ := hf₀.exists_isLabelledClosure
  set σ := Braid.strandPerm w
  have hguniq : ∀ p c, σ.SameCycle (f₀ c) p → g p = c := fun p c hc =>
    (hf₀.1 p).unique (hg p) hc
  have hgσ : ∀ p, g (σ p) = g p := fun p =>
    hguniq _ _ (Equiv.Perm.sameCycle_apply_right.2 (hg p))
  let f : Fin (n + 1) → Fin (N + 1) := fun i => if i = g (Fin.last N) then Fin.last N else f₀ i
  have hff : ∀ i, σ.SameCycle (f₀ i) (f i) := fun i => by
    rcases eq_or_ne i (g (Fin.last N)) with rfl | hi
    · simp only [f, if_pos]
      exact hg _
    · simp only [f, if_neg hi]
      exact Equiv.Perm.SameCycle.refl _ _
  have hgf : ∀ i, g (f i) = i := fun i => hguniq _ _ (hff i)
  have hsame : ∀ p, σ.SameCycle (f (g p)) p := fun p => (hff _).symm.trans (hg p)
  -- the exponents of the loop words
  set A := L.toLink.linkingMatrix L.framing with hA
  have hmat : L₀.toSphere.linkingMatrix (fun i => ReshetikhinTuraev.linkingMatrix w
      (ReshetikhinTuraev.Component.mk w (f₀ i)) (ReshetikhinTuraev.Component.mk w (f₀ i))) = A := by
    refine Matrix.ext fun i j => ?_
    rcases eq_or_ne i j with rfl | hij
    · simp [hA, Knot.Link.linkingMatrix, hfr, he']
    · rw [hA, Knot.Link.linkingMatrix_apply_of_ne _ _ hij,
        Knot.Link.linkingMatrix_apply_of_ne _ _ hij, hiso.sphereLinkingNumber_eq i j]
  have hrelab : ∀ {B : Type} [AddCommGroup B] (a : Fin (n + 1) → B) (k : Fin (N + 1)),
      FreeGroup.lift (fun p => Multiplicative.ofAdd (a (g p))) (Braid.artinRelator w k) = 1 :=
    fun {B} _ a k => by
      rw [Braid.artinRelator, map_mul, map_inv, Braid.map_artinWordEquiv_of,
        FreeGroup.lift_apply_of, FreeGroup.lift_apply_of, hgσ, inv_mul_cancel]
  have hexp : ∀ {B : Type} [AddCommGroup B] (a : Fin (n + 1) → B) (i : Fin (n + 1)),
      (FreeGroup.lift (fun p => Multiplicative.ofAdd (a (g p)))
        (Dichromatic.loopWord w (f i))).toAdd = ∑ j, A i j • a j := fun {B} _ a i => by
    rw [← hmat]
    exact hf₀.toAdd_lift_loopWord hg a i (hff i)
  have hword : IsLabelledWord w g f (A.map (Int.cast : ℤ → ℝ)) := by
    refine ⟨hgσ, hgf, hsame, fun i a => ?_⟩
    rw [colourChar, show (fun p => Multiplicative.ofAdd (-a (g p))) =
      fun p => Multiplicative.ofAdd ((-a) (g p)) from rfl, hexp]
    simp [Matrix.mulVec, dotProduct]
  -- the presentation
  choose γ hγ _ using fun i => exists_parallelLoop_representsLoop T i
  let j : FreeGroup (Fin (N + 1)) →* FundamentalGroup L.toLink.complement b :=
    E.toMonoidHom.comp (PresentedGroup.mk (Set.range (Braid.artinRelator w)))
  let π := ρ.comp j
  have hπ : Function.Surjective π := hρ.comp (Alexander.surjective_comp_presentedGroup_mk _ E)
  have hslot : ∀ i, e i = ReshetikhinTuraev.Component.mk w (f i) := fun i =>
    (he' i).trans (Quotient.sound (hff i))
  have hγeq : ∀ i (γ' : C(Circle, L.toLink.complement)),
      (∀ t : ℝ, (γ' (Circle.exp t) : S3) = T i (t, 1)) → γ' = γ i := fun i γ' hγ' =>
    ContinuousMap.ext fun z => Subtype.ext <| by
      rw [← Circle.exp_arg z, hγ', hγ]
  set r := Sum.elim (Braid.artinRelator w) fun i => Dichromatic.loopWord w (f i)
  have hker : π.ker = Subgroup.normalClosure (Set.range r) := by
    refine le_antisymm (fun z hz => ?_) (Subgroup.normalClosure_le_normal ?_)
    · let q := QuotientGroup.mk' (Subgroup.normalClosure (Set.range r))
      let Ψ₀ : PresentedGroup (Set.range (Braid.artinRelator w)) →*
          FreeGroup (Fin (N + 1)) ⧸ Subgroup.normalClosure (Set.range r) :=
        PresentedGroup.toGroup (f := fun p => q (FreeGroup.of p)) (by
          rintro _ ⟨p, rfl⟩
          rw [← show q = FreeGroup.lift (fun p => q (FreeGroup.of p)) from
            FreeGroup.ext_hom _ _ fun p => by simp]
          exact (QuotientGroup.eq_one_iff _).2
            (Subgroup.subset_normalClosure ⟨Sum.inl p, rfl⟩))
      have hΨ : ∀ y, Ψ₀ (PresentedGroup.mk _ y) = q y := fun y =>
        DFunLike.congr_fun (FreeGroup.ext_hom (Ψ₀.comp (PresentedGroup.mk _)) q fun p => by
          show Ψ₀ (PresentedGroup.of p) = q (FreeGroup.of p)
          exact PresentedGroup.toGroup.of _) y
      let Ψ := Ψ₀.comp E.symm.toMonoidHom
      have hΨj : ∀ y, Ψ (j y) = q y := fun y => by
        show Ψ₀ (E.symm (E (PresentedGroup.mk _ y))) = q y
        rw [E.symm_apply_apply, hΨ]
      have h2 : Ψ (j z) = 1 := hρker Ψ (fun i γ' hγ' =>
        (hpar i γ' hγ' (f i) (hslot i) _ Ψ).2 ((hΨj _).trans ((QuotientGroup.eq_one_iff _).2
          (Subgroup.subset_normalClosure ⟨Sum.inr i, rfl⟩)))) hz
      rw [hΨj] at h2
      exact (QuotientGroup.eq_one_iff _).1 h2
    · rintro _ ⟨(p | i), rfl⟩
      · show ρ (E (PresentedGroup.mk _ (Braid.artinRelator w p))) = 1
        rw [(PresentedGroup.mk_eq_one_iff).2 (Subgroup.subset_normalClosure
          (Set.mem_range_self p)), map_one, map_one]
      · exact (hpar i (γ i) (hγ i) (f i) (hslot i) _ ρ).1 (hρkill i (γ i) (hγ i))
  -- homomorphisms from the kernel of the linking matrix
  set dk := Manifold3.deckClass M.carrier x₀
  set χ := dk.comp π with hχdef
  have hχr : ∀ x, χ (r x) = 1 := fun x => by
    rw [hχdef, MonoidHom.comp_apply, show π (r x) = 1 from
      MonoidHom.mem_ker.1 (hker ▸ Subgroup.subset_normalClosure ⟨x, rfl⟩), map_one]
  set u : Fin (n + 1) → Manifold3.FreeFirstHomology M.carrier x₀ :=
    fun i => -(χ (FreeGroup.of (f i))).toAdd with hu
  have hχof : χ = FreeGroup.lift fun p => Multiplicative.ofAdd ((-u) (g p)) :=
    FreeGroup.ext_hom _ _ fun p => by
      obtain ⟨k, hk⟩ := (hsame p).exists_nat_pow_eq
      rw [FreeGroup.lift_apply_of, ← hk, Equiv.Perm.coe_pow,
        apply_iterate_strandPerm (fun k => hχr (Sum.inl k))]
      simp [hu, ← Equiv.Perm.coe_pow, hk]
  have hrel : ∀ i, ∑ j, A i j • u j = 0 := fun i => by
    have h0 := hexp (-u) i
    rw [← hχof, show χ (Dichromatic.loopWord w (f i)) = 1 from hχr (Sum.inr i), toAdd_one] at h0
    simpa using h0.symm
  have hlift : ∀ a : Fin (n + 1) → ℤ, A *ᵥ a = 0 →
      ∃ φ : Manifold3.FreeFirstHomology M.carrier x₀ →+ ℤ,
        ∀ p, φ (χ (FreeGroup.of p)).toAdd = -a (g p) := fun a ha => by
    let F := FreeGroup.lift fun p => Multiplicative.ofAdd ((-a) (g p))
    have hF : π.ker ≤ F.ker := by
      rw [hker]
      refine Subgroup.normalClosure_le_normal ?_
      rintro _ ⟨(p | i), rfl⟩
      · exact hrelab (-a) p
      · refine toAdd_eq_zero.1 ((hexp (-a) i).trans ?_)
        have := congrFun ha i
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
        simp [this]
    obtain ⟨φ, hφ⟩ := Manifold3.exists_deckClass_lift (π.liftOfSurjective hπ ⟨F, hF⟩)
    refine ⟨φ, fun p => (hφ _).trans ?_⟩
    rw [show π.liftOfSurjective hπ ⟨F, hF⟩ (π (FreeGroup.of p)) = F (FreeGroup.of p) from
      π.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hπ) ⟨F, hF⟩ _,
      FreeGroup.lift_apply_of, toAdd_ofAdd, Pi.neg_apply]
  obtain ⟨ψ, hψ⟩ := hlift 1 h1
  -- the rank
  have : Group.FG (FundamentalGroup M.carrier x₀) := Group.fg_of_surjective hπ
  obtain ⟨_, _⟩ := Manifold3.free_finite_freeFirstHomology (X := M.carrier) (x₀ := x₀)
  have hgen : ∀ x : Manifold3.FreeFirstHomology M.carrier x₀,
      x ∈ AddSubgroup.closure (Set.range u) := fun x => by
    obtain ⟨y, hy⟩ := (Manifold3.deckClass_surjective.comp hπ) (Multiplicative.ofAdd x)
    have := apply_mem_closure (f := f) (fun k => hχr (Sum.inl k))
      (fun p => ⟨g p, hsame p⟩) y
    rw [show χ y = Multiplicative.ofAdd x from hy, toAdd_ofAdd] at this
    refine AddSubgroup.closure_le _ |>.2 ?_ this
    rintro _ ⟨i, rfl⟩
    simpa [hu] using neg_mem (AddSubgroup.subset_closure (Set.mem_range_self i) :
      u i ∈ AddSubgroup.closure (Set.range u))
  let Θ : (Manifold3.FreeFirstHomology M.carrier x₀ →ₗ[ℤ] ℤ) →ₗ[ℤ]
      LinearMap.ker A.mulVecLin :=
    LinearMap.codRestrict _
      (LinearMap.pi fun i => LinearMap.applyₗ (u i)) fun φ => by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        funext i
        have := congrArg φ (hrel i)
        simpa [Matrix.mulVec, dotProduct] using this
  have hΘ : Function.Bijective Θ := by
    refine ⟨fun φ φ' h => LinearMap.ext fun x => ?_, fun a => ?_⟩
    · induction hgen x using AddSubgroup.closure_induction with
      | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        exact congrFun (congrArg Subtype.val h) i
      | zero => simp
      | add y z _ _ hy hz => simp [hy, hz]
      | neg y _ hy => simp [hy]
    · obtain ⟨φ, hφ⟩ := hlift a.1 (LinearMap.mem_ker.1 a.2)
      refine ⟨φ.toIntLinearMap, Subtype.ext (funext fun i => ?_)⟩
      show φ (u i) = a.1 i
      simp [hu, map_neg, hφ, hgf]
  refine ⟨N, w, L₀, v, hv, g, f, π, ψ, hiso, hlab, hword, ?_, hπ, hker, fun p => hψ p, ?_⟩
  · simp [f]
  · rw [Matrix.rank_map_intCast_real, show Module.finrank ℤ (Manifold3.FreeFirstHomology _ x₀) =
      Module.finrank ℤ (LinearMap.ker A.mulVecLin) by
        rw [← (LinearEquiv.ofBijective Θ hΘ).finrank_eq, Module.finrank_linearMap_self],
      Matrix.rank, ← (A.mulVecLin.quotKerEquivRange).finrank_eq, add_comm,
      Submodule.finrank_quotient_add_finrank, Module.finrank_fin_fun]

end Lescop

end
