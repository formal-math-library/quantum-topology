import Canon.Bridge.Proofs.SpinModular.Pair.BlowDown
import Canon.Bridge.Proofs.SpinModular.Pair.LoopReversal
import Canon.Bridge.Proofs.SpinModular.Pair.Steps
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SurgerySpatialPart
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.AvoidCurves

/-!
# The surgery formula on the sphere in a modular category

A link on which surgery gives back the sphere, all its components in the Kirby colour beside
coloured framed loops, has the value of what these loops become in the new sphere, times the Gauss
sums to the powers of the two inertia indices of the link: the formula holds for the empty link and
passes along isotopy steps and blow-downs of unit circles.

## Main definitions

* `Canon.RibbonValue.kirbyValue`: the value of a graph with a link in the Kirby colour.
* `Canon.RibbonValue.surgeryFactor`: the factor of a link.

## Main results

* `Canon.RibbonValue.kirbyValue_eq_surgeryFactor_mul`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.RibbonValue

open Skein.RibbonLevel
open EmbeddedRibbonGraph (IsCarriedBy)

universe w v u

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [BraidedCategory C] [RibbonCategory C]
  [HasScalarEnd_o k (𝟙_ C)] [Fintype (SimpleClass C)]

/-- The value of a graph with every component of a framed link in the Kirby colour. -/
abbrev kirbyValue (G : ClosedGraph C) (L : SpatialFramedLink) : k :=
  valueWithLoops k G L.toFramedLink (fun s : SimpleClass C => s.rep) fun _ s => qdim k s.rep

/-- The Gauss sums to the powers of the two inertia indices of a link. -/
abbrev surgeryFactor (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C] [RibbonCategory C]
    [HasScalarEnd_o k (𝟙_ C)] [∀ s : SimpleClass C, HasScalarEnd_o k s.rep]
    [Finite (SimpleClass C)] (L : SpatialFramedLink) : k :=
  gaussSum k C ^ L.sigmaPos * gaussSumInv k C ^ L.sigmaNeg

variable {k} [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsModularCategory k C]
  [∀ s : SimpleClass C, HasScalarEnd_o k s.rep]

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsModularCategory k C]
  [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] in
/-- A graph carried to one without edges and coupons has neither. -/
theorem numEdges_eq_zero_of_isCarriedBy {M : Type*} [TopologicalSpace M]
    [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] {f : E3 → M} {G : ClosedGraph C}
    {G' : EmbeddedRibbonGraph C (CouponColour C) (𝓡 3) M} (h : IsCarriedBy f G.1 G')
    (hE : G'.numEdges = 0) (hP : G'.numCoupons = 0) :
    G.1.numEdges = 0 ∧ G.1.numCoupons = 0 := by
  obtain ⟨-, eE, eC, -⟩ := h
  exact ⟨by simpa [hE] using Fintype.card_congr eE, by simpa [hP] using Fintype.card_congr eC⟩

variable {A B : SphereSurgery}

/-- Along an isotopy step the values with the Kirby colour agree. -/
theorem kirbyValue_eq_of_isIsotopyStep (h : A.link.IsIsotopyStep A.glue B.link B.glue)
    {GA GB G' : ClosedGraph C} (hE : G'.1.numEdges = 0) (hP : G'.1.numCoupons = 0)
    (dA : Disjoint A.link.toLink.image GA.1.image) (dB : Disjoint B.link.toLink.image GB.1.image)
    (cA : IsCarriedBy (A.glue ∘ toSphereThree) GA.1 (inSphere G'))
    (cB : IsCarriedBy (B.glue ∘ toSphereThree) GB.1 (inSphere G')) :
    kirbyValue k GA A.link = kirbyValue k GB B.link := by
  classical
  obtain ⟨s, e, φ, -, -, -, htr⟩ := exists_isotopyTransfer (C := C) h B.isGluedBy
  obtain ⟨-, hiso⟩ := htr GA GB _ dA dB cA cB
  obtain ⟨hE', hP'⟩ := numEdges_eq_zero_of_isCarriedBy cA hE hP
  have hd : Disjoint A.link.toFramedLink.image GA.1.image := by
    rw [A.link.toFramedLink_image_eq]; exact dA
  have hd' : Disjoint (A.link.reverseComponents s).toFramedLink.image GA.1.image := by
    rw [(A.link.reverseComponents s).toFramedLink_image_eq]
    exact (A.link.toLink.image_reverseComponents_eq s).symm ▸ dA
  have hdB : Disjoint B.link.toFramedLink.image GB.1.image := by
    rw [B.link.toFramedLink_image_eq]; exact dB
  rw [kirbyValue, ← valueWithLoops_reverse GA hE' hP' A.link s hd hd',
    valueWithLoops_of_disjoint hd', kirbyValue, valueWithLoops_of_disjoint hdB]
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl (SimpleClass C))) _ _ fun f => ?_
  exact congrArg₂ (· * ·) (Fintype.prod_equiv e _ _ fun i => by simp)
    (value_eq_of_isIsotopic (hiso _ hd' hdB))

/-- A circle in the Kirby colour is blown down from beside a link in the Kirby colour. -/
private theorem kirbyValue_eq_circleFactor_mul {A B : SpatialFramedLink}
    {e : Option (Fin B.numComponents) ≃ Fin A.numComponents} {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (htw : A.IsCircleTwistVia B e ε)
    (hk : ∀ j t, A.curve (e (some j)) t ∉ twistWall ∧
      B.curve j t = fullTwist (-ε) (A.curve (e (some j)) t) ∧
      B.framing j t =
        fderiv ℝ (fullTwist (-ε)) (A.curve (e (some j)) t) (A.framing (e (some j)) t))
    {RA RB : ClosedGraph C} (dA : Disjoint A.toFramedLink.image RA.1.image)
    (dB : Disjoint B.toFramedLink.image RB.1.image) (hW : Disjoint RA.1.image twistWall)
    (hcar : IsCarriedBy (fullTwist (-ε)) RA.1 RB.1) :
    kirbyValue k RA A = circleFactor k C ε * kirbyValue k RB B := by
  classical
  -- the other components and the circle
  let f : Fin B.numComponents ↪ Fin A.numComponents :=
    ⟨fun j => e (some j), fun a b hab => Option.some_inj.1 (e.injective hab)⟩
  let e₁ : Fin A.numComponents ≃ Fin B.numComponents ⊕ Fin 1 :=
    e.symm.trans ((Equiv.optionEquivSumPUnit.{0} _).trans
      ((Equiv.refl _).sumCongr finOneEquiv.symm))
  have he : ∀ j, e₁ (f j) = .inl j := fun j => by
    show Sum.map _root_.id _ (Equiv.optionEquivSumPUnit _ (e.symm (e (some j)))) = _
    rw [e.symm_apply_apply]
    rfl
  have he₀ : e₁ (e none) = .inr 0 := by
    simp [e₁, eq_iff_true_of_subsingleton]
  let L' := A.selectComponents f
  let U := A.selectComponents
    ⟨fun _ : Fin 1 => e none, fun _ _ _ => Subsingleton.elim _ _⟩
  have hband : ∀ i, A.toFramedLink.band i =
      Sum.elim L'.toFramedLink.band U.toFramedLink.band (e₁ i) := fun i => by
    obtain ⟨_ | j, rfl⟩ := e.surjective i
    · exact (congrArg (Sum.elim L'.toFramedLink.band U.toFramedLink.band) he₀).symm ▸ rfl
    · exact (congrArg (Sum.elim L'.toFramedLink.band U.toFramedLink.band) (he j)).symm ▸ rfl
  have hsplit := dA
  rw [FramedLink.image_eq_union (L₁ := L'.toFramedLink) (L₂ := U.toFramedLink) e₁ hband,
    disjoint_union_left] at hsplit
  let w₁ : Fin L'.toFramedLink.numComponents → SimpleClass C → k := fun _ s => qdim k s.rep
  let w₂ : Fin U.toFramedLink.numComponents → SimpleClass C → k := fun _ s => qdim k s.rep
  have hw : ∀ (i : Fin A.toFramedLink.numComponents) (s : SimpleClass C),
      Sum.elim w₁ w₂ (e₁ i) s = qdim k s.rep := fun i s => by rcases e₁ i <;> rfl
  let e₂ : Fin A.toFramedLink.numComponents ≃
      Fin L'.toFramedLink.numComponents ⊕ Fin U.toFramedLink.numComponents := e₁
  have hA : kirbyValue k RA A = valueWithLoops k RA A.toFramedLink
      (fun s : SimpleClass C => s.rep) fun i => Sum.elim w₁ w₂ (e₂ i) :=
    congrArg (valueWithLoops k RA A.toFramedLink _) (funext fun i => funext fun a => (hw i a).symm)
  have hsum := valueWithLoops_eq_sum (G := RA) (L := A.toFramedLink) (L₁ := L'.toFramedLink)
    (L₂ := U.toFramedLink) e₂ hband hsplit.1 hsplit.2 (fun s : SimpleClass C => s.rep) w₁ w₂
  refine (hA.trans hsum).trans ?_
  rw [kirbyValue, valueWithLoops_of_disjoint dB, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  change Fin B.numComponents → SimpleClass C at g
  -- blow the circle down beside the colouring of the others
  have hterm := valueWithLoops_blowDown (k := k)
    (withLoops RA L'.toFramedLink ((fun s : SimpleClass C => s.rep) ∘ g) hsplit.1)
    (withLoops RB B.toFramedLink ((fun s : SimpleClass C => s.rep) ∘ g) dB) ε hε U rfl
    (fun _ => htw.1) (fun _ => htw.2.1) ?_ ?_
  · exact (congrArg (_ * ·) hterm).trans (mul_left_comm _ (circleFactor k C ε) _)
  · rw [image_withLoops, L'.toFramedLink_image_eq]
    refine Disjoint.union_left (Set.disjoint_left.2 fun x hx => ?_) hW
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hx
    exact (hk j t).1
  · refine (SpatialFramedLink.isCarriedBy_toRibbonGraph L' B (Equiv.refl _)
      (fullTwist (-ε)) (fun j => ⟨.id, fun t => (hk j t).2.1.symm, ?_⟩) _).union hcar
      (hsplit.1.mono_left (FramedLink.image_toRibbonGraph L'.toFramedLink _).le)
      (dB.mono_left (FramedLink.image_toRibbonGraph B.toFramedLink _).le)
    have hfr : (fun t => fderiv ℝ (fullTwist (-ε)) (L'.curve j t) (L'.framing j t)) =
        B.framing j := funext fun t => (hk j t).2.2.symm
    rw [hfr]
    exact (B.isFraming j).homotopic_refl

/-- Along a unit circle step the values with the Kirby colour differ by the factor of the
circle. -/
theorem exists_kirbyValue_eq_of_isUnitCircleStep
    (h : A.link.IsUnitCircleStep A.glue B.link B.glue) :
    ∃ c : k, c ≠ 0 ∧ surgeryFactor k C A.link = c * surgeryFactor k C B.link ∧
      ∀ (GA GB G' : ClosedGraph C), Disjoint A.link.toLink.image GA.1.image →
        Disjoint B.link.toLink.image GB.1.image →
        IsCarriedBy (A.glue ∘ toSphereThree) GA.1 (inSphere G') →
        IsCarriedBy (B.glue ∘ toSphereThree) GB.1 (inSphere G') →
        kirbyValue k GA A.link = c * kirbyValue k GB B.link := by
  classical
  obtain ⟨e, ε, hε, -, htw, hk, htr⟩ := exists_circleTransfer (C := C) h A.isGluedBy B.isGluedBy
  have hS := IsModularCategory.isUnit_sMatrix (k := k) (C := C)
  refine ⟨circleFactor k C ε, ?_, ?_, fun GA GB G' dA' dB' cA cB => ?_⟩
  · rw [circleFactor]
    split_ifs
    exacts [gaussSum_ne_zero hS, gaussSumInv_ne_zero hS]
  · obtain ⟨hp, hn⟩ := htw.sigma_eq hε
    rw [surgeryFactor, surgeryFactor, hp, hn, circleFactor]
    rcases hε with rfl | rfl <;> norm_num [pow_succ] <;> ring
  obtain ⟨RA, RB, dA, dB, φ, -, -, hW, hcar, hisoA, hisoB⟩ := htr GA GB _ dA' dB' cA cB
  have hgA : Disjoint A.link.toFramedLink.image GA.1.image := by
    rw [A.link.toFramedLink_image_eq]; exact dA'
  have hgB : Disjoint B.link.toFramedLink.image GB.1.image := by
    rw [B.link.toFramedLink_image_eq]; exact dB'
  exact (valueWithLoops_congr hgA dA (fun c => hisoA c hgA) _ _).trans
    ((kirbyValue_eq_circleFactor_mul hε htw hk dA dB hW hcar).trans
      (congrArg _ (valueWithLoops_congr hgB dB (fun c => hisoB c hgB) _ _).symm))

variable (k C) in
/-- The formula for one surgery of the sphere onto itself. -/
private def HasFormula (P : SphereSurgery) : Prop :=
  ∀ G G' : ClosedGraph C, G'.1.numEdges = 0 → G'.1.numCoupons = 0 →
    Disjoint P.link.toLink.image G.1.image →
    IsCarriedBy (P.glue ∘ toSphereThree) G.1 (inSphere G') →
    kirbyValue k G P.link = surgeryFactor k C P.link * value k G'

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsModularCategory k C] in
private theorem hasFormula_of_numComponents_eq_zero (P : SphereSurgery)
    (h : P.link.numComponents = 0) : HasFormula k C P := by
  intro G G' _ _ hd hc
  obtain ⟨D, hD, hDe⟩ := P.isGluedBy.exists_diffeomorph_of_numComponents_eq_zero h
  have hc' : IsCarriedBy (D ∘ toSphereThree) G.1 (inSphere G') := hDe ▸ hc
  have hiso := isIsotopic_of_isCarriedBy_sphere D hD
    (hc'.map_source contMDiff_toSphereThree toSphereThree_injective
      mfderiv_toSphereThree_injective fun x _ => D.mdifferentiable (by simp) _)
  have hp : P.link.sigmaPos = 0 := Nat.le_zero.1 ((sigPos_le_finrank _).trans (by simp [h]))
  have hn : P.link.sigmaNeg = 0 := Nat.le_zero.1 ((sigPos_le_finrank _).trans (by simp [h]))
  rw [kirbyValue, valueWithLoops_of_numComponents_eq_zero (L := P.link.toFramedLink) h,
    value_eq_of_isIsotopic hiso, surgeryFactor, hp, hn]
  simp

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsModularCategory k C] in
/-- A formula passes to a surgery whose values are a multiple of those of the surgery with it. -/
private theorem hasFormula_of_compares {P Q : SphereSurgery} {c : k}
    (hPQ : ∀ (G GQ G' : ClosedGraph C), G'.1.numEdges = 0 → G'.1.numCoupons = 0 →
      Disjoint P.link.toLink.image G.1.image → Disjoint Q.link.toLink.image GQ.1.image →
      IsCarriedBy (P.glue ∘ toSphereThree) G.1 (inSphere G') →
      IsCarriedBy (Q.glue ∘ toSphereThree) GQ.1 (inSphere G') →
      kirbyValue k G P.link = c * kirbyValue k GQ Q.link)
    (hc : surgeryFactor k C P.link = c * surgeryFactor k C Q.link) (hQ : HasFormula k C Q) :
    HasFormula k C P := by
  intro G₀ G₀' hE hP hd₀ hc₀
  -- the curves to be avoided
  let z : Fin Q.link.numComponents ⊕ Unit → ℝ → SphereThree :=
    Sum.elim (fun i t => Q.core i (t, 0)) fun _ _ => Q.glue SphereThree.northPole
  have hz : ∀ j, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (z j) := by
    rintro (i | u)
    · exact fun t => (Q.gluing.solid_localDiffeomorph i (t, 0)).contMDiffAt.comp t
        (ContDiff.contMDiff (f := fun t : ℝ => ((t, 0) : ℝ × ℂ)) (by fun_prop) t)
    · exact contMDiff_const
  have hZ : IsClosed (⋃ j, range (z j)) := by
    refine isClosed_iUnion_of_finite fun j => ?_
    rcases j with i | u
    · have hp : Periodic (fun t => Q.core i (t, 0)) 1 := fun t => Q.gluing.solid_periodic i t 0
      show IsClosed (range fun t => Q.core i (t, 0))
      rw [← hp.image_Icc one_pos 0]
      exact (isCompact_Icc.image (hz (.inl i)).continuous).isClosed
    · rw [show z (.inr u) = fun _ => Q.glue SphereThree.northPole from rfl, range_const]
      exact isClosed_singleton
  set f := P.glue ∘ toSphereThree
  set V := toSphereThree ⁻¹' (f '' P.link.toLink.imageᶜ)
  have hV : IsOpen V := by
    have := P.gluing.isOpenEmbedding_spatial.isOpen_range
    refine IsOpen.preimage continuous_toSphereThree ?_
    convert this using 1
    ext p
    exact ⟨fun ⟨x, hx, e⟩ => ⟨⟨x, hx⟩, e⟩, fun ⟨x, e⟩ => ⟨x, x.2, e⟩⟩
  have him : ∀ X : ClosedGraph C, (inSphere X).image = toSphereThree '' X.1.image := fun X =>
    X.1.image_map _ _ _
  have hG'V : G₀'.1.image ⊆ V := fun x hx => by
    have hx' : toSphereThree x ∈ (inSphere G₀').image := (him G₀').ge (mem_image_of_mem _ hx)
    rw [← hc₀.image_eq] at hx'
    exact image_mono (fun y hy hL => disjoint_left.1 hd₀ hL hy) hx'
  obtain ⟨s, l, hl, hcov⟩ := exists_curves_cover_preimage_toSphereThree hz
  obtain ⟨h, hh, hoff⟩ := G₀'.1.exists_isIsotopicToIdIn_disjoint_image hl
    (hZ.preimage continuous_toSphereThree) hcov hV hG'V
  obtain ⟨G, G', hgG₀, hgG, himg, hiso', ⟨hE', hP'⟩, hisoL, hd, hcar⟩ := exists_move P hd₀ hc₀ hh
  have hoff' : ∀ j t, z j t ∉ toSphereThree '' G'.1.image := by
    rintro j t ⟨x, hx, e⟩
    exact disjoint_left.1 hoff (himg ▸ hx) (mem_iUnion.2 ⟨j, t, e.symm⟩)
  obtain ⟨GQ, hdQ, hcQ⟩ := exists_pullback Q G' (fun i t => hoff' (.inl i) t) (hoff' (.inr ()) 0)
  have hE'' := hE'.trans hE
  have hP'' := hP'.trans hP
  rw [show kirbyValue k G₀ P.link = kirbyValue k G P.link from
      valueWithLoops_congr hgG₀ hgG hisoL _ _,
    hPQ G GQ G' hE'' hP'' hd hdQ hcar hcQ, hQ GQ G' hE'' hP'' hdQ hcQ, hc,
    value_eq_of_isIsotopic hiso']
  ring

/-- **The surgery formula on the sphere.** If surgery on a link gives back the sphere and takes
coloured loops beside the link to the loops of `G'`, the value with the link in the Kirby colour is
the factor of the link times the value of `G'`. -/
theorem kirbyValue_eq_surgeryFactor_mul (P : SphereSurgery) (G G' : ClosedGraph C)
    (hE : G'.1.numEdges = 0) (hP : G'.1.numCoupons = 0)
    (hd : Disjoint P.link.toLink.image G.1.image)
    (hc : IsCarriedBy (P.glue ∘ toSphereThree) G.1 (inSphere G')) :
    kirbyValue k G P.link = surgeryFactor k C P.link * value k G' := by
  refine SphereSurgery.induction_on_steps (Q := HasFormula k C)
    hasFormula_of_numComponents_eq_zero ?_ ?_ P G G' hE hP hd hc
  · intro A B h hB
    obtain ⟨hp, hn⟩ := h.sigma_eq
    exact hasFormula_of_compares (c := 1)
      (fun GA GB G' hE hP dA dB cA cB =>
        (kirbyValue_eq_of_isIsotopyStep h hE hP dA dB cA cB).trans (one_mul _).symm)
      (by rw [surgeryFactor, surgeryFactor, hp, hn, one_mul]) hB
  · intro A B h
    obtain ⟨c, hc0, hfac, hval⟩ := exists_kirbyValue_eq_of_isUnitCircleStep (k := k) (C := C) h
    refine ⟨fun hA => hasFormula_of_compares (c := c⁻¹) (fun GB GA G' _ _ dB dA cB cA => ?_) ?_ hA,
      hasFormula_of_compares (c := c) (fun GA GB G' _ _ => hval GA GB G') hfac⟩
    · rw [hval GA GB G' dA dB cA cB, inv_mul_cancel_left₀ hc0]
    · rw [hfac, inv_mul_cancel_left₀ hc0]

end Canon.RibbonValue

end
