/-
Brackets of algebraically split links read on one link in space.
-/
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.UnlinkKnots
import Canon.Other.Proofs.FiniteType.HomologySphere.Filtration
import Canon.Other.Proofs.Lemmas.FiniteType.Goussarov.GraphSchemeFiltration
import Canon.Other.Proofs.Lemmas.Knot.LinkingMatrixSymm
import Canon.Other.Proofs.Lemmas.Manifold.Casson.DiagonalPresentation
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.MovedExtension
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.UnionPresentation

/-!
# Brackets of algebraically split links read in space

The bracket of an algebraically split link with `d` components in a homology sphere is the
alternating sum over the sublinks of one framed link in space with `d` marked components: the
marks are framed `±1`, link no other component, and the surgeries are presented by the unmarked
components together with the marks in the subset.

The homology sphere is surgery on a link without linking with framings `±1`.  An isotopy carries
the given knots off the new cores to curves winding round no component, so the gluing composed
with its inverse reads the knots themselves in space.  As every surgery in the bracket is a
homology sphere, the linking matrix of each sublink is unimodular; with one mark this gives the
framing `±1`, and with two it gives linking number zero.

## Main results

* `Canon.exists_spatial_of_mem_algebraicallySplitBrackets`
-/

noncomputable section

open Set Function Topology Matrix
open scoped Manifold ContDiff

namespace Canon

open Link (tubeCover)
open SphereThree (northPole)

private abbrev V3 := EuclideanSpace ℝ (Fin 3)

/-- An integral symmetric matrix whose principal minors are units has entries `±1` on the diagonal
and `0` off it. -/
private theorem apply_eq_of_forall_isUnit_det {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ}
    (hA : A.IsSymm) (h : ∀ {k : ℕ} (v : Fin k → Fin d), Injective v → IsUnit (A.submatrix v v).det)
    (i : Fin d) : (A i i = 1 ∨ A i i = -1) ∧ ∀ j, j ≠ i → A i j = 0 := by
  have hdiag : ∀ a, A a a = 1 ∨ A a a = -1 := fun a => Int.isUnit_iff.1 (by
    simpa only [det_fin_one, submatrix_apply, cons_val_zero] using
      h ![a] (injective_of_subsingleton _))
  refine ⟨hdiag i, fun j hj => ?_⟩
  have hv : Injective ![i, j] := by
    intro a b e
    fin_cases a <;> fin_cases b <;> simp_all
  have hd : A i i * A j j - A i j * A i j = 1 ∨ A i i * A j j - A i j * A i j = -1 :=
    Int.isUnit_iff.1 (by
      simpa only [det_fin_two, submatrix_apply, cons_val_zero, cons_val_one, hA.apply i j]
        using h ![i, j] hv)
  have hlt : -2 < A i j ∧ A i j < 2 := by
    rcases hdiag i with hi | hi <;> rcases hdiag j with hj' | hj' <;> rw [hi, hj'] at hd <;>
      constructor <;> rcases hd with hd | hd <;> nlinarith
  obtain ⟨l, hl⟩ : ∃ l, A i j = l := ⟨_, rfl⟩
  rw [hl] at hlt hd ⊢
  rcases hdiag i with hi | hi <;> rcases hdiag j with hj' | hj' <;> rw [hi, hj'] at hd <;>
    obtain ⟨h₁, h₂⟩ := hlt <;> interval_cases l <;> simp_all

/-- Off the diagonal a linking matrix has the linking numbers. -/
private theorem linkingMatrix_apply_of_ne (F : SpatialFramedLink) {i j : Fin F.numComponents}
    (h : i ≠ j) : F.linkingMatrix i j = F.toLink.linkingNumber h :=
  dif_neg h

/-- Some components of a framed link are a framed link with that part of the linking matrix. -/
private theorem exists_curve_linkingMatrix_eq (F : SpatialFramedLink)
    (C : Finset (Fin F.numComponents)) :
    ∃ (H : SpatialFramedLink) (e : Fin H.numComponents ≃ C), (∀ a, H.curve a = F.curve (e a)) ∧
      ∀ a b, H.linkingMatrix a b = F.linkingMatrix (e a) (e b) := by
  let H : SpatialFramedLink :=
    { toLink := F.toLink.sublink C
      framing := fun j => F.framing (C.orderEmbOfFin rfl j)
      isFraming := fun _ => F.isFraming _ }
  refine ⟨H, (C.orderIsoOfFin rfl).toEquiv, fun _ => rfl, fun i j => ?_⟩
  by_cases h : i = j
  · subst h
    simp only [SpatialFramedLink.linkingMatrix, dif_pos]
    rfl
  · exact (linkingMatrix_apply_of_ne _ h).trans
      (linkingMatrix_apply_of_ne _ ((C.orderEmbOfFin rfl).injective.ne h)).symm

/-- The bracket of an algebraically split link in a homology sphere, read in space: a framed link
with marked components framed `±1` and linking no other component, each surgery of the bracket
presented by the unmarked components and the marks in the subset. -/
theorem exists_spatial_of_mem_algebraicallySplitBrackets {d : ℕ}
    {x : HomologySphereClass →₀ ℚ} (hx : x ∈ algebraicallySplitBrackets ℚ d) :
    ∃ (G : SpatialFramedLink) (m : Fin d → Fin G.numComponents)
      (N : Finset (Fin d) → OrientedHomologySphere),
      Injective m ∧ x = surgeryAlternatingSum ℚ N ∧
      (∀ i, G.framingNumber (m i) = 1 ∨ G.framingNumber (m i) = -1) ∧
      (∀ i j (h : m i ≠ j), G.toLink.linkingNumber h = 0) ∧
      ∀ S : Finset (Fin d), ∃ (H : SpatialFramedLink)
        (iota : Fin H.numComponents → Fin G.numComponents), Injective iota ∧
        (∀ a, G.curve (iota a) = H.curve a) ∧
        (∀ a, H.framingNumber a = G.framingNumber (iota a)) ∧
        (∀ b, b ∈ range iota ↔ ∀ i, m i = b → i ∈ S) ∧
        H.IsSurgeryPresentation (N S).orientation := by
  classical
  obtain ⟨M, τ, N, ⟨hl, -, -⟩, hN, rfl⟩ := hx
  have : ConnectedSpace M.carrier := M.isIntegralHomologySphere.connectedSpace
  have : Nonempty SphereThree := ⟨northPole⟩
  obtain ⟨L, f, hlk, hf, T, ψ, σ, hT, g⟩ := M.exists_splitLink_integralSurgery
  -- an isotopy carries the knots off the new cores to curves which wind round no component
  have hτ : IsTubeSystem fun i => τ i ∘ tubeCover :=
    isTubeSystem_comp_tubeCover (fun i => (hl.tube i).isLocalDiffeomorph)
      (fun i => (hl.tube i).isOpenEmbedding.injective)
      fun i j p q e => by_contra fun hne => disjoint_left.1 (hl.disjoint hne) ⟨p, rfl⟩ ⟨q, e.symm⟩
  obtain ⟨h, hh, hoff, hwind⟩ := g.exists_isotopy_unlinked_family hT hf hlk hτ
  have hop : ∀ {k : M.carrier → M.carrier}, IsIsotopicToIdIn (𝓡 3) univ k →
      IsOrientationPreserving M.orientation M.orientation k := fun hk => by
    obtain ⟨Φ, a, b, c, e, K, hK, -, hK'⟩ := hk
    exact IsCompactlyIsotopicToId.isOrientationPreserving ⟨Φ, a, b, c, e, K, hK, hK'⟩
  obtain ⟨k, hk, hkh, -⟩ := hh.exists_inverse
  obtain ⟨D, rfl⟩ := hk.exists_diffeomorph
  obtain ⟨φh, hφh⟩ := hh.exists_diffeomorph
  have g' := g.comp_orientationPreserving D (hop hk)
  obtain ⟨φ, -, hφ⟩ := g.exists_exteriorInverse
  -- the map into space near the knots
  set Z := insert (ψ northPole) (tubeCores σ)
  have hZ : IsClosed Z := (isClosed_singleton (x := ψ northPole)).union
    g.isSurgeryExchange.target_tubes.isCompact_tubeCores.isClosed
  set O := h ⁻¹' Zᶜ
  have hO : IsOpen O := hZ.isOpen_compl.preimage hh.contMDiff.continuous
  let m : M.carrier → V3 := fun y => ofSphereThree (φ (h y))
  have hne : ∀ y ∈ O, φ (h y) ≠ northPole := fun y hy e =>
    hy (.inl (by rw [← (hφ _ fun hm => hy (.inr hm)).2.1, e]))
  have hmS : ∀ y ∈ O, toSphereThree (m y) = φ (h y) := fun y hy =>
    toSphereThree_ofSphereThree (hne y hy)
  have hback : ∀ y ∈ O, D (ψ (toSphereThree (m y))) = y := fun y hy => by
    rw [hmS y hy, (hφ _ fun hm => hy (.inr hm)).2.1]
    exact hkh y
  have hminj : InjOn m O := fun y hy z hz e => by
    rw [← hback y hy, ← hback z hz, e]
  have hml : ∀ y ∈ O, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ m y ∧
      PreservesOrientationAt M.orientation (standardOrientation 3) m y := fun y hy => by
    obtain ⟨-, -, hφl, hφo⟩ := hφ (h y) fun hm => hy (.inr hm)
    have hhl : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ h y := hφh ▸ φh.isLocalDiffeomorph y
    obtain ⟨hsl, hso⟩ := isLocalDiffeomorphAt_ofSphereThree (hne y hy)
    have hφh' : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (φ ∘ h) y := hhl.comp _ _ hφl
    refine ⟨hφh'.comp _ _ hsl, ?_⟩
    exact PreservesOrientationAt.comp (g := ofSphereThree) (f := φ ∘ h) hso
      (PreservesOrientationAt.comp hφo (hop hh y) (hφl.mdifferentiableAt (by simp))
        (hhl.mdifferentiableAt (by simp)))
      (hsl.mdifferentiableAt (by simp)) (hφh'.mdifferentiableAt (by simp))
  -- thin tubes about the knots, read in space
  have hcoreO : ∀ i, coreCircle (τ i) ⊆ O := fun i => by
    rintro _ ⟨z, rfl⟩
    have := hoff i (Complex.arg z / (2 * Real.pi))
    simp only [Function.comp_apply, Link.tubeCover_arg] at this
    exact this
  obtain ⟨W, hW, hcW, hWO⟩ := normal_exists_closure_subset
    (isCompact_iUnion fun i => isCompact_range (f := fun z : Circle => τ i (z, 0))
      ((hl.tube i).isOpenEmbedding.continuous.comp (by fun_prop))).isClosed hO
    (iUnion_subset hcoreO)
  obtain ⟨ε, hε, hlS, hεW, -⟩ := hl.exists_squeeze (W := fun _ => W) (fun _ => hW)
    fun i => (subset_iUnion (fun i => coreCircle (τ i)) i).trans hcW
  set τ' : Fin d → Circle × ℂ → M.carrier := fun i =>
    τ i ∘ fun q : Circle × ℂ => (q.1, BorromeanTubes.squeeze (ε i) q.2)
  have hτO : ∀ i, range (τ' i) ⊆ O := fun i => (hεW i).trans (subset_closure.trans hWO)
  set t : Fin d → Circle × ℂ → V3 := fun i => m ∘ τ' i
  have ht : IsFramedLinkTubes (standardOrientation 3) t :=
    { tube := fun i => (hlS.tube i).comp_of_subset (hτO i) hminj (fun p hp => (hml p hp).1)
        fun p hp => (hml p hp).2
      disjoint := fun i j hij => by
        simp only [t, range_comp]
        exact (hlS.disjoint hij).image hminj (hτO i) (hτO j)
      finite := inferInstance }
  set C := m '' closure W
  have hC : IsCompact C := isClosed_closure.isCompact.image_of_continuousOn fun y hy =>
    (hml y (hWO hy)).1.contMDiffAt.continuousAt.continuousWithinAt
  have hCL : Disjoint C L.image := disjoint_left.2 fun _ hx hxL => by
    obtain ⟨y, hy, rfl⟩ := hx
    exact (hφ _ fun hm => hWO hy (.inr hm)).1 (hmS y (hWO hy) ▸ mem_image_of_mem _ hxL)
  have htC : ∀ i, range (t i) ⊆ C := fun i => by
    rintro _ ⟨q, rfl⟩
    exact mem_image_of_mem m (subset_closure (hεW i (mem_range_self q)))
  have hback' : ∀ i, (D ∘ ψ) ∘ toSphereThree ∘ t i = τ' i := fun i =>
    funext fun q => hback _ (hτO i (mem_range_self q))
  -- thin tubes about the presentation, off the marks, and the whole link
  obtain ⟨T₂, -, hT₂, -, -, hT₂C⟩ := g'.exists_oriented_avoiding hT
    (hC.image continuous_toSphereThree).isClosed
    ((disjoint_image_iff toSphereThree_injective).2 hCL)
  have hT₂s : IsTubeSystem T₂ :=
    { isLocalDiffeomorph := fun i p => hT₂.1.isLocalDiffeomorphAt_apply i p
      periodic := hT₂.1.periodic
      eq_imp := hT₂.1.eq_imp }
  have hts : IsTubeSystem fun i => t i ∘ tubeCover :=
    isTubeSystem_comp_tubeCover (fun i => (ht.tube i).isLocalDiffeomorph)
      (fun i => (ht.tube i).isOpenEmbedding.injective)
      fun i j p q e => by_contra fun hne => disjoint_left.1 (ht.disjoint hne) ⟨p, rfl⟩ ⟨q, e.symm⟩
  have hsys : IsTubeSystem (Fin.append T₂ fun i => t i ∘ tubeCover) :=
    hT₂s.append hts fun a i => disjoint_left.2 fun x ha hi => by
      obtain ⟨p, rfl⟩ := ha
      obtain ⟨q, hq⟩ := hi
      refine disjoint_left.1 (hT₂C a) ⟨tubeCover p, ?_⟩
        ⟨_, htC i (mem_range_self (tubeCover q)), rfl⟩
      exact congrArg toSphereThree
        ((Link.onSolidTorus_tubeCover (hT₂.1.periodic a) p).trans hq.symm)
  have hd : ∀ i, AreDisjointLoops (fun s => t i (tubeCover (s, 0)))
      (fun s => t i (tubeCover (s, 1))) := fun i => by
    simpa [IsTubeSystem.coreLink] using hts.isOpenTubeFamily.areDisjointLoops i (c := 1) one_ne_zero
  obtain ⟨v, hv, hn⟩ := SpatialFramedLink.exists_framingNumber_eq_apply hsys.coreLink
    (Fin.append f fun i => Canon.linkingNumber (hd i))
  set G : SpatialFramedLink := ⟨hsys.coreLink, v, hv⟩
  let old : Fin L.numComponents → Fin G.numComponents := Fin.castAdd d
  let new : Fin d → Fin G.numComponents := Fin.natAdd L.numComponents
  have hcold : ∀ a, G.curve (old a) = L.curve a := fun a => funext fun s => by
    show Fin.append T₂ (fun i => t i ∘ tubeCover) (Fin.castAdd d a) (s, 0) = _
    rw [Fin.append_left]
    exact hT₂.1.core a s
  have hcnew : ∀ i, G.curve (new i) = fun s => t i (tubeCover (s, 0)) := fun i => funext fun s => by
    show Fin.append T₂ (fun i => t i ∘ tubeCover) (Fin.natAdd _ i) (s, 0) = _
    rw [Fin.append_right]
    rfl
  have hfold : ∀ a, G.framingNumber (old a) = f a := fun a =>
    (hn _).trans (Fin.append_left f _ a)
  have hfnew : ∀ i, G.framingNumber (new i) = Canon.linkingNumber (hd i) := fun i =>
    (hn _).trans (Fin.append_right f _ i)
  have hon : ∀ a i, new i ≠ old a := fun a i e => by
    have e' : L.numComponents + (i : ℕ) = (a : ℕ) := congrArg Fin.val e
    exact absurd a.isLt (by omega)
  -- the surgeries of the bracket
  have hsub : ∀ S : Finset (Fin d), ∃ (H : SpatialFramedLink)
      (e : Fin L.numComponents ⊕ ↥S ≃ Fin H.numComponents)
      (iota : Fin H.numComponents → Fin G.numComponents), Injective iota ∧
      (∀ a, G.curve (iota a) = H.curve a) ∧
      (∀ a b, H.linkingMatrix a b = G.linkingMatrix (iota a) (iota b)) ∧
      (∀ b, b ∈ range iota ↔ ∀ i, new i = b → i ∈ S) ∧
      (∀ a, iota (e (.inl a)) = old a) ∧ (∀ i : S, iota (e (.inr i)) = new i) ∧
      H.IsSurgeryPresentation (N S).orientation := fun S => by
    let CS : Finset (Fin G.numComponents) :=
      Finset.univ.filter fun b => ∀ i, new i = b → i ∈ S
    have hold : ∀ a, old a ∈ CS := fun a =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i e => absurd e (hon a i)⟩
    have hnew : ∀ i : S, new i ∈ CS := fun i => Finset.mem_filter.2
      ⟨Finset.mem_univ _, fun j e => by
        obtain rfl : j = i := Fin.natAdd_injective _ _ e
        exact i.2⟩
    let P : Fin L.numComponents ⊕ ↥S → ↥CS :=
      Sum.elim (fun a => ⟨_, hold a⟩) fun i => ⟨_, hnew i⟩
    have hP : Bijective P := by
      refine ⟨?_, fun ⟨b, hb⟩ => ?_⟩
      · rintro (a | i) (a' | j) e <;> replace e := congrArg Subtype.val e
        · exact congrArg Sum.inl (Fin.castAdd_injective _ _ e)
        · exact absurd e.symm (hon a j)
        · exact absurd e (hon a' i)
        · exact congrArg Sum.inr (Subtype.ext (Fin.natAdd_injective _ _ e))
      · induction b using Fin.addCases with
        | left a => exact ⟨.inl a, rfl⟩
        | right i => exact ⟨.inr ⟨i, (Finset.mem_filter.1 hb).2 i rfl⟩, rfl⟩
    obtain ⟨H, c, hc, hlm⟩ := exists_curve_linkingMatrix_eq G CS
    let e : Fin L.numComponents ⊕ ↥S ≃ Fin H.numComponents := (Equiv.ofBijective P hP).trans c.symm
    have he : ∀ y, (c (e y) : Fin G.numComponents) = P y := fun y =>
      congrArg Subtype.val (c.apply_symm_apply (P y))
    have hn : ∀ a, H.framingNumber a = G.framingNumber (c a) := fun a => by
      simpa [SpatialFramedLink.linkingMatrix] using hlm a a
    refine ⟨H, e, fun a => c a, Subtype.val_injective.comp c.injective, fun a => (hc a).symm, hlm,
      fun b => ?_, fun a => he _, fun i => he _, ?_⟩
    · refine (Set.ext_iff.1 (c.surjective.range_comp Subtype.val) b).trans ?_
      simp [CS]
    obtain ⟨σS, φS, hS⟩ := hN S
    refine g'.isSurgeryPresentation_union hT (τ := fun i : S => t i)
      (ht.comp_injective Subtype.val_injective) hC hCL (fun i => htC i) ?_ e (fun a => ?_)
      fun i => ?_
    · rw [funext fun i : S => hback' i]
      exact ⟨_, _, hS.comp_squeeze (ε := fun i : S => ε i) (fun i => hε i)
        (hlS.comp_injective Subtype.val_injective)⟩
    · exact ⟨by rw [hc, he, ← hcold a]; rfl, by rw [hn, he, ← hfold a]; rfl⟩
    · rw [hc, hn, he]
      exact ⟨(congrArg range (hcnew i)).trans (range_tubeCover_zero _), fun _ => hfnew i⟩
  -- linking with the presentation
  have hzero : ∀ a i, G.toLink.linkingNumber (hon a i) = 0 := fun a i => by
    have hδ : (fun s => φ (h (τ i (tubeCover (s, 0))))) =
        fun s => toSphereThree (G.curve (new i) s) := funext fun s => by
      rw [hcnew]
      have hτ0 : τ' i (tubeCover (s, 0)) = τ i (tubeCover (s, 0)) := by
        simp [τ', tubeCover, BorromeanTubes.squeeze_zero]
      show _ = toSphereThree (m (τ' i (tubeCover (s, 0))))
      rw [hτ0, hmS (τ i (tubeCover (s, 0))) (hoff i s)]
    have hw : L.HasWinding a (fun s => toSphereThree (G.curve (new i) s)) 0 := by
      convert hwind i a using 1
      rw [← hδ]
      funext s
      obtain ⟨h₁, h₂, -⟩ := hφ _ fun hm => hoff i s (.inr hm)
      exact g.exterior_injective h₁ (g.invFunOn_spec fun hm => hoff i s (.inr hm)).1
        (h₂.trans (g.invFunOn_spec fun hm => hoff i s (.inr hm)).2.symm)
    have hd' : AreDisjointLoops (L.curve a) (G.curve (new i)) :=
      hcold a ▸ G.toLink.areDisjointLoops (hon a i).symm
    rw [Link.linkingNumber, ← linkingNumber_comm, hw.eq_linkingNumber hd']
    simp only [Canon.linkingNumber, hcold]
  -- the marks among themselves
  let A : Matrix (Fin d) (Fin d) ℤ := G.linkingMatrix.submatrix new new
  have hA : ∀ {k : ℕ} (w : Fin k → Fin d), Injective w → IsUnit (A.submatrix w w).det := by
    intro k w hw
    obtain ⟨H, e, iota, -, -, hlm, -, hiold, hinew, hp⟩ := hsub (Finset.univ.image w)
    have hu := (ClosedOrientedManifold.IsPresentedBy.isUnit_det
      (M := (N (Finset.univ.image w)).toClosedOrientedManifold)
      ⟨_, hp, AreOrientedHomeomorphic.refl _⟩
      (N (Finset.univ.image w)).isIntegralHomologySphere)
    let E : Fin L.numComponents ⊕ Fin k ≃ Fin H.numComponents :=
      (Equiv.sumCongr (Equiv.refl _) (Equiv.ofBijective
        (fun a => (⟨w a, Finset.mem_image_of_mem w (Finset.mem_univ a)⟩ :
          ↥(Finset.univ.image w)))
        ⟨fun a b e' => hw (congrArg Subtype.val e'), fun ⟨b, hb⟩ => by
          obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hb
          exact ⟨a, rfl⟩⟩)).trans e
    have hblock : H.linkingMatrix.submatrix E E = fromBlocks
        (G.linkingMatrix.submatrix old old) 0 0 (A.submatrix w w) := by
      ext (a | a) (b | b) <;>
        simp only [submatrix_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
          fromBlocks_apply₂₂, hlm, E, A, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
          Sum.map_inr, Equiv.refl_apply, hiold, hinew,
          Matrix.zero_apply]
      · rw [← G.isSymm_linkingMatrix.apply, linkingMatrix_apply_of_ne G (hon a _), hzero]
      · rw [linkingMatrix_apply_of_ne G (hon b _), hzero]
      · rfl
    rw [← det_submatrix_equiv_self E, hblock, det_fromBlocks_zero₂₁] at hu
    exact isUnit_of_mul_isUnit_right hu
  have key := apply_eq_of_forall_isUnit_det (G.isSymm_linkingMatrix.submatrix new) hA
  refine ⟨G, new, N, Fin.natAdd_injective _ _, rfl, fun i => ?_, fun i j hij => ?_, fun S => ?_⟩
  · simpa [A, SpatialFramedLink.linkingMatrix] using (key i).1
  · induction j using Fin.addCases with
    | left a => exact hzero a i
    | right l =>
      rw [← linkingMatrix_apply_of_ne G hij]
      exact (key i).2 l fun e => hij (congrArg new e.symm)
  · obtain ⟨H, -, iota, hi, hcurve, hlm, hr, -, -, hp⟩ := hsub S
    exact ⟨H, iota, hi, hcurve,
      fun a => by simpa [SpatialFramedLink.linkingMatrix] using hlm a a, hr, hp⟩

end Canon

end
