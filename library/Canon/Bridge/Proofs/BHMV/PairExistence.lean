/-
Every pair of a connected closed oriented three-manifold and a framed link is presented by a
framed diagram.
-/
import Canon.Bridge.Proofs.BHMV.PairValue
import Canon.Bridge.Proofs.Skein.LinkImage
import Canon.Lemmas.Skein.AmbientIsotopyStages
import Canon.Lemmas.Skein.IsotopyExtension.Links
import Canon.Lemmas.WRT.FramedDiagramExists
import Canon.Lemmas.WRT.PairTransport
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedTubes

/-!
# Existence of the invariant of a pair

A diagram of the other part of the library that presents a framed link in a surgered manifold gives a tube
around surgery link and link at once, hence a framed diagram presenting the pair; isotopic bands
are carried onto each other by diffeomorphisms.  So every pair has a value, and the values are
exactly those of the invariant of pairs.

## Main results

* `WRT.exists_isPairValue`: every pair has a value.
* `WRT.isPairValue_ofOther_iff`: the values are those of the other part of the library.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Function Metric Canon

namespace Canon.Link

/-- A surgery gluing may be read on a link with the same curves and on equal tubes. -/
theorem IsSurgeryGluing.of_curve_eq {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : ManifoldOrientation (𝓡 3) M} {n : ℕ}
    {c c' : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}
    {h₁ : ∀ i, ContDiff ℝ ∞ (c i)} {h₂ : ∀ i, Function.Periodic (c i) 1}
    {h₃ : ∀ i t, deriv (c i) t ≠ 0}
    {h₄ : ∀ i j s t, c i s = c j t → i = j ∧ ∃ k : ℤ, t = s + k}
    {h₁' : ∀ i, ContDiff ℝ ∞ (c' i)} {h₂' : ∀ i, Function.Periodic (c' i) 1}
    {h₃' : ∀ i t, deriv (c' i) t ≠ 0}
    {h₄' : ∀ i j s t, c' i s = c' j t → i = j ∧ ∃ k : ℤ, t = s + k}
    {τ τ' : Fin n → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
    {σ : Fin n → ℝ × ℂ → M}
    (g : (⟨n, c, h₁, h₂, h₃, h₄⟩ : Link).IsSurgeryGluing o τ ψ σ) (hc : c' = c) (hτ : τ' = τ) :
    (⟨n, c', h₁', h₂', h₃', h₄'⟩ : Link).IsSurgeryGluing o τ' ψ σ := by
  subst hc hτ
  exact g

/-- The tubes of a sublink, thinned, and tubes of the other components thinned off them make one
family of tubes with the framing numbers of the given ones. -/
theorem exists_hasTubeFramings_extend {F : Link} {C : Finset (Fin F.numComponents)}
    {f : Fin F.numComponents → ℤ} {τ : Fin C.card → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    (hτ : (F.sublink C).HasTubeFramings τ fun i => f (C.orderEmbOfFin rfl i))
    {τa : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    (hτa : F.HasTubeFramings τa f) :
    ∃ (δ : Fin C.card → ℝ) (ε : Fin F.numComponents → ℝ)
      (η : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)),
      (∀ i, 0 < δ i) ∧ (∀ x, 0 < ε x) ∧ F.HasTubeFramings η f ∧
      (∀ i, η (C.orderEmbOfFin rfl i) = fun p => τ i (p.1, squeeze (δ i) p.2)) ∧
      ∀ x ∉ C, η x = fun p => τa x (p.1, squeeze (ε x) p.2) := by
  classical
  let Y : Set (EuclideanSpace ℝ (Fin 3)) := ⋃ x : {x // x ∉ C}, F.curve x.1 '' Icc 0 1
  have hY : IsClosed Y := isClosed_iUnion_of_finite fun x =>
    (isCompact_Icc.image (F.smooth x.1).continuous).isClosed
  have hthin : ∀ i, ∃ δ > 0, ∀ t z, ‖z‖ < δ → τ i (t, z) ∉ Y := fun i =>
    hτ.1.exists_thin i hY fun t h => by
      obtain ⟨x, s, -, hs⟩ := mem_iUnion.1 h
      exact x.2 ((F.eq_imp _ _ _ _ hs).1 ▸ C.orderEmbOfFin_mem rfl i)
  choose δ hδ hmiss using hthin
  let Z : Set (EuclideanSpace ℝ (Fin 3)) :=
    ⋃ i, τ i '' (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) (δ i / 2))
  have hZ : IsClosed Z := isClosed_iUnion_of_finite fun i =>
    ((isCompact_Icc.prod (isCompact_closedBall _ _)).image (hτ.1.smooth i).continuous).isClosed
  have hZmem : ∀ i t z, τ i (t, squeeze (δ i / 2) z) ∈ Z := fun i t z => by
    have hper : Function.Periodic (fun t => τ i (t, squeeze (δ i / 2) z)) 1 :=
      fun t => hτ.1.periodic i t _
    refine mem_iUnion.2 ⟨i, (Int.fract t, squeeze (δ i / 2) z),
      ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, mem_closedBall_zero_iff.2
        (norm_squeeze_lt (by linarith [hδ i]) z).le⟩, ?_⟩
    simpa [Int.self_sub_floor] using hper.sub_int_mul_eq ⌊t⌋ (x := t)
  have hcore : ∀ x ∉ C, ∀ t, F.curve x t ∉ Z := fun x hx t h => by
    obtain ⟨i, ⟨s, z⟩, ⟨-, hz⟩, hsz⟩ := mem_iUnion.1 h
    refine hmiss i s z ((mem_closedBall_zero_iff.1 hz).trans_lt (by linarith [hδ i])) ?_
    rw [hsz]
    exact mem_iUnion.2 ⟨⟨x, hx⟩, Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩,
      by simpa [Int.self_sub_floor] using (F.periodic x).sub_int_mul_eq ⌊t⌋ (x := t)⟩
  have hthin' : ∀ x, ∃ ε > 0, x ∉ C → ∀ t z, ‖z‖ < ε → τa x (t, z) ∉ Z := fun x => by
    by_cases hx : x ∈ C
    · exact ⟨1, one_pos, fun h => absurd hx h⟩
    · obtain ⟨ε, hε, h⟩ := hτa.1.exists_thin x hZ (hcore x hx)
      exact ⟨ε, hε, fun _ => h⟩
  choose ε hε hεmiss using hthin'
  have hτ' := hτ.shrink (δ := fun i => δ i / 2) fun i => by linarith [hδ i]
  have hτa' := hτa.shrink hε
  let η : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := fun x =>
    if h : x ∈ C then fun p => τ ((C.orderIsoOfFin rfl).symm ⟨x, h⟩)
      (p.1, squeeze (δ ((C.orderIsoOfFin rfl).symm ⟨x, h⟩) / 2) p.2)
    else fun p => τa x (p.1, squeeze (ε x) p.2)
  have hin : ∀ i, η (C.orderEmbOfFin rfl i) =
      fun p => τ i (p.1, squeeze (δ i / 2) p.2) := fun i => by
    have hi : (C.orderIsoOfFin rfl).symm ⟨_, C.orderEmbOfFin_mem rfl i⟩ = i :=
      (C.orderIsoOfFin rfl).symm_apply_apply i
    rw [show η _ = _ from dif_pos (C.orderEmbOfFin_mem rfl i), hi]
  have hout : ∀ x ∉ C, η x = fun p => τa x (p.1, squeeze (ε x) p.2) := fun x hx => dif_neg hx
  have hcases : ∀ x, (∃ i, C.orderEmbOfFin rfl i = x) ∨ x ∉ C := fun x => by
    by_cases hx : x ∈ C
    · exact Or.inl ⟨(C.orderIsoOfFin rfl).symm ⟨x, hx⟩,
        congrArg Subtype.val ((C.orderIsoOfFin rfl).apply_symm_apply ⟨x, hx⟩)⟩
    · exact Or.inr hx
  refine ⟨fun i => δ i / 2, ε, η, fun i => by linarith [hδ i], hε, ⟨⟨fun x => ?_, fun x => ?_,
    fun x => ?_, fun x y q q' h => ?_, fun x => ?_⟩, fun x => ?_⟩, hin, hout⟩
  · rcases hcases x with ⟨i, rfl⟩ | hx
    · rw [hin]; exact hτ'.1.smooth i
    · rw [hout x hx]; exact hτa'.1.smooth x
  · rcases hcases x with ⟨i, rfl⟩ | hx
    · rw [hin]; exact hτ'.1.periodic i
    · rw [hout x hx]; exact hτa'.1.periodic x
  · rcases hcases x with ⟨i, rfl⟩ | hx
    · rw [hin]; exact hτ'.1.deriv_bijective i
    · rw [hout x hx]; exact hτa'.1.deriv_bijective x
  · rcases hcases x with ⟨i, rfl⟩ | hx <;> rcases hcases y with ⟨j, rfl⟩ | hy
    · rw [hin, hin] at h
      obtain ⟨hij, hr⟩ := hτ'.1.eq_imp i j q q' h
      exact ⟨congrArg (fun i => C.orderEmbOfFin rfl i) hij, hr⟩
    · rw [hin, hout y hy] at h
      have h' : τ i (q.1, squeeze (δ i / 2) q.2) = τa y (q'.1, squeeze (ε y) q'.2) := h
      exact absurd (h' ▸ hZmem i _ _) (hεmiss y hy _ _ (norm_squeeze_lt (hε y) _))
    · rw [hout x hx, hin] at h
      have h' : τa x (q.1, squeeze (ε x) q.2) = τ j (q'.1, squeeze (δ j / 2) q'.2) := h
      exact absurd (h'.symm ▸ hZmem j _ _) (hεmiss x hx _ _ (norm_squeeze_lt (hε x) _))
    · rw [hout x hx, hout y hy] at h
      exact hτa'.1.eq_imp x y q q' h
  · rcases hcases x with ⟨i, rfl⟩ | hx
    · rw [hin]; exact hτ'.1.core i
    · rw [hout x hx]; exact hτa'.1.core x
  · rcases hcases x with ⟨i, rfl⟩ | hx
    · rw [hin]; exact hτ'.2 i
    · rw [hout x hx]; exact hτa'.2 x

end Canon.Link

namespace WRT

open Skein.OtherBridge in
/-- A framed link of the other part of the library in a connected surgered manifold has, up to isotopy of
bands, a framed diagram that presents it. -/
theorem exists_isPairDiagram_of_linkClass {M : Canon.ClosedOrientedManifold 3}
    [ConnectedSpace M.carrier] (L : Canon.FramedLink (𝓡 3) M.carrier) :
    ∃ (Λ : Skein.FramedLink (𝓡 3) M.carrier) (P : Diagram.PD) (o : P.Orientation)
      (f : P.Component → ℤ) (c : P.Component → Bool),
      Skein.OtherBridge.linkClass L =
        Quotient.mk (Skein.FramedLink.isotopySetoid (𝓡 3) M.carrier) Λ ∧
      IsPairDiagram P o f c M.carrier (Manifold.Orientation.ofOther M.orientation) Λ := by
  classical
  obtain ⟨D₀, S₀, F, hF, strand, e, -, -, τ, ψ, σ, hτ, hg, L', hiso, ι, hι⟩ :=
    M.exists_isLinkPresentedBy L
  let C := S₀.map e.toEmbedding
  let B : SpatialFramedLink := F.blackboard hF.immersed
  let τs : Fin C.card → ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := τ
  obtain ⟨τa, c₀, hc₀, hτa, hvec⟩ := B.exists_hasTubeFramings_along
  obtain ⟨δ, ε, η, hδ, hε, hη, hin, hout⟩ :=
    Canon.Link.exists_hasTubeFramings_extend (F := F) (C := C) (f := B.framingNumber) (τ := τs)
      hτ (τa := τa) hτa
  -- the numbering: surgery components first
  have hmem : ∀ j, e (ι j).1 ∉ C := fun j h => (ι j).2 (by simpa [C] using h)
  have hπ : Bijective (Fin.addCases (fun i : Fin C.card => C.orderEmbOfFin rfl i)
      (fun j : Fin L'.numComponents => e (ι j).1)) := by
    refine ⟨fun x y h => ?_, fun x => ?_⟩
    · induction x using Fin.addCases with
      | left i => induction y using Fin.addCases with
        | left i' => simp only [Fin.addCases_left] at h; rw [(C.orderEmbOfFin rfl).injective h]
        | right j =>
          simp only [Fin.addCases_left, Fin.addCases_right] at h
          exact absurd (h ▸ C.orderEmbOfFin_mem rfl i) (hmem j)
      | right j => induction y using Fin.addCases with
        | left i =>
          simp only [Fin.addCases_left, Fin.addCases_right] at h
          exact absurd (h.symm ▸ C.orderEmbOfFin_mem rfl i) (hmem j)
        | right j' =>
          simp only [Fin.addCases_right] at h
          rw [ι.injective (Subtype.ext (e.injective h))]
    · by_cases hx : x ∈ C
      · exact ⟨Fin.castAdd _ ((C.orderIsoOfFin rfl).symm ⟨x, hx⟩), by
          simp only [Fin.addCases_left]
          exact congrArg Subtype.val ((C.orderIsoOfFin rfl).apply_symm_apply ⟨x, hx⟩)⟩
      · have hx' : e.symm x ∉ S₀ := fun h =>
          hx (Finset.mem_map.2 ⟨_, h, e.apply_symm_apply x⟩)
        exact ⟨Fin.natAdd _ (ι.symm ⟨_, hx'⟩), by simp⟩
  let π : Fin (C.card + L'.numComponents) ≃ Fin F.numComponents := Equiv.ofBijective _ hπ
  have hπl : ∀ i, π (Fin.castAdd _ i) = C.orderEmbOfFin rfl i := fun i => by simp [π]
  have hπr : ∀ j, π (Fin.natAdd _ j) = e (ι j).1 := fun j => by simp [π]
  let S := Knot.Tube.ofPeriodOne hη.1 π
  have hsurg : S.surgeryTubes = fun i p => τs i (p.1, Canon.squeeze (δ i) p.2) :=
    funext fun i => ((Knot.Tube.toPeriodOne_ofPeriodOne hη.1 π (Fin.castAdd _ i)).trans
      (congrArg η (hπl i))).trans (hin i)
  have hgs := hg.shrink hδ
  have gN : (Knot.Tube.surgeryLink (Knot.Link.ofPeriodOne F π)).IsSurgeryGluing M.orientation
      S.surgeryTubes ψ (fun i p => σ i (p.1, Canon.squeeze (δ i) p.2)) := by
    refine Canon.Link.IsSurgeryGluing.of_curve_eq hgs ?_ hsurg
    funext i t
    show F.curve (π (Fin.castAdd _ i)) ((2 * Real.pi)⁻¹ * (2 * Real.pi * t)) = _
    rw [inv_mul_cancel_left₀ (by positivity), hπl]
  -- the bands are isotopic to the link
  have hfam := S.isBandFamily_gluedBand gN
  let LN : Canon.FramedLink (𝓡 3) M.carrier := bandLink hfam.isBandGerm
  have hnf : ∀ (j : Fin L'.numComponents) t,
      Canon.Link.normalField (L := (Knot.Link.ofPeriodOne F π).toPeriodOne) S.toPeriodOne 1
          (Fin.natAdd C.card j) t =
        (ε (e (ι j).1) * c₀) • B.framing (e (ι j).1) t := fun j t => by
    show fderiv ℝ (S.toPeriodOne (Fin.natAdd C.card j)) (t, 0) (0, 1) = _
    rw [show S.toPeriodOne (Fin.natAdd C.card j) = fun p => τa (e (ι j).1)
        (p.1, Canon.squeeze (ε (e (ι j).1)) p.2) from
      ((Knot.Tube.toPeriodOne_ofPeriodOne hη.1 π _).trans (congrArg η (hπr j))).trans
        (hout _ (hmem j))]
    refine (hτa.1.tubeVector_shrink hε _ t).trans ?_
    exact (congrArg (fun v => ε (e (ι j).1) • v) (hvec _ t)).trans (smul_smul _ _ _)
  have hcurve : ∀ (j : Fin L'.numComponents) t,
      S.toPeriodOne (Fin.natAdd C.card j) (t, 0) = F.curve (e (ι j).1) t := fun j t => by
    rw [Knot.Tube.toPeriodOne_ofPeriodOne, hπr]
    exact hη.1.core _ t
  have hrest : ∀ (j : Fin L'.numComponents) t, S.restLink.band j t =
      (⟨F.curve (e (ι j).1) t, (ε (e (ι j).1) * c₀) • B.framing (e (ι j).1) t⟩ :
        TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) := fun j t =>
    Bundle.TotalSpace.ext
      ((S.isOpenTubeFamily_toPeriodOne.core _ t).symm.trans (hcurve j t))
      (heq_of_eq (hnf j t))
  have hprojN : ∀ (j : Fin L'.numComponents) t, LN.curve j t = L'.curve j t := fun j t => by
    show (LN.band j t).proj = (L'.band j t).proj
    rw [S.band_bandLink_gluedBand gN j t, hrest, hι j t]
    rfl
  have hisoN : L.IsIsotopic LN := by
    refine hiso.trans _ _ _ (isIsotopic_of_image_interpolation
      (fun _ _ => BoundarylessManifold.isInteriorPoint) ?_
      fun (i : Fin L'.numComponents) s k t hst u hu => ?_)
    · ext x
      simp only [Canon.FramedLink.mem_image]
      exact ⟨fun ⟨j, t, h⟩ => ⟨j, t, (hprojN j t).trans h⟩,
        fun ⟨j, t, h⟩ => ⟨j, t, (hprojN j t).symm.trans h⟩⟩
    · replace hst := (hprojN i s).symm.trans hst
      obtain ⟨rfl, m, rfl⟩ := L'.isFramedLinkBand.injective i k s t hst
      have hper : L'.band i (s + m) = L'.band i s := by
        simpa using (L'.isFramedLinkBand.periodic i).int_mul m s
      have hfr' : framingVec L' i (s + m) = framingVec L' i s :=
        congrArg (fun p : TangentBundle (𝓡 3) M.carrier => (p.2 : EuclideanSpace ℝ (Fin 3))) hper
      have hbN : LN.band i s = tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree)
          (⟨F.curve (e (ι i).1) s, (ε (e (ι i).1) * c₀) • B.framing (e (ι i).1) s⟩ :
            TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :=
        (S.band_bandLink_gluedBand gN i s).trans (congrArg _ (hrest i s))
      have hfr : framingVec LN i s = (ε (e (ι i).1) * c₀) • framingVec L' i s := by
        refine (congrArg (fun p : TangentBundle (𝓡 3) M.carrier =>
          (p.2 : EuclideanSpace ℝ (Fin 3))) hbN).trans (Eq.trans ?_ (congrArg (fun p :
            TangentBundle (𝓡 3) M.carrier => (ε (e (ι i).1) * c₀) •
              (p.2 : EuclideanSpace ℝ (Fin 3))) (hι i s)).symm)
        exact map_smul (mfderiv (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (F.curve (e (ι i).1) s)) _ _
      have hpos : 0 < (1 - u) + u * (ε (e (ι i).1) * c₀) := by
        rcases hu.1.eq_or_lt with h0 | h0
        · rw [← h0]; norm_num
        · have := mul_pos h0 (mul_pos (hε (e (ι i).1)) hc₀)
          linarith [hu.2]
      have hcur : LN.curve i = L'.curve i := funext (hprojN i)
      rw [hfr', hfr, hcur, smul_smul, ← add_smul]
      have hind : LinearIndependent ℝ (M := EuclideanSpace ℝ (Fin 3))
          ![(Canon.curveVelocity (𝓡 3) (L'.curve i) s : EuclideanSpace ℝ (Fin 3)),
            framingVec L' i s] := L'.isFramedLinkBand.independent i s
      refine (LinearIndependent.pair_iff (R := ℝ) (M := EuclideanSpace ℝ (Fin 3))).2
        fun a b hab => ?_
      rw [smul_smul] at hab
      have h2 := (LinearIndependent.pair_iff (R := ℝ) (M := EuclideanSpace ℝ (Fin 3))).1
        hind _ _ hab
      exact ⟨h2.1, (mul_eq_zero.1 h2.2).resolve_right hpos.ne'⟩
  let Λ : Skein.FramedLink (𝓡 3) M.carrier := ⟨_, _, _, hfam, rfl⟩
  have hclass : linkClass L = Quotient.mk (Skein.FramedLink.isotopySetoid (𝓡 3) M.carrier) Λ := by
    rw [linkClass_eq_of_isIsotopic hisoN,
      linkClass_eq_germClass (isGermOf_bandLink hfam.isBandGerm)]
    exact germClass_eq_of_isBandFamily hfam Λ rfl
  -- the diagram
  let Lk : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (C.card + L'.numComponents) :=
    ⟨(Knot.Link.ofPeriodOne F π).toSphere, fun y => B.framingNumber (π y)⟩
  obtain ⟨P, o, f, K₁, D, comp, par, e₁, hK₁, hD, hm, he₁, hfe⟩ :=
    exists_isFramedDiagramOfSphere Lk
  refine ⟨Λ, P, o, f, fun a => decide ((e₁ a : ℕ) < C.card), hclass, C.card, L'.numComponents, Lk,
    S.toSphere, e₁, ψ, fun y => ?_, ⟨e₁.bijective, K₁, D, comp, par, hK₁, hD, hm, he₁, hfe⟩,
    fun a => ?_, ?_, ?_⟩
  · rw [Knot.Tube.sphereLinkingNumber_corePair_toSphere]
    exact (Knot.Tube.hasTubeFramings_iff hη.1 π B.framingNumber).1 hη y
  · rw [decide_eq_true_iff]
    exact ⟨fun h => ⟨⟨_, h⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.isLt⟩
  · convert hgs.isSurgeryOnTori (Equiv.refl (Fin C.card)) using 1
    funext i q
    exact congrArg Knot.stereoInv (congrFun ((congrArg η (hπl i)).trans (hin i)) _)
  · show Skein.bandSet (S.gluedBand ψ) = _
    ext x
    simp only [Skein.bandSet, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨j, t, r, hr, rfl⟩
      refine ⟨_, ⟨j, 2 * Real.pi * t, r, hr, rfl⟩, ?_⟩
      exact congrArg ψ (congrFun Knot.toSphereThree_eq_stereoInv _).symm
    · rintro ⟨_, ⟨j, t, r, hr, rfl⟩, rfl⟩
      refine ⟨j, (2 * Real.pi)⁻¹ * t, r, hr, ?_⟩
      show ψ (toSphereThree (S (Fin.natAdd _ j) (2 * Real.pi * ((2 * Real.pi)⁻¹ * t), (r : ℂ)))) = _
      rw [mul_inv_cancel_left₀ (by positivity), Knot.toSphereThree_eq_stereoInv]
      rfl

open Skein.OtherBridge in
/-- Every pair of a connected closed oriented three-manifold and a framed link has a value. -/
theorem exists_isPairValue (M : Canon.ClosedOrientedManifold 3) [ConnectedSpace M.carrier]
    (p : ℕ) (A : ℂˣ) (Λ : Skein.FramedLink (𝓡 3) M.carrier) :
    ∃ z, IsPairValue p A M.carrier (Manifold.Orientation.ofOther M.orientation) Λ z := by
  obtain ⟨L, hL⟩ := exists_linkClass_eq
    (Quotient.mk (Skein.FramedLink.isotopySetoid (𝓡 3) M.carrier) Λ)
  obtain ⟨Λ', P, o, f, c, hΛ', hdia⟩ := exists_isPairDiagram_of_linkClass L
  have hiso : Skein.FramedLink.IsotopicB Λ' Λ := Quotient.exact (hΛ'.symm.trans hL)
  obtain ⟨φ, hφ, hφ0, -, hφ1⟩ :=
    (hiso.ambientIsotopic finrank_euclideanSpace_fin).exists_diffeomorph_family
  exact ⟨_, IsPairValue.of_homeomorph (Λ' := Λ) ⟨P, o, f, c, hdia, rfl⟩ (φ 1).toHomeomorph
    (φ 1).contMDiff (Manifold.Orientation.preserves_of_diffeomorph_family _ φ hφ hφ0 1) hφ1.symm⟩

/-- The values of the invariant of a pair read from diagrams are the values of the invariant of
pairs on the framed links with curves and vectors of the same class. -/
theorem isPairValue_ofOther_iff {M : Canon.ClosedOrientedManifold 3} [ConnectedSpace M.carrier]
    {p : ℕ} {A : ℂˣ} (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    {Λ : Skein.FramedLink (𝓡 3) M.carrier} {L : Canon.FramedLink (𝓡 3) M.carrier}
    (hL : Skein.OtherBridge.linkClass L =
      Quotient.mk (Skein.FramedLink.isotopySetoid (𝓡 3) M.carrier) Λ) {z : ℂ} :
    IsPairValue p A M.carrier (Manifold.Orientation.ofOther M.orientation) Λ z ↔
      M.IsPairValue p A L z := by
  refine ⟨isPairValue_toOther hp hA hL, fun h => ?_⟩
  obtain ⟨z', hz'⟩ := exists_isPairValue M p A Λ
  obtain ⟨Φ, hΦ, -⟩ := M.exists_pairFunctional hp hA
  rwa [hΦ L z h, ← hΦ L z' (isPairValue_toOther hp hA hL hz')]

end WRT
