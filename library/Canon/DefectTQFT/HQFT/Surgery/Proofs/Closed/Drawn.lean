/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.CGP.State.Value.ExistsModel
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Closed.HighPoints
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Closed.Strands
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Present.MovedSurgery
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Presentation
import Canon.Lemmas.FurtherTheory.GraphHQFT.ExtendedFilling
import Canon.Lemmas.HQFT.UnderlyingBordism
import Canon.Lemmas.Inertia.Gram
import Canon.Lemmas.Knot.SumPrinciple.GermNormalisation
import Canon.Lemmas.Manifold3.SurgeryMapDiffeomorph
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.LoopExample

/-!
# Presentations from labelled closed braids

Surgery on a labelled closed braid is moved by an isotopy that fixes the meridian loops of the
page at the angle `0` to surgery on the drawn closed braid of the same word.  With the map made
constant high above the page it is a surgery presentation of the manifold with the empty graph,
and its value is the sum over the colourings of the labelled braid.

## Main results

* `ShortProofs.SurgeryHQFT.exists_drawnSurgery`: the moved surgery.
* `ShortProofs.SurgeryHQFT.exists_surgeryPresentation_ofCobordism`: the presentation, its
  signature and its value.
-/

open Set Function CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT
open FieldTheoryResults.SurgeryHQFT Braid Braid.ClosedBraid
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  (φ : FundamentalGroup.Concat X x ≃* G)

/-- **Surgery on a labelled closed braid is surgery on the drawn braid of its word**, with a map
that is constant high above the page and has the labelled meridians at the angle `π / 2`. -/
theorem exists_drawnSurgery [PathConnectedSpace X] {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {n : ℕ}
    {w : List (Fin (n - 1) × Bool)} {t : Fin n → G} {d : ReshetikhinTuraev.Component w → G}
    {o : Manifold.Orientation (𝓡 3) M} {g : C(M, X)} (h : IsXBraidSurgery φ w t d o g) :
    ∃ (m : ℕ) (f : Fin m → Fin n) (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
      (T : Knot.Tube L.toSphere) (surg : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
      (g₁ : C(M, X)),
      (∀ k : Fin n, ∃! c : Fin m, (strandPerm w).SameCycle (f c) k) ∧
      (∀ c s, L c s = drawnLoop w (f c) s) ∧
      (∀ c, (T.corePair c).sphereLinkingNumber 0 1 =
        ReshetikhinTuraev.linkingMatrix w (ReshetikhinTuraev.Component.mk w (f c))
          (ReshetikhinTuraev.Component.mk w (f c))) ∧
      Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 o surg ∧
      g.Homotopic g₁ ∧
      (∀ r : EuclideanSpace ℝ (Fin 3), 1 ≤ r 2 → g₁ (surg (Knot.stereoInv r)) = x) ∧
      ∀ a : Fin n, ∃ p : Path x x,
        (∀ s, p s = g₁ (surg (Knot.stereoInv
          (spacePoint n (slotLoop a (s : ℝ)) (Real.pi / 2))))) ∧
        φ (FundamentalGroup.Concat.mk p) =
          strandDegree d (t a, ReshetikhinTuraev.Component.mk w a) := by
  obtain ⟨-, m, f, L, T, surg, hL, hfr, hsurg, g', hg', hmer⟩ := h
  have hcont : ∀ a : Fin n, Continuous fun s : ℝ => slotLoop a s := fun a => by
    simp only [← DefectTQFT.SurgeryHQFT.OpenBook.slotLoopAt_quarter]
    exact (DefectTQFT.SurgeryHQFT.OpenBook.continuous_slotLoopAt a).comp
      (Continuous.prodMk_right _)
  have hfacts : ∀ (a : Fin n) (s : I), (slotLoop a (s : ℝ)).re ≤ n - 1 / 2 ∧
      ∀ k : Fin n, 1 / 4 ≤ ‖slotLoop a (s : ℝ) - k.val‖ := fun a s => by
    obtain ⟨⟨h₁, -, -⟩, hd⟩ :=
      DefectTQFT.SurgeryHQFT.OpenBook.slotLoopAt_facts a (ρ := 1 / 4) (by norm_num) le_rfl s.2
    rw [DefectTQFT.SurgeryHQFT.OpenBook.slotLoopAt_quarter] at h₁ hd
    exact ⟨h₁, hd⟩
  -- the isotopy that fixes the meridians of the first page
  let loops : Set (ℝ × ℝ) := ⋃ a : Fin n, range fun s : I => pagePos n (slotLoop a (s : ℝ))
  have hloops : IsCompact loops := isCompact_iUnion fun a => isCompact_range
    ((contDiff_pagePos n).continuous.comp ((hcont a).comp continuous_subtype_val))
  have hpos : ∀ p ∈ loops, 0 < p.1 := by
    intro p hp
    obtain ⟨a, s, rfl⟩ := mem_iUnion.1 hp
    have := (hfacts a s).1
    show 0 < (n : ℝ) - (slotLoop a (s : ℝ)).re
    linarith
  have hmiss : ∀ k : Fin n, ((n : ℝ) - k.val, (0 : ℝ)) ∉ loops := by
    intro k hk
    obtain ⟨a, s, e⟩ := mem_iUnion.1 hk
    rw [← pagePos_natCast n k.val] at e
    have := (hfacts a s).2 k
    rw [pagePos_injective n e, sub_self, norm_zero] at this
    linarith
  obtain ⟨ψ, hψ, hψL⟩ :=
    (restHomotopic_drawnPoint w hmiss).symm.exists_isotopyRel hloops hpos hL.1
  obtain ⟨_, -, hinv, -⟩ := (hψ.2.2 1).1
  obtain ⟨L', T', surg', hsurg', hL', hlk, hkeep⟩ :=
    exists_isSurgeryMap_comp hsurg (hψ.1.comp (contDiff_const.prodMk contDiff_id))
    hinv.injective (hψ.det_pos 1)
    (hloops.image (contDiff_cyl contDiff_id contDiff_const).continuous :
      IsCompact (FieldTheoryResults.Orbifold.pageSet loops))
  have hdraw : ∀ c s, L' c s = drawnLoop w (f c) s := fun c s => by
    rw [hL' c s, hL.2 c s]
    exact hψL c s
  have hfix : ∀ (a : Fin n) (s : I), surg' (Knot.stereoInv (spacePoint n (slotLoop a (s : ℝ)) 0)) =
      surg (Knot.stereoInv (spacePoint n (slotLoop a (s : ℝ)) 0)) := fun a s => by
    have hmem : spacePoint n (slotLoop a (s : ℝ)) 0 ∈ FieldTheoryResults.Orbifold.pageSet loops :=
      ⟨_, mem_iUnion.2 ⟨a, s, rfl⟩, rfl⟩
    have := hkeep _ hmem
    simp only [comp_apply, id_eq] at this
    rwa [show ψ 1 (spacePoint n (slotLoop a (s : ℝ)) 0) = _ from
      FieldTheoryResults.Orbifold.eqOn_pageSet hloops hψ 1 hmem] at this
  -- the loops of the first quarter miss the drawn braid
  have hoff : ∀ (a : Fin n) (u s : I), Knot.stereoInv
      (spacePoint n (slotLoop a (s : ℝ)) ((u : ℝ) * (Real.pi / 2))) ∈
        L'.toSphere.complement := by
    intro a u s
    rw [Knot.Link.mem_complement]
    intro c t e
    have e' := Knot.stereoInv_injective (e : Knot.stereoInv (L' c t) = _)
    rw [hdraw, drawnLoop] at e'
    set θ := (minimalPeriod (strandPerm w) (f c) : ℝ) * t
    set θ₀ := (u : ℝ) * (Real.pi / 2) with hθ₀
    obtain ⟨e₁, j, hj⟩ := cyl_eq_cyl ((isConfLoop_drawnPoint w).pos (f c) θ)
      (show 0 < (pagePos n (slotLoop a (s : ℝ))).1 from
        hpos _ (mem_iUnion.2 ⟨a, s, rfl⟩)) e'
    have hθ : θ = θ₀ + j * (2 * Real.pi) := by linarith
    have habs : |θ₀| ≤ Real.pi / 2 := by
      rw [hθ₀, abs_of_nonneg (by have := u.2.1; positivity)]
      have hpi := Real.pi_pos
      nlinarith [u.2.1, u.2.2]
    have hstand : pagePos n (drawnPoint w (f c) θ) =
        pagePos n ((((strandPerm w ^ j) (f c)).val : ℕ) : ℂ) := by
      rw [pagePos_natCast, ← pagePos_drawnPoint_of_abs_le w _ habs, hθ]
      exact Prod.ext ((isConfLoop_drawnPoint w).shift_r_int j (f c) θ₀)
        ((isConfLoop_drawnPoint w).shift_z_int j (f c) θ₀)
    rw [hstand] at e₁
    have := (hfacts a s).2 ((strandPerm w ^ j) (f c))
    rw [← pagePos_injective n e₁, sub_self, norm_zero] at this
    linarith
  -- the base point
  let b : EuclideanSpace ℝ (Fin 3) := spacePoint n (-Complex.I) 0
  have hb : 1 ≤ b 2 := by simp [b, spacePoint_apply_two]
  have hzero : ∀ a : Fin n, slotLoop a ((0 : I) : ℝ) = -Complex.I := fun a => by
    norm_num [slotLoop]
  have hone : ∀ a : Fin n, slotLoop a ((1 : I) : ℝ) = -Complex.I := fun a => by
    norm_num [slotLoop]
  obtain ⟨g₀, hg₀, hg₀b, hg₀loop⟩ : ∃ g₀ : C(M, X), g.Homotopic g₀ ∧
      g₀ (surg' (Knot.stereoInv b)) = x ∧ ∀ (a : Fin n) (s : I),
        g₀ (surg' (Knot.stereoInv (spacePoint n (slotLoop a (s : ℝ)) 0))) =
          g' (surg (Knot.stereoInv (spacePoint n (slotLoop a (s : ℝ)) 0))) := by
    rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨a⟩⟩
    · have : IsEmpty (Fin m) := ⟨fun c => isEmptyElim (f c)⟩
      obtain ⟨_, -, _, _, _, hemb, -⟩ := hsurg'
      have hU : IsOpen (Knot.stereoInv ⁻¹' (L'.toSphere.complement : Set _)) :=
        L'.toSphere.complement.isOpen.preimage Knot.isOpenEmbedding_stereoInv.continuous
      have : T2Space M := hsurg.1
      obtain ⟨g₀, hg₀, hx⟩ := DefectTQFT.SurgeryHQFT.exists_homotopic_apply_eq hU
        (hemb.comp (Knot.isOpenEmbedding_stereoInv.restrictPreimage
          (L'.toSphere.complement : Set _)))
        ⟨b, show Knot.stereoInv b ∈ L'.toSphere.complement by
          rw [Knot.Link.mem_complement]; exact fun c => isEmptyElim c⟩
        g (PathConnectedSpace.somePath _ x)
      exact ⟨g₀, hg₀, hx, fun a => isEmptyElim a⟩
    · refine ⟨g', hg', ?_, fun a s => congrArg g' (hfix a s)⟩
      obtain ⟨p, hp, -⟩ := hmer a
      have := (hp 0).symm.trans p.source
      show g' (surg' (Knot.stereoInv (spacePoint n (-Complex.I) 0))) = x
      rw [← hzero a, hfix a 0]
      exact this
  obtain ⟨F, hF0, hFb, hFhigh⟩ := exists_homotopy_high hdraw hsurg' g₀ hb hg₀b
  let g₁ : C(M, X) := ⟨fun y => F (y, 1), by fun_prop⟩
  refine ⟨m, f, L', T', surg', g₁, hL.1, hdraw, fun c => (hlk c).trans (hfr c), hsurg',
    hg₀.trans ⟨⟨⟨fun z => F (z.2, z.1), by fun_prop⟩, hF0, fun _ => rfl⟩⟩, hFhigh, fun a => ?_⟩
  obtain ⟨p, hp, hclass⟩ := hmer a
  obtain ⟨_, -, _, _, _, hemb, -⟩ := hsurg'
  have hline : ∀ u : I, Continuous fun z : I × I =>
      surg' (Knot.stereoInv (spacePoint n (slotLoop a (z.2 : ℝ))
        ((z.1 : ℝ) * (u : ℝ) * (Real.pi / 2)))) := fun u => by
    refine hemb.continuous.comp (g := fun y : L'.toSphere.complement => surg' y)
      (f := fun z : I × I => (⟨_, hoff a ⟨(z.1 : ℝ) * u, unitInterval.mul_mem z.1.2 u.2⟩ z.2⟩ :
        L'.toSphere.complement)) (Continuous.subtype_mk ?_ _)
    refine Knot.isOpenEmbedding_stereoInv.continuous.comp ?_
    exact (contDiff_cyl contDiff_fst contDiff_snd).continuous.comp
      (((contDiff_pagePos n).continuous.comp ((hcont a).comp
        (continuous_subtype_val.comp continuous_snd))).prodMk (by fun_prop))
  have hbase : ∀ u : I, g₁ (surg' (Knot.stereoInv (spacePoint n (-Complex.I)
      ((u : ℝ) * (Real.pi / 2))))) = x := fun u => hFhigh _ (by simp [spacePoint_apply_two])
  let mid : Path x x :=
    { toFun := fun s => g₁ (surg' (Knot.stereoInv (spacePoint n (slotLoop a (s : ℝ)) 0)))
      continuous_toFun := by
        have := (g₁.continuous.comp (hline 0)).comp (Continuous.prodMk_right (0 : I))
        simpa [Function.comp_def] using this
      source' := by rw [hzero a]; simpa using hbase 0
      target' := by rw [hone a]; simpa using hbase 0 }
  let fin : Path x x :=
    { toFun := fun s =>
        g₁ (surg' (Knot.stereoInv (spacePoint n (slotLoop a (s : ℝ)) (Real.pi / 2))))
      continuous_toFun := by
        have := (g₁.continuous.comp (hline 1)).comp (Continuous.prodMk_right (1 : I))
        simpa [Function.comp_def] using this
      source' := by rw [hzero a]; simpa using hbase 1
      target' := by rw [hone a]; simpa using hbase 1 }
  refine ⟨fin, fun _ => rfl, ?_⟩
  rw [← hclass]
  have squash : p.Homotopic mid := ⟨
    { toFun := fun z => F (surg' (Knot.stereoInv (spacePoint n (slotLoop a (z.2 : ℝ)) 0)), z.1)
      continuous_toFun := by
        have hc : Continuous fun z : I × I =>
            surg' (Knot.stereoInv (spacePoint n (slotLoop a (z.2 : ℝ)) 0)) := by
          simpa using hline 0
        exact F.continuous.comp (hc.prodMk continuous_fst)
      map_zero_left := fun s => by
        show F (_, 0) = p s
        rw [hF0, hg₀loop, hp s]
        rfl
      map_one_left := fun s => rfl
      prop' := fun u s hs => by
        show F (_, u) = p s
        rcases hs with rfl | rfl
        · rw [hzero a, p.source]
          exact hFb u
        · rw [hone a, p.target]
          exact hFb u }⟩
  have turn : mid.Homotopic fin := ⟨
    { toFun := fun z => g₁ (surg' (Knot.stereoInv
        (spacePoint n (slotLoop a (z.2 : ℝ)) ((z.1 : ℝ) * (Real.pi / 2)))))
      continuous_toFun := by
        have hc : Continuous fun z : I × I => surg' (Knot.stereoInv
            (spacePoint n (slotLoop a (z.2 : ℝ)) ((z.1 : ℝ) * (Real.pi / 2)))) := by
          simpa using hline 1
        exact g₁.continuous.comp hc
      map_zero_left := fun s => by
        show _ = g₁ _
        simp
      map_one_left := fun s => by
        show _ = g₁ _
        simp
      prop' := fun u s hs => by
        show g₁ _ = mid s
        rcases hs with rfl | rfl
        · rw [mid.source, hzero a]
          exact hbase u
        · rw [mid.target, hone a]
          exact hbase u }⟩
  exact (congrArg (fun q => φ (MulOpposite.op (FundamentalGroup.fromPath q)))
    (Quotient.sound (squash.trans turn))).symm

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] {S : BraidedGCrossed k G C}

/-- **A labelled closed braid gives a presentation with the empty graph**, with the signature of
the linking matrix of its word and the sum over the colourings of the labelled braid as value. -/
theorem exists_surgeryPresentation_ofCobordism [PathConnectedSpace X] (W : XCobordism.{0} X x 2)
    (h₀ : IsEmpty W.base₀.M) (h₁ : IsEmpty W.base₁.M) (hc : ConnectedSpace W.W) {n : ℕ}
    {w : List (Fin (n - 1) × Bool)} {t : Fin n → G} {d : ReshetikhinTuraev.Component w → G}
    (h : IsXBraidSurgery φ w t d W.orientation.toOrientation W.charMap) :
    ∃ Q : SurgeryPresentation (ofCobordism S φ W h₀),
      ((Matrix.of fun a b => ReshetikhinTuraev.linkingMatrix Q.word
          (ReshetikhinTuraev.Component.mk Q.word (Q.componentSlot a))
          (ReshetikhinTuraev.Component.mk Q.word (Q.componentSlot b))).map
        (Int.cast : ℤ → ℝ)).signature = ReshetikhinTuraev.braidClosureValue.signature w ∧
      ∀ (D : k) (N : G → ℕ) (R : ∀ a, Fin (N a) → C) (hR : ∀ a i, S.grading.component a (R a i)),
        Q.value D N R hR = D ^ (-(Fintype.card (ReshetikhinTuraev.Component w) : ℤ) - 1) *
          ∑ l : ∀ c, Fin (N (d c)), (∏ c, PivotalCategoryB.scalarDim k (R (d c) (l c))) *
            colouredBraidTrace S w t d (fun c => R (d c) (l c)) (fun c => hR (d c) (l c)) h.1 := by
  -- a model of the manifold without boundary
  let V := DefectTQFT.SurgeryHQFT.cobordismBordism W
  have : IsEmpty (toClosedSurface W.xBase₀).carrier := h₀
  have : IsEmpty (toClosedSurface W.xBase₁).carrier := h₁
  have : ConnectedSpace V.carrier := hc
  obtain ⟨N, -, j₀, hj₀⟩ := V.exists_partModel ⊤ (by simp) (by simpa using isConnected_univ)
  let top : V.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ (⊤ : TopologicalSpace.Opens V.carrier) :=
    { toFun := fun y => ⟨y, trivial⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      contMDiff_toFun := Manifold.contMDiff_opens_iff.2 contMDiff_id
      contMDiff_invFun := contMDiff_subtype_val }
  have htop' : (V.orientation.restrictOpens ⊤).Preserves V.orientation top.symm :=
    V.orientation.restrictOpens_preserves ⊤
  let toModel : C(W.W, N.carrier) :=
    ⟨fun y => j₀ (top y), j₀.continuous.comp top.continuous⟩
  let ofModel : C(N.carrier, W.W) :=
    ⟨fun y => top.symm (j₀.symm y), top.symm.continuous.comp j₀.symm.continuous⟩
  have hback : ∀ y, ofModel (toModel y) = y := fun y =>
    (congrArg top.symm (j₀.symm_apply_apply _)).trans (top.symm_apply_apply y)
  have hN : IsXBraidSurgery φ w t d N.orientation (W.charMap.comp ofModel) := by
    obtain ⟨hr, m, f, L, T, surg, hL, hfr, hsurg, g', hg', hmer⟩ := h
    refine ⟨hr, m, f, L, T, fun y => j₀ (top (surg y)), hL, hfr,
      (hsurg.comp_diffeomorph top htop'.diffeomorph_symm).comp_diffeomorph j₀ hj₀,
      g'.comp ofModel, hg'.comp (ContinuousMap.Homotopic.refl ofModel), fun a => ?_⟩
    obtain ⟨p, hp, hcl⟩ := hmer a
    exact ⟨p, fun s => (hp s).trans (congrArg g' (hback _).symm), hcl⟩
  obtain ⟨m, f, L, T, surgN, gN, hf, hL, hfr, hsurgN, hhomN, hhighN, hmerN⟩ :=
    exists_drawnSurgery φ hN
  let surg : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → W.W :=
    fun y => top.symm (j₀.symm (surgN y))
  have hmodel : ∀ y, toModel (surg y) = surgN y := fun y =>
    (congrArg j₀ (top.apply_symm_apply _)).trans (j₀.apply_symm_apply _)
  let g₁ : C(W.W, X) := gN.comp toModel
  have hsurg : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1
      W.orientation.toOrientation surg :=
    (hsurgN.comp_diffeomorph j₀.symm hj₀.diffeomorph_symm).comp_diffeomorph top.symm htop'
  obtain ⟨hhom⟩ : W.charMap.Homotopic g₁ := by
    have := hhomN.comp (ContinuousMap.Homotopic.refl toModel)
    rwa [show (W.charMap.comp ofModel).comp toModel = W.charMap from
      ContinuousMap.ext fun y => congrArg W.charMap (hback y)] at this
  have hhigh : ∀ r : EuclideanSpace ℝ (Fin 3), 1 ≤ r 2 → g₁ (surg (Knot.stereoInv r)) = x :=
    fun r hr => (congrArg gN (hmodel _)).trans (hhighN r hr)
  have hmer : ∀ a : Fin n, ∃ p : Path x x,
      (∀ s, p s = g₁ (surg (Knot.stereoInv
        (spacePoint n (slotLoop a (s : ℝ)) (Real.pi / 2))))) ∧
      φ (FundamentalGroup.Concat.mk p) =
        strandDegree d (t a, ReshetikhinTuraev.Component.mk w a) := fun a => by
    obtain ⟨p, hp, hcl⟩ := hmerN a
    exact ⟨p, fun s => (hp s).trans (congrArg gN (hmodel _)).symm, hcl⟩
  let P := ofCobordism S φ W h₀
  have : IsEmpty (Fin P.graph.coupons) := ⟨fun c => c.elim0⟩
  have : IsEmpty P.graph.Arc := ⟨fun a => a.1.elim0⟩
  let e : Fin m ≃ ReshetikhinTuraev.Component w :=
    Equiv.ofBijective (fun c => ReshetikhinTuraev.Component.mk w (f c))
      ⟨fun c c' hcc => (hf (f c')).unique (Quotient.exact hcc) (Equiv.Perm.SameCycle.refl _ _),
        fun q => Quotient.inductionOn q fun a => by
          obtain ⟨c, hc, -⟩ := hf a
          exact ⟨c, Quotient.sound hc⟩⟩
  let lab : ReshetikhinTuraev.Component w → P.graph.Arc ⊕ Fin m := fun c => Sum.inr (e.symm c)
  let row : List (G × (P.graph.Arc ⊕ Fin m)) := (slotRow w t).map (Prod.map id lab)
  let segs : List (Fin P.graph.coupons ⊕ (G × (P.graph.Arc ⊕ Fin m))) := row.map Sum.inr
  let sh : Fin P.graph.coupons → G := fun c => c.elim0
  have hdeg : (fun c => Sum.elim P.colouring.degree (fun b => d (e b)) (lab c)) = d :=
    funext fun c => congrArg d (e.apply_symm_apply c)
  have htop : layerTop P.drawnInputs sh segs = row := layerTop_passing _ _ row
  have hlen : row.length = n := by simp [row, slotRow]
  have hrow : wordRow (Sum.elim P.colouring.degree fun b => d (e b)) w
      (layerBottom P.drawnOutputs sh segs) = layerTop P.drawnInputs sh segs := by
    rw [htop, layerBottom_passing P.drawnOutputs sh row, wordRow_rename lab, hdeg, h.1]
  have hget : ∀ i : Fin n, row[(i : ℕ)]? =
      some (t i, lab (ReshetikhinTuraev.Component.mk w i)) := fun i => by
    simp [row, slotRow]
  let Q : SurgeryPresentation P :=
    { slots := n
      components := m
      word := w
      segments := segs
      segments_perm := by
        rw [show segs.filterMap Sum.getLeft? = [] by simp [segs, List.filterMap_map]]
        exact List.Perm.of_eq (List.finRange_eq_nil_iff.2 rfl).symm
      shift := sh
      linkDegree := fun b => d (e b)
      length_eq := by rw [htop, hlen]
      row_eq := hrow
      slot := isEmptyElim
      slot_eq := isEmptyElim
      turns := isEmptyElim
      turns_pos := isEmptyElim
      turns_end := isEmptyElim
      turns_between := isEmptyElim
      componentSlot := f
      componentSlot_label := fun c => ⟨t (f c), by
        rw [htop, hget]
        exact congrArg some (Prod.ext rfl (congrArg Sum.inr (e.symm_apply_apply c)))⟩
      componentSlot_unique := fun c c' hcc => (hf (f c')).unique hcc
        (Equiv.Perm.SameCycle.refl _ _)
      cover := fun i => Or.inr (hf i).exists
      link := L
      link_eq := hL
      tube := T
      framing_eq := hfr
      surgery := surg
      isSurgeryMap := hsurg
      coupon_eq := isEmptyElim
      arc_eq := isEmptyElim
      viewed := g₁.comp ⟨Subtype.val, continuous_subtype_val⟩
      homotopy := hhom.compContinuousMap ⟨Subtype.val, continuous_subtype_val⟩
      viewed_high := fun p hp _ => hhigh p hp
      meridian := fun i => by
        obtain ⟨p, hp, hc⟩ := hmer i
        refine ⟨p, _, by rw [htop, hget], fun s => ⟨fun hs => ?_, hp s⟩, ?_⟩
        · rcases hs with hs | hs <;> obtain ⟨c, -⟩ := mem_iUnion.1 hs <;>
            exact isEmptyElim c
        · rw [hc]
          simp only [strandDegree]
          rw [show Sum.elim P.colouring.degree (fun b => d (e b))
            (lab (ReshetikhinTuraev.Component.mk w i)) = d (ReshetikhinTuraev.Component.mk w i)
            from congrFun hdeg _]
      shift_eq := isEmptyElim }
  refine ⟨Q, ?_, fun D N R hR => ?_⟩
  · unfold ReshetikhinTuraev.braidClosureValue.signature
    exact Matrix.signature_submatrix_equiv e
      ((ReshetikhinTuraev.linkingMatrix w).map (Int.cast : ℤ → ℝ))
  · have hcard : Fintype.card (ReshetikhinTuraev.Component w) = m := by
      rw [← Fintype.card_congr e, Fintype.card_fin]
    rw [hcard]
    refine congrArg (D ^ (-(m : ℤ) - 1) * ·)
      (Fintype.sum_equiv (Equiv.piCongrLeft (fun c => Fin (N (d c))) e) _ _ fun l => ?_)
    have happ : ∀ b, Equiv.piCongrLeft (fun c => Fin (N (d c))) e l (e b) = l b :=
      fun b => Equiv.piCongrLeft_apply_apply (fun c => Fin (N (d c))) e l b
    refine congrArg₂ (· * ·) (Fintype.prod_equiv e _ _ fun b => ?_) ?_
    · show _ = PivotalCategoryB.scalarDim k
        (R (d (e b)) (Equiv.piCongrLeft (fun c => Fin (N (d c))) e l (e b)))
      rw [happ]
    · have congr_trace : ∀ {d₁ d₂ : ReshetikhinTuraev.Component w → G}
          {V₁ V₂ : ReshetikhinTuraev.Component w → C} (_ : d₁ = d₂) (_ : V₁ = V₂) h₁ h₂ e₁ e₂,
          colouredBraidTrace S w t d₁ V₁ h₁ e₁ = colouredBraidTrace S w t d₂ V₂ h₂ e₂ := by
        rintro d₁ _ V₁ _ rfl rfl h₁ h₂ e₁ e₂
        rfl
      refine (couponBraidTrace_passingStrands S
        (d := Sum.elim P.colouring.degree fun b => d (e b))
        (V := Q.drawnColour N R l) (e := lab) (t := t) (w := w) _ _ _ _ _ _ rfl
        (hdeg.symm ▸ h.1) hrow).trans (congr_trace hdeg (funext fun c => ?_) _ _ _ _)
      obtain ⟨b, rfl⟩ := e.surjective c
      have key : ∀ b', b' = b → R (d (e b')) (l b') =
          R (d (e b)) (Equiv.piCongrLeft (fun c => Fin (N (d c))) e l (e b)) := by
        rintro b' rfl
        rw [happ]
      exact key _ (e.symm_apply_apply b)

end ShortProofs.SurgeryHQFT

end
