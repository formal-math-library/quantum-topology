import Canon.Bridge.Proofs.Knot.MorseWord.Maxima
import Canon.Bridge.Proofs.Kontsevich.Modified
import Canon.Kontsevich.LoopExpansion.Proofs.NullType.KeptValue
import Canon.Kontsevich.LoopExpansion.Proofs.NullType.MarkedDegreeOne
import Canon.Kontsevich.LoopExpansion.Proofs.NullType.SphereValue
import Canon.Kontsevich.LoopExpansion.Proofs.NullType.WindowAlternating
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.WindowLevels
import Canon.Lemmas.StrandChord.EvenAssociatorComplex
import Canon.Other.Proofs.Lemmas.Knot.FramingHomotopy
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedDiagram

/-!
# The marked values of the states of the windows

The marked value of a framed link of the sphere that is isotopic to a Morse link of space with the
same framings is read on the modified integral of the latter, keeping the corresponding component.
So the alternating sums of the marked values of links that differ in windows are deep in the Euler
filtration.

## Main results

* `SkeinStructure.NullType.relativeValue_embedSites_of_apply`: renumbering moves the kept site.
* `SkeinStructure.NullType.isSphereValue_keptMap`: the value from the modified integral.
* `SkeinStructure.NullType.sum_isSphereValue_mem_eulerFiltration`: the alternating sums.
* `SkeinStructure.NullType.sum_isSphereValue_circleLink3_mem_eulerFiltration`: the same for the
  links of drawn tangles, the windows outside the subset switched.
* `SkeinStructure.NullType.sum_isSphereValue_windowTangles_mem_eulerFiltration`: the same for
  tangles that read windows in all states.
-/

noncomputable section

open scoped Manifold ContDiff
open Metric
open Jacobi Jacobi.TangleSpace Canon.FiniteType Canon.FiniteType.LeggedGraph
open SkeinStructure.LoopExpansion (circleClass eulerFiltration)

namespace SkeinStructure.NullType

/-- The link of the sphere read off a link of period one is the given one, renumbered. -/
theorem toSphere_ofPeriodOne_toPeriodOne {m n : ℕ}
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
    (v : Fin m → ℝ → EuclideanSpace ℝ (Fin 3))
    (hv : ∀ i, Canon.IsFraming (K.toPeriodOne.curve i) (v i)) (a : Fin n ≃ Fin m) :
    (Knot.IntFramedLink.ofPeriodOne (⟨K.toPeriodOne, v, hv⟩ : Canon.SpatialFramedLink)
        a).toSphere.toLink = K.toSphere.sublink a.toEmbedding := by
  have h : Knot.Link.ofPeriodOne K.toPeriodOne a = K.sublink a.toEmbedding := by
    refine Knot.Link.ext fun c t => ?_
    show K (a c) (2 * Real.pi * ((2 * Real.pi)⁻¹ * t)) = K (a c) t
    rw [← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]
  exact (congrArg Knot.Link.toSphere h).trans (Knot.Link.toSphere_sublink K a.toEmbedding)

section Renumber

variable {R : Type} [CommRing R] [Algebra ℚ R] {m : ℕ} {c : SiteKind}

/-- Renumbering the sites moves the kept one. -/
theorem relativeValue_embedSites_of_apply {x y : Fin (m + 1)} (π : Equiv.Perm (Fin (m + 1)))
    (hπ : π x = y) (δ : R) (n : ℕ) (D : TangleDiagram (Fin (m + 1))) :
    relativeValue R (fun _ : Fin (m + 1) => c) y (D.embedSites (isPartialInv_perm π)) δ n =
      relativeValue R (fun _ : Fin (m + 1) => c) x D δ n := by
  have hy : π.symm y = x := π.symm_apply_eq.2 hπ.symm
  have hne : ∀ i, π.symm (y.succAbove i) ≠ x := fun i h =>
    Fin.succAbove_ne y i (((Equiv.symm_apply_eq π).1 h).trans hπ)
  choose σ₀ hσ₀ using fun i => Fin.exists_succAbove_eq (hne i)
  let σ : Fin m ≃ Fin m := Equiv.ofBijective σ₀ (Finite.injective_iff_bijective.1 fun i j h =>
    Fin.succAbove_right_injective (π.symm.injective (by rw [← hσ₀ i, ← hσ₀ j, h])))
  have hσ : ∀ i, x.succAbove (σ i) = π.symm (y.succAbove i) := hσ₀
  let a : Fin m → ℕ := fun i => D.numLegs (x.succAbove (σ i))
  let w : (Σ i, Fin (a i)) ≃ {l : D.L // l ∉ D.legs x} :=
    (Equiv.sigmaCongrLeft (β := fun i => Fin (D.numLegs (x.succAbove i))) σ).trans
      (removedPlaces x D)
  refine (relativeValue_eq_glueKeep y (D.embedSites (isPartialInv_perm π)) δ (splitKept x D) w
    (keptPlacing x D) (fun i => ?_) ?_).symm.trans ?_
  · show _ ~r D.legs (π.symm (y.succAbove i))
    rw [← hσ]
    exact (show (List.ofFn fun l => (D.legs (x.succAbove (σ i))).get l) =
      D.legs (x.succAbove (σ i)) from List.ofFn_get _) ▸ List.IsRotated.refl _
  · refine SiteKind.SameLegs.of_eq _ ?_
    show _ = D.legs (π.symm y)
    rw [hy]
    exact List.attach_map_subtype_val _
  · rw [relativeValue]
    refine congrArg (fun v => glueKeep _ δ v _ _) ?_
    rw [removedForests, Canon.FiniteType.LMO.circleForests, Canon.FiniteType.LMO.circleForests,
      familyCls_equiv σ (fun i => Fin (D.numLegs (x.succAbove i))), mapLegsCls_trans]

end Renumber

variable {k : ℕ}

/-- The kept map on renumbered circles keeps the circle that comes to the place `1`. -/
theorem keptMap_circleClass_mapCircles (π : Equiv.Perm (Fin (k + 2))) {x : Fin (k + 1 + 1)}
    (hπ : π x = 1) (n ε d : ℕ) (z : FramedChordSpace ℂ (Skeleton.circles (k + 2)) d) :
    keptMap k n ε (circleClass ℂ _ (ChordDiagram.Space.ofFramed (k + 2) d ℂ
        (FramedChordSpace.mapCircles π z))) =
      degreeComponent ℂ (fun _ : Unit => SiteKind.circle) ε
        (relativeIota ℂ (fun _ : Fin (k + 1 + 1) => SiteKind.circle) x (-(2 * n : ℂ)) n
          (fun _ => Or.inr rfl) (circleClass ℂ _ (ChordDiagram.Space.ofFramed (k + 2) d ℂ z))) := by
  induction z using FramedChordSpace.induction_on with
  | diagram D =>
    obtain ⟨u, rfl⟩ := Canon.FiniteType.ChordDiagram.mk_surjective D
    rw [circleClass_mapCircles, circleClass_ofFramed_mk, keptMap, LinearMap.comp_apply]
    refine congrArg _ ?_
    rw [relativeIota_of, relativeIota_of, relativeValue_embedSites_of_apply π hπ]
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul r a ha => simp only [map_smul, ha]

/-- **The marked value from the modified integral.**  A framed link of the sphere isotopic to a
Morse link of space renumbered by `e`, with its framings, has at `i` the kept values of the
modified integral of that link at the component `e i`. -/
theorem isSphereValue_keptMap
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + 2)}
    {G : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (k + 2)} (hG : G.toLink.IsMorse)
    (e : Equiv.Perm (Fin (k + 2))) (hiso : L.toLink.IsotopicB (G.toLink.toSphere.reindex e))
    (hf : ∀ c, L.framing c = G.framing (e c)) (n ε : ℕ) (i : Fin (k + 2)) :
    IsSphereValue (seriesValue (keptMap k n ε)) L i fun d =>
      degreeComponent ℂ (fun _ : Unit => SiteKind.circle) ε
        (relativeIota ℂ (fun _ : Fin (k + 1 + 1) => SiteKind.circle) (e i) (-(2 * n : ℂ)) n
          (fun _ => Or.inr rfl)
          (circleClass ℂ (k + 2) (LMO.modifiedIntegral G d : ChordDiagram.Space ℂ (k + 2)))) := by
  obtain ⟨v, hv, hn⟩ := Canon.SpatialFramedLink.exists_framingNumber_eq_apply
    G.toLink.toPeriodOne G.framing
  obtain ⟨J, hJ, hJG⟩ := Kontsevich.exists_isModifiedKontsevichIntegral G hG v hv hn
  refine ⟨⟨G.toLink.toPeriodOne, v, hv⟩, e, ?_, fun c => (hf c).trans (hn (e c)).symm,
    ⟨G.toLink.toPeriodOne, v, hv⟩, Equiv.refl _, J, Equiv.swap 1 (e i),
    Canon.SpatialFramedLink.isIsotopicVia_refl _, hJ, Equiv.swap_apply_left 1 (e i),
    funext fun d => ?_⟩
  · exact hiso.trans (Knot.Link.IsotopicB.of_eq
      (toSphere_ofPeriodOne_toPeriodOne G.toLink v hv e).symm)
  · refine Eq.trans ?_ (keptMap_circleClass_mapCircles _
      (show (Equiv.swap 1 (e i)).symm (e i) = 1 by rw [Equiv.symm_swap, Equiv.swap_apply_right])
      n ε d (J d)).symm
    refine congrArg (fun z => degreeComponent ℂ (fun _ : Unit => SiteKind.circle) ε
      (relativeIota ℂ (fun _ : Fin (k + 1 + 1) => SiteKind.circle) (e i) (-(2 * n : ℂ)) n
        (fun _ => Or.inr rfl) (circleClass ℂ (k + 2) z))) ?_
    exact congrArg (fun Z : ChordDiagram.Space.Completed ℂ (k + 2) =>
      (Z d : ChordDiagram.Space ℂ (k + 2))) hJG.symm

open StrandChord Kontsevich in
open GradedCompletion (component) in
/-- **Alternating sums of marked values.**  Links of the sphere with the component `0` of framing
zero and linking number zero with the others are isotopic to the Morse links `G` of the states,
renumbered by one permutation, whose diagrams have on edges one factor for each window away from
that component.  The alternating sums of their marked values over the states of the windows in
`U` have vertices in excess of legs by at least the number of these windows. -/
theorem sum_isSphereValue_mem_eulerFiltration {m : ℕ}
    {G : (Fin m → Bool) → Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (k + 2)}
    (hG : ∀ b, (G b).IsMorse) {D : (Fin m → Bool) → ParenthesizedDiagram (k + 2)}
    {sw : Fin (k + 2) → ℤ} (hD : ∀ b, (D b).Presents ⟨G b, sw⟩) {nm : Fin (k + 2) → ℕ}
    (hnm : ∀ b c, (D b).numMaxima c = nm c)
    {ι : Type} [Fintype ι] [DecidableEq ι] {u : ι → Bool} {comp : ι → Fin (k + 2)}
    {o : Fin (k + 2) → List ι} (ho : ∀ e i, e ∈ o i ↔ comp e = i) (hnd : ∀ i, (o i).Nodup)
    {s : Fin (k + 2) → ι} (hs : ∀ c, comp (s c) = c) (hu : ∀ c, u (s c) = false)
    {Φ : CompletedChordAlgebra ℂ (Fin 3)} (hΦ : IsAssociator ℂ Φ)
    (h1 : component (ChordAlgebra.degreePart ℂ (Fin 3)) 1 Φ = 0)
    (hc : CompletedChordAlgebra.IsComulSquare ℂ Φ)
    (E : Fin m → Set ι) (hE : ∀ i j, ∀ e ∈ E i, ∀ f ∈ E j, comp e = comp f → i = j ∧ e = f)
    (e : Equiv.Perm (Fin (k + 2))) (hx : ∀ i, ∀ t ∈ E i, comp t ≠ e 0)
    {A B : CompletedChordAlgebra ℂ ι}
    (hA0 : component (ChordAlgebra.degreePart ℂ ι) 0 A = 1)
    (hB0 : component (ChordAlgebra.degreePart ℂ ι) 0 B = 1)
    (hA : CompletedChordAlgebra.IsComulSquare ℂ A) (hB : CompletedChordAlgebra.IsComulSquare ℂ B)
    {W : Fin m → Bool → CompletedChordAlgebra ℂ ι}
    (hW0 : ∀ i b, component (ChordAlgebra.degreePart ℂ ι) 0 (W i b) = 1)
    (hW : ∀ i b, CompletedChordAlgebra.IsComulSquare ℂ (W i b))
    (hW1 : ∀ i, component (ChordAlgebra.degreePart ℂ ι) 1 (W i true) =
      component (ChordAlgebra.degreePart ℂ ι) 1 (W i false))
    (hWE : ∀ i b, CompletedChordAlgebra.SupportedOn ℂ (E i) (W i b))
    (hval : ∀ b d, ((D b).combinatorialIntegral Φ d : ChordDiagram.Space ℂ (k + 2)) =
      ChordAlgebra.closures ℂ comp o (component (ChordAlgebra.degreePart ℂ ι) d
        (CompletedChordAlgebra.glue ℂ (fun t => (t, 0)) u
          (A * (List.ofFn fun i => W i (b i)).prod * B))))
    {L : Finset (Fin m) →
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + 2)}
    {w : Fin (k + 2) → ℤ} (hfr : ∀ J c, (L J).framing c = w c) (hw : w 0 = 0)
    (hl : ∀ c, c ≠ 0 → (L ∅).toLink.sphereLinkingNumber 0 c = 0)
    (hiso : ∀ J, (L J).toLink.IsotopicB ((G fun i => decide (i ∈ J)).toSphere.reindex e))
    {n ε : ℕ} {v : Finset (Fin m) → ℕ → TangleSpace ℂ (fun _ : Unit => SiteKind.circle)}
    (hv : ∀ J, IsSphereValue (seriesValue (keptMap k n ε)) (L J) 0 (v J))
    (U : Finset (Fin m)) (d : ℕ) :
    ∑ J ∈ U.powerset, (-1 : ℂ) ^ J.card • v J d ∈
      eulerFiltration ℂ (fun _ : Unit => SiteKind.circle) U.card := by
  have hveq : ∀ J, v J d = degreeComponent ℂ (fun _ : Unit => SiteKind.circle) ε
      (relativeIota ℂ (fun _ : Fin (k + 1 + 1) => SiteKind.circle) (e 0) (-(2 * n : ℂ)) n
        (fun _ => Or.inr rfl) (circleClass ℂ (k + 2)
          (LMO.modifiedIntegral ⟨G fun i => decide (i ∈ J), fun c => w (e.symm c)⟩ d :
            ChordDiagram.Space ℂ (k + 2)))) := fun J =>
    congrFun ((hv J).unique (isSymmetricBeside_keptMap k n ε)
      (isSphereValue_keptMap (G := ⟨G fun i => decide (i ∈ J), fun c => w (e.symm c)⟩) (hG _) e
        (hiso J) (fun c => (hfr J c).trans (congrArg w (e.symm_apply_apply c)).symm) n ε 0)) d
  have hlk : ∀ c, c ≠ e 0 →
      (G fun i => decide (i ∈ (∅ : Finset (Fin m)))).linkingNumber (e 0) c = 0 := fun c hc => by
    have h := hl (e.symm c) fun h => hc (by rw [← h, e.apply_symm_apply])
    rwa [(hiso ∅).sphereLinkingNumber_eq, Knot.Link.sphereLinkingNumber_reindex,
      e.apply_symm_apply, Knot.Link.sphereLinkingNumber_toSphere] at h
  simp only [hveq, ← map_smul, ← map_sum]
  exact degreeComponent_mem_eulerFiltration (by
    simp only [map_sum, map_smul]
    exact sum_relativeIota_modifiedIntegral_mem_eulerFiltration hG hD hnm ho hnd hs hu hΦ h1 hc E
      hE hx hA0 hB0 hA hB hW0 hW hW1 hWE hval (fun c => w (e.symm c)) _
      (chordCount_modifiedIntegral_one_eq_zero
        (L := ⟨G fun i => decide (i ∈ (∅ : Finset (Fin m))), fun c => w (e.symm c)⟩) (hG _)
        (show w (e.symm (e 0)) = 0 by rw [e.symm_apply_apply, hw]) hlk)
      (-(2 * n : ℂ)) n U d) ε

open StrandChord Kontsevich in
open GradedCompletion (component) in
/-- **Alternating sums of marked values of drawn states.**  The tangles `T b` of the states of the
windows are drawn by diagrams with one self-writhe and one number of maxima on every circle, and
the links of the sphere of the subsets `J` are isotopic to those of the states that switch the
windows outside `J`. -/
theorem sum_isSphereValue_circleLink3_mem_eulerFiltration {m : ℕ}
    {T : (Fin m → Bool) → TangleB 0 (k + 2)}
    {word : (Fin m → Bool) → List (Autonomous.WordCat.Slab TangleB.RibbonCat.sig)}
    (hT : ∀ b, (T b).IsMorseWord (word b)) {D : (Fin m → Bool) → ParenthesizedDiagram (k + 2)}
    (hD : ∀ b, (D b).Draws (T b)) {sw : Fin (k + 2) → ℤ} (hsw : ∀ b c, (D b).selfWrithe c = sw c)
    {nm : Fin (k + 2) → ℕ} (hnm : ∀ b c, (D b).numMaxima c = nm c)
    {ι : Type} [Fintype ι] [DecidableEq ι] {u : ι → Bool} {comp : ι → Fin (k + 2)}
    {o : Fin (k + 2) → List ι} (ho : ∀ e i, e ∈ o i ↔ comp e = i) (hnd : ∀ i, (o i).Nodup)
    {s : Fin (k + 2) → ι} (hs : ∀ c, comp (s c) = c) (hu : ∀ c, u (s c) = false)
    {Φ : CompletedChordAlgebra ℂ (Fin 3)} (hΦ : IsAssociator ℂ Φ)
    (h1 : component (ChordAlgebra.degreePart ℂ (Fin 3)) 1 Φ = 0)
    (hc : CompletedChordAlgebra.IsComulSquare ℂ Φ)
    (E : Fin m → Set ι) (hE : ∀ i j, ∀ e ∈ E i, ∀ f ∈ E j, comp e = comp f → i = j ∧ e = f)
    (e : Equiv.Perm (Fin (k + 2))) (hx : ∀ i, ∀ t ∈ E i, comp t ≠ e 0)
    {A B : CompletedChordAlgebra ℂ ι}
    (hA0 : component (ChordAlgebra.degreePart ℂ ι) 0 A = 1)
    (hB0 : component (ChordAlgebra.degreePart ℂ ι) 0 B = 1)
    (hA : CompletedChordAlgebra.IsComulSquare ℂ A) (hB : CompletedChordAlgebra.IsComulSquare ℂ B)
    {W : Fin m → Bool → CompletedChordAlgebra ℂ ι}
    (hW0 : ∀ i b, component (ChordAlgebra.degreePart ℂ ι) 0 (W i b) = 1)
    (hW : ∀ i b, CompletedChordAlgebra.IsComulSquare ℂ (W i b))
    (hW1 : ∀ i, component (ChordAlgebra.degreePart ℂ ι) 1 (W i true) =
      component (ChordAlgebra.degreePart ℂ ι) 1 (W i false))
    (hWE : ∀ i b, CompletedChordAlgebra.SupportedOn ℂ (E i) (W i b))
    (hval : ∀ b d, ((D b).combinatorialIntegral Φ d : ChordDiagram.Space ℂ (k + 2)) =
      ChordAlgebra.closures ℂ comp o (component (ChordAlgebra.degreePart ℂ ι) d
        (CompletedChordAlgebra.glue ℂ (fun t => (t, 0)) u
          (A * (List.ofFn fun i => W i (b i)).prod * B))))
    {L : Finset (Fin m) →
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + 2)}
    {w : Fin (k + 2) → ℤ} (hfr : ∀ J c, (L J).framing c = w c) (hw : w 0 = 0)
    (hl : ∀ c, c ≠ 0 → (L ∅).toLink.sphereLinkingNumber 0 c = 0)
    (hiso : ∀ J, (L J).toLink.IsotopicB
      ((circleLink3 (T fun i => !decide (i ∈ J))).toSphere.reindex e))
    {n ε : ℕ} {v : Finset (Fin m) → ℕ → TangleSpace ℂ (fun _ : Unit => SiteKind.circle)}
    (hv : ∀ J, IsSphereValue (seriesValue (keptMap k n ε)) (L J) 0 (v J))
    (U : Finset (Fin m)) (d : ℕ) :
    ∑ J ∈ U.powerset, (-1 : ℂ) ^ J.card • v J d ∈
      eulerFiltration ℂ (fun _ : Unit => SiteKind.circle) U.card :=
  sum_isSphereValue_mem_eulerFiltration (G := fun b => circleLink3 (T fun i => !b i))
    (fun _ => (hT _).isMorse_circleLink3) (D := fun b => D fun i => !b i)
    (fun _ => ⟨fun c => (hsw _ c).symm, _, _, hD _, fun _ _ => ofBoxSpace_apply _,
      Knot.Link.IsotopicB.refl _⟩)
    (fun _ => hnm _) ho hnd hs hu hΦ h1 hc E hE e hx hA0 hB0 hA hB (W := fun i b => W i !b)
    (fun i _ => hW0 i _) (fun i _ => hW i _) (fun i => (hW1 i).symm) (fun i _ => hWE i _)
    (fun _ => hval _) hfr hw hl hiso hv U d

open Kontsevich StrandChord in
/-- **Alternating sums of marked values of tangles with windows.**  Closed tangles with one shadow
read windows in all states, with the cores through the windows and the component `e 0` through
none of them.  The links of the sphere of the subsets `J` are isotopic to those of the states that
switch the windows outside `J`, and their component `0` has framing and linking numbers zero. -/
theorem sum_isSphereValue_windowTangles_mem_eulerFiltration {m : ℕ}
    (T : (Fin m → Bool) → TangleB 0 (k + 2))
    (U V : List (Autonomous.WordCat.Slab TangleB.RibbonCat.sig)) (W : Fin m → Window)
    (b₀ : Fin m → Bool) (hW : ∀ b, (T b).IsMorseWord (windowsWord U W V b))
    (hwidth : ∀ b, (T b).width = (T b₀).width)
    (hproj : ∀ b c t, TangleB.proj ((T b).circle c t) = TangleB.proj ((T b₀).circle c t))
    (core : Fin m → Fin 3 → Fin (k + 2))
    (hcore : Function.Injective fun x : Fin m × Fin 3 => core x.1 x.2)
    (hsep : Pairwise fun i j => (W i).left.length + 3 ≤ (W j).left.length ∨
      (W j).left.length + 3 ≤ (W i).left.length)
    (hpt : ∀ i q, ∃ ζ l, 0 < ζ ∧ ζ < (T b₀).height ∧
      (T b₀).IsLevelWord 0 (T b₀).width ζ l ∧
      (T b₀).IsWordIn 0 (T b₀).width 0 ζ []
        (U ++ ((List.ofFn fun j => (W j).slabs (b₀ j)).take i.val).flatten) ∧
      Kontsevich.Plat.IsPointAt (T b₀) ζ (core i q) ((W i).left.length + q.val))
    (e : Equiv.Perm (Fin (k + 2))) (hx : ∀ i q, core i q ≠ e 0)
    {L : Finset (Fin m) →
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + 2)}
    {w : Fin (k + 2) → ℤ} (hfr : ∀ J c, (L J).framing c = w c) (hw : w 0 = 0)
    (hl : ∀ c, c ≠ 0 → (L ∅).toLink.sphereLinkingNumber 0 c = 0)
    (hiso : ∀ J, (L J).toLink.IsotopicB
      ((circleLink3 (T fun i => !decide (i ∈ J))).toSphere.reindex e))
    {n ε : ℕ} {v : Finset (Fin m) → ℕ → TangleSpace ℂ (fun _ : Unit => SiteKind.circle)}
    (hv : ∀ J, IsSphereValue (seriesValue (keptMap k n ε)) (L J) 0 (v J))
    (S : Finset (Fin m)) (d : ℕ) :
    ∑ J ∈ S.powerset, (-1 : ℂ) ^ J.card • v J d ∈
      eulerFiltration ℂ (fun _ : Unit => SiteKind.circle) S.card := by
  obtain ⟨Φ, hΦ, hc, heven⟩ := exists_isAssociator_even_complex
  have h1 : GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) 1 Φ = 0 := by
    have h := heven 1
    rw [pow_one, neg_one_smul, neg_eq_iff_add_eq_zero, ← two_smul ℂ] at h
    exact (smul_eq_zero.mp h).resolve_left two_ne_zero
  obtain ⟨D, sw, nm, N, comp, o, s, E, A, B, X, hD, hsw, hnm, ho, hnd, hs, hu, hE, hrange,
    hA0, hB0, hA, hB, hX0, hX, hX1, hXE, hval⟩ :=
    exists_windowDiagrams hΦ hc T U V W b₀ hW hwidth hproj core hcore hsep hpt
  exact sum_isSphereValue_circleLink3_mem_eulerFiltration hW hD hsw hnm ho hnd hs hu hΦ h1 hc E
    hE e (fun i t ht h => by
      obtain ⟨q, hq⟩ := (hrange i).subset ⟨t, ht, rfl⟩
      exact hx i q (hq.trans h))
    hA0 hB0 hA hB hX0 hX hX1 hXE hval hfr hw hl hiso hv S d

end SkeinStructure.NullType

end
