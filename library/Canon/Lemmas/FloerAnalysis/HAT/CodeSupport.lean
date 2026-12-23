/-
A class of generators with one grading that carries the homology of a cell code.
-/
import Canon.Lemmas.FloerAnalysis.ALG.GradedCarrier
import Canon.Lemmas.FloerAnalysis.HAT.CodeCount
import Canon.Lemmas.FloerAnalysis.HAT.CodeGrading
import Canon.Lemmas.FloerAnalysis.HAT.CornerDegree
import Canon.Lemmas.FloerAnalysis.NICE.CellsNiceDomain
import Canon.Lemmas.Homology.GradedTranspose

/-!
# A class that carries the homology of a code

On a diagram with one basepoint let the hat complex be equivalent to a carrier without
differential with one grading for all relative degrees.  On the nice code of the diagram the
generators that match it form, with those joined to them by domains, a class with one grading:
the index sum of every domain in it is four times the drop of the grading, so its periodic
domains have index zero.  It carries the homology degree by degree as the carrier does.  Read
from the other side of the surface the matrix is transposed and the degrees are reflected, so
the numbers of generators of the carrier are to be symmetric.

## Main results

* `FloerAnalysis.CodeDarts.indexSum_mirror`: the index sum of the mirror.
* `FloerAnalysis.CodeCells.exists_graded_homology`: the class and its classes by degree.
-/

noncomputable section

open Set Function HeegaardFloer
open scoped Manifold ContDiff

namespace FloerAnalysis

open Cancellation

/-- A matrix whose entries shift the degrees by one map carries what is supported in one degree
to the shifted degree. -/
theorem supportedIn_mulVecLin {K G ι : Type*} [Field K] [Fintype G] {deg : G → ι} {σ : ι → ι}
    (N : Matrix G G K) (h : ∀ x y, N y x ≠ 0 → deg y = σ (deg x)) (γ : ι) (v : G → K)
    (hv : SupportedIn deg γ v) : SupportedIn deg (σ γ) (N.mulVecLin v) := by
  intro y hy
  rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] at hy
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  rw [h x y (left_ne_zero_of_mul hx), hv x (right_ne_zero_of_mul hx)]

/-- Without classes among the generators without degree every cycle is homologous to one
supported on the others. -/
theorem exists_supported_of_classesIn_none {K G κ : Type*} [Field K] [Fintype G] [DecidableEq κ]
    {d : (G → K) →ₗ[K] (G → K)} {deg : G → Option κ} {σ : Option κ → Option κ}
    (hσ : Function.Injective σ) (hd : ∀ γ x, SupportedIn deg γ x → SupportedIn deg (σ γ) (d x))
    (hnone : classesIn d deg none = ⊥) (c : G → K) (hc : d c = 0) :
    ∃ c', (∀ x, c' x ≠ 0 → deg x ≠ none) ∧ d c' = 0 ∧ c' - c ∈ LinearMap.range d := by
  have hcut : d (restrictTo deg none c) = 0 := by
    rw [← restrictTo_comp_of_mapsTo hσ hd, hc, map_zero]
  refine ⟨c - restrictTo deg none c, fun x hx h => hx ?_, by rw [map_sub, hc, hcut, sub_zero], ?_⟩
  · simp [restrictTo_apply, h]
  · have h0 : Submodule.Quotient.mk (⟨_, hcut⟩ : LinearMap.ker d) ∈ classesIn d deg none :=
      mem_classesIn_iff.2 ⟨_, supportedIn_restrictTo deg none c, rfl⟩
    rw [hnone, Submodule.mem_bot, Submodule.Quotient.mk_eq_zero] at h0
    rw [sub_sub_cancel_left]
    exact neg_mem h0

/-- Renaming the degrees renames the classes. -/
theorem classesIn_comp {K G ι : Type*} [CommRing K] [Finite G] (d : (G → K) →ₗ[K] (G → K))
    (deg : G → ι) {π : ι → ι} (hπ : Function.Involutive π) (γ : ι) :
    classesIn d (π ∘ deg) γ = classesIn d deg (π γ) := by
  ext c
  have h : ∀ z : G → K, SupportedIn (π ∘ deg) γ z ↔ SupportedIn deg (π γ) z := fun z =>
    forall_congr' fun g => imp_congr_right fun _ =>
      ⟨fun e => by rw [← e]; exact (hπ _).symm, fun e => by rw [comp_apply, e, hπ]⟩
  simp only [mem_classesIn_iff, h]

namespace CodeDarts

variable {m g : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}

open Classical in
/-- **The index sum of the mirror**: seen from the other side a domain runs backwards and keeps
its index sum. -/
theorem indexSum_mirror (hc : IsDartCode edge circ) (hc' : IsDartCode (mirrorEdge edge) circ)
    (F : Fin m × ZMod 4 → ℤ) (x y : Finset (Fin m)) :
    DartMap.indexSum (codeMap hc') (fun d => d.1 ∈ y) (fun d => d.1 ∈ x) (F ∘ mirrorCorner) =
      DartMap.indexSum (codeMap hc) (fun d => d.1 ∈ x) (fun d => d.1 ∈ y) F := by
  let M : Equiv.Perm (Fin m × ZMod 4) := Involutive.toPerm mirrorCorner mirrorCorner_mirrorCorner
  have hiff : ∀ d, (codeMap hc').next ((codeMap hc').next d) = d ↔
      (codeMap hc).next ((codeMap hc).next (mirrorCorner d)) = mirrorCorner d := fun d => by
    simp only [codeMap_next]
    have h := iterate_faceNext_mirrorEdge hc.edge_edge 2 (mirrorCorner d)
    have h' := iterate_faceNext_mirrorEdge hc'.edge_edge 2 d
    simp only [mirrorEdge_mirrorEdge, iterate_succ_apply, iterate_zero_apply,
      mirrorCorner_mirrorCorner] at h h'
    constructor <;> intro e
    · rwa [e] at h'
    · rwa [e, mirrorCorner_mirrorCorner] at h
  simp only [DartMap.indexSum, Finset.sum_filter, comp_apply]
  rw [add_assoc, add_assoc]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Fintype.sum_equiv M _ _ fun d => ?_
    have := hiff d
    rw [show M d = mirrorCorner d from rfl]
    split_ifs <;> simp_all
  · rw [add_comm]
    exact congrArg₂ (· + ·) (Fintype.sum_equiv M _ _ fun d => if_congr Iff.rfl rfl rfl)
      (Fintype.sum_equiv M _ _ fun d => if_congr Iff.rfl rfl rfl)

end CodeDarts

namespace CodeCells

variable {D : PointedDiagram}
  {J : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
  {m : ℕ} {w : D.Surface} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {circ : Fin m × Bool → Fin D.d} {B : Finset (Fin m × ZMod 4)}
  {σ : Fin m × ZMod 4 ≃ (Cells.cellPair D).Dart}
  {e : {x : Finset (Fin m) // IsGenerator circ x} ≃ D.Generator}

/-- The domain of a class, less its multiplicity at the basepoint, reads as a domain of the
code. -/
theorem isDomain_code_sub (h : IsReading (Cells.cellPair D) w edge circ B σ)
    (he : ∀ x d, (Cells.cellPair D).vertexSet (e x).1 (σ d) ↔ d.1 ∈ x.1)
    {x y : {x : Finset (Fin m) // IsGenerator circ x}}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (e x).1 (e y).1}
    {f : D.Surface → ℤ} {n : ℤ} (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    (hfw : f w = n) :
    HeegaardFloer.IsDomain edge B (fun d => (Cells.cellPair D).dartValue f (σ d) - n) x.1 y.1 := by
  classical
  have hrc : (Cells.cellPair D).IsRegionConstant f :=
    Cells.CurvePair.isRegionConstant_of_isDomain hf
  refine ⟨fun d => ?_, fun d hd => ?_, fun q => ?_⟩
  · show (Cells.cellPair D).dartValue f (σ (faceNext edge d)) - n = _
    rw [h.apply_next, hrc.isFaceConstant]
  · obtain ⟨r, hr, rfl⟩ := not_disjoint_iff.1 ((h.base d).1 hd)
    exact sub_eq_zero.2 ((hrc _ ((Cells.cellPair D).cornerPoint_mem_off _) _ hr).symm.trans hfw)
  · have hdef := Cells.CurvePair.dartValue_defect (P := Cells.cellPair D) hf (σ (q, 0)).1
    rw [count_generator he y (q, 0), count_generator he x (q, 0)] at hdef
    have hk := h.apply_eq_add q
    have hfam : Cells.endFamily (σ (q, 0)).2 = false := h.family (q, 0)
    simp only [hk 1, hk 2, hk 3]
    rcases (show ∀ j : ZMod 4, Cells.endFamily j = false → j = 0 ∨ j = 2 by decide) _ hfam
      with e' | e'
    · rw [show σ (q, 0) = ((σ (q, 0)).1, 0) from Prod.ext rfl e']
      dsimp only
      simp only [zero_add]
      linarith
    · rw [show σ (q, 0) = ((σ (q, 0)).1, 2) from Prod.ext rfl e']
      dsimp only
      rw [show (2 : ZMod 4) + 1 = 3 from rfl, show (2 : ZMod 4) + 2 = 0 from rfl,
        show (2 : ZMod 4) + 3 = 1 from rfl]
      linarith

/-- A domain of the code gives a degree, a quarter of its index sum. -/
theorem exists_hasDegreeDifference_of_isDomain [Fintype (Cells.cellPair D).Dart]
    [CompactSpace D.Surface] (h : IsReading (Cells.cellPair D) w edge circ B σ)
    (he : ∀ x d, (Cells.cellPair D).vertexSet (e x).1 (σ d) ↔ d.1 ∈ x.1) (hk : D.k = 1)
    (hw : ∀ i, D.w i = w) (hoff : w ∈ (Cells.cellPair D).off) (hbs : HasBigonSquareFaces edge B)
    {x y : {x : Finset (Fin m) // IsGenerator circ x}} {F : Fin m × ZMod 4 → ℤ}
    (hF : HeegaardFloer.IsDomain edge B F x.1 y.1) :
    ∃ k, D.HasDegreeDifference (e x) (e y) k ∧
      DartMap.indexSum (CodeDarts.codeMap h.isDartCode) (fun d => d.1 ∈ x.1)
        (fun d => d.1 ∈ y.1) F = 4 * k := by
  have hnice : Manifold3.IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w) := by
    rw [(base_props hoff hw).1]
    exact h.isNice hbs
  have h0 := spread_base (σ := σ) hoff F
  obtain ⟨k, hk1, hk2⟩ := PointedDiagram.exists_hasDegreeDifference_measures hk (e x) (e y)
    (isRegionConstant_spread (w := w) (σ := σ) F) (hasCorners_spread h hbs he hF)
    fun i => (hw i).symm ▸ h0
  refine ⟨k, hk1, ?_⟩
  have h4 := indexSum_code h he x y (spread w σ F)
  rw [show (fun d => (Cells.cellPair D).dartValue (spread w σ F) (σ d)) = F from
    funext (dartValue_spread h hbs hF.1 hF.2.1)] at h4
  have hsum := Cells.indexSum_eq_of_isRegionConstant (x := e x) (y := e y) hnice
    (isRegionConstant_spread (w := w) (σ := σ) F) fun i => (hw i).symm ▸ h0
  rw [← h4, ← hk2] at hsum
  exact_mod_cast hsum

open Cancellation in
/-- **A graded class carries the homology of the code.**  Let the hat complex of a diagram with
one basepoint be equivalent to a carrier without differential whose degrees are the differences
of an integer function with numbers of generators symmetric about `n / 2`.  Then the generators
of the nice admissible code have a class joined by domains with an integer function that gives
the index sums of its domains and is lowered by the differential, and the homology is the sum of
the classes of its degrees, as large as the degrees of the carrier. -/
theorem exists_graded_homology {G Γ : Type*} [Fintype G] [Preorder Γ] {deg₀ : G → G → ℤ → Prop}
    {A₀ : G → Γ} {A : D.Generator → Γ} {gr₀ : G → ℤ}
    (hcode : IsCellCode (univ : Set D.Surface) (Function.uncurry D.lower)
      (Function.uncurry D.upper) w edge circ B) (hc : CodeDarts.IsDartCode edge circ)
    (hk : D.k = 1) (hw : ∀ i, D.w i = w) (hbs : HasBigonSquareFaces edge B)
    (hadm : IsAdmissibleCode edge B) (hcount : CountsPolygons D J) (hclass : RealisesIndexOne D)
    (hpoly : IndexOneDomainsArePolygons D)
    (hcarrier : AreFilteredHomotopyEquivalent (0 : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)) deg₀ A₀
      (D.hatDifferential J) D.HasDegreeDifference A)
    (hgr₀ : ∀ x y k, deg₀ x y k ↔ k = gr₀ x - gr₀ y) {n : ℤ}
    (hsymm : ∀ j, (Finset.univ.filter fun x => gr₀ x = n - j).card =
      (Finset.univ.filter fun x => gr₀ x = j).card) :
    ∃ (T : Set {x : Finset (Fin m) // IsGenerator circ x})
      (gr : {x : Finset (Fin m) // IsGenerator circ x} → ℤ),
      (∀ x ∈ T, ∀ y ∈ T, ∀ F, HeegaardFloer.IsDomain edge B F x.1 y.1 →
        DartMap.indexSum (CodeDarts.codeMap hc) (fun d => d.1 ∈ x.1) (fun d => d.1 ∈ y.1) F =
          4 * (gr x - gr y)) ∧
      (∀ x ∈ T, ∀ y ∈ T, ∃ F, HeegaardFloer.IsDomain edge B F x.1 y.1) ∧
      (∀ x y F, HeegaardFloer.IsDomain edge B F x.1 y.1 → (x ∈ T ↔ y ∈ T)) ∧
      (∀ x y, (polygonCount edge B x.1 y.1 : ZMod 2) ≠ 0 →
        partialDegree T gr y = (partialDegree T gr x).map fun k => k - 1) ∧
      (∀ c, hatDifferential edge circ B c = 0 → ∃ c', (∀ x, c' x ≠ 0 → x ∈ T) ∧
        hatDifferential edge circ B c' = 0 ∧
          c' - c ∈ LinearMap.range (hatDifferential edge circ B)) ∧
      DirectSum.IsInternal
        (fun j => classesIn (hatDifferential edge circ B) (partialDegree T gr) (some j)) ∧
      ∀ j, Module.finrank (ZMod 2)
          (classesIn (hatDifferential edge circ B) (partialDegree T gr) (some j)) =
        (Finset.univ.filter fun x => gr₀ x = j).card := by
  classical
  have : ConnectedSpace D.Surface := D.isOfType.connectedSpace
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  have : Fintype (Cells.cellPair D).Dart := Fintype.ofFinite _
  have hoff := mem_off_of_isCellCode hcode
  set σs : Option ℤ → Option ℤ := Option.map fun k => k - 1 with hσs
  have hσi : Function.Injective σs := Option.map_injective fun a b hab => by omega
  -- what is left once the class is known
  have hfinish : ∀ (T : Set {x : Finset (Fin m) // IsGenerator circ x})
      (gr : {x : Finset (Fin m) // IsGenerator circ x} → ℤ),
      (∀ x y, (polygonCount edge B x.1 y.1 : ZMod 2) ≠ 0 →
        partialDegree T gr y = σs (partialDegree T gr x)) →
      classesIn (hatDifferential edge circ B) (partialDegree T gr) none = ⊥ →
      (∀ c, hatDifferential edge circ B c = 0 → ∃ c', (∀ x, c' x ≠ 0 → x ∈ T) ∧
        hatDifferential edge circ B c' = 0 ∧
          c' - c ∈ LinearMap.range (hatDifferential edge circ B)) ∧
      DirectSum.IsInternal
        (fun j => classesIn (hatDifferential edge circ B) (partialDegree T gr) (some j)) := by
    intro T gr hlow hnone
    have hd := supportedIn_mulVecLin (deg := partialDegree T gr) (σ := σs)
      (Matrix.of fun y x : {x : Finset (Fin m) // IsGenerator circ x} =>
        (polygonCount edge B x.1 y.1 : ZMod 2)) fun x y hxy => hlow x y (by simpa using hxy)
    refine ⟨fun c hc => ?_, isInternal_classesIn_some hσi hd hnone⟩
    obtain ⟨c', h1, h2⟩ := exists_supported_of_classesIn_none hσi hd hnone c hc
    exact ⟨c', fun x hx => by simpa [partialDegree_eq_none] using h1 x hx, h2⟩
  have key : ∀ {edge' : Fin m × ZMod 4 → Fin m × ZMod 4} {B' : Finset (Fin m × ZMod 4)}
      (σ : Fin m × ZMod 4 ≃ (Cells.cellPair D).Dart)
      (h : IsReading (Cells.cellPair D) w edge' circ B' σ), HasBigonSquareFaces edge' B' →
      IsAdmissibleCode edge' B' →
      ∃ (T : Set {x : Finset (Fin m) // IsGenerator circ x})
        (gr : {x : Finset (Fin m) // IsGenerator circ x} → ℤ),
        (∀ x ∈ T, ∀ y ∈ T, ∀ F, HeegaardFloer.IsDomain edge' B' F x.1 y.1 →
          DartMap.indexSum (CodeDarts.codeMap h.isDartCode) (fun d => d.1 ∈ x.1)
            (fun d => d.1 ∈ y.1) F = 4 * (gr x - gr y)) ∧
        (∀ x ∈ T, ∀ y ∈ T, ∃ F, HeegaardFloer.IsDomain edge' B' F x.1 y.1) ∧
        (∀ x y F, HeegaardFloer.IsDomain edge' B' F x.1 y.1 → (x ∈ T ↔ y ∈ T)) ∧
        (∀ x y, (polygonCount edge' B' x.1 y.1 : ZMod 2) ≠ 0 →
          partialDegree T gr y = σs (partialDegree T gr x)) ∧
        classesIn (hatDifferential edge' circ B') (partialDegree T gr) none = ⊥ ∧
        ∀ j, Module.finrank (ZMod 2)
            (classesIn (hatDifferential edge' circ B') (partialDegree T gr) (some j)) =
          (Finset.univ.filter fun x => gr₀ x = j).card := by
    intro edge' B' σ h hbs' hadm'
    obtain ⟨e, he⟩ := exists_generators h
    have hentry := hatDifferential_eq_polygonCount h he hoff hw hbs' hadm' hcount hclass hpoly
    have hcomm : D.hatDifferential J ∘ₗ (chainEquiv e).toLinearMap =
        (chainEquiv e).toLinearMap ∘ₗ hatDifferential edge' circ B' := by
      refine LinearMap.pi_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun z => ?_)
      obtain ⟨y, rfl⟩ := e.surjective z
      have hs : chainEquiv e (Pi.single x 1) = Finsupp.single (e x) 1 := by
        refine Finsupp.ext fun z => ?_
        obtain ⟨x', rfl⟩ := e.surjective z
        simp [Pi.single_apply, Finsupp.single_apply, eq_comm]
      simp only [LinearMap.coe_comp, LinearMap.coe_single, comp_apply, LinearEquiv.coe_coe, hs,
        hentry, chainEquiv_apply, hatDifferential, Matrix.mulVecLin_apply]
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    obtain ⟨T', gr', hT', hclosed, heq⟩ := exists_carried_class hcarrier rfl hgr₀ e
      fun v => LinearMap.congr_fun hcomm v
    have hdeg : (fun x => partialDegree T' gr' (e x)) = partialDegree (e ⁻¹' T') (gr' ∘ e) :=
      funext fun x => by simp [partialDegree]
    rw [hdeg] at heq
    obtain ⟨Φ, hΦ, -⟩ := heq.exists_linearEquiv_classesIn
    refine ⟨e ⁻¹' T', gr' ∘ e, fun x hx y hy F hF => ?_, fun x hx y hy => ?_,
      fun x y F hF => ?_, fun x y hxy => ?_, ?_, fun j => ?_⟩
    · obtain ⟨k, hk1, hk2⟩ := exists_hasDegreeDifference_of_isDomain h he hk hw hoff hbs' hF
      rw [hk2, (hT' _ hx _ hy k).1 hk1]
      rfl
    · obtain ⟨φ, μ, nw, -, hn, -⟩ := (hT' _ hx _ hy _).2 rfl
      obtain ⟨f, hf⟩ := exists_isDomain φ
      exact ⟨_, isDomain_code_sub h he hf (n := nw ⟨0, by omega⟩) (by
        rw [← hw ⟨0, by omega⟩]
        exact ((hf _ (D.w_notMem _) _).1 (hn _)).symm)⟩
    · obtain ⟨k, hk1, -⟩ := exists_hasDegreeDifference_of_isDomain h he hk hw hoff hbs' hF
      exact hclosed _ _ k hk1
    · have h1 := hcarrier.2.1.deg_of_mem_support (e x) (e y)
        (Finsupp.mem_support_iff.2 (by rwa [hentry]))
      by_cases hx : e x ∈ T'
      · have hy := (hclosed _ _ _ h1).1 hx
        have := (hT' _ hx _ hy _).1 h1
        simp [σs, partialDegree, hx, hy]
        omega
      · have hy := mt (hclosed _ _ _ h1).2 hx
        simp [σs, partialDegree, hx, hy]
    · rw [← hΦ none, Submodule.map_eq_bot_iff, Submodule.eq_bot_iff]
      intro c hc
      obtain ⟨z, hz, rfl⟩ := mem_classesIn_iff.1 hc
      have : z = 0 := Subtype.ext (funext fun g => by
        by_contra hne
        exact absurd (hz g hne) (by simp))
      rw [this, Submodule.Quotient.mk_zero]
    · rw [← hΦ (some j), LinearEquiv.finrank_map_eq, finrank_classesIn_zero]
      simp
  rcases exists_isReading (Cells.cellPair D) hcode with ⟨σ, h⟩ | ⟨σ, h⟩
  · obtain ⟨T, gr, h1, h2, h3, h4, h5, h6⟩ := key σ h hbs hadm
    obtain ⟨h7, h8⟩ := hfinish T gr h4 h5
    exact ⟨T, gr, h1, h2, h3, h4, h7, h8, h6⟩
  · have hinv := hc.edge_edge
    obtain ⟨T, gr, h1, h2, h3, h4, h5, h6⟩ := key σ h ((hasBigonSquareFaces_mirror hinv).2 hbs)
      ((isAdmissibleCode_mirror hinv).2 hadm)
    set π : Option ℤ → Option ℤ := Option.map fun k => n - k with hπdef
    have hπ : Involutive π := fun o => by cases o <;> simp [π]
    have hdeg : partialDegree T (fun x => n - gr x) = π ∘ partialDegree T gr := funext fun x => by
      by_cases hx : x ∈ T <;> simp [π, partialDegree, hx]
    have hlow : ∀ x y, (polygonCount edge B x.1 y.1 : ZMod 2) ≠ 0 →
        partialDegree T (fun x => n - gr x) y =
          σs (partialDegree T (fun x => n - gr x) x) := fun x y hxy => by
      have := h4 y x (by rwa [polygonCount_mirror hinv])
      rw [hdeg, comp_apply, comp_apply, this]
      cases partialDegree T gr y <;> simp [π, σs]
      ring
    set N : Matrix {x : Finset (Fin m) // IsGenerator circ x}
        {x : Finset (Fin m) // IsGenerator circ x} (ZMod 2) :=
      Matrix.of fun y x => (polygonCount edge B x.1 y.1 : ZMod 2) with hN
    -- the classes of the mirror are those of the transpose
    set τ : Option ℤ → Option ℤ := Option.map fun k => k + 1
    have hτi : Function.Injective τ := Option.map_injective fun a b hab => by omega
    have hdim : ∀ γ, Module.finrank (ZMod 2)
        (classesIn (hatDifferential edge circ B) (partialDegree T gr) γ) =
          Module.finrank (ZMod 2)
            (classesIn (hatDifferential (mirrorEdge edge) circ (mirrorBase B))
              (partialDegree T gr) γ) := fun γ => by
      rw [hatDifferential_mirror hinv]
      refine (finrank_classesIn_transpose N hτi ?_ hσi ?_ γ).symm
      · refine supportedIn_mulVecLin (deg := partialDegree T gr) N fun x y hxy => ?_
        have := h4 y x (by rw [polygonCount_mirror hinv]; simpa [hN] using hxy)
        rw [this]
        cases partialDegree T gr y <;> simp [σs, τ]
      · refine supportedIn_mulVecLin (deg := partialDegree T gr) N.transpose fun x y hxy => ?_
        exact h4 x y (by rw [polygonCount_mirror hinv]; simpa [hN] using hxy)
    have hnone : classesIn (hatDifferential edge circ B) (partialDegree T fun x => n - gr x)
        none = ⊥ := by
      rw [hdeg, classesIn_comp _ _ hπ, show π none = none from rfl, ← Submodule.finrank_eq_zero,
        hdim, h5, finrank_bot]
    obtain ⟨h7, h8⟩ := hfinish T _ hlow hnone
    refine ⟨T, fun x => n - gr x, fun x hx y hy F hF => ?_, fun x hx y hy => ?_,
      fun x y F hF => (h3 y x _ (hF.mirror hinv)).symm, hlow, h7, h8, fun j => ?_⟩
    · rw [← CodeDarts.indexSum_mirror hc h.isDartCode, h1 y hy x hx _ (hF.mirror hinv)]
      ring
    · obtain ⟨F, hF⟩ := h2 y hy x hx
      exact ⟨_, by simpa using hF.mirror (mirrorEdge_involutive hinv)⟩
    · rw [hdeg, classesIn_comp _ _ hπ, hdim, show π (some j) = some (n - j) from rfl, h6, hsymm]

end CodeCells

end FloerAnalysis

end
