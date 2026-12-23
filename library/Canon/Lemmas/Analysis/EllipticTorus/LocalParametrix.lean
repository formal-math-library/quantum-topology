/-
A local homotopy inverse of a complex with exact symbols.
-/
import Canon.Lemmas.Analysis.EllipticTorus.ComplexIdentities
import Canon.Lemmas.Analysis.EllipticTorus.ComponentMap

/-!
# The local parametrix of an elliptic complex

Near a point of exact symbols the Laplacian of a complex is frozen to a nearly elliptic system,
which has an inverse `G` up to finitely many modes that is pseudo-local inside the cube.  As the
Laplacian commutes with the differential and the bundle, so does `G` up to smoothing operators
before cut-offs.  The composite of the opposite operators with `G`, cut off on both sides and cut to
degree minus one, is a homotopy between the identity and a smoothing operator on fields supported
near the point.

## Main definitions

* `EllipticTorus.SymbolComplex.LocalHomotopy`: the homotopy with what it satisfies.

## Main results

* `EllipticTorus.SymbolComplex.exists_localHomotopy`: the homotopy.
-/

open Set Filter DifferentialOperator
open scoped ContDiff Topology

noncomputable section

namespace EllipticTorus

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace SymbolComplex

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- A homotopy near a point, on coefficient families: representatives `diffOp` and `bundleOp` of
the differential and the projector on an open set, and the homotopy. -/
structure LocalHomotopy (C : SymbolComplex ι V) (x₀ : ι → ℝ) where
  /-- Where the representatives represent. -/
  outer : Set (ι → ℝ)
  /-- It is open. -/
  isOpen_outer : IsOpen outer
  /-- It lies in the domain and the cube. -/
  outer_subset : outer ⊆ C.domain ∩ openCube ι
  /-- Where the homotopy works. -/
  inner : Set (ι → ℝ)
  /-- It is open. -/
  isOpen_inner : IsOpen inner
  /-- It contains the point. -/
  mem_inner : x₀ ∈ inner
  /-- Its closure is compact. -/
  isCompact_closure : IsCompact (closure inner)
  /-- The cut-off. -/
  cutoff : (ι → ℝ) → ℝ
  /-- It is a test function. -/
  isTest_cutoff : IsTest cutoff
  /-- Its support lies in the outer set. -/
  tsupport_cutoff : tsupport cutoff ⊆ outer
  /-- It is one near the closure of the inner set. -/
  cutoff_eq_one : ∀ x ∈ closure inner, cutoff =ᶠ[𝓝 x] fun _ => 1
  /-- The representative of the differential. -/
  diffOp : ((ι → ℤ) → V) → (ι → ℤ) → V
  /-- Its order. -/
  diffOrder : ℤ
  /-- It has that order. -/
  isOfOrder_diffOp : IsOfOrder diffOrder diffOp
  /-- It is pseudo-local inside the cube. -/
  isPseudoLocalInCube_diffOp : IsPseudoLocalInCube diffOp
  /-- It represents the differential. -/
  represents_diffOp : Represents outer C.diff diffOp
  /-- The representative of the projector. -/
  bundleOp : ((ι → ℤ) → V) → (ι → ℤ) → V
  /-- It has order zero. -/
  isOfOrder_bundleOp : IsOfOrder 0 bundleOp
  /-- It is pseudo-local inside the cube. -/
  isPseudoLocalInCube_bundleOp : IsPseudoLocalInCube bundleOp
  /-- It represents the projector. -/
  represents_bundleOp : Represents outer (fun f x => C.bundle x (f x)) bundleOp
  /-- The homotopy. -/
  homotopy : ((ι → ℤ) → V) → (ι → ℤ) → V
  /-- Its order. -/
  homotopyOrder : ℤ
  /-- It has that order. -/
  isOfOrder_homotopy : IsOfOrder homotopyOrder homotopy
  /-- It is pseudo-local inside the cube. -/
  isPseudoLocalInCube_homotopy : IsPseudoLocalInCube homotopy
  /-- It lives on the support of the cut-off. -/
  homotopy_cutMul : ∀ c, HasFiniteOrder c →
    cutMul cutoff (homotopy (cutMul cutoff c)) = homotopy c
  /-- Its values are fields. -/
  bundleOp_homotopy : ∀ c, HasFiniteOrder c → bundleOp (homotopy c) = homotopy c
  /-- It sees only fields. -/
  homotopy_bundleOp : ∀ c, HasFiniteOrder c → homotopy (bundleOp c) = homotopy c
  /-- It lowers the degree by one. -/
  componentMap_homotopy : ∀ p c, HasFiniteOrder c →
    componentMap (C.proj p) (homotopy c) = homotopy (componentMap (C.proj (p + 1)) c)
  /-- On fields supported in the inner set it inverts the differential up to smoothing. -/
  isSmoothing_sub : ∀ φ, IsTest φ → tsupport φ ⊆ inner → IsSmoothing fun c =>
    bundleOp (cutMul φ c) - diffOp (homotopy (bundleOp (cutMul φ c))) -
      homotopy (diffOp (bundleOp (cutMul φ c)))

variable (C : SymbolComplex ι V) {O : Set (ι → ℝ)}

/-- The test for agreement of representatives before a cut-off and the commutation of the inverse
`G` of `P` with a representative `X` of an operator commuting with that represented by `P`. -/
theorem isSmoothing_cutMul_commutator {A A' : ((ι → ℝ) → V) → (ι → ℝ) → V}
    {P S G X : ((ι → ℤ) → V) → (ι → ℤ) → V} {m g d : ℤ} (hO : IsOpen O) (hcube : O ⊆ openCube ι)
    (hP : IsOfOrder m P) (hPl : IsPseudoLocalInCube P) (hS : IsSmoothing S) (hG : IsOfOrder g G)
    (hGl : IsPseudoLocalInCube G) (hX : IsOfOrder d X) (hXl : IsPseudoLocalInCube X)
    (hDG : ∀ f, HasFiniteOrder f → P (G f) + S (G f) = f)
    (hGD : ∀ c, HasFiniteOrder c → G (P c + S c) = c)
    (hPX : Represents O A fun c => P (X c)) (hXP : Represents O A' fun c => X (P c))
    (hAA : ∀ f, ContDiff ℝ ∞ f → tsupport f ⊆ O → EqOn (A' f) (A f) O)
    {θ : (ι → ℝ) → ℝ} (hθ : IsTest θ) (hs : tsupport θ ⊆ O) :
    IsSmoothing fun c => cutMul θ (X (G c)) - cutMul θ (G (X c)) := by
  obtain ⟨σ, hσ, hσO, hσθ⟩ := exists_isTest_between (isClosed_tsupport θ) hO hs hcube
  -- the commutator of `P + S` and `X`
  let D : ((ι → ℤ) → V) → (ι → ℤ) → V := fun c => P (X c) + S (X c) - X (P c + S c)
  have hD : IsOfOrder (m + d) D :=
    (((hP.comp hX).mono (by omega)).add (((hS m).comp hX).mono (by omega))).sub
      ((hX.comp (hP.add (hS m))).mono (by omega))
  have hσD : IsSmoothing fun c => cutMul σ (D c) := by
    refine ((((hPX.congr hAA).isSmoothing_cutMul_sub hXP (hP.comp hX) (hX.comp hP)
      (hPl.comp hP hXl hX) (hXl.comp hX hPl hP) hO hcube hσ hσO).add
      ((IsSmoothing.of_comp_left hσ.isOfOrder_cutMul (hS.of_comp_right hX)).sub
        (IsSmoothing.of_comp_left (hσ.isOfOrder_cutMul.comp hX |>.mono le_rfl) hS)))).congr
        fun c hc => ?_
    have h1 := hX.hasFiniteOrder hc
    have h2 := hP.hasFiniteOrder hc
    have h3 := (hS 0).hasFiniteOrder hc
    simp only [D]
    rw [hσ.isOfOrder_cutMul.map_sub ((hP.hasFiniteOrder h1).add ((hS 0).hasFiniteOrder h1))
        (hX.hasFiniteOrder (h2.add h3)),
      hσ.isOfOrder_cutMul.map_add _ _ (hP.hasFiniteOrder h1) ((hS 0).hasFiniteOrder h1),
      hX.map_add _ _ h2 h3,
      hσ.isOfOrder_cutMul.map_add _ _ (hX.hasFiniteOrder h2) (hX.hasFiniteOrder h3)]
    abel
  have hDG' := hD.comp hG
  refine ((((hGl θ σ hθ hσ hσθ).1.of_comp_right hDG').add
    (IsSmoothing.of_comp_left (hθ.isOfOrder_cutMul.comp hG)
      (hσD.of_comp_right hG)))).congr fun c hc => ?_
  have hGc := hG.hasFiniteOrder hc
  have hXGc := hX.hasFiniteOrder hGc
  have hXc := hX.hasFiniteOrder hc
  have e : G (D (G c)) = X (G c) - G (X c) := by
    simp only [D]
    rw [hG.map_sub ((hP.hasFiniteOrder hXGc).add ((hS 0).hasFiniteOrder hXGc))
      (hX.hasFiniteOrder ((hP.hasFiniteOrder hGc).add ((hS 0).hasFiniteOrder hGc))),
      hGD _ hXGc, hDG c hc]
  rw [sub_add_cancel, e, hθ.isOfOrder_cutMul.map_sub hXGc (hG.hasFiniteOrder hXc)]

variable [FiniteDimensional ℂ V]

/-- **The local homotopy of a complex** at a point of exact symbols. -/
theorem exists_localHomotopy {x₀ : ι → ℝ} (hx₀ : x₀ ∈ C.domain ∩ openCube ι)
    (hex : C.IsExactAt x₀) : Nonempty (LocalHomotopy C x₀) := by
  classical
  obtain ⟨L, hL, B, Λ, δ, hB, ⟨τΛ, hΛ⟩, hΔ, hinj⟩ := C.exists_laplacian
  have hΛ' : ∃ k τ, HasSymbol C.domain k τ Λ := ⟨_, _, hΛ⟩
  have hX := C.isOpen_domain
  -- freezing the Laplacian
  obtain ⟨a, ha, hform, hsym⟩ := id hΔ
  have hell : IsEllipticSymbol
      ((multiIndices ι (2 * L)).filter fun α => degree α = 2 * L) fun α => a α x₀ := by
    intro ξ hξ v hv
    refine hinj x₀ hx₀.1 hex ξ hξ v ?_
    rw [hsym x₀ hx₀.1 ξ, sum_apply]
    simpa only [smul_apply] using hv
  obtain ⟨O, hO, hxO, hOc, hOsub, P, hPm, hPrep⟩ := exists_nearlyElliptic_freeze hX (m := 2 * L)
    (by omega) (fun α hα => mem_multiIndices.1 hα) (fun α _ => ha α) hx₀ hell
  have hOX : O ⊆ C.domain := fun x hx => (hOsub (subset_closure hx)).1
  have hcube : O ⊆ openCube ι := fun x hx => (hOsub (subset_closure hx)).2
  have hPΔ : Represents O (C.laplacian B Λ) P.apply := fun f hf hfs => by
    rw [hPrep f hf hfs]
    refine congrArg EllipticTorus.coeff (funext fun x => ?_)
    by_cases hx : x ∈ O
    · rw [indicator_of_mem hx, hform f hf.contDiffOn (hOX hx)]
    · rw [indicator_of_notMem hx]
      refine Finset.sum_eq_zero fun α _ => ?_
      rw [show multiPartial α f x = 0 from
        partialList_eq_zero_of_notMem_tsupport (fun hxs => hx (hfs hxs)) _]
      exact (a α x).map_zero
  obtain ⟨S, G, hS, hG, hDG, hGD⟩ := P.exists_inverse
  have hGl := P.isPseudoLocalInCube_inverse hS hG hDG hGD
  have hPo := P.isOfOrder_apply
  have hPl : IsPseudoLocalInCube P.apply := by
    have hd := fun α (hα : α ∈ P.top) => (P.degree_top α hα).le
    have hl := fun α (hα : α ∈ P.low) => (P.degree_low α hα).le
    have hA : ∀ α ∈ P.top, ∀ r,
        kerNorm r (Pi.single 0 (P.A α) : (ι → ℤ) → V →L[ℂ] V) ≠ ⊤ :=
      fun α _ r => kerNorm_single_zero_ne_top r _
    exact ((((isPseudoLocalInCube_op hd hA).add (isOfOrder_op hd hA)
      (isPseudoLocalInCube_op hd P.rapid_e) (isOfOrder_op hd P.rapid_e))).add
      ((isOfOrder_op hd hA).add (isOfOrder_op hd P.rapid_e)) (isPseudoLocalInCube_op hl P.rapid_b)
      (isOfOrder_op hl P.rapid_b)).congr fun c _ => P.apply_eq c
  -- representatives
  obtain ⟨χ, hχ, hχs, hχ1⟩ := exists_isTest_between (O := C.domain ∩ openCube ι) isClosed_closure
    (hX.inter isOpen_openCube) hOsub inter_subset_right
  have hone : ∀ x ∈ O, χ x = 1 := fun x hx => (hχ1 x (subset_closure hx)).eq_of_nhds
  have hχX : tsupport χ ⊆ C.domain := hχs.trans inter_subset_left
  obtain ⟨kQ, τQ, hQ⟩ := C.exists_hasSymbol_diff
  obtain ⟨kR, τR, hR⟩ := C.exists_hasSymbol_codiff hB
  obtain ⟨Q, hQo, hQl, hQr⟩ := hQ.exists_represents hX hχ hχX hone
  obtain ⟨R, hRo, hRl, hRr⟩ := hR.exists_represents hX hχ hχX hone
  obtain ⟨W, hWo, hWl, hWr⟩ := hΛ.exists_represents hX hχ hχX hone
  obtain ⟨π, hπo, hπl, hπr, hπc⟩ := exists_represents_coeff hX C.contDiffOn_bundle hχ hχX hone
  have hπs : HasSymbol C.domain 0 (fun x _ => C.bundle x) fun f x => C.bundle x (f x) :=
    HasSymbol.coeff C.contDiffOn_bundle
  have hes : ∀ p, HasSymbol C.domain 0 (fun _ _ => C.proj p) fun f x => C.proj p (f x) := fun p =>
    HasSymbol.coeff contDiffOn_const
  have hQπ : Represents O C.diff fun c => Q (π c) :=
    (hQr.comp hQ hπr hπs hX hO hOX).congr fun f hf _ x hx =>
      (C.diff_bundle hf.contDiffOn (hOX hx)).symm
  have hπQ : Represents O C.diff fun c => π (Q c) :=
    (hπr.comp hπs hQr hQ hX hO hOX).congr fun f hf _ x hx =>
      (C.bundle_diff hf.contDiffOn (hOX hx)).symm
  have hπR : Represents O (C.codiff B) fun c => π (R c) :=
    (hπr.comp hπs hRr hR hX hO hOX).congr fun f hf _ x hx => (C.bundle_codiff (hOX hx)).symm
  have hππ : Represents O (fun f x => C.bundle x (f x)) fun c => π (π c) :=
    (hπr.comp hπs hπr hπs hX hO hOX).congr fun f hf _ x hx =>
      (C.bundle_self x (hOX hx) (f x)).symm
  -- the cut-offs
  obtain ⟨N₁, hN₁, hxN₁, hN₁O⟩ := normal_exists_closure_subset isClosed_singleton hO
    (singleton_subset_iff.2 hxO)
  have hN₁c : IsCompact (closure N₁) :=
    hOc.of_isClosed_subset isClosed_closure (hN₁O.trans subset_closure)
  obtain ⟨θ, hθ, hθO, hθ1⟩ := exists_isTest_between isClosed_closure hO hN₁O hcube
  obtain ⟨ψ, hψ, hψO, hψθ⟩ := exists_isTest_between (isClosed_tsupport θ) hO hθO hcube
  obtain ⟨η, hη, hηO, hηψ⟩ := exists_isTest_between (isClosed_tsupport ψ) hO hψO hcube
  -- the homotopy before and after cutting to degree minus one
  let H₁ : ((ι → ℤ) → V) → (ι → ℤ) → V := fun c => π (cutMul ψ (R (G (π (cutMul ψ c)))))
  let e : ℤ → ((ι → ℤ) → V) → (ι → ℤ) → V := fun p => componentMap (C.proj p)
  let H : ((ι → ℤ) → V) → (ι → ℤ) → V := fun c => ∑ p ∈ C.degrees, e p (H₁ (e (p + 1) c))
  have heo : ∀ p, IsOfOrder 0 (e p) := fun p => isOfOrder_componentMap _
  have hel : ∀ p, IsPseudoLocalInCube (e p) := fun p => isPseudoLocalInCube_componentMap _
  have hψo : IsOfOrder 0 (cutMul (V := V) ψ) := hψ.isOfOrder_cutMul
  have hψl : IsPseudoLocalInCube (cutMul (V := V) ψ) := hψ.isPseudoLocalInCube_cutMul
  have hH₁o := hπo.comp (hψo.comp (hRo.comp (hG.comp (hπo.comp hψo))))
  have hH₁l : IsPseudoLocalInCube H₁ :=
    hπl.comp hπo (hψl.comp hψo (hRl.comp hRo (hGl.comp hG (hπl.comp hπo hψl hψo)
      (hπo.comp hψo)) (hG.comp (hπo.comp hψo))) (hRo.comp (hG.comp (hπo.comp hψo))))
      (hψo.comp (hRo.comp (hG.comp (hπo.comp hψo))))
  set h₁ : ℤ := 0 + 0 + -(P.order : ℤ) + kR + 0 + 0
  have hterm : ∀ p, IsOfOrder h₁ fun c => e p (H₁ (e (p + 1) c)) := fun p =>
    ((heo p).comp (hH₁o.comp (heo (p + 1)))).mono (by simp [h₁])
  have hterml : ∀ p, IsPseudoLocalInCube fun c => e p (H₁ (e (p + 1) c)) := fun p =>
    (hel p).comp (heo p) (hH₁l.comp hH₁o (hel _) (heo _)) (hH₁o.comp (heo _))
  have hHo : IsOfOrder h₁ H := IsOfOrder.finsetSum fun p _ => hterm p
  have hHl : IsPseudoLocalInCube H := by
    suffices ∀ s : Finset ℤ, IsPseudoLocalInCube fun c => ∑ p ∈ s, e p (H₁ (e (p + 1) c)) from
      this C.degrees
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simpa using (IsSmoothing.zero (ι := ι) (V := V) (W := V)).isPseudoLocalInCube
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hterml a).add (hterm a) ih (IsOfOrder.finsetSum fun p _ => hterm p)
  have hHsum : ∀ c, H c = ∑ p ∈ C.degrees, e p (H₁ (e (p + 1) c)) := fun _ => rfl
  -- exact identities
  have fψ : ∀ {c}, HasFiniteOrder c → HasFiniteOrder (cutMul (V := V) ψ c) := fun hc =>
    hψ.hasFiniteOrder_cutMul hc
  have fπ : ∀ {c}, HasFiniteOrder c → HasFiniteOrder (π c) := fun hc => hπo.hasFiniteOrder hc
  have fe : ∀ {p c}, HasFiniteOrder c → HasFiniteOrder (e p c) := fun hc =>
    (heo _).hasFiniteOrder hc
  have fY : ∀ {c}, HasFiniteOrder c → HasFiniteOrder (R (G (π (cutMul ψ c)))) := fun hc =>
    hRo.hasFiniteOrder (hG.hasFiniteOrder (fπ (fψ hc)))
  have fH₁ : ∀ {c}, HasFiniteOrder c → HasFiniteOrder (H₁ c) := fun hc => hH₁o.hasFiniteOrder hc
  have heθ : ∀ p (τ : (ι → ℝ) → ℝ), IsTest τ → ∀ c, HasFiniteOrder c →
      e p (cutMul τ c) = cutMul τ (e p c) := fun p τ hτ c hc => componentMap_cutMul _ hτ hc
  have hπe : ∀ {τ}, IsTest τ → tsupport τ ⊆ O → ∀ p c, HasFiniteOrder c →
      π (e p (cutMul τ c)) = e p (π (cutMul τ c)) := fun hτ hτO p c hc => by
    refine ((hπr.comp hπs (represents_componentMap _) (hes p) hX hO hOX).congr ?_).cutMul_right_eq
      ((represents_componentMap (C.proj p)).comp (hes p) hπr hπs hX hO hOX)
      (hπo.comp (heo p)) ((heo p).comp hπo) hτ hτO hc
    exact fun f hf _ x hx => (C.bundle_proj x (hOX hx) p (f x)).symm
  have hππψ : ∀ c, HasFiniteOrder c → π (π (cutMul ψ c)) = π (cutMul ψ c) := fun c hc =>
    hππ.cutMul_right_eq hπr (hπo.comp hπo) hπo hψ hψO hc
  have hQe : ∀ p c, HasFiniteOrder c →
      Q (e p (cutMul ψ c)) = e (p + 1) (Q (cutMul ψ c)) := fun p c hc => by
    refine ((hQr.comp hQ (represents_componentMap _) (hes p) hX hO hOX).congr ?_).cutMul_right_eq
      ((represents_componentMap (C.proj (p + 1))).comp (hes (p + 1)) hQr hQ hX hO hOX)
      (hQo.comp (heo p)) ((heo (p + 1)).comp hQo) hψ hψO hc
    exact fun f hf _ x hx => (C.diff_proj p hf.contDiffOn (hOX hx)).symm
  have hee : ∀ p q c, e p (e q c) = if p = q then e p c else 0 := fun p q c => by
    funext n
    simp only [e, componentMap]
    split_ifs with h
    · subst h; exact C.proj_self p (c n)
    · exact C.proj_ne p q h (c n)
  have hH₁π : ∀ c, HasFiniteOrder c → H₁ c = cutMul ψ (π (R (G (π (cutMul ψ c))))) :=
    fun c hc => hπc ψ hψ _ (fY hc)
  refine ⟨{
    outer := O
    isOpen_outer := hO
    outer_subset := fun x hx => ⟨hOX hx, hcube hx⟩
    inner := N₁
    isOpen_inner := hN₁
    mem_inner := hxN₁ rfl
    isCompact_closure := hN₁c
    cutoff := η
    isTest_cutoff := hη
    tsupport_cutoff := hηO
    cutoff_eq_one := fun x hx => by
      refine hηψ x ?_
      have h1 : x ∈ tsupport θ := subset_closure (by simp [(hθ1 x hx).eq_of_nhds])
      exact IsOneNear.tsupport_subset hψθ h1
    diffOp := Q
    diffOrder := kQ
    isOfOrder_diffOp := hQo
    isPseudoLocalInCube_diffOp := hQl
    represents_diffOp := hQr
    bundleOp := π
    isOfOrder_bundleOp := hπo
    isPseudoLocalInCube_bundleOp := hπl
    represents_bundleOp := hπr
    homotopy := H
    homotopyOrder := h₁
    isOfOrder_homotopy := hHo
    isPseudoLocalInCube_homotopy := hHl
    homotopy_cutMul := fun c hc => ?_
    bundleOp_homotopy := fun c hc => ?_
    homotopy_bundleOp := fun c hc => ?_
    componentMap_homotopy := fun p c hc => ?_
    isSmoothing_sub := fun φ hφ hφN => ?_ }⟩
  · simp only [hHsum]
    rw [hη.isOfOrder_cutMul.map_sum fun p _ =>
      fe (fH₁ (fe (hη.hasFiniteOrder_cutMul hc)))]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hin : H₁ (e (p + 1) (cutMul η c)) = H₁ (e (p + 1) c) := by
      simp only [H₁]
      rw [heθ _ _ hη c hc, IsOneNear.cutMul_cutMul' hη hψ hηψ (fe hc)]
    rw [hin, ← heθ _ _ hη _ (fH₁ (fe hc)), hH₁π _ (fe hc),
      IsOneNear.cutMul_cutMul hη hψ hηψ (fπ (fY (fe hc)))]
  · simp only [hHsum]
    rw [hπo.map_sum fun p _ => fe (fH₁ (fe hc))]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hc' : HasFiniteOrder (e (p + 1) c) := fe hc
    have h1 := fY hc'
    rw [show π (e p (H₁ (e (p + 1) c))) = π (e p (cutMul ψ (π (R (G (π (cutMul ψ (e (p + 1) c))))))))
      from by rw [hH₁π _ hc'], hπe hψ hψO p _ (fπ h1), ← hπc ψ hψ _ h1, hππψ _ h1]
  · simp only [hHsum]
    refine Finset.sum_congr rfl fun p _ => congrArg (e p) ?_
    simp only [H₁]
    refine congrArg (fun z => π (cutMul ψ (R (G z)))) ?_
    rw [← heθ _ _ hψ _ (fπ hc), ← hπc ψ hψ c hc, ← hπe hψ hψO (p + 1) c hc,
      heθ _ _ hψ _ hc, hππψ _ (fe hc)]
  · show e p (H c) = H (e (p + 1) c)
    simp only [hHsum]
    rw [(heo p).map_sum fun q _ => fe (fH₁ (fe hc))]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hee, hee]
    by_cases h : q = p
    · subst h; simp
    · rw [if_neg (Ne.symm h), if_neg (by omega : ¬q + 1 = p + 1), show H₁ 0 = 0 from hH₁o.map_zero,
        (heo q).map_zero]
  · -- the core: on fields supported in the inner set, before cutting to degree minus one
    have hθφ : IsOneNear θ φ := fun x hx => hθ1 x (subset_closure (hφN hx))
    have hφO : tsupport φ ⊆ O := hθφ.tsupport_subset.trans hθO
    have hφo : IsOfOrder 0 (cutMul (V := V) φ) := hφ.isOfOrder_cutMul
    let u : ((ι → ℤ) → V) → (ι → ℤ) → V := fun c => π (cutMul φ c)
    have huo : IsOfOrder (0 + 0) u := hπo.comp hφo
    have fu : ∀ {c}, HasFiniteOrder c → HasFiniteOrder (u c) := fun hc => huo.hasFiniteOrder hc
    have fQ : ∀ {c}, HasFiniteOrder c → HasFiniteOrder (Q c) := fun hc => hQo.hasFiniteOrder hc
    have fR : ∀ {c}, HasFiniteOrder c → HasFiniteOrder (R c) := fun hc => hRo.hasFiniteOrder hc
    have fG : ∀ {c}, HasFiniteOrder c → HasFiniteOrder (G c) := fun hc => hG.hasFiniteOrder hc
    have hψφ : IsOneNear ψ φ := fun x hx => hψθ x (hθφ.tsupport_subset hx)
    have hψu : ∀ c, HasFiniteOrder c → cutMul ψ (u c) = u c := fun c hc => by
      rw [← hπc ψ hψ _ (hφ.hasFiniteOrder_cutMul hc), hψφ.cutMul_cutMul hψ hφ hc]
    have hπu : ∀ c, HasFiniteOrder c → π (u c) = u c := fun c hc =>
      hππ.cutMul_right_eq hπr (hπo.comp hπo) hπo hφ hφO hc
    let K : ((ι → ℤ) → V) → (ι → ℤ) → V := fun c => u c - Q (H₁ (u c)) - H₁ (Q (u c))
    -- the commutations of the inverse
    have hdC : ∀ f : (ι → ℝ) → V, ContDiff ℝ ∞ f → tsupport f ⊆ O →
        EqOn (fun x => C.diff (C.laplacian B Λ f) x) (C.laplacian B Λ (C.diff f)) O :=
      fun f hf _ x hx => (C.laplacian_diff hB hΛ' hf.contDiffOn (hOX hx)).symm
    have hcQ := isSmoothing_cutMul_commutator hO hcube hPo hPl hS hG hGl hQo hQl hDG hGD
      (hPΔ.comp hΔ hQr hQ hX hO hOX) (hQr.comp hQ hPΔ hΔ hX hO hOX) hdC hψ hψO
    have hcπ := isSmoothing_cutMul_commutator hO hcube hPo hPl hS hG hGl hπo hπl hDG hGD
      (hPΔ.comp hΔ hπr hπs hX hO hOX) (hπr.comp hπs hPΔ hΔ hX hO hOX)
      (fun f hf _ x hx => (C.laplacian_bundle hB hΛ' hf.contDiffOn (hOX hx)).symm) hψ hψO
    -- representatives of the parts of the Laplacian
    let Z : ((ι → ℤ) → V) → (ι → ℤ) → V := fun c => c - π c
    have hZo : IsOfOrder 0 Z := IsOfOrder.id.sub hπo
    have hZl : IsPseudoLocalInCube Z := by
      have hid : IsPseudoLocalInCube fun c : (ι → ℤ) → V => c :=
        (isPseudoLocalInCube_componentMap (ContinuousLinearMap.id ℂ V)).congr fun c _ => by
          funext n; rfl
      refine (hid.add IsOfOrder.id (hπl.neg hπo) hπo.neg).congr fun c _ => ?_
      simp [Z, sub_eq_add_neg]
    have hZs : HasSymbol C.domain 0 (fun x _ => ContinuousLinearMap.id ℂ V - C.bundle x)
        fun f x => f x - C.bundle x (f x) :=
      (HasSymbol.coeff (contDiffOn_const.sub C.contDiffOn_bundle)).congr (fun _ _ _ _ => by simp)
        fun _ _ _ => rfl
    have hZr : Represents O (fun f x => f x - C.bundle x (f x)) Z := fun f hf hfs => by
      simp only [Z]
      rw [hπr f hf hfs, ← coeff_sub (integrableOn_unitCube hf.continuous)
        (integrableOn_unitCube (hπs.contDiff_indicator hX hO hOX hf hfs).1.continuous)]
      refine congrArg EllipticTorus.coeff (funext fun x => ?_)
      by_cases hx : x ∈ O
      · simp [hx]
      · simp [hx, image_eq_zero_of_notMem_tsupport fun h => hx (hfs h)]
    have hrest : Represents O (C.rest Λ) fun c => Z (W (Z c)) :=
      hZr.comp hZs (hWr.comp hΛ hZr hZs hX hO hOX) (hΛ.comp hX hZs) hX hO hOX
    have hQRs := hQ.comp hX hR
    have hRQs := hR.comp hX hQ
    have hrests := hZs.comp hX (hΛ.comp hX hZs)
    obtain ⟨σ₁, hm₁⟩ := hQRs.exists_mono (le_max_left (kQ + kR) (0 + (2 * L + 0)))
    obtain ⟨σ₂, hm₂⟩ := hRQs.exists_mono
      ((le_of_eq (add_comm kR kQ)).trans (le_max_left (kQ + kR) (0 + (2 * L + 0))))
    have hΔr : Represents O (C.laplacian B Λ) fun c => Q (R c) + R (Q c) + Z (W (Z c)) :=
      ((hQr.comp hQ hRr hR hX hO hOX).add hm₁ (hRr.comp hR hQr hQ hX hO hOX) hm₂ hX hO
        hOX).add (hm₁.add hm₂) hrest hrests hX hO hOX
    have hθo : IsOfOrder 0 (cutMul (V := V) θ) := hθ.isOfOrder_cutMul
    have hQR : IsOfOrder (max ((kQ : ℤ) + kR) (2 * L : ℕ)) fun c => Q (R c) + R (Q c) :=
      ((hQo.comp hRo).mono (by omega)).add ((hRo.comp hQo).mono (by omega))
    have hZWZ : IsOfOrder (max ((kQ : ℤ) + kR) (2 * L : ℕ)) fun c => Z (W (Z c)) :=
      (hZo.comp (hWo.comp hZo)).mono (by omega)
    have hΔo : IsOfOrder (max ((kQ : ℤ) + kR) (2 * L : ℕ))
        fun c => Q (R c) + R (Q c) + Z (W (Z c)) := hQR.add hZWZ
    have hΔl : IsPseudoLocalInCube fun c => Q (R c) + R (Q c) + Z (W (Z c)) :=
      ((hQl.comp hQo hRl hRo).add (hQo.comp hRo) (hRl.comp hRo hQl hQo) (hRo.comp hQo)).add hQR
        (hZl.comp hZo (hWl.comp hWo hZl hZo) (hWo.comp hZo)) hZWZ
    -- the smoothing differences
    have hA₁ := ((hQπ.isSmoothing_cutMul_sub hQr (hQo.comp hπo) hQo (hQl.comp hQo hπl hπo) hQl
      hO hcube hθ hθO).of_comp_right (hψo.comp (hRo.comp (hG.comp huo))))
    have hA₂ := (hQl θ ψ hθ hψ hψθ).1.of_comp_right (hRo.comp (hG.comp huo))
    have hA₃ := IsSmoothing.of_comp_left (hθo.comp (hπo.comp (hRo.comp hG))) <|
      IsSmoothing.of_comp_left hπo ((hQl.comp hQo hπl hπo φ ψ hφ hψ hψφ).2)
    have hA₄ := ((hπR.isSmoothing_cutMul_sub hRr (hπo.comp hRo) hRo (hπl.comp hπo hRl hRo) hRl
      hO hcube hθ hθO).of_comp_right (hG.comp (hQo.comp huo)))
    have hA₅ := (hRl θ ψ hθ hψ hψθ).1.of_comp_right (hG.comp (hQo.comp huo))
    have hA₆ := IsSmoothing.of_comp_left (hθo.comp hRo) (hcQ.of_comp_right huo)
    have hA₇ := (hRl θ ψ hθ hψ hψθ).1.of_comp_right (hQo.comp (hG.comp huo))
    have hA₈ := (hΔr.isSmoothing_cutMul_sub hPΔ hΔo hPo hΔl hPl hO hcube hθ
      hθO).of_comp_right (hG.comp huo)
    have hA₉ := (IsSmoothing.of_comp_left hθo hS).of_comp_right (hG.comp huo)
    have hA₁₀ := (hZl.comp hZo hWl hWo θ ψ hθ hψ hψθ).1.of_comp_right
      (hZo.comp (hG.comp huo))
    have hA₁₁ := IsSmoothing.of_comp_left (hθo.comp (hZo.comp hWo)) (hcπ.of_comp_right huo)
    have hθK : IsSmoothing fun c => cutMul θ (K c) := by
      refine ((((((((((hA₂.sub hA₁).add hA₃).sub hA₄).sub hA₅).add hA₆).add hA₇).sub hA₈).add
        hA₉).add hA₁₀).sub hA₁₁).congr fun c hc => ?_
      have hu := fu hc
      have hGu := fG hu
      have hQu := fQ hu
      have hd : HasFiniteOrder (Q (π (cutMul φ c)) - cutMul ψ (Q (π (cutMul φ c)))) :=
        hQu.sub (fψ hQu)
      have eT1 : cutMul θ (Q (H₁ (u c))) = cutMul θ (Q (π (cutMul ψ (R (G (u c)))))) := by
        simp only [H₁]
        rw [hψu c hc, hπu c hc]
      have hπQu : π (Q (u c)) = Q (u c) :=
        ((hπr.comp hπs hQπ hQ hX hO hOX).congr fun f hf _ x hx =>
          (C.bundle_diff hf.contDiffOn (hOX hx)).symm).cutMul_right_eq hQπ
            (hπo.comp (hQo.comp hπo)) (hQo.comp hπo) hφ hφO hc
      have eT2 : cutMul θ (H₁ (Q (u c))) = cutMul θ (π (R (G (Q (u c))))) -
          cutMul θ (π (R (G (π (Q (π (cutMul φ c)) - cutMul ψ (Q (π (cutMul φ c)))))))) := by
        have e1 : π (cutMul ψ (Q (u c))) =
            Q (u c) - π (Q (π (cutMul φ c)) - cutMul ψ (Q (π (cutMul φ c)))) := by
          rw [hπo.map_sub hQu (fψ hQu)]
          show _ = Q (u c) - (π (Q (u c)) - π (cutMul ψ (Q (u c))))
          rw [hπQu, sub_sub_cancel]
        simp only [H₁]
        rw [hπc ψ hψ _ (fR (fG (fπ (fψ hQu)))),
          hψθ |> fun h => IsOneNear.cutMul_cutMul' hψ hθ h (fπ (fR (fG (fπ (fψ hQu))))), e1,
          hG.map_sub hQu (fπ hd), hRo.map_sub (fG hQu) (fG (fπ hd)),
          hπo.map_sub (fR (fG hQu)) (fR (fG (fπ hd))),
          hθo.map_sub (fπ (fR (fG hQu))) (fπ (fR (fG (fπ hd))))]
      have eA₆ : cutMul θ (R (cutMul ψ (Q (G (u c))) - cutMul ψ (G (Q (u c))))) =
          cutMul θ (R (cutMul ψ (Q (G (u c))))) - cutMul θ (R (cutMul ψ (G (Q (u c))))) := by
        rw [hRo.map_sub (fψ (fQ hGu)) (fψ (fG hQu)),
          hθo.map_sub (fR (fψ (fQ hGu))) (fR (fψ (fG hQu)))]
      have hPG : cutMul θ (P.apply (G (u c))) = cutMul θ (u c) - cutMul θ (S (G (u c))) := by
        rw [← hθo.map_sub hu ((hS 0).hasFiniteOrder hGu), ← eq_sub_of_add_eq (hDG _ hu)]
      have eZ : cutMul ψ (Z (G (u c))) =
          -(cutMul ψ (π (G (u c))) - cutMul ψ (G (π (u c)))) := by
        simp only [Z]
        rw [hψo.map_sub hGu (fπ hGu), hπu c hc, neg_sub]
      have hΔG : cutMul θ (Q (R (G (u c))) + R (Q (G (u c))) + Z (W (Z (G (u c))))) =
          cutMul θ (Q (R (G (u c)))) + cutMul θ (R (Q (G (u c)))) +
            cutMul θ (Z (W (Z (G (u c))))) := by
        rw [hθo.map_add _ _ (hQR.hasFiniteOrder hGu) (hZWZ.hasFiniteOrder hGu),
          hθo.map_add _ _ (fQ (fR hGu)) (fR (fQ hGu))]
      have hzc : HasFiniteOrder (cutMul ψ (π (G (u c))) - cutMul ψ (G (π (u c)))) :=
        (fψ (fπ hGu)).sub (fψ (fG (fπ hu)))
      dsimp only
      rw [eA₆, hΔG, hPG, eZ, hWo.map_neg hzc, hZo.map_neg (hWo.hasFiniteOrder hzc),
        hθo.map_neg (hZo.hasFiniteOrder (hWo.hasFiniteOrder hzc)),
        show K c = u c - Q (H₁ (u c)) - H₁ (Q (u c)) from rfl,
        hθo.map_sub (hu.sub (fQ (fH₁ hu))) (fH₁ hQu), hθo.map_sub hu (fQ (fH₁ hu)), eT1, eT2]
      abel
    -- pseudo-locality removes the cut-off, degree minus one keeps the homotopy
    let X : ((ι → ℤ) → V) → (ι → ℤ) → V := fun c => π c - Q (H₁ (π c)) - H₁ (Q (π c))
    set m₁ : ℤ := max 0 ((0 + 0 + -(P.order : ℤ) + kR + 0 + 0) + kQ)
    have hX₁ := (hQo.comp (hH₁o.comp hπo)).mono (show _ ≤ m₁ by simp only [m₁]; omega)
    have hX₂ := (hH₁o.comp (hQo.comp hπo)).mono (show _ ≤ m₁ by simp only [m₁]; omega)
    have hX₀ := hπo.mono (show (0 : ℤ) ≤ m₁ from le_max_left _ _)
    have hXl : IsPseudoLocalInCube X := by
      refine ((hπl.add hX₀ ((hQl.comp hQo (hH₁l.comp hH₁o hπl hπo) (hH₁o.comp hπo)).neg hX₁)
        hX₁.neg).add (hX₀.add hX₁.neg) ((hH₁l.comp hH₁o (hQl.comp hQo hπl hπo)
          (hQo.comp hπo)).neg hX₂) hX₂.neg).congr fun c _ => ?_
      simp only [X, sub_eq_add_neg]
    have hK : IsSmoothing K := ((hXl φ θ hφ hθ hθφ).2.add hθK).congr fun c _ =>
      (sub_add_cancel (K c) _).symm
    have hsum : IsSmoothing fun c => ∑ q ∈ C.degrees, e q (K (e q c)) := fun d =>
      IsOfOrder.finsetSum fun q _ =>
        (IsSmoothing.of_comp_left (heo q) (hK.of_comp_right (heo q))) d
    refine hsum.congr fun c hc => ?_
    show u c - Q (H (u c)) - H (Q (u c)) = _
    have hu := fu hc
    have hw : ∀ q, u (e q c) = e q (u c) := fun q => by
      simp only [u]
      rw [← heθ _ _ hφ c hc, hπe hφ hφO q c hc]
    have hself : ∀ q c', e q (e q c') = e q c' := fun q c' => (hee q q c').trans (if_pos rfl)
    have hout : ∀ q, q ∉ C.degrees → ∀ c', e q c' = 0 := fun q hq c' => by
      funext n
      simp [e, componentMap, C.proj_eq_zero q hq]
    have eQH : ∀ p, Q (e p (H₁ (e (p + 1) (u c)))) =
        e (p + 1) (Q (H₁ (e (p + 1) (u c)))) := fun p => by
      rw [hH₁π _ (fe hu), hQe p _ (fπ (fY (fe hu)))]
    let F : ℤ → (ι → ℤ) → V := fun q => e q (Q (H₁ (e q (u c))))
    have h1 : Q (H (u c)) = ∑ q ∈ C.degrees, F q := by
      rw [hHsum, hQo.map_sum fun p _ => fe (fH₁ (fe hu)), Finset.sum_congr rfl fun p _ => eQH p]
      have hzero : ∀ q, (q - 1 ∉ C.degrees ∨ q ∉ C.degrees) → F q = 0 := fun q hq => by
        rcases hq with hq | hq
        · have := eQH (q - 1)
          rw [sub_add_cancel, hout _ hq, hQo.map_zero] at this
          exact this.symm
        · exact hout _ hq _
      show ∑ p ∈ C.degrees, F (p + 1) = _
      rw [← Finset.sum_image (g := fun p : ℤ => p + 1) fun x _ y _ h => by simpa using h]
      rw [Finset.sum_subset (Finset.subset_union_left (s₂ := C.degrees)) fun q _ hq => hzero q
        (Or.inl fun h => hq (Finset.mem_image.2 ⟨q - 1, h, sub_add_cancel q 1⟩))]
      exact (Finset.sum_subset Finset.subset_union_right fun q _ hq => hzero q (Or.inr hq)).symm
    have h2 : H (Q (u c)) = ∑ q ∈ C.degrees, e q (H₁ (Q (e q (u c)))) := by
      rw [hHsum]
      refine Finset.sum_congr rfl fun q _ => congrArg (fun z => e q (H₁ z)) ?_
      conv_lhs => rw [← hψu c hc, ← hQe q _ hu, hψu c hc]
    have h3 : u c = ∑ q ∈ C.degrees, e q (e q (u c)) := by
      simp only [hself]
      funext n
      simp [e, componentMap, Finset.sum_apply, C.sum_proj]
    rw [h1, h2]
    conv_lhs => arg 1; arg 1; rw [h3]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    show _ = e q (u (e q c) - Q (H₁ (u (e q c))) - H₁ (Q (u (e q c))))
    rw [hw, (heo q).map_sub ((fe hu).sub (fQ (fH₁ (fe hu)))) (fH₁ (fQ (fe hu))),
      (heo q).map_sub (fe hu) (fQ (fH₁ (fe hu)))]

end SymbolComplex

end EllipticTorus
