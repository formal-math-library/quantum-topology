/-
Isotopies give plus equivalences on the sets of generators of a label that short steps keep.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.PlusIsotopy
import Canon.Lemmas.FloerAnalysis.ISO.FourMoves

/-!
# Plus equivalence on labelled generators along isotopies

A label chooses tuples of points for every two systems of circles on one pointed surface, as a
Spin^c structure of the manifold does by the classes of the tuples.  Let classes of discs keep a
label, and let the triangles through the top crossings of short steps keep it, whichever system
moves.  Then isotopic admissible diagrams on the surface are plus equivalent on the generators
with the label, given the theorem on triangles, the computations in bands and the ends in every
multiplicity (Ozsváth and Szabó, Theorem 7.3).

## Main definitions

* `FloerAnalysis.FlavourLevels.IsStepLabel D L`: the hypotheses on a label.

## Main results

* `FloerAnalysis.FlavourLevels.IsClassClosed.dual`: interchanging the families keeps closed sets.
* `FloerAnalysis.FlavourLevels.arePlusEquivalentOn_of_witnessedMove`: one system moves.
* `FloerAnalysis.FlavourLevels.IsStepLabel.arePlusEquivalentOn_of_isotopy`: isotopies.
* `FloerAnalysis.FlavourLevels.IsStepLabel.arePlusEquivalentOn_of_familyIsotopy`: isotopic pairs
  of systems.
* `FloerAnalysis.FlavourLevels.arePlusEquivalentOn_carried`: a diagram carried to a surface.
* `FloerAnalysis.FlavourLevels.IsStepLabel.arePlusEquivalentOn_of_isIsotopic`: isotopies carried
  by a biholomorphism.
* `FloerAnalysis.FlavourLevels.arePlusEquivalent_of_isIsotopic`: all generators.
-/

open Set Function Filter Topology Manifold3 HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.FlavourLevels

open Isotopy

/-- Interchanging the families keeps sets closed under classes. -/
theorem IsClassClosed.dual {D : PointedDiagram} {S : Set D.Generator} (h : IsClassClosed D S) :
    IsClassClosed (Duality.dual D) (Duality.dualGenerator D ⁻¹' S) :=
  fun x y ⟨φ⟩ =>
    (h (Duality.dualGenerator D y) (Duality.dualGenerator D x) ⟨Duality.classEquiv.symm φ⟩).symm

variable
  (htri : ∀ (M : MultiDiagram 4) (Δ : MultiAnalyticData M) (u : Finset M.Surface),
    M.IsAdmissible → (∀ p ∈ u, p ∉ ⋃ i, ⋃ c, range (M.curve i c)) →
    (∀ φ, M.IsMultiPeriodicDomain φ → ∑ p ∈ u, φ p = 0) →
    Δ.HoldsForGenericPaths fun J =>
      Δ.HoldsForGenericTriangleFamilies J fun K _ => HS.TriangleFacts M u J K)
  (hbands : ∀ (D : PointedDiagram) (z : Finset D.Surface) (Q : Set D.Surface)
    (G : Fin D.d → ℝ × ℝ → D.Surface) (r φ η₀ : ℝ), 0 < r → r < 1 → 0 < η₀ →
    Real.sin φ ≠ 0 → (∀ p ∈ z, p ∉ circleSet D.lower) →
    ∀ h : ∀ η ∈ Ioo 0 η₀, IsBandModel D (z : Set D.Surface) Q G
        ![0, (r, 0), (η * Real.cos φ, -(η * Real.sin φ))],
      ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ hη : η ∈ Ioo 0 η₀, BandComputations (h η hη))
  (hends : HasLevelEnds)

include htri hbands hends in
/-- **One system moves.**  Tuples chosen for each system of upper circles, closed under classes,
depending on the circles as sets and respected by short steps, give plus equivalent sets at the
two ends of a witnessed move. -/
theorem arePlusEquivalentOn_of_witnessedMove {D : PointedDiagram} (hk : D.k = 1)
    {ℓ : (Fin D.d → Circle → D.Surface) → Set (SymmetricProductSpace D.Surface D.d)}
    (hclosed : ∀ s (hs : IsDiagramFamily D s) (hx : CurveFamily.Crosses D.lower s),
      IsClassClosed (withCircles (isDiagramFamily_lower D) hs hx) (Subtype.val ⁻¹' ℓ s))
    (hrange : ∀ s s', range (range ∘ s') = range (range ∘ s) → ℓ s' = ℓ s)
    (hresp : ∀ s s', IsDiagramFamily D s → IsDiagramFamily D s' →
      CurveFamily.Crosses D.lower s → CurveFamily.Crosses D.lower s' →
        RespectsSteps D D.lower s s' (ℓ s) (ℓ s'))
    {c c' : Fin D.d → Circle → D.Surface} (hc : IsDiagramFamily D c) (hc' : IsDiagramFamily D c')
    (hx : CurveFamily.Crosses D.lower c) (hx' : CurveFamily.Crosses D.lower c')
    (h : IsWitnessedMove D (↑(∅ : Finset D.Surface)) D.lower c c') :
    ArePlusEquivalentOn (withCircles (isDiagramFamily_lower D) hc hx) (Subtype.val ⁻¹' ℓ c)
      (withCircles (isDiagramFamily_lower D) hc' hx') (Subtype.val ⁻¹' ℓ c') := by
  refine rel_of_witnessedMove (T := fun c₀ c₁ => ∀ (h₀ : IsDiagramFamily D c₀)
      (x₀ : CurveFamily.Crosses D.lower c₀) (h₁ : IsDiagramFamily D c₁)
      (x₁ : CurveFamily.Crosses D.lower c₁),
      ArePlusEquivalentOn (withCircles (isDiagramFamily_lower D) h₀ x₀) (Subtype.val ⁻¹' ℓ c₀)
        (withCircles (isDiagramFamily_lower D) h₁ x₁) (Subtype.val ⁻¹' ℓ c₁))
    (fun c₀ c₁ _ _ _ _ hw _ hr h₀ x₀ h₁ x₁ => ?_)
    (fun c₀ c₁ c₂ hm xm h₀₁ h₁₂ h₀ x₀ h₂ x₂ =>
      (h₀₁ h₀ x₀ hm xm).trans (by simpa using hk.symm ▸ Nat.one_pos) (h₁₂ hm xm h₂ x₂))
    (fun Q c₀ c₁ G _ _ _ _ hQ hw hG e₀ e₁ hoff h₀ x₀ h₁ x₁ =>
      arePlusEquivalentOn_of_step htri hbands hends hk h₀ h₁ x₀ x₁ hQ hw hG e₀ e₁ hoff
        (hclosed c₀ h₀ x₀) (hclosed c₁ h₁ x₁) (hresp c₀ c₁ h₀ h₁ x₀ x₁)
        (hresp c₁ c₀ h₁ h₀ x₁ x₀))
    hc hc' hx hx' h hc hx hc' hx'
  obtain ⟨Q, -, hw⟩ := hw
  have hadm := isAdmissible_withCircles (isDiagramFamily_lower D) h₀ x₀ hw
  have hcl := hclosed c₁ h₁ x₁
  rw [hrange c₀ c₁ hr] at hcl ⊢
  exact arePlusEquivalentOn_of_range_eq (isDiagramFamily_lower D) (isDiagramFamily_lower D) h₀ h₁
    x₀ x₁ rfl hr hk hadm
    (Transport.isAdmissible_map (D := withCircles (isDiagramFamily_lower D) h₀ x₀)
      (D' := withCircles (isDiagramFamily_lower D) h₁ x₁)
      (σ := Diffeomorph.refl 𝓘(ℂ) D.Surface ∞) rfl hr.symm (image_id _) hadm)
    (hclosed c₀ h₀ x₀) hcl

/-- A label of the tuples of every two systems of circles on the pointed surface of `D` that
classes of discs keep and that the triangles through the top crossings of short steps of either
system keep. -/
structure IsStepLabel (D : PointedDiagram)
    (L : (Fin D.d → Circle → D.Surface) → (Fin D.d → Circle → D.Surface) →
      Set (SymmetricProductSpace D.Surface D.d)) : Prop where
  /-- Classes of discs keep the label. -/
  closed : ∀ {a c} (ha : IsDiagramFamily D a) (hc : IsDiagramFamily D c)
    (hx : CurveFamily.Crosses a c), IsClassClosed (withCircles ha hc hx) (Subtype.val ⁻¹' L a c)
  /-- The label depends only on the circles as sets. -/
  of_range_eq : ∀ {a a' c c'}, range (range ∘ a') = range (range ∘ a) →
    range (range ∘ c') = range (range ∘ c) → L a' c' = L a c
  /-- Short steps of the second system keep the label. -/
  upper : ∀ {a c c'}, IsDiagramFamily D a → IsDiagramFamily D c → IsDiagramFamily D c' →
    CurveFamily.Crosses a c → CurveFamily.Crosses a c' → RespectsSteps D a c c' (L a c) (L a c')
  /-- Short steps of the first system keep the label. -/
  lower : ∀ {a c c'}, IsDiagramFamily D a → IsDiagramFamily D c → IsDiagramFamily D c' →
    CurveFamily.Crosses a c → CurveFamily.Crosses a c' → RespectsSteps D a c c' (L c a) (L c' a)

include htri hbands hends in
/-- **Isotopic admissible diagrams on one surface are plus equivalent on a label** that short
steps keep. -/
theorem IsStepLabel.arePlusEquivalentOn_of_isotopy {D : PointedDiagram} (hk : D.k = 1)
    (hD : D.IsAdmissible)
    {L : (Fin D.d → Circle → D.Surface) → (Fin D.d → Circle → D.Surface) →
      Set (SymmetricProductSpace D.Surface D.d)}
    (hL : IsStepLabel D L) {a₁ c₁ : Fin D.d → Circle → D.Surface} (ha₁ : IsDiagramFamily D a₁)
    (hc₁ : IsDiagramFamily D c₁) (hx₁ : CurveFamily.Crosses a₁ c₁)
    (hD₁ : (withCircles ha₁ hc₁ hx₁).IsAdmissible)
    (Ha : IsSmoothCircleIsotopy (range D.w) D.lower a₁)
    (Hc : IsSmoothCircleIsotopy (range D.w) D.upper c₁) :
    ArePlusEquivalentOn D (Subtype.val ⁻¹' L D.lower D.upper) (withCircles ha₁ hc₁ hx₁)
      (Subtype.val ⁻¹' L a₁ c₁) := by
  obtain ⟨a', c', ha', hc', hx₁', hx₂, hx₃, M₁, M₂, M₃, M₄⟩ :=
    exists_witnessed_segments hD (↑(∅ : Finset D.Surface) : Set D.Surface).toFinite (by simp)
      ha₁ hc₁ hx₁ hD₁ (by simpa using Ha) (by simpa using Hc)
  have hpos : 0 < D.k := hk ▸ Nat.one_pos
  -- a move of the second system, and one of the first
  have up : ∀ {a s t : Fin D.d → Circle → D.Surface} (ha : IsDiagramFamily D a)
      (hs : IsDiagramFamily D s) (ht : IsDiagramFamily D t) (xs : CurveFamily.Crosses a s)
      (xt : CurveFamily.Crosses a t), IsWitnessedMove D (↑(∅ : Finset D.Surface)) a s t →
      ArePlusEquivalentOn (withCircles ha hs xs) (Subtype.val ⁻¹' L a s) (withCircles ha ht xt)
        (Subtype.val ⁻¹' L a t) := fun {a s t} ha hs ht xs xt hm =>
    arePlusEquivalentOn_of_witnessedMove htri hbands hends (D := withCircles ha hs xs) hk
      (ℓ := fun r => L a r) (fun r hr hxr => hL.closed ha ⟨hr.1, hr.2, hr.3, hr.4⟩ hxr)
      (fun _ _ hr => hL.of_range_eq rfl hr)
      (fun r r' hr hr' hxr hxr' => hL.upper ha ⟨hr.1, hr.2, hr.3, hr.4⟩
        ⟨hr'.1, hr'.2, hr'.3, hr'.4⟩ hxr hxr')
      ⟨hs.1, hs.2, hs.3, hs.4⟩ ⟨ht.1, ht.2, ht.3, ht.4⟩ xs xt hm
  have down : ∀ {a s t : Fin D.d → Circle → D.Surface} (ha : IsDiagramFamily D a)
      (hs : IsDiagramFamily D s) (ht : IsDiagramFamily D t) (xs : CurveFamily.Crosses s a)
      (xt : CurveFamily.Crosses t a), IsWitnessedMove D (↑(∅ : Finset D.Surface)) a s t →
      ArePlusEquivalentOn (withCircles hs ha xs) (Subtype.val ⁻¹' L s a) (withCircles ht ha xt)
        (Subtype.val ⁻¹' L t a) := fun {a s t} ha hs ht xs xt hm =>
    ArePlusEquivalentOn.of_dual (D := withCircles hs ha xs) (D' := withCircles ht ha xt)
      (arePlusEquivalentOn_of_witnessedMove htri hbands hends
        (D := Duality.dual (withCircles hs ha xs)) hk (ℓ := fun r => L r a)
        (fun r hr hxr => (hL.closed ⟨hr.1, hr.2, hr.3, hr.4⟩ ha (crosses_swap hxr)).dual)
        (fun _ _ hr => hL.of_range_eq hr rfl)
        (fun r r' hr hr' hxr hxr' => hL.lower ha ⟨hr.1, hr.2, hr.3, hr.4⟩
          ⟨hr'.1, hr'.2, hr'.3, hr'.4⟩ hxr hxr')
        ⟨hs.1, hs.2, hs.3, hs.4⟩ ⟨ht.1, ht.2, ht.3, ht.4⟩ (crosses_swap xs) (crosses_swap xt) hm)
  have h₁ := down (isDiagramFamily_upper D) (isDiagramFamily_lower D) ha' D.transverse hx₁' M₁
  have h₂ := up ha' (isDiagramFamily_upper D) hc' hx₁' hx₂ M₂
  have h₃ := down hc' ha' ha₁ hx₂ hx₃ M₃
  have h₄ := up ha₁ hc' hc₁ hx₃ hx₁ M₄
  exact ArePlusEquivalentOn.trans (D' := withCircles ha₁ hc' hx₃) hpos
    (ArePlusEquivalentOn.trans (D' := withCircles ha' hc' hx₂) hpos
      (ArePlusEquivalentOn.trans (D' := withCircles ha' (isDiagramFamily_upper D) hx₁') hpos h₁ h₂)
      h₃) h₄

/-- The trivial label has every tuple. -/
theorem isStepLabel_univ (D : PointedDiagram) : IsStepLabel D fun _ _ => univ where
  closed _ _ _ := fun _ _ _ => iff_of_true trivial trivial
  of_range_eq _ _ := rfl
  upper _ _ _ _ _ := respectsSteps_univ D _ _ _
  lower _ _ _ _ _ := respectsSteps_univ D _ _ _

/-- A label serves every diagram on the pointed surface. -/
theorem IsStepLabel.onSurface {D : PointedDiagram}
    {L : (Fin D.d → Circle → D.Surface) → (Fin D.d → Circle → D.Surface) →
      Set (SymmetricProductSpace D.Surface D.d)}
    (hL : IsStepLabel D L) {a c : Fin D.d → Circle → D.Surface} (ha : IsDiagramFamily D a)
    (hc : IsDiagramFamily D c) (hx : CurveFamily.Crosses a c) :
    IsStepLabel (withCircles ha hc hx) L where
  closed {_ _} hs ht hst := hL.closed ⟨hs.1, hs.2, hs.3, hs.4⟩ ⟨ht.1, ht.2, ht.3, ht.4⟩ hst
  of_range_eq := hL.of_range_eq
  upper {_ _ _} hr hs ht hrs hrt :=
    hL.upper ⟨hr.1, hr.2, hr.3, hr.4⟩ ⟨hs.1, hs.2, hs.3, hs.4⟩ ⟨ht.1, ht.2, ht.3, ht.4⟩ hrs hrt
  lower {_ _ _} hr hs ht hrs hrt :=
    hL.lower ⟨hr.1, hr.2, hr.3, hr.4⟩ ⟨hs.1, hs.2, hs.3, hs.4⟩ ⟨ht.1, ht.2, ht.3, ht.4⟩ hrs hrt

/-- The label read with the two systems interchanged is a label. -/
theorem IsStepLabel.swap {D : PointedDiagram}
    {L : (Fin D.d → Circle → D.Surface) → (Fin D.d → Circle → D.Surface) →
      Set (SymmetricProductSpace D.Surface D.d)}
    (hL : IsStepLabel D L) : IsStepLabel D fun a c => L c a where
  closed ha hc hx := (hL.closed hc ha (crosses_swap hx)).dual
  of_range_eq ha hc := hL.of_range_eq hc ha
  upper := hL.lower
  lower := hL.upper

include htri hbands hends in
/-- **Isotopic pairs of systems on one surface are plus equivalent on a label.** -/
theorem IsStepLabel.arePlusEquivalentOn_of_familyIsotopy {D : PointedDiagram} (hk : D.k = 1)
    {L : (Fin D.d → Circle → D.Surface) → (Fin D.d → Circle → D.Surface) →
      Set (SymmetricProductSpace D.Surface D.d)}
    (hL : IsStepLabel D L) {a c a₁ c₁ : Fin D.d → Circle → D.Surface}
    (ha : IsDiagramFamily D a) (hc : IsDiagramFamily D c) (hx : CurveFamily.Crosses a c)
    (hD : (Isotopy.withCircles ha hc hx).IsAdmissible)
    (ha₁ : IsDiagramFamily D a₁) (hc₁ : IsDiagramFamily D c₁)
    (hx₁ : CurveFamily.Crosses a₁ c₁) (hD₁ : (Isotopy.withCircles ha₁ hc₁ hx₁).IsAdmissible)
    (Ha : IsSmoothCircleIsotopy (range D.w) a a₁) (Hc : IsSmoothCircleIsotopy (range D.w) c c₁) :
    ArePlusEquivalentOn (Isotopy.withCircles ha hc hx) (Subtype.val ⁻¹' L a c)
      (Isotopy.withCircles ha₁ hc₁ hx₁) (Subtype.val ⁻¹' L a₁ c₁) :=
  IsStepLabel.arePlusEquivalentOn_of_isotopy htri hbands hends
    (D := Isotopy.withCircles ha hc hx) hk hD (hL.onSurface ha hc hx)
    ⟨ha₁.1, ha₁.2, ha₁.3, ha₁.4⟩ ⟨hc₁.1, hc₁.2, hc₁.3, hc₁.4⟩ hx₁ hD₁ Ha Hc

/-- The circles of `γ` carried to another pointed surface by a biholomorphism, renumbered. -/
abbrev carried {D D' : PointedDiagram} (e : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D'.Surface)
    (h : D.d = D'.d) (γ : Fin D.d → Circle → D.Surface) : Fin D'.d → Circle → D'.Surface :=
  fun i => e ∘ γ (Fin.cast h.symm i)

variable {D D' : PointedDiagram} (e : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D'.Surface)
  (hw : e '' range D.w = range D'.w) (hd : D.d = D'.d)

omit hw in
/-- Carried circles are the images. -/
theorem range_carried (γ : Fin D.d → Circle → D.Surface) :
    range (fun i => range (e ∘ γ i)) = range (range ∘ carried e hd γ) :=
  ((finCongr hd.symm).surjective.range_comp fun i => range (e ∘ γ i)).symm

include hw in
/-- Carried circles of a diagram family are one. -/
theorem isDiagramFamily_carried {γ : Fin D.d → Circle → D.Surface} (hγ : IsDiagramFamily D γ) :
    IsDiagramFamily D' (carried e hd γ) := by
  have hset : circleSet (carried e hd γ) = e '' circleSet γ := by
    rw [circleSet, circleSet, image_iUnion, ← sUnion_range, ← sUnion_range]
    refine congrArg sUnion ?_
    rw [show (fun i => range (carried e hd γ i)) = range ∘ carried e hd γ from rfl,
      ← range_carried e hd γ]
    exact congrArg range (funext fun i => range_comp _ _)
  have hinj : Function.Injective ⇑e := e.injective
  refine ⟨fun i => (hγ.isSmoothEmbedding _).diffeomorph_comp (Transport.realMap e), fun i j hij => ?_,
    fun k hk => ?_, fun p hp => ?_⟩
  · simp only [range_comp]
    exact disjoint_image_of_injective e.injective
      (hγ.disjoint fun h => hij (Fin.cast_injective _ h))
  · obtain ⟨q, ⟨l, rfl⟩, hq⟩ := hw.ge (mem_range_self k)
    rw [hset, ← hq, hinj.mem_set_image] at hk
    exact hγ.w_notMem l hk
  · obtain ⟨q, rfl⟩ := e.surjective p
    change e q ∉ circleSet (carried e hd γ) at hp
    show ∃! k, D'.w k ∈ connectedComponentIn (circleSet (carried e hd γ))ᶜ (e q)
    rw [hset, hinj.mem_set_image] at hp
    have himg : connectedComponentIn (circleSet (carried e hd γ))ᶜ (e q) =
        e '' connectedComponentIn (circleSet γ)ᶜ q := by
      rw [hset, ← image_compl_eq (show Function.Bijective ⇑e from e.toEquiv.bijective)]
      exact (e.toHomeomorph.image_connectedComponentIn hp).symm
    obtain ⟨l, hl, huniq⟩ := hγ.component q hp
    obtain ⟨k, hk⟩ := hw.subset (mem_image_of_mem e (mem_range_self l))
    refine ⟨k, ?_, fun k' hk' => D'.w_injective ?_⟩
    · show D'.w k ∈ connectedComponentIn (circleSet (carried e hd γ))ᶜ (e q)
      rw [himg, hk]
      exact mem_image_of_mem e hl
    obtain ⟨q', ⟨l', rfl⟩, hq'⟩ := hw.ge (mem_range_self k')
    rw [himg, ← hq', hinj.mem_set_image] at hk'
    rw [hk, ← hq', huniq l' hk']

omit hw in
/-- Carried circles cross as the circles do. -/
theorem crosses_carried : CurveFamily.Crosses (carried e hd D.lower) (carried e hd D.upper) :=
  fun _ _ => MOV.crosses_comp (Transport.realMap e)
    (fun i => (D.lower_isSmoothEmbedding i).contMDiff)
    (fun j => (D.upper_isSmoothEmbedding j).contMDiff) D.transverse _ _

include hw in
/-- The carried diagram of an admissible diagram is admissible. -/
theorem isAdmissible_carried (hD : D.IsAdmissible) :
    (withCircles (isDiagramFamily_carried e hw hd (isDiagramFamily_lower D))
      (isDiagramFamily_carried e hw hd (isDiagramFamily_upper D))
      (crosses_carried e hd)).IsAdmissible :=
  Transport.isAdmissible_map (σ := e) (range_carried e hd D.lower) (range_carried e hd D.upper)
    hw hD

/-- The generators whose carried tuple has a given tuple label. -/
def carriedSet (V : Set (SymmetricProductSpace D'.Surface D'.d)) : Set D.Generator :=
  {x | ∀ q : Fin D.d → D.Surface, x.1 = SymmetricProductSpace.mk q →
    SymmetricProductSpace.mk (fun i => e (q (Fin.cast hd.symm i))) ∈ V}

omit hw in
/-- Every generator is carried to all tuples. -/
@[simp]
theorem carriedSet_univ : carriedSet e hd univ = univ :=
  eq_univ_of_forall fun _ _ _ => trivial

include hw in
/-- **A diagram is plus equivalent to the carried one** on corresponding closed sets. -/
theorem arePlusEquivalentOn_carried (hk : D.k = 1) (hD : D.IsAdmissible)
    {V : Set (SymmetricProductSpace D'.Surface D'.d)}
    (hS : IsClassClosed D (carriedSet e hd V))
    (hS' : IsClassClosed (withCircles (isDiagramFamily_carried e hw hd (isDiagramFamily_lower D))
      (isDiagramFamily_carried e hw hd (isDiagramFamily_upper D)) (crosses_carried e hd))
      (Subtype.val ⁻¹' V)) :
    ArePlusEquivalentOn D (carriedSet e hd V)
      (withCircles (isDiagramFamily_carried e hw hd (isDiagramFamily_lower D))
        (isDiagramFamily_carried e hw hd (isDiagramFamily_upper D)) (crosses_carried e hd))
      (Subtype.val ⁻¹' V) := by
  refine arePlusEquivalentOn_of_biholomorphism (σ := e) (D' := withCircles
      (isDiagramFamily_carried e hw hd (isDiagramFamily_lower D))
      (isDiagramFamily_carried e hw hd (isDiagramFamily_upper D)) (crosses_carried e hd))
    (arePlusEquivalentOn_refl hk hS (hasDomainAntichain_of_isAdmissible hD _))
    (arePlusEquivalentOn_refl (D := withCircles
        (isDiagramFamily_carried e hw hd (isDiagramFamily_lower D))
        (isDiagramFamily_carried e hw hd (isDiagramFamily_upper D)) (crosses_carried e hd))
      ((k_eq_of_image_range_eq e.injective hw).trans hk) hS'
      (hasDomainAntichain_of_isAdmissible (isAdmissible_carried e hw hd hD) _))
    (range_carried e hd D.lower) (range_carried e hd D.upper) hw hk fun _ x y q hx hy => ?_
  refine ⟨fun h => ?_, fun h q' hq' => ?_⟩
  · show y.1 ∈ V
    rw [hy]
    exact h q hx
  · obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 (hq'.symm.trans hx)
    have : (SymmetricProductSpace.mk fun i => e (q' (Fin.cast hd.symm i))) =
        SymmetricProductSpace.mk (S := D'.Surface) (d := D'.d)
          fun i => e (q (Fin.cast hd.symm i)) :=
      (SymmetricProductSpace.mk_eq_mk_iff _ _).2
        ⟨((finCongr hd.symm).trans σ).trans (finCongr hd), funext fun i => by simp [hσ]⟩
    rw [this, ← hy]
    exact h

include htri hbands hends hw in
/-- **Isotopic admissible diagrams are plus equivalent on a label** of the surface of the
second that short steps keep. -/
theorem IsStepLabel.arePlusEquivalentOn_of_isIsotopic (hk : D.k = 1) (hD : D.IsAdmissible)
    (hD' : D'.IsAdmissible)
    {L : (Fin D'.d → Circle → D'.Surface) → (Fin D'.d → Circle → D'.Surface) →
      Set (SymmetricProductSpace D'.Surface D'.d)}
    (hL : IsStepLabel D' L)
    (hS : IsClassClosed D (carriedSet e hd (L (carried e hd D.lower) (carried e hd D.upper))))
    (Hl : IsSmoothCircleIsotopy (range D'.w) (fun i => e ∘ D.lower i) D'.lower)
    (Hu : IsSmoothCircleIsotopy (range D'.w) (fun i => e ∘ D.upper i) D'.upper) :
    ArePlusEquivalentOn D (carriedSet e hd (L (carried e hd D.lower) (carried e hd D.upper))) D'
      (Subtype.val ⁻¹' L D'.lower D'.upper) := by
  have hk' : D'.k = 1 := (k_eq_of_image_range_eq e.injective hw).trans hk
  refine (arePlusEquivalentOn_carried e hw hd hk hD hS
    (hL.closed _ _ (crosses_carried e hd))).trans (hk'.symm ▸ Nat.one_pos) ?_
  exact (hL.arePlusEquivalentOn_of_isotopy htri hbands hends hk' hD'
    (isDiagramFamily_carried e hw hd (isDiagramFamily_lower D))
    (isDiagramFamily_carried e hw hd (isDiagramFamily_upper D)) (crosses_carried e hd)
    (isAdmissible_carried e hw hd hD) (isSmoothCircleIsotopy_symm_cast Hl hd)
    (isSmoothCircleIsotopy_symm_cast Hu hd)).symm

include htri hbands hends in
/-- **Isotopic admissible diagrams with one basepoint are plus equivalent.** -/
theorem arePlusEquivalent_of_isIsotopic (hk : D.k = 1) (hD : D.IsAdmissible)
    (hD' : D'.IsAdmissible) (h : D.IsIsotopic ∅ D' ∅) : ArePlusEquivalent D D' := by
  obtain ⟨e, hw, -, Hl, Hu⟩ := h
  have := (isStepLabel_univ D').arePlusEquivalentOn_of_isIsotopic htri hbands hends e hw
    (MOV.d_eq_of_equiv e.toHomeomorph hw) hk hD hD'
    (by simpa using isClassClosed_univ D) (by simpa using Hl) (by simpa using Hu)
  simp only [carriedSet_univ, preimage_univ] at this
  exact this

end FloerAnalysis.FlavourLevels
