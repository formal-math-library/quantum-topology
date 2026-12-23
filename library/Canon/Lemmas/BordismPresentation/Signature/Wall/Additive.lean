/-
Additivity of the signature along a piece gluing.
-/
import Canon.Lemmas.BordismPresentation.Signature.Wall.Edge
import Canon.Lemmas.Manifold.SmallFundamentalCycle

/-!
# Additivity along a piece gluing

Let `W` and `Y` be bounding 4-manifolds glued along a piece `F` of their boundaries to `Z`.  When
every class of degree one of `F` restricts to the edge `∂F` as a class of the boundary of `W`
outside the piece does, the signatures of the halves add up, on every open and closed part of `Z`.
This holds when the outside retracts onto `F` over the edge.

## Main results

* `BordismPresentation.SignatureLayer.IsHalf.exists_isSignature_add_exactClasses`,
  `BordismPresentation.SignatureLayer.IsHalf.isSignature_add`.
* `BordismB.IsPieceGluing.isSignature_add_of_range_le`.
* `BordismB.IsPieceGluing.isSignature_add_of_retraction`.
-/

open Set Function Module TopologicalSpace AlgebraicTopology Topology BordismB
open BordismPresentation.Signature
open scoped Manifold ContDiff

noncomputable section

namespace BordismPresentation.SignatureLayer

/-- The extension by zero from an open and closed part of a cochain which is a cocycle on a set
is a cocycle on that set. -/
theorem isVanishingOn_singularCoboundary_extend {X : Type} [TopologicalSpace X] {V : Set X}
    (hV : IsClopen V) {n : ℕ} {T : Set X} {γ : singularCochain V ℝ n}
    (hγ : IsVanishingOn (singularCoboundary ℝ V ℝ n γ) (Subtype.val ⁻¹' T)) :
    IsVanishingOn (singularCoboundary ℝ X ℝ n
      (singularCochainExtend ℝ ℝ n ((ContinuousMap.id X).restrict V) γ)) T := by
  intro σ hσ
  by_cases h : ∀ t, SingularSimplex.toMap σ t ∈ V
  · obtain ⟨τ, rfl⟩ := exists_map_restrict_eq σ h
    show singularCochainMap ℝ ℝ (n + 1) ((ContinuousMap.id X).restrict V)
      (singularCoboundary ℝ X ℝ n _) τ = 0
    rw [singularCochainMap_singularCoboundary,
      singularCochainMap_singularCochainExtend (R := ℝ) n _ Subtype.val_injective]
    refine hγ τ fun t => ?_
    have ht := hσ t
    rwa [toMap_map_restrict] at ht
  · rw [singularCoboundary_apply_eq_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [singularCochainExtend_apply_of_not_exists, smul_zero]
    rintro ⟨τ, hτ⟩
    obtain ⟨t₀, ht₀⟩ := not_forall.1 h
    have hc : IsClopen (⇑(SingularSimplex.toMap σ) ⁻¹' V) :=
      hV.preimage (SingularSimplex.toMap σ).continuous
    have : PreconnectedSpace (stdSimplex ℝ (Fin (n + 1 + 1))) :=
      Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin (n + 1 + 1))).isPreconnected
    rcases isClopen_iff.1 hc with he | he
    · have ht := toMap_map_restrict V _ τ (stdSimplex.vertex 0)
      rw [hτ, SingularSimplex.toMap_δ_apply] at ht
      exact eq_empty_iff_forall_notMem.1 he _ (show _ ∈ V from ht ▸ Subtype.prop _)
    · exact ht₀ (eq_univ_iff_forall.1 he t₀)

/-- A chain each of whose simplices lies in one of two sets is a sum of a chain in each. -/
theorem exists_eq_add_of_forall_mem_pair {X : Type} [TopologicalSpace X] {A B : Set X} {n : ℕ}
    {z : singularChain X n}
    (h : ∀ τ ∈ z.support, ∃ T ∈ ({A, B} : Set (Set X)), ∀ t, SingularSimplex.toMap τ t ∈ T) :
    ∃ a ∈ singularChainsIn X A n, ∃ b ∈ singularChainsIn X B n, z = a + b := by
  classical
  refine ⟨z.filter fun τ => ∀ t, SingularSimplex.toMap τ t ∈ A,
    (mem_singularChainsIn_iff _).2 fun τ hτ => ?_,
    z.filter fun τ => ¬ ∀ t, SingularSimplex.toMap τ t ∈ A,
    (mem_singularChainsIn_iff _).2 fun τ hτ => ?_, (Finsupp.filter_add_filter_not _ _).symm⟩
  · rw [Finsupp.support_filter, Finset.mem_filter] at hτ
    exact hτ.2
  · rw [Finsupp.support_filter, Finset.mem_filter] at hτ
    obtain ⟨T, hT, hTτ⟩ := h τ hτ.1
    rcases hT with rfl | rfl
    · exact absurd hTτ hτ.2
    · exact hTτ

/-- The restriction to an open and closed part of a space of the extension of seam cocycles. -/
theorem exists_extension_of_isClopen {X : Type} [TopologicalSpace X] {V S A B : Set X}
    (hV : IsClopen V) {S' : Set V} (hS' : S' ⊆ Subtype.val ⁻¹' S)
    (hext : ∀ γ : singularCochain X ℝ 1,
      IsVanishingOn (singularCoboundary ℝ X ℝ 1 γ) (A ∩ B) →
        ∃ γ' : singularCochain X ℝ 1, IsVanishingOn (singularCoboundary ℝ X ℝ 1 γ') (S ∩ A) ∧
          ∀ c ∈ singularChainsIn X (S ∩ A ∩ B) 1, singularChainBoundary X 1 c = 0 →
            Finsupp.linearCombination ℤ γ' c = Finsupp.linearCombination ℤ γ c)
    {γ : singularCochain V ℝ 1}
    (hγ : IsVanishingOn (singularCoboundary ℝ V ℝ 1 γ)
      (Subtype.val ⁻¹' A ∩ Subtype.val ⁻¹' B)) :
    ∃ γ' : singularCochain V ℝ 1,
      IsVanishingOn (singularCoboundary ℝ V ℝ 1 γ') (S' ∩ Subtype.val ⁻¹' A) ∧
      ∀ c ∈ singularChainsIn V (S' ∩ Subtype.val ⁻¹' A ∩ Subtype.val ⁻¹' B) 1,
        singularChainBoundary V 1 c = 0 →
          Finsupp.linearCombination ℤ γ' c = Finsupp.linearCombination ℤ γ c := by
  let ι : C(V, X) := (ContinuousMap.id X).restrict V
  obtain ⟨γ₁, hγ₁, hval⟩ := hext (singularCochainExtend ℝ ℝ 1 ι γ)
    (isVanishingOn_singularCoboundary_extend hV hγ)
  refine ⟨singularCochainMap ℝ ℝ 1 ι γ₁, ?_, fun c hc hdc => ?_⟩
  · rw [← singularCochainMap_singularCoboundary]
    exact (hγ₁.singularCochainMap ℝ ι).mono fun y hy => ⟨hS' hy.1, hy.2⟩
  · rw [linearCombination_singularCochainMap_eq (R := ℝ),
      hval _ (singularChainPush_mem_singularChainsIn 1 ι (T := S ∩ A ∩ B)
        (fun y hy => ⟨⟨hS' hy.1.1, hy.1.2⟩, hy.2⟩) hc)
        (by rw [singularChainBoundary_singularChainPush, hdc, map_zero]),
      ← linearCombination_singularCochainMap_eq (R := ℝ),
      singularCochainMap_singularCochainExtend (R := ℝ) 1 ι Subtype.val_injective]

/-- When one restriction of classes has its range inside that of another, each cocycle has, on
cycles, the values of a cocycle of the other space. -/
theorem exists_cocycle_of_range_le {F C D : Type} [TopologicalSpace F] [TopologicalSpace C]
    [TopologicalSpace D] {i : C(D, F)} {k : C(D, C)}
    (hle : LinearMap.range (singularCohomologyB.map ℝ ℝ 1 i) ≤
      LinearMap.range (singularCohomologyB.map ℝ ℝ 1 k))
    {γ : singularCochain F ℝ 1} (hγ : singularCoboundary ℝ F ℝ 1 γ = 0) :
    ∃ x : singularCochain C ℝ 1, singularCoboundary ℝ C ℝ 1 x = 0 ∧
      ∀ d : singularChain D 1, singularChainBoundary D 1 d = 0 →
        Finsupp.linearCombination ℤ x (singularChainPush 1 k d) =
          Finsupp.linearCombination ℤ γ (singularChainPush 1 i d) := by
  obtain ⟨x₀, hx₀⟩ := hle ⟨Submodule.Quotient.mk ⟨γ, mem_singularCocycles_iff.2 hγ⟩, rfl⟩
  obtain ⟨x, rfl⟩ := singularCohomologyB.exists_mk_eq x₀
  rw [singularCohomologyB.map_mk, singularCohomologyB.map_mk,
    singularCohomologyB.mk_eq_mk_iff] at hx₀
  obtain ⟨η, hη⟩ := mem_singularCoboundaries_succ_iff.1 hx₀
  refine ⟨x.1, mem_singularCocycles_iff.1 x.2, fun d hd => ?_⟩
  rw [← sub_eq_zero, ← linearCombination_singularCochainMap_eq (R := ℝ),
    ← linearCombination_singularCochainMap_eq (R := ℝ), ← linearCombination_sub_cochain]
  refine (congrArg (fun θ => Finsupp.linearCombination ℤ θ d) hη).symm.trans ?_
  show Finsupp.linearCombination ℤ (singularCoboundary ℝ D ℝ 0 η) d = 0
  rw [linearCombination_singularCoboundary_eq (R := ℝ) 0, hd, map_zero]

end BordismPresentation.SignatureLayer

namespace BordismPresentation.SignatureLayer

/-- A fundamental cycle gives the signature as the inertia difference of its cup form. -/
theorem isSignature_of_cupForm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {o : Manifold.Orientation I M} {m : ℕ} (hm : m = 2 * 1) {z : singularChain M (m + m)}
    (hz : Manifold.IsFundamentalCycle o z) {s : ℤ}
    (hs : (sigPos (cupForm hz.2.1).toQuadraticMap : ℤ) - sigNeg (cupForm hz.2.1).toQuadraticMap =
      s) :
    Manifold.IsSignature 1 o s := by
  subst hm
  exact Manifold.isSignature_iff_exists_sigPos_sub_sigNeg.2
    ⟨z, (cupForm hz.2.1).toQuadraticMap, hz, fun φ => cupForm_mk hz.2.1 φ φ, hs.symm⟩

/-- The signature of a bounding manifold covered by two halves is the sum of their signatures and
of that of the cup form on the classes exact on both, for some cycle split over the halves. -/
theorem IsHalf.exists_isSignature_add_exactClasses {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type} [TopologicalSpace H]
        {I : ModelWithCorners ℝ E H}
    {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
    {o : Manifold.Orientation I P}
    {P' : Type} [TopologicalSpace P'] [ChartedSpace H P'] [IsManifold I ∞ P']
    {o' : Manifold.Orientation I P'}
    {Q : Type} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
    {q : Manifold.Orientation I Q}
    {W : Bounding I P o} {Y : Bounding I P' o'} {Z : Bounding I Q q}
    {j : W.carrier → Z.carrier} {j' : Y.carrier → Z.carrier} {U U' : Opens Z.carrier}
    {A B : Set Z.carrier} (hU : IsHalf W Z j U A B) (hU' : IsHalf Y Z j' U' B A)
    (hA : IsOpen A) (hB : IsOpen B) (hAB : A ∪ B = univ)
    (hE : ∃ z, Manifold.IsFundamentalCycle (n := 3 + (0 + 1)) Z.orientation z)
    :
    ∃ (z a b : singularChain Z.carrier (1 + 1 + (1 + 1)))
      (hz : Manifold.IsFundamentalCycle Z.orientation z),
      z = a + b ∧ a ∈ singularChainsIn Z.carrier A _ ∧ b ∈ singularChainsIn Z.carrier B _ ∧
      ∀ {s t : ℤ}, Manifold.IsSignature 1 W.orientation s →
        Manifold.IsSignature 1 Y.orientation t →
          Manifold.IsSignature 1 Z.orientation (s + t +
            ((sigPos ((cupForm hz.2.1).toQuadraticMap.restrict
                (exactClasses _ A 1 ⊓ exactClasses _ B 1)) : ℤ) -
              sigNeg ((cupForm hz.2.1).toQuadraticMap.restrict
                (exactClasses _ A 1 ⊓ exactClasses _ B 1)))) := by
  obtain ⟨z₀, hz₀⟩ := hE
  have hcov : ⋃ T ∈ ({A, B} : Set (Set Z.carrier)), interior T = univ := by
    rw [biUnion_pair, hA.interior_eq, hB.interior_eq, hAB]
  obtain ⟨z, hz, hsmall, -⟩ :=
    Manifold.IsFundamentalCycle.exists_small (p := 3) (q := 0) hz₀ hcov
  obtain ⟨a, ha, b, hb, hab⟩ := exists_eq_add_of_forall_mem_pair hsmall
  have : FiniteDimensional ℝ
      (relativeCohomology ℝ Z.carrier ℝ (((𝓡∂ 1).prod I).boundary Z.carrier) (1 + 1)) :=
    Z.finiteDimensional_relativeCohomology_boundary 1
  refine ⟨z, a, b, hz, hab, ha, hb, fun hs ht => ?_⟩
  refine isSignature_of_cupForm (m := 1 + 1) rfl (z := z) hz ?_
  rw [sigPos_sub_sigNeg_cupForm_eq (p := 1) hz.2.1 (by decide) hab ha hb hU.disjoint hU'.disjoint
      (fun x hx => hU.mem_exactClasses hz x hx) (fun x hx => hU'.mem_exactClasses hz x hx),
    hU.signature_supportedClasses hz hs, hU'.signature_supportedClasses hz ht]

/-- The signatures of two halves which cover a bounding manifold add up when the cocycles of the
seam extend over the boundary of the first half. -/
theorem IsHalf.isSignature_add {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
    {o : Manifold.Orientation I P}
    {P' : Type} [TopologicalSpace P'] [ChartedSpace H P'] [IsManifold I ∞ P']
    {o' : Manifold.Orientation I P'}
    {Q : Type} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
    {q : Manifold.Orientation I Q}
    {W : Bounding I P o} {Y : Bounding I P' o'} {Z : Bounding I Q q}
    {j : W.carrier → Z.carrier} {j' : Y.carrier → Z.carrier} {U U' : Opens Z.carrier}
    {A B : Set Z.carrier} (hU : IsHalf W Z j U A B) (hU' : IsHalf Y Z j' U' B A)
    (hA : IsOpen A) (hB : IsOpen B) (hAB : A ∪ B = univ)
    (hE : ∃ z, Manifold.IsFundamentalCycle (n := 3 + (0 + 1)) Z.orientation z)
    (hext : ∀ γ : singularCochain Z.carrier ℝ 1,
      IsVanishingOn (singularCoboundary ℝ Z.carrier ℝ 1 γ) (A ∩ B) →
      ∃ γ' : singularCochain Z.carrier ℝ 1,
        IsVanishingOn (singularCoboundary ℝ Z.carrier ℝ 1 γ')
            (((𝓡∂ 1).prod I).boundary Z.carrier ∩ A) ∧
        ∀ c ∈ singularChainsIn Z.carrier (((𝓡∂ 1).prod I).boundary Z.carrier ∩ A ∩ B) 1,
          singularChainBoundary Z.carrier 1 c = 0 →
            Finsupp.linearCombination ℤ γ' c = Finsupp.linearCombination ℤ γ c)
    {s t : ℤ} (hs : Manifold.IsSignature 1 W.orientation s)
    (ht : Manifold.IsSignature 1 Y.orientation t) :
    Manifold.IsSignature 1 Z.orientation (s + t) := by
  obtain ⟨z, a, b, hz, hab, ha, hb, h⟩ :=
    hU.exists_isSignature_add_exactClasses hU' hA hB hAB hE
  have h' := h hs ht
  rwa [sigPos_sub_sigNeg_exactClasses_eq_zero hz.2.1 hab ha hb hext, add_zero] at h'

end BordismPresentation.SignatureLayer

namespace BordismB.IsPieceGluing

open BordismPresentation.SignatureLayer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {o : Manifold.Orientation I P}
  {P' : Type} [TopologicalSpace P'] [ChartedSpace H P'] [IsManifold I ∞ P']
  {o' : Manifold.Orientation I P'}
  {Q : Type} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  {q : Manifold.Orientation I Q}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {F : Type} [TopologicalSpace F] [ChartedSpace H' F]
  {W : Bounding I P o} {Y : Bounding I P' o'} {Z : Bounding I Q q} {e : F → P} {e' : F → P'}
  {j : W.carrier → Z.carrier} {j' : Y.carrier → Z.carrier}

/-- **The signatures of the halves of a piece gluing add up** when every class of degree one of
the piece restricts to the edge as a class of the outside of the piece does. -/
theorem isSignature_add_of_range_le (hE : finrank ℝ E = 3)
    (hj : IsPieceGluing ((𝓡∂ 1).prod I) J (W.collar ∘ Prod.map id e) (Y.collar ∘ Prod.map id e')
      W.orientation Y.orientation Z.orientation j j')
    (he : IsRetractiblePiece J I e) (he' : IsRetractiblePiece J I e')
    (hedge : MapsTo e (J.boundary F) (closure (range e)ᶜ))
    (hle : LinearMap.range
        (singularCohomologyB.map ℝ ℝ 1 ((ContinuousMap.id F).restrict (J.boundary F))) ≤
      LinearMap.range (singularCohomologyB.map ℝ ℝ 1
        (⟨hedge.restrict, he.1.continuous.restrict hedge⟩ :
          C(↥(J.boundary F), ↥(closure (range e)ᶜ)))))
    (V : Opens Z.carrier) (hV : IsClosed (V : Set Z.carrier)) {s t : ℤ}
    (hs : Manifold.IsSignature 1
      (W.orientation.restrictOpens ⟨j ⁻¹' V, V.2.preimage hj.1.1⟩) s)
    (ht : Manifold.IsSignature 1
      (Y.orientation.restrictOpens ⟨j' ⁻¹' V, V.2.preimage hj.1.2⟩) t) :
    Manifold.IsSignature 1 (Z.orientation.restrictOpens V) (s + t) := by
  obtain ⟨A, h, hA, hAsub⟩ := hj.exists_isThickening he'
  obtain ⟨B, h', hB, hBsub⟩ := hj.symm.exists_isThickening he
  obtain ⟨U, -, hU⟩ := hj.exists_isHalf hA hBsub
  obtain ⟨U', -, hU'⟩ := hj.symm.exists_isHalf hB hAsub
  obtain ⟨u, hu⟩ := Z.exists_isSignature_restrictOpens hE V hV
  obtain ⟨z₀, -, hz₀, -, -⟩ := Manifold.isSignature_iff_exists_sigPos_sub_sigNeg.1 hu
  refine IsHalf.isSignature_add (hU.restrict V hV) (hU'.restrict V hV)
    (hA.isOpen.preimage continuous_subtype_val) (hB.isOpen.preimage continuous_subtype_val) ?_
    ⟨z₀, hz₀⟩ (fun γ hγ => exists_extension_of_isClopen ⟨hV, V.2⟩ ?_
      (fun γ₀ hγ₀ => hj.exists_extension he hA hB hedge
        (fun δ hδ => exists_cocycle_of_range_le hle hδ) hγ₀) hγ) hs ht
  · exact eq_univ_of_forall fun y => (hj.2.2.1.1.ge (mem_univ y.1)).imp
      (fun hy => hA.subset hy) (fun hy => hB.subset hy)
  · change ((𝓡∂ 1).prod I).boundary V ⊆ _
    rw [ModelWithCorners.boundary_open]
    rfl

/-- The signatures of the halves add up when the outside of the piece in the boundary of the
first half retracts onto the piece over the edge. -/
theorem isSignature_add_of_retraction (hE : finrank ℝ E = 3)
    (hj : IsPieceGluing ((𝓡∂ 1).prod I) J (W.collar ∘ Prod.map id e) (Y.collar ∘ Prod.map id e')
      W.orientation Y.orientation Z.orientation j j')
    (he : IsRetractiblePiece J I e) (he' : IsRetractiblePiece J I e')
    (hedge : MapsTo e (J.boundary F) (closure (range e)ᶜ))
    (ρ : C(↥(closure (range e)ᶜ), F))
    (hρ : ∀ y (hy : y ∈ J.boundary F), ρ ⟨e y, hedge hy⟩ = y)
    (V : Opens Z.carrier) (hV : IsClosed (V : Set Z.carrier)) {s t : ℤ}
    (hs : Manifold.IsSignature 1
      (W.orientation.restrictOpens ⟨j ⁻¹' V, V.2.preimage hj.1.1⟩) s)
    (ht : Manifold.IsSignature 1
      (Y.orientation.restrictOpens ⟨j' ⁻¹' V, V.2.preimage hj.1.2⟩) t) :
    Manifold.IsSignature 1 (Z.orientation.restrictOpens V) (s + t) :=
  hj.isSignature_add_of_range_le hE he he' hedge
    (by
      rintro _ ⟨c, rfl⟩
      refine ⟨singularCohomologyB.map ℝ ℝ 1 ρ c, ?_⟩
      rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
      congr 2
      exact ContinuousMap.ext fun y => hρ y.1 y.2) V hV hs ht

end BordismB.IsPieceGluing
