/-
The signature as a homomorphism on the oriented bordism group of dimension four.
-/
import Canon.Manifold.ClosedSignature
import Canon.Lemmas.Bordism.BordismGroup
import Canon.Lemmas.Bordism.InteriorEnd
import Canon.Lemmas.Bordism.IntersectionFormEnds
import Canon.Lemmas.Bordism.IntegralLagrangianSum
import Canon.Lemmas.Duality.OrientationOfManifold
import Canon.Lemmas.Duality.Oriented.EndHalfDimension
import Canon.Lemmas.Duality.Oriented.RelativeInertia
import Canon.Lemmas.BordismPresentation.Signature.FormSignature

/-!
# The signature homomorphism

The signature of a closed oriented 4-manifold is that of its rational cup form.  That of a
disjoint union is the sum, and that of two cobordant manifolds is the same: the classes of the two
ends which extend over a bordism are isotropic by Stokes and at least half of all by Poincaré
duality, so they are Lagrangian for the difference of the two forms (Thom).  So the signature is
a homomorphism on the bordism group.

## Main definitions

* `BordismPresentation.Signature.fourForm M`: the rational cup form on the middle degree.
* `BordismPresentation.Signature.signatureHom`: the signature on `BordismGroup 4`.

## Main results

* `BordismPresentation.Signature.signature_eq_sigPos_sub_sigNeg`
* `BordismPresentation.Signature.signature_eq_of_bordism`, `signature_sum`, `signature_reverse`.
-/

open scoped Manifold ContDiff
open Set Function Module Topology AlgebraicTopology
open BordismB (ClosedOrientedManifold BordismGroup)
open BordismPresentation.SignatureLayer (sigPos_sub_sigNeg_eq_of_surjective
  sigPos_sub_sigNeg_restrict_eq)

noncomputable section

namespace BordismPresentation.Signature

variable (M : ClosedOrientedManifold 4)

/-- A closed oriented 4-manifold is oriented on chains by its local cycles. -/
theorem isOrientation_four :
    IsOrientation fun (z : singularChain M.carrier 4) x =>
      Manifold.IsLocalCycleAt M.orientation z x :=
  have : IsManifold (𝓡 4) 1 M.carrier := IsManifold.of_le (n := ∞) (by simp)
  Manifold.isOrientation_isLocalCycleAt M.orientation finrank_euclideanSpace_fin (by norm_num)
    fun _ => BoundarylessManifold.isInteriorPoint

/-- The rational cup form of a closed oriented 4-manifold. -/
def fourForm : LinearMap.BilinForm ℚ (singularCohomologyB ℚ M.carrier ℚ 2) :=
  Oriented.selfPairing (isOrientation_four M) (k := 2) rfl

/-- The middle cohomology has finite dimension. -/
instance finiteDimensional_fourForm : FiniteDimensional ℚ (singularCohomologyB ℚ M.carrier ℚ 2) :=
  Oriented.finiteDimensional_middle (isOrientation_four M) (by norm_num) rfl

/-- The form is symmetric. -/
theorem fourForm_isSymm : (fourForm M).IsSymm :=
  Oriented.selfPairing_isSymm _ _ even_two

/-- The form is nondegenerate. -/
theorem fourForm_nondegenerate : (fourForm M).Nondegenerate :=
  Oriented.selfPairing_nondegenerate _ (by norm_num) _ even_two

/-- The form is the cup product pairing. -/
theorem isCupPairing_fourForm :
    ClosedOrientedManifold.IsCupPairing (p := 2) (q := 2) M ℚ (fourForm M) := by
  obtain ⟨z, hz⟩ := M.exists_isFundamentalCycle
  refine ⟨z, hz, fun φ ψ => ?_⟩
  have hd : singularChainBoundary M.carrier 4 z = 0 :=
    eq_zero_of_mem_singularChainsIn_of_disjoint (by
      rw [ModelWithCorners.Boundaryless.boundary_eq_empty]
      exact disjoint_bot_left) hz.2.1 hz.2.1
  have hzO : IsOrientedFundamentalChain
      (fun (z : singularChain M.carrier 4) x => Manifold.IsLocalCycleAt M.orientation z x)
      (univ : Set M.carrier) z :=
    ⟨by rw [hd]; exact Submodule.zero_mem _,
      fun x _ => hz.2.2 x BoundarylessManifold.isInteriorPoint⟩
  refine (Oriented.selfPairing_mk_eq _ (k := 2) rfl φ.2 ψ.2 isCompact_univ ?_ hzO).trans ?_
  · rw [compl_univ]
    exact fun σ hσ => (hσ (stdSimplex.vertex 0)).elim
  · rw [cochainCup_eq_cochainCupAux]

/-- The signature of a closed oriented 4-manifold. -/
abbrev signature : ℤ :=
  have : IsManifold (𝓡 4) 1 M.carrier := IsManifold.of_le (n := ∞) (by simp)
  Manifold.signature 1 M.orientation

/-- The signature is a signature. -/
theorem isSignature_signature : Manifold.IsSignature 1 M.orientation (signature M) := by
  have : IsManifold (𝓡 4) 1 M.carrier := IsManifold.of_le (n := ∞) (by simp)
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 2 * 1 + 2 * 1 := finrank_euclideanSpace_fin
  show Manifold.IsSignature 1 M.orientation (Manifold.signature 1 M.orientation)
  rw [Manifold.signature, dif_pos hE]
  exact Exists.choose_spec (Manifold.existsUnique_isSignature hE M.orientation).exists

/-- A signature is the signature. -/
theorem eq_signature {s : ℤ} (h : Manifold.IsSignature 1 M.orientation s) : s = signature M :=
  (Manifold.existsUnique_isSignature (show finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 2 * 1 + 2 * 1
    from finrank_euclideanSpace_fin) M.orientation).unique h (isSignature_signature M)

/-- **The real signature is that of the rational form.** -/
theorem signature_eq_sigPos_sub_sigNeg :
    signature M = (sigPos (fourForm M).toQuadraticMap : ℤ) -
      sigNeg (fourForm M).toQuadraticMap := by
  obtain ⟨z, Q, hz, hQ, hs⟩ :=
    Manifold.isSignature_iff_exists_sigPos_sub_sigNeg.1 (isSignature_signature M)
  have hb : (𝓡 4).boundary M.carrier = (∅ : Set M.carrier) :=
    ModelWithCorners.Boundaryless.boundary_eq_empty
  obtain ⟨NX, hNX⟩ := exists_isHomologyFinite_of_compactSpace (𝓡 4) M.carrier
  have : IsEmpty ((𝓡 4).boundary M.carrier) := by rw [hb]; infer_instance
  have : CompactSpace ((𝓡 4).boundary M.carrier) := by rw [hb]; infer_instance
  obtain ⟨NS, hNS⟩ : ∃ n, IsHomologyFinite ((𝓡 4).boundary M.carrier) n := by
    obtain ⟨n, hn⟩ := exists_isHomologyFinite_of_compactSpace (𝓡 4)
      (ClosedOrientedManifold.empty 4).carrier
    exact ⟨n, hn.of_homeomorph (Homeomorph.empty (X := (ClosedOrientedManifold.empty 4).carrier))⟩
  obtain ⟨G, hfg, hG, hgen⟩ := exists_fg_relativeCycles (m := 1) hNX hNS
  obtain ⟨hp, hn⟩ := Oriented.sigPos_eq_sigPos_restrict_classesIn (isOrientation_four M)
    (by norm_num) (m := 1) rfl hfg hG hgen (by rw [hb]; exact isClosed_empty) isOpen_empty
    hb.le (⟨fun q => q.2, continuous_snd⟩ :
      C(unitInterval × (∅ : Set M.carrier), (∅ : Set M.carrier)))
    (fun _ => rfl) (fun x => x.2.elim)
    (fun x _ => rfl) (ContinuousMap.id M.carrier) injective_id (by simp [hb]) hz.2.1
    (fun x _ => by
      have hid : singularChainPush (2 * 1 + 2 * 1) (ContinuousMap.id M.carrier) z = z := by
        rw [singularChainPush, Finsupp.lmapDomain_apply,
          show singularSimplexMap (2 * 1 + 2 * 1) (ContinuousMap.id M.carrier) = id from
            funext fun s => SingularSimplex.ext_toMap fun _ => rfl, Finsupp.mapDomain_id]
      rw [hid]
      exact hz.2.2 x BoundarylessManifold.isInteriorPoint) Q hQ
  have htop : classesIn (ContinuousMap.id M.carrier '' ((𝓡 4).boundary M.carrier)ᶜ) (1 + 1) =
      ⊤ := by
    refine Submodule.eq_top_iff'.2 fun x => ?_
    obtain ⟨φ, hφ, rfl⟩ := exists_cocycleClass_eq x
    rw [show ContinuousMap.id M.carrier '' ((𝓡 4).boundary M.carrier)ᶜ = univ by simp [hb]]
    exact mk_mem_classesIn (mem_compactSupportCocycles_univ hφ)
  rw [hs, hp, hn]
  exact sigPos_sub_sigNeg_restrict_eq _ (fourForm_isSymm M) (fourForm_nondegenerate M) _
    (htop ▸ le_top)

variable (N : ClosedOrientedManifold 4)

/-- The restriction to the first summand. -/
abbrev leftRestriction :
    singularCohomologyB ℚ (M.sum N).carrier ℚ 2 →ₗ[ℚ] singularCohomologyB ℚ M.carrier ℚ 2 :=
  singularCohomologyB.map ℚ ℚ 2 (ContinuousMap.sumInl : C(M.carrier, M.carrier ⊕ N.carrier))

/-- The restriction to the second summand. -/
abbrev rightRestriction :
    singularCohomologyB ℚ (M.sum N).carrier ℚ 2 →ₗ[ℚ] singularCohomologyB ℚ N.carrier ℚ 2 :=
  singularCohomologyB.map ℚ ℚ 2 (ContinuousMap.sumInr : C(N.carrier, M.carrier ⊕ N.carrier))

/-- The form of a disjoint union is the orthogonal sum. -/
theorem fourForm_sum (a b : singularCohomologyB ℚ (M.sum N).carrier ℚ 2) :
    fourForm (M.sum N) a b =
      fourForm M (leftRestriction M N a) (leftRestriction M N b) +
        fourForm N (rightRestriction M N a) (rightRestriction M N b) := by
  obtain ⟨z₁, hz₁, h₁⟩ := isCupPairing_fourForm M
  obtain ⟨z₂, hz₂, h₂⟩ := isCupPairing_fourForm N
  let B : LinearMap.BilinForm ℚ (singularCohomologyB ℚ (M.sum N).carrier ℚ 2) :=
    (fourForm M).compl₁₂ (leftRestriction M N) (leftRestriction M N) +
      (fourForm N).compl₁₂ (rightRestriction M N) (rightRestriction M N)
  have hB : ClosedOrientedManifold.IsCupPairing (p := 2) (q := 2) (M.sum N) ℚ B := by
    have key : ∀ φ ψ : singularCocyclesB ℚ (M.carrier ⊕ N.carrier) ℚ 2,
        fourForm M (singularCohomologyB.map ℚ ℚ 2 ContinuousMap.sumInl (Submodule.Quotient.mk φ))
            (singularCohomologyB.map ℚ ℚ 2 ContinuousMap.sumInl (Submodule.Quotient.mk ψ)) +
          fourForm N (singularCohomologyB.map ℚ ℚ 2 ContinuousMap.sumInr (Submodule.Quotient.mk φ))
            (singularCohomologyB.map ℚ ℚ 2 ContinuousMap.sumInr (Submodule.Quotient.mk ψ)) =
          Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℚ ℚ) 2 2 φ.1 ψ.1)
            (singularChainPush (2 + 2) (ContinuousMap.sumInl : C(M.carrier, M.carrier ⊕ N.carrier))
                z₁ +
              singularChainPush (2 + 2)
                (ContinuousMap.sumInr : C(N.carrier, M.carrier ⊕ N.carrier)) z₂) := fun φ ψ => by
      rw [singularCohomologyB.map_mk, singularCohomologyB.map_mk, singularCohomologyB.map_mk,
        singularCohomologyB.map_mk, h₁, h₂, map_add, linearCombination_singularChainPush,
        linearCombination_singularChainPush]
      rfl
    exact ⟨_, hz₁.sum hz₂, fun φ ψ => key φ ψ⟩
  rw [(isCupPairing_fourForm (M.sum N)).eq hB]
  rfl

/-- The form of the opposite orientation is the negative form. -/
theorem fourForm_reverse : fourForm M.reverse = -fourForm M :=
  (isCupPairing_fourForm M.reverse).eq
    (BordismB.ClosedOrientedManifold.IsCupPairing.reverse_neg (p := 2) (q := 2)
      (isCupPairing_fourForm M))

/-- **The signature changes sign with the orientation.** -/
theorem signature_reverse : signature M.reverse = -signature M := by
  have h : signature M.reverse = (sigPos (-(fourForm M)).toQuadraticMap : ℤ) -
      sigNeg (-(fourForm M)).toQuadraticMap := by
    rw [← fourForm_reverse M]
    exact signature_eq_sigPos_sub_sigNeg M.reverse
  rw [h, signature_eq_sigPos_sub_sigNeg, LinearMap.BilinMap.toQuadraticMap_neg, sigPos_neg,
    sigNeg_neg, neg_sub]

/-- **The signature of a disjoint union is the sum.** -/
theorem signature_sum : signature (M.sum N) = signature M + signature N := by
  set A := LinearMap.ker (rightRestriction M N)
  set A' := LinearMap.ker (leftRestriction M N)
  have horth : ∀ x ∈ A, ∀ y ∈ A', fourForm (M.sum N) x y = 0 := fun x hx y hy => by
    rw [fourForm_sum, LinearMap.mem_ker.1 hx, LinearMap.mem_ker.1 hy, map_zero, map_zero,
      LinearMap.zero_apply, add_zero]
  have htop : A ⊔ A' = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun x => ?_
    obtain ⟨a, ha, ha'⟩ := singularCohomologyB.exists_map_inl_eq_and_map_inr_eq ℚ ℚ 2
      (leftRestriction M N x) (0 : singularCohomologyB ℚ N.carrier ℚ 2)
    rw [← add_sub_cancel a x]
    refine Submodule.add_mem_sup (LinearMap.mem_ker.2 ha') (LinearMap.mem_ker.2 ?_)
    exact (map_sub _ x a).trans (sub_eq_zero.2 ha.symm)
  obtain ⟨hp, hn⟩ := LinearMap.BilinForm.sigPos_restrict_sup _ (fourForm_isSymm (M.sum N)) A A'
    horth
  have h := sigPos_sub_sigNeg_restrict_eq _ (fourForm_isSymm (M.sum N))
    (fourForm_nondegenerate (M.sum N)) (A ⊔ A') (htop ▸ le_top)
  have hA := sigPos_sub_sigNeg_eq_of_surjective
    (Q := (fourForm (M.sum N)).toQuadraticMap.restrict A) (Q' := (fourForm M).toQuadraticMap)
    (r := (leftRestriction M N).comp A.subtype) (fun y => by
      obtain ⟨a, ha, ha'⟩ := singularCohomologyB.exists_map_inl_eq_and_map_inr_eq ℚ ℚ 2 y
        (0 : singularCohomologyB ℚ N.carrier ℚ 2)
      exact ⟨⟨a, ha'⟩, ha⟩) fun x => by
    show fourForm M _ _ = fourForm (M.sum N) x x
    rw [fourForm_sum, LinearMap.mem_ker.1 x.2, map_zero, add_zero]
    rfl
  have hA' := sigPos_sub_sigNeg_eq_of_surjective
    (Q := (fourForm (M.sum N)).toQuadraticMap.restrict A') (Q' := (fourForm N).toQuadraticMap)
    (r := (rightRestriction M N).comp A'.subtype) (fun y => by
      obtain ⟨a, ha, ha'⟩ := singularCohomologyB.exists_map_inl_eq_and_map_inr_eq ℚ ℚ 2
        (0 : singularCohomologyB ℚ M.carrier ℚ 2) y
      exact ⟨⟨a, ha⟩, ha'⟩) fun x => by
    show fourForm N _ _ = fourForm (M.sum N) x x
    rw [fourForm_sum, LinearMap.mem_ker.1 x.2, map_zero, zero_add]
    rfl
  rw [signature_eq_sigPos_sub_sigNeg, signature_eq_sigPos_sub_sigNeg,
    signature_eq_sigPos_sub_sigNeg, ← h, hp, hn]
  push_cast
  linarith

variable {M N}

/-- The classes of the two ends which extend over a bordism are at least half of all. -/
theorem finrank_le_two_mul_finrank_range_sumEnds (W : BordismB M N) :
    finrank ℚ (singularCohomologyB ℚ (M.sum N).carrier ℚ 2) ≤
      2 * finrank ℚ (LinearMap.range (singularCohomologyB.map ℚ ℚ 2 W.sumEndsMap)) := by
  have hint : ∀ x : W.interiorOpens, (𝓡∂ (4 + 1)).IsInteriorPoint x := fun x =>
    ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2
      ((ModelWithCorners.isInteriorPoint_or_isBoundaryPoint _).resolve_right x.2)
  have hO' : IsOrientation fun (z : singularChain W.interiorOpens (4 + 1)) x =>
      Manifold.IsLocalCycleAt (W.orientation.restrictOpens W.interiorOpens) z x :=
    Manifold.isOrientation_isLocalCycleAt _ finrank_euclideanSpace_fin (by norm_num) hint
  have hhalf := End.finrank_le_two_mul_finrank_restrictionClasses (k := 2)
    W.isOpenEmbedding_interiorEnd (isOrientation_four (M.sum N)) hO' (by norm_num) rfl
    W.isClosed_image_interiorEnd W.isCompact_compl_band_interiorEnd
  refine hhalf.trans (Nat.mul_le_mul_left 2 ?_)
  obtain ⟨s, hs⟩ := W.exists_map_interior_comp_boundaryMap (-1)
  have hslice : End.slice W.interiorEnd (-1) = s.comp W.sumEndsMap :=
    ContinuousMap.ext fun v => (hs v).symm
  refine Submodule.finrank_mono ?_
  rintro _ ⟨c, rfl⟩
  refine ⟨singularCohomologyB.map ℚ ℚ 2 s c, ?_⟩
  rw [hslice, singularCohomologyB.map_comp]
  rfl

/-- **Thom's theorem**: cobordant closed 4-manifolds have the same signature. -/
theorem signature_eq_of_bordism (W : BordismB M N) : signature M = signature N := by
  let f : singularCohomologyB ℚ W.carrier ℚ 2 →ₗ[ℚ]
      singularCohomologyB ℚ (M.sum N.reverse).carrier ℚ 2 :=
    singularCohomologyB.map ℚ ℚ 2 W.sumEndsMap
  set L := LinearMap.range f
  set B := fourForm (M.sum N.reverse)
  have hl : ∀ c, leftRestriction M N.reverse (f c) = singularCohomologyB.map ℚ ℚ 2 W.inEnd c :=
    fun c => by
      obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      rfl
  have hr : ∀ c, rightRestriction M N.reverse (f c) = singularCohomologyB.map ℚ ℚ 2 W.outEnd c :=
    fun c => by
      obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      rfl
  have hiso : L ≤ B.orthogonal L := by
    rintro _ ⟨c, rfl⟩ _ ⟨c', rfl⟩
    show B (f c') (f c) = 0
    have h := BordismB.intersectionForm_map_outEnd (k := 2) W (isCupPairing_fourForm M)
      (isCupPairing_fourForm N) c' c
    rw [fourForm_sum, hl, hl, hr, hr, fourForm_reverse]
    show _ + -(fourForm N _ _) = 0
    linarith
  have hhalf : finrank ℚ (singularCohomologyB ℚ (M.sum N.reverse).carrier ℚ 2) ≤
      2 * finrank ℚ L := finrank_le_two_mul_finrank_range_sumEnds W
  have hdim := LinearMap.BilinForm.finrank_orthogonal (fourForm_nondegenerate (M.sum N.reverse)) L
  have hlag : B.orthogonal L = L :=
    (Submodule.eq_of_le_of_finrank_le hiso (by rw [hdim]; omega)).symm
  have h := LinearMap.BilinForm.sigPos_eq_sigNeg_restrict B (fourForm_isSymm _)
    (fourForm_nondegenerate _) L ⊤ hlag le_top
  have h' := sigPos_sub_sigNeg_restrict_eq B (fourForm_isSymm _) (fourForm_nondegenerate _) ⊤
    le_top
  rw [h, sub_self, ← signature_eq_sigPos_sub_sigNeg, signature_sum, signature_reverse] at h'
  linarith

/-- **The signature on the bordism group.** -/
def signatureHom : BordismGroup 4 →+ ℤ :=
  BordismGroup.lift signature (fun _ _ h => h.elim signature_eq_of_bordism) signature_sum

/-- The value on the class of a manifold. -/
theorem signatureHom_mk (M : ClosedOrientedManifold 4) :
    signatureHom (BordismGroup.mk M) = signature M :=
  BordismGroup.lift_mk _ _ _ M

end BordismPresentation.Signature
