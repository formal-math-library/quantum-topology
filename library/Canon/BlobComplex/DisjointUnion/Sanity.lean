import Canon.BlobComplex.DisjointUnion
import Canon.BlobComplex.Action.Sanity
import Canon.Lemmas.ChainFactorization.Gluing.BlobNatural
import Canon.Lemmas.ChainFactorization.Blob.MapModel
import Canon.Lemmas.BlobComplex.SignedComplexZero
import Canon.BlobComplex.Glued.Sanity
import Canon.BlobComplex.Manifold.Sanity
import Canon.BlobComplex.LocalRelations.Sanity
import Canon.Lemmas.QuantisationTheory.BlobPair.Surjective

/-!
# Tests for the gluing map of a pair

* Without blobs a pair of fields goes to the glued field, with coefficient one.
* A blob of either factor is followed into the glued manifold; with a blob of each, that of the
  first factor is in front, and the other order has the opposite sign.
* Two maps that agree at the seam pair to a non-zero chain on `[0, 2]`, and two intervals to one on
  their disjoint union; two maps that disagree at a seam have no pairing.
* Modulo homotopy relative to the boundary, two intervals, each a blob labelled by the difference
  of two maps, pair to a non-zero diagram with two blobs.
* Pairings associate and are natural for homeomorphisms.
* Over a Dedekind domain the pairing is injective in every degree; it is no isomorphism: on
  `[0, 2]` it misses a map with another value at the seam.
* Without gluing the pairing is an isomorphism: over a field the complex of a disjoint union is
  the tensor product of those of the parts in every degree, and in degree `0` over any ring.
-/

noncomputable section

open CategoryTheory MonoidalCategory Set

universe w

namespace BlobComplex.DisjointUnionSanity

open SystemOfFields SystemOfFields.LocalRelations SignedComplex

section Tuples

universe u v

variable {k : Type w} [CommRing k] {β : Type u} {L : Type v} [AddCommGroup L] [Module k L]
  (V : ∀ m, (Fin m → β) → Submodule k L)
  (hperm : ∀ {m} (B : Fin m → β) (σ : Equiv.Perm (Fin m)), V m (B ∘ σ) = V m B)

open Classical in
/-- A tuple without repeats with a label other than zero is not zero. -/
theorem eq_zero_of_gen_eq_zero {m : ℕ} {B : Fin m → β} (hB : Function.Injective B) {x : L}
    (hx : x ∈ V m B) (h : gen V hperm B x = 0) : x = 0 := by
  let c : (Fin m → β) → ℤ := fun C =>
    ∑ σ : Equiv.Perm (Fin m), if B ∘ σ = C then (Equiv.Perm.sign σ : ℤ) else 0
  let ψ := DirectSum.toModule k (Fin m → β) L fun C => c C • (V m C).subtype
  have hle : orderRelations V hperm m ≤ LinearMap.ker ψ := Submodule.span_le.2 (by
    rintro _ ⟨⟨C, τ, y⟩, rfl⟩
    have hc : c (C ∘ τ) = (Equiv.Perm.sign τ : ℤ) * c C := by
      simp only [c, Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.mulRight τ⁻¹) _ _ fun σ => ?_
      have key : B ∘ ⇑(Equiv.mulRight τ⁻¹ σ) = C ↔ B ∘ σ = C ∘ τ :=
        ⟨fun e => funext fun i => by simpa using congrFun e (τ i),
          fun e => funext fun i => by simpa using congrFun e (τ⁻¹ i)⟩
      by_cases e : B ∘ σ = C ∘ τ
      · rw [if_pos e, if_pos (key.2 e), Equiv.coe_mulRight, map_mul, map_inv, Units.val_mul,
          Int.units_inv_eq_self, mul_left_comm, ← Units.val_mul (Equiv.Perm.sign τ),
          Int.units_mul_self, Units.val_one, mul_one]
      · rw [if_neg e, if_neg fun e' => e (key.1 e'), mul_zero]
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_zsmul, single, single, sub_eq_zero]
    erw [DirectSum.toModule_lof, DirectSum.toModule_lof]
    simp only [LinearMap.smul_apply, Submodule.subtype_apply]
    rw [hc, mul_smul])
  have h' := congrArg ((orderRelations V hperm m).liftQ ψ hle) h
  rw [map_zero, gen_eq V hperm B ⟨x, hx⟩, Submodule.liftQ_apply, single] at h'
  erw [DirectSum.toModule_lof] at h'
  have hone : c B = 1 := by
    refine (Fintype.sum_eq_single (1 : Equiv.Perm (Fin m)) fun σ hσ => if_neg fun e => hσ ?_).trans
      (by simp)
    exact Equiv.ext fun i => hB (congrFun e i)
  rwa [LinearMap.smul_apply, hone, one_smul] at h'

end Tuples

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [CommRing K] (U : S.LocalRelations K)

/-- The diagram with blobs `B` and field `x`. -/
abbrev diagram (M : Manifold (n + 1)) (c : S.Field M.boundary) {m : ℕ} (B : Fin m → GluedBlob M)
    (x : S.LinearFields K M) : (U.gluedBlobComplex M c).X m :=
  gen (fun _ B => U.gluedBlobLabels M c B) (fun B σ => U.gluedBlobLabels_comp_perm M c B σ) B x

/-- A field is a diagram without blobs. -/
theorem single_mem_labels {M : Manifold (n + 1)} (c : S.Field M.boundary) (a : S.Field M)
    (ha : S.bd a = c) : Finsupp.single a (1 : K) ∈ U.gluedBlobLabels M c ![] := by
  refine Submodule.subset_span ⟨Finsupp.single_mem_supported K 1 ha,
    Function.injective_of_subsingleton _, M, .homeo (Homeomorph.refl M), Finsupp.single a 1,
    fun i => i.elim0, fun _ _ => rfl, ?_, fun i => i.elim0⟩
  simp [glueLinear, glueAlong_refl]

/-- The product of two fields, glued. -/
theorem glueLinear_pair {P Q X : Manifold (n + 1)} (d : GluingSequence (P.sum Q) X)
    (a : S.Field P) (b : S.Field Q) (w : S.Field X)
    (hw : S.glueAlong d (S.sumEquiv P Q (a, b)) = some w) :
    S.glueLinear K d (pairFields P Q (Finsupp.single a 1) (Finsupp.single b 1)) =
      Finsupp.single w 1 := by
  rw [pairFields_single, mul_one, glueLinear, Finsupp.linearCombination_single, hw, one_smul]
  rfl

/-- The boundary values glue along the gluing. -/
abbrev Glues {P Q X : Manifold (n + 1)} (g : Gluing (P.sum Q) X) (cP : S.Field P.boundary)
    (cQ : S.Field Q.boundary) (cX : S.Field X.boundary) : Prop :=
  S.GluesTo g (sumBoundary cP cQ) cX

/-- The image of two diagrams under the pairing. -/
abbrev paired {P Q X : Manifold (n + 1)} {g : Gluing (P.sum Q) X} {cP : S.Field P.boundary}
    {cQ : S.Field Q.boundary} {cX : S.Field X.boundary} (hg : Glues g cP cQ cX) {i j m : ℕ}
    (h : i + j = m) (A : (U.gluedBlobComplex P cP).X i) (D : (U.gluedBlobComplex Q cQ).X j) :
    (U.gluedBlobComplex X cX).X m :=
  ((U.blobPair g cP cQ cX hg).f m).hom ((HomologicalComplex.ιTensorObj
    (U.gluedBlobComplex P cP) (U.gluedBlobComplex Q cQ) i j m h).hom (A ⊗ₜ D))

/-- A blob of `P`, followed into the glued manifold. -/
abbrev leftBlob {P Q X : Manifold (n + 1)} (g : Gluing (P.sum Q) X) (A : GluedBlob P) :
    GluedBlob X :=
  pushBlob g.proj (pushBlob ⟨Sum.inl, continuous_inl⟩ A)

/-- A blob of `Q`, followed into the glued manifold. -/
abbrev rightBlob {P Q X : Manifold (n + 1)} (g : Gluing (P.sum Q) X) (D : GluedBlob Q) :
    GluedBlob X :=
  pushBlob g.proj (pushBlob ⟨Sum.inr, continuous_inr⟩ D)

/-- The gluing as a decomposition in one step. -/
abbrev oneStep {P Q X : Manifold (n + 1)} (g : Gluing (P.sum Q) X) :
    GluingSequence (P.sum Q) X :=
  .glue g (.homeo (Homeomorph.refl X))

variable {P Q X : Manifold (n + 1)} {g : Gluing (P.sum Q) X} {cP : S.Field P.boundary}
  {cQ : S.Field Q.boundary} {cX : S.Field X.boundary}

/-- Without blobs the disjoint union is the product of fields, with coefficient one. -/
theorem blobUnion_single (P Q : Manifold (n + 1)) (a : S.Field P) (b : S.Field Q) :
    ((U.blobUnion (S.bd a) (S.bd b)).f 0).hom ((HomologicalComplex.ιTensorObj
        (U.gluedBlobComplex P (S.bd a)) (U.gluedBlobComplex Q (S.bd b)) 0 0 0 rfl).hom
          (diagram U P (S.bd a) ![] (Finsupp.single a 1) ⊗ₜ
            diagram U Q (S.bd b) ![] (Finsupp.single b 1))) =
      diagram U (P.sum Q) (sumBoundary (S.bd a) (S.bd b)) ![]
        (Finsupp.single (S.sumEquiv P Q (a, b)) 1) := by
  refine (U.blobUnion_gen rfl (single_mem_labels U _ a rfl) (single_mem_labels U _ b rfl)).trans ?_
  rw [pairFields_single, mul_one]
  exact congrArg (fun B => diagram U _ _ B _) (funext fun i => i.elim0)

/-- The first factor stays on the first part, also for two copies of one manifold. -/
theorem blobUnion_self_single (P : Manifold (n + 1)) (c : S.Field P.boundary) (a b : S.Field P)
    (ha : S.bd a = c) (hb : S.bd b = c) :
    ((U.blobUnion c c).f 0).hom ((HomologicalComplex.ιTensorObj
        (U.gluedBlobComplex P c) (U.gluedBlobComplex P c) 0 0 0 rfl).hom
          (diagram U P c ![] (Finsupp.single a 1) ⊗ₜ diagram U P c ![] (Finsupp.single b 1))) =
      diagram U (P.sum P) (sumBoundary c c) ![] (Finsupp.single (S.sumEquiv P P (a, b)) 1) := by
  refine (U.blobUnion_gen rfl (single_mem_labels U _ a ha) (single_mem_labels U _ b hb)).trans ?_
  rw [pairFields_single, mul_one]
  exact congrArg (fun B => diagram U _ _ B _) (funext fun i => i.elim0)

/-- Without blobs the pairing is the gluing of fields, with coefficient one. -/
theorem blobPair_single (hg : Glues g cP cQ cX) (a : S.Field P) (b : S.Field Q) (w : S.Field X)
    (ha : S.bd a = cP) (hb : S.bd b = cQ)
    (hw : S.glueAlong (oneStep g) (S.sumEquiv P Q (a, b)) = some w) :
    paired U hg (rfl : 0 + 0 = 0) (diagram U P cP ![] (Finsupp.single a 1))
        (diagram U Q cQ ![] (Finsupp.single b 1)) =
      diagram U X cX ![] (Finsupp.single w 1) := by
  refine (U.blobPair_gen g hg rfl (single_mem_labels U cP a ha)
    (single_mem_labels U cQ b hb)).trans ?_
  rw [glueLinear_pair (oneStep g) a b w hw]
  exact congrArg (fun B => diagram U X cX B _) (funext fun i => i.elim0)

/-- A blob of the first factor alone is followed into the glued manifold. -/
theorem blobPair_left (hg : Glues g cP cQ cX) (A : GluedBlob P) (x : S.LinearFields K P)
    (z : S.LinearFields K Q) (hx : x ∈ U.gluedBlobLabels P cP ![A])
    (hz : z ∈ U.gluedBlobLabels Q cQ ![]) :
    paired U hg (rfl : 1 + 0 = 1) (diagram U P cP ![A] x) (diagram U Q cQ ![] z) =
      diagram U X cX ![leftBlob g A] (S.glueLinear K (oneStep g) (pairFields P Q x z)) := by
  refine (U.blobPair_gen g hg rfl hx hz).trans (congrArg (fun B => diagram U X cX B _) ?_)
  funext i
  fin_cases i
  rfl

/-- A blob of the second factor alone is followed into the glued manifold. -/
theorem blobPair_right (hg : Glues g cP cQ cX) (D : GluedBlob Q) (x : S.LinearFields K P)
    (z : S.LinearFields K Q) (hx : x ∈ U.gluedBlobLabels P cP ![])
    (hz : z ∈ U.gluedBlobLabels Q cQ ![D]) :
    paired U hg (rfl : 0 + 1 = 1) (diagram U P cP ![] x) (diagram U Q cQ ![D] z) =
      diagram U X cX ![rightBlob g D] (S.glueLinear K (oneStep g) (pairFields P Q x z)) := by
  refine (U.blobPair_gen g hg rfl hx hz).trans (congrArg (fun B => diagram U X cX B _) ?_)
  funext i
  fin_cases i
  rfl

/-- With one blob on each, the blob of the first factor is in front. -/
theorem blobPair_two (hg : Glues g cP cQ cX) (A : GluedBlob P) (D : GluedBlob Q)
    (x : S.LinearFields K P) (z : S.LinearFields K Q) (hx : x ∈ U.gluedBlobLabels P cP ![A])
    (hz : z ∈ U.gluedBlobLabels Q cQ ![D]) :
    paired U hg (rfl : 1 + 1 = 2) (diagram U P cP ![A] x) (diagram U Q cQ ![D] z) =
      diagram U X cX ![leftBlob g A, rightBlob g D] (S.glueLinear K (oneStep g) (pairFields P Q x z)) := by
  refine (U.blobPair_gen g hg rfl hx hz).trans (congrArg (fun B => diagram U X cX B _) ?_)
  funext i
  fin_cases i <;> rfl

/-- In the other order it has the opposite sign. -/
theorem blobPair_two_swap (hg : Glues g cP cQ cX) (A : GluedBlob P) (D : GluedBlob Q)
    (x : S.LinearFields K P) (z : S.LinearFields K Q) (hx : x ∈ U.gluedBlobLabels P cP ![A])
    (hz : z ∈ U.gluedBlobLabels Q cQ ![D]) :
    paired U hg (rfl : 1 + 1 = 2) (diagram U P cP ![A] x) (diagram U Q cQ ![D] z) =
      -diagram U X cX ![rightBlob g D, leftBlob g A] (S.glueLinear K (oneStep g) (pairFields P Q x z)) := by
  rw [blobPair_two U hg A D x z hx hz,
    show (![leftBlob g A, rightBlob g D] : Fin 2 → GluedBlob X) =
      ![rightBlob g D, leftBlob g A] ∘ ⇑(Equiv.swap (0 : Fin 2) 1) by
    funext i; fin_cases i <;> rfl]
  refine (gen_comp_perm (fun _ B => U.gluedBlobLabels X cX B)
    (fun B σ => U.gluedBlobLabels_comp_perm X cX B σ) _ (Equiv.swap (0 : Fin 2) 1) _).trans ?_
  rw [Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
  simp only [Units.val_neg, Units.val_one, neg_one_zsmul]
  rfl

/-- Pairings along gluings with the same composite maps associate. -/
def Associates : Prop :=
  ∀ {P Q R PQ QR X : Manifold (n + 1)} (g₁ : Gluing (P.sum Q) PQ) (g₂ : Gluing (PQ.sum R) X)
    (g₃ : Gluing (Q.sum R) QR) (g₄ : Gluing (P.sum QR) X) {cP cQ cR cPQ cQR cX}
    (h₁ : Glues (S := S) g₁ cP cQ cPQ) (h₂ : Glues g₂ cPQ cR cX) (h₃ : Glues g₃ cQ cR cQR)
    (h₄ : Glues g₄ cP cQR cX),
    (∀ p, g₂.proj (Sum.inl (g₁.proj (Sum.inl p))) = g₄.proj (Sum.inl p)) →
    (∀ q, g₂.proj (Sum.inl (g₁.proj (Sum.inr q))) =
      g₄.proj (Sum.inr (g₃.proj (Sum.inl q)))) →
    (∀ r, g₂.proj (Sum.inr r) = g₄.proj (Sum.inr (g₃.proj (Sum.inr r)))) →
    U.blobPair g₁ cP cQ cPQ h₁ ▷ _ ≫ U.blobPair g₂ cPQ cR cX h₂ =
      (α_ _ _ _).hom ≫ _ ◁ U.blobPair g₃ cQ cR cQR h₃ ≫ U.blobPair g₄ cP cQR cX h₄

/-- Pairings associate. -/
theorem blobPair_associates : Associates U := by
  intro P Q R PQ QR X g₁ g₂ g₃ g₄ cP cQ cR cPQ cQR cX h₁ h₂ h₃ h₄ hP hQ hR
  exact U.blobPair_assoc g₁ g₂ g₃ g₄ h₁ h₂ h₃ h₄ hP hQ hR

/-- **Injectivity**, as for gluing of fields: over a Dedekind domain, so over `ℤ` or a field, the
pairing is injective in every degree. -/
theorem blobPair_gluing_injective [IsDedekindDomain K] (hg : Glues g cP cQ cX) (m : ℕ) :
    Function.Injective ((U.blobPair g cP cQ cX hg).f m).hom :=
  QuantisationTheory.BlobPair.blobPair_injective U hg m

section Homeomorphisms

/-- The pairing is natural for homeomorphisms: moving `P` and `Q` and then pairing is pairing and
then moving the glued manifold. -/
theorem blobPair_natural {P' Q' X' : Manifold (n + 1)} (g : Gluing (P.sum Q) X)
    (g' : Gluing (P'.sum Q') X') (eP : P ≃ₜ P') (eQ : Q ≃ₜ Q') (e : X ≃ₜ X')
    (he : ∀ p, g'.proj (Sum.map eP eQ p) = e (g.proj p))
    {cP' : S.Field P'.boundary} {cQ' : S.Field Q'.boundary} {cX' : S.Field X'.boundary}
    (hg : Glues g cP cQ cX) (hg' : Glues g' cP' cQ' cX')
    (hP : S.map (Manifold.boundaryMap eP) cP = cP') (hQ : S.map (Manifold.boundaryMap eQ) cQ = cQ')
    (hX : S.map (Manifold.boundaryMap e) cX = cX') :
    (U.blobMap eP cP cP' hP ⊗ₘ U.blobMap eQ cQ cQ' hQ) ≫ U.blobPair g' cP' cQ' cX' hg' =
      U.blobPair g cP cQ cX hg ≫ U.blobMap e cX cX' hX :=
  (U.blobPair_natural g g' eP eQ e hg hg' hP hQ hX (fun p => he (Sum.inl p))
    fun q => he (Sum.inr q)).symm

/-- Without gluing, degree zero of the complex of a disjoint union is the tensor product of those
of the parts, by the disjoint union of diagrams. -/
theorem blobUnion_bijective_degree_zero (P Q : Manifold (n + 1)) (cP : S.Field P.boundary)
    (cQ : S.Field Q.boundary) :
    Function.Bijective (HomologicalComplex.ιTensorObj (U.gluedBlobComplex P cP)
        (U.gluedBlobComplex Q cQ) 0 0 0 rfl ≫
      (U.blobUnion cP cQ).f 0).hom := by
  obtain ⟨eP, hP⟩ := GluedSanity.exists_equiv_degree_zero U P cP
  obtain ⟨eQ, hQ⟩ := GluedSanity.exists_equiv_degree_zero U Q cQ
  obtain ⟨eX, hX⟩ := GluedSanity.exists_equiv_degree_zero U (P.sum Q)
    (S.map (Manifold.boundarySum P Q) (S.sumEquiv _ _ (cP, cQ)))
  let ι : {x // S.bd x = cP} × {z // S.bd z = cQ} ≃ {w : S.Field (P.sum Q) //
      S.bd w = S.map (Manifold.boundarySum P Q) (S.sumEquiv _ _ (cP, cQ))} :=
    (Equiv.subtypeProdEquivProd (p := fun x => S.bd x = cP) (q := fun z => S.bd z = cQ)).symm.trans
      ((S.sumEquiv P Q).subtypeEquiv fun p => by
        rw [S.bd_sumEquiv P Q p.1 p.2, (S.map _).injective.eq_iff,
          (S.sumEquiv _ _).injective.eq_iff, Prod.mk.injEq])
  let sX : ↥(S.withBoundary K (P.sum Q)
      (S.map (Manifold.boundarySum P Q) (S.sumEquiv _ _ (cP, cQ)))) ≃ₗ[K]
        ({w : S.Field (P.sum Q) //
          S.bd w = S.map (Manifold.boundarySum P Q) (S.sumEquiv _ _ (cP, cQ))} →₀ K) :=
    Finsupp.supportedEquivFinsupp _
  let E : TensorProduct K ({x // S.bd x = cP} →₀ K) ({z // S.bd z = cQ} →₀ K) ≃ₗ[K] _ :=
    TensorProduct.congr ((Finsupp.supportedEquivFinsupp {x | S.bd x = cP}).symm.trans eP.symm)
    ((Finsupp.supportedEquivFinsupp {z | S.bd z = cQ}).symm.trans eQ.symm)
  let F := ((finsuppTensorFinsupp' K _ _).trans (Finsupp.domLCongr ι)).trans
    (sX.symm.trans eX.symm)
  suffices key : (HomologicalComplex.ιTensorObj (U.gluedBlobComplex P cP)
        (U.gluedBlobComplex Q cQ) 0 0 0 rfl ≫
      (U.blobUnion cP cQ).f 0).hom ∘ₗ E.toLinearMap =
        F.toLinearMap by
    refine (Function.Bijective.of_comp_iff _ E.bijective).1 ?_
    rw [← LinearEquiv.coe_coe, ← LinearMap.coe_comp, key]
    exact F.bijective
  refine TensorProduct.ext (Finsupp.lhom_ext fun a r => Finsupp.lhom_ext fun b s => ?_)
  have hsingle : ∀ {M : Manifold (n + 1)} {c : S.Field M.boundary}
      (e : (U.gluedBlobComplex M c).X 0 ≃ₗ[K] ↥(S.withBoundary K M c))
      (_ : ∀ x : ↥(S.withBoundary K M c), e (diagram U M c ![] x.1) = x)
      (a : {x // S.bd x = c}) (r : K),
      e.symm ((Finsupp.supportedEquivFinsupp {x | S.bd x = c}).symm (Finsupp.single a r)) =
        diagram U M c ![] (Finsupp.single a.1 r) := fun e he a r => by
    rw [LinearEquiv.symm_apply_eq]
    refine Eq.trans ?_ (he ⟨_, Finsupp.single_mem_supported K r a.2⟩).symm
    exact Subtype.ext (by simp)
  simp only [LinearMap.compr₂ₛₗ_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, E, F,
    TensorProduct.mk_apply, TensorProduct.congr_tmul, LinearEquiv.trans_apply,
    finsuppTensorFinsupp'_single_tmul_single, Finsupp.domLCongr_single]
  rw [hsingle eP hP a r, hsingle eQ hQ b s, hsingle eX hX, ModuleCat.hom_comp, LinearMap.comp_apply]
  refine (U.blobUnion_gen (i := 0) (j := 0) (m := 0) rfl (B := ![]) (D := ![]) ?_ ?_).trans ?_
  · exact (GluedSanity.gluedBlobLabels_empty U P cP _).ge (Finsupp.single_mem_supported K r a.2)
  · exact (GluedSanity.gluedBlobLabels_empty U Q cQ _).ge (Finsupp.single_mem_supported K s b.2)
  · refine congrArg₂ (diagram U _ _) (funext fun i => i.elim0) ?_
    rw [pairFields_single]
    simp [ι, Equiv.subtypeProdEquivProd]

/-- **Disjoint union**: over a field the complex of a disjoint union is, in every degree, the tensor
product of those of the parts, by the disjoint union of diagrams. -/
theorem blobUnion_bijective {K : Type w} [Field K] (U : S.LocalRelations K)
    (P Q : Manifold (n + 1)) (cP : S.Field P.boundary) (cQ : S.Field Q.boundary) (m : ℕ) :
    Function.Bijective ((U.blobUnion cP cQ).f m).hom :=
  QuantisationTheory.BlobPair.blobUnion_bijective U cP cQ m

end Homeomorphisms

section Model

open MapModel ManifoldSanity LocalRelationsSanity

/-- The zero map. -/
def zero (X : Manifold 1) : (maps 1 ℝ).Field X := ⟨⟨fun _ => 0, continuous_const⟩, le_rfl⟩

/-- The boundary value of the zero map. -/
abbrev zeroEnds : (maps 1 ℝ).Field interval.boundary := (maps 1 ℝ).bd (zero interval)

/-- The image of two diagrams under the disjoint union. -/
abbrev united (U : (maps 1 ℝ).LocalRelations ℚ) {i j m : ℕ} (h : i + j = m)
    (A : (U.gluedBlobComplex interval zeroEnds).X i)
    (D : (U.gluedBlobComplex interval zeroEnds).X j) :
    (U.gluedBlobComplex (interval.sum interval) (sumBoundary zeroEnds zeroEnds)).X m :=
  ((U.blobUnion zeroEnds zeroEnds).f m).hom ((HomologicalComplex.ιTensorObj
    (U.gluedBlobComplex interval zeroEnds) (U.gluedBlobComplex interval zeroEnds) i j m h).hom
      (A ⊗ₜ D))

/-- Two intervals side by side pair to a non-zero chain without blobs, for all relations. -/
theorem blobUnion_sideBySide (U : (maps 1 ℝ).LocalRelations ℚ) :
    united U (rfl : 0 + 0 = 0)
      (diagram U interval zeroEnds ![] (Finsupp.single (zero interval) 1))
      (diagram U interval zeroEnds ![] (Finsupp.single (zero interval) 1)) ≠ 0 := fun h => by
  have hz := (single_mem_labels U zeroEnds (zero interval) rfl)
  have h0 := eq_zero_of_gen_eq_zero _ _ (fun i => absurd i.2 (by omega))
    (mem_appendTuple _ _ (pairFields interval interval) U.pairFields_mem_append rfl hz hz)
    ((U.blobUnion_gen (rfl : 0 + 0 = 0) hz hz).symm.trans h)
  rw [pairFields_single, mul_one] at h0
  exact one_ne_zero (Finsupp.single_eq_zero.1 h0)

/-- The interval with a second one attached to its end. -/
abbrev attached : GluingSequence (interval.sum point.prodInterval) doubled :=
  oneStep attachEnd

/-- Two maps that agree at the seam pair to a non-zero chain on `[0, 2]`. -/
theorem blobPair_attachEnd (U : (maps 1 ℝ).LocalRelations ℚ) :
    ∃ (cX : (maps 1 ℝ).Field doubled.boundary)
      (hd : Glues attachEnd zeroEnds ((maps 1 ℝ).bd (zero point.prodInterval)) cX),
      paired U hd (rfl : 0 + 0 = 0)
        (diagram U interval zeroEnds ![] (Finsupp.single (zero interval) 1))
        (diagram U point.prodInterval _ ![] (Finsupp.single (zero point.prodInterval) 1)) ≠ 0 := by
  let a := zero interval
  let b := zero point.prodInterval
  obtain ⟨w, hw⟩ := (exists_glueMaps_iff (T := ℝ) (n := 1) attachEnd
    ((maps 1 ℝ).sumEquiv _ _ (a, b))).2 fun _ => rfl
  have hd : Glues attachEnd zeroEnds ((maps 1 ℝ).bd b) ((maps 1 ℝ).bd w) := by
    have h := ActionSanity.gluesTo_attachEnd_of_glue (maps 1 ℝ) _ w hw
    rwa [(maps 1 ℝ).bd_sumEquiv] at h
  have hs : (maps 1 ℝ).glueAlong attached ((maps 1 ℝ).sumEquiv _ _ (a, b)) = some w :=
    Option.bind_eq_some_iff.2 ⟨w, hw, congrArg some ((maps 1 ℝ).map_refl _ w)⟩
  refine ⟨_, hd, fun h => ?_⟩
  exact one_ne_zero (Finsupp.single_eq_zero.1 (eq_zero_of_gen_eq_zero _ _
    (Function.injective_of_subsingleton _) (single_mem_labels U _ w rfl)
    ((blobPair_single U hd a b w rfl rfl hs).symm.trans h)))

/-- The constant map `1`. -/
def one (X : Manifold 1) : (maps 1 ℝ).Field X := ⟨⟨fun _ => 1, continuous_const⟩, le_rfl⟩

/-- Two maps that disagree at the seam do not meet the condition of the pairing. -/
theorem not_pairable (cX : (maps 1 ℝ).Field doubled.boundary) :
    ¬ Glues attachEnd zeroEnds ((maps 1 ℝ).bd (one point.prodInterval)) cX := by
  intro h
  obtain ⟨v, hv, -⟩ := h.exists_glue ((maps 1 ℝ).sumEquiv _ _ (zero _, one _))
    ((maps 1 ℝ).bd_sumEquiv _ _ _ _)
  have := (exists_glueMaps_iff attachEnd _).1 ⟨v, hv⟩ PUnit.unit
  change (0 : ℝ) = 1 at this
  norm_num at this

/-- The interval as a blob of itself. -/
def whole : GluedBlob interval := parametrisations (M := interval) (P := interval) id

/-- The interval is a ball. -/
theorem isBall_interval : interval.IsBall := by
  let φ : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
    ((EuclideanSpace.equiv (Fin 1) ℝ).trans
      (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)).toHomeomorph
  exact ⟨(iccHomeoI (-1 : ℝ) 1 (by norm_num)).symm.trans (φ.subtype fun v => by
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_one,
      Real.norm_eq_abs, Real.sqrt_sq (abs_nonneg _)]
    exact abs_le).symm⟩

/-- A map that vanishes at the two ends only. -/
def bump : (maps 1 ℝ).Field interval :=
  ⟨⟨fun t => (t : unitInterval).1 * (1 - (t : unitInterval).1), by fun_prop⟩, le_rfl⟩

theorem bd_bump : (maps 1 ℝ).bd bump = zeroEnds := MapField.ext fun x => by
  show bump.1 (interval.boundaryIncl x) = 0
  rcases (boundary_interval _).1 (mem_range_self x) with h | h <;> rw [h] <;> simp [bump]

theorem bump_ne_zero : bump ≠ zero interval := fun h => by
  have := congrArg (fun f => f.1 (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval)) h
  simp [bump, zero] at this
  norm_num at this

/-- The relations modulo homotopy relative to the boundary. -/
abbrev homotopy : (maps 1 ℝ).LocalRelations ℚ := homotopic ℝ 0 ℚ

/-- The difference of the two maps. -/
abbrev difference : (maps 1 ℝ).LinearFields ℚ interval :=
  Finsupp.single (zero interval) 1 - Finsupp.single bump 1

/-- A field on a sum with an empty manifold is that of the component. -/
theorem exists_sumEquiv_map {E : Manifold 1} [IsEmpty E] (e : interval.sum E ≃ₜ interval)
    (a : (maps 1 ℝ).Field interval) (r : (maps 1 ℝ).Field E) :
    ∃ f, (maps 1 ℝ).sumEquiv interval E (f, r) = (maps 1 ℝ).map e.symm a := by
  obtain ⟨⟨f, r'⟩, h⟩ := ((maps 1 ℝ).sumEquiv interval E).surjective ((maps 1 ℝ).map e.symm a)
  exact ⟨f, (congrArg (fun r'' => (maps 1 ℝ).sumEquiv interval E (f, r''))
    (MapField.ext fun x => isEmptyElim x)).trans h⟩

/-- Real maps with the same boundary value are homotopic relative to the boundary. -/
theorem rel_of_bd_eq {f g : (maps 1 ℝ).Field interval} (h : (maps 1 ℝ).bd f = (maps 1 ℝ).bd g) :
    Rel f g :=
  ⟨{ toFun := fun w => (1 - (w.1 : ℝ)) * f.1 w.2 + (w.1 : ℝ) * g.1 w.2
     continuous_toFun := by fun_prop
     map_zero_left := fun x => by simp
     map_one_left := fun x => by simp
     prop' := fun t x hx => by
       have : f.1 x = g.1 x := congrArg (fun F => F.1 ⟨x, hx⟩) h
       show (1 - (t : ℝ)) * f.1 x + (t : ℝ) * g.1 x = f.1 x
       rw [← this]; ring }⟩

/-- Their difference labels the interval as a blob. -/
theorem difference_mem_whole :
    difference ∈ homotopy.gluedBlobLabels interval zeroEnds ![whole] := by
  let none : Manifold 1 :=
    { carrier := Empty
      isTopologicalManifold := ⟨inferInstance, inferInstance, fun x => x.elim⟩ }
  have : IsEmpty none := inferInstanceAs (IsEmpty Empty)
  let e₀ : interval.sum none ≃ₜ interval := Homeomorph.sumEmpty interval Empty
  have hat : IsGluedBlobAt (.homeo (Homeomorph.refl interval)) whole
      (.homeo (Homeomorph.refl interval)) (.homeo (Homeomorph.refl interval)) e₀ :=
    ⟨.here _, isBall_interval, rfl⟩
  have hbd : difference ∈ (maps 1 ℝ).withBoundary ℚ interval zeroEnds :=
    sub_mem (Finsupp.single_mem_supported ℚ 1 rfl) (Finsupp.single_mem_supported ℚ 1 bd_bump)
  refine Submodule.subset_span ⟨hbd, Function.injective_of_subsingleton _, interval,
    .homeo (Homeomorph.refl _), difference,
    fun i => Subsingleton.elim 0 i ▸ ⟨_, _, _, _, _, _, hat⟩, fun _ _ => rfl, ?_, fun i _ =>
      Subsingleton.elim 0 i ▸ ⟨_, _, _, _, _, _, isBall_interval, hat, ?_⟩⟩
  · simp [glueLinear, glueAlong_refl, map_sub]
  · refine (Submodule.mem_iInf _).2 fun r => ?_
    obtain ⟨f, hf⟩ := exists_sumEquiv_map e₀ (zero interval) r
    obtain ⟨g, hg⟩ := exists_sumEquiv_map e₀ bump r
    have hbd : (maps 1 ℝ).bd f = (maps 1 ℝ).bd g := by
      have h := congrArg ((maps 1 ℝ).map (Manifold.boundaryMap e₀.symm)) bd_bump.symm
      rw [← (maps 1 ℝ).bd_map, ← (maps 1 ℝ).bd_map, ← hf, ← hg, (maps 1 ℝ).bd_sumEquiv,
        (maps 1 ℝ).bd_sumEquiv] at h
      exact (Prod.ext_iff.1 (((maps 1 ℝ).sumEquiv _ _).injective
        (((maps 1 ℝ).map _).injective h))).1
    refine Submodule.mem_comap.2 (Submodule.mem_iSup_of_mem ((maps 1 ℝ).bd f) ?_)
    convert sub_mem_homotopic (K := ℚ) isBall_interval (rel_of_bd_eq hbd) using 1
    simp only [glueLinear, map_sub, Finsupp.linearCombination_single, glueAlong_refl, mapLinear,
      LinearMap.comp_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, one_smul,
      Option.elim_some, ← hf, ← hg, slice, Finsupp.lcomapDomain, LinearMap.coe_mk, AddHom.coe_mk,
      Finsupp.comapDomain_single]

/-- Two intervals side by side, each a blob labelled by the difference: a non-zero diagram with
two blobs. -/
theorem blobUnion_blobs :
    united homotopy (rfl : 1 + 1 = 2)
      (diagram homotopy interval zeroEnds ![whole] difference)
      (diagram homotopy interval zeroEnds ![whole] difference) ≠ 0 := fun h => by
  let l : GluedBlob (interval.sum interval) := pushBlob ⟨Sum.inl, continuous_inl⟩ whole
  let r : GluedBlob (interval.sum interval) := pushBlob ⟨Sum.inr, continuous_inr⟩ whole
  have hne : l ≠ r := fun e => by
    have e' := congrArg blobSupport e
    simp only [l, r, blobSupport_pushBlob, whole,
      blobSupport_parametrisations isBall_interval continuous_id, range_id] at e'
    obtain ⟨q, -, hq⟩ := e'.subset (mem_image_of_mem _ (mem_univ (0 : unitInterval)))
    exact Sum.inr_ne_inl hq
  have h0 := eq_zero_of_gen_eq_zero _ _ ?_
    (mem_appendTuple _ _ (pairFields interval interval) homotopy.pairFields_mem_append rfl
      difference_mem_whole difference_mem_whole)
    ((homotopy.blobUnion_gen (rfl : 1 + 1 = 2) difference_mem_whole
      difference_mem_whole).symm.trans h)
  · have := congrArg (fun z : (maps 1 ℝ).LinearFields ℚ (interval.sum interval) =>
      z ((maps 1 ℝ).sumEquiv interval interval (zero interval, zero interval))) h0
    simp [pairFields_apply, Finsupp.single_eq_of_ne' bump_ne_zero] at this
  · intro i j hij
    fin_cases i <;> fin_cases j
    exacts [rfl, (hne hij).elim, (hne hij.symm).elim, rfl]

/-- The map `t ↦ t (2 - t)` of `[0, 2]`, which vanishes at the ends and not at the seam. -/
def hump : (maps 1 ℝ).Field doubled :=
  ⟨⟨fun t => (t : Set.Icc (0 : ℝ) 2).1 * (2 - (t : Set.Icc (0 : ℝ) 2).1),
    (continuous_subtype_val.mul (continuous_const.sub continuous_subtype_val))⟩, le_rfl⟩

/-- **Far from an isomorphism**: with zero at the seam and at the ends the pairing misses the map
`t ↦ t (2 - t)`, for all relations. -/
theorem blobPair_attachEnd_not_surjective (U : (maps 1 ℝ).LocalRelations ℚ) :
    ∃ (cX : (maps 1 ℝ).Field doubled.boundary)
      (hd : Glues attachEnd zeroEnds ((maps 1 ℝ).bd (zero point.prodInterval)) cX),
      ¬ Function.Surjective
        ((U.blobPair attachEnd zeroEnds ((maps 1 ℝ).bd (zero point.prodInterval)) cX hd).f 0).hom
      := by
  let a := zero interval
  let b := zero point.prodInterval
  obtain ⟨w, hw⟩ := (exists_glueMaps_iff (T := ℝ) (n := 1) attachEnd
    ((maps 1 ℝ).sumEquiv _ _ (a, b))).2 fun _ => rfl
  have hd : Glues attachEnd zeroEnds ((maps 1 ℝ).bd b) ((maps 1 ℝ).bd w) := by
    have h := ActionSanity.gluesTo_attachEnd_of_glue (maps 1 ℝ) _ w hw
    rwa [(maps 1 ℝ).bd_sumEquiv] at h
  have hz : ∀ x, w.1 x = 0 := fun x => by
    obtain ⟨y, rfl⟩ := attachEnd.proj_surjective x
    rw [glueMaps_eq_some.1 hw y]
    rcases y with y | y <;> rfl
  have hbd : (maps 1 ℝ).bd hump = (maps 1 ℝ).bd w := MapField.ext fun x => by
    show hump.1 (doubled.boundaryIncl x) = w.1 (doubled.boundaryIncl x)
    rw [hz]
    rcases (ActionSanity.boundary_doubled _).1 x.2 with h | h
    · show (x.1 : Set.Icc (0 : ℝ) 2).1 * (2 - (x.1 : Set.Icc (0 : ℝ) 2).1) = 0
      rw [h]; ring
    · show (x.1 : Set.Icc (0 : ℝ) 2).1 * (2 - (x.1 : Set.Icc (0 : ℝ) 2).1) = 0
      rw [h]; ring
  refine ⟨_, hd, fun hs => QuantisationTheory.BlobPair.notMem_range_blobPair_zero U hd hump hbd
    (fun f g hf _ h => ?_) (hs _)⟩
  have h1 := (glueAlong_eq_some attached _ _).1 h (Sum.inl (1 : unitInterval))
  have hend : ((1 : unitInterval) : interval) ∈ interval.boundarySet := by
    obtain ⟨q, hq⟩ := (boundary_interval (1 : unitInterval)).2 (Or.inr rfl)
    exact hq ▸ q.2
  have h2 : f.1 (1 : unitInterval) = 0 := congrArg (fun F => F.1 ⟨_, hend⟩) hf
  change (1 : ℝ) * (2 - 1) = f.1 (1 : unitInterval) at h1
  rw [h2] at h1
  norm_num at h1

end Model

end BlobComplex.DisjointUnionSanity

end
