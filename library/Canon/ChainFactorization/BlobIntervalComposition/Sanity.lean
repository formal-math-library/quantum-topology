import Canon.BlobComplex.BoundaryFields
import Canon.BlobComplex.DisjointUnion
import Canon.ChainFactorization.IntervalCategory
import Canon.Lemmas.ChainFactorization.Gluing.BlobNatural
import Canon.Lemmas.ChainFactorization.Gluing.CutOpen
import Canon.Lemmas.ChainFactorization.Gluing.CylinderMaps
import Canon.BlobComplex.BoundaryFields.Sanity
import Canon.BlobComplex.Glued.Sanity
import Canon.Lemmas.ChainFactorization.Blob.MapModel

/-!
# Constant fields and blob complexes

In the fields of maps to a space, two constant fields glue to the constant field.
-/

noncomputable section

namespace BlobComplex.BlobIntervalCompositionSanity

open Set CategoryTheory MonoidalCategory

open MapModel ManifoldSanity SystemOfFields ChainFactorization ChainFactorization.IntervalCollar
open BoundaryFieldsSanity

/-- Two fields that glue give a chain that is not zero. -/
theorem blobPair_ne_zero (U : (maps 1 Unit).LocalRelations ℚ) {P Q X : Manifold 1}
    (g : Gluing (P.sum Q) X) {cP : (maps 1 Unit).Field P.boundary}
    {cQ : (maps 1 Unit).Field Q.boundary} {cX : (maps 1 Unit).Field X.boundary}
    (hg : (maps 1 Unit).GluesTo g (sumBoundary cP cQ) cX) :
    (U.blobPair g cP cQ cX hg).f 0 ≠ 0 := by
  intro h
  let one : ∀ M : Manifold 1, (maps 1 Unit).Field M := fun _ =>
    ⟨⟨fun _ => (), continuous_const⟩, le_rfl⟩
  have huniq : ∀ {j : ℕ} {M : Manifold j} (a b : (maps 1 Unit).Field M), a = b :=
    fun _ _ => MapField.ext fun _ => rfl
  have hmem : ∀ (M : Manifold 1) (c : (maps 1 Unit).Field M.boundary),
      Finsupp.single (one M) (1 : ℚ) ∈ U.gluedBlobLabels M c (Fin.elim0 : Fin 0 → GluedBlob M) :=
    fun M c => (GluedSanity.gluedBlobLabels_empty U M c _).symm ▸
      Finsupp.single_mem_supported ℚ 1 (huniq _ _)
  have hw : (maps 1 Unit).glueAlong (.glue g (.homeo (Homeomorph.refl X)))
      ((maps 1 Unit).sumEquiv P Q (one P, one Q)) = some (one X) :=
    (glueAlong_eq_some _ _ _).2 fun r => by rcases r with r | r <;> rfl
  have e := (U.blobPair_gen g hg (m := 0) rfl (hmem P cP) (hmem Q cQ)).symm.trans
    (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) _)
  rw [show SignedComplex.appendTuple _ _ (rfl : 0 + 0 = 0) (Fin.elim0 : Fin 0 → GluedBlob P)
      (Fin.elim0 : Fin 0 → GluedBlob Q) = Fin.elim0 from funext fun l => l.elim0,
    pairFields_single, SystemOfFields.glueLinear, Finsupp.linearCombination_single, hw,
    Option.elim_some, mul_one, one_smul] at e
  let hp : ∀ {m} (B : Fin m → GluedBlob X) (σ : Equiv.Perm (Fin m)),
      U.gluedBlobLabels X cX (B ∘ σ) = U.gluedBlobLabels X cX B := fun B σ =>
    U.gluedBlobLabels_comp_perm X cX B σ
  exact one_ne_zero (Finsupp.single_eq_zero.1
    ((SignedComplex.chainsZeroLift_gen _ hp (fun B => (U.gluedBlobLabels X cX B).subtype)
      (hmem X cX)).symm.trans ((congrArg (SignedComplex.chainsZeroLift _ hp fun B =>
        (U.gluedBlobLabels X cX B).subtype) e).trans (LinearMap.map_zero _))))

/-- A complex of diagrams on a manifold without fields of the boundary value vanishes. -/
theorem subsingleton_of_forall_bd_ne {K : Type} [CommRing K] (U : S.LocalRelations K)
    (M : Manifold 1) (c : S.Field M.boundary) (h : ∀ x, S.bd x ≠ c) (m : ℕ) :
    Subsingleton ((U.gluedBlobComplex M c).X m) := by
  refine ⟨fun u v => ?_⟩
  have : ∀ B : Fin m → GluedBlob M, Subsingleton ↥(U.gluedBlobLabels M c B) := fun B =>
    ⟨fun x y => by
      have hw : S.withBoundary K M c = ⊥ := by
        rw [SystemOfFields.withBoundary, Finsupp.supported_eq_span_single,
          show {x | S.bd x = c} = ∅ from Set.eq_empty_of_forall_notMem h, image_empty,
          Submodule.span_empty]
      have hz : ∀ z : ↥(U.gluedBlobLabels M c B), z.1 = 0 := fun z =>
        (Submodule.mem_bot K).1 (hw ▸ U.mem_withBoundary_of_mem z.2)
      exact Subtype.ext ((hz x).trans (hz y).symm)⟩
  exact Quotient.inductionOn₂' u v fun a b =>
    congrArg _ (DFinsupp.ext fun B => (this B).elim _ _)

/-- A field with the boundary value gives a diagram that is not zero. -/
theorem gen_ne_zero (U : S.LocalRelations ℚ) (M : Manifold 1) (c : S.Field M.boundary)
    (x : S.Field M) (hx : S.bd x = c) : Nontrivial ((U.gluedBlobComplex M c).X 0) := by
  let hp : ∀ {m} (B : Fin m → GluedBlob M) (σ : Equiv.Perm (Fin m)),
      U.gluedBlobLabels M c (B ∘ σ) = U.gluedBlobLabels M c B := fun B σ =>
    U.gluedBlobLabels_comp_perm M c B σ
  refine ⟨SignedComplex.gen _ hp Fin.elim0 (Finsupp.single x 1), 0, fun he => ?_⟩
  have hm : Finsupp.single x (1 : ℚ) ∈ U.gluedBlobLabels M c (Fin.elim0 : Fin 0 → GluedBlob M) :=
    (GluedSanity.gluedBlobLabels_empty U M c _).symm ▸ Finsupp.single_mem_supported ℚ 1 hx
  have h := congrArg (SignedComplex.chainsZeroLift _ hp fun B =>
    (U.gluedBlobLabels M c B).subtype) he
  exact one_ne_zero (Finsupp.single_eq_zero.1
    ((SignedComplex.chainsZeroLift_gen _ _ (fun B => (U.gluedBlobLabels M c B).subtype) hm).symm.trans
      (h.trans (LinearMap.map_zero _))))

/-- The constant field `b` on a manifold of dimension `1`. -/
def const {M : Manifold 1} (b : Bool) : S.Field M :=
  ⟨⟨fun _ => b, continuous_const⟩, le_rfl⟩

/-- A glued pair of constant fields is the constant field. -/
theorem glueLinear_const {K : Type} [CommRing K] {P Q X : Manifold 1}
    (g : GluingSequence (P.sum Q) X) (b : Bool) :
    S.glueLinear K g (pairFields P Q (Finsupp.single (const b) 1)
      (Finsupp.single (const b) 1)) = Finsupp.single (const b) 1 := by
  have hg : S.glueAlong g (S.sumEquiv P Q (const b, const b)) = some (const b) :=
    (glueAlong_eq_some g _ _).2 fun r => by rcases r with r | r <;> rfl
  rw [pairFields_single, SystemOfFields.glueLinear,
    Finsupp.linearCombination_single, hg]
  simp

/-- The constant field `b` as a chain without blobs. -/
abbrev constChain {K : Type} [CommRing K] (U : S.LocalRelations K) (M : Manifold 1)
    (c : S.Field M.boundary) (b : Bool) : (U.gluedBlobComplex M c).X 0 :=
  SignedComplex.gen _ (fun B σ => U.gluedBlobLabels_comp_perm M c B σ) Fin.elim0
    (Finsupp.single (const b) 1)

/-- Constant fields pair to the constant field, with coefficient one. -/
theorem blobPair_const {K : Type} [CommRing K] (U : S.LocalRelations K) {P Q X : Manifold 1}
    (g : Gluing (P.sum Q) X) {cP : S.Field P.boundary} {cQ : S.Field Q.boundary}
    {cX : S.Field X.boundary} (b : Bool) (hP : S.bd (const b) = cP) (hQ : S.bd (const b) = cQ)
    (hg : S.GluesTo g (sumBoundary cP cQ) cX) :
    ((U.blobPair g cP cQ cX hg).f 0).hom ((HomologicalComplex.ιTensorObj
        (U.gluedBlobComplex P cP) (U.gluedBlobComplex Q cQ) 0 0 0 rfl).hom
        (constChain U P cP b ⊗ₜ constChain U Q cQ b)) = constChain U X cX b := by
  have hmem : ∀ (M : Manifold 1) (c : S.Field M.boundary), S.bd (const b) = c →
      Finsupp.single (const b) (1 : K) ∈
        U.gluedBlobLabels M c (Fin.elim0 : Fin 0 → GluedBlob M) := fun M c h => by
    rw [GluedSanity.gluedBlobLabels_empty]
    exact Finsupp.single_mem_supported K 1 h
  refine (U.blobPair_gen g hg rfl (hmem P cP hP) (hmem Q cQ hQ)).trans ?_
  exact congrArg₂ _ (funext fun i => i.elim0) (glueLinear_const _ b)

/-- The constant field has the boundary value of the cylinder with equal labels. -/
theorem bd_const_cylinder {s t : ℝ} (h : s < t) (b : Bool) :
    S.bd (const b : S.Field (point.cylinder h)) =
      S.cylinderField point PUnit.unit h (label b) (label b) := by
  refine MapField.ext fun z => ?_
  obtain ⟨h₁, h₂⟩ := cylinderField_ends 0 Bool point PUnit.unit h (label b) (label b) PUnit.unit
  obtain ⟨q, hq⟩ := z
  rcases (point.mem_boundarySet_cylinder h q).1 hq with h' | h' | h'
  · exact h'.elim
  · exact h₁.symm.trans (congrArg _ (Subtype.ext (Prod.ext rfl (Subtype.ext h'.symm))))
  · exact h₂.symm.trans (congrArg _ (Subtype.ext (Prod.ext rfl (Subtype.ext h'.symm))))

end BlobComplex.BlobIntervalCompositionSanity

end
