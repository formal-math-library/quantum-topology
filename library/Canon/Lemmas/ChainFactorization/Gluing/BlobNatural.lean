/-
Homeomorphisms and the gluing map of a pair.
-/
import Canon.BlobComplex.DisjointUnion

/-!
# Homeomorphisms and the gluing map of a pair

The action of homeomorphisms on blob complexes is functorial, and the gluing map of a pair is
natural: homeomorphisms of the two pieces and of the glued manifold that commute with the
projections commute with it.

## Main results

* `BlobComplex.SystemOfFields.LocalRelations.blobMap_gen`: the action on generators.
* `BlobComplex.SystemOfFields.LocalRelations.blobPair_natural`: naturality of the gluing map.
-/

open CategoryTheory MonoidalCategory

universe w

noncomputable section

namespace ChainFactorization

variable {R : Type w} [CommRing R] {X Y U X' Y' U' : ChainComplex (ModuleCat.{w} R) ℕ}

/-- A square of pairings commutes once it does on homogeneous elements. -/
theorem natural_of_apply (f : X ⊗ Y ⟶ U) (f' : X' ⊗ Y' ⟶ U') (a : X ⟶ X') (b : Y ⟶ Y')
    (c : U ⟶ U')
    (H : ∀ {i j m : ℕ} (h : i + j = m) (x : X.X i) (y : Y.X j),
      (c.f m).hom ((f.f m).hom ((HomologicalComplex.ιTensorObj X Y i j m h).hom (x ⊗ₜ y))) =
        (f'.f m).hom ((HomologicalComplex.ιTensorObj X' Y' i j m h).hom
          ((a.f i).hom x ⊗ₜ (b.f j).hom y))) :
    f ≫ c = (a ⊗ₘ b) ≫ f' := by
  ext m : 1
  refine HomologicalComplex.mapBifunctor.hom_ext fun i j (h : i + j = m) => ?_
  apply ModuleCat.hom_ext
  apply TensorProduct.ext
  ext x y
  refine (H h x y).trans (congrArg (f'.f m).hom ?_)
  exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (HomologicalComplex.ι_mapBifunctorMap a b
    (curriedTensor (ModuleCat R)) (ComplexShape.down ℕ) i j m h)) (x ⊗ₜ y)).symm

end ChainFactorization

namespace BlobComplex.SystemOfFields.LocalRelations

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [CommRing K] (U : S.LocalRelations K)

/-- The action of a homeomorphism on generators. -/
theorem blobMap_gen {M M' : Manifold (n + 1)} (e : M ≃ₜ M') {c : S.Field M.boundary}
    {c' : S.Field M'.boundary} (hc : S.map (Manifold.boundaryMap e) c = c') {m : ℕ}
    {B : Fin m → GluedBlob M} {x : S.LinearFields K M} (hx : x ∈ U.gluedBlobLabels M c B) :
    ((U.blobMap e c c' hc).f m).hom
        (SignedComplex.gen _ (fun B σ => U.gluedBlobLabels_comp_perm M c B σ) B x) =
      SignedComplex.gen _ (fun B σ => U.gluedBlobLabels_comp_perm M' c' B σ)
        (pushBlob (GluingSequence.homeo e).proj ∘ B) (S.glueLinear K (.homeo e) x) :=
  SignedComplex.chainsMap_gen (fun B σ => U.gluedBlobLabels_comp_perm M c B σ)
    (fun B σ => U.gluedBlobLabels_comp_perm M' c' B σ) (pushBlob (GluingSequence.homeo e).proj) _
    (fun _ B _ hy => U.glueLinear_mem_gluedBlobLabels (.homeo e) c c'
      (fun v hv => ⟨S.map e v, rfl, by rw [S.bd_map, hv, hc]⟩) B hy) B hx

/-- The image of a label under a homeomorphism is a label. -/
theorem glueLinear_homeo_mem {M M' : Manifold (n + 1)} (e : M ≃ₜ M') {c : S.Field M.boundary}
    {c' : S.Field M'.boundary} (hc : S.map (Manifold.boundaryMap e) c = c') {m : ℕ}
    {B : Fin m → GluedBlob M} {x : S.LinearFields K M} (hx : x ∈ U.gluedBlobLabels M c B) :
    S.glueLinear K (.homeo e) x ∈
      U.gluedBlobLabels M' c' (pushBlob (GluingSequence.homeo e).proj ∘ B) :=
  U.glueLinear_mem_gluedBlobLabels (.homeo e) c c'
    (fun v hv => ⟨S.map e v, rfl, by rw [S.bd_map, hv, hc]⟩) B hx

/-- The identity acts as the identity. -/
theorem blobMap_refl' {M : Manifold (n + 1)} (e : M ≃ₜ M) (he : ∀ p, e p = p)
    (c : S.Field M.boundary) (hc : S.map (Manifold.boundaryMap e) c = c) :
    U.blobMap e c c hc = 𝟙 _ := by
  obtain rfl : e = Homeomorph.refl M := Homeomorph.ext he
  refine HomologicalComplex.hom_ext _ _ fun m => ModuleCat.hom_ext
    (SignedComplex.chains_ext (fun B σ => U.gluedBlobLabels_comp_perm M c B σ) fun B x hx => ?_)
  refine (U.blobMap_gen _ hc hx).trans ?_
  refine congrArg₂ _ (funext fun i => Set.image_id _) ?_
  exact LinearMap.congr_fun (g := LinearMap.id)
    (Finsupp.lhom_ext fun a r => by simp [glueLinear, glueAlong_refl]) x

/-- Composites act by composites. -/
theorem blobMap_comp {M M' M'' : Manifold (n + 1)} (e : M ≃ₜ M') (e' : M' ≃ₜ M'')
    (e'' : M ≃ₜ M'') (he : ∀ p, e'' p = e' (e p)) (c : S.Field M.boundary)
    (c' : S.Field M'.boundary) (c'' : S.Field M''.boundary)
    (hc : S.map (Manifold.boundaryMap e) c = c') (hc' : S.map (Manifold.boundaryMap e') c' = c'')
    (hc'' : S.map (Manifold.boundaryMap e'') c = c'') :
    U.blobMap e'' c c'' hc'' = U.blobMap e c c' hc ≫ U.blobMap e' c' c'' hc' := by
  obtain rfl : e'' = e.trans e' := Homeomorph.ext he
  refine HomologicalComplex.hom_ext _ _ fun m => ModuleCat.hom_ext
    (SignedComplex.chains_ext (fun B σ => U.gluedBlobLabels_comp_perm M c B σ) fun B x hx => ?_)
  refine (U.blobMap_gen _ hc'' hx).trans ?_
  refine Eq.trans ?_ ((congrArg ((U.blobMap e' c' c'' hc').f m).hom (U.blobMap_gen e hc hx)).trans
    (U.blobMap_gen e' hc' (U.glueLinear_homeo_mem e hc hx))).symm
  refine congrArg₂ _ (funext fun i =>
    (pushBlob_pushBlob (GluingSequence.homeo e).proj (GluingSequence.homeo e').proj (B i)).symm) ?_
  have hlin : S.glueLinear K (.homeo (e.trans e')) =
      S.glueLinear K (.homeo e') ∘ₗ S.glueLinear K (.homeo e) :=
    glueLinear_of_bind fun a => congrArg some (S.map_trans e e' a)
  exact LinearMap.congr_fun hlin x

/-- The chain of a field without blobs. -/
def fieldChain {M : Manifold (n + 1)} (c : S.Field M.boundary) (a : S.Field M) :
    (U.gluedBlobComplex M c).X 0 :=
  SignedComplex.gen (fun _ B => U.gluedBlobLabels M c B)
    (fun B σ => U.gluedBlobLabels_comp_perm M c B σ) Fin.elim0 (Finsupp.single a (1 : K))

/-- A field is a label of no blobs. -/
theorem single_mem_gluedBlobLabels {M : Manifold (n + 1)} {c : S.Field M.boundary}
    {a : S.Field M} (ha : S.bd a = c) (B : Fin 0 → GluedBlob M) :
    Finsupp.single a (1 : K) ∈ U.gluedBlobLabels M c B := by
  refine Submodule.subset_span ⟨Finsupp.single_mem_supported K 1 ha,
    Function.injective_of_subsingleton _, M, .homeo (Homeomorph.refl M), Finsupp.single a 1,
    fun i => i.elim0, fun _ _ => rfl, ?_, fun i => i.elim0⟩
  simp [glueLinear, glueAlong_refl]

/-- A homeomorphism acts on a field without blobs as on fields. -/
theorem blobMap_fieldChain {M M' : Manifold (n + 1)} (e : M ≃ₜ M') {c : S.Field M.boundary}
    {c' : S.Field M'.boundary} (hc : S.map (Manifold.boundaryMap e) c = c') {a : S.Field M}
    (ha : S.bd a = c) :
    ((U.blobMap e c c' hc).f 0).hom (U.fieldChain c a) = U.fieldChain c' (S.map e a) := by
  refine (U.blobMap_gen e hc (U.single_mem_gluedBlobLabels ha _)).trans ?_
  refine congrArg₂ _ (funext fun i => i.elim0) ?_
  exact (Finsupp.linearCombination_single K _ _).trans (one_smul K _)

/-- Two fields without blobs pair to their glued field. -/
theorem blobPair_fieldChain {P Q X : Manifold (n + 1)} (g : Gluing (P.sum Q) X)
    {cP : S.Field P.boundary} {cQ : S.Field Q.boundary} {cX : S.Field X.boundary}
    (hg : S.GluesTo g (sumBoundary cP cQ) cX)
    {a : S.Field P} {b : S.Field Q} {w : S.Field X} (ha : S.bd a = cP) (hb : S.bd b = cQ)
    (hw : S.glueAlong (.glue g (.homeo (Homeomorph.refl X))) (S.sumEquiv P Q (a, b)) = some w) :
    ((U.blobPair g cP cQ cX hg).f 0).hom ((HomologicalComplex.ιTensorObj
        (U.gluedBlobComplex P cP) (U.gluedBlobComplex Q cQ) 0 0 0 rfl).hom
        (U.fieldChain cP a ⊗ₜ U.fieldChain cQ b)) = U.fieldChain cX w := by
  refine (U.blobPair_gen g hg rfl (U.single_mem_gluedBlobLabels ha _)
    (U.single_mem_gluedBlobLabels hb _)).trans ?_
  refine congrArg₂ _ (funext fun i => i.elim0) ?_
  simp [pairFields_single, glueLinear, hw]

/-- The gluing map of a pair commutes with homeomorphisms that commute with the projections. -/
theorem blobPair_natural {P Q X P' Q' X' : Manifold (n + 1)} (g : Gluing (P.sum Q) X)
    (g' : Gluing (P'.sum Q') X') (eP : P ≃ₜ P') (eQ : Q ≃ₜ Q') (eX : X ≃ₜ X')
    {cP : S.Field P.boundary} {cQ : S.Field Q.boundary} {cX : S.Field X.boundary}
    {cP' : S.Field P'.boundary} {cQ' : S.Field Q'.boundary} {cX' : S.Field X'.boundary}
    (hg : S.GluesTo g (sumBoundary cP cQ) cX) (hg' : S.GluesTo g' (sumBoundary cP' cQ') cX')
    (hP : S.map (Manifold.boundaryMap eP) cP = cP')
    (hQ : S.map (Manifold.boundaryMap eQ) cQ = cQ')
    (hX : S.map (Manifold.boundaryMap eX) cX = cX')
    (hl : ∀ p, g'.proj (Sum.inl (eP p)) = eX (g.proj (Sum.inl p)))
    (hr : ∀ q, g'.proj (Sum.inr (eQ q)) = eX (g.proj (Sum.inr q))) :
    U.blobPair g cP cQ cX hg ≫ U.blobMap eX cX cX' hX =
      (U.blobMap eP cP cP' hP ⊗ₘ U.blobMap eQ cQ cQ' hQ) ≫ U.blobPair g' cP' cQ' cX' hg' := by
  let d : GluingSequence (P.sum Q) X := .glue g (.homeo (Homeomorph.refl X))
  let d' : GluingSequence (P'.sum Q') X' := .glue g' (.homeo (Homeomorph.refl X'))
  have hfield : ∀ a b, S.bd a = cP → S.bd b = cQ → ∀ w,
      S.glueAlong d (S.sumEquiv P Q (a, b)) = some w →
        S.glueAlong d' (S.sumEquiv P' Q' (S.map eP a, S.map eQ b)) = some (S.map eX w) := by
    intro a b ha hb w hw
    obtain ⟨w', (hw' : S.glueAlong d' _ = _), -⟩ := exists_glueAlong_pair hg' (S.map eP a) (S.map eQ b) (by rw [S.bd_map, ha, hP])
      (by rw [S.bd_map, hb, hQ])
    rw [hw']
    have A : S.Assembles d.proj (S.sumEquiv P Q (a, b)) w := ⟨d, fun _ => rfl, hw⟩
    have A' : S.Assembles d'.proj (S.map (Manifold.sumMap eP eQ) (S.sumEquiv P Q (a, b))) w' := by
      rw [show S.map (Manifold.sumMap eP eQ) (S.sumEquiv P Q (a, b)) =
        S.sumEquiv P' Q' (S.map eP a, S.map eQ b) from S.map_sumEquiv eP eQ a b]
      exact ⟨d', fun _ => rfl, hw'⟩
    refine congrArg some ((Assembles.precomp_homeo _ A').unique
      ((A.comp_homeo eX).congr_map ?_))
    rintro (p | q)
    exacts [(hl p).symm, (hr q).symm]
  have hlinear : ∀ x z, x ∈ S.withBoundary K P cP → z ∈ S.withBoundary K Q cQ →
      S.glueLinear K (.homeo eX) (S.glueLinear K d (pairFields P Q x z)) =
        S.glueLinear K d' (pairFields P' Q' (S.glueLinear K (.homeo eP) x)
          (S.glueLinear K (.homeo eQ) z)) := by
    intro x z hx hz
    simp only [withBoundary, Finsupp.supported_eq_span_single] at hx hz
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h h' => by simp [h, h'])
      (fun r _ _ h => by simp [h]) hx
    rintro _ ⟨a, ha, rfl⟩
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h h' => by simp [h, h'])
      (fun r _ _ h => by simp [h]) hz
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨w, (hw : S.glueAlong d _ = _), -⟩ := exists_glueAlong_pair hg a b ha hb
    have hmap : ∀ {M M' : Manifold (n + 1)} (e : M ≃ₜ M') v,
        S.glueLinear K (.homeo e) (Finsupp.single v 1) = Finsupp.single (S.map e v) 1 :=
      fun e v => (Finsupp.linearCombination_single K _ _).trans (one_smul K _)
    have hglue : ∀ {M M' : Manifold (n + 1)} (e : GluingSequence M M') v v',
        S.glueAlong e v = some v' →
          S.glueLinear K e (Finsupp.single v 1) = Finsupp.single v' 1 := fun e v v' hv =>
      (Finsupp.linearCombination_single K _ _).trans
        ((congrArg ((1 : K) • ·) (congrArg
          (fun o => o.elim (0 : S.LinearFields K _) (Finsupp.single · (1 : K))) hv)).trans
          (one_smul K _))
    rw [pairFields_single, mul_one, hglue d _ w hw, hmap eX w, hmap eP a, hmap eQ b,
      pairFields_single, mul_one, hglue d' _ _ (hfield a b ha hb w hw)]
  refine ChainFactorization.natural_of_apply _ _ _ _ _ fun {i j m} h x y => ?_
  let A := (TensorProduct.mk K ((U.gluedBlobComplex P cP).X i)
    ((U.gluedBlobComplex Q cQ).X j)).compr₂
      (((U.blobMap eX cX cX' hX).f m).hom ∘ₗ ((U.blobPair g cP cQ cX hg).f m).hom ∘ₗ
        (HomologicalComplex.ιTensorObj (U.gluedBlobComplex P cP) (U.gluedBlobComplex Q cQ)
          i j m h).hom)
  let A' := (TensorProduct.mk K ((U.gluedBlobComplex P' cP').X i)
    ((U.gluedBlobComplex Q' cQ').X j)).compr₂
      (((U.blobPair g' cP' cQ' cX' hg').f m).hom ∘ₗ
        (HomologicalComplex.ιTensorObj (U.gluedBlobComplex P' cP') (U.gluedBlobComplex Q' cQ')
          i j m h).hom)
  suffices key : A = A'.compl₁₂ ((U.blobMap eP cP cP' hP).f i).hom
      ((U.blobMap eQ cQ cQ' hQ).f j).hom from congr($key x y)
  refine SignedComplex.chains_ext (fun B σ => U.gluedBlobLabels_comp_perm P cP B σ) fun B x hx => ?_
  refine SignedComplex.chains_ext (fun B σ => U.gluedBlobLabels_comp_perm Q cQ B σ) fun D z hz => ?_
  show ((U.blobMap eX cX cX' hX).f m).hom (((U.blobPair g cP cQ cX hg).f m).hom _) =
    A' (((U.blobMap eP cP cP' hP).f i).hom _) (((U.blobMap eQ cQ cQ' hQ).f j).hom _)
  rw [U.blobMap_gen eP hP hx, U.blobMap_gen eQ hQ hz]
  refine (congrArg _ (U.blobPair_gen g hg h hx hz)).trans ?_
  refine (U.blobMap_gen eX hX (SignedComplex.mem_appendTuple _ _
    ((pairFields P Q).compr₂ (S.glueLinear K d)) (U.glueLinear_pairFields_mem hg) h hx
    hz)).trans ?_
  refine Eq.trans ?_ (U.blobPair_gen g' hg' h (U.glueLinear_homeo_mem eP hP hx)
    (U.glueLinear_homeo_mem eQ hQ hz)).symm
  refine congrArg₂ _ (funext fun l => ?_)
    (hlinear x z (U.mem_withBoundary_of_mem hx) (U.mem_withBoundary_of_mem hz))
  by_cases hlt : (l : ℕ) < i
  · simp only [Function.comp_apply, SignedComplex.appendTuple_of_lt _ _ h _ _ l hlt,
      pushBlob_pushBlob]
    exact congrArg (fun F => pushBlob F _) (ContinuousMap.ext fun p => (hl p).symm)
  · simp only [Function.comp_apply, SignedComplex.appendTuple_of_le _ _ h _ _ l (not_lt.1 hlt),
      pushBlob_pushBlob]
    exact congrArg (fun F => pushBlob F _) (ContinuousMap.ext fun q => (hr q).symm)

end BlobComplex.SystemOfFields.LocalRelations

end
