/-
Homeomorphisms fixing the boundary act on blob complexes, naturally in gluings.
-/
import Canon.BlobComplex.Action
import Canon.ChainFactorization.HomeoRelBoundary.Glue
import Mathlib.CategoryTheory.Endomorphism

/-!
# The representation on a blob complex

The homeomorphisms fixing the boundary act on the blob complex by automorphisms, a product by
the composite, and gluing intertwines the actions.

## Main definitions

* `FieldTheoryResults.BlobAction.blobRepresentation`: the action on `B_*(X; c)`.

## Main results

* `FieldTheoryResults.BlobAction.isIso_blobMap`, `FieldTheoryResults.BlobAction.blobMap_mul`.
* `FieldTheoryResults.BlobAction.blobRepresentation_glue`: compatibility with gluing.
-/

open CategoryTheory BlobComplex BlobComplex.SystemOfFields
  BlobComplex.SystemOfFields.LocalRelations ChainFactorization

universe u v w

noncomputable section

namespace FieldTheoryResults.BlobAction

section Ext

open SignedComplex

variable {k : Type w} [CommRing k] {β : Type u} {L : Type v} [AddCommGroup L] [Module k L]
  {V : ∀ m, (Fin m → β) → Submodule k L}
  {hperm : ∀ {m} (B : Fin m → β) (σ : Equiv.Perm (Fin m)), V m (B ∘ σ) = V m B}
  {hdel : ∀ {m} (B : Fin (m + 1) → β) (i : Fin (m + 1)), V (m + 1) B ≤ V m (B ∘ i.succAbove)}

open Classical in
/-- Chain maps out of a complex of signed tuples agree if they agree on generators. -/
theorem signedComplex_hom_ext {C : ChainComplex (ModuleCat.{max u v} k) ℕ}
    (F G : complex V hperm hdel ⟶ C)
    (h : ∀ m (B : Fin m → β) (x : L), x ∈ V m B →
      F.f m (gen V hperm B x) = G.f m (gen V hperm B x)) : F = G := by
  refine HomologicalComplex.hom_ext F G fun m => ModuleCat.hom_ext
    (Submodule.linearMap_qext _ (DirectSum.linearMap_ext k fun B => LinearMap.ext fun x => ?_))
  simp only [LinearMap.comp_apply]
  have := h m B x.1 x.2
  rwa [gen_eq V hperm B x] at this

end Ext

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [CommRing K] (U : S.LocalRelations K)

/-- The generator with blobs `B` and field `x`. -/
abbrev blobGen (M : Manifold (n + 1)) (c : S.Field M.boundary) {m : ℕ} (B : Fin m → GluedBlob M)
    (x : S.LinearFields K M) : (U.gluedBlobComplex M c).X m :=
  SignedComplex.gen (fun _ B => U.gluedBlobLabels M c B)
    (fun B σ => U.gluedBlobLabels_comp_perm M c B σ) B x

/-- A homeomorphism on a generator. -/
theorem blobMap_gen {M M' : Manifold (n + 1)} (e : M ≃ₜ M') {c : S.Field M.boundary}
    {c' : S.Field M'.boundary} (hc : S.map (Manifold.boundaryMap e) c = c') {m : ℕ}
    {B : Fin m → GluedBlob M} {x : S.LinearFields K M} (hx : x ∈ U.gluedBlobLabels M c B) :
    (U.blobMap e c c' hc).f m (blobGen U M c B x) =
      blobGen U M' c' (pushBlob (GluingSequence.homeo e).proj ∘ B) (S.glueLinear K (.homeo e) x) :=
  SignedComplex.chainsMap_gen _ _ (pushBlob (GluingSequence.homeo e).proj) _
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

/-- Composites act by composites. -/
theorem blobMap_comp {M M' M'' : Manifold (n + 1)} (e : M ≃ₜ M') (e' : M' ≃ₜ M'')
    (c : S.Field M.boundary) (c' : S.Field M'.boundary) (c'' : S.Field M''.boundary)
    (hc : S.map (Manifold.boundaryMap e) c = c') (hc' : S.map (Manifold.boundaryMap e') c' = c'')
    (hc'' : S.map (Manifold.boundaryMap (e.trans e')) c = c'') :
    U.blobMap e c c' hc ≫ U.blobMap e' c' c'' hc' = U.blobMap (e.trans e') c c'' hc'' := by
  refine signedComplex_hom_ext _ _ fun m B x hx => ?_
  show (U.blobMap e' c' c'' hc').f m ((U.blobMap e c c' hc).f m (blobGen U M c B x)) =
    (U.blobMap (e.trans e') c c'' hc'').f m (blobGen U M c B x)
  rw [blobMap_gen U e hc hx, blobMap_gen U e' hc' (glueLinear_homeo_mem U e hc hx),
    blobMap_gen U (e.trans e') hc'' hx]
  have hlin : S.glueLinear K (.homeo (e.trans e')) =
      S.glueLinear K (.homeo e') ∘ₗ S.glueLinear K (.homeo e) :=
    glueLinear_of_bind fun a => congrArg some (S.map_trans e e' a)
  have hB : (pushBlob (GluingSequence.homeo e').proj ∘ pushBlob (GluingSequence.homeo e).proj ∘ B :
      Fin m → GluedBlob M'') = pushBlob (GluingSequence.homeo (e.trans e')).proj ∘ B :=
    funext fun i => (Set.image_image _ _ _).trans rfl
  rw [hlin, ← hB]
  rfl

/-- The identity acts as the identity. -/
theorem blobMap_id (M : Manifold (n + 1)) (c : S.Field M.boundary)
    (hc : S.map (Manifold.boundaryMap (Homeomorph.refl M)) c = c) :
    U.blobMap (Homeomorph.refl M) c c hc = 𝟙 _ := by
  refine signedComplex_hom_ext _ _ fun m B x hx => ?_
  refine (blobMap_gen U _ hc hx).trans ?_
  have hid : S.glueLinear K (.homeo (Homeomorph.refl M)) = LinearMap.id := by
    refine Finsupp.lhom_ext fun a b => ?_
    simp [SystemOfFields.glueLinear, SystemOfFields.glueAlong_refl]
  have hB : (pushBlob (GluingSequence.homeo (Homeomorph.refl M)).proj ∘ B : Fin m → GluedBlob M) =
      B := funext fun i => Set.image_id _
  rw [hid, hB]
  rfl

variable (X : Manifold (n + 1)) (c : S.Field X.boundary)

/-- The action of a homeomorphism fixing the boundary on `B_*(X; c)`. -/
abbrev actOn (f : homeoRelBoundary X) : U.gluedBlobComplex X c ⟶ U.gluedBlobComplex X c :=
  U.blobMap f.1 c c (S.map_boundaryMap_eq_self _ f.2 c)

/-- A product acts by the composite. -/
theorem blobMap_mul (f g : homeoRelBoundary X) :
    actOn U X c (f * g) = actOn U X c g ≫ actOn U X c f :=
  (blobMap_comp U g.1 f.1 c c c _ _ (S.map_boundaryMap_eq_self _ (f * g).2 c)).symm

/-- The identity element acts as the identity. -/
theorem blobMap_one : actOn U X c 1 = 𝟙 _ :=
  blobMap_id U X c _

/-- The homeomorphisms fixing the boundary, as a group in the universe of the ring, act on the
blob complex. -/
def blobRepresentation : ULift.{w} (homeoRelBoundary X) →* End (U.gluedBlobComplex X c) where
  toFun f := actOn U X c f.down
  map_one' := blobMap_one U X c
  map_mul' f g := blobMap_mul U X c f.down g.down

/-- A homeomorphism fixing the boundary acts by an automorphism. -/
theorem isIso_blobMap (f : homeoRelBoundary X) : IsIso (actOn U X c f) :=
  ⟨actOn U X c f⁻¹, by rw [← blobMap_mul, inv_mul_cancel, blobMap_one],
    by rw [← blobMap_mul, mul_inv_cancel, blobMap_one]⟩

variable {X} {W : Manifold (n + 1)} (g : Gluing X W)

/-- Gluing homeomorphisms fixing the boundary is a homomorphism. -/
def glueMonoidHom : ULift.{w} (homeoRelBoundary X) →* ULift.{w} (homeoRelBoundary W) :=
  MonoidHom.mk' (fun f => ULift.up (homeoRelBoundary.glue g f.down)) fun f f' =>
    congrArg ULift.up (homeoRelBoundary.ext fun w => by
      obtain ⟨x, rfl⟩ := g.proj_surjective w
      show homeoRelBoundary.glueFun g (f.down * f'.down) (g.proj x) =
        homeoRelBoundary.glueFun g f.down (homeoRelBoundary.glueFun g f'.down (g.proj x))
      rw [homeoRelBoundary.glueFun_proj, homeoRelBoundary.glueFun_proj,
        homeoRelBoundary.glueFun_proj]
      rfl)

/-- Gluing homeomorphisms fixing the boundary is continuous. -/
theorem continuous_glueMonoidHom : Continuous (glueMonoidHom.{w} g) :=
  continuous_uliftUp.comp ((homeoRelBoundary.continuous_glue g).comp continuous_uliftDown)

variable {c : S.Field X.boundary} {d : S.Field W.boundary} (hg : S.GluesTo g c d)

/-- Gluing intertwines the actions. -/
theorem blobRepresentation_glue (f : ULift.{w} (homeoRelBoundary X)) :
    blobRepresentation U X c f ≫ U.blobGlue g c d hg =
      U.blobGlue g c d hg ≫ blobRepresentation U W d (glueMonoidHom g f) := by
  obtain ⟨f⟩ := f
  set e := (homeoRelBoundary.glue g f).1
  have he : ∀ p, g.proj (f.1 p) = e (g.proj p) := fun p =>
    (homeoRelBoundary.glueFun_proj g f p).symm
  have hd : S.map (Manifold.boundaryMap e) d = d :=
    S.map_boundaryMap_eq_self _ (homeoRelBoundary.glue g f).2 d
  have hf := S.map_boundaryMap_eq_self _ f.2 c
  show U.blobMap f.1 c c hf ≫ U.blobGlue g c d hg = U.blobGlue g c d hg ≫ U.blobMap e d d hd
  refine signedComplex_hom_ext _ _ fun m B x hx => ?_
  show (U.blobGlue g c d hg).f m ((U.blobMap f.1 c c hf).f m (blobGen U X c B x)) =
    (U.blobMap e d d hd).f m ((U.blobGlue g c d hg).f m (blobGen U X c B x))
  rw [blobMap_gen U f.1 hf hx]
  erw [U.blobGlue_gen g hg (glueLinear_homeo_mem U f.1 hf hx), U.blobGlue_gen g hg hx,
    blobMap_gen U e hd
      (U.glueLinear_mem_gluedBlobLabels (.glue g (.homeo (Homeomorph.refl W))) c d
        hg.exists_glueAlong B hx)]
  have hlin : S.glueLinear K (.glue g (.homeo (Homeomorph.refl W))) ∘ₗ S.glueLinear K (.homeo f.1) =
      S.glueLinear K (.homeo e) ∘ₗ S.glueLinear K (.glue g (.homeo (Homeomorph.refl W))) := by
    refine Finsupp.lhom_ext fun v b => ?_
    simp only [LinearMap.comp_apply, SystemOfFields.glueLinear, SystemOfFields.glueAlong,
      FieldOps.glueAlong, Finsupp.linearCombination_single, map_smul, Option.elim_some,
      one_smul, S.glue_map g g f.1 e he v]
    cases S.glue g v <;> simp [S.map_refl]
  have hB : (pushBlob (GluingSequence.glue g (.homeo (Homeomorph.refl W))).proj ∘
      pushBlob (GluingSequence.homeo f.1).proj ∘ B : Fin m → GluedBlob W) =
      pushBlob (GluingSequence.homeo e).proj ∘
        pushBlob (GluingSequence.glue g (.homeo (Homeomorph.refl W))).proj ∘ B :=
    funext fun i => by
      simp only [Function.comp_apply, pushBlob, Set.image_image]
      exact Set.image_congr fun b _ => ContinuousMap.ext fun t => he (b t)
  exact congrArg₂ (blobGen U W d) hB (LinearMap.congr_fun hlin x)

end FieldTheoryResults.BlobAction

end
