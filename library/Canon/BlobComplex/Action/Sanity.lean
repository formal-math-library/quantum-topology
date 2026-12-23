import Canon.BlobComplex.Action
import Canon.BlobComplex.Assembles
import Canon.BlobComplex.Configuration.Sanity
import Canon.Lemmas.QuantisationTheory.BlobGlue.Injective
import Canon.Lemmas.QuantisationTheory.BlobGlue.Range
import Canon.Lemmas.ChainFactorization.Blob.MapModel
import Canon.Lemmas.BlobComplex.CutOpen
import Canon.BlobComplex.Manifold.Sanity
import Canon.BlobComplex.SignedComplex

/-!
# Tests for homeomorphisms and gluings acting on blob complexes

* A field and its glued field give boundary values that glue, where the boundary is decomposed
  along the seam; the glued boundary value is determined.
* A map of the interval with equal values at the ends glues to the circle, one with different
  values does not: the compatibility asks the two copies of the seam to agree.
* Gluing the ends of the interval turns the interval blob into a blob glued to itself.
* The interval as a blob of itself with a constant label goes to a diagram of the circle with one
  blob glued to itself, and this is not zero.
* The identity acts as the identity, composites act by composites, a blob diagram goes to the
  diagram of the images.
* Gluing is injective on blobs and in every degree of the complex, and associative; it is far
  from an isomorphism: the circle cut off the seam is a blob outside all its images.
-/

noncomputable section

open CategoryTheory

universe w

namespace BlobComplex.ActionSanity

open MapModel ManifoldSanity

section HomExt

universe u v

open SignedComplex

variable {k : Type w} [CommRing k] {β : Type u} {L : Type v} [AddCommGroup L] [Module k L]
  {V : ∀ m, (Fin m → β) → Submodule k L}
  {hperm : ∀ {m} (B : Fin m → β) (σ : Equiv.Perm (Fin m)), V m (B ∘ σ) = V m B}
  {hdel : ∀ {m} (B : Fin (m + 1) → β) (i : Fin (m + 1)), V (m + 1) B ≤ V m (B ∘ i.succAbove)}

open Classical in
/-- Two chain maps out of a complex of signed tuples agree if they agree on generators. -/
theorem hom_ext {C : ChainComplex (ModuleCat.{max u v} k) ℕ} (F G : complex V hperm hdel ⟶ C)
    (h : ∀ m (B : Fin m → β) (x : L), x ∈ V m B →
      F.f m (gen V hperm B x) = G.f m (gen V hperm B x)) : F = G := by
  refine HomologicalComplex.hom_ext F G fun m => ModuleCat.hom_ext
    (Submodule.linearMap_qext _ (DirectSum.linearMap_ext k fun B => LinearMap.ext fun x => ?_))
  simp only [LinearMap.comp_apply]
  have := h m B x.1 x.2
  rwa [gen_eq V hperm B x] at this

end HomExt

section General

variable {N k : ℕ} (S : SystemOfFields N)

/-- The boundary values of a field and of its glued field glue, if the boundary is decomposed
along the seam with an embedded rest that goes onto the boundary of the glued manifold. -/
theorem gluesTo_of_glue {X W : Manifold (k + 1)} (g : Gluing X W) (R : Manifold k)
    (h : GluingSequence ((g.seam.sum g.seam).sum R) X.boundary)
    (h' : GluingSequence R W.boundary) (hh : ∀ p, h.proj (Sum.inl p) = g.seams p)
    (hh' : ∀ r, (h'.proj r).1 = g.proj (h.proj (Sum.inr r)).1)
    (hR : Function.Injective fun r => h.proj (Sum.inr r)) (x : S.Field X)
    (w : S.Field W) (hw : S.glue g x = some w) : S.GluesTo g (S.bd x) (S.bd w) := by
  obtain ⟨a, r, hr⟩ :=
    S.exists_split_of_isSome_glue g R h hh hR x (Option.isSome_iff_exists.2 ⟨w, hw⟩)
  exact ⟨R, h, h', hh, hh', a, r, hr, S.bd_glue g R h h' hh hh' x w a r hr hw⟩

/-- The glued boundary value is determined by the boundary value. -/
theorem gluesTo_unique {X W : Manifold (k + 1)} (g : Gluing X W) (x : S.Field X)
    (c c₂ : S.Field W.boundary) (h : S.GluesTo g (S.bd x) c) (h₂ : S.GluesTo g (S.bd x) c₂) :
    c = c₂ := by
  obtain ⟨w, hw, hwc⟩ := h.exists_glue x rfl
  obtain ⟨w₂, hw₂, hwc₂⟩ := h₂.exists_glue x rfl
  obtain rfl := Option.some.inj (hw.symm.trans hw₂)
  exact hwc.symm.trans hwc₂

/-- A boundary value of some field that glues to `c` has equal parts on the two copies
of the seam and its other part glues to `c`, in every decomposition along the seam whose rest is
embedded. -/
theorem exists_split_of_gluesTo {X W : Manifold (k + 1)} (g : Gluing X W) (R : Manifold k)
    (h : GluingSequence ((g.seam.sum g.seam).sum R) X.boundary)
    (h' : GluingSequence R W.boundary) (hh : ∀ p, h.proj (Sum.inl p) = g.seams p)
    (hh' : ∀ r, (h'.proj r).1 = g.proj (h.proj (Sum.inr r)).1)
    (hR : Function.Injective fun r => h.proj (Sum.inr r)) (x : S.Field X)
    (c : S.Field W.boundary) (hc : S.GluesTo g (S.bd x) c) :
    ∃ a r, S.glueAlong h (S.sumEquiv _ R (S.sumEquiv g.seam g.seam (a, a), r)) = some (S.bd x) ∧
      S.glueAlong h' r = some c := by
  obtain ⟨w, hw, rfl⟩ := hc.exists_glue x rfl
  obtain ⟨a, r, hr⟩ :=
    S.exists_split_of_isSome_glue g R h hh hR x (Option.isSome_iff_exists.2 ⟨w, hw⟩)
  exact ⟨a, r, hr, S.bd_glue g R h h' hh hh' x w a r hr hw⟩

open SignedComplex in
/-- A generator with one entry is zero only if its label is zero. -/
theorem eq_zero_of_gen_one_eq_zero {K : Type*} [CommRing K] {β L : Type*} [AddCommGroup L]
    [Module K L] (V : ∀ m, (Fin m → β) → Submodule K L)
    (hperm : ∀ {m} (B : Fin m → β) (σ : Equiv.Perm (Fin m)), V m (B ∘ σ) = V m B)
    {B : Fin 1 → β} {x : L} (hx : x ∈ V 1 B) (h : gen V hperm B x = 0) : x = 0 := by
  classical
  have hle : orderRelations V hperm 1 ≤
      LinearMap.ker (DirectSum.toModule K (Fin 1 → β) _ fun B => (V 1 B).subtype) :=
    Submodule.span_le.2 (by
      rintro _ ⟨⟨B, σ, x⟩, rfl⟩
      obtain rfl : σ = 1 := Subsingleton.elim _ _
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_zsmul, map_one, Units.val_one, one_zsmul,
        sub_eq_zero, single, single]
      erw [DirectSum.toModule_lof])
  have h' := congrArg ((orderRelations V hperm 1).liftQ _ hle) h
  rwa [gen_eq V hperm B ⟨x, hx⟩, map_zero, Submodule.liftQ_apply, single,
    DirectSum.toModule_lof] at h'

end General

section Maps

open SystemOfFields.LocalRelations SignedComplex

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [CommRing K] (U : S.LocalRelations K)

/-- The generator of the blob complex with blobs `B` and field `x`. -/
abbrev generator (M : Manifold (n + 1)) (c : S.Field M.boundary) {m : ℕ} (B : Fin m → GluedBlob M)
    (x : S.LinearFields K M) : (U.gluedBlobComplex M c).X m :=
  gen (fun _ B => U.gluedBlobLabels M c B) (fun B σ => U.gluedBlobLabels_comp_perm M c B σ) B x

/-- A homeomorphism sends a diagram to the diagram of the images of its blobs and of its fields. -/
theorem blobMap_generator {M M' : Manifold (n + 1)} (e : M ≃ₜ M') (c : S.Field M.boundary)
    (c' : S.Field M'.boundary) (hc : S.map (Manifold.boundaryMap e) c = c') {m : ℕ}
    (B : Fin m → GluedBlob M) (x : S.LinearFields K M) (hx : x ∈ U.gluedBlobLabels M c B) :
    (U.blobMap e c c' hc).f m (generator U M c B x) =
      generator U M' c' (pushBlob (GluingSequence.homeo e).proj ∘ B) (S.glueLinear K (.homeo e) x) :=
  chainsMap_gen _ _ (pushBlob (GluingSequence.homeo e).proj) _
    (fun _ B _ hy => U.glueLinear_mem_gluedBlobLabels (.homeo e) c c'
      (fun v hv => ⟨S.map e v, rfl, by rw [S.bd_map, hv, hc]⟩) B hy) B hx

/-- A gluing sends a diagram to the diagram of the images of its blobs with the glued field. -/
theorem blobGlue_generator {X W : Manifold (n + 1)} (g : Gluing X W) (c' : S.Field X.boundary)
    (c : S.Field W.boundary) (hg : S.GluesTo g c' c) {m : ℕ} (B : Fin m → GluedBlob X)
    (x : S.LinearFields K X) (hx : x ∈ U.gluedBlobLabels X c' B) :
    (U.blobGlue g c' c hg).f m (generator U X c' B x) =
      generator U W c (pushBlob (GluingSequence.glue g (.homeo (Homeomorph.refl W))).proj ∘ B)
        (S.glueLinear K (.glue g (.homeo (Homeomorph.refl W))) x) :=
  U.blobGlue_gen g hg hx

/-- On fields the linear map of a homeomorphism is its action. -/
theorem glueLinear_homeo_single {M M' : Manifold (n + 1)} (e : M ≃ₜ M') (a : S.Field M) :
    S.glueLinear K (.homeo e) (Finsupp.single a 1) = Finsupp.single (S.map e a) 1 := by
  simp [SystemOfFields.glueLinear, SystemOfFields.glueAlong, FieldOps.glueAlong]

/-- Without blobs the gluing map is the gluing of fields. -/
theorem blobGlue_single {X W : Manifold (n + 1)} (g : Gluing X W) (c' : S.Field X.boundary)
    (c : S.Field W.boundary) (hg : S.GluesTo g c' c) (a : S.Field X) (w : S.Field W)
    (ha : S.bd a = c') (hw : S.glue g a = some w) :
    (U.blobGlue g c' c hg).f 0 (generator U X c' ![] (Finsupp.single a 1)) =
      generator U W c ![] (Finsupp.single w 1) := by
  have hmem : Finsupp.single a (1 : K) ∈ U.gluedBlobLabels X c' ![] := by
    refine Submodule.subset_span ⟨Finsupp.single_mem_supported K 1 ha,
      Function.injective_of_subsingleton _, X, .homeo (Homeomorph.refl X), Finsupp.single a 1,
      fun i => i.elim0, fun _ _ => rfl, ?_, fun i => i.elim0⟩
    simp [SystemOfFields.glueLinear, SystemOfFields.glueAlong_refl]
  refine (blobGlue_generator U g c' c hg _ _ hmem).trans ?_
  have h : S.glueAlong (.glue g (.homeo (Homeomorph.refl W))) a = some w :=
    Option.bind_eq_some_iff.2 ⟨w, hw, congrArg some (S.map_refl W w)⟩
  congr 1
  · exact funext fun i => i.elim0
  · simp [SystemOfFields.glueLinear, h]

/-- The identity acts as the identity. -/
theorem blobMap_refl (M : Manifold (n + 1)) (c : S.Field M.boundary)
    (hc : S.map (Manifold.boundaryMap (Homeomorph.refl M)) c = c) :
    U.blobMap (Homeomorph.refl M) c c hc = 𝟙 _ := by
  refine hom_ext _ _ fun m B x hx => ?_
  refine (blobMap_generator U _ c c hc B x hx).trans ?_
  have hid : S.glueLinear K (.homeo (Homeomorph.refl M)) = LinearMap.id := by
    refine Finsupp.lhom_ext fun a b => ?_
    simp [SystemOfFields.glueLinear, SystemOfFields.glueAlong_refl]
  have hB : (pushBlob (GluingSequence.homeo (Homeomorph.refl M)).proj ∘ B : Fin m → GluedBlob M) = B :=
    funext fun i => Set.image_id _
  rw [hid, hB]
  rfl

/-- Composites act by composites: `(e' ∘ e)_* = e'_* e_*`. -/
theorem blobMap_trans {M M' M'' : Manifold (n + 1)} (e : M ≃ₜ M') (e' : M' ≃ₜ M'')
    (c : S.Field M.boundary) (c' : S.Field M'.boundary) (c'' : S.Field M''.boundary)
    (hc : S.map (Manifold.boundaryMap e) c = c') (hc' : S.map (Manifold.boundaryMap e') c' = c'')
    (hc'' : S.map (Manifold.boundaryMap (e.trans e')) c = c'') :
    U.blobMap e c c' hc ≫ U.blobMap e' c' c'' hc' = U.blobMap (e.trans e') c c'' hc'' := by
  refine hom_ext _ _ fun m B x hx => ?_
  show (U.blobMap e' c' c'' hc').f m ((U.blobMap e c c' hc).f m (generator U M c B x)) =
    (U.blobMap (e.trans e') c c'' hc'').f m (generator U M c B x)
  refine (congrArg _ (blobMap_generator U e c c' hc B x hx)).trans ?_
  refine (blobMap_generator U e' c' c'' hc' _ _
    (U.glueLinear_mem_gluedBlobLabels (.homeo e) c c'
      (fun v hv => ⟨S.map e v, rfl, by rw [S.bd_map, hv, hc]⟩) B hx)).trans ?_
  refine Eq.trans ?_ (blobMap_generator U _ c c'' hc'' B x hx).symm
  have hlin : S.glueLinear K (.homeo (e.trans e')) =
      S.glueLinear K (.homeo e') ∘ₗ S.glueLinear K (.homeo e) :=
    SystemOfFields.LocalRelations.glueLinear_of_bind fun a => congrArg some (S.map_trans e e' a)
  have hB : (pushBlob (GluingSequence.homeo e').proj ∘ pushBlob (GluingSequence.homeo e).proj ∘ B :
      Fin m → GluedBlob M'') = pushBlob (GluingSequence.homeo (e.trans e')).proj ∘ B :=
    funext fun i => (Set.image_image _ _ _).trans rfl
  rw [hlin, ← hB]
  rfl

/-- Without blobs a homeomorphism acts as on fields. -/
theorem blobMap_single {M M' : Manifold (n + 1)} (e : M ≃ₜ M') (c : S.Field M.boundary)
    (c' : S.Field M'.boundary) (hc : S.map (Manifold.boundaryMap e) c = c') (a : S.Field M)
    (ha : S.bd a = c) :
    (U.blobMap e c c' hc).f 0 (generator U M c ![] (Finsupp.single a 1)) =
      generator U M' c' ![] (Finsupp.single (S.map e a) 1) := by
  have hmem : Finsupp.single a (1 : K) ∈ U.gluedBlobLabels M c ![] := by
    refine Submodule.subset_span ⟨Finsupp.single_mem_supported K 1 ha,
      Function.injective_of_subsingleton _, M, .homeo (Homeomorph.refl M), Finsupp.single a 1,
      fun i => i.elim0, fun _ _ => rfl, ?_, fun i => i.elim0⟩
    simp [SystemOfFields.glueLinear, SystemOfFields.glueAlong_refl]
  refine (blobMap_generator U e c c' hc _ _ hmem).trans ?_
  rw [glueLinear_homeo_single]
  exact congrArg (fun B => generator U M' c' B _) (funext fun i => i.elim0)

/-- A homeomorphism of a manifold onto itself acts by itself and not by its inverse: without blobs
it carries a field to its image. -/
theorem blobMap_self_single (M : Manifold (n + 1)) (e : M ≃ₜ M) (c : S.Field M.boundary)
    (hc : S.map (Manifold.boundaryMap e) c = c) (a : S.Field M) (ha : S.bd a = c) :
    (U.blobMap e c c hc).f 0 (generator U M c ![] (Finsupp.single a 1)) =
      generator U M c ![] (Finsupp.single (S.map e a) 1) :=
  blobMap_single U e c c hc a ha

/-- The gluing map is natural for homeomorphisms. -/
theorem blobGlue_natural {X X' W W' : Manifold (n + 1)} (g : Gluing X W) (g' : Gluing X' W')
    (e : X ≃ₜ X') (e' : W ≃ₜ W') (he : ∀ p, g'.proj (e p) = e' (g.proj p))
    (a : S.Field X.boundary) (c : S.Field W.boundary) (a' : S.Field X'.boundary)
    (c' : S.Field W'.boundary) (hg : S.GluesTo g a c) (hg' : S.GluesTo g' a' c')
    (ha : S.map (Manifold.boundaryMap e) a = a') (hc : S.map (Manifold.boundaryMap e') c = c') :
    U.blobMap e a a' ha ≫ U.blobGlue g' a' c' hg' = U.blobGlue g a c hg ≫ U.blobMap e' c c' hc := by
  refine hom_ext _ _ fun m B x hx => ?_
  show (U.blobGlue g' a' c' hg').f m ((U.blobMap e a a' ha).f m (generator U X a B x)) =
    (U.blobMap e' c c' hc).f m ((U.blobGlue g a c hg).f m (generator U X a B x))
  refine (congrArg _ (blobMap_generator U e a a' ha B x hx)).trans ?_
  refine (blobGlue_generator U g' a' c' hg' _ _
    (U.glueLinear_mem_gluedBlobLabels (.homeo e) a a'
      (fun v hv => ⟨S.map e v, rfl, by rw [S.bd_map, hv, ha]⟩) B hx)).trans ?_
  refine Eq.trans ?_ ((congrArg _ (blobGlue_generator U g a c hg B x hx)).trans
    (blobMap_generator U e' c c' hc _ _
      (U.glueLinear_mem_gluedBlobLabels (.glue g (.homeo (Homeomorph.refl W))) a c
        hg.exists_glueAlong B hx))).symm
  have hlin : S.glueLinear K (.glue g' (.homeo (Homeomorph.refl W'))) ∘ₗ S.glueLinear K (.homeo e) =
      S.glueLinear K (.homeo e') ∘ₗ S.glueLinear K (.glue g (.homeo (Homeomorph.refl W))) := by
    refine Finsupp.lhom_ext fun v b => ?_
    simp only [LinearMap.comp_apply, SystemOfFields.glueLinear, SystemOfFields.glueAlong,
      FieldOps.glueAlong, Finsupp.linearCombination_single, map_smul, Option.elim_some,
      one_smul, S.glue_map g g' e e' he v]
    cases S.glue g v <;> simp [S.map_refl]
  have hB : (pushBlob (GluingSequence.glue g' (.homeo (Homeomorph.refl W'))).proj ∘
      pushBlob (GluingSequence.homeo e).proj ∘ B : Fin m → GluedBlob W') =
      pushBlob (GluingSequence.homeo e').proj ∘
        pushBlob (GluingSequence.glue g (.homeo (Homeomorph.refl W))).proj ∘ B :=
    funext fun i => by
      simp only [Function.comp_apply, pushBlob, Set.image_image]
      exact Set.image_congr fun b _ => ContinuousMap.ext fun t => he (b t)
  exact congrArg₂ (generator U W' c') hB (LinearMap.congr_fun hlin x)

/-- A blob of some decomposition is determined by its image under a gluing sequence: the gluing of
blobs is injective, also when it glues a blob to itself. -/
theorem pushBlob_injective {M₀ M₀' M W : Manifold (n + 1)} (d : GluingSequence M W)
    {h : GluingSequence M₀ M} {h' : GluingSequence M₀' M} {A A' : GluedBlob M}
    (hA : ∃ (Z P R : Manifold (n + 1)) (d₁ : GluingSequence M₀ Z) (d₂ : GluingSequence Z M)
      (e : P.sum R ≃ₜ Z), IsGluedBlobAt h A d₁ d₂ e)
    (hA' : ∃ (Z P R : Manifold (n + 1)) (d₁ : GluingSequence M₀' Z) (d₂ : GluingSequence Z M)
      (e : P.sum R ≃ₜ Z), IsGluedBlobAt h' A' d₁ d₂ e)
    (heq : pushBlob d.proj A = pushBlob d.proj A') : A = A' := by
  have key : ∀ {M₀ : Manifold (n + 1)} {h : GluingSequence M₀ M} {A A' : GluedBlob M},
      (∃ (Z P R : Manifold (n + 1)) (d₁ : GluingSequence M₀ Z) (d₂ : GluingSequence Z M)
        (e : P.sum R ≃ₜ Z), IsGluedBlobAt h A d₁ d₂ e) →
      pushBlob d.proj A ⊆ pushBlob d.proj A' → A ⊆ A' := by
    intro M₀ h A A' hA hsub a ha
    obtain ⟨Z, P, R, d₁, d₂, e, hi⟩ := hA
    have ha' := ha
    rw [hi.2.2] at ha'
    obtain ⟨φ, hφ⟩ := ha'
    obtain ⟨b, hb, hba⟩ := hsub ⟨a, ha, rfl⟩
    suffices a = b from this ▸ hb
    refine ContinuousMap.ext fun x => ?_
    have hP := eq_of_proj_comp_eq d d₂ e hi.2.1 (b.comp ⟨φ.symm, φ.symm.continuous⟩) (fun p => by
      have hb' := congrArg (fun f => f (φ.symm p)) hba
      simp only [ContinuousMap.comp_apply] at hb'
      rw [congrFun hφ, Function.comp_apply, φ.apply_symm_apply] at hb'
      exact hb'.symm) (φ x)
    rw [congrFun hφ, Function.comp_apply, hP]
    exact congrArg b (φ.symm_apply_apply x)
  exact (key hA heq.subset).antisymm (key hA' heq.symm.subset)

/-- Gluing of diagrams is injective in every degree, also where it glues blobs to themselves. -/
theorem blobGlue_injective {X W : Manifold (n + 1)} (g : Gluing X W) (c' : S.Field X.boundary)
    (c : S.Field W.boundary) (hg : S.GluesTo g c' c) (m : ℕ) :
    Function.Injective ((U.blobGlue g c' c hg).f m).hom :=
  QuantisationTheory.BlobGlue.blobGlue_injective U g c' c hg m

/-- The gluing maps are associative: two ways of gluing `X` to `W` in two steps with the same map
of points give the same map of blob complexes. -/
theorem blobGlue_assoc {X Y Z W : Manifold (n + 1)} (g : Gluing X Y) (g' : Gluing Y W)
    (h : Gluing X Z) (h' : Gluing Z W) (hp : ∀ p, g'.proj (g.proj p) = h'.proj (h.proj p))
    (a : S.Field X.boundary) (b : S.Field Y.boundary) (b' : S.Field Z.boundary)
    (c : S.Field W.boundary) (hg : S.GluesTo g a b) (hg' : S.GluesTo g' b c)
    (hh : S.GluesTo h a b') (hh' : S.GluesTo h' b' c) :
    U.blobGlue g a b hg ≫ U.blobGlue g' b c hg' =
      U.blobGlue h a b' hh ≫ U.blobGlue h' b' c hh' := by
  refine hom_ext _ _ fun m B x hx => ?_
  show (U.blobGlue g' b c hg').f m ((U.blobGlue g a b hg).f m (generator U X a B x)) =
    (U.blobGlue h' b' c hh').f m ((U.blobGlue h a b' hh).f m (generator U X a B x))
  refine ((congrArg _ (blobGlue_generator U g a b hg B x hx)).trans (blobGlue_generator U g' b c hg'
    _ _ (U.glueLinear_mem_gluedBlobLabels _ a b hg.exists_glueAlong B hx))).trans ?_
  refine Eq.trans ?_ ((congrArg _ (blobGlue_generator U h a b' hh B x hx)).trans
    (blobGlue_generator U h' b' c hh' _ _
      (U.glueLinear_mem_gluedBlobLabels _ a b' hh.exists_glueAlong B hx))).symm
  have hB : (pushBlob (GluingSequence.glue g' (.homeo (Homeomorph.refl W))).proj ∘
      pushBlob (GluingSequence.glue g (.homeo (Homeomorph.refl Y))).proj ∘ B :
        Fin m → GluedBlob W) =
      pushBlob (GluingSequence.glue h' (.homeo (Homeomorph.refl W))).proj ∘
        pushBlob (GluingSequence.glue h (.homeo (Homeomorph.refl Z))).proj ∘ B :=
    funext fun i => by
      simp only [Function.comp_apply, pushBlob, Set.image_image]
      exact Set.image_congr fun q _ => ContinuousMap.ext fun t => hp (q t)
  have hsupp : ∀ v ∈ x.support, S.bd v = a := fun v hv =>
    (Submodule.span_le.2 fun z hz => hz.1 : U.gluedBlobLabels X a B ≤ S.withBoundary K X a) hx hv
  have hv' : ∀ v, S.bd v = a → ∀ w w', (∃ u, S.glue g v = some u ∧ S.glue g' u = some w) →
      (∃ u, S.glue h v = some u ∧ S.glue h' u = some w') → w = w' := by
    rintro v - w w' ⟨u, hu, hw⟩ ⟨u', hu', hw'⟩
    refine S.glue_assoc (.glue g (.glue g' (.homeo (Homeomorph.refl W))))
      (.glue h (.glue h' (.homeo (Homeomorph.refl W)))) (ContinuousMap.ext fun p => hp p) v w w'
      ?_ ?_
    · exact Option.bind_eq_some_iff.2 ⟨u, hu,
        Option.bind_eq_some_iff.2 ⟨w, hw, congrArg some (S.map_refl W w)⟩⟩
    · exact Option.bind_eq_some_iff.2 ⟨u', hu',
        Option.bind_eq_some_iff.2 ⟨w', hw', congrArg some (S.map_refl W w')⟩⟩
  refine congrArg₂ (generator U W c) hB ?_
  rw [← x.sum_single]
  simp only [map_finsuppSum]
  refine Finsupp.sum_congr fun v hv => ?_
  obtain ⟨u, hu, hub⟩ := hg.exists_glue v (hsupp v hv)
  obtain ⟨w, hw, -⟩ := hg'.exists_glue u hub
  obtain ⟨u', hu', hub'⟩ := hh.exists_glue v (hsupp v hv)
  obtain ⟨w', hw', -⟩ := hh'.exists_glue u' hub'
  obtain rfl := hv' v (hsupp v hv) w w' ⟨u, hu, hw⟩ ⟨u', hu', hw'⟩
  have e : ∀ {X W : Manifold (n + 1)} (g : Gluing X W) (v : S.Field X) (w : S.Field W) (r : K),
      S.glue g v = some w → S.glueLinear K (.glue g (.homeo (Homeomorph.refl W)))
        (Finsupp.single v r) = Finsupp.single w r := fun {X W} g v w r hw => by
    have h : S.glueAlong (.glue g (.homeo (Homeomorph.refl W))) v = some w :=
      Option.bind_eq_some_iff.2 ⟨w, hw, congrArg some (S.map_refl W w)⟩
    rw [SystemOfFields.glueLinear, Finsupp.linearCombination_single, h]
    simp
  rw [e g v u _ hu, e g' u w _ hw, e h v u' _ hu', e h' u' w _ hw']

end Maps

/-- Boundary values of a field on the interval and of its glued field on the circle glue: the
boundary of the interval is two copies of the seam and nothing else. -/
theorem gluesTo_closeUp_of_glue {N : ℕ} (S : SystemOfFields N) (x : S.Field interval)
    (w : S.Field circle) (hw : S.glue closeUp x = some w) :
    S.GluesTo closeUp (S.bd x) (S.bd w) :=
  exists_cutOpen_closeUp S x w hw

/-- A boundary point of the first interval, on the disjoint union with the second. -/
theorem mem_boundary_inl {t : unitInterval} (ht : t = 0 ∨ t = 1) :
    (Sum.inl t : interval.sum point.prodInterval) ∈
      (interval.sum point.prodInterval).boundarySet :=
  (Manifold.inl_mem_boundarySet (X := interval) (Y := point.prodInterval) t).2
    (show t ∈ TopManifold.boundary 1 unitInterval by rw [TopManifold.boundary_unitInterval]; exact ht)

/-- A boundary point of the second interval, on the disjoint union with the first. -/
theorem mem_boundary_inr {t : unitInterval} (ht : t = 0 ∨ t = 1) :
    (Sum.inr (PUnit.unit, t) : interval.sum point.prodInterval) ∈
      (interval.sum point.prodInterval).boundarySet :=
  (Manifold.inr_mem_boundarySet (X := interval) (Y := point.prodInterval)
    (PUnit.unit, t)).2
    ((TopManifold.mem_boundary_iff_of_isOpenEmbedding
      (Homeomorph.punitProd unitInterval).symm.isOpenEmbedding t).2
        (by rw [TopManifold.boundary_unitInterval]; exact ht))

/-- The boundary points of `[0, 2]` are its two ends. -/
theorem boundary_doubled (x : Set.Icc (0 : ℝ) 2) :
    (x : doubled) ∈ doubled.boundarySet ↔ (x : ℝ) = 0 ∨ (x : ℝ) = 2 := by
  obtain ⟨t, rfl⟩ := (iccHomeoI (0 : ℝ) 2 two_pos).symm.surjective x
  refine (TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 1)
    (iccHomeoI (0 : ℝ) 2 two_pos).symm.isOpenEmbedding t).trans ?_
  rw [TopManifold.boundary_unitInterval]
  have h2 : (((iccHomeoI (0 : ℝ) 2 two_pos).symm t : Set.Icc (0 : ℝ) 2) : ℝ) = 2 * t := by simp
  rw [h2]
  refine ⟨?_, ?_⟩
  · rintro (rfl | rfl) <;> simp
  · rintro (h | h)
    · exact Or.inl (Subtype.ext (by show (t : ℝ) = 0; linarith))
    · exact Or.inr (Subtype.ext (by show (t : ℝ) = 1; linarith))

/-- The two ends that are not glued when `[0, 1]` gets a collar at `1`. -/
def outerEnd (i : Bool) : (interval.sum point.prodInterval).boundary :=
  if i then ⟨Sum.inr (PUnit.unit, 1), mem_boundary_inr (Or.inr rfl)⟩
  else ⟨Sum.inl (0 : unitInterval), mem_boundary_inl (Or.inl rfl)⟩

/-- The two ends of `[0, 2]`. -/
def doubledEnd (i : Bool) : doubled.boundary :=
  if i then ⟨(⟨2, two_pos.le, le_rfl⟩ : Set.Icc (0 : ℝ) 2), (boundary_doubled _).2 (Or.inr rfl)⟩
  else ⟨(⟨0, le_rfl, two_pos.le⟩ : Set.Icc (0 : ℝ) 2), (boundary_doubled _).2 (Or.inl rfl)⟩

/-- Boundary values of a field on the interval and a collar and of its glued field glue. -/
theorem gluesTo_attachEnd_of_glue {N : ℕ} (S : SystemOfFields N)
    (x : S.Field (interval.sum point.prodInterval)) (w : S.Field doubled)
    (hw : S.glue attachEnd x = some w) : S.GluesTo attachEnd (S.bd x) (S.bd w) := by
  let φ : (attachEnd.seam.sum attachEnd.seam).sum twoPoints →
      (interval.sum point.prodInterval).boundary :=
    Sum.elim attachEnd.seams outerEnd
  have hb : Function.Bijective φ := by
    refine ⟨fun p q h => ?_, fun q => ?_⟩
    · let pos : interval.sum point.prodInterval → ℝ :=
        Sum.elim (fun t : unitInterval => (t : ℝ))
          fun q : PUnit × unitInterval => 2 + (q.2 : ℝ)
      let value : (attachEnd.seam.sum attachEnd.seam).sum twoPoints → ℝ :=
        Sum.elim (Sum.elim (fun _ => 1) fun _ => 2) fun i : Bool => if i then 3 else 0
      have hv : ∀ p, pos (φ p).1 = value p := by
        rintro ((p | p) | (i : Bool))
        · rfl
        · show (2 : ℝ) + ((0 : unitInterval) : ℝ) = 2; simp
        · cases i
          · rfl
          · show (2 : ℝ) + ((1 : unitInterval) : ℝ) = 3; simp; norm_num
      have h' : value p = value q := ((hv p).symm.trans (by rw [h])).trans (hv q)
      rcases p with (⟨⟩ | ⟨⟩) | (i : Bool) <;> rcases q with (⟨⟩ | ⟨⟩) | (j : Bool)
      · rfl
      · change (1 : ℝ) = 2 at h'; norm_num at h'
      · cases j
        · change (1 : ℝ) = 0 at h'; norm_num at h'
        · change (1 : ℝ) = 3 at h'; norm_num at h'
      · change (2 : ℝ) = 1 at h'; norm_num at h'
      · rfl
      · cases j
        · change (2 : ℝ) = 0 at h'; norm_num at h'
        · change (2 : ℝ) = 3 at h'; norm_num at h'
      · cases i
        · change (0 : ℝ) = 1 at h'; norm_num at h'
        · change (3 : ℝ) = 1 at h'; norm_num at h'
      · cases i
        · change (0 : ℝ) = 2 at h'; norm_num at h'
        · change (3 : ℝ) = 2 at h'; norm_num at h'
      · cases i <;> cases j
        · rfl
        · change (0 : ℝ) = 3 at h'; norm_num at h'
        · change (3 : ℝ) = 0 at h'; norm_num at h'
        · rfl
    · obtain ⟨(t : unitInterval) | ⟨⟨⟩, (t : unitInterval)⟩, ht⟩ := q
      · have h : t = 0 ∨ t = 1 := by
          have := (Manifold.inl_mem_boundarySet (X := interval) (Y := point.prodInterval) t).1 ht
          change t ∈ TopManifold.boundary 1 unitInterval at this
          rwa [TopManifold.boundary_unitInterval] at this
        rcases h with rfl | rfl
        exacts [⟨Sum.inr false, rfl⟩, ⟨Sum.inl (Sum.inl PUnit.unit), rfl⟩]
      · have h : t = 0 ∨ t = 1 := by
          have := (TopManifold.mem_boundary_iff_of_isOpenEmbedding
            (Homeomorph.punitProd unitInterval).symm.isOpenEmbedding t).1
              ((Manifold.inr_mem_boundarySet (X := interval) (Y := point.prodInterval) _).1 ht)
          rwa [TopManifold.boundary_unitInterval] at this
        rcases h with rfl | rfl
        exacts [⟨Sum.inl (Sum.inr PUnit.unit), rfl⟩, ⟨Sum.inr true, rfl⟩]
  have hb' : Function.Bijective (fun i : twoPoints => doubledEnd i) := by
    refine ⟨fun i j h => ?_, fun q => ?_⟩
    · have h' := congrArg (fun q : doubled.boundary => (Subtype.val (p := fun x : ℝ => x ∈ Set.Icc (0 : ℝ) 2) q.1)) h
      revert i j
      rintro (i : Bool) (j : Bool) - h'
      cases i <;> cases j <;> first | rfl | (simp [doubledEnd] at h')
    · rcases (boundary_doubled q.1).1 q.2 with h | h
      exacts [⟨false, Subtype.ext (Subtype.ext h.symm)⟩, ⟨true, Subtype.ext (Subtype.ext h.symm)⟩]
  have : DiscreteTopology twoPoints := inferInstanceAs (DiscreteTopology Bool)
  let h : GluingSequence ((attachEnd.seam.sum attachEnd.seam).sum twoPoints)
      (interval.sum point.prodInterval).boundary :=
    .homeo (Manifold.homeoOfBijective φ (continuous_sumElim.2
      ⟨attachEnd.seams.continuous, continuous_of_discreteTopology⟩) hb)
  let h' : GluingSequence twoPoints doubled.boundary :=
    .homeo (Manifold.homeoOfBijective (fun i : twoPoints => doubledEnd i)
      continuous_of_discreteTopology hb')
  refine gluesTo_of_glue S attachEnd twoPoints h h' (fun _ => rfl) ?_
    (fun i j e => Sum.inr.inj (hb.1 e)) x w hw
  rintro (i : Bool)
  cases i <;> refine Subtype.ext ?_
  · show (0 : ℝ) = ((0 : unitInterval) : ℝ); rfl
  · show (2 : ℝ) = 1 + ((1 : unitInterval) : ℝ); simp; norm_num

/-- The maps of the interval with different values at the ends have no glued boundary value. -/
theorem not_gluesTo_closeUp (c : (maps 1 ℝ).Field circle.boundary) :
    ¬ (maps 1 ℝ).GluesTo closeUp
      ((maps 1 ℝ).bd (⟨⟨fun t : unitInterval => (t : ℝ), continuous_subtype_val⟩, le_rfl⟩ :
        (maps 1 ℝ).Field interval)) c := fun h => by
  obtain ⟨w, hw, -⟩ := h.exists_glue _ rfl
  have := (exists_glueMaps_iff closeUp _).1 ⟨w, hw⟩ PUnit.unit
  change ((0 : unitInterval) : ℝ) = ((1 : unitInterval) : ℝ) at this
  norm_num at this

/-- The maps of the interval with equal values at the ends glue to the circle. -/
theorem gluesTo_closeUp :
    ∃ c, (maps 1 ℝ).GluesTo closeUp
      ((maps 1 ℝ).bd (⟨⟨fun _ => (0 : ℝ), continuous_const⟩, le_rfl⟩ :
        (maps 1 ℝ).Field interval)) c := by
  obtain ⟨w, hw⟩ := (exists_glueMaps_iff (T := ℝ) (n := 1) closeUp
    ⟨⟨fun _ => (0 : ℝ), continuous_const⟩, le_rfl⟩).2 fun _ => rfl
  exact ⟨_, gluesTo_closeUp_of_glue (maps 1 ℝ) _ w (hw :)⟩

open SystemOfFields.LocalRelations SignedComplex in
/-- The relations that contain every combination of fields with the boundary value. -/
def fullRelations : (maps 1 ℝ).LocalRelations ℚ where
  rel B _ b := (maps 1 ℝ).withBoundary ℚ B b
  rel_le _ _ _ := le_rfl
  map_rel B B' _ _ f b := by
    refine ((Finsupp.lmapDomain_supported ℚ ℚ _ _).trans (congrArg _ (Set.ext fun y => ?_)))
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ((maps 1 ℝ).bd_map f x).trans (congrArg _ hx)
    · intro hy
      obtain ⟨x, rfl⟩ := ((maps 1 ℝ).map f).surjective y
      exact ⟨x, ((maps 1 ℝ).map (Manifold.boundaryMap f)).injective
        (((maps 1 ℝ).bd_map f x).symm.trans hy), rfl⟩
  sub_mem_of_extendedIsotopic B _ x y hxy := by
    have hbd : (maps 1 ℝ).bd x = (maps 1 ℝ).bd y := by
      induction hxy with
      | rel a b h => exact h.1
      | refl a => rfl
      | symm a b _ h => exact h.symm
      | trans a b c _ _ h h' => exact h.trans h'
    exact sub_mem (Finsupp.single_mem_supported ℚ 1 rfl)
      (Finsupp.single_mem_supported ℚ 1 hbd.symm)
  ideal {P R Q} _ _ h b u r _ := by
    generalize (maps 1 ℝ).glueLinear ℚ h ((maps 1 ℝ).withField ℚ r u) = z
    rw [← z.sum_single]
    exact Submodule.sum_mem _ fun a _ => Submodule.mem_iSup_of_mem ((maps 1 ℝ).bd a)
      (Finsupp.single_mem_supported ℚ _ rfl)

open SystemOfFields.LocalRelations SignedComplex in
/-- The interval as a blob of itself, labelled by a constant, goes to a diagram of the circle with
one blob glued to itself, which is not zero. -/
theorem blobGlue_intervalBlob :
    ∃ (c : (maps 1 ℝ).Field interval.boundary) (c' : (maps 1 ℝ).Field circle.boundary)
      (hg : (maps 1 ℝ).GluesTo closeUp c c') (B : Fin 1 → GluedBlob interval)
      (x : (maps 1 ℝ).LinearFields ℚ interval),
      x ∈ fullRelations.gluedBlobLabels interval c B ∧
        (fullRelations.blobGlue closeUp c c' hg).f 1 (generator fullRelations interval c B x) ≠ 0 := by
  let a : (maps 1 ℝ).Field interval := ⟨⟨fun _ => 0, continuous_const⟩, le_rfl⟩
  obtain ⟨w, hw⟩ := (exists_glueMaps_iff (T := ℝ) (n := 1) closeUp a).2 fun _ => rfl
  have hP : interval.IsBall := ConfigurationSanity.isBall_interval
  let none : Manifold 1 :=
    { carrier := Empty
      isTopologicalManifold := ⟨inferInstance, inferInstance, fun x => x.elim⟩ }
  let B : Fin 1 → GluedBlob interval := ![parametrisations (M := interval) (P := interval) id]
  let e₀ : interval.sum none ≃ₜ interval := Homeomorph.sumEmpty interval Empty
  have hat : IsGluedBlobAt (.homeo (Homeomorph.refl interval)) (B 0)
      (.homeo (Homeomorph.refl interval)) (.homeo (Homeomorph.refl interval)) e₀ :=
    ⟨.here _, hP, rfl⟩
  have hx : Finsupp.single a (1 : ℚ) ∈
      fullRelations.gluedBlobLabels interval ((maps 1 ℝ).bd a) B := by
    refine Submodule.subset_span ⟨Finsupp.single_mem_supported ℚ 1 rfl,
      Function.injective_of_subsingleton _, interval, .homeo (Homeomorph.refl _),
      Finsupp.single a 1, fun i => Subsingleton.elim 0 i ▸ ⟨_, _, _, _, _, _, hat⟩,
      fun _ _ => rfl, ?_, fun i _ => Subsingleton.elim 0 i ▸ ⟨_, _, _, _, _, _, hP, hat, ?_⟩⟩
    · simp [SystemOfFields.glueLinear, SystemOfFields.glueAlong_refl]
    · simp only [SystemOfFields.restrictionMem, Submodule.mem_iInf, Submodule.mem_comap]
      intro r
      refine (fun z : (maps 1 ℝ).LinearFields ℚ interval => (?_ : z ∈ _)) _
      rw [← z.sum_single]
      exact Submodule.sum_mem _ fun v _ => Submodule.mem_iSup_of_mem ((maps 1 ℝ).bd v)
        (Finsupp.single_mem_supported ℚ _ rfl)
  have hg := gluesTo_closeUp_of_glue (maps 1 ℝ) a w (hw :)
  refine ⟨_, _, hg, B, _, hx, fun h0 => ?_⟩
  rw [blobGlue_generator fullRelations closeUp _ _ hg B _ hx] at h0
  have himage := fullRelations.glueLinear_mem_gluedBlobLabels
    (.glue closeUp (.homeo (Homeomorph.refl circle))) _ _ hg.exists_glueAlong B hx
  have h1 := eq_zero_of_gen_one_eq_zero _ _ himage h0
  have hs : (maps 1 ℝ).glueAlong (.glue closeUp (.homeo (Homeomorph.refl circle))) a = some w :=
    Option.bind_eq_some_iff.2 ⟨w, hw, congrArg some ((maps 1 ℝ).map_refl _ w)⟩
  rw [SystemOfFields.glueLinear, Finsupp.linearCombination_single, hs, one_smul] at h1
  exact one_ne_zero (Finsupp.single_eq_zero.1 h1)

/-- Far from an isomorphism: gluing the ends of the interval misses a diagram of the circle with one
blob, whatever the values on the seam, namely the circle cut at another point. -/
theorem blobGlue_closeUp_not_onto :
    ∃ c : (maps 1 ℝ).Field circle.boundary,
      (⨆ c' : {c' // (maps 1 ℝ).GluesTo closeUp c' c},
        LinearMap.range ((fullRelations.blobGlue closeUp c'.1 c c'.2).f 1).hom) ≠ ⊤ := by
  obtain ⟨w, hw⟩ := (exists_glueMaps_iff (T := ℝ) (n := 1) closeUp
    (⟨⟨fun _ => (0 : ℝ), continuous_const⟩, le_rfl⟩ : (maps 1 ℝ).Field interval)).2 fun _ => rfl
  exact QuantisationTheory.BlobGlue.iSup_range_blobGlue_closeUp_ne_top fullRelations
    (fun _ _ _ => rfl) ConfigurationSanity.isBall_interval _ w (hw :)
    (q := ((1 / 2 : ℝ) : UnitAddCircle)) fun h => by
      obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff 1).1 h
      have h2 : ((2 * z : ℤ) : ℝ) = 1 := by simp only [zsmul_eq_mul, mul_one] at hz; push_cast; linarith
      have h3 : 2 * z = 1 := by exact_mod_cast h2
      omega

open Metric in
/-- Gluing the ends of the interval makes the blob of the interval a blob glued to itself: its
points are the whole circle and none of its parametrisations is injective. -/
theorem pushBlob_closeUp :
    blobSupport (SystemOfFields.LocalRelations.pushBlob closeUp.proj
        (parametrisations (M := interval) (P := interval) id)) = Set.univ ∧
      ∀ a ∈ SystemOfFields.LocalRelations.pushBlob closeUp.proj
        (parametrisations (M := interval) (P := interval) id), ¬ Function.Injective a := by
  have hP : interval.IsBall := ConfigurationSanity.isBall_interval
  refine ⟨?_, ?_⟩
  · rw [SystemOfFields.LocalRelations.blobSupport_pushBlob,
      blobSupport_parametrisations hP continuous_id, Set.range_id, Set.image_univ,
      closeUp.proj_surjective.range_eq]
  · rintro _ ⟨a, ⟨φ, ha⟩, rfl⟩ hinj
    have h := @hinj (φ.symm (0 : unitInterval)) (φ.symm (1 : unitInterval)) (by
      simp only [ContinuousMap.comp_apply, congrFun ha, Function.comp_apply, id_eq]
      erw [φ.apply_symm_apply, φ.apply_symm_apply]
      exact (closeUp_proj 0).1)
    exact absurd (φ.symm.injective h) (show (0 : unitInterval) ≠ (1 : unitInterval) from zero_ne_one)

/-- The glued boundary value matters: along the gluing of a collar to an end of the interval, two
maps of `[0, 2]` with different values at `0` do not both bound the glued field. -/
theorem gluesTo_attachEnd :
    ∃ (X W : Manifold 1) (g : Gluing X W) (c' : (maps 1 ℝ).Field X.boundary)
      (c c₂ : (maps 1 ℝ).Field W.boundary),
      (maps 1 ℝ).GluesTo g c' c ∧ ¬ (maps 1 ℝ).GluesTo g c' c₂ := by
  let F : (maps 1 ℝ).Field (interval.sum point.prodInterval) :=
    ⟨⟨fun _ => (0 : ℝ), continuous_const⟩, le_rfl⟩
  let w₁ : (maps 1 ℝ).Field doubled := ⟨⟨fun _ => (1 : ℝ), continuous_const⟩, le_rfl⟩
  obtain ⟨w, hw⟩ := (exists_glueMaps_iff (T := ℝ) (n := 1) attachEnd F).2 fun _ => rfl
  refine ⟨_, _, attachEnd, _, _, (maps 1 ℝ).bd w₁,
    gluesTo_attachEnd_of_glue (maps 1 ℝ) F w (hw :), fun h => ?_⟩
  have e := gluesTo_unique (maps 1 ℝ) attachEnd F _ _
    (gluesTo_attachEnd_of_glue (maps 1 ℝ) F w (hw :)) h
  have h0 : (⟨0, by norm_num, by norm_num⟩ : Set.Icc (0 : ℝ) 2) ∈ doubled.boundarySet := by
    have hb := (TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 1)
      (iccHomeoI (0 : ℝ) 2 two_pos).symm.isOpenEmbedding (0 : unitInterval)).2
        (by rw [TopManifold.boundary_unitInterval]; simp)
    rwa [show (iccHomeoI (0 : ℝ) 2 two_pos).symm (0 : unitInterval) =
      ⟨0, by norm_num, by norm_num⟩ from Subtype.ext (by simp)] at hb
  have e0 := congrArg (fun c : (maps 1 ℝ).Field doubled.boundary => c.1 ⟨_, h0⟩) e
  change w.1 (⟨0, by norm_num, by norm_num⟩ : Set.Icc (0 : ℝ) 2) = 1 at e0
  obtain ⟨x, hx⟩ := attachEnd.proj_surjective (⟨0, by norm_num, by norm_num⟩ : Set.Icc (0 : ℝ) 2)
  rw [← hx, glueMaps_eq_some.1 hw x] at e0
  exact zero_ne_one e0

end BlobComplex.ActionSanity

end
