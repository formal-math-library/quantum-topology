/-
Homeomorphisms and gluings acting on blob complexes.
-/
import Canon.BlobComplex.Glued
import Canon.Lemmas.ChainFactorization.Blob.SignedComplexMap
import Canon.Lemmas.ChainFactorization.BlobImages

/-!
# Functoriality and gluing of blob complexes

A homeomorphism carries blobs, fields and labels along, and a gluing sends blobs to their images
and glues fields; both commute with forgetting a blob, so give chain maps of blob complexes.

## Main definitions

* `BlobComplex.SystemOfFields.LocalRelations.blobMap`: the chain map of a homeomorphism.
* `BlobComplex.SystemOfFields.GluesTo`: boundary values that are compatible with a gluing.
* `BlobComplex.SystemOfFields.LocalRelations.blobGlue`: the gluing map of blob complexes.
-/

open Set CategoryTheory

universe u v w

noncomputable section

namespace BlobComplex

namespace SystemOfFields

/-- The boundary value `c'` on `X` **glues to** the boundary value `c` on `W` along the gluing
`g`: `c'` is the cut-open version of `c`.  That is, in a decomposition of `∂X` into the two copies
of the seam and a rest `R`, where `R` goes onto `∂W` under `g`, one field `a` on both copies and a
field `r` on `R` glue to `c'`, and `r` alone glues to `c`.

See more: morrison-walker-blob-complex p.15
Convention: the rest may come cut into further pieces, both decompositions being gluing decompositions; that whether a field glues, and the boundary value of the glued field, depend only on its boundary value follows from the axioms (`GluesTo.exists_glue`). -/
def GluesTo {N k : ℕ} (S : SystemOfFields N) {X W : Manifold (k + 1)} (g : Gluing X W)
    (c' : S.Field X.boundary) (c : S.Field W.boundary) : Prop :=
  ∃ (R : Manifold k) (h : GluingSequence ((g.seam.sum g.seam).sum R) X.boundary)
    (h' : GluingSequence R W.boundary),
    (∀ p, h.proj (Sum.inl p) = g.seams p) ∧
      (∀ r, (h'.proj r).1 = g.proj (h.proj (Sum.inr r)).1) ∧
        ∃ a r, S.glueAlong h (S.sumEquiv _ R (S.sumEquiv g.seam g.seam (a, a), r)) = some c' ∧
          S.glueAlong h' r = some c

/-- Compatible boundary values are those of a gluing of fields: every field with boundary value
`c'` glues, to a field with boundary value `c`. -/
theorem GluesTo.exists_glue {N k : ℕ} {S : SystemOfFields N} {X W : Manifold (k + 1)}
    {g : Gluing X W} {c' : S.Field X.boundary} {c : S.Field W.boundary} (hg : S.GluesTo g c' c)
    (x : S.Field X) (hx : S.bd x = c') : ∃ w, S.glue g x = some w ∧ S.bd w = c := by
  obtain ⟨R, h, h', hh, hh', a, r, hc', hc⟩ := hg
  subst hx
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (S.isSome_glue g R h hh x a r hc')
  exact ⟨w, hw, Option.some.inj ((S.bd_glue g R h h' hh hh' x w a r hc' hw).symm.trans hc)⟩

/-- Compatible boundary values, for the gluing as a decomposition in one step. -/
theorem GluesTo.exists_glueAlong {N k : ℕ} {S : SystemOfFields N} {X W : Manifold (k + 1)}
    {g : Gluing X W} {c' : S.Field X.boundary} {c : S.Field W.boundary} (hg : S.GluesTo g c' c)
    (x : S.Field X) (hx : S.bd x = c') :
    ∃ w, S.glueAlong (.glue g (.homeo (Homeomorph.refl W))) x = some w ∧ S.bd w = c := by
  obtain ⟨w, hw, hwc⟩ := hg.exists_glue x hx
  exact ⟨w, Option.bind_eq_some_iff.2 ⟨w, hw, congrArg some (S.map_refl W w)⟩, hwc⟩

/-- A homeomorphism fixing the boundary fixes every boundary value. -/
theorem map_boundaryMap_eq_self {N k : ℕ} (S : SystemOfFields N) {X : Manifold (k + 1)}
    (f : X ≃ₜ X) (hf : ∀ x ∈ X.boundarySet, f x = x) (c : S.Field X.boundary) :
    S.map (Manifold.boundaryMap f) c = c := by
  have h : Manifold.boundaryMap f = Homeomorph.refl X.boundary :=
    Homeomorph.ext fun x => Subtype.ext (hf x.1 x.2)
  rw [h, S.map_refl]

namespace LocalRelations

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [CommRing K] (U : S.LocalRelations K)

/-- The image of a blob under a map: its parametrisations followed by the map. -/
def pushBlob {M W : Manifold (n + 1)} (f : C(M, W)) (A : GluedBlob M) : GluedBlob W :=
  f.comp '' A

/-- The image of the blob of a ball is the blob of the ball followed to the image. -/
theorem pushBlob_parametrisations {M W P : Manifold (n + 1)} (f : C(M, W)) {g : P → M}
    (hg : Continuous g) : pushBlob f (parametrisations g) = parametrisations (f ∘ g) := by
  ext b
  constructor
  · rintro ⟨a, ⟨φ, ha⟩, rfl⟩
    exact ⟨φ, funext fun x => congrArg f (congrFun ha x)⟩
  · rintro ⟨φ, hb⟩
    exact ⟨⟨g ∘ φ, hg.comp φ.continuous⟩, ⟨φ, rfl⟩, ContinuousMap.ext fun x => (congrFun hb x).symm⟩

/-- The points of the image of a blob are the image of its points. -/
theorem blobSupport_pushBlob {M W : Manifold (n + 1)} (f : C(M, W)) (A : GluedBlob M) :
    blobSupport (pushBlob f A) = f '' blobSupport A := by
  simp only [blobSupport, pushBlob, biUnion_image, image_iUnion, ← range_comp,
    ContinuousMap.coe_comp]

/-- Images under further gluing determine the blobs and the containments of their points. -/
theorem pushBlob_reflects {M₀ M W : Manifold (n + 1)} (d : GluingSequence M W)
    {h : GluingSequence M₀ M} {m : ℕ} {B : Fin m → GluedBlob M} (hh : IsGluedCompatible h B)
    (i j : Fin m) :
    (pushBlob d.proj (B i) ⊆ pushBlob d.proj (B j) → B i ⊆ B j) ∧
      (d.proj '' blobSupport (B i) ⊆ d.proj '' blobSupport (B j) →
        blobSupport (B i) ⊆ blobSupport (B j)) := by
  obtain ⟨Z, P, R, d₁, d₂, e, hi⟩ := hh i
  obtain ⟨Z', Q, R', d₁', d₂', e', hj⟩ := hh j
  constructor
  · intro hsub a ha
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
  · rw [hi.blobSupport_eq, hj.blobSupport_eq]
    exact subset_of_proj_image_subset d d₂ e hi.2.1 (isCompact_range
      (d₂'.proj.continuous.comp (e'.continuous.comp continuous_inl))).isClosed

/-- A decomposition followed by a further one carries the fields of the blob diagrams along,
if it keeps their boundary value and does not lose terms. -/
theorem glueLinear_mem_gluedBlobLabels {M W : Manifold (n + 1)} (d : GluingSequence M W)
    (c' : S.Field M.boundary) (c : S.Field W.boundary)
    (hd : ∀ v, S.bd v = c' → ∃ w, S.glueAlong d v = some w ∧ S.bd w = c)
    {m : ℕ} (B : Fin m → GluedBlob M) {x : S.LinearFields K M}
    (hx : x ∈ U.gluedBlobLabels M c' B) :
    S.glueLinear K d x ∈ U.gluedBlobLabels W c (pushBlob d.proj ∘ B) := by
  suffices h : U.gluedBlobLabels M c' B ≤
      (U.gluedBlobLabels W c (pushBlob d.proj ∘ B)).comap (S.glueLinear K d) from h hx
  refine Submodule.span_le.2 fun x hx => ?_
  obtain ⟨hc, hB, M₀, h, y, hh, hy, hxy, htwig⟩ := hx
  have hall : ∀ a ∈ y.support, ∃ v, S.glueAlong h a = some v ∧ S.bd v = c' := fun a ha => by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hy a ha)
    refine ⟨v, hv, hc (Finsupp.mem_support_iff.2 ?_)⟩
    rw [hxy, S.glueLinear_apply_of_eq_some h y hv]
    exact Finsupp.mem_support_iff.1 ha
  have hat : ∀ {i : Fin m} {Z P R : Manifold (n + 1)} {d₁ : GluingSequence M₀ Z}
      {d₂ : GluingSequence Z M} {e : P.sum R ≃ₜ Z}, IsGluedBlobAt h (B i) d₁ d₂ e →
      IsGluedBlobAt (h.append d) (pushBlob d.proj (B i)) d₁ (d₂.append d) e := by
    rintro i Z P R d₁ d₂ e ⟨hs, hP, hB⟩
    refine ⟨hs.append d, hP, ?_⟩
    rw [hB, pushBlob_parametrisations (g := fun p => d₂.proj (e (Sum.inl p))) d.proj
      (d₂.proj.continuous.comp (e.continuous.comp continuous_inl))]
    exact congrArg parametrisations (funext fun p => (GluingSequence.proj_append d₂ d _).symm)
  refine Submodule.subset_span ⟨fun v hv => ?_, fun i j hij => hB
      (((pushBlob_reflects d hh i j).1 hij.subset).antisymm
        ((pushBlob_reflects d hh j i).1 hij.symm.subset)), M₀, h.append d, y, fun i => ?_,
    fun a ha => ?_, ?_, fun i hi => ?_⟩
  · obtain ⟨a, ha, hav⟩ := S.exists_of_mem_support_glueLinear K hv
    obtain ⟨v', hv', hv'c⟩ := hd a (hc ha)
    obtain rfl := Option.some.inj (hav.symm.trans hv')
    exact hv'c
  · obtain ⟨Z, P, R, d₁, d₂, e, hat'⟩ := hh i
    exact ⟨Z, P, R, d₁, d₂.append d, e, hat hat'⟩
  · obtain ⟨v, hv, hvc⟩ := hall a ha
    obtain ⟨v', hv', -⟩ := hd v hvc
    rw [S.glueAlong_append, hv, Option.bind_some, hv']
    rfl
  · rw [hxy, glueLinear_of_bind fun a => S.glueAlong_append h d a]
    rfl
  · obtain ⟨Z, P, R, d₁, d₂, e, hP, hat', hmem⟩ := htwig i fun j hj => hi j (by
      simp only [Function.comp_apply, blobSupport_pushBlob]
      exact ⟨image_mono hj.1, fun hs => hj.2 ((pushBlob_reflects d hh i j).2 hs)⟩)
    exact ⟨Z, P, R, d₁, d₂.append d, e, hP, hat hat', hmem⟩

/-- The chain map of a decomposition of `W` starting at `M`. -/
def pushHom {M W : Manifold (n + 1)} (d : GluingSequence M W) (c' : S.Field M.boundary)
    (c : S.Field W.boundary)
    (hd : ∀ v, S.bd v = c' → ∃ w, S.glueAlong d v = some w ∧ S.bd w = c) :
    U.gluedBlobComplex M c' ⟶ U.gluedBlobComplex W c :=
  SignedComplex.complexMap (fun B σ => U.gluedBlobLabels_comp_perm M c' B σ)
    (fun B σ => U.gluedBlobLabels_comp_perm W c B σ)
    (fun B i => U.gluedBlobLabels_le M c' B i) (fun B i => U.gluedBlobLabels_le W c B i)
    (pushBlob d.proj) (S.glueLinear K d)
    (fun _ B _ hx => U.glueLinear_mem_gluedBlobLabels d c' c hd B hx)

/-- The **action of a homeomorphism** `e : M ≅ M'` on blob complexes: it carries the blobs, the
fields and their labels along.

See more: morrison-walker-blob-complex p.24
Convention: the boundary value on `M'` is any `c'` to which `e` carries `c`. -/
def blobMap {M M' : Manifold (n + 1)} (e : M ≃ₜ M') (c : S.Field M.boundary)
    (c' : S.Field M'.boundary) (hc : S.map (Manifold.boundaryMap e) c = c') :
    U.gluedBlobComplex M c ⟶ U.gluedBlobComplex M' c' :=
  U.pushHom (.homeo e) c c' fun v hv =>
    ⟨S.map e v, rfl, by rw [S.bd_map, hv, hc]⟩

/-- The **gluing map** of blob complexes: for boundary values compatible with the gluing `g`, a
diagram on `X` goes to the diagram of the images of its blobs, which may thereby be glued to
themselves, with the glued field.  It commutes with homeomorphisms that carry one gluing to
another.

See more: morrison-walker-blob-complex p.26
Convention: the map is given on one summand, the boundary value `c'` of the manifold that is glued; the source sums these over the values on the seam; it is the map alone, its naturality in homeomorphisms and its agreement with gluing of fields in degree `0` being proved properties of it. -/
def blobGlue {X W : Manifold (n + 1)} (g : Gluing X W) (c' : S.Field X.boundary)
    (c : S.Field W.boundary) (hg : S.GluesTo g c' c) :
    U.gluedBlobComplex X c' ⟶ U.gluedBlobComplex W c :=
  U.pushHom (.glue g (.homeo (Homeomorph.refl W))) c' c hg.exists_glueAlong

/-- The gluing map on generators: the images of the blobs and the glued fields. -/
theorem blobGlue_gen {X W : Manifold (n + 1)} (g : Gluing X W) {c' : S.Field X.boundary}
    {c : S.Field W.boundary} (hg : S.GluesTo g c' c) {m : ℕ} {B : Fin m → GluedBlob X}
    {x : S.LinearFields K X} (hx : x ∈ U.gluedBlobLabels X c' B) :
    ((U.blobGlue g c' c hg).f m).hom
        (SignedComplex.gen _ (fun B σ => U.gluedBlobLabels_comp_perm X c' B σ) B x) =
      SignedComplex.gen _ (fun B σ => U.gluedBlobLabels_comp_perm W c B σ)
        (pushBlob (GluingSequence.glue g (.homeo (Homeomorph.refl W))).proj ∘ B)
        (S.glueLinear K (.glue g (.homeo (Homeomorph.refl W))) x) :=
  SignedComplex.chainsMap_gen _ _ (pushBlob (GluingSequence.glue g (.homeo (Homeomorph.refl W))).proj)
    _ (fun _ B _ hy => U.glueLinear_mem_gluedBlobLabels _ c' c hg.exists_glueAlong B hy) B hx

end LocalRelations

end SystemOfFields

end BlobComplex

end
