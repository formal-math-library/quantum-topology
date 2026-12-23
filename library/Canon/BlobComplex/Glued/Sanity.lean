import Canon.BlobComplex.Glued
import Canon.BlobComplex.BlobComplex.Sanity
import Canon.Lemmas.ComplementaryLemmas.BlobComplex.EvenRelations
import Canon.Lemmas.ComplementaryLemmas.BlobComplex.PairLabels
import Canon.Lemmas.BlobComplex.Cone
import Canon.Lemmas.ChainFactorization.BlobImages
import Canon.Lemmas.ChainFactorization.Blob.SignedComplexMap

/-!
# Tests for the blob complex of glued blobs

* Degree `0` is the combinations of fields with the boundary value.
* On a ball every cycle of positive degree bounds, as for the source's contractibility.
* The complex on embedded blobs maps into it by keeping the embedded parametrisations, bijectively
  in degree `0` and without losing one-blob diagrams.
* In every degree the complex of embedded blobs, indexed by their subsets, is a subcomplex with
  the same diagrams: only blobs glued to themselves are told apart by more than their points.
* On the circle two cuts of the whole-circle blob give, with one field, a cycle that does not
  bound, so they must not be identified although they have the same points.
* On the circle, cut open to an interval, the difference of two homotopic maps is a diagram with
  one blob and non-zero boundary; the embedded complex has no such diagram on the whole circle.
* The blobs of a non-zero diagram are pairwise nested or have disjoint interiors.
* On the circle the fields of one-blob diagrams span exactly the relations of the skein module.
* Over a field two disjoint balls carry the sums of products of relations; over `ℤ` they carry more.
* Without relations degree `1` is zero; the boundary of a two-blob diagram forgets one blob at a
  time with opposite signs, and exchanging the blobs changes the sign.
-/

noncomputable section

open Finsupp (single)
open Set Topology CategoryTheory

universe w

namespace BlobComplex.GluedSanity

open SystemOfFields.LocalRelations SignedComplex ConfigurationSanity ManifoldSanity

section Retraction

universe u v

variable {k : Type w} [CommRing k] {β β' : Type u} {L : Type v} [AddCommGroup L] [Module k L]
  {V : ∀ m, (Fin m → β) → Submodule k L} {V' : ∀ m, (Fin m → β') → Submodule k L}
  (hp : ∀ {m} (B : Fin m → β) (σ : Equiv.Perm (Fin m)), V m (B ∘ σ) = V m B)
  (hp' : ∀ {m} (B : Fin m → β') (σ : Equiv.Perm (Fin m)), V' m (B ∘ σ) = V' m B)

local instance (W : ∀ m, (Fin m → β') → Submodule k L) (m : ℕ) : AddCommGroup (Diagrams W m) :=
  @DirectSum.instAddCommGroup (Fin m → β') (fun B => ↥(W m B)) fun B => (W m B).addCommGroup

open Classical in
/-- A map of entries that keeps the labels and has a left inverse on the tuples with labels gives
an injective map of chains. -/
theorem chainsMap_id_injective (φ : β → β') (ψ : β' → β)
    (hf : ∀ m B, ∀ x ∈ V m B, (LinearMap.id : L →ₗ[k] L) x ∈ V' m (φ ∘ B)) {m : ℕ}
    (hle : ∀ B, V' m (φ ∘ B) ≤ V m B)
    (hψ : ∀ (B : Fin m → β), ∀ x ∈ V m B, x ≠ 0 → ψ ∘ φ ∘ B = B) :
    Function.Injective (chainsMap hp hp' φ LinearMap.id hf m) := by
  let g : ∀ C : Fin m → β', ↥(V' m C) →ₗ[k] Chains V hp m := fun C =>
    if h : φ ∘ ψ ∘ C = C then
      (orderRelations V hp m).mkQ ∘ₗ DirectSum.lof k _ (fun B => ↥(V m B)) (ψ ∘ C) ∘ₗ
        Submodule.inclusion ((congrArg (V' m) h.symm).le.trans (hle (ψ ∘ C)))
    else 0
  have hg : ∀ C (x : ↥(V' m C)), φ ∘ ψ ∘ C = C → g C x = gen V hp (ψ ∘ C) x.1 := fun C x h => by
    simp only [g, dif_pos h]
    exact (gen_eq V hp (ψ ∘ C) ⟨x.1, hle (ψ ∘ C) (h.symm ▸ x.2)⟩).symm
  have hrel : orderRelations V' hp' m ≤ LinearMap.ker (DirectSum.toModule k _ _ g) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨C, σ, x⟩, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_zsmul, DirectSum.toModule_lof,
      DirectSum.toModule_lof, sub_eq_zero]
    by_cases h : φ ∘ ψ ∘ C = C
    · refine (hg (C ∘ σ) _ (congrArg (· ∘ ⇑σ) h)).trans ?_
      rw [hg C x h]
      exact gen_comp_perm V hp (ψ ∘ C) σ x.1
    · have h' : ¬φ ∘ ψ ∘ (C ∘ ⇑σ) = C ∘ ⇑σ := fun h' => h <| funext fun i => by
        simpa using congrFun h' (σ.symm i)
      dsimp only
      simp only [g, dif_neg h, dif_neg h', LinearMap.zero_apply, smul_zero]
  let r := (orderRelations V' hp' m).liftQ _ hrel
  refine Function.LeftInverse.injective (g := r) fun a => ?_
  suffices h : r ∘ₗ chainsMap hp hp' φ LinearMap.id hf m = LinearMap.id from LinearMap.congr_fun h a
  refine Submodule.linearMap_qext _ (DirectSum.linearMap_ext k fun B => LinearMap.ext fun x => ?_)
  show r (chainsMap hp hp' φ LinearMap.id hf m (Submodule.Quotient.mk
      (SignedComplex.single V B x))) =
    Submodule.Quotient.mk (SignedComplex.single V B x)
  rw [← gen_eq V hp, chainsMap_gen hp hp' φ LinearMap.id hf B x.2, LinearMap.id_apply,
    gen_eq V' hp' (φ ∘ B) ⟨x.1, hf m B x.1 x.2⟩]
  refine (DirectSum.toModule_lof k _ _).trans ?_
  by_cases hx : x.1 = 0
  · obtain rfl : x = 0 := Subtype.ext hx
    exact (map_zero (g (φ ∘ B))).trans
      ((((orderRelations V hp m).mkQ ∘ₗ DirectSum.lof k _ (fun B => ↥(V m B)) B).map_zero).symm.trans
        (gen_eq V hp B 0).symm)
  have hB := hψ B x.1 x.2 hx
  rw [hg _ _ (congrArg (φ ∘ ·) hB)]
  exact congrArg (fun C => gen V hp C x.1) hB

end Retraction

section General

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [CommRing K] (U : S.LocalRelations K)
  (M : Manifold (n + 1)) (c : S.Field M.boundary)

/-- The labels of tuples of glued blobs. -/
abbrev G (m : ℕ) (B : Fin m → GluedBlob M) : Submodule K (S.LinearFields K M) :=
  U.gluedBlobLabels M c B

local instance (m : ℕ) : AddCommGroup (Diagrams (G U M c) m) :=
  @DirectSum.instAddCommGroup (Fin m → GluedBlob M) (fun B => ↥(G U M c m B)) fun B =>
    (G U M c m B).addCommGroup

theorem hperm {m : ℕ} (B : Fin m → GluedBlob M) (σ : Equiv.Perm (Fin m)) :
    G U M c m (B ∘ σ) = G U M c m B :=
  U.gluedBlobLabels_comp_perm M c B σ

theorem hdel {m : ℕ} (B : Fin (m + 1) → GluedBlob M) (i : Fin (m + 1)) :
    G U M c (m + 1) B ≤ G U M c m (B ∘ i.succAbove) :=
  U.gluedBlobLabels_le M c B i

/-- The differential. -/
theorem gluedBlobComplex_d (m : ℕ) :
    (U.gluedBlobComplex M c).d (m + 1) m =
      ModuleCat.ofHom (boundary (G U M c) (hperm U M c) (hdel U M c) m) :=
  (ChainComplex.of_d (fun m => ModuleCat.of K (Chains (G U M c) (hperm U M c) m))
    (fun m => ModuleCat.ofHom (boundary (G U M c) (hperm U M c) (hdel U M c) m)) m :)

/-- Without blobs every combination with the boundary value is a diagram. -/
theorem gluedBlobLabels_empty (B : Fin 0 → GluedBlob M) :
    U.gluedBlobLabels M c B = S.withBoundary K M c := by
  refine le_antisymm (Submodule.span_le.2 fun _ hx => hx.1) fun x hx => Submodule.subset_span
    ⟨hx, Function.injective_of_subsingleton _, M, .homeo (Homeomorph.refl M), x,
      fun i => i.elim0, fun _ _ => rfl, ?_, fun i => i.elim0⟩
  have h : S.glueLinear K (.homeo (Homeomorph.refl M)) = LinearMap.id := by
    refine Finsupp.lhom_ext fun a b => ?_
    simp [SystemOfFields.glueLinear, SystemOfFields.glueAlong_refl]
  rw [h]
  rfl

/-- A combination whose restrictions to a component lie in zero relations is zero. -/
theorem eq_zero_of_mem_restrictionMem {P R Z : Manifold (n + 1)} (hP : P.IsBall)
    (e : P.sum R ≃ₜ Z) (hU : ∀ B hB b, U.rel B hB b = ⊥) {z : S.LinearFields K Z}
    (hz : z ∈ S.restrictionMem K U.rel hP e) : z = 0 := by
  have hw : S.mapLinear K e.symm z = 0 := Finsupp.ext fun w => by
    obtain ⟨⟨p, r⟩, rfl⟩ := (S.sumEquiv P R).surjective w
    have h0 := (Submodule.mem_iInf _).1 hz r
    simp only [Submodule.mem_comap, LinearMap.comp_apply, hU, iSup_bot, Submodule.mem_bot] at h0
    simpa [SystemOfFields.slice, Finsupp.lcomapDomain] using DFunLike.congr_fun h0 p
  exact Finsupp.mapDomain_injective (S.map e.symm).injective
    (hw.trans (Finsupp.mapDomain_zero).symm)

/-- Twigs carry local relations: without relations there are no diagrams with one blob. -/
theorem gluedBlobLabels_eq_bot_of_rel (hU : ∀ B hB b, U.rel B hB b = ⊥)
    (B : Fin 1 → GluedBlob M) : U.gluedBlobLabels M c B = ⊥ := by
  refine eq_bot_iff.2 (Submodule.span_le.2 ?_)
  rintro x ⟨-, -, M₀, h, y, -, -, rfl, htwig⟩
  obtain ⟨Z, P, R, d₁, d₂, e, hP, hat, hmem⟩ := htwig 0 fun j hj => by
    rw [Subsingleton.elim j 0] at hj
    exact hj.ne rfl
  rw [SetLike.mem_coe, Submodule.mem_bot, glueLinear_of_bind (S.glueAlong_stage hat.1),
    LinearMap.comp_apply, eq_zero_of_mem_restrictionMem U hP e hU hmem, map_zero]

/-- Degree `0` is the module of combinations of fields with the boundary value. -/
theorem exists_equiv_degree_zero :
    ∃ e : (U.gluedBlobComplex M c).X 0 ≃ₗ[K] ↥(S.withBoundary K M c),
      ∀ x : ↥(S.withBoundary K M c), e (gen (G U M c) (hperm U M c) ![] x.1) = x := by
  have hle : ∀ B : Fin 0 → GluedBlob M, G U M c 0 B ≤ S.withBoundary K M c := fun B =>
    (gluedBlobLabels_empty U M c B).le
  let φ : Chains (G U M c) (hperm U M c) 0 →ₗ[K] ↥(S.withBoundary K M c) :=
    chainsZeroLift (G U M c) (hperm U M c) fun B => Submodule.inclusion (hle B)
  have key : ∀ x : ↥(S.withBoundary K M c),
      φ (gen (G U M c) (hperm U M c) ![] x.1) = x := fun x =>
    chainsZeroLift_gen (G U M c) (hperm U M c) _ ((gluedBlobLabels_empty U M c ![]).ge x.2)
  refine ⟨LinearEquiv.ofBijective φ ⟨fun a b hab => ?_, fun x => ⟨_, key x⟩⟩, key⟩
  have hgen : ∀ a, ∃ y : ↥(S.withBoundary K M c),
      a = gen (G U M c) (hperm U M c) ![] y.1 := fun a => by
    obtain ⟨d, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    refine ⟨⟨(d ![]).1, hle _ (d ![]).2⟩, ?_⟩
    rw [show gen (G U M c) (hperm U M c) ![] (d ![]).1 = _ from
      gen_eq (G U M c) (hperm U M c) ![] (d ![])]
    congr 1
    ext B
    obtain rfl : B = ![] := Subsingleton.elim _ _
    simp [SignedComplex.single, DirectSum.lof_eq_of]
  obtain ⟨y, rfl⟩ := hgen a
  obtain ⟨z, rfl⟩ := hgen b
  rw [key, key] at hab
  rw [hab]

/-- Twigs carry local relations: without relations the complex has nothing in degree `1`. -/
theorem subsingleton_degree_one_of_rel (hU : ∀ B hB b, U.rel B hB b = ⊥) :
    Subsingleton ((U.gluedBlobComplex M c).X 1) := by
  have h0 : (LinearMap.id : Chains (G U M c) (hperm U M c) 1 →ₗ[K] _) = 0 :=
    Submodule.linearMap_qext _ (DirectSum.linearMap_ext K fun B => LinearMap.ext fun x => by
      obtain rfl : x = 0 := Subtype.ext ((Submodule.mem_bot K).1
        ((gluedBlobLabels_eq_bot_of_rel U M c hU B).le x.2))
      simp)
  exact subsingleton_of_forall_eq (0 : Chains (G U M c) (hperm U M c) 1)
    fun q => LinearMap.congr_fun h0 q

/-- The boundary of a two-blob diagram forgets one blob at a time with opposite signs. -/
theorem d_two {B B' : GluedBlob M} {x : S.LinearFields K M}
    (hx : x ∈ U.gluedBlobLabels M c ![B, B']) :
    (U.gluedBlobComplex M c).d 2 1 (gen (G U M c) (hperm U M c) ![B, B'] x) =
      gen (G U M c) (hperm U M c) ![B'] x - gen (G U M c) (hperm U M c) ![B] x := by
  rw [gluedBlobComplex_d]
  show boundary (G U M c) (hperm U M c) (hdel U M c) 1
    (gen (G U M c) (hperm U M c) ![B, B'] x) = _
  rw [boundary_gen (G U M c) (hperm U M c) (hdel U M c) hx, Fin.sum_univ_two,
    show (![B, B'] ∘ Fin.succAbove 0 : Fin 1 → GluedBlob M) = ![B'] from
      funext fun i => by fin_cases i; rfl,
    show (![B, B'] ∘ Fin.succAbove 1 : Fin 1 → GluedBlob M) = ![B] from
      funext fun i => by fin_cases i; rfl]
  simp [sub_eq_add_neg]

/-- Exchanging two blobs changes the sign. -/
theorem gen_swap (B B' : GluedBlob M) (x : S.LinearFields K M) :
    (gen (G U M c) (hperm U M c) ![B', B] x : (U.gluedBlobComplex M c).X 2) =
      -(gen (G U M c) (hperm U M c) ![B, B'] x) := by
  have h := gen_comp_perm (G U M c) (hperm U M c) ![B, B'] (Equiv.swap 0 1) x
  rw [show (![B, B'] ∘ Equiv.swap 0 1 : Fin 2 → GluedBlob M) = ![B', B] from
    funext fun i => by fin_cases i <;> rfl, Equiv.Perm.sign_swap (by decide)] at h
  simp at h
  exact h

/-- The boundary of a one-blob diagram is its field. -/
theorem d_one {B : GluedBlob M} {x : S.LinearFields K M} (hx : x ∈ U.gluedBlobLabels M c ![B]) :
    (U.gluedBlobComplex M c).d 1 0 (gen (G U M c) (hperm U M c) ![B] x) =
      gen (G U M c) (hperm U M c) ![] x := by
  rw [gluedBlobComplex_d]
  show boundary (G U M c) (hperm U M c) (hdel U M c) 0 (gen (G U M c) (hperm U M c) ![B] x) = _
  rw [boundary_gen (G U M c) (hperm U M c) (hdel U M c) hx, Fin.sum_univ_one,
    show (![B] ∘ Fin.succAbove 0 : Fin 0 → GluedBlob M) = ![] from Subsingleton.elim _ _]
  simp

end General

/-! ### Embedded blobs -/

section Embedded

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [_root_.Field K] (U : S.LocalRelations K)
  (M : Manifold (n + 1)) (c : S.Field M.boundary)

/-- A field of a diagram on embedded blobs is one of a diagram on the glued blobs they give. -/
theorem blobLabels_le_gluedBlobLabels {m : ℕ} (B : Fin m → Set M) :
    U.blobLabels M c B ≤ U.gluedBlobLabels M c (embeddedBlob ∘ B) := by
  refine Submodule.span_mono fun x hx => ?_
  obtain ⟨hc, hB, M₀, h, y, hh, hy, hxy, htwig⟩ := hx
  refine ⟨hc, (isGluedBlobConfiguration_embeddedBlob ⟨hB, M₀, h, hh⟩).1, M₀, h, y, fun i => ?_,
    hy, hxy, fun i hi => ?_⟩
  · obtain ⟨Z, P, R, d₁, d₂, e, hat⟩ := hh i
    exact ⟨Z, P, R, d₁, d₂, e, isGluedBlobAt_embeddedBlob hat⟩
  · have hs : ∀ j, blobSupport (embeddedBlob (B j)) = B j := fun j => by
      obtain ⟨Z, P, R, d₁, d₂, e, hat⟩ := hh j
      exact blobSupport_embeddedBlob hat
    obtain ⟨Z, P, R, d₁, d₂, e, hP, hat, hmem⟩ := htwig i fun j hj => hi j <| by
      simpa [Function.comp_apply, hs] using hj
    exact ⟨Z, P, R, d₁, d₂, e, hP, isGluedBlobAt_embeddedBlob hat, hmem⟩

/-- The complex on embedded blobs maps into the complex on glued blobs. -/
def inclusion : U.blobComplex M c ⟶ U.gluedBlobComplex M c :=
  complexMap (BlobComplexSanity.hperm U M c) (hperm U M c) (BlobComplexSanity.hdel U M c)
    (hdel U M c) embeddedBlob LinearMap.id
    fun _ B _ hx => blobLabels_le_gluedBlobLabels U M c B hx

/-- It keeps the field and the embedded parametrisations of each blob. -/
theorem inclusion_diagram {m : ℕ} (B : Fin m → Set M) {x : S.LinearFields K M}
    (hx : x ∈ U.blobLabels M c B) :
    (inclusion U M c).f m (BlobComplexSanity.diagram U M c B x) =
      gen (G U M c) (hperm U M c) (embeddedBlob ∘ B) x :=
  chainsMap_gen (BlobComplexSanity.hperm U M c) (hperm U M c) embeddedBlob LinearMap.id
    (fun _ B _ hx => blobLabels_le_gluedBlobLabels U M c B hx) B hx

/-- In degree `0` the complex on embedded blobs is recovered: its map into the complex on glued
blobs is bijective. -/
theorem inclusion_zero_bijective : Function.Bijective ((inclusion U M c).f 0) := by
  obtain ⟨e, he⟩ := BlobComplexSanity.exists_equiv_degree_zero U M c
  obtain ⟨e', he'⟩ := exists_equiv_degree_zero U M c
  have key : ∀ a, e' ((inclusion U M c).f 0 a) = e a := fun a => by
    obtain ⟨x, rfl⟩ := e.symm.surjective a
    have hx : e.symm x = BlobComplexSanity.diagram U M c ![] x.1 :=
      e.injective (by rw [e.apply_symm_apply, he])
    rw [hx, he, inclusion_diagram U M c ![]
      ((BlobComplexSanity.blobLabels_empty U M c ![]).ge x.2),
      show (embeddedBlob ∘ ![] : Fin 0 → GluedBlob M) = ![] from Subsingleton.elim _ _]
    exact he' x
  refine ⟨fun a b h => e.injective (by rw [← key, ← key, h]), fun y =>
    ⟨e.symm (e' y), e'.injective (by rw [key, e.apply_symm_apply])⟩⟩

/-- A one-blob diagram on an embedded ball is kept: its image is zero only if its field is. -/
theorem inclusion_one_injective {B : Set M} {x : S.LinearFields K M}
    (hx : x ∈ U.blobLabels M c ![B])
    (h : (inclusion U M c).f 1 (BlobComplexSanity.diagram U M c ![B] x) = 0) : x = 0 := by
  have hx' := blobLabels_le_gluedBlobLabels U M c ![B] hx
  rw [inclusion_diagram U M c ![B] hx,
    show (embeddedBlob ∘ ![B] : Fin 1 → GluedBlob M) = ![embeddedBlob B] from
      funext fun i => by fin_cases i; rfl] at h
  rw [show (embeddedBlob ∘ ![B] : Fin 1 → GluedBlob M) = ![embeddedBlob B] from
    funext fun i => by fin_cases i; rfl] at hx'
  obtain ⟨e, he⟩ := exists_equiv_degree_zero U M c
  have h0 := d_one U M c hx'
  rw [h, map_zero] at h0
  have hb : x ∈ S.withBoundary K M c := U.blobLabels_le_withBoundary M c _ hx
  have := congrArg Subtype.val (((congrArg e h0).symm.trans (map_zero e)))
  rw [he ⟨x, hb⟩] at this
  exact this

/-- A glued blob that consists of the embedded parametrisations of a set is an embedded blob with
that set of points. -/
theorem isBlobAt_of_isGluedBlobAt_embeddedBlob {M₀ Z P R : Manifold (n + 1)}
    {h : GluingSequence M₀ M} {B : Set M} {d₁ : GluingSequence M₀ Z} {d₂ : GluingSequence Z M}
    {e : P.sum R ≃ₜ Z} (hat : IsGluedBlobAt h (embeddedBlob B) d₁ d₂ e) :
    IsBlobAt h B d₁ d₂ e := by
  obtain ⟨hs, hP, hB⟩ := hat
  obtain ⟨ψ⟩ := hP
  let f : P → M := fun p => d₂.proj (e (Sum.inl p))
  have hf : Continuous f := d₂.proj.continuous.comp (e.continuous.comp continuous_inl)
  obtain ⟨hinj, hrange⟩ : (⟨f ∘ ψ.symm, hf.comp ψ.symm.continuous⟩ : C(_, M)) ∈ embeddedBlob B :=
    hB.symm ▸ ⟨ψ.symm, rfl⟩
  refine ⟨hs, ⟨ψ⟩, fun p q hpq => ψ.injective (hinj ?_), ?_⟩
  · show f (ψ.symm (ψ p)) = f (ψ.symm (ψ q))
    simpa [f] using hpq
  · exact (ψ.symm.surjective.range_comp f).symm.trans hrange

/-- The complex on embedded blobs, indexed by their subsets, is recovered in every degree: on a
tuple of embedded blobs the diagrams are the same. -/
theorem gluedBlobLabels_embeddedBlob_eq {m : ℕ} (B : Fin m → Set M) :
    U.gluedBlobLabels M c (embeddedBlob ∘ B) = U.blobLabels M c B := by
  refine le_antisymm (Submodule.span_mono fun x hx => ?_)
    (blobLabels_le_gluedBlobLabels U M c B)
  obtain ⟨hc, hB, M₀, h, y, hh, hy, hxy, htwig⟩ := hx
  have hh' : IsCompatible h B := fun i => by
    obtain ⟨Z, P, R, d₁, d₂, e, hat⟩ := hh i
    exact ⟨Z, P, R, d₁, d₂, e, isBlobAt_of_isGluedBlobAt_embeddedBlob M hat⟩
  have hs : ∀ j, blobSupport (embeddedBlob (B j)) = B j := fun j => by
    obtain ⟨Z, P, R, d₁, d₂, e, hat⟩ := hh' j
    exact blobSupport_embeddedBlob hat
  refine ⟨hc, hB.of_comp, M₀, h, y, hh', hy, hxy, fun i hi => ?_⟩
  obtain ⟨Z, P, R, d₁, d₂, e, hP, hat, hmem⟩ := htwig i fun j hj => hi j <| by
    simpa [Function.comp_apply, hs] using hj
  exact ⟨Z, P, R, d₁, d₂, e, hP, isBlobAt_of_isGluedBlobAt_embeddedBlob M hat, hmem⟩

/-- The complex on embedded blobs, indexed by their subsets, is a subcomplex: in every degree its
map into the complex of glued blobs loses nothing. -/
theorem inclusion_injective (m : ℕ) : Function.Injective ((inclusion U M c).f m) :=
  chainsMap_id_injective (BlobComplexSanity.hperm U M c) (hperm U M c) embeddedBlob blobSupport
    (fun _ B _ hx => blobLabels_le_gluedBlobLabels U M c B hx)
    (fun B => (gluedBlobLabels_embeddedBlob_eq U M c B).le) fun B x hx hx0 => by
      by_contra hne
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
      refine hx0 ((Submodule.mem_bot K).1 ((?_ : U.blobLabels M c B ≤ ⊥) hx))
      refine Submodule.span_le.2 ?_
      rintro y ⟨-, -, M₀, h, -, hh, -⟩
      obtain ⟨Z, P, R, d₁, d₂, e, hat⟩ := hh i
      exact absurd (blobSupport_embeddedBlob hat) hi

/-! ### Two disjoint blobs -/

/-- Two disjoint blobs, as on the source's p.21: with coefficients in a field, the fields of the
diagrams on the balls `P` and `Q` of `P ⊔ Q ⊔ R` are the sums of products of a local relation on
`P`, a local relation on `Q` and a field on `R` that have the boundary value `c`. -/
theorem gluedBlobLabels_disjoint_pair {P Q : Manifold (n + 1)} (hP : P.IsBall) (hQ : Q.IsBall)
    (R : Manifold (n + 1)) (c : S.Field (P.sum (Q.sum R)).boundary) :
    U.gluedBlobLabels (P.sum (Q.sum R)) c
        ![parametrisations (P := P) (M := P.sum (Q.sum R)) fun p => Sum.inl p,
          parametrisations (P := Q) (M := P.sum (Q.sum R)) fun q => Sum.inr (Sum.inl q)] =
      Submodule.span K {x | x ∈ S.withBoundary K (P.sum (Q.sum R)) c ∧
        ∃ (b : S.Field P.boundary) (b' : S.Field Q.boundary) (r : S.Field R),
          ∃ u ∈ U.rel P hP b, ∃ v ∈ U.rel Q hQ b',
            x = SystemOfFields.pairFields P (Q.sum R) u (S.withField K r v)} :=
  ComplementaryLemmas.PairLabels.gluedBlobLabels_pair_eq_span U hP hQ R c

/-- Other coefficients lie outside the source, and there two disjoint balls can have more labels
than sums of products of relations: over `ℤ`, with one field on every manifold and its even
multiples as local relations, twice the field labels the two balls, while products are multiples of
four. -/
theorem exists_gluedBlobLabels_not_products (P Q : Manifold (n + 1)) (hP : P.IsBall)
    (hQ : Q.IsBall) :
    ∃ (S : SystemOfFields (n + 1)) (U : S.LocalRelations ℤ) (c : S.Field (P.sum Q).boundary),
      ¬U.gluedBlobLabels (P.sum Q) c
          ![parametrisations (P := P) (M := P.sum Q) fun p => Sum.inl p,
            parametrisations (P := Q) (M := P.sum Q) fun q => Sum.inr q] ≤
        ⨆ b, ⨆ b', Submodule.map₂ (SystemOfFields.pairFields P Q) (U.rel P hP b) (U.rel Q hQ b') :=
  ⟨_, ComplementaryLemmas.EvenRelations.evenRelations,
    ComplementaryLemmas.EvenRelations.theField (P.sum Q).boundary (Nat.le_succ n),
    ComplementaryLemmas.EvenRelations.not_gluedBlobLabels_le_products hP hQ _⟩

end Embedded

/-! ### Balls -/

section Ball

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [CommRing K] (U : S.LocalRelations K)
  (M : Manifold (n + 1)) (c : S.Field M.boundary)

/-- The whole manifold as a blob. -/
def wholeBlob : GluedBlob M := parametrisations (P := M) fun x => x

/-- The last manifold of a decomposition is a stage, identified with the target. -/
theorem exists_last_stage : ∀ {k : ℕ} {X W : Manifold k} (h : GluingSequence X W),
    ∃ (Z : Manifold k) (d₁ : GluingSequence X Z) (e : Z ≃ₜ W), h.IsStage d₁ (.homeo e)
  | _, X, _, .homeo e => ⟨X, _, e, .here _⟩
  | _, _, _, .glue g h =>
    let ⟨Z, d₁, e, he⟩ := exists_last_stage h
    ⟨Z, .glue g d₁, e, .later g he⟩

/-- Labels are carried by tuples of distinct blobs. -/
theorem gluedBlobLabels_eq_bot_of_not_injective {m : ℕ} (B : Fin m → GluedBlob M)
    (h : ¬Function.Injective B) : U.gluedBlobLabels M c B = ⊥ :=
  eq_bot_iff.2 (Submodule.span_le.2 fun _ hx => absurd hx.2.1 h)

/-- The blobs of a non-zero diagram come from one decomposition: any two of them are nested or
have disjoint interiors. -/
theorem blobs_nested_or_disjoint {m : ℕ} (B : Fin m → GluedBlob M)
    (hB : U.gluedBlobLabels M c B ≠ ⊥) (i j : Fin m) :
    blobSupport (B i) ⊆ blobSupport (B j) ∨ blobSupport (B j) ⊆ blobSupport (B i) ∨
      Disjoint (interior (blobSupport (B i))) (interior (blobSupport (B j))) := by
  by_contra hij
  refine hB (eq_bot_iff.2 (Submodule.span_le.2 ?_))
  rintro x ⟨-, hinj, M₀, h, y, hh, -, -, -⟩
  exact absurd (ConfigurationSanity.glued_nested_or_disjoint ⟨hinj, M₀, h, hh⟩ i j) hij

/-- On a ball a diagram stays a diagram when the whole ball is added as an outermost blob. -/
theorem gluedBlobLabels_le_cons (hM : M.IsBall) {m : ℕ} (B : Fin (m + 1) → GluedBlob M)
    (ha : wholeBlob M ∉ range B) :
    U.gluedBlobLabels M c B ≤ U.gluedBlobLabels M c (Fin.cons (wholeBlob M) B) := by
  refine Submodule.span_mono fun x hx => ?_
  obtain ⟨hc, hB, M₀, h, y, hh, hy, hxy, htwig⟩ := hx
  obtain ⟨Zl, dl, el, hstage⟩ := exists_last_stage h
  let e₀ : M.sum (empty (n + 1)) ≃ₜ Zl := (sumEmpty M).trans el.symm
  have hat : IsGluedBlobAt h (wholeBlob M) dl (.homeo el) e₀ :=
    ⟨hstage, hM, congrArg (parametrisations (P := M) (M := M))
      (funext fun p => (el.apply_symm_apply p).symm)⟩
  have hsupp : blobSupport (wholeBlob M) = univ :=
    (blobSupport_parametrisations hM continuous_id).trans range_id
  refine ⟨hc, Fin.cons_injective_iff.2 ⟨ha, hB⟩, M₀, h, y,
    fun i => Fin.cases ⟨_, _, _, _, _, _, hat⟩ hh i, hy, hxy, fun i hi => ?_⟩
  induction i using Fin.cases with
  | succ i => exact htwig i fun j hj => hi j.succ (by simpa using hj)
  | zero =>
    have h0 : IsTwigBlob (fun j => blobSupport (B j)) 0 := fun j hj => hi j.succ (by
      simpa [hsupp] using hj.trans_subset (subset_univ _))
    obtain ⟨Z, P, R, d₁, d₂, e, hP, hatB, hmem⟩ := htwig 0 h0
    let d : GluingSequence Z Zl := d₂.append (.homeo el.symm)
    refine ⟨Zl, M, empty (n + 1), dl, .homeo el, e₀, hM, hat, ?_⟩
    have hd : ∀ a, S.glueAlong dl a = (S.glueAlong d₁ a).bind (S.glueAlong d) := fun a => by
      have h₁ := (S.glueAlong_stage hstage a).symm.trans (S.glueAlong_stage hatB.1 a)
      have h₂ : ∀ b, S.glueAlong d b =
          (S.glueAlong d₂ b).bind (S.glueAlong (.homeo el.symm)) :=
        fun b => S.glueAlong_append d₂ _ b
      rw [funext h₂, ← Option.bind_assoc, ← h₁, Option.bind_assoc]
      cases S.glueAlong dl a with
      | none => rfl
      | some b =>
        show some b = (some (S.map el b)).bind fun v => some (S.map el.symm v)
        rw [Option.bind_some, ← S.map_trans, Homeomorph.self_trans_symm, S.map_refl]
    rw [glueLinear_of_bind hd, LinearMap.comp_apply]
    refine U.map_restrictionMem_le hP hM e e₀ d (fun p => ?_) (Submodule.mem_map_of_mem hmem)
    obtain ⟨v | v, hv⟩ := e₀.surjective (d.proj (e (Sum.inl p)))
    exacts [⟨v, hv⟩, v.elim]

/-- **Balls are acyclic** (Proposition 3.2.1): with self-glued blobs a summand for each way of
cutting, every cycle of positive degree on a ball still bounds. -/
theorem exists_d_eq_of_isBall (hM : M.IsBall) (m : ℕ) (z : (U.gluedBlobComplex M c).X (m + 1))
    (hz : (U.gluedBlobComplex M c).d (m + 1) m z = 0) :
    ∃ r, (U.gluedBlobComplex M c).d (m + 2) (m + 1) r = z := by
  rw [gluedBlobComplex_d] at hz ⊢
  exact exists_boundary_eq_of_cone (V := G U M c) (hperm U M c) (hdel U M c) (wholeBlob M)
    (fun B h => gluedBlobLabels_eq_bot_of_not_injective U M c B h)
    (fun B ha => gluedBlobLabels_le_cons U M c hM B ha) hz

end Ball

/-! ### The circle -/

section Circle

open LocalRelationsSanity MapModel

/-- The zero map on the circle. -/
def circleZero : (LocalRelationsSanity.S ℝ 0).Field circle :=
  ⟨⟨fun _ => 0, continuous_const⟩, le_rfl⟩

/-- The distance to the base point. -/
def circleNorm : (LocalRelationsSanity.S ℝ 0).Field circle :=
  ⟨(⟨fun x => ‖x‖, continuous_norm⟩ : C(UnitAddCircle, ℝ)), le_rfl⟩

theorem circleZero_ne_circleNorm : circleZero ≠ circleNorm := fun e => by
  have h := congrArg (fun w : (LocalRelationsSanity.S ℝ 0).Field circle =>
    w.1 ((1 / 2 : ℝ) : UnitAddCircle)) e
  change (0 : ℝ) = ‖((1 / 2 : ℝ) : UnitAddCircle)‖ at h
  rw [eq_comm, norm_eq_zero, ← QuotientAddGroup.mk_zero,
    AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0) (by norm_num) (by norm_num)] at h
  norm_num at h

open Classical in
/-- The difference of the two maps is a diagram on the circle cut at the base point. -/
theorem difference_circle_mem :
    single circleZero (1 : ℚ) - single circleNorm 1 ∈
      (homotopic ℝ 0 ℚ).gluedBlobLabels circle ((LocalRelationsSanity.S ℝ 0).bd circleZero)
        ![parametrisations (P := interval) (M := circle) closeUp.proj] := by
  let h : GluingSequence interval circle := .glue closeUp (.homeo (Homeomorph.refl circle))
  let a : (LocalRelationsSanity.S ℝ 0).Field interval :=
    ⟨circleZero.1.comp closeUp.proj, le_rfl⟩
  let a' : (LocalRelationsSanity.S ℝ 0).Field interval :=
    ⟨circleNorm.1.comp closeUp.proj, le_rfl⟩
  have hrel : Rel a a' :=
    ⟨{ toFun := fun w : unitInterval × unitInterval => (w.1 : ℝ) * ‖((w.2 : ℝ) : UnitAddCircle)‖
       continuous_toFun := (continuous_subtype_val.comp continuous_fst).mul
         (continuous_norm.comp ((AddCircle.continuous_mk' 1).comp
           (continuous_subtype_val.comp continuous_snd)))
       map_zero_left := fun t => zero_mul _
       map_one_left := fun t => one_mul _
       prop' := fun s (t : unitInterval) ht => by
         have ht' : t ∈ ({0, 1} : Set unitInterval) := TopManifold.boundary_unitInterval.subset ht
         show (s : ℝ) * ‖((t : ℝ) : UnitAddCircle)‖ = 0
         rcases ht' with rfl | rfl <;> simp [AddCircle.coe_period] }⟩
  have hbd : (LocalRelationsSanity.S ℝ 0).bd circleNorm =
      (LocalRelationsSanity.S ℝ 0).bd circleZero :=
    MapField.ext fun x => (isEmpty_boundary_circle.false x).elim
  have hz : (LocalRelationsSanity.S ℝ 0).glueAlong h a = some circleZero :=
    (glueAlong_eq_some h a _).2 fun _ => rfl
  have hn : (LocalRelationsSanity.S ℝ 0).glueAlong h a' = some circleNorm :=
    (glueAlong_eq_some h a' _).2 fun _ => rfl
  have hat : IsGluedBlobAt h (parametrisations (P := interval) (M := circle) closeUp.proj)
      (.homeo (Homeomorph.refl interval)) h (sumEmpty interval) :=
    ⟨.here _, isBall_interval, rfl⟩
  refine Submodule.subset_span ⟨sub_mem (Finsupp.single_mem_supported ℚ 1 rfl)
      (Finsupp.single_mem_supported ℚ 1 hbd), Function.injective_of_subsingleton _, interval, h,
    single a 1 - single a' 1, fun i => ⟨_, _, _, _, _, _, by fin_cases i; exact hat⟩,
    fun b hb => ?_, ?_, fun i _ => ⟨_, _, _, _, _, _, isBall_interval, by fin_cases i; exact hat, ?_⟩⟩
  · rcases Finset.mem_union.1 (Finsupp.support_sub hb) with hb | hb <;>
      obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hb)
    exacts [hz ▸ rfl, hn ▸ rfl]
  · simp [SystemOfFields.glueLinear, hz, hn]
  · rw [show (LocalRelationsSanity.S ℝ 0).glueLinear ℚ (.homeo (Homeomorph.refl interval)) =
      LinearMap.id from Finsupp.lhom_ext fun a b => by
        simp [SystemOfFields.glueLinear, SystemOfFields.glueAlong_refl]]
    exact sub_mem_restrictionMem ℚ isBall_interval (sumEmpty interval) ⟨fun r => r.elim, hrel⟩

/-- A blob glued to itself carries a non-zero label. -/
theorem exists_label_on_self_glued_blob :
    ∃ (S : SystemOfFields 1) (U : S.LocalRelations ℚ) (c : S.Field circle.boundary)
      (x : S.LinearFields ℚ circle),
      x ∈ U.gluedBlobLabels circle c ![parametrisations (P := interval) (M := circle) closeUp.proj]
        ∧ x ≠ 0 := by
  refine ⟨_, _, _, _, difference_circle_mem, fun h => ?_⟩
  have := DFunLike.congr_fun h circleZero
  simp [circleZero_ne_circleNorm] at this

/-- On the circle the blob glued to itself gives a chain of degree `1` with non-zero boundary. -/
theorem exists_d_self_glued_ne_zero :
    ∃ (S : SystemOfFields 1) (U : S.LocalRelations ℚ) (c : S.Field circle.boundary)
      (x : S.LinearFields ℚ circle),
      (U.gluedBlobComplex circle c).d 1 0 (gen (fun _ B => U.gluedBlobLabels circle c B)
        (fun B σ => U.gluedBlobLabels_comp_perm circle c B σ)
        ![parametrisations (P := interval) (M := circle) closeUp.proj] x) ≠ 0 := by
  refine ⟨_, homotopic ℝ 0 ℚ, (LocalRelationsSanity.S ℝ 0).bd circleZero,
    single circleZero (1 : ℚ) - single circleNorm 1, fun h => ?_⟩
  have h' := (d_one (homotopic ℝ 0 ℚ) circle _ difference_circle_mem).symm.trans h
  obtain ⟨e, he⟩ := exists_equiv_degree_zero (homotopic ℝ 0 ℚ) circle
    ((LocalRelationsSanity.S ℝ 0).bd circleZero)
  let x : ↥((LocalRelationsSanity.S ℝ 0).withBoundary ℚ circle
      ((LocalRelationsSanity.S ℝ 0).bd circleZero)) :=
    ⟨_, (gluedBlobLabels_empty (homotopic ℝ 0 ℚ) circle _ _).le
      ((homotopic ℝ 0 ℚ).gluedBlobLabels_le circle _ _ 0 difference_circle_mem :
        _ ∈ (homotopic ℝ 0 ℚ).gluedBlobLabels circle _
          (![parametrisations (P := interval) (M := circle) closeUp.proj] ∘ Fin.succAbove 0))⟩
  have hx : x = 0 := (he x).symm.trans ((congrArg e h').trans (map_zero e))
  have := congrArg (fun y : ↥((LocalRelationsSanity.S ℝ 0).withBoundary ℚ circle
    ((LocalRelationsSanity.S ℝ 0).bd circleZero)) => y.1 circleZero) hx
  simp [x, circleZero_ne_circleNorm] at this

/-- The complex of the circle is not trivial in degrees `0` and `1`. -/
theorem exists_nontrivial_circle :
    ∃ (S : SystemOfFields 1) (U : S.LocalRelations ℚ) (c : S.Field circle.boundary),
      Nontrivial ((U.gluedBlobComplex circle c).X 0) ∧
        Nontrivial ((U.gluedBlobComplex circle c).X 1) := by
  obtain ⟨S, U, c, x, h⟩ := exists_d_self_glued_ne_zero
  exact ⟨S, U, c, ⟨⟨_, 0, h⟩⟩, ⟨⟨_, 0, fun e => h ((congrArg _ e).trans (map_zero _))⟩⟩⟩

/-- Among embedded blobs the whole circle carries no diagram. -/
theorem blobLabels_circle_eq_bot :
    (homotopic ℝ 0 ℚ).blobLabels circle ((LocalRelationsSanity.S ℝ 0).bd circleZero)
      ![(univ : Set circle)] = ⊥ :=
  BlobComplexSanity.blobLabels_eq_bot _ _ _ not_isBlobConfiguration_circle

/-- On the circle the fields of the diagrams with one glued blob span exactly the relations of the
skein module: in degree `0` the source's proposition holds also with blobs glued to themselves. -/
theorem iSup_gluedBlobLabels_one_circle {T : Type} [TopologicalSpace T] {K : Type} [CommRing K]
    (U : (MapModel.maps 1 T).LocalRelations K) (d : (MapModel.maps 1 T).Field circle.boundary) :
    ⨆ B : Fin 1 → GluedBlob circle, U.gluedBlobLabels circle d B = U.skeinRelations circle d :=
  QuantisationTheory.BlobSelfGlued.iSup_gluedBlobLabels_one U d

end Circle

/-! ### Two cuts of the circle -/

section Cuts

open MapModel ConfigurationSanity LocalRelationsSanity

/-- Maps to the circle as fields. -/
abbrev windS : SystemOfFields 1 := LocalRelationsSanity.S UnitAddCircle 0

/-- A map of the line into the circle has a lift. -/
theorem exists_lift_line (f : C(ℝ, UnitAddCircle)) :
    ∃ F : C(ℝ, ℝ), ∀ r, ((F r : ℝ) : UnitAddCircle) = f r := by
  obtain ⟨e, he⟩ := QuotientAddGroup.mk_surjective (f 0)
  obtain ⟨F, hF, -⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
    f (a₀ := 0) (e₀ := e) he
  exact ⟨F, congrFun hF.2⟩

/-- A field on the circle read on the line. -/
def onLine (f : windS.Field circle) : C(ℝ, UnitAddCircle) :=
  (f.1 : C(UnitAddCircle, UnitAddCircle)).comp ⟨fun r : ℝ => (r : UnitAddCircle),
    AddCircle.continuous_mk' 1⟩

/-- A real representative of a point of the circle. -/
def rep (x : UnitAddCircle) : ℝ := (AddCircle.equivIco 1 0 x).1

theorem coe_rep (x : UnitAddCircle) : ((rep x : ℝ) : UnitAddCircle) = x :=
  AddCircle.coe_equivIco

/-- How far a lift of `f` moves between two points, read on `[0, 1)`. -/
def potential (f : windS.Field circle) (x y : UnitAddCircle) : ℝ :=
  (exists_lift_line (onLine f)).choose (rep y) - (exists_lift_line (onLine f)).choose (rep x)

/-- Every lift computes it. -/
theorem potential_eq {f : windS.Field circle} (F : C(ℝ, ℝ))
    (hF : ∀ r, ((F r : ℝ) : UnitAddCircle) = onLine f r) (x y : UnitAddCircle) :
    potential f x y = F (rep y) - F (rep x) := by
  set F₀ := (exists_lift_line (onLine f)).choose with hF₀def
  have hF₀ := (exists_lift_line (onLine f)).choose_spec
  have hk : ((F 0 - F₀ 0 : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub, hF, hF₀, sub_self]
  have h : (fun r => F₀ r + (F 0 - F₀ 0)) = ⇑F :=
    (AddCircle.isCoveringMap_coe (1 : ℝ)).eq_of_comp_eq (by fun_prop) F.continuous
      (funext fun r => by
        show ((F₀ r + (F 0 - F₀ 0) : ℝ) : UnitAddCircle) = ((F r : ℝ) : UnitAddCircle)
        rw [AddCircle.coe_add, hk, add_zero, hF₀, hF]) 0 (by ring)
  rw [show potential f x y = F₀ (rep y) - F₀ (rep x) from rfl, ← h]
  ring

/-- It is unchanged by homotopies fixing the two points. -/
theorem potential_eq_of_homotopy {f g : windS.Field circle}
    (L : C(unitInterval × UnitAddCircle, UnitAddCircle)) (h₀ : ∀ x, L (0, x) = f.1 x)
    (h₁ : ∀ x, L (1, x) = g.1 x) {x y : UnitAddCircle} (hx : ∀ t, L (t, x) = f.1 x)
    (hy : ∀ t, L (t, y) = f.1 y) : potential f x y = potential g x y := by
  let cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  obtain ⟨F, hF⟩ := exists_lift_line (onLine f)
  let H : C(unitInterval × ℝ, UnitAddCircle) :=
    L.comp ⟨fun w => (w.1, (w.2 : UnitAddCircle)), continuous_fst.prodMk
      ((AddCircle.continuous_mk' 1).comp continuous_snd)⟩
  have hH : ∀ r, H (0, r) = ((F r : ℝ) : UnitAddCircle) := fun r =>
    (h₀ _).trans (hF r).symm
  let G := cov.liftHomotopy H F hH
  have hG : ∀ t r, ((G (t, r) : ℝ) : UnitAddCircle) = L (t, (r : UnitAddCircle)) := fun t r =>
    congrFun (cov.liftHomotopy_lifts H F hH) (t, r)
  have hfix : ∀ z : UnitAddCircle, (∀ t, L (t, z) = f.1 z) → G (1, rep z) = F (rep z) :=
    fun z hz => congrFun (cov.eq_of_comp_eq (g₁ := fun t : unitInterval => G (t, rep z))
      (g₂ := fun _ => F (rep z)) (by fun_prop) continuous_const
      (funext fun t => by
        show ((G (t, rep z) : ℝ) : UnitAddCircle) = ((F (rep z) : ℝ) : UnitAddCircle)
        rw [hG, hF, coe_rep, hz]
        exact (congrArg f.1 (coe_rep z)).symm) 0 (cov.liftHomotopy_zero H F hH _)) 1
  rw [potential_eq F hF, potential_eq (f := g)
    (G.comp ⟨fun r : ℝ => ((1 : unitInterval), r), by fun_prop⟩) fun r => (hG 1 r).trans (h₁ _)]
  exact (congrArg₂ (· - ·) (hfix y hy) (hfix x hx)).symm

/-- A combination glued from a relation on the ball `P` does not move between two points that are
no images of interior points of `P`. -/
theorem potential_glueLinear_eq_zero {Z P R : Manifold 1} (d : GluingSequence Z circle)
    (e : P.sum R ≃ₜ Z) (hP : P.IsBall) {x y : UnitAddCircle}
    (hx : ∀ p ∉ TopManifold.boundary 1 P, d.proj (e (Sum.inl p)) ≠ x)
    (hy : ∀ p ∉ TopManifold.boundary 1 P, d.proj (e (Sum.inl p)) ≠ y)
    {w : windS.LinearFields ℚ Z}
    (hw : w ∈ windS.restrictionMem ℚ (homotopic UnitAddCircle 0 ℚ).rel hP e) :
    Finsupp.linearCombination ℚ (fun f => potential f x y) (windS.glueLinear ℚ d w) = 0 := by
  refine (Submodule.span_le.2 ?_ : Submodule.span ℚ {z | ∃ a b, RelOn e a b ∧
      z = single a (1 : ℚ) - single b 1} ≤ LinearMap.ker
      (Finsupp.linearCombination ℚ (fun f => potential f x y) ∘ₗ windS.glueLinear ℚ d))
    (restrictionMem_le ℚ hP e hw)
  rintro _ ⟨a, b, hab, rfl⟩
  simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, map_sub,
    SystemOfFields.glueLinear, Finsupp.linearCombination_single, one_smul]
  rcases hab.glue e (sumEmpty circle) d (fun p => ⟨_, rfl⟩) with ⟨ha, hb⟩ | ⟨f, g, ha, hb, -⟩
  · rw [ha, hb]; simp
  simp only [ha, hb, Option.elim_some, Finsupp.linearCombination_single, one_smul, sub_eq_zero]
  have hf := (glueAlong_eq_some d a f).1 ha
  have hg := (glueAlong_eq_some d b g).1 hb
  obtain ⟨hR, ⟨H⟩⟩ := hab
  let G : C(unitInterval × Z, UnitAddCircle) :=
    ⟨fun w => Sum.elim (fun p => H (w.1, p)) (fun r => a.1 (e (Sum.inr r))) (e.symm w.2), by
      refine Continuous.comp (g := fun w : unitInterval × (P ⊕ R) =>
        Sum.elim (fun p => H (w.1, p)) (fun r => a.1 (e (Sum.inr r))) w.2)
        ?_ (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd))
      refine (Homeomorph.prodSumDistrib (X := unitInterval) (Y := P)
        (Z := R)).symm.isQuotientMap.continuous_iff.2 (continuous_sum_dom.2 ⟨?_, ?_⟩)
      · exact H.continuous
      · exact a.1.continuous.comp (e.continuous.comp (continuous_inr.comp continuous_snd))⟩
  have hGe : ∀ t (u : P.sum R), G (t, e u) =
      Sum.elim (fun p => H (t, p)) (fun r => a.1 (e (Sum.inr r))) u := fun t u =>
    congrArg (Sum.elim _ _) (e.symm_apply_apply u)
  have hconst : ∀ (t : unitInterval) (u : P.sum R),
      (∀ p, u = Sum.inl p → p ∈ TopManifold.boundary 1 P) → G (t, e u) = a.1 (e u) :=
    fun t u hu => by
      rw [hGe]
      rcases u with p | r
      · exact H.eq_fst t (hu p rfl)
      · rfl
  have hbd : ∀ (t : unitInterval), ∀ z ∈ TopManifold.boundary 1 Z, G (t, z) = a.1 z :=
    fun t z hz => by
      obtain ⟨u, rfl⟩ := e.surjective z
      refine hconst t u fun p hp => ?_
      subst hp
      exact (TopManifold.mem_boundary_iff_of_isOpenEmbedding
        (e.isOpenEmbedding.comp IsOpenEmbedding.inl) p).1 hz
  let π : C(unitInterval × Z, unitInterval × UnitAddCircle) :=
    ⟨Prod.map id d.proj, continuous_id.prodMap d.proj.continuous⟩
  have hπ : IsQuotientMap π := π.continuous.isClosedMap.isQuotientMap π.continuous
    (Function.surjective_id.prodMap d.proj_surjective)
  have hG : Function.FactorsThrough G π := by
    rintro ⟨t, u⟩ ⟨t', v⟩ huv
    obtain ⟨ht, huv⟩ := Prod.ext_iff.1 huv
    obtain rfl : t = t' := ht
    have huv : d.proj u = d.proj v := huv
    by_cases hu : u ∈ TopManifold.boundary 1 Z
    · by_cases hv : v ∈ TopManifold.boundary 1 Z
      · rw [hbd t u hu, hbd t v hv, ← hf, ← hf, huv]
      · rw [d.eq_of_proj_eq hv huv.symm]
    · rw [d.eq_of_proj_eq hu huv]
  let L := hπ.lift G hG
  have hL : ∀ t u, L (t, d.proj (e u)) =
      Sum.elim (fun p => H (t, p)) (fun r => a.1 (e (Sum.inr r))) u := fun t u =>
    (ContinuousMap.congr_fun (hπ.lift_comp G hG) (t, e u)).trans (hGe t u)
  have hend : ∀ z : UnitAddCircle, L (0, z) = f.1 z ∧ L (1, z) = g.1 z := fun z => by
    obtain ⟨v, rfl⟩ := d.proj_surjective z
    obtain ⟨u, rfl⟩ := e.surjective v
    rw [hL, hL, hf, hg]
    rcases u with p | r
    exacts [⟨H.apply_zero p, H.apply_one p⟩, ⟨rfl, hR r⟩]
  have hstill : ∀ z : UnitAddCircle,
      (∀ p ∉ TopManifold.boundary 1 P, d.proj (e (Sum.inl p)) ≠ z) →
      ∀ t, L (t, z) = f.1 z := fun z hz t => by
    obtain ⟨v, rfl⟩ := d.proj_surjective z
    obtain ⟨u, rfl⟩ := e.surjective v
    rw [hL, hf, ← hGe]
    exact hconst t u fun p hp => by_contra fun hn =>
      hz p hn (congrArg (fun v => d.proj (e v)) hp).symm
  exact potential_eq_of_homotopy L (fun z => (hend z).1) (fun z => (hend z).2) (hstill x hx)
    (hstill y hy)

/-- The image of one end of the ball of a blob. -/
def base (B : GluedBlob circle) : UnitAddCircle :=
  open Classical in
  if h : B.Nonempty then h.some ⟨EuclideanSpace.single 0 1, by simp⟩ else (0 : UnitAddCircle)

/-- It is the image of a boundary point, wherever the blob is seen. -/
theorem exists_base_eq {M₀ Z P R : Manifold 1} {h : GluingSequence M₀ circle}
    {B : GluedBlob circle} {d₁ : GluingSequence M₀ Z} {d₂ : GluingSequence Z circle}
    {e : P.sum R ≃ₜ Z} (hat : IsGluedBlobAt h B d₁ d₂ e) :
    ∃ q ∈ TopManifold.boundary 1 P, base B = d₂.proj (e (Sum.inl q)) := by
  obtain ⟨-, hP, rfl⟩ := hat
  obtain ⟨ψ⟩ := id hP
  have hne : (parametrisations (M := circle) fun p => d₂.proj (e (Sum.inl p))).Nonempty :=
    ⟨⟨_, (d₂.proj.continuous.comp (e.continuous.comp continuous_inl)).comp ψ.symm.continuous⟩,
      ψ.symm, rfl⟩
  obtain ⟨φ, hφ⟩ := hne.some_mem
  let u : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  refine ⟨φ u, (TopManifold.mem_boundary_iff_of_isOpenEmbedding φ.isOpenEmbedding u).2 ?_, ?_⟩
  · rw [TopManifold.boundary_closedBall]
    simp [u]
  · unfold base
    exact (dif_pos hne).trans (congrFun hφ u)

/-- A boundary image is no interior image of a component of an earlier stage. -/
theorem proj_ne_of_stage_le {Z P R Z' Q R' : Manifold 1} {d₂ : GluingSequence Z circle}
    {d₂' : GluingSequence Z' circle} {e : P.sum R ≃ₜ Z} {e' : Q.sum R' ≃ₜ Z'}
    (d : GluingSequence Z Z') (hd : ∀ z, d₂.proj z = d₂'.proj (d.proj z)) {q : Q}
    (hq : q ∈ TopManifold.boundary 1 Q) {p : P} (hp : p ∉ TopManifold.boundary 1 P) :
    d₂.proj (e (Sum.inl p)) ≠ d₂'.proj (e' (Sum.inl q)) := fun heq => by
  have hint : d.proj (e (Sum.inl p)) ∉ TopManifold.boundary 1 Z' :=
    d.proj_notMem_boundary fun h => hp ((TopManifold.mem_boundary_iff_of_isOpenEmbedding
      (e.isOpenEmbedding.comp IsOpenEmbedding.inl) p).1 h)
  exact hint (d₂'.eq_of_proj_eq hint ((hd _).symm.trans heq) ▸
    (TopManifold.mem_boundary_iff_of_isOpenEmbedding
      (e'.isOpenEmbedding.comp IsOpenEmbedding.inl) q).2 hq)

/-- A blob strictly inside another comes from the earlier stage. -/
theorem exists_forward {M₀ Z P R Z' Q R' : Manifold 1} {h : GluingSequence M₀ circle}
    {d₁ : GluingSequence M₀ Z} {d₂ : GluingSequence Z circle} {d₁' : GluingSequence M₀ Z'}
    {d₂' : GluingSequence Z' circle} {e : P.sum R ≃ₜ Z} {e' : Q.sum R' ≃ₜ Z'}
    (hs : h.IsStage d₁ d₂) (hs' : h.IsStage d₁' d₂') (hP : P.IsBall) (hQ : Q.IsBall)
    (hlt : (range fun p => d₂.proj (e (Sum.inl p))) ⊂ range fun q => d₂'.proj (e' (Sum.inl q))) :
    ∃ d : GluingSequence Z Z', ∀ z, d₂.proj z = d₂'.proj (d.proj z) := by
  rcases hs.comparable windS hs' with ⟨d, hd, -⟩ | ⟨d, hd, -⟩
  · exact ⟨d, hd⟩
  exfalso
  obtain ⟨p₀, hp₀⟩ := hP.exists_notMem_boundary
  have hint : e (Sum.inl p₀) ∉ TopManifold.boundary 1 Z := fun h => hp₀
    ((TopManifold.mem_boundary_iff_of_isOpenEmbedding
      (e.isOpenEmbedding.comp IsOpenEmbedding.inl) p₀).1 h)
  obtain ⟨q₀, hq₀⟩ := hlt.1 (mem_range_self p₀)
  have hq₀' : d.proj (e' (Sum.inl q₀)) = e (Sum.inl p₀) :=
    (d₂.eq_of_proj_eq hint (hq₀.symm.trans (hd _))).symm
  have hclopen : IsClopen (range fun p => e (Sum.inl p)) :=
    ⟨(isCompact_range (e.continuous.comp continuous_inl)).isClosed,
      (e.isOpenEmbedding.comp IsOpenEmbedding.inl).isOpen_range⟩
  have := hQ.preconnectedSpace
  have hall : (fun q => d.proj (e' (Sum.inl q))) ⁻¹' range (fun p => e (Sum.inl p)) = univ :=
    (hclopen.preimage (d.proj.continuous.comp (e'.continuous.comp continuous_inl))).eq_univ
      ⟨q₀, p₀, hq₀'.symm⟩
  refine hlt.2 ?_
  rintro _ ⟨q, rfl⟩
  obtain ⟨p, hp⟩ := hall.symm.subset (mem_univ q)
  exact ⟨p, (congrArg _ hp).trans (hd _).symm⟩

/-- The base of a blob is no interior image of its own ball. -/
theorem proj_ne_base {M₀ Z P R : Manifold 1} {h : GluingSequence M₀ circle}
    {B : GluedBlob circle} {d₁ : GluingSequence M₀ Z} {d₂ : GluingSequence Z circle}
    {e : P.sum R ≃ₜ Z} (hat : IsGluedBlobAt h B d₁ d₂ e) {p : P}
    (hp : p ∉ TopManifold.boundary 1 P) : d₂.proj (e (Sum.inl p)) ≠ base B := by
  obtain ⟨q, hq, hb⟩ := exists_base_eq hat
  rw [hb]
  intro heq
  have hint : e (Sum.inl p) ∉ TopManifold.boundary 1 Z := fun h => hp
    ((TopManifold.mem_boundary_iff_of_isOpenEmbedding
      (e.isOpenEmbedding.comp IsOpenEmbedding.inl) p).1 h)
  exact hp (Sum.inl_injective (e.injective (d₂.eq_of_proj_eq hint heq)) ▸ hq)

/-- The value of a field at a blob: how far it moves from the end of the ball to `0`. -/
def value (B : GluedBlob circle) (f : windS.Field circle) : ℝ :=
  potential f (base B) (0 : UnitAddCircle)

/-- On the labels of two blobs the two values agree. -/
theorem value_eq_of_mem {c : windS.Field circle.boundary} (C : Fin 2 → GluedBlob circle)
    {x : windS.LinearFields ℚ circle}
    (hx : x ∈ (homotopic UnitAddCircle 0 ℚ).gluedBlobLabels circle c C) :
    Finsupp.linearCombination ℚ (value (C 0)) x =
      Finsupp.linearCombination ℚ (value (C 1)) x := by
  rw [← sub_eq_zero]
  suffices h : Finsupp.linearCombination ℚ
      (fun f => potential f (base (C 0)) (base (C 1))) x = 0 by
    rw [← h]
    simp only [Finsupp.linearCombination_apply, ← Finsupp.sum_sub, ← smul_sub]
    simp [value, potential]
  refine (Submodule.span_le.2 ?_ : (homotopic UnitAddCircle 0 ℚ).gluedBlobLabels circle c C ≤
    LinearMap.ker _) hx
  rintro x ⟨-, -, M₀, h, y, hh, -, rfl, htwig⟩
  obtain ⟨i, hi⟩ : ∃ i, IsTwigBlob (fun j => blobSupport (C j)) i := by
    by_contra hn
    simp only [IsTwigBlob, not_exists, not_forall, not_not] at hn
    obtain ⟨j, hj⟩ := hn 0
    obtain ⟨l, hl⟩ := hn 1
    fin_cases j <;> fin_cases l
    exacts [hj.ne rfl, hj.ne rfl, (hj.trans hl).ne rfl, hl.ne rfl]
  -- a twig on whose interior neither base lies
  obtain ⟨i, Z, P, R, d₁, d₂, e, hP, hat, hmem, havoid⟩ : ∃ (i : Fin 2) (Z P R : Manifold 1)
      (d₁ : GluingSequence M₀ Z) (d₂ : GluingSequence Z circle) (e : P.sum R ≃ₜ Z)
      (hP : P.IsBall), IsGluedBlobAt h (C i) d₁ d₂ e ∧
        windS.glueLinear ℚ d₁ y ∈ windS.restrictionMem ℚ (homotopic UnitAddCircle 0 ℚ).rel hP e ∧
        ∀ j, ∀ p ∉ TopManifold.boundary 1 P, d₂.proj (e (Sum.inl p)) ≠ base (C j) := by
    have key : ∀ (i j : Fin 2) (Z P R : Manifold 1) (d₁ : GluingSequence M₀ Z)
        (d₂ : GluingSequence Z circle) (e : P.sum R ≃ₜ Z) (Z' Q R' : Manifold 1)
        (d₁' : GluingSequence M₀ Z') (d₂' : GluingSequence Z' circle) (e' : Q.sum R' ≃ₜ Z')
        (d : GluingSequence Z Z'), i ≠ j → IsGluedBlobAt h (C i) d₁ d₂ e →
        IsGluedBlobAt h (C j) d₁' d₂' e' → (∀ z, d₂.proj z = d₂'.proj (d.proj z)) →
        ∀ l, ∀ p ∉ TopManifold.boundary 1 P, d₂.proj (e (Sum.inl p)) ≠ base (C l) := by
      intro i j Z P R d₁ d₂ e Z' Q R' d₁' d₂' e' d hij hat hat' hd l p hp
      rcases eq_or_ne l i with rfl | hl
      · exact proj_ne_base hat hp
      obtain rfl : l = j := by omega
      obtain ⟨q, hq, hb⟩ := exists_base_eq hat'
      rw [hb]
      exact proj_ne_of_stage_le d hd hq hp
    obtain ⟨Z, P, R, d₁, d₂, e, hP, hat, hmem⟩ := htwig i hi
    obtain ⟨j, hij⟩ : ∃ j : Fin 2, i ≠ j := ⟨1 - i, by fin_cases i <;> decide⟩
    by_cases hj : IsTwigBlob (fun l => blobSupport (C l)) j
    · obtain ⟨Z', Q, R', d₁', d₂', e', hQ, hat', hmem'⟩ := htwig j hj
      rcases hat.1.comparable windS hat'.1 with ⟨d, hd, -⟩ | ⟨d, hd, -⟩
      · exact ⟨i, Z, P, R, d₁, d₂, e, hP, hat, hmem,
          key i j _ _ _ _ _ _ _ _ _ _ _ _ d hij hat hat' hd⟩
      · exact ⟨j, Z', Q, R', d₁', d₂', e', hQ, hat', hmem',
          key j i _ _ _ _ _ _ _ _ _ _ _ _ d hij.symm hat' hat hd⟩
    · obtain ⟨l, hl⟩ : ∃ l, blobSupport (C l) ⊂ blobSupport (C j) := by
        by_contra hn
        exact hj fun l hl => hn ⟨l, hl⟩
      obtain rfl : l = i := by
        have : l ≠ j := fun e => (e ▸ hl).ne rfl
        omega
      obtain ⟨Z', Q, R', d₁', d₂', e', hat'⟩ := hh j
      rw [hat.blobSupport_eq, hat'.blobSupport_eq] at hl
      obtain ⟨d, hd⟩ := exists_forward hat.1 hat'.1 hP hat'.2.1 hl
      exact ⟨l, Z, P, R, d₁, d₂, e, hP, hat, hmem,
        key l j _ _ _ _ _ _ _ _ _ _ _ _ d hij hat hat' hd⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, glueLinear_of_bind (windS.glueAlong_stage hat.1),
    LinearMap.comp_apply]
  exact potential_glueLinear_eq_zero d₂ e hP (havoid 0) (havoid 1) hmem

/-- The circle cut at `q`. -/
def cutBlob (q : UnitAddCircle) : GluedBlob circle :=
  parametrisations (P := interval) (M := circle) fun t : unitInterval =>
    q + ((t : ℝ) : UnitAddCircle)

/-- The cut at `q` as a decomposition. -/
def cutAt (q : UnitAddCircle) : GluingSequence interval circle :=
  .glue closeUp (.homeo (@Homeomorph.addLeft UnitAddCircle _ _ _ q))

theorem isGluedBlobAt_cutBlob (q : UnitAddCircle) :
    IsGluedBlobAt (cutAt q) (cutBlob q) (.homeo (Homeomorph.refl interval)) (cutAt q)
      (sumEmpty interval) :=
  ⟨.here _, isBall_interval, rfl⟩

theorem base_cutBlob (q : UnitAddCircle) : base (cutBlob q) = q := by
  obtain ⟨(t : unitInterval), ht, hb⟩ := exists_base_eq (isGluedBlobAt_cutBlob q)
  rcases TopManifold.boundary_unitInterval.subset ht with rfl | rfl
  all_goals
    refine hb.trans ?_
    first
      | exact (congrArg (q + ·) (show (((0 : ℝ)) : UnitAddCircle) = 0 by simp)).trans (add_zero q)
      | exact (congrArg (q + ·) (AddCircle.coe_period 1)).trans (add_zero q)

theorem blobSupport_cutBlob (q : UnitAddCircle) : blobSupport (cutBlob q) = univ := by
  rw [(isGluedBlobAt_cutBlob q).blobSupport_eq]
  exact range_eq_univ.2 (cutAt q).proj_surjective

/-- The constant field. -/
def still : windS.Field circle := ⟨⟨fun _ => 0, continuous_const⟩, le_rfl⟩

/-- The field that goes once round on the way to `1/2` and back. -/
def tent : windS.Field circle :=
  ⟨(⟨fun x => ((2 * ‖x‖ : ℝ) : UnitAddCircle),
    (AddCircle.continuous_mk' 1).comp (continuous_const.mul continuous_norm)⟩ :
      C(UnitAddCircle, UnitAddCircle)), le_rfl⟩

open Classical in
theorem cut_mem {q : UnitAddCircle} {m : ℤ} (hq : 2 * ‖q‖ = m) :
    single still (1 : ℚ) - single tent 1 ∈
      (homotopic UnitAddCircle 0 ℚ).gluedBlobLabels circle (windS.bd still) ![cutBlob q] := by
  have hm : ((m : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff 1).2 ⟨m, by simp⟩
  let cut : C(unitInterval, UnitAddCircle) :=
    ⟨fun t => q + ((t : ℝ) : UnitAddCircle), continuous_const.add
      ((AddCircle.continuous_mk' 1).comp continuous_subtype_val)⟩
  let a : windS.Field interval := ⟨still.1.comp cut, le_rfl⟩
  let a' : windS.Field interval := ⟨tent.1.comp cut, le_rfl⟩
  have hrel : LocalRelationsSanity.Rel a a' :=
    ⟨{ toFun := fun w : unitInterval × unitInterval =>
          (((w.1 : ℝ) * (2 * ‖cut w.2‖ - m) : ℝ) : UnitAddCircle)
       continuous_toFun := (AddCircle.continuous_mk' 1).comp
        ((continuous_subtype_val.comp continuous_fst).mul ((continuous_const.mul
          (continuous_norm.comp (cut.continuous.comp continuous_snd))).sub continuous_const))
       map_zero_left := fun t => by simp; rfl
       map_one_left := fun t => by
        show (((1 : ℝ) * (2 * ‖cut t‖ - m) : ℝ) : UnitAddCircle) = ((2 * ‖cut t‖ : ℝ) : UnitAddCircle)
        rw [one_mul, AddCircle.coe_sub, hm, sub_zero]
       prop' := fun s (t : unitInterval) ht => by
        show (((s : ℝ) * (2 * ‖cut t‖ - m) : ℝ) : UnitAddCircle) = 0
        rcases TopManifold.boundary_unitInterval.subset ht with rfl | rfl <;>
          simp [cut, AddCircle.coe_period, hq] }⟩
  have hbd : windS.bd tent = windS.bd still :=
    MapField.ext fun x => (isEmpty_boundary_circle.false x).elim
  have hz : windS.glueAlong (cutAt q) a = some still :=
    (glueAlong_eq_some (cutAt q) a _).2 fun _ => rfl
  have hn : windS.glueAlong (cutAt q) a' = some tent :=
    (glueAlong_eq_some (cutAt q) a' _).2 fun _ => rfl
  refine Submodule.subset_span ⟨sub_mem (Finsupp.single_mem_supported ℚ 1 rfl)
      (Finsupp.single_mem_supported ℚ 1 hbd), Function.injective_of_subsingleton _, interval,
    cutAt q, single a 1 - single a' 1,
    fun i => ⟨_, _, _, _, _, _, by fin_cases i; exact isGluedBlobAt_cutBlob q⟩,
    fun b hb => ?_, ?_, fun i _ => ⟨_, _, _, _, _, _, isBall_interval,
      by fin_cases i; exact isGluedBlobAt_cutBlob q, ?_⟩⟩
  · rcases Finset.mem_union.1 (Finsupp.support_sub hb) with hb | hb <;>
      obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hb)
    exacts [hz ▸ rfl, hn ▸ rfl]
  · simp [SystemOfFields.glueLinear, hz, hn]
  · rw [show windS.glueLinear ℚ (.homeo (Homeomorph.refl interval)) = LinearMap.id from
      Finsupp.lhom_ext fun a b => by
        simp [SystemOfFields.glueLinear, SystemOfFields.glueAlong_refl]]
    exact sub_mem_restrictionMem ℚ isBall_interval (sumEmpty interval) ⟨fun r => r.elim, hrel⟩

open Classical in
/-- A linear map on the chains of degree `1` from maps on the labels of the single blobs. -/
theorem exists_chainsOneLift {k : Type*} [CommRing k] {β : Type*} {L : Type*} [AddCommGroup L]
    [Module k L] {V : ∀ m, (Fin m → β) → Submodule k L}
    (hp : ∀ {m} (B : Fin m → β) (σ : Equiv.Perm (Fin m)), V m (B ∘ σ) = V m B)
    (hd : ∀ {m} (B : Fin (m + 1) → β) (i : Fin (m + 1)), V (m + 1) B ≤ V m (B ∘ i.succAbove))
    {A : Type*} [AddCommGroup A] [Module k A] (f : β → L →ₗ[k] A)
    (hf : ∀ (B : Fin 2 → β), ∀ x ∈ V 2 B, f (B 0) x = f (B 1) x) :
    ∃ φ : Chains V hp 1 →ₗ[k] A, φ ∘ₗ boundary V hp hd 1 = 0 ∧
      ∀ (B : Fin 1 → β), ∀ x ∈ V 1 B, φ (gen V hp B x) = f (B 0) x := by
  let _ : ∀ m, AddCommGroup (Diagrams V m) := fun m =>
    @DirectSum.instAddCommGroup (Fin m → β) (fun B => ↥(V m B)) fun B => (V m B).addCommGroup
  let φ : Chains V hp 1 →ₗ[k] A :=
    (orderRelations V hp 1).liftQ
      (DirectSum.toModule k _ _ fun B : Fin 1 → β => f (B 0) ∘ₗ (V 1 B).subtype)
      (Submodule.span_le.2 (by
        rintro _ ⟨⟨B, σ, z⟩, rfl⟩
        obtain rfl : σ = 1 := Subsingleton.elim _ _
        simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_one, Units.val_one, one_zsmul,
          sub_eq_zero]
        rfl))
  have hφ : ∀ (B : Fin 1 → β), ∀ x ∈ V 1 B, φ (gen V hp B x) = f (B 0) x := fun B x hx => by
    rw [gen_eq V hp B ⟨x, hx⟩]
    exact DirectSum.toModule_lof (M := fun B => ↥(V 1 B))
      (φ := fun B => f (B 0) ∘ₗ (V 1 B).subtype) k B ⟨x, hx⟩
  refine ⟨φ, Submodule.linearMap_qext _
    (DirectSum.linearMap_ext k fun B => LinearMap.ext fun z => ?_), hφ⟩
  show φ (boundary V hp hd 1 (Submodule.Quotient.mk (SignedComplex.single V B z))) = 0
  rw [← gen_eq, boundary_gen V hp hd z.2, Fin.sum_univ_two, map_add, map_smul, map_smul,
    hφ _ _ (hd B 0 z.2), hφ _ _ (hd B 1 z.2)]
  simp [hf B _ z.2]

/-- **Each cut is its own summand.**  On the circle the same field in the whole-circle blob cut at
`0` and in that cut at `1/2` differ by a cycle of degree `1` that does not bound.  As a subset the
two blobs are one, so with one summand for each subset this cycle would be zero. -/
theorem exists_cycle_of_two_cuts_not_boundary :
    ∃ (S : SystemOfFields 1) (U : S.LocalRelations ℚ) (c : S.Field circle.boundary)
      (B B' : GluedBlob circle) (x : S.LinearFields ℚ circle),
      blobSupport B = univ ∧ blobSupport B' = univ ∧
      x ∈ U.gluedBlobLabels circle c ![B] ∧ x ∈ U.gluedBlobLabels circle c ![B'] ∧
      (U.gluedBlobComplex circle c).d 1 0
          (gen (G U circle c) (hperm U circle c) ![B] x -
            gen (G U circle c) (hperm U circle c) ![B'] x) = 0 ∧
      ∀ r, (U.gluedBlobComplex circle c).d 2 1 r ≠
        gen (G U circle c) (hperm U circle c) ![B] x -
          gen (G U circle c) (hperm U circle c) ![B'] x := by
  let U := homotopic UnitAddCircle 0 ℚ
  let c := windS.bd still
  let x := single still (1 : ℚ) - single tent 1
  let h : UnitAddCircle := ((1 / 2 : ℝ) : UnitAddCircle)
  have hhalf : ‖h‖ = 1 / 2 := by
    show ‖(((1 : ℝ) / 2 : ℝ) : AddCircle (1 : ℝ))‖ = _
    rw [AddCircle.norm_half_period_eq]
    simp
  have hB : x ∈ U.gluedBlobLabels circle c ![cutBlob 0] := cut_mem (m := 0) (by simp)
  have hB' : x ∈ U.gluedBlobLabels circle c ![cutBlob h] :=
    cut_mem (m := 1) (by rw [hhalf]; norm_num)
  refine ⟨windS, U, c, cutBlob 0, cutBlob h, x, blobSupport_cutBlob 0, blobSupport_cutBlob h,
    hB, hB', ?_, fun r hr => ?_⟩
  · exact (map_sub _ _ _).trans (sub_eq_zero.2
      ((d_one U circle c hB).trans (d_one U circle c hB').symm))
  obtain ⟨φ, hφd, hφ⟩ := exists_chainsOneLift (hperm U circle c) (hdel U circle c)
    (fun B => Finsupp.linearCombination ℚ (value B)) fun C _ hz => value_eq_of_mem C hz
  have := LinearMap.congr_fun hφd r
  replace hr : boundary (G U circle c) (hperm U circle c) (hdel U circle c) 1 r =
      gen (G U circle c) (hperm U circle c) ![cutBlob 0] x -
        gen (G U circle c) (hperm U circle c) ![cutBlob h] x := by
    rw [gluedBlobComplex_d] at hr
    exact hr
  replace this := (congrArg φ hr).symm.trans this
  rw [map_sub, hφ _ _ hB, hφ _ _ hB'] at this
  have hp : ∀ q, potential still q (0 : UnitAddCircle) = 0 ∧
      potential tent q (0 : UnitAddCircle) = -(2 * ‖q‖) := fun q => by
    rw [potential_eq (f := still) (ContinuousMap.const ℝ 0) (fun r => rfl),
      potential_eq (f := tent) ⟨fun r => 2 * ‖(r : UnitAddCircle)‖, continuous_const.mul
        (continuous_norm.comp (AddCircle.continuous_mk' 1))⟩ (fun r => rfl)]
    simp [coe_rep]
  simp [x, value, base_cutBlob, (hp _).1, (hp _).2, hhalf] at this
  exact absurd (show (-1 : ℝ) = 0 from this) (by norm_num)

end Cuts

end BlobComplex.GluedSanity

end
