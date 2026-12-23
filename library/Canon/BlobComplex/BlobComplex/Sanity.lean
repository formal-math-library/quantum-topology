import Canon.BlobComplex.BlobComplex
import Canon.BlobComplex.Glued
import Canon.BlobComplex.Configuration.Sanity
import Canon.BlobComplex.SkeinModule.Sanity
import Canon.Lemmas.ComplementaryLemmas.BlobComplex.PairLabels
import Canon.Lemmas.BlobComplex.SkeinRelations
import Canon.Lemmas.ChainFactorization.Blob.Exactness
import Canon.Models.QuantisationTheory.BlobSelfGlued.Circle

/-!
# Tests for the blob complex

* The diagrams are exactly the diagrams with blobs that may be glued to themselves whose blobs
  happen to be embedded.
* Degree `0` is the module of combinations of fields with the boundary value; the quotient map
  to the skein module is the projection on it, is onto, and its kernel is exactly the boundaries.
* The boundary of a one-blob diagram is its field, that of a two-blob diagram forgets one blob at
  a time with opposite signs; exchanging two blobs changes the sign.
* The fields of the diagrams with two disjoint blobs `P` and `Q` of `P ⊔ Q ⊔ R` are the sums of
  products of one relation on `P`, one relation on `Q` and a field on `R`, as on the source's p.21.
* For maps into the line, the difference of two homotopic maps of an interval is a diagram on
  the whole interval with non-zero boundary, and a single map is no diagram.
* With nested blobs the inner one imposes the relation; a bump inside the inner blob gives such a
  diagram with non-zero boundary.
* A relation outside a blob is no diagram on that blob.
* If every combination on a ball is a relation, every field on the circle is a boundary.
* On the circle a blob glued to itself adds no relation, so leaving such blobs out of the complex
  does not change degree `0` modulo boundaries.
* On two intervals the product of two such differences is a diagram with two disjoint blobs, and
  its boundary is not zero.
-/

noncomputable section

open Finsupp (single)
open Set Topology CategoryTheory

universe w

namespace BlobComplex.BlobComplexSanity

open SystemOfFields.LocalRelations SignedComplex ConfigurationSanity

section General

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [Field K] (U : S.LocalRelations K)
  (M : Manifold (n + 1)) (c : S.Field M.boundary)

/-- The labels of tuples of blobs. -/
abbrev V (m : ℕ) (B : Fin m → Set M) : Submodule K (S.LinearFields K M) := U.blobLabels M c B

theorem hperm {m : ℕ} (B : Fin m → Set M) (σ : Equiv.Perm (Fin m)) :
    V U M c m (B ∘ σ) = V U M c m B :=
  U.blobLabels_comp_perm M c B σ

theorem hdel {m : ℕ} (B : Fin (m + 1) → Set M) (i : Fin (m + 1)) :
    V U M c (m + 1) B ≤ V U M c m (B ∘ i.succAbove) :=
  U.blobLabels_le M c B i

/-- The diagram with blobs `B` and field `x`. -/
abbrev diagram {m : ℕ} (B : Fin m → Set M) (x : S.LinearFields K M) :
    (U.blobComplex M c).X m :=
  gen (V U M c) (hperm U M c) B x

local instance (m : ℕ) : AddCommGroup (Diagrams (V U M c) m) :=
  @DirectSum.instAddCommGroup (Fin m → Set M) (fun B => ↥(V U M c m B)) fun B =>
    (V U M c m B).addCommGroup

/-- The differential. -/
theorem blobComplex_d (m : ℕ) :
    (U.blobComplex M c).d (m + 1) m =
      ModuleCat.ofHom (boundary (V U M c) (hperm U M c) (hdel U M c) m) :=
  (ChainComplex.of_d (fun m => ModuleCat.of K (Chains (V U M c) (hperm U M c) m))
    (fun m => ModuleCat.ofHom (boundary (V U M c) (hperm U M c) (hdel U M c) m)) m :)

/-- A glued blob that consists of the embedded parametrisations of `B` is the embedded ball
`B`. -/
theorem isBlobAt_of_isGluedBlobAt {M₀ Z P R : Manifold (n + 1)} {h : GluingSequence M₀ M}
    {B : Set M} {d₁ : GluingSequence M₀ Z} {d₂ : GluingSequence Z M} {e : P.sum R ≃ₜ Z}
    (hat : IsGluedBlobAt h (embeddedBlob B) d₁ d₂ e) : IsBlobAt h B d₁ d₂ e := by
  obtain ⟨hs, hP, hB⟩ := hat
  obtain ⟨ψ⟩ := id hP
  have hf : Continuous fun p => d₂.proj (e (Sum.inl p)) :=
    d₂.proj.continuous.comp (e.continuous.comp continuous_inl)
  obtain ⟨hi, hr⟩ : (⟨_, hf.comp ψ.symm.continuous⟩ :
      C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, M)) ∈ embeddedBlob B :=
    hB ▸ ⟨ψ.symm, rfl⟩
  exact ⟨hs, hP, fun a b hab => ψ.injective (hi (by simpa using hab)),
    (ψ.symm.surjective.range_comp _).symm.trans hr⟩

/-- The diagrams on embedded blobs are exactly those diagrams, with blobs that may be glued to
themselves, whose blobs are embedded: the two kinds of blob give the same fields. -/
theorem blobLabels_eq_gluedBlobLabels {m : ℕ} (B : Fin m → Set M) :
    U.blobLabels M c B = U.gluedBlobLabels M c (embeddedBlob ∘ B) := by
  refine le_antisymm (Submodule.span_mono fun x hx => ?_) (Submodule.span_mono fun x hx => ?_) <;>
    obtain ⟨hc, hB, M₀, h, y, hh, hy, hxy, htwig⟩ := hx
  · have hs : ∀ j, blobSupport (embeddedBlob (B j)) = B j := fun j => by
      obtain ⟨Z, P, R, d₁, d₂, e, hat⟩ := hh j
      exact blobSupport_embeddedBlob hat
    refine ⟨hc, fun i j hij => hB ((hs i).symm.trans ((congrArg blobSupport hij).trans (hs j))),
      M₀, h, y, fun i => ?_, hy, hxy, fun i hi => ?_⟩
    · obtain ⟨Z, P, R, d₁, d₂, e, hat⟩ := hh i
      exact ⟨Z, P, R, d₁, d₂, e, isGluedBlobAt_embeddedBlob hat⟩
    · obtain ⟨Z, P, R, d₁, d₂, e, hP, hat, hmem⟩ := htwig i fun j hj => hi j <| by
        simpa [Function.comp_apply, hs] using hj
      exact ⟨Z, P, R, d₁, d₂, e, hP, isGluedBlobAt_embeddedBlob hat, hmem⟩
  · have hat' : ∀ j, ∃ (Z P R : Manifold (n + 1)) (d₁ : GluingSequence M₀ Z)
        (d₂ : GluingSequence Z M) (e : P.sum R ≃ₜ Z), IsBlobAt h (B j) d₁ d₂ e := fun j => by
      obtain ⟨Z, P, R, d₁, d₂, e, hat⟩ := hh j
      exact ⟨Z, P, R, d₁, d₂, e, isBlobAt_of_isGluedBlobAt M hat⟩
    have hs : ∀ j, blobSupport (embeddedBlob (B j)) = B j := fun j => by
      obtain ⟨Z, P, R, d₁, d₂, e, hat⟩ := hat' j
      exact blobSupport_embeddedBlob hat
    refine ⟨hc, fun i j hij => hB (congrArg embeddedBlob hij), M₀, h, y, hat', hy, hxy,
      fun i hi => ?_⟩
    obtain ⟨Z, P, R, d₁, d₂, e, hP, hat, hmem⟩ := htwig i fun j hj => hi j <| by
      simpa [Function.comp_apply, hs] using hj
    exact ⟨Z, P, R, d₁, d₂, e, hP, isBlobAt_of_isGluedBlobAt M hat, hmem⟩

/-- Without blobs every combination with the boundary value is a diagram. -/
theorem blobLabels_empty (B : Fin 0 → Set M) : U.blobLabels M c B = S.withBoundary K M c := by
  refine le_antisymm (U.blobLabels_le_withBoundary M c B) fun x hx => Submodule.subset_span
    ⟨hx, Function.injective_of_subsingleton _, M, .homeo (Homeomorph.refl M), x,
      fun i => i.elim0, fun _ _ => rfl, ?_, fun i => i.elim0⟩
  have h : S.glueLinear K (.homeo (Homeomorph.refl M)) = LinearMap.id := by
    refine Finsupp.lhom_ext fun a b => ?_
    simp [SystemOfFields.glueLinear, SystemOfFields.glueAlong_refl]
  rw [h]
  rfl

/-- The quotient map sends a diagram without blobs to the class of its field. -/
theorem toSkeinModule_diagram (x : ↥(S.withBoundary K M c)) :
    U.toSkeinModule M c (diagram U M c ![] x.1) = U.skeinMk M c x := by
  have hx : x.1 ∈ U.blobLabels M c ![] := (blobLabels_empty U M c ![]).symm ▸ x.2
  exact chainsZeroLift_gen (V U M c) (hperm U M c) _ hx

/-- Degree `0` is the module of combinations of fields with the boundary value. -/
theorem exists_equiv_degree_zero :
    ∃ e : (U.blobComplex M c).X 0 ≃ₗ[K] ↥(S.withBoundary K M c),
      ∀ x : ↥(S.withBoundary K M c), e (diagram U M c ![] x.1) = x := by
  let φ : Chains (V U M c) (hperm U M c) 0 →ₗ[K] ↥(S.withBoundary K M c) :=
    chainsZeroLift (V U M c) (hperm U M c)
      fun B => Submodule.inclusion (U.blobLabels_le_withBoundary M c B)
  have key : ∀ x : ↥(S.withBoundary K M c), φ (gen (V U M c) (hperm U M c) ![] x.1) = x := fun x =>
    chainsZeroLift_gen (V U M c) (hperm U M c) _ ((blobLabels_empty U M c ![]).ge x.2)
  refine ⟨LinearEquiv.ofBijective φ ⟨fun a b hab => ?_, fun x => ⟨_, key x⟩⟩, key⟩
  have hgen : ∀ a, ∃ y : ↥(S.withBoundary K M c),
      a = gen (V U M c) (hperm U M c) ![] y.1 := fun a => by
    obtain ⟨d, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    refine ⟨⟨(d ![]).1, U.blobLabels_le_withBoundary M c _ (d ![]).2⟩, ?_⟩
    rw [show gen (V U M c) (hperm U M c) ![] (d ![]).1 = _ from
      gen_eq (V U M c) (hperm U M c) ![] (d ![])]
    congr 1
    ext B
    obtain rfl : B = ![] := Subsingleton.elim _ _
    simp [SignedComplex.single, DirectSum.lof_eq_of]
  obtain ⟨y, rfl⟩ := hgen a
  obtain ⟨z, rfl⟩ := hgen b
  rw [key, key] at hab
  rw [hab]

/-- The boundary of a one-blob diagram is its field. -/
theorem d_one {B : Set M} {x : S.LinearFields K M} (hx : x ∈ U.blobLabels M c ![B]) :
    (U.blobComplex M c).d 1 0 (diagram U M c ![B] x) = diagram U M c ![] x := by
  rw [blobComplex_d]
  show boundary (V U M c) (hperm U M c) (hdel U M c) 0 (gen (V U M c) (hperm U M c) ![B] x) = _
  rw [boundary_gen (V U M c) (hperm U M c) (hdel U M c) hx, Fin.sum_univ_one,
    show (![B] ∘ Fin.succAbove 0 : Fin 0 → Set M) = ![] from Subsingleton.elim _ _]
  simp

/-- The quotient map is onto. -/
theorem toSkeinModule_surjective : Function.Surjective (U.toSkeinModule M c) := fun q => by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  exact ⟨_, toSkeinModule_diagram U M c x⟩

/-- The quotient map kills the boundaries of the diagrams with one blob. -/
theorem toSkeinModule_d_one {B : Set M} {x : S.LinearFields K M}
    (hx : x ∈ U.blobLabels M c ![B]) :
    U.toSkeinModule M c ((U.blobComplex M c).d 1 0 (diagram U M c ![B] x)) = 0 := by
  rw [d_one U M c hx]
  exact (toSkeinModule_diagram U M c ⟨x, U.blobLabels_le_withBoundary M c _ hx⟩).trans
    ((Submodule.Quotient.mk_eq_zero _).2 (U.blobLabels_one_le M c _ hx))

/-- Exactness at degree `0`: the kernel of the quotient map is the image of the differential from
degree `1`. -/
theorem toSkeinModule_eq_zero_iff_exists (z : (U.blobComplex M c).X 0) :
    U.toSkeinModule M c z = 0 ↔ ∃ w, (U.blobComplex M c).d 1 0 w = z :=
  U.toSkeinModule_eq_zero_iff M c z

/-- Degree `0` modulo the boundaries from degree `1` is the skein module. -/
theorem exists_quotient_boundaries_equiv :
    ∃ e : ((U.blobComplex M c).X 0 ⧸ LinearMap.range ((U.blobComplex M c).d 1 0).hom) ≃ₗ[K]
        U.SkeinModule M c,
      ∀ z, e (Submodule.Quotient.mk z) = U.toSkeinModule M c z :=
  ⟨(Submodule.quotEquivOfEq _ _ (Submodule.ext fun z =>
      (U.toSkeinModule_eq_zero_iff M c z).symm)).trans
    (LinearMap.quotKerEquivOfSurjective (U.toSkeinModule M c).hom
      ((ModuleCat.epi_iff_surjective _).1 (U.epi_toSkeinModule M c))), fun _ => rfl⟩

/-- The boundary of a two-blob diagram. -/
theorem d_two {B B' : Set M} {x : S.LinearFields K M} (hx : x ∈ U.blobLabels M c ![B, B']) :
    (U.blobComplex M c).d 2 1 (diagram U M c ![B, B'] x) =
      diagram U M c ![B'] x - diagram U M c ![B] x := by
  rw [blobComplex_d]
  show boundary (V U M c) (hperm U M c) (hdel U M c) 1
    (gen (V U M c) (hperm U M c) ![B, B'] x) = _
  rw [boundary_gen (V U M c) (hperm U M c) (hdel U M c) hx, Fin.sum_univ_two,
    show (![B, B'] ∘ Fin.succAbove 0 : Fin 1 → Set M) = ![B'] from
      funext fun i => by fin_cases i; rfl,
    show (![B, B'] ∘ Fin.succAbove 1 : Fin 1 → Set M) = ![B] from
      funext fun i => by fin_cases i; rfl]
  simp [sub_eq_add_neg]
  rfl

/-- Exchanging two blobs changes the sign. -/
theorem diagram_swap (B B' : Set M) (x : S.LinearFields K M) :
    diagram U M c ![B', B] x = -diagram U M c ![B, B'] x := by
  have h := gen_comp_perm (V U M c) (hperm U M c) ![B, B'] (Equiv.swap 0 1) x
  rw [show (![B, B'] ∘ Equiv.swap 0 1 : Fin 2 → Set M) = ![B', B] from
    funext fun i => by fin_cases i <;> rfl, Equiv.Perm.sign_swap (by decide)] at h
  simp at h
  exact h

open Classical in
/-- The field on a given blob of a chain of one-blob diagrams. -/
theorem exists_label_one (B₀ : Fin 1 → Set M) :
    ∃ φ : Chains (V U M c) (hperm U M c) 1 →ₗ[K] S.LinearFields K M,
      ∀ (B : Fin 1 → Set M) (x : S.LinearFields K M), x ∈ V U M c 1 B →
        φ (gen (V U M c) (hperm U M c) B x) = if B = B₀ then x else 0 := by
  refine ⟨(orderRelations (V U M c) (hperm U M c) 1).liftQ
      (DirectSum.toModule K _ _ fun B => if B = B₀ then Submodule.subtype _ else 0)
      (Submodule.span_le.2 ?_), fun B x hx => ?_⟩
  · rintro _ ⟨⟨B, σ, z⟩, rfl⟩
    obtain rfl : σ = 1 := Subsingleton.elim _ _
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_one, Units.val_one, one_zsmul,
      sub_eq_zero]
    rfl
  · rw [show gen (V U M c) (hperm U M c) B x = _ from gen_eq (V U M c) (hperm U M c) B ⟨x, hx⟩]
    refine (DirectSum.toModule_lof (M := fun B => ↥(V U M c 1 B)) (φ := fun B =>
      if B = B₀ then Submodule.subtype _ else 0) K B ⟨x, hx⟩).trans ?_
    split_ifs <;> rfl

/-- A two-blob diagram with non-zero field has non-zero boundary. -/
theorem d_two_ne_zero {B B' : Set M} {x : S.LinearFields K M} (hne : B ≠ B')
    (hx : x ∈ U.blobLabels M c ![B, B']) (hx₀ : x ≠ 0) :
    (U.blobComplex M c).d 2 1 (diagram U M c ![B, B'] x) ≠ 0 := fun h => by
  rw [d_two U M c hx] at h
  obtain ⟨φ, hφ⟩ := exists_label_one U M c ![B']
  have hr : x ∈ V U M c 1 ![B'] := by
    have := U.blobLabels_le M c _ 0 hx
    rwa [show (![B, B'] ∘ Fin.succAbove 0) = ![B'] from funext fun i => by fin_cases i; rfl] at this
  have hl : x ∈ V U M c 1 ![B] := by
    have := U.blobLabels_le M c _ 1 hx
    rwa [show (![B, B'] ∘ Fin.succAbove 1) = ![B] from funext fun i => by fin_cases i; rfl] at this
  refine hx₀ ?_
  calc x = φ (gen (V U M c) (hperm U M c) ![B'] x) - φ (gen (V U M c) (hperm U M c) ![B] x) := by
        refine Eq.symm ((congrArg₂ (· - ·) ((hφ _ _ hr).trans (if_pos rfl))
          ((hφ _ _ hl).trans (if_neg fun e => hne (congrFun e 0)))).trans (sub_zero _))
    _ = 0 := (map_sub φ _ _).symm.trans ((congrArg φ h).trans (map_zero φ))

/-- Twigs carry local relations: without relations there are no diagrams with one blob. -/
theorem blobLabels_eq_bot_of_rel (hU : ∀ B hB b, U.rel B hB b = ⊥) (B : Fin 1 → Set M) :
    U.blobLabels M c B = ⊥ :=
  eq_bot_iff.2 ((U.blobLabels_one_le M c B).trans (Submodule.span_le.2
    fun _ ⟨_, P, R, hP, h, _, b, u, r, hu, hy⟩ => by
      rw [hU] at hu
      simp only [Submodule.mem_bot] at hu
      simp [hy, hu]))

/-- Without relations the complex has nothing in degree `1`. -/
theorem subsingleton_degree_one_of_rel (hU : ∀ B hB b, U.rel B hB b = ⊥) :
    Subsingleton ((U.blobComplex M c).X 1) := by
  have h0 : (LinearMap.id : Chains (V U M c) (hperm U M c) 1 →ₗ[K] _) = 0 :=
    Submodule.linearMap_qext _ (DirectSum.linearMap_ext K fun B => LinearMap.ext fun x => by
      obtain rfl : x = 0 := Subtype.ext ((Submodule.mem_bot K).1
        ((blobLabels_eq_bot_of_rel U M c hU B).le x.2))
      simp)
  exact subsingleton_of_forall_eq (0 : Chains (V U M c) (hperm U M c) 1)
    fun q => LinearMap.congr_fun h0 q

/-- The quotient map on the generators of degree `0`. -/
theorem toSkeinModule_gen (x : ↥(S.withBoundary K M c)) :
    U.toSkeinModule M c (gen (fun _ B => U.blobLabels M c B)
      (fun B σ => U.blobLabels_comp_perm M c B σ) ![] x.1) = U.skeinMk M c x :=
  toSkeinModule_diagram U M c x

/-- Only configurations carry diagrams. -/
theorem blobLabels_eq_bot {m : ℕ} {B : Fin m → Set M} (hB : ¬IsBlobConfiguration B) :
    U.blobLabels M c B = ⊥ :=
  eq_bot_iff.2 (Submodule.span_le.2 fun _ ⟨_, hi, M₀, h, _, hh, _⟩ => absurd ⟨hi, M₀, h, hh⟩ hB)

/-- Two disjoint blobs, as on the source's p.21: the fields of the diagrams on the blobs `P` and `Q`
of `P ⊔ Q ⊔ R` are the sums of products of a local relation on `P`, a local relation on `Q` and a
field on `R` that have the boundary value `c`. -/
theorem blobLabels_disjoint_pair {P Q : Manifold (n + 1)} (hP : P.IsBall) (hQ : Q.IsBall)
    (R : Manifold (n + 1)) (c : S.Field (P.sum (Q.sum R)).boundary) :
    U.blobLabels (P.sum (Q.sum R)) c ![range Sum.inl, range fun q => Sum.inr (Sum.inl q)] =
      Submodule.span K {x | x ∈ S.withBoundary K (P.sum (Q.sum R)) c ∧
        ∃ (b : S.Field P.boundary) (b' : S.Field Q.boundary) (r : S.Field R),
          ∃ u ∈ U.rel P hP b, ∃ v ∈ U.rel Q hQ b',
            x = SystemOfFields.pairFields P (Q.sum R) u (S.withField K r v)} :=
  ComplementaryLemmas.PairLabels.blobLabels_pair_eq_span U hP hQ R c

end General

/-! ### Maps to the line -/

section Line

open LocalRelationsSanity FieldsSanity MapModel ConfigurationSanity ManifoldSanity SkeinModuleSanity

/-- The zero map on the interval ball. -/
def zeroMap : (LocalRelationsSanity.S ℝ 0).Field (ball 0) := ⟨⟨fun _ => 0, continuous_const⟩, le_rfl⟩

/-- A bump vanishing at the ends. -/
def bump : (LocalRelationsSanity.S ℝ 0).Field (ball 0) :=
  ⟨⟨fun x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 =>
    1 - ‖(x : EuclideanSpace ℝ (Fin 1))‖, by fun_prop⟩, le_rfl⟩

theorem rel_zeroMap_bump : Rel zeroMap bump :=
  ⟨{ toFun := fun w : unitInterval × Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 =>
       (w.1 : ℝ) * (1 - ‖(w.2 : EuclideanSpace ℝ (Fin 1))‖)
     continuous_toFun := by fun_prop
     map_zero_left := fun x => by simp [zeroMap]
     map_one_left := fun x => by simp [bump]; rfl
     prop' := fun t (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) hx => by
       have h : ‖(x : EuclideanSpace ℝ (Fin 1))‖ = 1 := (boundary_ball 0 x).1 ⟨⟨x, hx⟩, rfl⟩
       show (t : ℝ) * (1 - ‖(x : EuclideanSpace ℝ (Fin 1))‖) = 0
       simp [h] }⟩

theorem zeroMap_ne_bump : zeroMap ≠ bump := fun h => by
  have := congrArg (fun f : (LocalRelationsSanity.S ℝ 0).Field (ball 0) =>
    f.1 (⟨0, by simp⟩ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)) h
  change (0 : ℝ) = 1 - ‖(0 : EuclideanSpace ℝ (Fin 1))‖ at this
  simp at this

/-- The relations of homotopic maps to the line. -/
abbrev U₀ : (LocalRelationsSanity.S ℝ 0).LocalRelations ℚ := homotopic ℝ 0 ℚ

/-- The boundary value of the zero map. -/
abbrev c₀ : (LocalRelationsSanity.S ℝ 0).Field (ball 0).boundary :=
  (LocalRelationsSanity.S ℝ 0).bd zeroMap

/-- The difference of the two maps is a diagram on the whole interval. -/
theorem difference_mem :
    single zeroMap 1 - single bump 1 ∈ U₀.blobLabels (ball 0) c₀ ![(univ : Set (ball 0))] := by
  have hM : (ball 0).IsBall := (isBall_ball_and_not_circle 0).1
  obtain ⟨⟨hinj, -⟩, -⟩ := isBlobConfiguration_univ hM
  have hbump : (LocalRelationsSanity.S ℝ 0).bd bump = c₀ := rel_zeroMap_bump.bd_eq.symm
  have hid : (LocalRelationsSanity.S ℝ 0).glueLinear ℚ (.homeo (Homeomorph.refl (ball 0))) =
      LinearMap.id := Finsupp.lhom_ext fun a b => by
    simp [SystemOfFields.glueLinear, SystemOfFields.glueAlong_refl]
  refine Submodule.subset_span ⟨sub_mem (Finsupp.single_mem_supported ℚ 1 rfl)
      (Finsupp.single_mem_supported ℚ 1 hbump), hinj, ball 0, .homeo (Homeomorph.refl _),
    single zeroMap 1 - single bump 1, ?_, fun _ _ => rfl, ?_, fun i _ => ?_⟩
  · intro i
    refine ⟨ball 0, ball 0, empty 1, _, _, sumEmpty (ball 0), .here _, hM, fun _ _ h => h, ?_⟩
    fin_cases i
    exact range_eq_univ.2 fun x => ⟨x, rfl⟩
  · rw [hid]; rfl
  · refine ⟨ball 0, ball 0, empty 1, .homeo (Homeomorph.refl _), .homeo (Homeomorph.refl _),
      sumEmpty (ball 0), hM, ⟨.here _, hM, fun _ _ h => h, ?_⟩, ?_⟩
    · fin_cases i
      exact range_eq_univ.2 fun x => ⟨x, rfl⟩
    · rw [hid]
      exact sub_mem_restrictionMem ℚ hM (sumEmpty (ball 0))
        ⟨fun r => r.elim, rel_zeroMap_bump⟩

/-- Its boundary is not zero. -/
theorem d_difference_ne_zero :
    (U₀.blobComplex (ball 0) c₀).d 1 0
      (diagram U₀ (ball 0) c₀ ![univ] (single zeroMap 1 - single bump 1)) ≠ 0 := fun h => by
  rw [d_one U₀ (ball 0) c₀ difference_mem] at h
  obtain ⟨e, he⟩ := exists_equiv_degree_zero U₀ (ball 0) c₀
  let x : ↥((LocalRelationsSanity.S ℝ 0).withBoundary ℚ (ball 0) c₀) :=
    ⟨_, U₀.blobLabels_le_withBoundary _ _ _ difference_mem⟩
  have hx : x = 0 := (he x).symm.trans ((congrArg e h).trans (map_zero e))
  have := congrArg (fun y : ↥((LocalRelationsSanity.S ℝ 0).withBoundary ℚ (ball 0) c₀) =>
    y.1 zeroMap) hx
  simp [x, zeroMap_ne_bump] at this

/-- The two maps become equal in the skein module. -/
theorem skeinMk_zeroMap_eq_bump :
    U₀.skeinMk (ball 0) c₀ ⟨single zeroMap 1, Finsupp.single_mem_supported ℚ 1 rfl⟩ =
      U₀.skeinMk (ball 0) c₀ ⟨single bump 1, Finsupp.single_mem_supported ℚ 1
        rel_zeroMap_bump.bd_eq.symm⟩ :=
  skeinMk_eq_of_rel c₀ (isBall_ball_and_not_circle 0).1 rfl rel_zeroMap_bump

/-- A single map is no one-blob diagram: its coefficient sum is not zero. -/
theorem single_notMem_blobLabels :
    single zeroMap 1 ∉ U₀.blobLabels (ball 0) c₀ ![(univ : Set (ball 0))] := fun h => by
  have hM : (ball 0).IsBall := (isBall_ball_and_not_circle 0).1
  let ε {X : Manifold 1} := Finsupp.linearCombination ℚ
    fun _ : (LocalRelationsSanity.S ℝ 0).Field X => (1 : ℚ)
  have hle : U₀.blobLabels (ball 0) c₀ ![(univ : Set (ball 0))] ≤ LinearMap.ker (ε (X := ball 0)) := by
    refine Submodule.span_le.2 ?_
    rintro x ⟨-, -, M₀, h, y, hh, hy, rfl, ht⟩
    obtain ⟨Z, P, R, d₁, d₂, e, hP, hat, hmem⟩ := ht 0 (isBlobConfiguration_univ hM).2
    have hεZ : ε (X := Z) ((LocalRelationsSanity.S ℝ 0).glueLinear ℚ d₁ y) = 0 :=
      (Submodule.span_le.2 (by
        rintro _ ⟨f, g, -, rfl⟩
        simp [ε]) : _ ≤ LinearMap.ker (ε (X := Z))) (restrictionMem_le ℚ hP e hmem)
    have hsum : ∀ {X W : Manifold 1} (k : GluingSequence X W)
        (z : (LocalRelationsSanity.S ℝ 0).LinearFields ℚ X),
        (∀ a ∈ z.support, ((LocalRelationsSanity.S ℝ 0).glueAlong k a).isSome) →
          ε ((LocalRelationsSanity.S ℝ 0).glueLinear ℚ k z) = ε z := fun k z hz => by
      simp only [ε, SystemOfFields.glueLinear, Finsupp.linearCombination_apply, Finsupp.sum,
        map_sum, map_smul]
      refine Finset.sum_congr rfl fun a ha => ?_
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (hz a ha)
      simp [hw]
    have hstage : ∀ a ∈ y.support, ((LocalRelationsSanity.S ℝ 0).glueAlong d₁ a).isSome :=
      fun a ha => by
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (hy a ha)
        have hw' := (glueAlong_eq_some h a w).1 hw
        rw [Option.isSome_iff_exists]
        exact ⟨⟨w.1.comp d₂.proj, w.2⟩, (glueAlong_eq_some d₁ a _).2 fun x =>
          (congrArg w.1 (hat.1.proj_proj x)).trans (hw' x)⟩
    show ε _ = 0
    rw [hsum h y hy, ← hsum d₁ y hstage, hεZ]
  simpa [ε] using hle h


/-- The class of the zero map in the skein module is not zero. -/
theorem toSkeinModule_zeroMap_ne_zero :
    U₀.toSkeinModule (ball 0) c₀ (diagram U₀ (ball 0) c₀ ![] (single zeroMap 1)) ≠ 0 := fun h => by
  rw [show U₀.toSkeinModule (ball 0) c₀ (diagram U₀ (ball 0) c₀ ![] (single zeroMap 1)) = _ from
    toSkeinModule_diagram U₀ (ball 0) c₀
      ⟨single zeroMap 1, Finsupp.single_mem_supported ℚ 1 rfl⟩] at h
  exact single_notMem_skeinRelations c₀ zeroMap ((Submodule.Quotient.mk_eq_zero _).1 h)

/-- The two homotopic maps have the same image in the skein module, though they are different
combinations in degree `0`: the quotient map is not injective. -/
theorem toSkeinModule_zeroMap_eq_bump :
    U₀.toSkeinModule (ball 0) c₀ (diagram U₀ (ball 0) c₀ ![] (single zeroMap 1)) =
      U₀.toSkeinModule (ball 0) c₀ (diagram U₀ (ball 0) c₀ ![] (single bump 1)) :=
  (toSkeinModule_diagram U₀ (ball 0) c₀
    ⟨single zeroMap 1, Finsupp.single_mem_supported ℚ 1 rfl⟩).trans
      (skeinMk_zeroMap_eq_bump.trans (toSkeinModule_diagram U₀ (ball 0) c₀
        ⟨single bump 1, Finsupp.single_mem_supported ℚ 1 rel_zeroMap_bump.bd_eq.symm⟩).symm)

/-- On the circle, which has no ball as a component, blobs inside it count: if every combination on
a ball is a relation, every combination of fields is a boundary. -/
theorem exists_boundary_circle {T : Type} [TopologicalSpace T] (U : (maps 1 T).LocalRelations ℚ)
    (hU : ∀ B hB b, U.rel B hB b = (maps 1 T).withBoundary ℚ B b)
    (d : (maps 1 T).Field circle.boundary) (z : (U.blobComplex circle d).X 0) :
    ∃ w, (U.blobComplex circle d).d 1 0 w = z :=
  (toSkeinModule_eq_zero_iff_exists U circle d z).1
    (@Subsingleton.elim _ (subsingleton_skeinModule_circle U hU d) _ _)

/-- On the circle blobs that may be glued to themselves add no relation: for maps to any space and
any local relations the quotient map kills exactly the combinations spanned by the diagrams with
one such blob. -/
theorem toSkeinModule_eq_zero_iff_glued_circle {T : Type} [TopologicalSpace T] {K : Type}
    [Field K] (U : (maps 1 T).LocalRelations K) (d : (maps 1 T).Field circle.boundary)
    (x : ↥((maps 1 T).withBoundary K circle d)) :
    U.toSkeinModule circle d (diagram U circle d ![] x.1) = 0 ↔
      x.1 ∈ ⨆ B : Fin 1 → GluedBlob circle, U.gluedBlobLabels circle d B := by
  rw [toSkeinModule_diagram, QuantisationTheory.BlobSelfGlued.iSup_gluedBlobLabels_one]
  exact Submodule.Quotient.mk_eq_zero _

open Classical in
/-- Outside a twig a label does not change: the coefficients of the fields vanishing at a point
outside it sum to zero. -/
theorem blobLabels_le_ker {M : Manifold 1}
    (c : (LocalRelationsSanity.S ℝ 0).Field M.boundary) {m : ℕ} {B : Fin m → Set M} {i : Fin m}
    (hi : IsTwigBlob B i) {p : M} (hp : p ∉ B i) :
    U₀.blobLabels M c B ≤ LinearMap.ker (Finsupp.linearCombination ℚ
      fun w : (LocalRelationsSanity.S ℝ 0).Field M => if w.1 p = 0 then (1 : ℚ) else 0) := by
  refine Submodule.span_le.2 ?_
  rintro x ⟨-, -, M₀, h, y, hh, hy, rfl, ht⟩
  obtain ⟨Z, P, R, d₁, d₂, e, hP, ⟨hs, -, -, hrange⟩, hmem⟩ := ht i hi
  rw [glueLinear_of_bind ((LocalRelationsSanity.S ℝ 0).glueAlong_stage hs), LinearMap.comp_apply]
  refine (Submodule.span_le.2 ?_ : _ ≤ LinearMap.ker
    ((Finsupp.linearCombination ℚ fun w : (LocalRelationsSanity.S ℝ 0).Field M =>
      if w.1 p = 0 then (1 : ℚ) else 0) ∘ₗ (LocalRelationsSanity.S ℝ 0).glueLinear ℚ d₂))
    (restrictionMem_le ℚ hP e hmem)
  rintro _ ⟨f, g, ⟨hR, H⟩, rfl⟩
  have hb : ∀ z ∈ bdry Z, f.1 z = g.1 z := fun z hz => by
    obtain ⟨q | r, rfl⟩ := e.surjective z
    · obtain ⟨H⟩ := H
      exact H.fst_eq_snd ((TopManifold.mem_boundary_iff_of_isOpenEmbedding
        (e.isOpenEmbedding.comp IsOpenEmbedding.inl) q).1 hz)
    · exact hR r
  have hp' : ∀ {w w' : (LocalRelationsSanity.S ℝ 0).Field M},
      (LocalRelationsSanity.S ℝ 0).glueAlong d₂ f = some w →
      (LocalRelationsSanity.S ℝ 0).glueAlong d₂ g = some w' → w.1 p = w'.1 p := fun {w w'} hf hg => by
    obtain ⟨z, hz⟩ := d₂.proj_surjective p
    obtain ⟨q | r, rfl⟩ := e.surjective z
    · exact absurd (hrange.subset ⟨q, hz⟩) hp
    · rw [← hz, (glueAlong_eq_some d₂ f w).1 hf, (glueAlong_eq_some d₂ g w').1 hg, hR r]
  simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply,
    SystemOfFields.glueLinear, map_sub, Finsupp.linearCombination_single, one_smul]
  rcases hf : (LocalRelationsSanity.S ℝ 0).glueAlong d₂ f with - | w <;>
    rcases hg : (LocalRelationsSanity.S ℝ 0).glueAlong d₂ g with - | w'
  · simp
  · obtain ⟨_, e'⟩ := exists_glueAlong d₂ (fun z hz => (hb z hz).symm) hg
    rw [hf] at e'; cases e'
  · obtain ⟨_, e'⟩ := exists_glueAlong d₂ hb hf
    rw [hg] at e'; cases e'
  · simp [hp' hf hg]

/-- The zero map on `[0, 2]`. -/
def zeroWide : (LocalRelationsSanity.S ℝ 0).Field doubled := ⟨⟨fun _ => 0, continuous_const⟩, le_rfl⟩

/-- A bump on `[1, 2]`, zero on `[0, 1]`. -/
def upperBump : (LocalRelationsSanity.S ℝ 0).Field doubled :=
  ⟨(⟨fun t => max 0 (min ((t : ℝ) - 1) (2 - t)), by fun_prop⟩ : C(Icc (0 : ℝ) 2, ℝ)), le_rfl⟩

/-- The lower half `[0, 1]` of `[0, 2]`. -/
def lowerHalf : Set doubled := {x : doubled | (x : Icc (0 : ℝ) 2).1 ≤ 1}

theorem isBall_doubled : doubled.IsBall :=
  isBall_interval.map fun e => (iccHomeoI (0 : ℝ) 2 two_pos).trans e

theorem rel_zeroWide_upperBump : Rel zeroWide upperBump :=
  ⟨{ toFun := fun w : unitInterval × Icc (0 : ℝ) 2 =>
       (w.1 : ℝ) * max 0 (min ((w.2 : ℝ) - 1) (2 - w.2))
     continuous_toFun := by fun_prop
     map_zero_left := fun x => by simp [zeroWide]
     map_one_left := fun (x : Icc (0 : ℝ) 2) => by simp [upperBump]; rfl
     prop' := fun t (x : Icc (0 : ℝ) 2) hx => by
       have hb : iccHomeoI (0 : ℝ) 2 two_pos x ∈ TopManifold.boundary 1 unitInterval :=
         (TopManifold.mem_boundary_iff_of_isOpenEmbedding
           (iccHomeoI (0 : ℝ) 2 two_pos).isOpenEmbedding x).2 hx
       rw [TopManifold.boundary_unitInterval] at hb
       show (t : ℝ) * max 0 (min ((x : ℝ) - 1) (2 - x)) = 0
       have hx' : x = (iccHomeoI (0 : ℝ) 2 two_pos).symm (iccHomeoI (0 : ℝ) 2 two_pos x) :=
         ((iccHomeoI (0 : ℝ) 2 two_pos).symm_apply_apply x).symm
       rcases hb with h | h <;> rw [hx', h, iccHomeoI_symm_apply_coe] <;> simp }⟩

/-- With two nested blobs the inner one imposes the relation: the difference of the zero map and
a bump outside `[0, 1]` is a diagram on `[0, 2]`, but none on the configuration of `[0, 1]` inside
`[0, 2]`. -/
theorem nested_inner_imposes :
    IsBlobConfiguration ![lowerHalf, (univ : Set doubled)] ∧
    single zeroWide 1 - single upperBump 1 ∈
      U₀.blobLabels doubled ((LocalRelationsSanity.S ℝ 0).bd zeroWide) ![(univ : Set doubled)] ∧
    single zeroWide 1 - single upperBump 1 ∉
      U₀.blobLabels doubled ((LocalRelationsSanity.S ℝ 0).bd zeroWide)
        ![lowerHalf, (univ : Set doubled)] := by
  let p : doubled := (⟨3 / 2, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 2)
  have hp : p ∉ lowerHalf := fun h => by
    change (3 / 2 : ℝ) ≤ 1 at h
    norm_num at h
  have hss : lowerHalf ⊂ (univ : Set doubled) :=
    ssubset_univ_iff.2 fun h => hp (h.symm.subset (mem_univ p))
  refine ⟨⟨fun i j h => ?_, interval.sum point.prodInterval,
    .glue attachEnd (.homeo (Homeomorph.refl _)), fun i => ?_⟩, ?_, fun hx => ?_⟩
  · fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h hss.ne | exact absurd h.symm hss.ne
  · fin_cases i
    · refine ⟨_, interval, point.prodInterval, _, _, Homeomorph.refl _, .here _, isBall_interval,
        fun s t h => Subtype.ext (congrArg (fun x : Icc (0 : ℝ) 2 => x.1) h), ?_⟩
      ext x
      exact ⟨fun ⟨t, ht⟩ => ht ▸ (t : unitInterval).2.2,
        fun h => ⟨(⟨x.1, x.2.1, h⟩ : unitInterval), rfl⟩⟩
    · exact ⟨doubled, doubled, empty 1, _, _, sumEmpty doubled, .later _ (.here _), isBall_doubled,
        fun _ _ h => h, range_eq_univ.2 fun x => ⟨x, rfl⟩⟩
  · have hid : (LocalRelationsSanity.S ℝ 0).glueLinear ℚ (.homeo (Homeomorph.refl doubled)) =
        LinearMap.id := Finsupp.lhom_ext fun a b => by
      simp [SystemOfFields.glueLinear, SystemOfFields.glueAlong_refl]
    have hat : IsBlobAt (.homeo (Homeomorph.refl doubled)) univ (.homeo (Homeomorph.refl _))
        (.homeo (Homeomorph.refl _)) (sumEmpty doubled) :=
      ⟨.here _, isBall_doubled, fun _ _ h => h, range_eq_univ.2 fun x => ⟨x, rfl⟩⟩
    refine Submodule.subset_span ⟨sub_mem (Finsupp.single_mem_supported ℚ 1 rfl)
      (Finsupp.single_mem_supported ℚ 1 rel_zeroWide_upperBump.bd_eq.symm),
      Function.injective_of_subsingleton _, doubled, .homeo (Homeomorph.refl _),
      single zeroWide 1 - single upperBump 1, fun i => ⟨doubled, doubled, empty 1,
        .homeo (Homeomorph.refl _), .homeo (Homeomorph.refl _), sumEmpty doubled, ?_⟩, fun _ _ => rfl,
      by rw [hid]; rfl, fun i _ => ⟨doubled, doubled, empty 1, .homeo (Homeomorph.refl _),
        .homeo (Homeomorph.refl _), sumEmpty doubled, isBall_doubled, ?_, ?_⟩⟩
    · fin_cases i; exact hat
    · fin_cases i; exact hat
    · rw [hid]
      exact sub_mem_restrictionMem ℚ isBall_doubled (sumEmpty doubled)
        ⟨fun r => r.elim, rel_zeroWide_upperBump⟩
  have h := blobLabels_le_ker _ (i := 0) (fun j hj => by
    fin_cases j
    · exact hj.ne rfl
    · exact hj.2 (subset_univ _)) hp hx
  simp only [LinearMap.mem_ker, map_sub, Finsupp.linearCombination_single] at h
  rw [if_pos (show zeroWide.1 p = 0 from rfl), if_neg (show ¬upperBump.1 p = 0 from fun h => by
    change max 0 (min ((3 / 2 : ℝ) - 1) (2 - 3 / 2)) = 0 at h
    norm_num at h)] at h
  simp at h

/-- A bump on `[0, 1]`, zero on `[1, 2]`. -/
def lowerBump : (LocalRelationsSanity.S ℝ 0).Field doubled :=
  ⟨(⟨fun t => max 0 (min (t : ℝ) (1 - t)), by fun_prop⟩ : C(Icc (0 : ℝ) 2, ℝ)), le_rfl⟩

theorem zeroWide_ne_lowerBump : zeroWide ≠ lowerBump := fun h => by
  have := congrArg (fun f : (LocalRelationsSanity.S ℝ 0).Field doubled =>
    f.1 (⟨1 / 2, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 2)) h
  change (0 : ℝ) = max 0 (min (1 / 2) (1 - 1 / 2)) at this
  norm_num at this

/-- A bump inside the inner of two nested blobs is a two-blob diagram with non-zero boundary. -/
theorem nested_mem :
    single zeroWide 1 - single lowerBump 1 ∈
      U₀.blobLabels doubled ((LocalRelationsSanity.S ℝ 0).bd zeroWide)
        ![lowerHalf, (univ : Set doubled)] ∧
    (U₀.blobComplex doubled ((LocalRelationsSanity.S ℝ 0).bd zeroWide)).d 2 1
      (diagram U₀ doubled ((LocalRelationsSanity.S ℝ 0).bd zeroWide)
        ![lowerHalf, (univ : Set doubled)] (single zeroWide 1 - single lowerBump 1)) ≠ 0 := by
  have hconf := nested_inner_imposes.1
  have hne : lowerHalf ≠ (univ : Set doubled) := fun h => by
    simpa using hconf.1 (a₁ := 0) (a₂ := 1) h
  let X := interval.sum point.prodInterval
  let h : GluingSequence X doubled := .glue attachEnd (.homeo (Homeomorph.refl _))
  let b : (LocalRelationsSanity.S ℝ 0).Field interval :=
    ⟨(⟨fun t => max 0 (min (t : ℝ) (1 - t)), by fun_prop⟩ : C(unitInterval, ℝ)), le_rfl⟩
  let z : (LocalRelationsSanity.S ℝ 0).Field interval :=
    ⟨⟨fun _ => 0, continuous_const⟩, le_rfl⟩
  let r : (LocalRelationsSanity.S ℝ 0).Field point.prodInterval :=
    ⟨⟨fun _ => 0, continuous_const⟩, le_rfl⟩
  let f := (LocalRelationsSanity.S ℝ 0).sumEquiv interval point.prodInterval (z, r)
  let g := (LocalRelationsSanity.S ℝ 0).sumEquiv interval point.prodInterval (b, r)
  have hf : (LocalRelationsSanity.S ℝ 0).glueAlong h f = some zeroWide :=
    (glueAlong_eq_some h f _).2 fun x => by rcases x with x | x <;> rfl
  have hg : (LocalRelationsSanity.S ℝ 0).glueAlong h g = some lowerBump :=
    (glueAlong_eq_some h g _).2 fun x => by
      rcases x with (t : unitInterval) | ⟨⟨⟩, (q : unitInterval)⟩
      · rfl
      · show max 0 (min (1 + (q : ℝ)) (1 - (1 + q))) = 0
        exact max_eq_left ((min_le_right _ _).trans (by linarith [q.2.1]))
  have hzb : Rel z b :=
    ⟨{ toFun := fun w : unitInterval × unitInterval =>
         (w.1 : ℝ) * max 0 (min (w.2 : ℝ) (1 - w.2))
       continuous_toFun := by fun_prop
       map_zero_left := fun x => by simp [z]
       map_one_left := fun (x : unitInterval) => by simp [b]; rfl
       prop' := fun t (x : unitInterval) hx => by
         have hb : x ∈ TopManifold.boundary 1 unitInterval := hx
         rw [TopManifold.boundary_unitInterval] at hb
         show (t : ℝ) * max 0 (min (x : ℝ) (1 - x)) = 0
         rcases hb with rfl | rfl <;> simp }⟩
  have hbd : (LocalRelationsSanity.S ℝ 0).bd lowerBump =
      (LocalRelationsSanity.S ℝ 0).bd zeroWide := MapField.ext fun ⟨(x : Icc (0 : ℝ) 2), hx⟩ => by
    have hb : iccHomeoI (0 : ℝ) 2 two_pos x ∈ TopManifold.boundary 1 unitInterval :=
      (TopManifold.mem_boundary_iff_of_isOpenEmbedding
        (iccHomeoI (0 : ℝ) 2 two_pos).isOpenEmbedding x).2 hx
    rw [TopManifold.boundary_unitInterval] at hb
    show max 0 (min (x : ℝ) (1 - x)) = 0
    have hx' : x = (iccHomeoI (0 : ℝ) 2 two_pos).symm (iccHomeoI (0 : ℝ) 2 two_pos x) :=
      ((iccHomeoI (0 : ℝ) 2 two_pos).symm_apply_apply x).symm
    rcases hb with h | h <;> rw [hx', h, iccHomeoI_symm_apply_coe] <;> norm_num
  have hid : (LocalRelationsSanity.S ℝ 0).glueLinear ℚ (.homeo (Homeomorph.refl X)) =
      LinearMap.id := Finsupp.lhom_ext fun a b => by
    simp [SystemOfFields.glueLinear, SystemOfFields.glueAlong_refl]
  have hin : IsBlobAt h lowerHalf (.homeo (Homeomorph.refl X)) h (Homeomorph.refl X) := by
    refine ⟨.here _, isBall_interval,
      fun s t e => Subtype.ext (congrArg (fun x : Icc (0 : ℝ) 2 => x.1) e), ?_⟩
    ext x
    exact ⟨fun ⟨t, ht⟩ => ht ▸ (t : unitInterval).2.2,
      fun hx => ⟨(⟨x.1, x.2.1, hx⟩ : unitInterval), rfl⟩⟩
  have hmem : single zeroWide 1 - single lowerBump 1 ∈
      U₀.blobLabels doubled ((LocalRelationsSanity.S ℝ 0).bd zeroWide)
        ![lowerHalf, (univ : Set doubled)] := by
    refine Submodule.subset_span ⟨sub_mem (Finsupp.single_mem_supported ℚ 1 rfl)
      (Finsupp.single_mem_supported ℚ 1 hbd), hconf.1, X, h, single f 1 - single g 1,
      fun i => ?_, fun a ha => ?_, ?_, fun i hi => ?_⟩
    · fin_cases i
      · exact ⟨_, _, _, _, _, _, hin⟩
      · exact ⟨doubled, doubled, empty 1, h, .homeo (Homeomorph.refl _), sumEmpty doubled,
          .later _ (.here _), isBall_doubled, fun _ _ e => e, range_eq_univ.2 fun x => ⟨x, rfl⟩⟩
    · classical
      rcases Finset.mem_union.1 (Finsupp.support_sub ha) with ha | ha <;>
        obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset ha)
      exacts [hf ▸ rfl, hg ▸ rfl]
    · simp [SystemOfFields.glueLinear, map_sub, hf, hg]
    · fin_cases i
      · refine ⟨_, _, _, _, _, _, isBall_interval, hin, ?_⟩
        rw [hid]
        exact sub_mem_restrictionMem ℚ isBall_interval (Homeomorph.refl X) ⟨fun _ => rfl, hzb⟩
      · exact absurd (ssubset_univ_iff.2 hne) (hi 0)
  refine ⟨hmem, d_two_ne_zero U₀ _ _ hne hmem fun e => ?_⟩
  have e' := DFunLike.congr_fun e zeroWide
  simp [zeroWide_ne_lowerBump] at e'

/-- Some nested pair of blobs carries a non-zero label. -/
theorem exists_nested_two_blob_label :
    ∃ (S : SystemOfFields 1) (U : S.LocalRelations ℚ) (M : Manifold 1) (c : S.Field M.boundary)
      (B : Fin 2 → Set M) (x : S.LinearFields ℚ M),
        B 0 ⊂ B 1 ∧ x ∈ U.blobLabels M c B ∧ x ≠ 0 :=
  ⟨_, U₀, doubled, (LocalRelationsSanity.S ℝ 0).bd zeroWide, ![lowerHalf, univ],
    single zeroWide 1 - single lowerBump 1, ssubset_univ_iff.2 fun h => by
      simpa using nested_inner_imposes.1.1 (a₁ := 0) (a₂ := 1) h,
    nested_mem.1, fun e => by
      have e' := DFunLike.congr_fun e zeroWide
      simp [zeroWide_ne_lowerBump] at e'⟩

/-- Two intervals. -/
abbrev intervals : Manifold 1 := (ball 0).sum (ball 0)

/-- A map of two intervals from maps of each. -/
abbrev pair (f g : (LocalRelationsSanity.S ℝ 0).Field (ball 0)) :
    (LocalRelationsSanity.S ℝ 0).Field intervals :=
  (LocalRelationsSanity.S ℝ 0).sumEquiv (ball 0) (ball 0) (f, g)

/-- The product of the difference of the two maps on each interval. -/
def twoBumps : (LocalRelationsSanity.S ℝ 0).LinearFields ℚ intervals :=
  single (pair zeroMap zeroMap) 1 - single (pair bump zeroMap) 1 -
    (single (pair zeroMap bump) 1 - single (pair bump bump) 1)

/-- The two intervals as blobs. -/
def twoBlobs : Fin 2 → Set intervals := ![range Sum.inl, range Sum.inr]

/-- The boundary value of the zero maps. -/
abbrev c₂ : (LocalRelationsSanity.S ℝ 0).Field intervals.boundary :=
  (LocalRelationsSanity.S ℝ 0).bd (pair zeroMap zeroMap)

theorem twoBumps_ne_zero : twoBumps ≠ 0 := fun h => by
  have hp : ∀ {f g f' g' : (LocalRelationsSanity.S ℝ 0).Field (ball 0)},
      pair f g = pair f' g' → f = f' ∧ g = g' := fun h =>
    Prod.ext_iff.1 (((LocalRelationsSanity.S ℝ 0).sumEquiv (ball 0) (ball 0)).injective h)
  have h' := DFunLike.congr_fun h (pair zeroMap zeroMap)
  simp only [twoBumps, Finsupp.sub_apply, Finsupp.single_eq_same, Finsupp.coe_zero,
    Pi.zero_apply] at h'
  rw [Finsupp.single_eq_of_ne' fun e => zeroMap_ne_bump (hp e).1.symm,
    Finsupp.single_eq_of_ne' fun e => zeroMap_ne_bump (hp e).2.symm,
    Finsupp.single_eq_of_ne' fun e => zeroMap_ne_bump (hp e).1.symm] at h'
  norm_num at h'

/-- The product is a diagram with two disjoint blobs. -/
theorem twoBumps_mem : twoBumps ∈ U₀.blobLabels intervals c₂ twoBlobs := by
  have hM : (ball 0).IsBall := (isBall_ball_and_not_circle 0).1
  have hbd : (LocalRelationsSanity.S ℝ 0).bd bump = (LocalRelationsSanity.S ℝ 0).bd zeroMap :=
    rel_zeroMap_bump.bd_eq.symm
  have hbdp : ∀ f g, (LocalRelationsSanity.S ℝ 0).bd f = (LocalRelationsSanity.S ℝ 0).bd zeroMap →
      (LocalRelationsSanity.S ℝ 0).bd g = (LocalRelationsSanity.S ℝ 0).bd zeroMap →
      single (pair f g) (1 : ℚ) ∈ (LocalRelationsSanity.S ℝ 0).withBoundary ℚ intervals c₂ :=
    fun f g hf hg => Finsupp.single_mem_supported ℚ 1 (by
      show (LocalRelationsSanity.S ℝ 0).bd (pair f g) = c₂
      simp only [c₂, pair, SystemOfFields.bd_sumEquiv, hf, hg])
  have hid : (LocalRelationsSanity.S ℝ 0).glueLinear ℚ (.homeo (Homeomorph.refl intervals)) =
      LinearMap.id := Finsupp.lhom_ext fun a b => by
    simp [SystemOfFields.glueLinear, SystemOfFields.glueAlong_refl]
  let e₁ : (ball 0).sum (ball 0) ≃ₜ intervals := Homeomorph.refl _
  let e₂ : (ball 0).sum (ball 0) ≃ₜ intervals := Homeomorph.sumComm _ _
  have hat₁ : IsBlobAt (.homeo (Homeomorph.refl intervals)) (twoBlobs 0)
      (.homeo (Homeomorph.refl _)) (.homeo (Homeomorph.refl _)) e₁ :=
    ⟨.here _, hM, Sum.inl_injective, rfl⟩
  have hat₂ : IsBlobAt (.homeo (Homeomorph.refl intervals)) (twoBlobs 1)
      (.homeo (Homeomorph.refl _)) (.homeo (Homeomorph.refl _)) e₂ :=
    ⟨.here _, hM, Sum.inr_injective, rfl⟩
  have hinj : Function.Injective twoBlobs := by
    have hne : (range Sum.inl : Set intervals) ≠ range Sum.inr := fun h => by
      obtain ⟨q, hq⟩ := h.subset (mem_range_self
        (⟨0, by simp⟩ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1))
      exact Sum.inr_ne_inl hq
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h hne | exact absurd h.symm hne
  refine Submodule.subset_span ⟨sub_mem (sub_mem (hbdp _ _ rfl rfl) (hbdp _ _ hbd rfl))
    (sub_mem (hbdp _ _ rfl hbd) (hbdp _ _ hbd hbd)), hinj, intervals,
    .homeo (Homeomorph.refl _), twoBumps, ?_, fun _ _ => rfl, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨_, _, _, _, _, e₁, hat₁⟩
    · exact ⟨_, _, _, _, _, e₂, hat₂⟩
  · rw [hid]; rfl
  · intro i _
    fin_cases i
    · refine ⟨_, _, _, _, _, e₁, hM, hat₁, ?_⟩
      rw [hid]
      exact sub_mem (sub_mem_restrictionMem ℚ hM e₁ ⟨fun _ => rfl, rel_zeroMap_bump⟩)
        (sub_mem_restrictionMem ℚ hM e₁ ⟨fun _ => rfl, rel_zeroMap_bump⟩)
    · refine ⟨_, _, _, _, _, e₂, hM, hat₂, ?_⟩
      rw [hid, LinearMap.id_apply, show twoBumps = single (pair zeroMap zeroMap) 1 -
        single (pair zeroMap bump) 1 - (single (pair bump zeroMap) 1 - single (pair bump bump) 1)
        from sub_sub_sub_comm _ _ _ _]
      exact sub_mem (sub_mem_restrictionMem ℚ hM e₂ ⟨fun _ => rfl, rel_zeroMap_bump⟩)
        (sub_mem_restrictionMem ℚ hM e₂ ⟨fun _ => rfl, rel_zeroMap_bump⟩)

/-- Its boundary is not zero. -/
theorem d_twoBumps_ne_zero :
    (U₀.blobComplex intervals c₂).d 2 1 (diagram U₀ intervals c₂ twoBlobs twoBumps) ≠ 0 :=
  d_two_ne_zero U₀ intervals c₂ (fun h => by
    obtain ⟨q, hq⟩ := h.subset (mem_range_self
      (⟨0, by simp⟩ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1))
    exact Sum.inr_ne_inl hq) twoBumps_mem twoBumps_ne_zero

/-- A relation on a second component is no diagram on a blob that is the first. -/
theorem exists_relation_notMem_blobLabels :
    ∃ (S : SystemOfFields 1) (U : S.LocalRelations ℚ) (P R : Manifold 1) (_ : P.IsBall)
      (c : S.Field (P.sum R).boundary) (x : S.LinearFields ℚ (P.sum R)),
        x ∈ U.skeinRelations (P.sum R) c ∧
          x ∉ U.blobLabels (P.sum R) c ![(range Sum.inl : Set (P.sum R))] := by
  have hM : (ball 0).IsBall := (isBall_ball_and_not_circle 0).1
  refine ⟨_, U₀, ball 0, ball 0, hM, c₂, single (pair zeroMap zeroMap) 1 - single (pair zeroMap bump) 1,
    ?_, fun hx => ?_⟩
  · refine Submodule.subset_span ⟨sub_mem (Finsupp.single_mem_supported ℚ 1 rfl)
      (Finsupp.single_mem_supported ℚ 1 (show (LocalRelationsSanity.S ℝ 0).bd _ = c₂ by
        simp only [c₂, pair, SystemOfFields.bd_sumEquiv, rel_zeroMap_bump.bd_eq.symm])),
      ball 0, ball 0, hM, .homeo (Homeomorph.sumComm _ _), Sum.inr_injective,
      (LocalRelationsSanity.S ℝ 0).bd zeroMap, single zeroMap 1 - single bump 1, zeroMap,
      sub_mem_homotopic ℚ hM rel_zeroMap_bump, ?_⟩
    have key : ∀ f, (LocalRelationsSanity.S ℝ 0).glueAlong
        (.homeo (Homeomorph.sumComm (ball 0) (ball 0))) (pair f zeroMap) = some (pair zeroMap f) :=
      fun f => (glueAlong_eq_some _ _ _).2 fun x => by rcases x with x | x <;> rfl
    simp [SystemOfFields.glueLinear, SystemOfFields.withField, key]
  · let o : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := ⟨0, by simp⟩
    have h := blobLabels_le_ker c₂ (B := ![(range Sum.inl : Set intervals)]) (i := 0)
      (p := (Sum.inr o : intervals))
      (fun j hj => hj.ne (by fin_cases j; rfl))
      (fun ⟨q, hq⟩ => Sum.inl_ne_inr hq) hx
    simp only [LinearMap.mem_ker, map_sub, Finsupp.linearCombination_single] at h
    rw [if_pos (show (pair zeroMap zeroMap).1 (Sum.inr o : intervals) = 0 from rfl),
      if_neg (show ¬(pair zeroMap bump).1 (Sum.inr o : intervals) = 0 from fun e => by
        change 1 - ‖(0 : EuclideanSpace ℝ (Fin 1))‖ = 0 at e
        simp at e)] at h
    simp at h

/-- Some configuration of two blobs carries a non-zero label. -/
theorem exists_two_blob_label :
    ∃ (S : SystemOfFields 1) (U : S.LocalRelations ℚ) (M : Manifold 1) (c : S.Field M.boundary)
      (B : Fin 2 → Set M) (x : S.LinearFields ℚ M), x ∈ U.blobLabels M c B ∧ x ≠ 0 :=
  ⟨_, U₀, intervals, c₂, twoBlobs, twoBumps, twoBumps_mem, twoBumps_ne_zero⟩

/-- The complex reaches degree `2`: some two-blob chain has non-zero boundary. -/
theorem exists_d_two_ne_zero :
    ∃ (S : SystemOfFields 1) (U : S.LocalRelations ℚ) (M : Manifold 1) (c : S.Field M.boundary)
      (x : (U.blobComplex M c).X 2), (U.blobComplex M c).d 2 1 x ≠ 0 :=
  ⟨_, U₀, intervals, c₂, _, d_twoBumps_ne_zero⟩

end Line

end BlobComplex.BlobComplexSanity

end
