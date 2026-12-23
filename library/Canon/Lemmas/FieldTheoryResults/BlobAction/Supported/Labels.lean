/-
Blob diagrams next to a ball on which a homeomorphism is supported.
-/
import Canon.Lemmas.FieldTheoryResults.BlobAction.BallIsotopy
import Canon.Lemmas.FieldTheoryResults.BlobAction.Supported.Descend

/-!
# Diagrams with a spare ball

A homeomorphism `f` of `M` fixing the boundary and a blob `D` are given.  The diagrams considered
have a decomposition in which `D` is a component of the first manifold and `f` comes from a
homeomorphism of it that is the identity on the other components.  Then `f` keeps the blobs of the
diagram, and `D` with the difference of the moved fields and the fields is a further blob.

## Main results

* `FieldTheoryResults.BlobAction.supportedLabels`: the fields of these diagrams.
* `FieldTheoryResults.BlobAction.pushBlob_comp_eq_self`: `f` keeps the blobs.
* `FieldTheoryResults.BlobAction.mapLinear_sub_mem_cons`: adding `D` with the difference of the fields.
-/

open Set Topology BlobComplex BlobComplex.SystemOfFields BlobComplex.SystemOfFields.LocalRelations
  ChainFactorization

universe w

noncomputable section

namespace FieldTheoryResults.BlobAction

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [CommRing K] (U : S.LocalRelations K)
  {M : Manifold (n + 1)} (c : S.Field M.boundary) (f : homeoRelBoundary M) (D : GluedBlob M)

/-- The first manifold of the decomposition `h` has the blob `D` as a component, and `f` comes
from a homeomorphism of it that is the identity off that component. -/
def IsSupportedAt {M₀ : Manifold (n + 1)} (h : GluingSequence M₀ M) : Prop :=
  ∃ (P R : Manifold (n + 1)) (e : P.sum R ≃ₜ M₀) (F : homeoRelBoundary M₀), P.IsBall ∧
    D = parametrisations (fun p => h.proj (e (Sum.inl p))) ∧
    (∀ x, h.proj (F x) = f (h.proj x)) ∧ ∀ r, F (e (Sum.inr r)) = e (Sum.inr r)

/-- The fields of the diagrams on `B` that leave room for the blob `D` supporting `f`. -/
def supportedLabels {m : ℕ} (B : Fin m → GluedBlob M) : Submodule K (S.LinearFields K M) :=
  Submodule.span K {x | x ∈ S.withBoundary K M c ∧ Function.Injective B ∧ D ∉ range B ∧
    ∃ (M₀ : Manifold (n + 1)) (h : GluingSequence M₀ M) (y : S.LinearFields K M₀),
      IsSupportedAt f D h ∧ IsGluedCompatible h B ∧ (∀ a ∈ y.support, (S.glueAlong h a).isSome) ∧
        x = S.glueLinear K h y ∧
        ∀ i, IsTwigBlob (fun j => blobSupport (B j)) i →
          ∃ (Z P R : Manifold (n + 1)) (d₁ : GluingSequence M₀ Z) (d₂ : GluingSequence Z M)
            (e : P.sum R ≃ₜ Z) (hP : P.IsBall), IsGluedBlobAt h (B i) d₁ d₂ e ∧
              S.glueLinear K d₁ y ∈ S.restrictionMem K U.rel hP e}

/-- These diagrams are blob diagrams. -/
theorem supportedLabels_le_gluedBlobLabels {m : ℕ} (B : Fin m → GluedBlob M) :
    supportedLabels U c f D B ≤ U.gluedBlobLabels M c B :=
  Submodule.span_mono fun _ ⟨hc, hB, _, M₀, h, y, _, hh, hy, hx, ht⟩ =>
    ⟨hc, hB, M₀, h, y, hh, hy, hx, ht⟩

/-- Reordering the blobs does not change these fields. -/
theorem supportedLabels_comp_perm {m : ℕ} (B : Fin m → GluedBlob M) (σ : Equiv.Perm (Fin m)) :
    supportedLabels U c f D (B ∘ σ) = supportedLabels U c f D B := by
  have key : ∀ (B : Fin m → GluedBlob M) (σ : Equiv.Perm (Fin m)),
      supportedLabels U c f D B ≤ supportedLabels U c f D (B ∘ σ) := fun B σ =>
    Submodule.span_mono fun _ ⟨hc, hB, hD, M₀, h, y, hs, hh, hy, hx, ht⟩ =>
      ⟨hc, hB.comp σ.injective, fun hr => hD (range_comp_subset_range σ B hr), M₀, h, y, hs,
        fun i => hh (σ i), hy, hx,
        fun i hi => ht (σ i) fun j hj => hi (σ.symm j) (by simpa using hj)⟩
  refine le_antisymm ?_ (key B σ)
  simpa [Function.comp_assoc] using key (B ∘ σ) σ.symm

/-- Forgetting a blob keeps these fields. -/
theorem supportedLabels_le {m : ℕ} (B : Fin (m + 1) → GluedBlob M) (l : Fin (m + 1)) :
    supportedLabels U c f D B ≤ supportedLabels U c f D (B ∘ l.succAbove) := by
  refine Submodule.span_mono fun x ⟨hc, hB, hD, M₀, h, y, hs, hh, hy, hx, htwig⟩ =>
    ⟨hc, hB.comp Fin.succAbove_right_injective,
      fun hr => hD (range_comp_subset_range l.succAbove B hr), M₀, h, y, hs, fun i => hh _, hy, hx,
      fun i hi => ?_⟩
  by_cases ht : IsTwigBlob (fun j => blobSupport (B j)) (l.succAbove i)
  · exact htwig _ ht
  obtain ⟨hlt, htl⟩ := exists_forgotten_twig (M := M) blobSupport B l i hi ht
  obtain ⟨Z, P, R, d₁, d₂, e, hP, hat, hmem⟩ := htwig l htl
  obtain ⟨Z', Q, R', d₁', d₂', e', hat'⟩ := hh (l.succAbove i)
  refine ⟨Z', Q, R', d₁', d₂', e', hat'.2.1, hat', ?_⟩
  exact U.mem_restrictionMem_of_ssubset M hat.1 hat'.1 hP hat'.2.1
    (by rw [← hat.blobSupport_eq, ← hat'.blobSupport_eq]; exact hlt) hmem

variable {c f D}

/-- The descendant at a stage of a homeomorphism that descends to `f` descends to `f`. -/
theorem exists_descend_stage {M₀ Z : Manifold (n + 1)} {h : GluingSequence M₀ M}
    {d₁ : GluingSequence M₀ Z} {d₂ : GluingSequence Z M} (hst : h.IsStage d₁ d₂)
    (F : homeoRelBoundary M₀) (hF : ∀ x, h.proj (F x) = f (h.proj x)) :
    ∃ G : homeoRelBoundary Z,
      (∀ x, d₁.proj (F x) = G (d₁.proj x)) ∧ ∀ z, d₂.proj (G z) = f (d₂.proj z) := by
  obtain ⟨G, hG⟩ := exists_descend d₁ F
  refine ⟨G, hG, fun z => ?_⟩
  obtain ⟨x, rfl⟩ := d₁.proj_surjective z
  rw [← hG, hst.proj_proj, hst.proj_proj, hF]

/-- Reparametrising the ball does not change the blob. -/
theorem parametrisations_comp_homeomorph {P : Manifold (n + 1)} (g : P → M) (a : P ≃ₜ P) :
    parametrisations (g ∘ a) = parametrisations g := by
  ext b
  refine ⟨fun ⟨φ, hb⟩ => ⟨φ.trans a, hb⟩, fun ⟨φ, hb⟩ => ⟨φ.trans a.symm, hb.trans ?_⟩⟩
  funext x
  exact congrArg g (a.apply_symm_apply _).symm

/-- A homeomorphism that comes from the first manifold keeps each compatible blob. -/
theorem pushBlob_eq_self {M₀ : Manifold (n + 1)} {h : GluingSequence M₀ M}
    (F : homeoRelBoundary M₀) (hF : ∀ x, h.proj (F x) = f (h.proj x)) {B : GluedBlob M}
    {Z P R : Manifold (n + 1)} {d₁ : GluingSequence M₀ Z} {d₂ : GluingSequence Z M}
    {e : P.sum R ≃ₜ Z} (hB : IsGluedBlobAt h B d₁ d₂ e) :
    pushBlob (GluingSequence.homeo f.1).proj B = B := by
  obtain ⟨hst, hP, rfl⟩ := hB
  obtain ⟨G, -, hG⟩ := exists_descend_stage hst F hF
  obtain ⟨a, θ, -, hΘ⟩ := exists_component_homeo hP e G
  rw [pushBlob_parametrisations _ (g := fun p => d₂.proj (e (Sum.inl p)))
    (d₂.proj.continuous.comp (e.continuous.comp continuous_inl)),
    ← parametrisations_comp_homeomorph (fun p => d₂.proj (e (Sum.inl p))) a]
  refine congrArg parametrisations (funext fun p => (hG _).symm.trans (congrArg d₂.proj ?_))
  exact (e.apply_symm_apply _).symm.trans
    (congrArg (fun Θ : P.sum R ≃ₜ P.sum R => e (Θ (Sum.inl p))) hΘ)

/-- `f` keeps the blobs of these diagrams, unless they have no fields. -/
theorem pushBlob_comp_eq_self {m : ℕ} (B : Fin m → GluedBlob M) {x : S.LinearFields K M}
    (hx : x ∈ supportedLabels U c f D B) :
    x = 0 ∨ pushBlob (GluingSequence.homeo f.1).proj ∘ B = B := by
  by_cases hB : pushBlob (GluingSequence.homeo f.1).proj ∘ B = B
  · exact Or.inr hB
  refine Or.inl ((Submodule.mem_bot K).1 ((Submodule.span_le.2 ?_) hx))
  rintro x ⟨-, -, -, M₀, h, y, ⟨_, _, _, F, -, -, hF, -⟩, hh, -, -, -⟩
  refine absurd (funext fun i => ?_) hB
  obtain ⟨Z, P, R, d₁, d₂, e, hat⟩ := hh i
  exact pushBlob_eq_self F hF hat

/-- A homeomorphism of the first part of a disjoint union fixing the boundary moves the coefficient
of every field on the second part by a local relation. -/
theorem mapLinear_sub_self_mem_restrictionMem {P R Z : Manifold (n + 1)} (hP : P.IsBall)
    (e : P.sum R ≃ₜ Z) (F : homeoRelBoundary Z) (hR : ∀ r, F (e (Sum.inr r)) = e (Sum.inr r))
    (z : S.LinearFields K Z) :
    S.mapLinear K F.1 z - z ∈ S.restrictionMem K U.rel hP e := by
  classical
  obtain ⟨a, θ, ha, hΘ⟩ := exists_component_homeo hP e F
  have hθ : θ = Homeomorph.refl R := Homeomorph.ext fun r => Sum.inr_injective (α := P)
    ((congrArg (fun Θ : P.sum R ≃ₜ P.sum R => Θ (Sum.inr r)) hΘ).symm.trans
      ((congrArg e.symm (hR r)).trans (e.symm_apply_apply _)))
  refine (Submodule.mem_iInf _).2 fun r => ?_
  have hmaps : S.mapLinear K e.symm (S.mapLinear K F.1 z) =
      S.mapLinear K (e.trans (F.1.trans e.symm)) (S.mapLinear K e.symm z) := by
    simp only [Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
    congr 1
    funext v
    simp only [Function.comp_apply, ← S.map_trans]
    exact congrArg (fun g => S.map g v) (Homeomorph.ext fun x => by simp)
  rw [Submodule.mem_comap, LinearMap.comp_apply, map_sub, map_sub, hmaps, hΘ,
    slice_mapLinear_sumCongr, hθ,
    show (S.map (Homeomorph.refl R)).symm r = r from (Equiv.symm_apply_eq _).2 (S.map_refl R r).symm]
  generalize S.slice K r (S.mapLinear K e.symm z) = u
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add, add_sub_add_comm]; exact add_mem hu hv
  | single p t =>
    rw [show S.mapLinear K a (Finsupp.single p t) - Finsupp.single p t =
      t • (Finsupp.single (S.map a p) (1 : K) - Finsupp.single p 1) by
        simp [smul_sub, Finsupp.smul_single]]
    exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (p := fun b => U.rel P hP b) (S.bd p)
      (single_map_sub_single_mem_rel U hP ⟨a, ha⟩ p))

/-- **Adding the supporting ball**: the difference between the moved fields and the fields of such
a diagram labels the diagram with `D` as a further blob. -/
theorem mapLinear_sub_mem_cons {m : ℕ} (B : Fin m → GluedBlob M) {x : S.LinearFields K M}
    (hx : x ∈ supportedLabels U c f D B) :
    S.mapLinear K f.1 x - x ∈ U.gluedBlobLabels M c (Fin.cons D B) := by
  classical
  induction hx using Submodule.span_induction with
  | zero => simp
  | add u v _ _ hu hv => rw [map_add, add_sub_add_comm]; exact add_mem hu hv
  | smul t u _ hu => rw [map_smul, ← smul_sub]; exact Submodule.smul_mem _ t hu
  | mem x hx =>
    obtain ⟨hc, hB, hD, M₀, h, y, ⟨P, R, e, F, hP, hDP, hF, hR⟩, hh, hy, hxy, htwig⟩ := hx
    have hnat : S.glueLinear K h (S.mapLinear K F.1 y) = S.mapLinear K f.1 x := by
      rw [hxy]
      exact glueLinear_mapLinear_of_descend S K h F f.1 hF y
    refine Submodule.subset_span ⟨sub_mem (fun v hv => ?_) hc,
      Fin.cons_injective_iff.2 ⟨hD, hB⟩, M₀, h, S.mapLinear K F.1 y - y, fun i => ?_,
      fun a ha => ?_, by rw [map_sub, hnat, hxy], fun i hi => ?_⟩
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hv)
      show S.bd (S.map f.1 w) = c
      rw [bd_map_homeoRelBoundary f w]
      exact hc hw
    · refine Fin.cases ⟨M₀, P, R, .homeo (Homeomorph.refl M₀), h, e, .here h, hP, hDP⟩ hh i
    · rcases Finset.mem_union.1 (Finsupp.support_sub ha) with ha | ha
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support ha)
        rw [glueAlong_map_of_descend S h F f.1 hF w, Option.isSome_map]
        exact hy w hw
      · exact hy a ha
    · induction i using Fin.cases with
      | zero =>
        refine ⟨M₀, P, R, .homeo (Homeomorph.refl M₀), h, e, hP, ⟨.here h, hP, hDP⟩, ?_⟩
        have hid : ∀ z : S.LinearFields K M₀,
            S.glueLinear K (.homeo (Homeomorph.refl M₀)) z = z := fun z => by
          rw [SystemOfFields.glueLinear, Finsupp.linearCombination_apply]
          simp [S.glueAlong_refl]
        rw [hid]
        exact mapLinear_sub_self_mem_restrictionMem U hP e F hR y
      | succ i =>
        obtain ⟨Z, Q, R', d₁, d₂, e', hQ, hat, hmem⟩ :=
          htwig i fun j hj => hi j.succ (by simpa using hj)
        obtain ⟨G, hG, -⟩ := exists_descend_stage hat.1 F hF
        refine ⟨Z, Q, R', d₁, d₂, e', hQ, hat, ?_⟩
        rw [map_sub, glueLinear_mapLinear_of_descend S K d₁ F G.1 hG y]
        exact sub_mem (mapLinear_mem_restrictionMem U hQ e' G hmem) hmem

end FieldTheoryResults.BlobAction

end
