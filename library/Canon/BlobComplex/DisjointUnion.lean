/-
Blob diagrams on a disjoint union from blob diagrams on the parts.
-/
import Canon.BlobComplex.Action
import Canon.Lemmas.ChainFactorization.Gluing.SignedPairing
import Canon.Lemmas.ChainFactorization.Gluing.SumStages
import Canon.Lemmas.ChainFactorization.Gluing.TensorAssoc
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-!
# Blob diagrams on a disjoint union

Diagrams on `P` and on `Q` give a diagram on `P ⊔ Q`: the blobs of the first followed by those of
the second, and the product of the combinations of fields.

## Main definitions

* `BlobComplex.pairBlobs B D`: the blobs of two configurations on the disjoint union.
* `BlobComplex.SystemOfFields.pairFields`: the product of combinations of fields.
* `BlobComplex.SystemOfFields.sumBoundary`: two boundary values side by side.
* `BlobComplex.SystemOfFields.LocalRelations.blobUnion`: the chain map to the disjoint union.
* `BlobComplex.SystemOfFields.LocalRelations.blobPair`: its composite with a gluing map.

## Main results

* `BlobComplex.SystemOfFields.LocalRelations.blobPair_assoc`: associativity.
-/

open Set CategoryTheory MonoidalCategory

universe w

noncomputable section

namespace BlobComplex

open SystemOfFields.LocalRelations

variable {n : ℕ}

theorem pushBlob_injective {M W : Manifold (n + 1)} {F : C(M, W)}
    (hF : Function.Injective F) :
    Function.Injective (pushBlob F) :=
  fun _ _ h => (image_injective.2 fun _ _ e =>
    ContinuousMap.ext fun p => hF (DFunLike.congr_fun e p)) h

/-- The blobs of a configuration on `P` and of one on `Q`, as blobs of `P ⊔ Q`. -/
def pairBlobs {P Q : Manifold (n + 1)} {i j : ℕ} (B : Fin i → GluedBlob P)
    (D : Fin j → GluedBlob Q) : Fin (i + j) → GluedBlob (P.sum Q) :=
  Fin.append (fun a => pushBlob ⟨Sum.inl, continuous_inl⟩ (B a))
    fun b => pushBlob ⟨Sum.inr, continuous_inr⟩ (D b)

namespace SystemOfFields

variable {S : SystemOfFields (n + 1)} {K : Type w} [CommRing K]

theorem map_symm_symm {k : ℕ} {X Y : Manifold k} (f : X ≃ₜ Y) (x : S.Field X) :
    (S.map f.symm).symm x = S.map f x :=
  (S.map f.symm).symm_apply_eq.2 (S.map_symm' f x).symm

/-- The product of combinations of fields on `P` and on `Q`. -/
def pairFields {k : ℕ} (P Q : Manifold k) :
    S.LinearFields K P →ₗ[K] S.LinearFields K Q →ₗ[K] S.LinearFields K (P.sum Q) :=
  (TensorProduct.mk K _ _).compr₂
    ((Finsupp.domLCongr (S.sumEquiv P Q)).toLinearMap ∘ₗ
      (finsuppTensorFinsupp' K (S.Field P) (S.Field Q)).toLinearMap)

theorem pairFields_single {k : ℕ} (P Q : Manifold k) (a : S.Field P) (b : S.Field Q) (r s : K) :
    pairFields P Q (Finsupp.single a r) (Finsupp.single b s) =
      Finsupp.single (S.sumEquiv P Q (a, b)) (r * s) := by
  simp only [pairFields, LinearMap.compr₂_apply, TensorProduct.mk_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, finsuppTensorFinsupp'_single_tmul_single, Finsupp.domLCongr_single]

theorem pairFields_apply {k : ℕ} {P Q : Manifold k} (u : S.LinearFields K P)
    (v : S.LinearFields K Q) (a : S.Field P) (b : S.Field Q) :
    pairFields P Q u v (S.sumEquiv P Q (a, b)) = u a * v b := by
  simp [pairFields, Finsupp.domLCongr_apply]

theorem exists_of_mem_support_pairFields {k : ℕ} {P Q : Manifold k} {u : S.LinearFields K P}
    {v : S.LinearFields K Q} {p : S.Field (P.sum Q)}
    (hp : p ∈ (pairFields P Q u v).support) :
    ∃ a ∈ u.support, ∃ b ∈ v.support, S.sumEquiv P Q (a, b) = p := by
  obtain ⟨⟨a, b⟩, rfl⟩ := (S.sumEquiv P Q).surjective p
  rw [Finsupp.mem_support_iff, pairFields_apply] at hp
  exact ⟨a, Finsupp.mem_support_iff.2 fun h => hp (by rw [h, zero_mul]), b,
    Finsupp.mem_support_iff.2 fun h => hp (by rw [h, mul_zero]), rfl⟩

/-- Gluing a product along two decompositions side by side. -/
theorem glueLinear_pairFields {k : ℕ} {P Q P' Q' : Manifold k} {h : GluingSequence P P'}
    {h' : GluingSequence Q Q'} {D : GluingSequence (P.sum Q) (P'.sum Q')}
    (hD : ∀ a b, S.glueAlong D (S.sumEquiv P Q (a, b)) =
      (S.glueAlong h a).bind fun w => (S.glueAlong h' b).map fun v => S.sumEquiv P' Q' (w, v))
    (u : S.LinearFields K P) (v : S.LinearFields K Q) :
    S.glueLinear K D (pairFields P Q u v) =
      pairFields P' Q' (S.glueLinear K h u) (S.glueLinear K h' v) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u u' hu hu' => simp [hu, hu']
  | single a r =>
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v v' hv hv' => simp [hv, hv']
    | single b s =>
      simp only [pairFields_single, glueLinear, Finsupp.linearCombination_single, hD]
      cases S.glueAlong h a <;> cases S.glueAlong h' b <;>
        simp [pairFields_single, Finsupp.smul_single]

/-- The boundary values `cP` and `cQ` side by side, as a boundary value of `P ⊔ Q`. -/
abbrev sumBoundary {N k : ℕ} {S : SystemOfFields N} {P Q : Manifold (k + 1)}
    (cP : S.Field P.boundary) (cQ : S.Field Q.boundary) : S.Field (P.sum Q).boundary :=
  S.map (Manifold.boundarySum P Q) (S.sumEquiv _ _ (cP, cQ))

theorem pairFields_mem_withBoundary {P Q : Manifold (n + 1)} {cP : S.Field P.boundary}
    {cQ : S.Field Q.boundary} {u : S.LinearFields K P} {v : S.LinearFields K Q}
    (hu : u ∈ S.withBoundary K P cP) (hv : v ∈ S.withBoundary K Q cQ) :
    pairFields P Q u v ∈
      S.withBoundary K (P.sum Q) (sumBoundary cP cQ) := by
  refine (Finsupp.mem_supported K _).2 fun p hp => ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := exists_of_mem_support_pairFields hp
  show S.bd _ = _
  rw [S.bd_sumEquiv, show S.bd a = cP from (Finsupp.mem_supported K _).1 hu ha,
    show S.bd b = cQ from (Finsupp.mem_supported K _).1 hv hb]

/-- A relation on a component, next to any combination on a further part. -/
theorem pairFields_mem_restrictionMem_left {P R Z Y : Manifold (n + 1)}
    {U : ∀ B : Manifold (n + 1), B.IsBall → S.Field B.boundary → Submodule K (S.LinearFields K B)}
    (hP : P.IsBall) {e : P.sum R ≃ₜ Z} {u : S.LinearFields K Z}
    (hu : u ∈ S.restrictionMem K U hP e) (v : S.LinearFields K Y) :
    pairFields Z Y u v ∈ S.restrictionMem K U hP
      (((Manifold.assoc P R Y).symm).trans
        (Manifold.sumMap e (Homeomorph.refl Y))) := by
  refine (Submodule.mem_iInf _).2 fun r => ?_
  obtain ⟨⟨r, y⟩, rfl⟩ := (S.sumEquiv R Y).surjective r
  have := (Submodule.mem_iInf _).1 hu r
  rw [Submodule.mem_comap, LinearMap.comp_apply] at this ⊢
  convert Submodule.smul_mem _ (v y) this using 1
  ext p
  simp only [slice, Finsupp.lcomapDomain, LinearMap.coe_mk, AddHom.coe_mk,
    Finsupp.comapDomain_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_equiv_apply,
    Finsupp.smul_apply, smul_eq_mul]
  rw [mul_comm, ← pairFields_apply]
  refine congrArg _ ?_
  rw [map_symm_symm, map_symm_symm, S.map_trans, S.map_sumAssoc_symm]
  exact (S.map_sumEquiv e (Homeomorph.refl Y) _ y).trans (by rw [S.map_refl])

/-- A relation on a component, to the right of any combination on a further part. -/
theorem pairFields_mem_restrictionMem_right {P R Z X : Manifold (n + 1)}
    {U : ∀ B : Manifold (n + 1), B.IsBall → S.Field B.boundary → Submodule K (S.LinearFields K B)}
    (hP : P.IsBall) {e : P.sum R ≃ₜ Z} {v : S.LinearFields K Z}
    (hv : v ∈ S.restrictionMem K U hP e) (u : S.LinearFields K X) :
    pairFields X Z u v ∈ S.restrictionMem K U hP
      (((Manifold.assoc P X R).symm).trans
        ((Manifold.sumMap (Manifold.swap P X) (Homeomorph.refl R)).trans
          ((Manifold.assoc X P R).trans (Manifold.sumMap (Homeomorph.refl X) e)))) := by
  refine (Submodule.mem_iInf _).2 fun r => ?_
  obtain ⟨⟨x, r⟩, rfl⟩ := (S.sumEquiv X R).surjective r
  have := (Submodule.mem_iInf _).1 hv r
  rw [Submodule.mem_comap, LinearMap.comp_apply] at this ⊢
  convert Submodule.smul_mem _ (u x) this using 1
  ext p
  simp only [slice, Finsupp.lcomapDomain, LinearMap.coe_mk, AddHom.coe_mk,
    Finsupp.comapDomain_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_equiv_apply,
    Finsupp.smul_apply, smul_eq_mul]
  rw [← pairFields_apply]
  refine congrArg _ ?_
  rw [map_symm_symm, map_symm_symm, S.map_trans, S.map_sumAssoc_symm, S.map_trans]
  refine (congrArg _ ((S.map_sumEquiv (Manifold.swap P X) (Homeomorph.refl R) _ r).trans
    (congrArg _ (Prod.ext (y := (S.sumEquiv X P (x, p), r)) (S.map_sumComm P X p x)
      (S.map_refl _ r))))).trans ?_
  refine (S.map_trans _ _ _).trans ((congrArg _ (S.map_sumAssoc X P R x p r)).trans ?_)
  exact (S.map_sumEquiv (Homeomorph.refl X) e x _).trans (by rw [S.map_refl])

namespace LocalRelations

variable (U : S.LocalRelations K)

/-- The product of the fields of diagrams on `P` and on `Q` is a field of a diagram on the
disjoint union with the blobs of both. -/
theorem pairFields_mem_gluedBlobLabels {P Q : Manifold (n + 1)} {cP : S.Field P.boundary}
    {cQ : S.Field Q.boundary} {i j : ℕ} {B : Fin i → GluedBlob P} {D : Fin j → GluedBlob Q}
    {u : S.LinearFields K P} {v : S.LinearFields K Q} (hu : u ∈ U.gluedBlobLabels P cP B)
    (hv : v ∈ U.gluedBlobLabels Q cQ D) :
    pairFields P Q u v ∈ U.gluedBlobLabels (P.sum Q) (sumBoundary cP cQ) (pairBlobs B D) := by
  have hle := Submodule.apply_mem_map₂ (pairFields P Q) hu hv
  rw [gluedBlobLabels, gluedBlobLabels, Submodule.map₂_span_span] at hle
  refine Submodule.span_mono ?_ hle
  rintro _ ⟨x, ⟨hxc, hB, M₀, h, y, hh, hy, rfl, hx⟩, z,
    ⟨hzc, hD, N₀, h', y', hh', hy', rfl, hz⟩, rfl⟩
  have hsum := glueLinear_pairFields (S := S) (K := K) (S.glueAlong_sum h h') y y'
  have hne : ∀ {M₀ M : Manifold (n + 1)} {h : GluingSequence M₀ M} {m : ℕ}
      {B : Fin m → GluedBlob M}, IsGluedCompatible h B → ∀ a, (blobSupport (B a)).Nonempty := by
    intro M₀ M h m B hh a
    obtain ⟨Z, A, R, d₁, d₂, e, hat⟩ := hh a
    obtain ⟨p, -⟩ := hat.2.1.exists_notMem_boundary
    exact ⟨_, hat.blobSupport_eq.symm.subset (mem_range_self p)⟩
  have hsupl : ∀ a, blobSupport (pairBlobs B D (Fin.castAdd j a)) =
      Sum.inl '' blobSupport (B a) := fun a => by
    rw [pairBlobs, Fin.append_left, blobSupport_pushBlob]; rfl
  have hsupr : ∀ b, blobSupport (pairBlobs B D (Fin.natAdd i b)) =
      Sum.inr '' blobSupport (D b) := fun b => by
    rw [pairBlobs, Fin.append_right, blobSupport_pushBlob]; rfl
  have hleft : ∀ {a : Fin i} {Z A R : Manifold (n + 1)} {d₁ : GluingSequence M₀ Z}
      {d₂ : GluingSequence Z P} {e : A.sum R ≃ₜ Z}, IsGluedBlobAt h (B a) d₁ d₂ e →
      ∃ D₁ : GluingSequence (M₀.sum N₀) (Z.sum N₀),
        IsGluedBlobAt (h.sum h') (pairBlobs B D (Fin.castAdd j a)) D₁ (d₂.sum h')
          ((Manifold.assoc A R N₀).symm.trans (Manifold.sumMap e (Homeomorph.refl N₀))) ∧
        S.glueLinear K D₁ (pairFields M₀ N₀ y y') =
          pairFields Z N₀ (S.glueLinear K d₁ y) y' := by
    intro a Z A R d₁ d₂ e hat
    obtain ⟨D₁, hD₁, hval⟩ := hat.1.sum_left h'
    refine ⟨D₁, ⟨hD₁, hat.2.1, ?_⟩, ?_⟩
    · rw [pairBlobs, Fin.append_left, hat.2.2, pushBlob_parametrisations _
        (g := fun p => d₂.proj (e (Sum.inl p)))
        (d₂.proj.continuous.comp (e.continuous.comp continuous_inl))]
      exact congrArg parametrisations (funext fun p => (GluingSequence.proj_sum d₂ h'
        (Sum.inl (e (Sum.inl p)) : Z.sum N₀)).symm)
    · rw [glueLinear_pairFields (h := d₁) (h' := .homeo (Homeomorph.refl N₀)) (fun a b => by
        rw [hval S a b, S.glueAlong_refl]; cases S.glueAlong d₁ a <;> rfl) y y']
      exact congrArg _ (Finsupp.induction_linear y' (map_zero _)
        (fun f g hf hg => by rw [map_add, hf, hg]) fun b s => by
          simp [glueLinear, Finsupp.linearCombination_single, S.map_refl, FieldOps.glueAlong,
            Finsupp.smul_single])
  have hright : ∀ {b : Fin j} {Z A R : Manifold (n + 1)} {d₁ : GluingSequence N₀ Z}
      {d₂ : GluingSequence Z Q} {e : A.sum R ≃ₜ Z}, IsGluedBlobAt h' (D b) d₁ d₂ e →
      ∃ (X : Manifold (n + 1)) (w : S.LinearFields K X) (D₁ : GluingSequence (M₀.sum N₀) (X.sum Z))
        (D₂ : GluingSequence (X.sum Z) (P.sum Q)),
        IsGluedBlobAt (h.sum h') (pairBlobs B D (Fin.natAdd i b)) D₁ D₂
          ((Manifold.assoc A X R).symm.trans
            ((Manifold.sumMap (Manifold.swap A X) (Homeomorph.refl R)).trans
              ((Manifold.assoc X A R).trans (Manifold.sumMap (Homeomorph.refl X) e)))) ∧
        S.glueLinear K D₁ (pairFields M₀ N₀ y y') =
          pairFields X Z w (S.glueLinear K d₁ y') := by
    intro b Z A R d₁ d₂ e hat
    obtain ⟨X, hX, eX, D₁, hD₁, -, hval⟩ := GluingSequence.IsStage.sum_right h hat.1
    refine ⟨X, _, D₁, _, ⟨hD₁, hat.2.1, ?_⟩, glueLinear_pairFields (hval S) y y'⟩
    rw [pairBlobs, Fin.append_right, hat.2.2, pushBlob_parametrisations _
      (g := fun p => d₂.proj (e (Sum.inl p)))
      (d₂.proj.continuous.comp (e.continuous.comp continuous_inl))]
    exact congrArg parametrisations (funext fun p => (GluingSequence.proj_besideHomeo eX d₂
      (Sum.inr (e (Sum.inl p)) : X.sum Z)).symm)
  refine ⟨pairFields_mem_withBoundary hxc hzc, ?_, M₀.sum N₀, h.sum h',
    pairFields M₀ N₀ y y', ?_, ?_, hsum.symm, ?_⟩
  · refine Fin.append_injective_iff.2 ⟨(pushBlob_injective Sum.inl_injective).comp hB,
      (pushBlob_injective Sum.inr_injective).comp hD, fun a b he => ?_⟩
    have := congrArg blobSupport he
    rw [blobSupport_pushBlob, blobSupport_pushBlob] at this
    obtain ⟨p, hp⟩ := hne hh a
    obtain ⟨q, -, hq⟩ := this.subset (mem_image_of_mem _ hp)
    exact Sum.inr_ne_inl hq
  · intro l
    refine Fin.addCases (fun a => ?_) (fun b => ?_) l
    · obtain ⟨Z, A, R, d₁, d₂, e, hat⟩ := hh a
      obtain ⟨D₁, hat', -⟩ := hleft hat
      exact ⟨_, A, _, D₁, _, _, hat'⟩
    · obtain ⟨Z, A, R, d₁, d₂, e, hat⟩ := hh' b
      obtain ⟨X, -, D₁, D₂, hat', -⟩ := hright hat
      exact ⟨_, A, _, D₁, D₂, _, hat'⟩
  · intro p hp
    obtain ⟨a, ha, b, hb, rfl⟩ := exists_of_mem_support_pairFields hp
    rw [S.glueAlong_sum]
    obtain ⟨va, hva⟩ := Option.isSome_iff_exists.1 (hy a ha)
    obtain ⟨vb, hvb⟩ := Option.isSome_iff_exists.1 (hy' b hb)
    rw [hva, hvb]; rfl
  · intro l
    refine Fin.addCases (fun a => ?_) (fun b => ?_) l <;> intro ht
    · obtain ⟨Z, A, R, d₁, d₂, e, hA, hat, hmem⟩ := hx a fun c hc =>
        ht (Fin.castAdd j c) (by
          dsimp only
          rw [hsupl, hsupl]; exact Sum.inl_injective.image_strictMono hc)
      obtain ⟨D₁, hat', hval⟩ := hleft hat
      exact ⟨_, A, _, D₁, _, _, hA, hat',
        hval ▸ pairFields_mem_restrictionMem_left hA hmem y'⟩
    · obtain ⟨Z, A, R, d₁, d₂, e, hA, hat, hmem⟩ := hz b fun c hc =>
        ht (Fin.natAdd i c) (by
          dsimp only
          rw [hsupr, hsupr]; exact Sum.inr_injective.image_strictMono hc)
      obtain ⟨X, w, D₁, D₂, hat', hval⟩ := hright hat
      exact ⟨_, A, _, D₁, D₂, _, hA, hat',
        hval ▸ pairFields_mem_restrictionMem_right hA hmem w⟩

theorem mem_withBoundary_of_mem {M : Manifold (n + 1)} {c : S.Field M.boundary} {m : ℕ}
    {B : Fin m → GluedBlob M} {x : S.LinearFields K M} (hx : x ∈ U.gluedBlobLabels M c B) :
    x ∈ S.withBoundary K M c :=
  (Submodule.span_le.2 fun _ h => h.1) hx

/-- The blobs of both, followed to a manifold glued from the disjoint union. -/
theorem pushBlob_comp_pairBlobs {P Q X : Manifold (n + 1)} (d : C(P.sum Q, X)) {i j : ℕ}
    (B : Fin i → GluedBlob P) (D : Fin j → GluedBlob Q) :
    pushBlob d ∘ pairBlobs B D =
      Fin.append ((fun A => pushBlob d (pushBlob ⟨Sum.inl, continuous_inl⟩ A)) ∘ B)
        ((fun A => pushBlob d (pushBlob ⟨Sum.inr, continuous_inr⟩ A)) ∘ D) := by
  funext l
  refine Fin.addCases (fun a => ?_) (fun b => ?_) l <;> simp [pairBlobs]

theorem pushBlob_pushBlob {M W V : Manifold (n + 1)} (F : C(M, W)) (G : C(W, V))
    (A : GluedBlob M) : pushBlob G (pushBlob F A) = pushBlob (G.comp F) A :=
  image_image _ _ _

/-- Two fields whose boundary values are cut open from `cX` glue to a field bounded by `cX`. -/
theorem exists_glueAlong_pair {P Q X : Manifold (n + 1)} {g : Gluing (P.sum Q) X}
    {cP : S.Field P.boundary} {cQ : S.Field Q.boundary} {cX : S.Field X.boundary}
    (hg : S.GluesTo g (sumBoundary cP cQ) cX) (x : S.Field P) (z : S.Field Q) (hx : S.bd x = cP)
    (hz : S.bd z = cQ) :
    ∃ w, S.glueAlong (.glue g (.homeo (Homeomorph.refl X))) (S.sumEquiv P Q (x, z)) = some w ∧
      S.bd w = cX :=
  hg.exists_glueAlong _ (by rw [S.bd_sumEquiv, hx, hz])

/-- The product of the fields of two diagrams labels the blobs of both, in composite form. -/
theorem pairFields_mem_append {P Q : Manifold (n + 1)} {cP : S.Field P.boundary}
    {cQ : S.Field Q.boundary} {i j : ℕ} (B : Fin i → GluedBlob P) (D : Fin j → GluedBlob Q)
    (x : S.LinearFields K P) (z : S.LinearFields K Q) (hx : x ∈ U.gluedBlobLabels P cP B)
    (hz : z ∈ U.gluedBlobLabels Q cQ D) :
    pairFields P Q x z ∈ U.gluedBlobLabels (P.sum Q) (sumBoundary cP cQ)
      (Fin.append ((fun A => pushBlob ⟨Sum.inl, continuous_inl⟩ A) ∘ B)
        ((fun A => pushBlob ⟨Sum.inr, continuous_inr⟩ A) ∘ D)) := by
  have h := U.pairFields_mem_gluedBlobLabels hx hz
  unfold pairBlobs at h
  exact h

/-- The **disjoint union of blob diagrams** `b₁ ⊗ b₂ ↦ (b₁, b₂)`: the blobs of the first in
front of those of the second, and the product of their fields. -/
def blobUnion {P Q : Manifold (n + 1)} (cP : S.Field P.boundary) (cQ : S.Field Q.boundary) :
    U.gluedBlobComplex P cP ⊗ U.gluedBlobComplex Q cQ ⟶
      U.gluedBlobComplex (P.sum Q) (sumBoundary cP cQ) :=
  SignedComplex.pairHom (fun A => pushBlob ⟨Sum.inl, continuous_inl⟩ A)
    (fun A => pushBlob ⟨Sum.inr, continuous_inr⟩ A) _ _ _ (pairFields P Q)
    U.pairFields_mem_append
    (fun B i => U.gluedBlobLabels_le P cP B i) (fun B i => U.gluedBlobLabels_le Q cQ B i)
    (fun B i => U.gluedBlobLabels_le (P.sum Q) (sumBoundary cP cQ) B i)

/-- The disjoint union on generators. -/
theorem blobUnion_gen {P Q : Manifold (n + 1)} {cP : S.Field P.boundary} {cQ : S.Field Q.boundary}
    {i j m : ℕ} (h : i + j = m) {B : Fin i → GluedBlob P} {D : Fin j → GluedBlob Q}
    {x : S.LinearFields K P} {z : S.LinearFields K Q} (hx : x ∈ U.gluedBlobLabels P cP B)
    (hz : z ∈ U.gluedBlobLabels Q cQ D) :
    ((U.blobUnion cP cQ).f m).hom ((HomologicalComplex.ιTensorObj
        (U.gluedBlobComplex P cP) (U.gluedBlobComplex Q cQ) i j m h).hom
        (SignedComplex.gen _ (fun B σ => U.gluedBlobLabels_comp_perm P cP B σ) B x ⊗ₜ
          SignedComplex.gen _ (fun B σ => U.gluedBlobLabels_comp_perm Q cQ B σ) D z)) =
      SignedComplex.gen _
        (fun B σ => U.gluedBlobLabels_comp_perm (P.sum Q) (sumBoundary cP cQ) B σ)
        (SignedComplex.appendTuple (fun A => pushBlob ⟨Sum.inl, continuous_inl⟩ A)
          (fun A => pushBlob ⟨Sum.inr, continuous_inr⟩ A) h B D)
        (pairFields P Q x z) :=
  SignedComplex.pairHom_gen _ _ _ _ _ _
    U.pairFields_mem_append _ _ _ h hx hz

/-- The glued product of the labels of two diagrams is a label of the glued diagram. -/
theorem glueLinear_pairFields_mem {P Q X : Manifold (n + 1)} {g : Gluing (P.sum Q) X}
    {cP : S.Field P.boundary} {cQ : S.Field Q.boundary} {cX : S.Field X.boundary}
    (hg : S.GluesTo g (sumBoundary cP cQ) cX)
    {i j : ℕ} (B : Fin i → GluedBlob P) (D : Fin j → GluedBlob Q)
    (x : S.LinearFields K P) (z : S.LinearFields K Q) (hx : x ∈ U.gluedBlobLabels P cP B)
    (hz : z ∈ U.gluedBlobLabels Q cQ D) :
    (pairFields P Q).compr₂ (S.glueLinear K (.glue g (.homeo (Homeomorph.refl X)))) x z ∈
      U.gluedBlobLabels X cX
        (Fin.append ((fun A => pushBlob g.proj (pushBlob ⟨Sum.inl, continuous_inl⟩ A)) ∘ B)
          ((fun A => pushBlob g.proj (pushBlob ⟨Sum.inr, continuous_inr⟩ A)) ∘ D)) :=
  pushBlob_comp_pairBlobs g.proj B D ▸
    U.glueLinear_mem_gluedBlobLabels _ _ cX hg.exists_glueAlong (pairBlobs B D)
      (U.pairFields_mem_gluedBlobLabels hx hz)

/-- The **gluing map of a pair** `b₁ ⊗ b₂ ↦ b₁ • b₂`: blob diagrams on `P` and on `Q` are put
side by side on `P ⊔ Q`, the blobs of the first in front, and glued along `g` to `X`.  The boundary
values `cP` and `cQ` are the cut-open version of `cX`: they agree on the two copies of the seam
and their rests glue to `cX`.

See more: morrison-walker-blob-complex p.24
See more: morrison-walker-blob-complex p.26
See more: morrison-walker-blob-complex p.16
Convention: the disjoint union followed by the gluing map, for one gluing; on one summand of the boundary values. -/
def blobPair {P Q X : Manifold (n + 1)} (g : Gluing (P.sum Q) X)
    (cP : S.Field P.boundary) (cQ : S.Field Q.boundary) (cX : S.Field X.boundary)
    (hg : S.GluesTo g (sumBoundary cP cQ) cX) :
    U.gluedBlobComplex P cP ⊗ U.gluedBlobComplex Q cQ ⟶ U.gluedBlobComplex X cX :=
  U.blobUnion cP cQ ≫ U.blobGlue g (sumBoundary cP cQ) cX hg

/-- The pairing on generators. -/
theorem blobPair_gen {P Q X : Manifold (n + 1)} (g : Gluing (P.sum Q) X)
    {cP : S.Field P.boundary} {cQ : S.Field Q.boundary} {cX : S.Field X.boundary}
    (hg : S.GluesTo g (sumBoundary cP cQ) cX)
    {i j m : ℕ} (h : i + j = m) {B : Fin i → GluedBlob P} {D : Fin j → GluedBlob Q}
    {x : S.LinearFields K P} {z : S.LinearFields K Q} (hx : x ∈ U.gluedBlobLabels P cP B)
    (hz : z ∈ U.gluedBlobLabels Q cQ D) :
    ((U.blobPair g cP cQ cX hg).f m).hom ((HomologicalComplex.ιTensorObj
        (U.gluedBlobComplex P cP) (U.gluedBlobComplex Q cQ) i j m h).hom
        (SignedComplex.gen _ (fun B σ => U.gluedBlobLabels_comp_perm P cP B σ) B x ⊗ₜ
          SignedComplex.gen _ (fun B σ => U.gluedBlobLabels_comp_perm Q cQ B σ) D z)) =
      SignedComplex.gen _ (fun B σ => U.gluedBlobLabels_comp_perm X cX B σ)
        (SignedComplex.appendTuple (fun A => pushBlob g.proj (pushBlob ⟨Sum.inl, continuous_inl⟩ A))
          (fun A => pushBlob g.proj (pushBlob ⟨Sum.inr, continuous_inr⟩ A)) h B D)
        (S.glueLinear K (.glue g (.homeo (Homeomorph.refl X))) (pairFields P Q x z)) := by
  refine ((congrArg ((U.blobGlue g _ cX hg).f m).hom (U.blobUnion_gen h hx hz)).trans
    (U.blobGlue_gen g hg (SignedComplex.mem_appendTuple _ _ (pairFields P Q)
      U.pairFields_mem_append h hx hz))).trans ?_
  refine congrArg (fun C => SignedComplex.gen _ _ C _) (funext fun l => ?_)
  by_cases hl : (l : ℕ) < i
  · rw [Function.comp_apply, SignedComplex.appendTuple_of_lt _ _ h _ _ l hl,
      SignedComplex.appendTuple_of_lt _ _ h _ _ l hl]
    rfl
  · rw [Function.comp_apply, SignedComplex.appendTuple_of_le _ _ h _ _ l (not_lt.1 hl),
      SignedComplex.appendTuple_of_le _ _ h _ _ l (not_lt.1 hl)]
    rfl

/-- Pairings along gluings with the same composite maps associate. -/
theorem blobPair_assoc {P Q R PQ QR X : Manifold (n + 1)}
    (g₁ : Gluing (P.sum Q) PQ) (g₂ : Gluing (PQ.sum R) X)
    (g₃ : Gluing (Q.sum R) QR) (g₄ : Gluing (P.sum QR) X)
    {cP : S.Field P.boundary} {cQ : S.Field Q.boundary} {cR : S.Field R.boundary}
    {cPQ : S.Field PQ.boundary} {cQR : S.Field QR.boundary} {cX : S.Field X.boundary}
    (h₁ : S.GluesTo g₁ (sumBoundary cP cQ) cPQ) (h₂ : S.GluesTo g₂ (sumBoundary cPQ cR) cX)
    (h₃ : S.GluesTo g₃ (sumBoundary cQ cR) cQR) (h₄ : S.GluesTo g₄ (sumBoundary cP cQR) cX)
    (hP : ∀ p, g₂.proj (Sum.inl (g₁.proj (Sum.inl p))) = g₄.proj (Sum.inl p))
    (hQ : ∀ q, g₂.proj (Sum.inl (g₁.proj (Sum.inr q))) =
      g₄.proj (Sum.inr (g₃.proj (Sum.inl q))))
    (hR : ∀ r, g₂.proj (Sum.inr r) = g₄.proj (Sum.inr (g₃.proj (Sum.inr r)))) :
    U.blobPair g₁ cP cQ cPQ h₁ ▷ _ ≫ U.blobPair g₂ cPQ cR cX h₂ =
      (α_ _ _ _).hom ≫ _ ◁ U.blobPair g₃ cQ cR cQR h₃ ≫ U.blobPair g₄ cP cQR cX h₄ := by
  let d₁ : GluingSequence (P.sum Q) PQ := .glue g₁ (.homeo (Homeomorph.refl PQ))
  let d₂ : GluingSequence (PQ.sum R) X := .glue g₂ (.homeo (Homeomorph.refl X))
  let d₃ : GluingSequence (Q.sum R) QR := .glue g₃ (.homeo (Homeomorph.refl QR))
  let d₄ : GluingSequence (P.sum QR) X := .glue g₄ (.homeo (Homeomorph.refl X))
  have hfield : ∀ a b e, S.bd a = cP → S.bd b = cQ → S.bd e = cR →
      ∀ ab be, S.glueAlong d₁ (S.sumEquiv P Q (a, b)) = some ab →
        S.glueAlong d₃ (S.sumEquiv Q R (b, e)) = some be →
          S.glueAlong d₂ (S.sumEquiv PQ R (ab, e)) = S.glueAlong d₄ (S.sumEquiv P QR (a, be)) := by
    intro a b e ha hb he ab be hab hbe
    obtain ⟨ab', hab', habc⟩ := exists_glueAlong_pair h₁ a b ha hb
    obtain rfl := Option.some.inj (hab'.symm.trans hab)
    obtain ⟨be', hbe', hbec⟩ := exists_glueAlong_pair h₃ b e hb he
    obtain rfl := Option.some.inj (hbe'.symm.trans hbe)
    obtain ⟨w, hw, -⟩ := exists_glueAlong_pair h₂ ab' e habc he
    obtain ⟨w', hw', -⟩ := exists_glueAlong_pair h₄ a be' ha hbec
    rw [hw, hw']
    have A₁ : S.Assembles d₁.proj (S.sumEquiv P Q (a, b)) ab' := ⟨d₁, fun _ => rfl, hab'⟩
    have A₂ : S.Assembles d₂.proj (S.sumEquiv PQ R (ab', e)) w := ⟨d₂, fun _ => rfl, hw⟩
    have A₃ : S.Assembles d₃.proj (S.sumEquiv Q R (b, e)) be' := ⟨d₃, fun _ => rfl, hbe'⟩
    have A₄ : S.Assembles d₄.proj (S.sumEquiv P QR (a, be')) w' := ⟨d₄, fun _ => rfl, hw'⟩
    have A₅ := Assembles.homeo (S := S) (Manifold.assoc P Q R)
      (S.sumEquiv _ _ (S.sumEquiv P Q (a, b), e))
    rw [show S.map (Manifold.assoc P Q R) _ = _ from S.map_sumAssoc P Q R a b e] at A₅
    have hid := Assembles.homeo (S := S) (Homeomorph.refl P) a
    rw [S.map_refl] at hid
    refine congrArg some (Assembles.unique ((A₁.sumRight e).comp A₂)
      (((A₅.comp (hid.sum A₃)).comp A₄).congr_map fun p => ?_))
    rcases p with (p | p) | p
    exacts [(hP p).symm, (hQ p).symm, (hR p).symm]
  have hlinear : ∀ x y z, x ∈ S.withBoundary K P cP → y ∈ S.withBoundary K Q cQ →
      z ∈ S.withBoundary K R cR →
      S.glueLinear K d₂ (pairFields PQ R (S.glueLinear K d₁ (pairFields P Q x y)) z) =
        S.glueLinear K d₄ (pairFields P QR x (S.glueLinear K d₃ (pairFields Q R y z))) := by
    intro x y z hx hy hz
    simp only [withBoundary, Finsupp.supported_eq_span_single] at hx hy hz
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h h' => by simp [h, h'])
      (fun r _ _ h => by simp [h]) hx
    rintro _ ⟨a, ha, rfl⟩
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h h' => by simp [h, h'])
      (fun r _ _ h => by simp [h]) hy
    rintro _ ⟨b, hb, rfl⟩
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h h' => by simp [h, h'])
      (fun r _ _ h => by simp [h]) hz
    rintro _ ⟨e, he, rfl⟩
    obtain ⟨ab, (hab : S.glueAlong d₁ _ = _), -⟩ := exists_glueAlong_pair h₁ a b ha hb
    obtain ⟨be, (hbe : S.glueAlong d₃ _ = _), -⟩ := exists_glueAlong_pair h₃ b e hb he
    simp only [pairFields_single, glueLinear, Finsupp.linearCombination_single, hab, hbe,
      Option.elim_some, mul_one, one_smul, hfield a b e ha hb he ab be hab hbe]
  refine ChainFactorization.assoc_of_apply _ _ _ _ fun {p q r m} h h' => ?_
  let A₁ := (TensorProduct.mk K ((U.gluedBlobComplex P cP).X p)
    ((U.gluedBlobComplex Q cQ).X q)).compr₂
      (((U.blobPair g₁ cP cQ cPQ h₁).f (p + q)).hom ∘ₗ (HomologicalComplex.ιTensorObj
        (U.gluedBlobComplex P cP) (U.gluedBlobComplex Q cQ) p q (p + q) rfl).hom)
  let A₂ := (TensorProduct.mk K ((U.gluedBlobComplex PQ cPQ).X (p + q))
    ((U.gluedBlobComplex R cR).X r)).compr₂
      (((U.blobPair g₂ cPQ cR cX h₂).f m).hom ∘ₗ (HomologicalComplex.ιTensorObj
        (U.gluedBlobComplex PQ cPQ) (U.gluedBlobComplex R cR) (p + q) r m h).hom)
  let A₃ := (TensorProduct.mk K ((U.gluedBlobComplex Q cQ).X q)
    ((U.gluedBlobComplex R cR).X r)).compr₂
      (((U.blobPair g₃ cQ cR cQR h₃).f (q + r)).hom ∘ₗ (HomologicalComplex.ιTensorObj
        (U.gluedBlobComplex Q cQ) (U.gluedBlobComplex R cR) q r (q + r) rfl).hom)
  let A₄ := (TensorProduct.mk K ((U.gluedBlobComplex P cP).X p)
    ((U.gluedBlobComplex QR cQR).X (q + r))).compr₂
      (((U.blobPair g₄ cP cQR cX h₄).f m).hom ∘ₗ (HomologicalComplex.ιTensorObj
        (U.gluedBlobComplex P cP) (U.gluedBlobComplex QR cQR) p (q + r) m h').hom)
  suffices key : A₁.compr₂ A₂ =
      (LinearMap.llcomp K _ _ _).flip A₃ ∘ₗ LinearMap.llcomp K _ _ _ ∘ₗ A₄ from
    fun x y z => congr($key x y z)
  refine SignedComplex.chains_ext (fun B σ => U.gluedBlobLabels_comp_perm P cP B σ) fun B x hx => ?_
  refine SignedComplex.chains_ext (fun B σ => U.gluedBlobLabels_comp_perm Q cQ B σ) fun D y hy => ?_
  refine SignedComplex.chains_ext (fun B σ => U.gluedBlobLabels_comp_perm R cR B σ) fun E z hz => ?_
  show A₂ (A₁ _ _) _ = A₄ _ (A₃ _ _)
  have e₁ : A₁ (SignedComplex.gen _ _ B x) (SignedComplex.gen _ _ D y) = _ :=
    U.blobPair_gen g₁ h₁ rfl hx hy
  have e₃ : A₃ (SignedComplex.gen _ _ D y) (SignedComplex.gen _ _ E z) = _ :=
    U.blobPair_gen g₃ h₃ rfl hy hz
  rw [e₁, e₃]
  refine (U.blobPair_gen g₂ h₂ h (SignedComplex.mem_appendTuple _ _
    ((pairFields P Q).compr₂ (S.glueLinear K d₁)) (U.glueLinear_pairFields_mem h₁) rfl hx hy) hz).trans ?_
  refine Eq.trans ?_ (U.blobPair_gen g₄ h₄ h' hx (SignedComplex.mem_appendTuple _ _
    ((pairFields Q R).compr₂ (S.glueLinear K d₃)) (U.glueLinear_pairFields_mem h₃) rfl hy hz)).symm
  refine congrArg₂ _ (funext fun l => ?_)
    (hlinear x y z (U.mem_withBoundary_of_mem hx) (U.mem_withBoundary_of_mem hy)
      (U.mem_withBoundary_of_mem hz))
  by_cases hl : (l : ℕ) < p
  · rw [SignedComplex.appendTuple_of_lt _ _ h _ _ l (by omega),
      SignedComplex.appendTuple_of_lt _ _ h' _ _ l hl,
      SignedComplex.appendTuple_of_lt _ _ rfl _ _ _ (show (l : ℕ) < p from hl)]
    simp only [pushBlob_pushBlob]
    exact congrArg (fun F => pushBlob F _) (ContinuousMap.ext hP)
  · by_cases hl' : (l : ℕ) < p + q
    · rw [SignedComplex.appendTuple_of_lt _ _ h _ _ l hl',
        SignedComplex.appendTuple_of_le _ _ h' _ _ l (by omega),
        SignedComplex.appendTuple_of_le _ _ rfl _ _ _ (show p ≤ (l : ℕ) by omega),
        SignedComplex.appendTuple_of_lt _ _ rfl _ _ _ (show (l : ℕ) - p < q by omega)]
      simp only [pushBlob_pushBlob]
      exact congrArg (fun F => pushBlob F _) (ContinuousMap.ext hQ)
    · rw [SignedComplex.appendTuple_of_le _ _ h _ _ l (by omega),
        SignedComplex.appendTuple_of_le _ _ h' _ _ l (by omega),
        SignedComplex.appendTuple_of_le _ _ rfl _ _ _ (show q ≤ (l : ℕ) - p by omega)]
      simp only [pushBlob_pushBlob, Nat.sub_sub]
      exact congrArg (fun F => pushBlob F _) (ContinuousMap.ext hR)

end LocalRelations

end SystemOfFields

end BlobComplex

end
