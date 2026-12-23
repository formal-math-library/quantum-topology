/-
The labels of two disjoint balls are the sums of products of local relations.
-/
import Canon.Lemmas.ComplementaryLemmas.BlobComplex.RelationProducts

/-!
# The labels of two disjoint balls

Let `P` and `Q` be balls and `R` any manifold.  The fields that label the two blobs `P` and `Q` of
the manifold `P ⊔ Q ⊔ R` are the combinations with the given boundary value that restrict to a
local relation on `P` and on `Q`.  Over a field these are the sums of products of a local relation
on `P`, a local relation on `Q` and a field on `R`, which is how the source labels them.

## Main results

* `ComplementaryLemmas.PairLabels.blobLabels_pair`: the labels of two embedded balls.
* `ComplementaryLemmas.PairLabels.blobLabels_pair_eq_span`: over a field they are sums of products.
* `ComplementaryLemmas.PairLabels.gluedBlobLabels_pair_eq_span`: the same for balls kept with their
  parametrisations.
-/

open Set BlobComplex BlobComplex.SystemOfFields BlobComplex.SystemOfFields.LocalRelations
  QuantisationTheory.BlobPair ComplementaryLemmas.RelationProducts

universe w

noncomputable section

namespace ComplementaryLemmas.PairLabels

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [Field K] (U : S.LocalRelations K)

/-- The two balls `P` and `Q` as blobs of `P ⊔ Q ⊔ R`. -/
abbrev pairOfBlobs (P Q R : Manifold (n + 1)) : Fin 2 → Set (P.sum (Q.sum R)) :=
  ![range Sum.inl, range fun q => Sum.inr (Sum.inl q)]

/-- **The labels of two disjoint balls**: the combinations with the given boundary value that
restrict to a local relation on each of the two balls. -/
theorem blobLabels_pair {P Q : Manifold (n + 1)} (hP : P.IsBall) (hQ : Q.IsBall)
    (R : Manifold (n + 1)) (c : S.Field (P.sum (Q.sum R)).boundary) :
    U.blobLabels (P.sum (Q.sum R)) c (pairOfBlobs P Q R) =
      S.withBoundary K (P.sum (Q.sum R)) c ⊓
        (S.restrictionMem K U.rel hP (Homeomorph.refl (P.sum (Q.sum R))) ⊓
          S.restrictionMem K U.rel hQ (exchange P Q R)) := by
  have hdisj : ∀ i j, ¬ pairOfBlobs P Q R j ⊂ pairOfBlobs P Q R i := by
    obtain ⟨p, -⟩ := hP.exists_notMem_boundary
    obtain ⟨q, -⟩ := hQ.exists_notMem_boundary
    have h₁ : ¬ (range Sum.inl : Set (P.sum (Q.sum R))) ⊆ range fun q => Sum.inr (Sum.inl q) :=
      fun h => by
        obtain ⟨q, hq⟩ := h (mem_range_self p)
        exact Sum.inr_ne_inl hq
    have h₂ : ¬ (range fun q => Sum.inr (Sum.inl q) : Set (P.sum (Q.sum R))) ⊆ range Sum.inl :=
      fun h => by
        obtain ⟨p, hp⟩ := h (mem_range_self q)
        exact Sum.inl_ne_inr hp
    intro i j
    fin_cases i <;> fin_cases j
    exacts [fun h => h.ne rfl, fun h => h₂ h.subset, fun h => h₁ h.subset, fun h => h.ne rfl]
  refine le_antisymm (Submodule.span_le.2 ?_) fun x hx => Submodule.subset_span ?_
  · rintro x ⟨hc, -, M₀, h, y, -, -, rfl, htwig⟩
    refine ⟨hc, ?_, ?_⟩
    · obtain ⟨Z, A, R', d₁, d₂, e, hA, hat, hmem⟩ := htwig 0 fun j => hdisj 0 j
      rw [glueLinear_of_bind (S.glueAlong_stage hat.1), LinearMap.comp_apply]
      refine U.map_restrictionMem_le hA hP e (Homeomorph.refl (P.sum (Q.sum R))) d₂ (fun a => ?_)
        (Submodule.mem_map_of_mem hmem)
      exact hat.2.2.2.subset (mem_range_self a)
    · obtain ⟨Z, A, R', d₁, d₂, e, hA, hat, hmem⟩ := htwig 1 fun j => hdisj 1 j
      rw [glueLinear_of_bind (S.glueAlong_stage hat.1), LinearMap.comp_apply]
      refine U.map_restrictionMem_le hA hQ e (exchange P Q R) d₂ (fun a => ?_)
        (Submodule.mem_map_of_mem hmem)
      exact hat.2.2.2.subset (mem_range_self a)
  · obtain ⟨hc, h₁, h₂⟩ := hx
    have hid : S.glueLinear K (.homeo (Homeomorph.refl (P.sum (Q.sum R)))) x = x :=
      (Finsupp.lhom_ext fun a b => by
        simp [SystemOfFields.glueLinear, SystemOfFields.glueAlong_refl] :
        S.glueLinear K (.homeo (Homeomorph.refl (P.sum (Q.sum R)))) = LinearMap.id) ▸ rfl
    have hat₁ : IsBlobAt (.homeo (Homeomorph.refl (P.sum (Q.sum R)))) (pairOfBlobs P Q R 0)
        (.homeo (Homeomorph.refl _)) (.homeo (Homeomorph.refl _))
        (Homeomorph.refl (P.sum (Q.sum R))) := ⟨.here _, hP, Sum.inl_injective, rfl⟩
    have hat₂ : IsBlobAt (.homeo (Homeomorph.refl (P.sum (Q.sum R)))) (pairOfBlobs P Q R 1)
        (.homeo (Homeomorph.refl _)) (.homeo (Homeomorph.refl _)) (exchange P Q R) :=
      ⟨.here _, hQ, Sum.inr_injective.comp Sum.inl_injective, rfl⟩
    refine ⟨hc, ?_, P.sum (Q.sum R), .homeo (Homeomorph.refl _), x, fun i => ?_, fun _ _ => rfl,
      hid.symm, fun i _ => ?_⟩
    · obtain ⟨p, -⟩ := hP.exists_notMem_boundary
      have hne : pairOfBlobs P Q R 0 ≠ pairOfBlobs P Q R 1 := fun h => by
        obtain ⟨q, hq⟩ := h.subset (mem_range_self p)
        exact Sum.inr_ne_inl hq
      intro i j hij
      fin_cases i <;> fin_cases j
      exacts [rfl, absurd hij hne, absurd hij.symm hne, rfl]
    · fin_cases i
      exacts [⟨_, _, _, _, _, _, hat₁⟩, ⟨_, _, _, _, _, _, hat₂⟩]
    · fin_cases i
      exacts [⟨_, _, _, _, _, _, hP, hat₁, hid.symm ▸ h₁⟩,
        ⟨_, _, _, _, _, _, hQ, hat₂, hid.symm ▸ h₂⟩]

/-- A product of a local relation on `P`, a local relation on `Q` and a field on `R` has one
boundary value. -/
theorem exists_mem_withBoundary {P Q : Manifold (n + 1)} {hP : P.IsBall} {hQ : Q.IsBall}
    {R : Manifold (n + 1)} {x : S.LinearFields K (P.sum (Q.sum R))}
    (hx : x ∈ relationProducts U hP hQ R) :
    ∃ c, x ∈ S.withBoundary K (P.sum (Q.sum R)) c := by
  obtain ⟨b, b', r, u, hu, v, hv, rfl⟩ := hx
  have h : S.withField K r v = pairFields Q R v (Finsupp.single r 1) := LinearMap.congr_fun
    (Finsupp.lhom_ext fun q a => by
      rw [LinearMap.flip_apply, pairFields_single, mul_one]
      exact Finsupp.mapDomain_single :
      S.withField K r = (pairFields Q R).flip (Finsupp.single r 1)) v
  exact ⟨_, pairFields_mem_withBoundary (U.rel_le P hP b hu) (h ▸ pairFields_mem_withBoundary
    (U.rel_le Q hQ b' hv) (Finsupp.single_mem_supported K 1 (rfl : S.bd r = S.bd r)))⟩

/-- **Over a field the labels of two disjoint balls are the sums of products of local relations**:
the fields that label the blobs `P` and `Q` of `P ⊔ Q ⊔ R` are the sums of products of a local
relation on `P`, a local relation on `Q` and a field on `R`, with the given boundary value. -/
theorem blobLabels_pair_eq_span {P Q : Manifold (n + 1)} (hP : P.IsBall) (hQ : Q.IsBall)
    (R : Manifold (n + 1)) (c : S.Field (P.sum (Q.sum R)).boundary) :
    U.blobLabels (P.sum (Q.sum R)) c (pairOfBlobs P Q R) =
      Submodule.span K {x | x ∈ S.withBoundary K (P.sum (Q.sum R)) c ∧
        x ∈ relationProducts U hP hQ R} := by
  classical
  rw [blobLabels_pair U hP hQ R c, restrictionMem_inf_eq_span U hP hQ R]
  refine le_antisymm ?_ (Submodule.span_le.2 fun x hx => ⟨hx.1, Submodule.subset_span hx.2⟩)
  rintro x ⟨hc, hx⟩
  have key : ∀ x ∈ Submodule.span K (relationProducts U hP hQ R),
      Finsupp.filter (fun f => S.bd f = c) x ∈ Submodule.span K
        {x | x ∈ S.withBoundary K (P.sum (Q.sum R)) c ∧ x ∈ relationProducts U hP hQ R} := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨c', hc'⟩ := exists_mem_withBoundary U hx
      by_cases h : c' = c
      · subst h
        rw [(Finsupp.filter_eq_self_iff (fun f => S.bd f = c') x).2 fun f hf =>
          hc' (Finsupp.mem_support_iff.2 hf)]
        exact Submodule.subset_span ⟨hc', hx⟩
      · rw [(Finsupp.filter_eq_zero_iff _ _).2 fun f hf => by
          by_contra hne
          exact h ((hc' (Finsupp.mem_support_iff.2 hne)).symm.trans hf)]
        exact zero_mem _
    | zero => rw [Finsupp.filter_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [Finsupp.filter_add]; exact add_mem hx hy
    | smul a x _ hx => rw [Finsupp.filter_smul]; exact Submodule.smul_mem _ a hx
  have h := key x hx
  rwa [(Finsupp.filter_eq_self_iff (fun f => S.bd f = c) x).2 fun f hf =>
    hc (Finsupp.mem_support_iff.2 hf)] at h

/-- The two balls `P` and `Q` as blobs of `P ⊔ Q ⊔ R`, each with its parametrisations. -/
abbrev pairOfGluedBlobs (P Q R : Manifold (n + 1)) : Fin 2 → GluedBlob (P.sum (Q.sum R)) :=
  ![parametrisations (P := P) (M := P.sum (Q.sum R)) fun p => Sum.inl p,
    parametrisations (P := Q) (M := P.sum (Q.sum R)) fun q => Sum.inr (Sum.inl q)]

/-- The labels of two disjoint balls, kept with their parametrisations, are the combinations with
the given boundary value that restrict to a local relation on each of the two balls. -/
theorem gluedBlobLabels_pair {P Q : Manifold (n + 1)} (hP : P.IsBall) (hQ : Q.IsBall)
    (R : Manifold (n + 1)) (c : S.Field (P.sum (Q.sum R)).boundary) :
    U.gluedBlobLabels (P.sum (Q.sum R)) c (pairOfGluedBlobs P Q R) =
      S.withBoundary K (P.sum (Q.sum R)) c ⊓
        (S.restrictionMem K U.rel hP (Homeomorph.refl (P.sum (Q.sum R))) ⊓
          S.restrictionMem K U.rel hQ (exchange P Q R)) := by
  have hat₁ : IsGluedBlobAt (.homeo (Homeomorph.refl (P.sum (Q.sum R)))) (pairOfGluedBlobs P Q R 0)
      (.homeo (Homeomorph.refl _)) (.homeo (Homeomorph.refl _))
      (Homeomorph.refl (P.sum (Q.sum R))) := ⟨.here _, hP, rfl⟩
  have hat₂ : IsGluedBlobAt (.homeo (Homeomorph.refl (P.sum (Q.sum R)))) (pairOfGluedBlobs P Q R 1)
      (.homeo (Homeomorph.refl _)) (.homeo (Homeomorph.refl _)) (exchange P Q R) :=
    ⟨.here _, hQ, rfl⟩
  have hs₁ : blobSupport (pairOfGluedBlobs P Q R 0) = range Sum.inl := hat₁.blobSupport_eq
  have hs₂ : blobSupport (pairOfGluedBlobs P Q R 1) = range fun q => Sum.inr (Sum.inl q) :=
    hat₂.blobSupport_eq
  obtain ⟨p₀, -⟩ := hP.exists_notMem_boundary
  obtain ⟨q₀, -⟩ := hQ.exists_notMem_boundary
  have h₀₁ : ¬ blobSupport (pairOfGluedBlobs P Q R 0) ⊆ blobSupport (pairOfGluedBlobs P Q R 1) := by
    rw [hs₁, hs₂]
    intro h
    obtain ⟨q, hq⟩ := h (mem_range_self p₀)
    exact Sum.inr_ne_inl hq
  have h₁₀ : ¬ blobSupport (pairOfGluedBlobs P Q R 1) ⊆ blobSupport (pairOfGluedBlobs P Q R 0) := by
    rw [hs₁, hs₂]
    intro h
    obtain ⟨p, hp⟩ := h (mem_range_self q₀)
    exact Sum.inl_ne_inr hp
  refine le_antisymm (Submodule.span_le.2 ?_) fun x hx => Submodule.subset_span ?_
  · rintro x ⟨hc, -, M₀, h, y, -, -, rfl, htwig⟩
    refine ⟨hc, ?_, ?_⟩
    · obtain ⟨Z, A, R', d₁, d₂, e, hA, hat, hmem⟩ := htwig 0 fun j => by
        fin_cases j
        exacts [fun h => h.ne rfl, fun h => h₁₀ h.subset]
      rw [glueLinear_of_bind (S.glueAlong_stage hat.1), LinearMap.comp_apply]
      refine U.map_restrictionMem_le hA hP e (Homeomorph.refl (P.sum (Q.sum R))) d₂ (fun a => ?_)
        (Submodule.mem_map_of_mem hmem)
      exact hs₁.subset (hat.blobSupport_eq.symm.subset (mem_range_self a))
    · obtain ⟨Z, A, R', d₁, d₂, e, hA, hat, hmem⟩ := htwig 1 fun j => by
        fin_cases j
        exacts [fun h => h₀₁ h.subset, fun h => h.ne rfl]
      rw [glueLinear_of_bind (S.glueAlong_stage hat.1), LinearMap.comp_apply]
      refine U.map_restrictionMem_le hA hQ e (exchange P Q R) d₂ (fun a => ?_)
        (Submodule.mem_map_of_mem hmem)
      exact hs₂.subset (hat.blobSupport_eq.symm.subset (mem_range_self a))
  · obtain ⟨hc, h₁, h₂⟩ := hx
    have hid : S.glueLinear K (.homeo (Homeomorph.refl (P.sum (Q.sum R)))) x = x :=
      (Finsupp.lhom_ext fun a b => by
        simp [SystemOfFields.glueLinear, SystemOfFields.glueAlong_refl] :
        S.glueLinear K (.homeo (Homeomorph.refl (P.sum (Q.sum R)))) = LinearMap.id) ▸ rfl
    refine ⟨hc, ?_, P.sum (Q.sum R), .homeo (Homeomorph.refl _), x, fun i => ?_, fun _ _ => rfl,
      hid.symm, fun i _ => ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j
      exacts [rfl, absurd (congrArg blobSupport hij).subset h₀₁,
        absurd (congrArg blobSupport hij).subset h₁₀, rfl]
    · fin_cases i
      exacts [⟨_, _, _, _, _, _, hat₁⟩, ⟨_, _, _, _, _, _, hat₂⟩]
    · fin_cases i
      exacts [⟨_, _, _, _, _, _, hP, hat₁, hid.symm ▸ h₁⟩,
        ⟨_, _, _, _, _, _, hQ, hat₂, hid.symm ▸ h₂⟩]

/-- **Over a field the labels of two disjoint balls, kept with their parametrisations, are the sums
of products of local relations**: sums of products of a local relation on `P`, a local relation on
`Q` and a field on `R`, with the given boundary value. -/
theorem gluedBlobLabels_pair_eq_span {P Q : Manifold (n + 1)} (hP : P.IsBall) (hQ : Q.IsBall)
    (R : Manifold (n + 1)) (c : S.Field (P.sum (Q.sum R)).boundary) :
    U.gluedBlobLabels (P.sum (Q.sum R)) c (pairOfGluedBlobs P Q R) =
      Submodule.span K {x | x ∈ S.withBoundary K (P.sum (Q.sum R)) c ∧
        x ∈ relationProducts U hP hQ R} :=
  (gluedBlobLabels_pair U hP hQ R c).trans
    ((blobLabels_pair U hP hQ R c).symm.trans (blobLabels_pair_eq_span U hP hQ R c))

end ComplementaryLemmas.PairLabels

end
