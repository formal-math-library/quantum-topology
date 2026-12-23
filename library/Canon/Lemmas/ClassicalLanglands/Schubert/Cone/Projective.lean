/-
The points of projective space: dimension and the induction for strata cut out by forms.
-/
import Canon.Lemmas.ClassicalLanglands.Schubert.Cone.Cone
import Canon.Lemmas.ClassicalLanglands.Schubert.Cone.Induction
import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
# Dimension in projective space

The points of projective space carry the topology whose closed sets are the closed cones.  A
non-empty open piece of an irreducible closed set has the dimension of its cone less one, and so
strata whose boundaries are cut out by forms have pure dimension.

## Main definitions

* `AffineVariety.projectiveTopology`: the Zariski topology on the points of projective space.
* `AffineVariety.projDim`: the dimension of a projective set from that of its cone.

## Main results

* `AffineVariety.topologicalKrullDim_inter_eq_projDim`: the dimension of an open piece.
* `AffineVariety.topologicalKrullDim_stratum_component`: the induction for strata cut out by
  forms.
-/

open MvPolynomial TopologicalSpace Topology

namespace AffineVariety

variable {k : Type*} [Field k] {σ : Type*}

attribute [local instance] zariskiTopology

variable (k σ) in
/-- The Zariski topology on the points of projective space, coinduced from the non-zero
vectors. -/
@[instance_reducible]
def projectiveTopology : TopologicalSpace (Projectivization k (σ → k)) :=
  TopologicalSpace.coinduced (Projectivization.mk' k) inferInstance

attribute [local instance] projectiveTopology

/-- The vectors over a projective set, with the origin. -/
def coneOver (S : Set (Projectivization k (σ → k))) : Set (σ → k) :=
  {v | ∀ h : v ≠ 0, Projectivization.mk k v h ∈ S}

/-- The points of a cone. -/
def pointsOf (C : Set (σ → k)) : Set (Projectivization k (σ → k)) := {p | p.rep ∈ C}

/-- The common zero of a form in projective space. -/
def formZeros (f : MvPolynomial σ k) : Set (Projectivization k (σ → k)) :=
  {p | eval p.rep f = 0}

/-- The origin lies in every cone over a projective set. -/
theorem zero_mem_coneOver (S : Set (Projectivization k (σ → k))) : 0 ∈ coneOver S :=
  fun h => absurd rfl h

/-- The cone over a projective set is a cone. -/
theorem isCone_coneOver (S : Set (Projectivization k (σ → k))) : IsCone (coneOver S) := by
  intro t v hv h
  have hv0 : v ≠ 0 := fun he => h (by simp [he])
  rw [(Projectivization.mk_eq_mk_iff' k (t • v) v h hv0).2 ⟨t, rfl⟩]
  exact hv hv0

/-- A non-zero vector lies in the cone exactly when its point lies in the set. -/
theorem mem_coneOver_iff {S : Set (Projectivization k (σ → k))} {v : σ → k} (h : v ≠ 0) :
    v ∈ coneOver S ↔ Projectivization.mk k v h ∈ S :=
  ⟨fun hv => hv h, fun hv _ => hv⟩

/-- The representative of a point lies in the cone exactly when the point lies in the set. -/
theorem rep_mem_coneOver_iff {S : Set (Projectivization k (σ → k))}
    {p : Projectivization k (σ → k)} : p.rep ∈ coneOver S ↔ p ∈ S := by
  rw [mem_coneOver_iff p.rep_nonzero, p.mk_rep]

/-- Inclusions of projective sets are inclusions of their cones. -/
theorem coneOver_subset_iff {S T : Set (Projectivization k (σ → k))} :
    coneOver S ⊆ coneOver T ↔ S ⊆ T :=
  ⟨fun h _ hp => rep_mem_coneOver_iff.1 (h (rep_mem_coneOver_iff.2 hp)),
    fun h _ hv h0 => h (hv h0)⟩

/-- Strict inclusions of projective sets are strict inclusions of their cones. -/
theorem coneOver_ssubset {S T : Set (Projectivization k (σ → k))} (h : S ⊂ T) :
    coneOver S ⊂ coneOver T :=
  ⟨coneOver_subset_iff.2 h.1, fun hle => h.2 (coneOver_subset_iff.1 hle)⟩

/-- A non-zero multiple of a vector lies in a cone exactly when the vector does. -/
theorem IsCone.mk_rep_mem_iff {C : Set (σ → k)} (hC : IsCone C) {v : σ → k} (h : v ≠ 0) :
    (Projectivization.mk k v h).rep ∈ C ↔ v ∈ C := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep k v h
  refine ⟨fun hv => ?_, fun hv => ha ▸ hC a v hv⟩
  have := hC ((a⁻¹ : kˣ) : k) _ hv
  rwa [← ha, ← Units.smul_def, inv_smul_smul] at this

/-- The cone over the points of a cone is the cone with the origin. -/
theorem IsCone.coneOver_pointsOf {C : Set (σ → k)} (hC : IsCone C) (h0 : 0 ∈ C) :
    coneOver (pointsOf C) = C := by
  ext v
  rcases eq_or_ne v 0 with rfl | hv
  · exact iff_of_true (zero_mem_coneOver _) h0
  · rw [mem_coneOver_iff hv]
    exact hC.mk_rep_mem_iff hv

/-- A projective set is closed exactly when its cone is. -/
theorem isClosed_iff_coneOver {S : Set (Projectivization k (σ → k))} :
    IsClosed S ↔ IsClosed (coneOver S) := by
  have := t1Space (k := k) (σ := σ)
  have hpre : Projectivization.mk' k ⁻¹' S =
      (Subtype.val ⁻¹' coneOver S : Set {v : σ → k // v ≠ 0}) := Set.ext fun v => by
    rw [Set.mem_preimage, Set.mem_preimage, mem_coneOver_iff v.2, Projectivization.mk'_eq_mk]
  rw [isClosed_coinduced, hpre]
  refine ⟨fun h => ?_, fun h => h.preimage continuous_subtype_val⟩
  obtain ⟨K, hK, hKeq⟩ := isClosed_induced_iff.1 h
  have heq : coneOver S = K ∪ {0} := by
    ext v
    rcases eq_or_ne v 0 with rfl | hv
    · exact iff_of_true (zero_mem_coneOver _) (Or.inr rfl)
    · have := Set.ext_iff.1 hKeq ⟨v, hv⟩
      simpa [hv] using this.symm
  exact heq ▸ hK.union isClosed_singleton

/-- The points of a closed cone are closed. -/
theorem isClosed_pointsOf {C : Set (σ → k)} (hCc : IsClosed C) (hC : IsCone C) :
    IsClosed (pointsOf C) := by
  rw [isClosed_iff_coneOver]
  rcases C.eq_empty_or_nonempty with rfl | hne
  · have := t1Space (k := k) (σ := σ)
    have h : coneOver (pointsOf (∅ : Set (σ → k))) = {0} := Set.ext fun v =>
      ⟨fun hv => by_contra fun h => hv h, fun hv => by
        rw [Set.mem_singleton_iff.1 hv]; exact zero_mem_coneOver _⟩
    exact h ▸ isClosed_singleton
  · rwa [hC.coneOver_pointsOf (hC.zero_mem hne)]

/-- The cone over the zeros of a form of positive degree is its affine zero set. -/
theorem coneOver_formZeros {f : MvPolynomial σ k} {e : ℕ} (hf : f.IsHomogeneous e) (he : 0 < e) :
    coneOver (formZeros f) = {v | eval v f = 0} :=
  (isCone_setOf_eval_eq_zero hf).coneOver_pointsOf <| by
    simpa [zero_pow he.ne'] using eval_smul_of_isHomogeneous hf 0 (0 : σ → k)

/-- The zeros of a form are closed. -/
theorem isClosed_formZeros {f : MvPolynomial σ k} {e : ℕ} (hf : f.IsHomogeneous e) :
    IsClosed (formZeros f) :=
  isClosed_pointsOf (isClosed_setOf_eval_eq_zero f) (isCone_setOf_eval_eq_zero hf)

/-- Points of projective space are closed. -/
theorem t1Space_projective [Finite σ] : T1Space (Projectivization k (σ → k)) := ⟨fun p => by
  have h := isClosed_pointsOf (isClosed_span_singleton p.rep)
    fun t x hx => Submodule.smul_mem _ t hx
  convert h using 1
  ext q
  rw [Set.mem_singleton_iff, pointsOf, Set.mem_ofPred_eq, SetLike.mem_coe,
    Submodule.mem_span_singleton]
  refine ⟨fun h => ⟨1, by rw [h, one_smul]⟩, fun ⟨a, ha⟩ => ?_⟩
  rw [← q.mk_rep, ← p.mk_rep, Projectivization.mk_eq_mk_iff']
  exact ⟨a, ha⟩⟩

/-- A trace of an irreducible set on an open set is irreducible if it is non-empty. -/
theorem isIrreducible_inter_of_isOpen {X : Type*} [TopologicalSpace X] {C U : Set X}
    (hC : IsIrreducible C) (hU : IsOpen U) (h : (C ∩ U).Nonempty) : IsIrreducible (C ∩ U) := by
  refine ⟨h, fun u v hu hv ⟨a, ⟨haC, haU⟩, hau⟩ ⟨b, ⟨hbC, hbU⟩, hbv⟩ => ?_⟩
  obtain ⟨z, hzC, hz⟩ := hC.2 (u ∩ U) (v ∩ U) (hu.inter hU) (hv.inter hU) ⟨a, haC, hau, haU⟩
    ⟨b, hbC, hbv, hbU⟩
  exact ⟨z, ⟨hzC, hz.1.2⟩, hz.1.1, hz.2.1⟩

/-- The points of an irreducible closed cone other than the origin are irreducible. -/
theorem isIrreducible_pointsOf {C : Set (σ → k)} (hCi : IsIrreducible C)
    (hC : IsCone C) {x : σ → k} (hx : x ∈ C) (hx0 : x ≠ 0) : IsIrreducible (pointsOf C) := by
  have := t1Space (k := k) (σ := σ)
  have h := isIrreducible_preimage_val (S := {v : σ → k | v ≠ 0}) (C := C)
    (isIrreducible_inter_of_isOpen hCi isOpen_compl_singleton ⟨x, hx, hx0⟩)
  have himg : pointsOf C = Projectivization.mk' k '' (Subtype.val ⁻¹' C) := by
    ext p
    refine ⟨fun hp => ⟨⟨p.rep, p.rep_nonzero⟩, hp, p.mk_rep⟩, ?_⟩
    rintro ⟨⟨v, hv⟩, hvC, rfl⟩
    exact (hC.mk_rep_mem_iff hv).2 hvC
  rw [himg]
  exact h.image _ continuous_coinduced_rng.continuousOn

/-- Projective space is Noetherian. -/
theorem noetherianSpace_projective [Finite σ] :
    NoetherianSpace (Projectivization k (σ → k)) := by
  have := noetherianSpace (k := k) (σ := σ)
  have : NoetherianSpace {v : σ → k // v ≠ 0} := Topology.IsInducing.subtypeVal.noetherianSpace
  exact noetherianSpace_of_surjective (Projectivization.mk' k) continuous_coinduced_rng
    fun p => ⟨⟨p.rep, p.rep_nonzero⟩, p.mk_rep⟩

variable [IsAlgClosed k] [Finite σ]

/-- The cone over an irreducible closed projective set is irreducible. -/
theorem isIrreducible_coneOver {S : Set (Projectivization k (σ → k))} (hSc : IsClosed S)
    (hSi : IsIrreducible S) : IsIrreducible (coneOver S) := by
  classical
  have := noetherianSpace (k := k) (σ := σ)
  have hcl := isClosed_iff_coneOver.1 hSc
  obtain ⟨F, hFfin, hFc, hFi, hF⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hcl
  choose! G hGc hGi hGcone hEG hG using fun E (hE : E ∈ F) =>
    exists_isCone_superset hcl (isCone_coneOver S) (hFi E hE) (hF ▸ Set.subset_sUnion_of_mem hE)
  obtain ⟨T, hT, hST⟩ := isIrreducible_iff_sUnion_isClosed.1 hSi
    (hFfin.toFinset.image fun E => pointsOf (G E)) (by
      simp only [Finset.mem_image, Set.Finite.mem_toFinset]
      rintro _ ⟨E, hE, rfl⟩
      exact isClosed_pointsOf (hGc E hE) (hGcone E hE)) fun p hp => by
    obtain ⟨E, hE, hpE⟩ := hF.subset (rep_mem_coneOver_iff.2 hp)
    exact ⟨_, Finset.mem_image.2 ⟨E, hFfin.mem_toFinset.2 hE, rfl⟩, hEG E hE hpE⟩
  obtain ⟨E, hE, rfl⟩ := Finset.mem_image.1 hT
  rw [Set.Finite.mem_toFinset] at hE
  have hle := coneOver_subset_iff.2 hST
  rw [(hGcone E hE).coneOver_pointsOf ((hGcone E hE).zero_mem (hGi E hE).nonempty)] at hle
  rw [Set.Subset.antisymm hle (hG E hE)]
  exact hGi E hE

/-- The dimension of a projective set, as that of its cone less one. -/
noncomputable def projDim (S : Set (Projectivization k (σ → k))) : ℕ := dimNat (coneOver S) - 1

/-- The cone over a non-empty irreducible closed set has one dimension more. -/
theorem dimNat_coneOver {S : Set (Projectivization k (σ → k))} (hSc : IsClosed S)
    (hSi : IsIrreducible S) : dimNat (coneOver S) = projDim S + 1 := by
  obtain ⟨p, hp⟩ := hSi.nonempty
  have := one_le_dimNat (isClosed_iff_coneOver.1 hSc) (isIrreducible_coneOver hSc hSi)
    (isCone_coneOver S) (rep_mem_coneOver_iff.2 hp) p.rep_nonzero
  rw [projDim]
  omega

/-- A non-empty open piece of an irreducible closed projective set has its dimension. -/
theorem topologicalKrullDim_inter_eq_projDim {S U : Set (Projectivization k (σ → k))}
    (hSc : IsClosed S) (hSi : IsIrreducible S) (hU : IsOpen U) (h : (S ∩ U).Nonempty) :
    topologicalKrullDim ↥(S ∩ U) = projDim S := by
  refine le_antisymm (iSup_le fun s => ?_) ?_
  · let cl : IrreducibleCloseds ↥(S ∩ U) → IrreducibleCloseds (Projectivization k (σ → k)) :=
      IrreducibleCloseds.map Subtype.val continuous_subtype_val
    have hclS : ∀ W, (cl W : Set (Projectivization k (σ → k))) ⊆ S := fun W =>
      closure_minimal ((Subtype.coe_image_subset _ _).trans Set.inter_subset_left) hSc
    have hmono : StrictMono fun W =>
        dimNat (coneOver (cl W : Set (Projectivization k (σ → k)))) := fun W W' hW =>
      dimNat_lt (isClosed_iff_coneOver.1 (cl W).isClosed)
        (isIrreducible_coneOver (cl W).isClosed (cl W).isIrreducible)
        (isClosed_iff_coneOver.1 (cl W').isClosed)
        (isIrreducible_coneOver (cl W').isClosed (cl W').isIrreducible)
        (coneOver_ssubset (SetLike.coe_ssubset_coe.2
          (IrreducibleCloseds.map_strictMono_of_isInducing IsInducing.subtypeVal hW)))
    have h1 := LTSeries.head_add_length_le_nat (s.map _ hmono)
    rw [LTSeries.map_length, LTSeries.head_map, LTSeries.last_map,
      dimNat_coneOver (cl _).isClosed (cl _).isIrreducible] at h1
    have h2 := dimNat_mono (isClosed_iff_coneOver.1 (cl s.last).isClosed)
      (isIrreducible_coneOver (cl s.last).isClosed (cl s.last).isIrreducible)
      (isClosed_iff_coneOver.1 hSc) (isIrreducible_coneOver hSc hSi)
      (coneOver_subset_iff.2 (hclS s.last))
    rw [dimNat_coneOver hSc hSi] at h2
    exact_mod_cast (show s.length ≤ projDim S by omega)
  · obtain ⟨p, hpS, hpU⟩ := h
    obtain ⟨t, ht, -, hprop⟩ := exists_series_isCone (isClosed_iff_coneOver.1 hSc)
      (isIrreducible_coneOver hSc hSi) (isCone_coneOver S) (dimNat_coneOver hSc hSi)
      (rep_mem_coneOver_iff.2 hpS)
    have hne : ∀ i, (pointsOf (t i : Set (σ → k)) ∩ U).Nonempty := fun i => ⟨p, (hprop i).1, hpU⟩
    have hirr : ∀ i, IsIrreducible (pointsOf (t i : Set (σ → k))) := fun i =>
      isIrreducible_pointsOf (t i).isIrreducible (hprop i).2.1 (hprop i).1 p.rep_nonzero
    have hsub : ∀ i, pointsOf (t i : Set (σ → k)) ⊆ S := fun i =>
      fun q hq => rep_mem_coneOver_iff.1 ((hprop i).2.2 hq)
    let W : Fin (t.length + 1) → IrreducibleCloseds ↥(S ∩ U) := fun i =>
      ⟨Subtype.val ⁻¹' pointsOf (t i : Set (σ → k)), isIrreducible_preimage_val (by
        rw [show pointsOf (t i : Set (σ → k)) ∩ (S ∩ U) = pointsOf (t i : Set (σ → k)) ∩ U by
          rw [← Set.inter_assoc, Set.inter_eq_left.2 (hsub i)]]
        exact isIrreducible_inter_of_isOpen (hirr i) hU (hne i)),
        (isClosed_pointsOf (t i).isClosed (hprop i).2.1).preimage continuous_subtype_val⟩
    have hW : StrictMono W := fun i j hij => by
      refine lt_of_le_of_ne (fun q hq => (t.strictMono hij).le hq) fun he => ?_
      have he' : pointsOf (t i : Set (σ → k)) ∩ U = pointsOf (t j : Set (σ → k)) ∩ U := by
        ext q
        have key := fun hq : q ∈ S ∩ U => Set.ext_iff.1
          (congrArg (fun V : IrreducibleCloseds ↥(S ∩ U) => (V : Set ↥(S ∩ U))) he) ⟨q, hq⟩
        exact ⟨fun hq => ⟨(key ⟨hsub i hq.1, hq.2⟩).1 hq.1, hq.2⟩,
          fun hq => ⟨(key ⟨hsub j hq.1, hq.2⟩).2 hq.1, hq.2⟩⟩
      have hji : pointsOf (t j : Set (σ → k)) ⊆ pointsOf (t i : Set (σ → k)) :=
        (subset_closure_inter_of_isPreirreducible_of_isOpen (hirr j).2 hU (hne j)).trans
          (closure_minimal (he' ▸ Set.inter_subset_left)
            (isClosed_pointsOf (t i).isClosed (hprop i).2.1))
      refine not_lt_of_ge ?_ (t.strictMono hij)
      show (t j : Set (σ → k)) ⊆ t i
      rw [← (hprop j).2.1.coneOver_pointsOf ((hprop j).2.1.zero_mem (t j).isIrreducible.nonempty),
        ← (hprop i).2.1.coneOver_pointsOf ((hprop i).2.1.zero_mem (t i).isIrreducible.nonempty)]
      exact coneOver_subset_iff.2 hji
    exact le_iSup_of_le (LTSeries.mk t.length W hW) (le_of_eq (congrArg _ ht.symm))

/-- The dimension of a point of affine space is zero. -/
theorem dimNat_singleton_zero : dimNat ({0} : Set (σ → k)) = 0 := by
  have := t1Space (k := k) (σ := σ)
  have h := dimNat_closure_range_le (τ := Fin 0) fun _ : σ => (0 : MvPolynomial (Fin 0) k)
  rw [Nat.card_fin, show (Set.range fun (x : Fin 0 → k) (_ : σ) => eval x
    (0 : MvPolynomial (Fin 0) k)) = {0} from by ext; simp [_root_.funext_iff],
    isClosed_singleton.closure_eq] at h
  omega

/-- A form cuts an irreducible closed projective set in sets of dimension at least one less. -/
theorem exists_superset_projDim_le {C D : Set (Projectivization k (σ → k))} (hCc : IsClosed C)
    (hCi : IsIrreducible C) {f : MvPolynomial σ k} {e : ℕ} (hf : f.IsHomogeneous e) (he : 0 < e)
    (hDc : IsClosed D) (hDi : IsIrreducible D) (hD : D ⊆ C ∩ formZeros f) :
    ∃ E, IsClosed E ∧ IsIrreducible E ∧ D ⊆ E ∧ E ⊆ C ∩ formZeros f ∧
      projDim C ≤ projDim E + 1 := by
  obtain ⟨E, hEc, hEi, hEcone, hDE, hE, hdim⟩ := exists_isCone_superset_dimNat_le
    (isClosed_iff_coneOver.1 hCc) (isIrreducible_coneOver hCc hCi) (isCone_coneOver C) hf
    (isIrreducible_coneOver hDc hDi) (coneOver_subset_iff.2 (hD.trans Set.inter_subset_left))
    (fun x hx => (coneOver_formZeros hf he).subset
      (coneOver_subset_iff.2 (hD.trans Set.inter_subset_right) hx))
  obtain ⟨p, hp⟩ := hDi.nonempty
  have hpE : p.rep ∈ E := hDE (rep_mem_coneOver_iff.2 hp)
  refine ⟨pointsOf E, isClosed_pointsOf hEc hEcone,
    isIrreducible_pointsOf hEi hEcone hpE p.rep_nonzero,
    fun q hq => hDE (rep_mem_coneOver_iff.2 hq),
    fun q hq => ⟨rep_mem_coneOver_iff.1 (hE hq).1, (hE hq).2⟩, ?_⟩
  have := one_le_dimNat hEc hEi hEcone hpE p.rep_nonzero
  rw [projDim, projDim, hEcone.coneOver_pointsOf (hEcone.zero_mem ⟨_, hpE⟩)]
  omega

/-- A form of positive degree has a zero on a projective set of positive dimension. -/
theorem inter_formZeros_nonempty {C : Set (Projectivization k (σ → k))} (hCc : IsClosed C)
    (hCi : IsIrreducible C) {f : MvPolynomial σ k} {e : ℕ} (hf : f.IsHomogeneous e) (he : 0 < e)
    (hdim : 0 < projDim C) : (C ∩ formZeros f).Nonempty := by
  have := t1Space (k := k) (σ := σ)
  obtain ⟨E, hEc, hEi, hEcone, -, hE, hle⟩ := exists_isCone_superset_dimNat_le
    (isClosed_iff_coneOver.1 hCc) (isIrreducible_coneOver hCc hCi) (isCone_coneOver C) hf
    (D := {0}) isIrreducible_singleton (Set.singleton_subset_iff.2 (zero_mem_coneOver C)) (by
      rintro x rfl
      simpa [zero_pow he.ne'] using eval_smul_of_isHomogeneous hf 0 (0 : σ → k))
  by_contra h
  have hE0 : E ⊆ {0} := fun v hv => by
    by_contra hv0
    refine h ⟨_, (mem_coneOver_iff hv0).1 (hE hv).1, ?_⟩
    exact (mem_coneOver_iff hv0).1 ((coneOver_formZeros hf he).superset (hE hv).2)
  have := dimNat_mono hEc hEi isClosed_singleton isIrreducible_singleton hE0
  rw [dimNat_singleton_zero] at this
  have := dimNat_coneOver hCc hCi
  omega

/-- **Strata cut out by forms.**  An irreducible closed projective set is the disjoint union of
finitely many strata, and on the closure of each a form vanishes exactly off the stratum, where
only deeper strata are met.  Then every component of a stratum of depth `h` has dimension
`dim - h`. -/
theorem topologicalKrullDim_stratum_component {J : Type*} [Finite J]
    (stratum : J → Set (Projectivization k (σ → k))) (depth : J → ℕ)
    (hdisj : Pairwise fun a b => Disjoint (stratum a) (stratum b))
    (hclosed : IsClosed (⋃ a, stratum a)) (hirr : IsIrreducible (⋃ a, stratum a))
    (hdepth : ∀ a, depth a ≤ projDim (⋃ a, stratum a))
    (hbdry : ∀ a, closure (stratum a) \ stratum a ⊆ ⋃ (b) (_ : depth a < depth b), stratum b)
    (hform : ∀ a, ∃ (e : ℕ) (f : MvPolynomial σ k), 0 < e ∧ f.IsHomogeneous e ∧
      ∀ p ∈ closure (stratum a), (p ∈ formZeros f ↔ p ∉ stratum a))
    (a : J) {C : Set (stratum a)} (hC : C ∈ irreducibleComponents (stratum a)) :
    topologicalKrullDim C = ((projDim (⋃ a, stratum a) - depth a : ℕ) : WithBot ℕ∞) := by
  have := noetherianSpace_projective (k := k) (σ := σ)
  choose e f he hf hfz using hform
  let P : ClassicalLanglands.Schubert.Stratification (Projectivization k (σ → k)) J :=
    { stratum := stratum
      depth := depth
      dim := projDim
      pairwise_disjoint := hdisj
      isClosed_iUnion := hclosed
      isIrreducible_iUnion := hirr
      depth_le := hdepth
      closure_diff_subset := hbdry
      not_subset_stratum := fun a C hCc hCi hCa hpos hsub => by
        obtain ⟨p, hpC, hpf⟩ := inter_formZeros_nonempty hCc hCi (hf a) (he a) hpos
        exact (hfz a p (hCa hpC)).1 hpf (hsub hpC)
      cut := fun a C D hCc hCi hCa _ hDc hDi hD => by
        obtain ⟨E, hEc, hEi, hDE, hE, hdim⟩ := exists_superset_projDim_le hCc hCi (hf a) (he a)
          hDc hDi fun p hp => ⟨(hD hp).1, (hfz a p (hCa (hD hp).1)).2 (hD hp).2⟩
        exact ⟨E, hEc, hEi, hDE,
          fun p hp => ⟨(hE hp).1, (hfz a p (hCa (hE hp).1)).1 (hE hp).2⟩, hdim⟩ }
  exact P.topologicalKrullDim_component
    (fun C U hCc hCi _ hU hne => topologicalKrullDim_inter_eq_projDim hCc hCi hU hne) a hC

end AffineVariety
