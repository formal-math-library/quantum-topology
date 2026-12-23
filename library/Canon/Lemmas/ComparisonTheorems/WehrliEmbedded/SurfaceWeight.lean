/-
The weights of the components of an embedded surface.
-/
import Canon.Lemmas.BarNatan.DegreeEuler
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.EulerMeasureStack
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.NeckPieces
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.PiecesComp
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.StackPieces
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.SurfacePieces
import Canon.Lemmas.SingularHomology.EulerParts
import Canon.Lemmas.Surface.TypeEuler

/-!
# The weights of the components of an embedded surface

The weight of a component of a surface in the solid cylinder is its Euler characteristic minus half
the number of its boundary points.  The Euler characteristics and the numbers of boundary points of
the components that lie on one component of a bigger surface are those of a part of it.

## Main results

* `ComparisonTheorems.WehrliEmbedded.Pieces.AreComponents.two_mul_weight`: the weight of a component.
* `ComparisonTheorems.WehrliEmbedded.Pieces.sum_pointCount_ports`: numbers of boundary points add up.
* `ComparisonTheorems.WehrliEmbedded.eulerCharacteristic_part`: Euler characteristics add up.
-/

open Set Metric Topology AlgebraicTopology BarNatan BarNatan.Cobordism BarNatan.CylinderCobordism
  BarNatan.EmbeddedCob3 FurtherNotions

noncomputable section

namespace ComparisonTheorems.WehrliEmbedded

variable {k : ℕ} {X Y : Smoothing k} {p : Fin k → ℂ} {γ : X.Loop → Set ℂ} {γ' : Y.Loop → Set ℂ}
  {T T' : Set ℂ} {S D : Set (ℂ × ℝ)} {I : Type*}

/-- A part of a smooth curve in the disc that is open and closed in it is a smooth curve. -/
theorem isSmoothing_inter {B Γ : Set ℂ} (hT : IsSmoothing B T) (hΓ : Γ ⊆ T) (hc : IsClosed Γ)
    (hc' : IsClosed (T \ Γ)) : IsSmoothing (B ∩ Γ) Γ := by
  obtain ⟨hB, hcomp, hT1, hneat, hTB⟩ := hT
  refine ⟨hB.inter_of_left _, hcomp.of_isClosed_subset hc hΓ, hΓ.trans hT1, fun z hz => ?_, ?_⟩
  · obtain ⟨U, g, hU, hzU, hg, hdg, hTU⟩ := hneat z (hΓ hz)
    refine ⟨U ∩ (T \ Γ)ᶜ, g, hU.inter hc'.isOpen_compl, ⟨hzU, fun h => h.2 hz⟩, hg,
      fun x hx => hdg x hx.1, ?_⟩
    ext x
    have h1 := Set.ext_iff.1 hTU x
    have h2 := @hΓ x
    simp only [mem_inter_iff, mem_ofPred_eq, mem_compl_iff, mem_sdiff] at h1 ⊢
    tauto
  · rw [← hTB, inter_right_comm, inter_eq_right.2 hΓ]

/-- The Euler characteristic of a finite union of disjoint closed sets is the sum of theirs. -/
theorem eulerCharacteristic_iUnion {E : Type} [TopologicalSpace E] {ι : Type*} [Fintype ι]
    {A : ι → Set E} (hA : ∀ i, IsClosed (A i)) (hd : Pairwise (Function.onFun Disjoint A))
    (h : ∀ i, ∃ N, IsHomologyFinite (A i) N) : (∃ N, IsHomologyFinite ↥(⋃ i, A i) N) ∧
      eulerCharacteristic ↥(⋃ i, A i) = ∑ i, eulerCharacteristic (A i) := by
  classical
  choose N hN using h
  have hsub : ∀ i, A i ⊆ ⋃ i, A i := subset_iUnion A
  let e : ∀ i, ↥(Subtype.val ⁻¹' A i : Set ↥(⋃ i, A i)) ≃ₜ A i := fun i =>
    SingularHomology.subspaceHomeomorph _ (hsub i) fun x => Iff.rfl
  have hcov : ⋃ i ∈ Finset.univ, (Subtype.val ⁻¹' A i : Set ↥(⋃ i, A i)) = univ :=
    eq_univ_of_forall fun x => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 x.2
      exact mem_iUnion₂.2 ⟨i, Finset.mem_univ i, hi⟩
  have ho : ∀ i, IsOpen (Subtype.val ⁻¹' A i : Set ↥(⋃ i, A i)) := fun i => by
    have h1 : (Subtype.val ⁻¹' A i : Set ↥(⋃ i, A i))ᶜ =
        ⋃ j ∈ {j | j ≠ i}, (Subtype.val ⁻¹' A j : Set ↥(⋃ i, A i)) := by
      ext x
      simp only [mem_compl_iff, mem_preimage, mem_iUnion, exists_prop]
      constructor
      · intro hx
        obtain ⟨j, hj⟩ := mem_iUnion.1 x.2
        exact ⟨j, fun h => hx (h ▸ hj), hj⟩
      · rintro ⟨j, hj, hx⟩ hx'
        exact (hd hj).le_bot ⟨hx, hx'⟩
    rw [← isClosed_compl_iff, h1]
    exact (toFinite _).isClosed_biUnion fun j _ => (hA j).preimage continuous_subtype_val
  obtain ⟨N', -, h1, h2⟩ := exists_isHomologyFinite_of_parts _ ho
    (fun i j hij => (hd hij).preimage _) Finset.univ (N := ∑ i, N i) fun i _ =>
      ((hN i).of_homeomorph (e i).symm).mono (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i))
  rw [hcov] at h1 h2
  refine ⟨⟨N', h1.of_homeomorph (Homeomorph.Set.univ _)⟩, ?_⟩
  rw [← eulerCharacteristic_eq_of_homeomorph (Homeomorph.Set.univ _), h2]
  exact Finset.sum_congr rfl fun i _ => eulerCharacteristic_eq_of_homeomorph (e i)

/-- A piece has an even number of boundary points. -/
theorem Pieces.even_pointCount_ports [Fintype I] (P : Pieces X Y I) (i : I) :
    Even (pointCount (P.ports i)) := by
  by_cases h : i ∈ range P.piece
  · obtain ⟨x, rfl⟩ := h
    rw [← P.cls_record]
    exact P.record.toCobordism.even_pointCount_cls x
  · have h1 : P.ports i = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => h ⟨x, P.mem_ports.1 hx⟩
    simp [h1, pointCount]

/-- The weight of a component is its Euler characteristic minus half the number of its boundary
points. -/
theorem Pieces.AreComponents.two_mul_weight [Fintype (pieces S)] {P : Pieces X Y (pieces S)}
    (h : P.AreComponents p γ γ' D) (hp : Function.Injective p) (hX : RecordsCurve p T X γ)
    (hY : RecordsCurve p T' Y γ') (hS : IsCobordism (range p) T T' S) (K : pieces S) :
    2 * P.weight K = 2 * eulerCharacteristic (K : Set (ℂ × ℝ)) - pointCount (P.ports K) := by
  have h1 := (h.isOfType hp hX hY hS K).eulerCharacteristic_eq_of_compact.2
  obtain ⟨m, hm⟩ := P.even_pointCount_ports K
  have h2 : P.weight K = 2 - 2 * (P.genus K : ℤ) - circleCount X Y (P.ports K) -
      (pointCount (P.ports K) / 2 : ℕ) := rfl
  rw [h2, h1, hm]
  omega

/-- Pieces that lie on a piece of a bigger surface with the same vertical lines share out the
boundary points on it. -/
theorem Pieces.sum_pointCount_ports {O O' : Smoothing k} {J : Type*} [Fintype I]
    (P : Pieces X Y I) (R : Pieces O O' J) {g : I → J}
    (h : ∀ i : Fin k, R.piece (.inl i) = g (P.piece (.inl i))) (j : J)
    [DecidablePred fun i => g i = j] :
    ∑ i with g i = j, pointCount (P.ports i) = pointCount (R.ports j) := by
  classical
  have h1 := Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter fun i : Fin k => R.piece (.inl i) = j)
    (t := Finset.univ.filter fun i => g i = j) (f := fun i => P.piece (.inl i)) fun i hi => by
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq] at hi ⊢
      exact (h i).symm.trans hi
  have h2 : pointCount (R.ports j) =
      (Finset.univ.filter fun i : Fin k => R.piece (.inl i) = j).card :=
    congrArg Finset.card (Finset.filter_congr fun i _ => R.mem_ports)
  rw [h2, h1]
  refine Finset.sum_congr rfl fun i hi => congrArg Finset.card (Finset.ext fun a => ?_)
  have hi' := (Finset.mem_filter.1 hi).2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, P.mem_ports]
  exact ⟨fun ha => ⟨(h a).trans ((congrArg g ha).trans hi'), ha⟩, fun ha => ha.2⟩

/-- The Euler characteristic of the part of a component of a stack that belongs to one of the two
surfaces. -/
theorem eulerCharacteristic_part {S' H : Set (ℂ × ℝ)} {c : ℝ} [Fintype (pieces S)]
    {g : pieces S → pieces S'} (hS : IsClosed S)
    (hfin : ∀ L : pieces S, ∃ N, IsHomologyFinite (L : Set (ℂ × ℝ)) N)
    (hg : ∀ L : pieces S, rescale c ⁻¹' (L : Set (ℂ × ℝ)) ⊆ g L) (hH : S' ∩ H = rescale c ⁻¹' S)
    (K : pieces S') [DecidablePred fun L => g L = K] :
    (∃ N, IsHomologyFinite ↥((K : Set (ℂ × ℝ)) ∩ H) N) ∧
      eulerCharacteristic ↥((K : Set (ℂ × ℝ)) ∩ H) =
        ∑ L with g L = K, eulerCharacteristic (L : Set (ℂ × ℝ)) := by
  have h1 : (K : Set (ℂ × ℝ)) ∩ H =
      ⋃ L : {L : pieces S // g L = K}, rescale c ⁻¹' (L.1 : Set (ℂ × ℝ)) := by
    ext q
    constructor
    · rintro ⟨hq, hqH⟩
      have hqS : rescale c q ∈ S := hH.le ⟨subset_of_mem_pieces K.2 hq, hqH⟩
      have h2 : q ∈ rescale c ⁻¹' connectedComponentIn S (rescale c q) :=
        mem_connectedComponentIn hqS
      exact mem_iUnion.2 ⟨⟨⟨_, mem_image_of_mem _ hqS⟩, eq_of_mem_pieces (hg _ h2) hq⟩, h2⟩
    · intro hq
      obtain ⟨⟨L, rfl⟩, hL⟩ := mem_iUnion.1 hq
      exact ⟨hg L hL, (hH.ge (subset_of_mem_pieces L.2 hL)).2⟩
  let e : ∀ L : pieces S, ↥(rescale c ⁻¹' (L : Set (ℂ × ℝ))) ≃ₜ (L : Set (ℂ × ℝ)) := fun L =>
    (rescale c).sets rfl
  obtain ⟨h2, h3⟩ := eulerCharacteristic_iUnion
    (A := fun L : {L : pieces S // g L = K} => rescale c ⁻¹' (L.1 : Set (ℂ × ℝ)))
    (fun L => (isClosed_of_mem_pieces hS L.1.2).preimage (rescale c).continuous)
    (fun L L' h => (disjoint_of_mem_pieces L.1.2 L'.1.2 fun e =>
      h (Subtype.ext (Subtype.ext e))).preimage _)
    fun L => (hfin L.1).imp fun N hN => hN.of_homeomorph (e L.1).symm
  rw [h1]
  refine ⟨h2, h3.trans ?_⟩
  rw [Finset.sum_congr rfl fun L _ => eulerCharacteristic_eq_of_homeomorph (e L.1)]
  exact (Finset.sum_subtype (Finset.univ.filter fun L => g L = K) (fun L => by simp)
    fun L => eulerCharacteristic (L : Set (ℂ × ℝ))).symm

end ComparisonTheorems.WehrliEmbedded
