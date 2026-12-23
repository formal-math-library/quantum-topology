/-
Composites of the sheaves of a cap or cup and a crossing next to it.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Charts.LocusPoints
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.CapCrossTor
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.CompositeComparison
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.LocusComponents
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.ZigzagPairing

/-!
# Composites of the sheaves of a cap or cup and a crossing next to it

A cap followed by a crossing next to it, on either side, is the outer correspondence of the
pitchfork with a determined middle chain, and the loci meet properly.  So the convolution of the
sheaves is a twist of the bundle to which their product is compared on the composite; likewise for
a crossing followed by a cup.

## Main results

* `CautisKamnitzer.nonempty_twist_capCross_iso`, `CautisKamnitzer.nonempty_twist_crossCup_iso`
-/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry GradedRingDiagram

open scoped TensorProduct

namespace CautisKamnitzer

open Chain

variable {N n i : ℕ}

/-- The relation of a crossing is closed. -/
theorem isClosedRelation_crossing (q : Fin (n + 1)) :
    IsClosedRelation (N := N) (n := n + 2) (m := n + 2)
      (fun _ _ L L' => InCrossingLocus q L L') :=
  fun _ _ _ _ _ _ hs ht => exists_ideal_crossRel q.1 hs ht

/-- The ideal of a crossing has homogeneous components. -/
theorem hasComponents_crossingLocus (hN : n + 2 ≤ N) (d : ℤ) (w : Fin 2 → ℤ) (q : Fin (n + 1))
    (U : ChartSet (n + 2) × ChartSet (n + 2)) :
    HasComponents (X := (chartDiagram hN d w).prod (chartDiagram hN d w))
      (locusIdeal hN hN (fun _ _ L L' => InCrossingLocus q L L') U) :=
  fun _ hx => component_mem_locusIdeal d w (Rel := fun _ _ L L' => InCrossingLocus q L L')
    (fun _ _ _ _ f _ _ h => CrossRel.map h f) (fun _ _ _ _ hu _ _ h => CrossRel.scale hu h) hx

namespace Chain

variable {A B : Type} [CommRing A] [CommRing B] {M : Chain A N n} {K : Chain A N (n + 2)}

/-- Base change keeps the relation of the pitchfork. -/
theorem PitchforkRel.map (h : PitchforkRel i M K) (hN : n + 2 ≤ N) (f : A →+* B) :
    PitchforkRel i (M.map f) (K.map f) := by
  refine ⟨fun k hk => ?_, fun k hk hkn => ?_⟩
  · rw [member_map, member_map, h.1 k hk]
  · rw [member_map, member_map, h.2 k hk hkn,
      coordMap_comap_shift f (M.member_le_range_shift hkn (by omega))]

/-- Scaling keeps the relation of the pitchfork. -/
theorem PitchforkRel.scale {u : Fin 2 × Fin N → Aˣ} {c : Aˣ} (hu : IsShiftCompatible u c)
    (h : PitchforkRel i M K) : PitchforkRel i (M.scale hu) (K.scale hu) :=
  ⟨fun k hk => by rw [member_scale, member_scale, h.1 k hk],
    fun k hk hkn => by
      rw [member_scale, member_scale, h.2 k hk hkn, map_scaleEquiv_comap_shift hu]⟩

/-- The relation of the pitchfork is closed. -/
theorem exists_ideal_pitchforkRel (hN : n + 2 ≤ N) (i : ℕ) {s : Frame N n}
    {t : Frame N (n + 2)} (hM : M.IsFramedBy s) (hK : K.IsFramedBy t) :
    ∃ I : Ideal A, ∀ (B : Type) [CommRing B] (φ : A →+* B),
      (∀ x ∈ I, φ x = 0) ↔ PitchforkRel i (M.map φ) (K.map φ) := by
  obtain ⟨I₁, h₁⟩ := exists_ideal_of_le (fun k : {k // k ≤ i} => M.member k)
    (fun k => K.member k) fun k => hK.exists_isFramed_member k
  obtain ⟨I₂, h₂⟩ := exists_ideal_of_le (fun k : {k // k ≤ i} => K.member k)
    (fun k => M.member k) fun k => hM.exists_isFramed_member k
  obtain ⟨I₃, h₃⟩ := exists_ideal_of_le
    (fun k : {k // i + 1 ≤ k ∧ k ≤ n} => (K.member (k + 2)).map (shift A N))
    (fun k => M.member k) fun k => hM.exists_isFramed_member k
  refine ⟨I₁ ⊔ I₂ ⊔ I₃, fun B _ φ => ?_⟩
  have hsup : (∀ x ∈ I₁ ⊔ I₂ ⊔ I₃, φ x = 0) ↔
      (∀ x ∈ I₁, φ x = 0) ∧ (∀ x ∈ I₂, φ x = 0) ∧ ∀ x ∈ I₃, φ x = 0 := by
    show I₁ ⊔ I₂ ⊔ I₃ ≤ RingHom.ker φ ↔
      I₁ ≤ RingHom.ker φ ∧ I₂ ≤ RingHom.ker φ ∧ I₃ ≤ RingHom.ker φ
    rw [sup_le_iff, sup_le_iff, and_assoc]
  rw [hsup, h₁, h₂, h₃, pitchforkRel_iff_le hN]
  simp only [coordMap_map_shift, ← member_map, Subtype.forall, Set.mem_Iic, Set.mem_Icc]
  exact ⟨fun ⟨p, q, r⟩ => ⟨fun k hk => le_antisymm (p k hk) (q k hk), r⟩,
    fun ⟨p, r⟩ => ⟨fun k hk => (p k hk).le, fun k hk => (p k hk).ge, r⟩⟩

end Chain

variable (hn : n ≤ N) (hN : n + 2 ≤ N) (d : ℤ) (w : Fin 2 → ℤ) {p q : Fin (n + 1)}
  {σ τ κ : Type} [Fintype σ] [Fintype τ] [Fintype κ]

/-- **The convolution of the sheaves of a cap and a crossing next to it** is a twist of the bundle
to which the product of their bundles is compared on the composite. -/
theorem nonempty_twist_capCross_iso (hpq : (p : ℕ) ≠ q)
    (hRel : ∀ (R : Type) [CommRing R] (M : Chain R N n) (K : Chain R N (n + 2)),
      PitchforkRel i M K ↔ ∃ L : Chain R N (n + 2), CapRel p M L ∧ CrossRel q L K)
    (A : ((chartDiagram hn d w).prod (chartDiagram hN d w)).Subquotient σ)
    (B : ((chartDiagram hN d w).prod (chartDiagram hN d w)).Subquotient τ)
    (W : ((chartDiagram hn d w).prod (chartDiagram hN d w)).Subquotient κ) (m : ℤ)
    (hA : ∀ U, ∃ g φ η, A.IsTrivialisedBy U g φ η) (hB : ∀ U, ∃ g φ η, B.IsTrivialisedBy U g φ η)
    (hW : ∀ V, ∃ g φ η, W.IsTrivialisedBy V g φ η)
    (he : Nonempty ((((chartDiagram hN d w).prod ((chartDiagram hn d w).prod
        (chartDiagram hN d w))).twist m).obj
      (restrictToComposite hn hN hN d w (fun _ _ M L => InCapCorrespondence p M L)
        (fun _ _ L L' => InCrossingLocus q L L')
        (tripleProduct hn hN hN d w A B)).toModule ≅
      (restrictToComposite hn hN hN d w (fun _ _ M L => InCapCorrespondence p M L)
        (fun _ _ L L' => InCrossingLocus q L L') (W.pullbackSpan (Map.snd _ _))).toModule)) :
    Nonempty ((((chartDiagram hn d w).prod (chartDiagram hN d w)).derivedTwist m).obj
        (kernelComp ((DerivedCategory.singleFunctor _ 0).obj
            (restrictToLocus d w hN hN (fun _ _ L L' => InCrossingLocus q L L') B).toModule)
          ((DerivedCategory.singleFunctor _ 0).obj
            (restrictToLocus d w hn hN (fun _ _ M L => InCapCorrespondence p M L) A).toModule)) ≅
      (DerivedCategory.singleFunctor _ 0).obj
        (restrictToLocus d w hn hN (fun C _ M K => PitchforkRel i (A := C) M K) W).toModule) := by
  refine nonempty_twist_kernelComp_iso_of_comparison hn hN hN d w
    (Rel₁ := fun _ _ M L => InCapCorrespondence p M L)
    (Rel₂ := fun _ _ L L' => InCrossingLocus q L L')
    (Rel₃ := fun C _ M K => PitchforkRel i (A := C) M K) A B W m (isClosedRelation_cap p hN)
    (isClosedRelation_crossing q) (fun _ _ _ _ _ _ hs ht => exists_ideal_pitchforkRel hN i hs ht)
    (fun _ _ _ _ f _ _ h => CapRel.map h hN f) (fun _ _ _ _ f _ _ h => CrossRel.map h f)
    (fun R _ M L K h h' => (hRel R M K).2 ⟨L, h, h'⟩)
    (fun R _ M L L' K h h' k k' => h.right_unique k
      ((h' _ (by omega) (by omega)).trans (k' _ (by omega) (by omega)).symm))
    (fun R _ M K v v' hM hK h => ?_) (hasComponents_capIdeal hn hN d w p)
    (hasComponents_crossingLocus hN d w q)
    (fun _ _ hx => component_mem_locusIdeal d w
      (Rel := fun C _ M K => PitchforkRel i (A := C) M K)
      (fun _ _ _ _ f _ _ h => h.map hN f) (fun _ _ _ _ hu _ _ h => h.scale hu) hx)
    (fun U => ?_) hA hB hW he
  · obtain ⟨L, h₁, h₂⟩ := (hRel R M K).1 h
    exact ⟨L, h₁, h₂, h₁.exists_frame_right (by omega) hN hM ⟨_, by
      rw [h₂ ((p : ℕ) + 1) (by omega) (by omega)]
      exact hK.isFramed_member (by omega)⟩⟩
  · obtain ⟨v, hv⟩ := U.1.2
    exact exists_resolution_capRel_crossRel (R := chartOverlap hn U.2.1)
      (P := chartOverlap hN U.1) (Q := chartOverlap hN U.2.2) hN (by omega) (by omega) hpq
      (isUniversalFor_chartChain hN U.1) (Finset.mem_image_of_mem _ hv)
      (isUniversalFor_chartChain hn U.2.1) (isUniversalFor_chartChain hN U.2.2)
      (U.2.2.2.image _)
      (fun C _ _ φ => forall_mem_locusIdeal_iff (isClosedRelation_cap p hN) (U.2.1, U.1) φ)
      fun C _ _ φ => forall_mem_locusIdeal_iff (isClosedRelation_crossing q) (U.1, U.2.2) φ

/-- **The convolution of the sheaves of a crossing and a cup next to it** is a twist of the bundle
to which the product of their bundles is compared on the composite. -/
theorem nonempty_twist_crossCup_iso (hpq : (p : ℕ) ≠ q)
    (hRel : ∀ (R : Type) [CommRing R] (M : Chain R N n) (K : Chain R N (n + 2)),
      PitchforkRel i M K ↔ ∃ L : Chain R N (n + 2), CapRel p M L ∧ CrossRel q L K)
    (A : ((chartDiagram hN d w).prod (chartDiagram hN d w)).Subquotient σ)
    (B : ((chartDiagram hN d w).prod (chartDiagram hn d w)).Subquotient τ)
    (W : ((chartDiagram hN d w).prod (chartDiagram hn d w)).Subquotient κ) (m : ℤ)
    (hA : ∀ U, ∃ g φ η, A.IsTrivialisedBy U g φ η) (hB : ∀ U, ∃ g φ η, B.IsTrivialisedBy U g φ η)
    (hW : ∀ V, ∃ g φ η, W.IsTrivialisedBy V g φ η)
    (he : Nonempty ((((chartDiagram hN d w).prod ((chartDiagram hN d w).prod
        (chartDiagram hn d w))).twist m).obj
      (restrictToComposite hN hN hn d w (fun _ _ K L => InCrossingLocus q K L)
        (fun _ _ L M => InCapCorrespondence p M L)
        (tripleProduct hN hN hn d w A B)).toModule ≅
      (restrictToComposite hN hN hn d w (fun _ _ K L => InCrossingLocus q K L)
        (fun _ _ L M => InCapCorrespondence p M L) (W.pullbackSpan (Map.snd _ _))).toModule)) :
    Nonempty ((((chartDiagram hN d w).prod (chartDiagram hn d w)).derivedTwist m).obj
        (kernelComp ((DerivedCategory.singleFunctor _ 0).obj
            (restrictToLocus d w hN hn (fun _ _ L M => InCapCorrespondence p M L) B).toModule)
          ((DerivedCategory.singleFunctor _ 0).obj
            (restrictToLocus d w hN hN (fun _ _ K L => InCrossingLocus q K L) A).toModule)) ≅
      (DerivedCategory.singleFunctor _ 0).obj
        (restrictToLocus d w hN hn (fun C _ K M => PitchforkRel i (A := C) M K) W).toModule) := by
  refine nonempty_twist_kernelComp_iso_of_comparison hN hN hn d w
    (Rel₁ := fun _ _ K L => InCrossingLocus q K L)
    (Rel₂ := fun _ _ L M => InCapCorrespondence p M L)
    (Rel₃ := fun C _ K M => PitchforkRel i (A := C) M K) A B W m (isClosedRelation_crossing q)
    (isClosedRelation_cup p hN) (fun _ _ _ _ _ _ hs ht => exists_ideal_pitchforkRel hN i ht hs)
    (fun _ _ _ _ f _ _ h => CrossRel.map h f) (fun _ _ _ _ f _ _ h => CapRel.map h hN f)
    (fun R _ K L M h h' => (hRel R M K).2 ⟨L, h', h.symm⟩)
    (fun R _ K L L' M h h' k k' => h'.right_unique k'
      ((h _ (by omega) (by omega)).symm.trans (k _ (by omega) (by omega))))
    (fun R _ K M v' v hK hM h => ?_) (hasComponents_crossingLocus hN d w q)
    (hasComponents_cupIdeal hn hN d w p)
    (fun _ _ hx => component_mem_locusIdeal d w
      (Rel := fun C _ K M => PitchforkRel i (A := C) M K)
      (fun _ _ _ _ f _ _ h => h.map hN f) (fun _ _ _ _ hu _ _ h => h.scale hu) hx)
    (fun U => ?_) hA hB hW he
  · obtain ⟨L, h₁, h₂⟩ := (hRel R M K).1 h
    exact ⟨L, h₂.symm, h₁, h₁.exists_frame_right (by omega) hN hM ⟨_, by
      rw [h₂ ((p : ℕ) + 1) (by omega) (by omega)]
      exact hK.isFramed_member (by omega)⟩⟩
  · obtain ⟨v, hv⟩ := U.1.2
    exact exists_resolution_crossRel_capRel (R := chartOverlap hN U.2.1)
      (P := chartOverlap hN U.1) (Q := chartOverlap hn U.2.2) hN (by omega) (by omega) hpq
      (isUniversalFor_chartChain hN U.1) (Finset.mem_image_of_mem _ hv)
      (isUniversalFor_chartChain hN U.2.1) (isUniversalFor_chartChain hn U.2.2)
      (U.2.1.2.image _)
      (fun C _ _ φ => forall_mem_locusIdeal_iff (isClosedRelation_crossing q) (U.2.1, U.1) φ)
      fun C _ _ φ => forall_mem_locusIdeal_iff (ha := hN) (hb := hn)
        (Rel := fun _ _ L M => InCapCorrespondence p M L) (isClosedRelation_cup p hN) (U.1, U.2.2) φ

end CautisKamnitzer

end
