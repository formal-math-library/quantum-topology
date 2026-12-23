/-
Simple loops which can be made disjoint pairwise can be made disjoint simultaneously.
-/
import Canon.Bridge.Proofs.MarkedSkein.Bracelets
import Canon.Bridge.Proofs.MarkedSkein.ClassicalHom
import Canon.Bridge.Proofs.MarkedSkein.Isotopy
import Canon.Bridge.Proofs.MarkedSkein.LoopIsotopy
import Canon.Bridge.Proofs.MarkedSkein.LoopSums
import Canon.Bridge.Proofs.MarkedSkein.SmoothModel
import Canon.Lemmas.MarkedSurface.GeneralPosition.Main
import Canon.Lemmas.MarkedSurface.StateSum.TransverseParts
import Canon.MarkedSurface.Lamination.Proofs
import Canon.Other.Proofs.Skein.Marked.PositiveBasis.Proofs

/-!
# Simultaneous disjoint position of loops

The bracelets give a linear functional, the number of bracelets in a sum. In a taut position of
non-isotopic simple loops that are disjoint up to isotopy in pairs, each loop and each pair of
loops has one bracelet as class, so their crossings are cyclic, and the roots of the loops are
simultaneous disjoint positions of them.

## Main results

* `MarkedSurface.exists_inGeneralPosition_family`: general position of finitely many diagrams;
* `Canon.MarkedSurface.exists_disjoint_loops`: simultaneous disjoint position.
-/

noncomputable section

open Set Polynomial
open scoped Manifold ContDiff

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M : Set S}

/-- Finitely many diagrams are isotopic to diagrams any two disjoint subfamilies of which are in
general position. -/
theorem exists_inGeneralPosition_family [T2Space S] (hM : M.Finite) :
    ∀ {n : ℕ} (C : Fin n → Set S), (∀ i, IsCurveDiagram M (C i)) → ∃ C' : Fin n → Set S,
      (∀ i, AmbientIsotopic M (C i) (C' i)) ∧ (∀ i, IsCurveDiagram M (C' i)) ∧
      ∀ s t : Finset (Fin n), Disjoint s t →
        InGeneralPosition M (⋃ i ∈ s, C' i) (⋃ i ∈ t, C' i)
  | 0, C, _ => by
    refine ⟨C, fun i => i.elim0, fun i => i.elim0, fun s t _ => ?_⟩
    rw [Finset.eq_empty_of_isEmpty s, Finset.eq_empty_of_isEmpty t]
    simpa [InGeneralPosition] using
      And.intro (transverse_of_inter_subset hM (by simp : (∅ : Set S) ∩ ∅ ⊆ M))
        (isCurveDiagram_empty M)
  | n + 1, C, hC => by
    classical
    obtain ⟨A, hA, hAd, hgen⟩ :=
      exists_inGeneralPosition_family hM (fun i => C i.castSucc) fun i => hC _
    set U : Finset (Fin n) → Set S := fun s => ⋃ i ∈ s, A i
    have hU : ∀ s, IsCurveDiagram M (U s) := fun s => by
      simpa [InGeneralPosition, U] using (hgen s ∅ (Finset.disjoint_empty_right s)).2
    obtain ⟨J, hJiso, hJU⟩ :=
      exists_ambientIsotopic_inGeneralPosition hM (hU Finset.univ) (hC (Fin.last n))
    have hJ : IsCurveDiagram M J := by
      obtain ⟨h, -, -, hfix, rfl⟩ := hJiso
      exact (hC _).image_of_forall_eq _ (hfix 1)
    have hsub : ∀ s, Transverse M (U s) J ∧ IsCurveDiagram M (U s ∪ J) := fun s => by
      have hu : U sᶜ ∪ U s = U Finset.univ := by
        simp only [U]
        rw [← Finset.set_biUnion_union, Finset.union_comm, Finset.union_compl]
      rw [← hu] at hJU
      obtain ⟨h1, h2, -⟩ := Transverse.union_assoc (hU _) (hU s) hJ
        (hgen sᶜ s disjoint_compl_left).1 hJU.1 hJU.2
      exact ⟨h1, h2⟩
    let A' : Fin (n + 1) → Set S := Fin.lastCases J A
    refine ⟨A', Fin.lastCases (by simpa [A'] using hJiso) fun i => by simpa [A'] using hA i,
      Fin.lastCases (by simpa [A'] using hJ) fun i => by simpa [A'] using hAd i,
      fun s t hst => ?_⟩
    let p : Finset (Fin (n + 1)) → Finset (Fin n) := fun s =>
      Finset.univ.filter fun i => i.castSucc ∈ s
    have hmem : ∀ s : Finset (Fin (n + 1)), (⋃ i ∈ s, A' i) =
        U (p s) ∪ if Fin.last n ∈ s then J else ∅ := fun s => by
      ext x
      simp only [U, p, mem_iUnion, mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        exists_prop]
      constructor
      · rintro ⟨i, hi, hx⟩
        induction i using Fin.lastCases with
        | last => exact .inr (by simpa [A', hi] using hx)
        | cast i => exact .inl ⟨i, hi, by simpa [A'] using hx⟩
      · rintro (⟨i, hi, hx⟩ | hx)
        · exact ⟨_, hi, by simpa [A'] using hx⟩
        · split at hx
          · exact ⟨_, ‹_›, by simpa [A'] using hx⟩
          · exact absurd hx (notMem_empty x)
    have hdis : ∀ {s t : Finset (Fin (n + 1))}, Disjoint s t → Disjoint (p s) (p t) :=
      fun h => Finset.disjoint_left.2 fun i hi hi' =>
        Finset.disjoint_left.1 h (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hi').2
    have key : ∀ s t : Finset (Fin (n + 1)), Disjoint s t → Fin.last n ∈ t →
        InGeneralPosition M (⋃ i ∈ s, A' i) (⋃ i ∈ t, A' i) := fun s t h ht => by
      rw [hmem, hmem, if_neg (fun hs => Finset.disjoint_left.1 h hs ht), if_pos ht, union_empty]
      have hu : U (p s) ∪ U (p t) = U (p s ∪ p t) := (Finset.set_biUnion_union _ _ _).symm
      have hp := hsub (p s ∪ p t)
      rw [← hu] at hp
      exact ⟨(Transverse.union_assoc (hU _) (hU _) hJ (hgen _ _ (hdis h)).1 hp.1 hp.2).2.2,
        union_assoc (U (p s)) (U (p t)) J ▸ hp.2⟩
    by_cases hs : Fin.last n ∈ s
    · obtain ⟨h1, h2⟩ := key t s hst.symm hs
      exact ⟨transverse_comm.1 h1, union_comm (⋃ i ∈ t, A' i) _ ▸ h2⟩
    by_cases ht : Fin.last n ∈ t
    · exact key s t hst ht
    rw [hmem, hmem, if_neg hs, if_neg ht, union_empty, union_empty]
    exact hgen _ _ (hdis hst)

end MarkedSurface

namespace Canon.MarkedSurface

variable {T : MarkedSurface}

namespace CurveDiagram

variable {D : CurveDiagram T}

/-- A part of a diagram without null segments has none. -/
lemma HasNoNullSegment.select (h : D.HasNoNullSegment) {n : ℕ} {e : Fin n → Fin D.numCurves}
    (he : Function.Injective e) : (D.select e he).HasNoNullSegment :=
  fun i => h (e i)

/-- A part of a diagram without singular bigon has none. -/
lemma HasSingularBigon.of_select {n : ℕ} {e : Fin n → Fin D.numCurves}
    {he : Function.Injective e} (h : (D.select e he).HasSingularBigon) : D.HasSingularBigon := by
  obtain ⟨i, j, a, b, c, d, h1, h2, h3, h4, h5, h6, h7, h8, x₀, h9, h10, h11⟩ := h
  exact ⟨e i, e j, a, b, c, d, h1, h2, h3, h4, h5, h6, h7, fun hij => h8 (he hij),
    x₀, h9, h10, h11⟩

/-- Deformations deform each curve. -/
lemma Deforms.exists_single {D' : CurveDiagram T} (h : D.Deforms D') :
    ∃ e : Fin D.numCurves ≃ Fin D'.numCurves, ∀ i, (D.single i).Deforms (D'.single (e i)) := by
  obtain ⟨e, he, H, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨e, fun i => ⟨Equiv.refl _, fun _ => he i, fun _ => H i,
    fun _ => h1 i, fun _ => h2 i, fun _ => h3 i, fun _ => h4 i, fun _ => h5 i, fun _ => h6 i⟩⟩

end CurveDiagram

/-- Isotopic laminations are isotopic as diagrams. -/
lemma IntegerLamination.IsIsotopic.curveDiagram {μ ν : IntegerLamination T}
    (h : μ.IsIsotopic ν) : μ.toCurveDiagram.IsIsotopic ν.toCurveDiagram := by
  induction h with
  | rel μ ν h =>
    obtain ⟨Φ, e, hΦ, he⟩ := h
    exact .rel _ _ ⟨Φ, hΦ, by
      rw [iUnion_congr fun i => (he i).1]
      exact e.surjective.iUnion_comp ν.component⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- **Loops disjoint in pairs are disjoint simultaneously.** Connected irreducible loops, no two
of them isotopic and any two isotopic to loops without common point, are isotopic to loops no
two of which have a common point. -/
theorem exists_disjoint_loops {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S] [CompactSpace S]
    [ChartedSpace H S] [IsManifold I ∞ S] (o : Manifold.Orientation I S)
    {M : Set S} (hSM : _root_.MarkedSurface.IsMarkedSurface I S M)
    (hS : ∀ x : S,
      Nonempty (connectedComponent x ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
        (connectedComponent x ∩ M).ncard ≠ 1)
    {n : ℕ} (C : Fin n → Set S)
    (hC : ∀ i, _root_.MarkedSurface.IsIrreducible M (C i) ∧ IsConnected (C i \ M))
    (hloop : ∀ i, C i ∩ M = ∅)
    (hne : Pairwise fun i j => ¬_root_.MarkedSurface.AmbientIsotopic M (C i) (C j))
    (hpair : Pairwise fun i j => ∃ A B, _root_.MarkedSurface.AmbientIsotopic M (C i) A ∧
      _root_.MarkedSurface.AmbientIsotopic M (C j) B ∧ A ∩ B ⊆ M) :
    ∃ C' : Fin n → Set S, (∀ i, _root_.MarkedSurface.AmbientIsotopic M (C i) (C' i)) ∧
      Pairwise fun i j => Disjoint (C' i) (C' j) := by
  classical
  have hone' : ∀ {T : MarkedSurface} {G : CurveDiagram T}, G.IsCrossingless →
      ∀ i, (G.single i).IsCrossingless := fun hG _ p q s hs t ht e =>
    ⟨Subsingleton.elim (α := Fin 1) p q, (hG _ _ s hs t ht e).2⟩
  -- the number of bracelets
  obtain ⟨hli, hspan, hiff⟩ := _root_.MarkedSurface.bangles_bands_bracelets_basis_proved o hSM hS
    (_root_.MarkedSurface.bracelet M) (Or.inr (Or.inr rfl))
  obtain ⟨mass, hmass⟩ : ∃ m : _root_.MarkedSurface.SkeinAlgebra M →ₗ[ℤ] ℤ,
      ∀ ν, _root_.MarkedSurface.IsIntegerLamination M ν →
        m (_root_.MarkedSurface.bracelet M ν) = 1 := by
    let b := Module.Basis.mk hli (by simp only [id_eq, Subtype.range_coe, hspan, le_refl])
    refine ⟨b.constr ℤ fun _ => 1, fun ν hν => ?_⟩
    have := b.constr_basis ℤ (fun _ => (1 : ℤ)) ⟨_, ν, hν, rfl⟩
    rwa [show b ⟨_, ν, hν, rfl⟩ = _root_.MarkedSurface.bracelet M ν from
      Module.Basis.mk_apply _ _ _] at this
  -- laminations of one and of two loops
  have hmove : ∀ {i A}, _root_.MarkedSurface.AmbientIsotopic M (C i) A →
      _root_.MarkedSurface.IsIrreducible M A ∧ IsConnected (A \ M) ∧ A ∩ M = ∅ := by
    intro i A hA
    refine ⟨?_, ?_, hA.inter_marked_eq ▸ hloop i⟩ <;>
    · obtain ⟨g, -, -, hfix, rfl⟩ := hA
      have hgM : g 1 '' M = M := (image_congr (hfix 1)).trans (image_id' M)
      first
      | exact hgM ▸ (hC i).1.image (g 1)
      | (rw [← hgM, ← image_sdiff (g 1).injective]
         exact (hC i).2.image _ (g 1).continuous.continuousOn)
  have hone : ∀ i, _root_.MarkedSurface.IsIntegerLamination M (Finsupp.single (C i) 1) ∧
      _root_.MarkedSurface.bracelet M (Finsupp.single (C i) 1) =
        _root_.MarkedSurface.SkeinAlgebra.mk M (C i) := fun i => by
    refine ⟨⟨fun A hA => ?_, fun A hA B hB hAB => ?_⟩, ?_⟩
    · rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hA
      exact hA ▸ hC i
    · rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hA hB
      exact absurd (hA.trans hB.symm) hAB
    · rw [_root_.MarkedSurface.bracelet, Finsupp.prod, Finsupp.support_single _ one_ne_zero,
        Finset.prod_singleton, Finsupp.single_eq_same, if_pos (hloop i), Nat.cast_one,
        Chebyshev.C_one, aeval_X]
  have htwo : ∀ i j, i ≠ j → mass (_root_.MarkedSurface.SkeinAlgebra.mk M (C i) *
      _root_.MarkedSurface.SkeinAlgebra.mk M (C j)) = 1 := fun i j hij => by
    obtain ⟨A, B, hA, hB, hAB⟩ := hpair hij
    obtain ⟨hAi, hAc, hAM⟩ := hmove hA
    obtain ⟨hBi, hBc, hBM⟩ := hmove hB
    have hiso : ¬_root_.MarkedSurface.AmbientIsotopic M A B := fun h =>
      hne hij (_root_.MarkedSurface.exists_isotopy_trans hA
        (_root_.MarkedSurface.exists_isotopy_trans h
          (_root_.MarkedSurface.exists_isotopy_symm hB)))
    have hne' : A ≠ B := fun h => hiso (h ▸ _root_.MarkedSurface.exists_isotopy_refl M A)
    rw [_root_.MarkedSurface.SkeinAlgebra.mk_eq_of_ambientIsotopic (hC i).1.1 hAi.1 hA,
      _root_.MarkedSurface.SkeinAlgebra.mk_eq_of_ambientIsotopic (hC j).1.1 hBi.1 hB]
    have hν : _root_.MarkedSurface.IsIntegerLamination M
        (Finsupp.single A 1 + Finsupp.single B 1) := by
      have hsup : (Finsupp.single A 1 + Finsupp.single B 1 : Set S →₀ ℕ).support ⊆ {A, B} :=
        fun X hX => by
          rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply,
            Finsupp.single_apply] at hX
          by_contra h
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
          simp [Ne.symm h.1, Ne.symm h.2] at hX
      refine ⟨fun X hX => ?_, fun X hX Y hY hXY => ?_⟩
      · have := hsup hX
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl
        exacts [⟨hAi, hAc⟩, ⟨hBi, hBc⟩]
      · have h1 := hsup hX
        have h2 := hsup hY
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
        exacts [absurd rfl hXY, ⟨hAB, hiso⟩, ⟨inter_comm Y X ▸ hAB,
          fun h => hiso (_root_.MarkedSurface.exists_isotopy_symm h)⟩, absurd rfl hXY]
    have := hmass _ hν
    rwa [_root_.MarkedSurface.bracelet,
      Finsupp.prod_add_index_of_disjoint (by
        simpa [Finsupp.support_single _ (one_ne_zero (α := ℕ))] using hne'),
      Finsupp.prod, Finsupp.prod, Finsupp.support_single _ (one_ne_zero (α := ℕ)),
      Finsupp.support_single _ (one_ne_zero (α := ℕ)), Finset.prod_singleton,
      Finset.prod_singleton, Finsupp.single_eq_same, Finsupp.single_eq_same,
      if_pos hAM, if_pos hBM, Nat.cast_one, Chebyshev.C_one, aeval_X, aeval_X] at this
  -- a smooth model
  obtain ⟨C₁, hC₁, hC₁d, hgen⟩ := _root_.MarkedSurface.exists_inGeneralPosition_family hSM.finite C
    fun i => (hC i).1.1
  obtain ⟨T, h, hM, hcurve⟩ := exists_smoothModel o hSM C₁
    (fun i => ⟨(hmove (hC₁ i)).1, (hmove (hC₁ i)).2.1⟩)
    (fun i j hij => by simpa using (hgen {i} {j} (by simpa using hij)).1)
    (by simpa [_root_.MarkedSurface.InGeneralPosition] using
      (hgen Finset.univ ∅ (Finset.disjoint_empty_right _)).2)
  obtain ⟨Φ, hΦ⟩ := exists_classicalHom T (fun _ _ h => h.ambientIsotopic) h hM
  have hT : ¬ T.HasOncePuncturedSphereComponent := by
    rintro ⟨x, ⟨e⟩, hx⟩
    have himg : h '' connectedComponent x = connectedComponent (h x) := by
      rw [← connectedComponentIn_univ, h.image_connectedComponentIn (mem_univ x), image_univ,
        h.surjective.range_eq, connectedComponentIn_univ]
    refine hS (h x) ⟨((h.image _).trans (Homeomorph.setCongr himg)).symm.trans e⟩ ?_
    rw [← himg, ← hM, ← image_inter h.injective, ncard_image_of_injective _ h.injective]
    exact hx
  obtain ⟨⟨b, hb, -⟩, -⟩ := bracelets_positive_natural_proved T hT
  -- loop laminations go to single bracelets
  have hsymm : ∀ X, h.symm '' (h '' X) = X := fun X => by
    rw [← image_comp, h.symm_comp_self, image_id]
  have hmap : ∀ μ : IntegerLamination T, (∀ i, μ.isArc i = false) →
      ∃ ν, _root_.MarkedSurface.IsIntegerLamination M ν ∧
        Φ μ.bracelet = _root_.MarkedSurface.bracelet M ν ∧
        ∀ i, ν (h '' μ.component i) = μ.weight i := by
    intro μ hμ
    have hdiff : ∀ i j, i ≠ j → ¬_root_.MarkedSurface.AmbientIsotopic M (h '' μ.component i)
        (h '' μ.component j) := fun i j hij hamb => by
      have hamb' := hamb.image h.symm
      rw [hsymm, hsymm, ← hM, hsymm] at hamb'
      have hsingle : ∀ k, (μ.single k).IsCrossingless := fun k => hone' μ.isIrreducible.1 k
      have hmk := CurveDiagram.mk_single_eq_of_ambientIsotopic (hsingle i) (hsingle j) (hμ i)
        (hμ j) hamb'
      let lam : Fin μ.numCurves → IntegerLamination T := fun k =>
        { toCurveDiagram := μ.single k
          isIrreducible := ⟨hsingle k, fun _ => μ.isIrreducible.2 k⟩
          weight := fun _ => 1
          weight_pos := fun _ => one_pos
          not_isotopic := fun p q h => absurd (Subsingleton.elim (α := Fin 1) p q) h }
      have hlam : ∀ k, (lam k).bracelet = ClassicalSkeinAlgebra.mk (μ.single k) := fun k => by
        rw [IntegerLamination.bracelet, IntegerLamination.classicalProduct]
        refine (Fin.prod_univ_one _).trans ?_
        show aeval (ClassicalSkeinAlgebra.mk (μ.single k))
          (bif μ.isArc k then X ^ 1 else Chebyshev.C ℤ (1 : ℕ)) = _
        simp [hμ k]
      rw [← hlam, ← hlam, ← hb, ← hb] at hmk
      exact μ.not_isotopic i j hij (IntegerLamination.IsIsotopic.curveDiagram
        ((Relation.EqvGen.is_equivalence _).eqvGen_iff.1 (Quot.eqvGen_exact (b.injective hmk))))
    let f : Fin μ.numCurves ↪ Set S :=
      ⟨fun i => h '' μ.component i, fun i j hij => by_contra fun hne => hdiff i j hne (by
        rw [show h '' μ.component i = h '' μ.component j from hij]
        exact _root_.MarkedSurface.exists_isotopy_refl M _)⟩
    let w : Fin μ.numCurves →₀ ℕ := Finsupp.equivFunOnFinite.symm μ.weight
    have hw : w.support = Finset.univ := Finset.eq_univ_iff_forall.2 fun i =>
      Finsupp.mem_support_iff.2 (μ.weight_pos i).ne'
    refine ⟨w.embDomain f, ⟨fun X hX => ?_, fun X hX Y hY hXY => ?_⟩, ?_,
      fun i => Finsupp.embDomain_apply_self f w i⟩
    · rw [Finsupp.support_embDomain, Finset.mem_map] at hX
      obtain ⟨i, -, rfl⟩ := hX
      refine ⟨hM ▸ (μ.isIrreducible.isIrreducible_component i).image h, ?_⟩
      show IsConnected (h '' μ.component i \ M)
      rw [← hM, ← image_sdiff h.injective]
      exact (CurveDiagram.isConnected_component_diff i).image h h.continuous.continuousOn
    · rw [Finsupp.support_embDomain, Finset.mem_map] at hX hY
      obtain ⟨i, -, rfl⟩ := hX
      obtain ⟨j, -, rfl⟩ := hY
      refine ⟨?_, hdiff i j fun h => hXY (congrArg f h)⟩
      show h '' μ.component i ∩ h '' μ.component j ⊆ M
      rw [← hM, ← image_inter h.injective]
      exact image_mono (μ.isIrreducible.1.component_inter_subset fun h => hXY (congrArg f h))
    · rw [map_bracelet_eq_prod hM hΦ, _root_.MarkedSurface.bracelet_eq_prod_braceletFactor,
        Finsupp.prod_embDomain, Finsupp.prod, hw]
      rfl
  have hpos : ∀ x ∈ AddSubsemigroup.closure (loopBracelets T), 1 ≤ mass (Φ x) := by
    intro x hx
    induction hx using AddSubsemigroup.closure_induction with
    | mem x hx =>
      obtain ⟨μ, hμ, rfl⟩ := hx
      obtain ⟨ν, hν, he, -⟩ := hmap μ hμ
      rw [he, hmass _ hν]
    | add x y _ _ hx hy => rw [map_add, map_add]; omega
  -- the curves in the model, as one diagram
  choose D hDn hDc hDimg using hcurve
  let a : ∀ i, Fin (D i).numCurves := fun i => ⟨0, by rw [hDn i]; exact one_pos⟩
  have hcomp : ∀ i, (D i).component (a i) = (D i).image := fun i =>
    Subset.antisymm (subset_iUnion (D i).component (a i)) (iUnion_subset fun j => by
      rw [show j = a i from Fin.ext (by have := j.2; have := hDn i; simp only [a]; omega)])
  have haloop : ∀ i, (D i).isArc (a i) = false := fun i =>
    (CurveDiagram.component_inter_marked_eq_empty_iff (a i)).1
      (image_eq_empty.1 (by rw [image_inter h.injective, hcomp, hDimg, hM]; exact (hmove (hC₁ i)).2.2))
  have hDclass : ∀ i, Φ (ClassicalSkeinAlgebra.mk ((D i).single (a i))) =
      _root_.MarkedSurface.SkeinAlgebra.mk M (C i) := fun i => by
    rw [hΦ, CurveDiagram.single_image, hcomp, hDimg]
    exact (_root_.MarkedSurface.SkeinAlgebra.mk_eq_of_ambientIsotopic (hC i).1.1 (hC₁d i)
      (hC₁ i)).symm
  have hnull : ∀ i, ¬IsNullSegment T.freePoints ((D i).curve (a i)) 0 1 := fun i => by
    have hI : _root_.MarkedSurface.IsIrreducible (T.marked : Set T.carrier) (D i).image := by
      have := (hmove (hC₁ i)).1.image h.symm
      rwa [← hM, ← hDimg i, hsymm, hsymm] at this
    let μ : IntegerLamination T :=
      { toCurveDiagram := D i
        isIrreducible := (D i).isIrreducible_of_image (hDn i) (hDc i) hI
        weight := fun _ => 1
        weight_pos := fun _ => one_pos
        not_isotopic := fun p q hpq =>
          absurd (Fin.ext (by have := p.2; have := q.2; have := hDn i; omega)) hpq }
    exact IntegerLamination.not_isNullSegment_of_basis b hb μ (a i) (haloop i)
  obtain ⟨K, e, hKa, -, hKv, hKns⟩ := CurveDiagram.exists_spiralUnion D a
    (fun i => hone' (hDc i) (a i)) (fun _ => 1) (fun _ => one_pos) fun _ _ => rfl
  have hK := hKns fun i _ => hnull i
  obtain ⟨T', hT', -, hmin⟩ := CurveDiagram.exists_deforms_minimal K
  have htaut : T'.IsTaut := ⟨hT'.not_isNullSegment hK.not_isNullSegment, hmin⟩
  have hns := htaut.hasNoNullSegment
  have hTa : ∀ k, T'.isArc k = false := hT'.isArc_eq_false fun k => by
    rw [← e.apply_symm_apply k, hKa, haloop]
  obtain ⟨e', he'⟩ := hT'.exists_single
  let q : Fin n ≃ Fin T'.numCurves := e.trans e'
  have hsigned : ∀ i, ClassicalSkeinAlgebra.mk ((D i).single (a i)) =
      ClassicalSkeinAlgebra.mk (T'.single (q i)) := fun i => by
    obtain ⟨x₀, hr, hr', hv⟩ := hKv i (haloop i)
    rw [pow_one] at hv
    have hd : ((D i).single (a i)).Deforms (T'.single (q i)) :=
      (CurveDiagram.Deforms.of_segmentValue (D := (D i).single (a i)) (D' := K.single (e i))
        (Equiv.refl (Fin 1))
        (fun _ => hKa i) (fun _ _ => ⟨x₀, hr, hr', hv.symm⟩)
        fun _ hk => absurd ((haloop i).symm.trans hk) (by simp)).trans (he' (e i))
    rw [← (show (T'.single (q i)).HasNoNullSegment from fun _ => hns (q i)).signedClass_eq,
      ← hd.signedClass_eq, ((D i).single (a i)).signedClass_eq_mk (subset_empty_iff.1
        ((CurveDiagram.nullCrossings_subset _).trans
          (CurveDiagram.crossingPoints_eq_empty_iff.2 (hone' (hDc i) (a i))).le))]
  have hclass : ∀ i, Φ (ClassicalSkeinAlgebra.mk (T'.single (q i))) =
      _root_.MarkedSurface.SkeinAlgebra.mk M (C i) := fun i => hsigned i ▸ hDclass i
  -- each loop and each pair has cyclic crossings
  have hsub : ∀ {m : ℕ} (f : Fin m → Fin T'.numCurves) (hf : Function.Injective f),
      mass (Φ (ClassicalSkeinAlgebra.mk (T'.select f hf))) = 1 →
        (T'.select f hf).HasCyclicCrossings := by
    intro m f hf h1
    by_contra hc
    obtain ⟨x, hx, y, hy, hxy⟩ := CurveDiagram.exists_eq_add_of_not_hasCyclicCrossings
      (hns.select hf) (fun hB => htaut.not_hasSingularBigon hB.of_select) (fun k => hTa (f k)) hc
    rw [hxy, map_add, map_add] at h1
    have := hpos x hx
    have := hpos y hy
    omega
  have hcyc : T'.HasCyclicCrossings := by
    refine ⟨fun i j _ _ _ _ _ _ => ⟨hTa i, hTa j⟩, fun i hi => ?_, fun i j hij hi hj => ?_⟩
    · obtain ⟨k, rfl⟩ := q.surjective i
      have := hsub ![q k] (Function.injective_of_subsingleton _) (by
        rw [CurveDiagram.mk_select_eq_prod, Fin.prod_univ_one]
        show mass (Φ (ClassicalSkeinAlgebra.mk (T'.single (q k)))) = 1
        rw [hclass, ← (hone k).2]
        exact hmass _ (hone k).1)
      exact this.2.1 (0 : Fin 1) hi
    · obtain ⟨k, rfl⟩ := q.surjective i
      obtain ⟨l, rfl⟩ := q.surjective j
      have hinj : Function.Injective ![q k, q l] := fun x y => by
        revert x y
        rw [Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two]
        refine ⟨⟨fun _ => rfl, fun h => absurd h hij⟩, fun h => absurd h hij.symm, fun _ => rfl⟩
      have := hsub ![q k, q l] hinj (by
        rw [CurveDiagram.mk_select_eq_prod, Fin.prod_univ_two, map_mul]
        show mass (Φ (ClassicalSkeinAlgebra.mk (T'.single (q k))) *
          Φ (ClassicalSkeinAlgebra.mk (T'.single (q l)))) = 1
        rw [hclass, hclass]
        exact htwo k l fun h => hij (by rw [h]))
      exact this.2.2 (0 : Fin 2) (1 : Fin 2) (show (0 : Fin 2) ≠ 1 by decide) hi hj
  -- the roots are the positions sought
  obtain ⟨G, hG, hroot⟩ := hns.exists_roots hcyc
  choose σ hσ hσm hl using fun i => hroot (q i)
  have hfinal : ∀ i, _root_.MarkedSurface.AmbientIsotopic M (C i) (h '' G.component (σ i)) := by
    intro i
    obtain ⟨hnull', x₀, hxD, hr, k, hk, hconj⟩ := hl i (hTa _)
    have hloopG : G.isArc (σ i) = false := (hσ i).trans (hTa _)
    have hcl := hns.mk_single_eq_chebyshev (hTa (q i)) hloopG (hone' hG (σ i)) hnull' hxD hr hk
      hconj
    have heq := hclass i
    rw [hcl, ← (hone i).2] at heq
    by_cases hdisc : ∃ f : Metric.closedBall (0 : ℂ) 1 → T.carrier, Topology.IsEmbedding f ∧
        f '' {z | ‖(z : ℂ)‖ = 1} = G.component (σ i) ∧
        (f '' {z | ‖(z : ℂ)‖ < 1} ∩ T.marked).ncard ≤ bif G.isArc (σ i) then 0 else 1
    · exfalso
      rw [hG.mk_single_eq_of_disc (fun _ => hnull') hdisc, hloopG, cond_false,
        ← map_ofNat (algebraMap ℤ (ClassicalSkeinAlgebra T)) 2,
        aeval_algebraMap_apply_eq_algebraMap_eval, Chebyshev.C_eval_two, map_ofNat,
        map_ofNat] at heq
      have h0 : _root_.MarkedSurface.IsIntegerLamination M 0 :=
        ⟨fun X hX => absurd hX (by simp), fun X hX => absurd hX (by simp)⟩
      have h2 : mass (2 : _root_.MarkedSurface.SkeinAlgebra M) = 2 := by
        rw [show (2 : _root_.MarkedSurface.SkeinAlgebra M) =
            _root_.MarkedSurface.bracelet M 0 + _root_.MarkedSurface.bracelet M 0 by
          simp [_root_.MarkedSurface.bracelet, one_add_one_eq_two], map_add, hmass _ h0]
        norm_num
      rw [heq, hmass _ (hone i).1] at h2
      norm_num at h2
    let μ : IntegerLamination T :=
      { toCurveDiagram := G.single (σ i)
        isIrreducible := ⟨hone' hG (σ i), fun _ => hdisc⟩
        weight := fun _ => k.natAbs
        weight_pos := fun _ => Int.natAbs_pos.2 hk
        not_isotopic := fun p q h => absurd (Subsingleton.elim (α := Fin 1) p q) h }
    obtain ⟨ν, hν, hμν, hνw⟩ := hmap μ fun _ => hloopG
    have hμ : μ.bracelet = aeval (ClassicalSkeinAlgebra.mk (G.single (σ i)))
        (Chebyshev.C ℤ k.natAbs) := by
      rw [IntegerLamination.bracelet, IntegerLamination.classicalProduct]
      refine (Fin.prod_univ_one _).trans ?_
      show aeval _ (bif G.isArc (σ i) then X ^ k.natAbs else Chebyshev.C ℤ k.natAbs) = _
      rw [hloopG]
      rfl
    rw [← hμ, hμν] at heq
    obtain ⟨g, hg, hg0, hgfix, hgw⟩ := (hiff _ _ hν (hone i).1).1 heq
    have hw := hgw (h '' G.component (σ i))
    rw [show ν (h '' G.component (σ i)) = k.natAbs from hνw (0 : Fin 1), Finsupp.single_apply] at hw
    split at hw
    · exact _root_.MarkedSurface.exists_isotopy_symm ⟨g, hg, hg0, hgfix, (by assumption : _ = _).symm⟩
    · exact absurd hw.symm (Int.natAbs_pos.2 hk).ne'
  refine ⟨fun i => h '' G.component (σ i), hfinal, fun i j hij => ?_⟩
  have hσne : σ i ≠ σ j := fun hσ' => hne hij (_root_.MarkedSurface.exists_isotopy_trans (hfinal i)
    (hσ' ▸ _root_.MarkedSurface.exists_isotopy_symm (hfinal j)))
  show Disjoint (h '' G.component (σ i)) (h '' G.component (σ j))
  rw [disjoint_iff_inter_eq_empty, ← image_inter h.injective, image_eq_empty,
    ← subset_empty_iff]
  intro x hx
  have hm := hG.component_inter_subset hσne hx
  rw [← (CurveDiagram.component_inter_marked_eq_empty_iff (σ i)).2 ((hσ i).trans (hTa _))]
  exact ⟨hx.1, hm⟩

end Canon.MarkedSurface

end
