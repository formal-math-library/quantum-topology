/-
Handle slides and isotopies of trisection diagrams as those of Heegaard diagrams.
-/
import Canon.FloerAnalysis.Moves
import Canon.Lemmas.ComplementaryLemmas.TrisectionMoves.Reverse
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.LocalDiffeomorphAtInjOn

/-!
# The moves of trisection diagrams and of Heegaard diagrams

The curves of one colour of a trisection diagram are slid and isotoped as the circles of one family
of a Heegaard diagram are.  The notions for Heegaard diagrams speak of surfaces with complex charts
and allow the three boundary circles of the pair of pants in any order; those for trisection
diagrams fix the order.  They agree since the order can be permuted.

## Main results

* `ComplementaryLemmas.TrisectionMoves.isSmoothHandleslide_iff`: slides of one family of curves.
* `ComplementaryLemmas.TrisectionMoves.isHandleSlide_iff`: slides of trisection diagrams.
* `ComplementaryLemmas.TrisectionMoves.isSmoothCircleIsotopy_image_iff`: isotopies of one family of curves.
* `ComplementaryLemmas.TrisectionMoves.isIsotopic_iff`: isotopies of trisection diagrams.
-/

open Set Metric Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.TrisectionMoves

open HandleCalculus.DiagramMoves

/-- Two families with the same members, one of them without repetitions and with finitely many
indices, differ by a permutation. -/
theorem exists_perm_of_range_eq {ι X : Type*} [Finite ι] {B C : ι → X} (hB : Injective B)
    (h : range B = range C) : ∃ τ : Equiv.Perm ι, ∀ k, B (τ k) = C k := by
  choose τ hτ using fun k => h.superset (mem_range_self k)
  have hs : Surjective τ := fun k => by
    obtain ⟨k', hk'⟩ := h.subset (mem_range_self k)
    exact ⟨k', hB ((hτ k').trans hk')⟩
  exact ⟨Equiv.ofBijective τ ⟨Finite.injective_iff_surjective.2 hs, hs⟩, hτ⟩

/-- The three boundary circles lie in the disc with two holes. -/
theorem pantsCircle_subset (k : Fin 3) : pantsCircle k ⊆ Manifold3.discWithHoles 2 := by
  obtain ⟨h0, h1, h3⟩ := sphere_subset_discWithHoles_two
  fin_cases k
  exacts [h3, h0, h1]

/-- The three boundary circles are different. -/
theorem injective_pantsCircle : Injective pantsCircle := by
  have h0 : (3 : ℂ) ∈ pantsCircle 0 := mem_sphere_zero_iff_norm.2 (by norm_num)
  have h1 : (1 / 4 : ℂ) ∈ pantsCircle 1 := mem_sphere_zero_iff_norm.2 (by norm_num)
  have h01 : (3 : ℂ) ∉ pantsCircle 1 := fun h => by
    have := mem_sphere_zero_iff_norm.1 h
    norm_num at this
  have h02 : (3 : ℂ) ∉ pantsCircle 2 := fun h => by
    have := mem_sphere_iff_norm.1 h
    norm_num at this
  have h12 : (1 / 4 : ℂ) ∉ pantsCircle 2 := fun h => by
    have := mem_sphere_iff_norm.1 h
    norm_num at this
  intro k k' e
  fin_cases k <;> fin_cases k'
  · rfl
  · exact absurd (e ▸ h0) h01
  · exact absurd (e ▸ h0) h02
  · exact absurd (e.symm ▸ h0) h01
  · rfl
  · exact absurd (e ▸ h1) h12
  · exact absurd (e.symm ▸ h0) h02
  · exact absurd (e.symm ▸ h1) h12
  · rfl

variable {X R : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [TopologicalSpace R] [ChartedSpace ℂ R]

/-- **A handle slide of one family of curves**, read on a surface with complex charts: a pair of
pants on the surface itself, with its boundary circles in a fixed order. -/
theorem isSmoothHandleslide_iff [T2Space X] [IsManifold 𝓘(ℝ, ℂ) ∞ R]
    (e : X ≃ₘ⟮𝓡 2, 𝓘(ℝ, ℂ)⟯ R) {n m : ℕ} {γ : Fin n → Circle → X} {γ' : Fin m → Circle → X} :
    FloerAnalysis.IsSmoothHandleslide ∅ (fun l => e ∘ γ l) (fun l => e ∘ γ' l) ↔
      ∃ (σ : Fin n ≃ Fin m) (i j : Fin n) (P : ℂ → X), i ≠ j ∧
        (∀ l, l ≠ i → range (γ' (σ l)) = range (γ l)) ∧
        IsLocalDiffeomorphOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ P (Manifold3.discWithHoles 2) ∧
        InjOn P (Manifold3.discWithHoles 2) ∧
        P '' sphere 0 3 = range (γ' (σ i)) ∧ P '' sphere 0 (1 / 4) = range (γ i) ∧
        P '' sphere 1 (1 / 4) = range (γ j) ∧
        ∀ l, l ≠ i → l ≠ j → Disjoint (P '' Manifold3.discWithHoles 2) (range (γ l)) := by
  have hback : ∀ a : Circle → X, e.symm '' range (e ∘ a) = range a := fun a => by
    rw [← range_comp]
    exact congrArg range (funext fun u => e.symm_apply_apply (a u))
  have hb : ∀ L : ℂ →L[ℝ] ℂ, Injective L → Bijective L := fun L h =>
    ⟨h, LinearMap.injective_iff_surjective (f := (L : ℂ →ₗ[ℝ] ℂ)).1 h⟩
  constructor
  · rintro ⟨σ, j, i, hij, hl, U, P, hU, hsub, hinj, hP, hd, -, hdis, hset⟩
    have hloc : IsLocalDiffeomorphOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P (Manifold3.discWithHoles 2) := fun x =>
      Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint
        (Filter.eventually_of_mem (hU.mem_nhds (hsub x.2)) fun y hy =>
          (hP y hy).contMDiffAt (hU.mem_nhds hy))
        (hb _ (hd x (hsub x.2)))
    obtain ⟨τ, hτ⟩ := exists_perm_of_range_eq (B := fun k => P '' pantsCircle k)
      (C := ![range (e ∘ γ' (σ i)), range (e ∘ γ i), range (e ∘ γ j)])
      (fun k k' h => injective_pantsCircle (((hinj.mono hsub).image_eq_image_iff
        (pantsCircle_subset k) (pantsCircle_subset k')).1 h)) (by
        have hr : ∀ a : Fin 3 → Set R, range a = {a 0, a 1, a 2} := fun a => by
          ext x
          simp [Fin.exists_fin_succ, eq_comm]
        rw [hr, hr]
        exact hset.trans (by
          ext x
          simp only [mem_insert_iff, mem_singleton_iff]
          tauto))
    obtain ⟨f, hf⟩ := exists_isPantsMap τ
    have himg : ∀ k a, P '' pantsCircle (τ k) = range (e ∘ a) →
        (e.symm ∘ P ∘ f) '' pantsCircle k = range a := fun k a h => by
      rw [image_comp, image_comp, hf.image_circle, h, hback]
    refine ⟨σ, i, j, e.symm ∘ P ∘ f, hij.symm, fun l hli => ?_, fun x => ?_, ?_,
      himg 0 _ (hτ 0), himg 1 _ (hτ 1), himg 2 _ (hτ 2), fun l hli hlj => ?_⟩
    · rw [← hback, ← hback (γ l)]
      exact congrArg (e.symm '' ·) (hl l hli)
    · exact ((hf.isLocalDiffeomorphOn x).comp _ _ (hloc ⟨f x, hf.mapsTo x.2⟩)).comp _ _
        (e.symm.isLocalDiffeomorph _)
    · exact e.symm.injective.comp_injOn ((hinj.mono hsub).comp hf.injOn hf.mapsTo)
    · rw [← hback, image_comp, image_comp]
      exact disjoint_image_of_injective e.symm.injective
        ((hdis l hlj hli).mono_left (image_mono hf.mapsTo.image_subset))
  · rintro ⟨σ, i, j, P, hij, hl, hP, hinj, h3, h0, h1, hdis⟩
    obtain ⟨V, hV, hsub, hinjV⟩ := hinj.exists_isOpen_superset
      FloerAnalysis.isCompact_discWithHoles_two (fun x hx => (hP ⟨x, hx⟩).contMDiffAt.continuousAt)
      fun x hx => (hP ⟨x, hx⟩).exists_injOn
    let W : Set ℂ := {x | IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ P x}
    have hW : IsOpen W := isOpen_iff_mem_nhds.2 fun x ⟨Φ, hx, hΦ⟩ =>
      Filter.mem_of_superset (Φ.open_source.mem_nhds hx) fun y hy => ⟨Φ, hy, hΦ⟩
    have heP : ∀ x ∈ W, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (e ∘ P) x := fun x hx =>
      hx.comp _ _ (e.isLocalDiffeomorph _)
    refine ⟨σ, j, i, hij.symm, fun l hli => ?_, V ∩ W, e ∘ P, hV.inter hW,
      fun x hx => ⟨hsub hx, hP ⟨x, hx⟩⟩, e.injective.comp_injOn (hinjV.mono inter_subset_left),
      fun x hx => (heP x hx.2).contMDiffAt.contMDiffWithinAt,
      fun x hx => ((heP x hx.2).mfderivToContinuousLinearEquiv (by simp)).injective,
      disjoint_empty _, fun l hlj hli => ?_, ?_⟩
    · simp only [range_comp, hl l hli]
    · rw [image_comp, range_comp]
      exact disjoint_image_of_injective e.injective (hdis l hli hlj)
    · simp only [image_comp, range_comp, h3, h0, h1]
      ext x
      simp only [mem_insert_iff, mem_singleton_iff]
      tauto

/-- **Handle slides of trisection diagrams are those of Heegaard diagrams**: on a surface with
complex charts, one colour changes by a handleslide and the systems of the other colours stay. -/
theorem isHandleSlide_iff [IsManifold 𝓘(ℝ, ℂ) ∞ R] {T T' : Trisection.Diagram}
    (h : T'.surface = T.surface) (e : T.surface.carrier ≃ₘ⟮𝓡 2, 𝓘(ℝ, ℂ)⟯ R) :
    Trisection.IsHandleSlide T T' ↔ ∃ c, (∀ c', c' ≠ c → T'.systemOn h c' = T.system c') ∧
      FloerAnalysis.IsSmoothHandleslide ∅ (fun l => e ∘ T.curve c l)
        fun l => e ∘ (h ▸ T'.curve c l : Circle → T.surface.carrier) := by
  obtain ⟨⟨S, g, _, k, γ, hγ, _, hdγ, _⟩, _, _⟩ := T'
  change S = T.surface at h
  subst h
  simp only [isSmoothHandleslide_iff e]
  constructor
  · rintro ⟨_, c, i, j, P, hij, hoth, hP, hinj, hPi, hPj, hdis, hsys⟩
    obtain ⟨σ, hσi, hσ⟩ := exists_slid_numbering
      (fun l => (T.isSmoothEmbedding c l).isEmbedding.continuous)
      (fun l => (hγ c l).isEmbedding.continuous) (T.disjoint c) (hdγ c)
      (fun x hx => (hP ⟨x, hx⟩).contMDiffAt.continuousAt.continuousWithinAt) hinj hPj hdis hsys
    exact ⟨c, hoth, σ, i, j, P, hij, hσ, hP, hinj, hσi.symm, hPi, hPj, hdis⟩
  · rintro ⟨c, hoth, σ, i, j, P, hij, hσ, hP, hinj, h3, hPi, hPj, hdis⟩
    refine ⟨rfl, c, i, j, P, hij, hoth, hP, hinj, hPi, hPj, hdis, ?_⟩
    show ⋃ l, range (γ c l) = _
    rw [h3]
    ext x
    simp only [mem_iUnion, mem_union, exists_prop]
    constructor
    · rintro ⟨l, hx⟩
      obtain ⟨l, rfl⟩ := σ.surjective l
      by_cases hl : l = i
      · exact .inr (hl ▸ hx)
      · exact .inl ⟨l, hl, hσ l hl ▸ hx⟩
    · rintro (⟨l, hl, hx⟩ | hx)
      · exact ⟨σ l, (hσ l hl).symm ▸ hx⟩
      · exact ⟨σ i, hx⟩

/-- Two finite families of disjoint circles have the same union exactly when they have the same
members. -/
theorem iUnion_range_eq_iff {X ι κ : Type*} [TopologicalSpace X] [T2Space X] [Finite ι] [Finite κ]
    {a : ι → Circle → X} {b : κ → Circle → X} (ha : ∀ l, Continuous (a l))
    (hb : ∀ l, Continuous (b l))
    (hda : Pairwise fun l l' => Disjoint (range (a l)) (range (a l')))
    (hdb : Pairwise fun l l' => Disjoint (range (b l)) (range (b l'))) :
    ⋃ l, range (a l) = ⋃ l, range (b l) ↔ range (range ∘ a) = range (range ∘ b) := by
  have := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  constructor
  · intro h
    obtain ⟨σ, hσ⟩ := exists_equiv_of_iUnion_eq (A := fun l => range (a l))
      (B := fun l => range (b l))
      (fun l => ⟨(isCompact_range (ha l)).isClosed, isConnected_range (ha l)⟩)
      (fun l => ⟨(isCompact_range (hb l)).isClosed, isConnected_range (hb l)⟩) hda hdb h
    rw [← σ.surjective.range_comp (range ∘ b)]
    exact congrArg range (funext fun l => (hσ l).symm)
  · intro h
    exact (sUnion_range _).symm.trans ((congrArg sUnion h).trans (sUnion_range _))

/-- A diffeomorphism onto a surface with complex charts keeps smoothly embedded circles. -/
theorem isSmoothEmbedding_comp_iff [T2Space X] [IsManifold (𝓡 2) ∞ X] [IsManifold 𝓘(ℝ, ℂ) ∞ R]
    (e : X ≃ₘ⟮𝓡 2, 𝓘(ℝ, ℂ)⟯ R) {a : Circle → X} :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (e ∘ a) ↔
      Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ a := by
  have := e.toHomeomorph.t2Space
  rw [Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp),
    Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp),
    e.contMDiff_diffeomorph_comp_iff (by simp), (show Injective e from e.injective).of_comp_iff]
  refine and_congr_right fun hs => and_congr_right fun _ => forall_congr' fun x => ?_
  rw [mfderiv_comp x (e.contMDiff.mdifferentiable (by simp) _) (hs.mdifferentiable (by simp) _),
    ← e.mfderivToContinuousLinearEquiv_coe (by simp)]
  exact (e.mfderivToContinuousLinearEquiv (by simp) (a x)).injective.of_comp_iff _

/-- **An isotopy of one family of curves off a set**, read on a surface with complex charts: a
smooth family of disjoint circles on the surface itself that never meet the set. -/
theorem isSmoothCircleIsotopy_image_iff [T2Space X] [IsManifold (𝓡 2) ∞ X]
    [IsManifold 𝓘(ℝ, ℂ) ∞ R] (e : X ≃ₘ⟮𝓡 2, 𝓘(ℝ, ℂ)⟯ R) (A : Set X) {n m : ℕ}
    {γ : Fin n → Circle → X} {γ' : Fin m → Circle → X}
    (hγ : ∀ l, Continuous (γ l)) (hγ' : ∀ l, Continuous (γ' l))
    (hd : Pairwise fun l l' => Disjoint (range (γ l)) (range (γ l')))
    (hd' : Pairwise fun l l' => Disjoint (range (γ' l)) (range (γ' l'))) :
    FloerAnalysis.IsSmoothCircleIsotopy (e '' A) (fun l => e ∘ γ l) (fun l => e ∘ γ' l) ↔
      ∃ F : Fin n → ℝ → Circle → X,
        (∀ i, ContMDiff (𝓘(ℝ).prod (𝓡 1)) (𝓡 2) ∞ fun p : ℝ × Circle => F i p.1 p.2) ∧
        (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (F i t)) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, Pairwise fun i j => Disjoint (range (F i t)) (range (F j t))) ∧
        (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, Disjoint (range (F i t)) A) ∧
        ⋃ i, range (F i 0) = ⋃ l, range (γ l) ∧ ⋃ i, range (F i 1) = ⋃ l, range (γ' l) := by
  have hinj : Injective e := e.injective
  have himg : ∀ {k : ℕ} (a : Fin k → Circle → X), range (range ∘ fun l => e ∘ a l) =
      image e '' range (range ∘ a) := fun a => by
    rw [← range_comp]
    exact congrArg range (funext fun l => range_comp e (a l))
  have hends : ∀ {k : ℕ} {a : Fin n → Circle → X} {b : Fin k → Circle → X},
      (∀ l, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (a l)) → (∀ l, Continuous (b l)) →
      (Pairwise fun l l' => Disjoint (range (a l)) (range (a l'))) →
      (Pairwise fun l l' => Disjoint (range (b l)) (range (b l'))) →
      (range (range ∘ fun l => e ∘ a l) = range (range ∘ fun l => e ∘ b l) ↔
        ⋃ l, range (a l) = ⋃ l, range (b l)) := fun ha hb hda hdb => by
    rw [himg, himg, (image_injective.2 (image_injective.2 hinj)).eq_iff,
      iUnion_range_eq_iff (fun l => (ha l).isEmbedding.continuous) hb hda hdb]
  have hdis : ∀ (a : Circle → X) (B : Set X), Disjoint (range (e ∘ a)) (e '' B) ↔
      Disjoint (range a) B := fun a B => by rw [range_comp, disjoint_image_iff hinj]
  have hdis' : ∀ a b : Circle → X, Disjoint (range (e ∘ a)) (range (e ∘ b)) ↔
      Disjoint (range a) (range b) := fun a b => by rw [range_comp e b, hdis]
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  constructor
  · rintro ⟨F, hF, h0, h1, ht⟩
    obtain ⟨G, rfl⟩ : ∃ G : Fin n → ℝ → Circle → X, F = fun i p => e (G i p.1 p.2) :=
      ⟨fun i t u => e.symm (F i (t, u)), by funext i p; simp⟩
    have hG : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (G i t) :=
      fun i t hts => (isSmoothEmbedding_comp_iff e).1 ((ht t hts).1 i).1
    have hGd : ∀ t ∈ Icc (0 : ℝ) 1, Pairwise fun i j =>
        Disjoint (range (G i t)) (range (G j t)) := fun t hts i j hij =>
      (hdis' _ _).1 ((ht t hts).2 hij)
    exact ⟨G, fun i => (e.contMDiff_diffeomorph_comp_iff (by simp)).1 (hF i), hG, hGd,
      fun i t hts => (hdis _ _).1 ((ht t hts).1 i).2,
      (hends (fun i => hG i 0 h01.1) hγ (hGd 0 h01.1) hd).1 h0,
      (hends (fun i => hG i 1 h01.2) hγ' (hGd 1 h01.2) hd').1 h1⟩
  · rintro ⟨G, hF, hG, hGd, hA, h0, h1⟩
    exact ⟨fun i p => e (G i p.1 p.2), fun i => e.contMDiff.comp (hF i),
      (hends (fun i => hG i 0 h01.1) hγ (hGd 0 h01.1) hd).2 h0,
      (hends (fun i => hG i 1 h01.2) hγ' (hGd 1 h01.2) hd').2 h1, fun t hts =>
      ⟨fun i => ⟨(isSmoothEmbedding_comp_iff e).2 (hG i t hts), (hdis _ _).2 (hA i t hts)⟩,
        fun i j hij => (hdis' _ _).2 (hGd t hts hij)⟩⟩

/-- **An isotopy of one family of curves**, read on a surface with complex charts: a smooth family
of circles on the surface itself. -/
theorem isSmoothCircleIsotopy_iff [T2Space X] [IsManifold (𝓡 2) ∞ X] [IsManifold 𝓘(ℝ, ℂ) ∞ R]
    (e : X ≃ₘ⟮𝓡 2, 𝓘(ℝ, ℂ)⟯ R) {n m : ℕ} {γ : Fin n → Circle → X} {γ' : Fin m → Circle → X}
    (hγ : ∀ l, Continuous (γ l)) (hγ' : ∀ l, Continuous (γ' l))
    (hd : Pairwise fun l l' => Disjoint (range (γ l)) (range (γ l')))
    (hd' : Pairwise fun l l' => Disjoint (range (γ' l)) (range (γ' l'))) :
    FloerAnalysis.IsSmoothCircleIsotopy ∅ (fun l => e ∘ γ l) (fun l => e ∘ γ' l) ↔
      ∃ F : Fin n → ℝ → Circle → X,
        (∀ i, ContMDiff (𝓘(ℝ).prod (𝓡 1)) (𝓡 2) ∞ fun p : ℝ × Circle => F i p.1 p.2) ∧
        (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (F i t)) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, Pairwise fun i j => Disjoint (range (F i t)) (range (F j t))) ∧
        ⋃ i, range (F i 0) = ⋃ l, range (γ l) ∧ ⋃ i, range (F i 1) = ⋃ l, range (γ' l) := by
  have h := isSmoothCircleIsotopy_image_iff e ∅ hγ hγ' hd hd'
  simpa only [image_empty, disjoint_empty, implies_true, true_and] using h

/-- **Isotopies of trisection diagrams are those of Heegaard diagrams**: on a surface with complex
charts, the curves of every colour move by an isotopy. -/
theorem isIsotopic_iff [IsManifold 𝓘(ℝ, ℂ) ∞ R] {T T' : Trisection.Diagram}
    (h : T'.surface = T.surface) (e : T.surface.carrier ≃ₘ⟮𝓡 2, 𝓘(ℝ, ℂ)⟯ R) :
    Trisection.IsIsotopic T T' ↔
      ∀ c, FloerAnalysis.IsSmoothCircleIsotopy ∅ (fun l => e ∘ T.curve c l)
        fun l => e ∘ (h ▸ T'.curve c l : Circle → T.surface.carrier) := by
  obtain ⟨⟨S, g, _, k, γ, hγ, _, hdγ, _⟩, _, _⟩ := T'
  change S = T.surface at h
  subst h
  simp only [fun c => isSmoothCircleIsotopy_iff e
    (fun l => (T.isSmoothEmbedding c l).isEmbedding.continuous)
    (fun l => (hγ c l).isEmbedding.continuous) (T.disjoint c) (hdγ c)]
  constructor
  · rintro ⟨_, F, hF, he, hd, h0, h1⟩ c
    exact ⟨F c, hF c, he c, hd c, h0 c, h1 c⟩
  · intro H
    choose F hF he hd h0 h1 using H
    exact ⟨rfl, F, hF, he, hd, h0, h1⟩

end ComplementaryLemmas.TrisectionMoves
