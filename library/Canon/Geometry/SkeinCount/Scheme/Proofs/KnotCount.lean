/-
The skein-valued count on a family of solid tori, by degree and winding.
-/
import Canon.Geometry.SkeinCount.Witnesses.ZeroSectionSphere
import Canon.Lemmas.SingularHomology.ZeroSetClass
import Canon.Lemmas.SkeinCount.Path.Linked
import Canon.Lemmas.SkeinCount.Path.Finite
import Canon.Lemmas.SkeinCount.RelativeClass

/-!
# Degree, winding and the skein-valued count

The relative classes of a family of solid tori in the resolved conifold are told apart by the
winding of their boundary and by any degree that grows by one with the zero section.  The counts of
an adequate scheme are one element of the completed skein.

* `StatementNotions.exists_winding`: the winding of the boundary and one degree.
* `StatementNotions.bijective_degree_winding`: degree and winding tell the classes apart.
* `StatementNotions.exists_isLinkedCount_iff`: the counts of a scheme.
-/

open AlgebraicTopology Set
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions

open SkeinsOnBranes

/-- Two maps of a group onto others with the same kernel differ by an isomorphism. -/
theorem exists_addEquiv_of_ker {G H K : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup K]
    {f : G →+ H} {g : G →+ K} (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : ∀ x, g x = 0 ↔ f x = 0) : ∃ w : H ≃+ K, ∀ x, w (f x) = g x := by
  have hk : f.ker = g.ker := AddSubgroup.ext fun x => (h x).symm
  refine ⟨(QuotientAddGroup.quotientKerEquivOfSurjective f hf).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq hk).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective g hg)), fun x => ?_⟩
  have hx : (QuotientAddGroup.quotientKerEquivOfSurjective f hf).symm (f x) = (x : G ⧸ f.ker) :=
    (AddEquiv.symm_apply_eq _).2 rfl
  simp only [AddEquiv.trans_apply, hx]
  rfl

section Conifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 6)) X]
  [IsManifold (𝓡 6) ∞ X] {e : X → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)}
  {σ : ℝ → SymplecticForm (𝓡 6) X}

/-- Every class of the Lagrangians is the boundary of a relative class: the resolved conifold has no
first homology. -/
theorem surjective_boundaryClass (he : Topology.IsEmbedding e)
    (he_range : range e = ConifoldTransition.resolvedConifold)
    (B : BraneFamily σ ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)) :
    Function.Surjective B.boundaryClass := by
  obtain ⟨r⟩ := ContractibleSpace.hequiv ℝ PUnit.{1}
  let eX := (((Homeomorph.Set.univ (X × ℝ)).toHomotopyEquiv.trans
    (((ContinuousMap.HomotopyEquiv.refl X).prodCongr r).trans
      (Homeomorph.prodPUnit X).toHomotopyEquiv)).trans
    (he.toHomeomorph.trans (Homeomorph.setCongr he_range)).toHomotopyEquiv).trans
    ((ConifoldTransition.zeroSectionHomotopyEquiv fun _ hx => hx.1).symm.trans
      ConifoldTransition.zeroSectionHomeomorphSphere.toHomotopyEquiv)
  have hX : Subsingleton ((singularChainComplexB ℤ ↥(univ : Set (X × ℝ))).homology 1) := by
    have := subsingleton_singularHomology_sphere (M := ModuleCat.of ℤ (ULift.{0} ℤ)) (d := 2)
      one_ne_zero (by norm_num)
    exact (singularHomologyLinearEquivOfHomotopyEquiv _ 1 eX).toEquiv.subsingleton
  exact fun y => (relativeHomology.inclusionHomologyMap_eq_zero_iff ℤ _ _ (subset_univ _) 1 y).1
    (Subsingleton.elim _ _)

/-- **Degree and winding**: the relative classes are pairs of a degree and the winding number of
their boundary, the zero section being `(1, 0)` at each time, and the counts of a class wind as
often as its boundary. -/
theorem exists_winding (he : Topology.IsEmbedding e)
    (he_range : range e = ConifoldTransition.resolvedConifold) {P : OnePoint ℂ → X}
    (hP : Continuous P)
    (hP' : ∀ z : ℂ, e (P z) = ((1 + ‖z‖ ^ 2)⁻¹ • ![2 * z.re, -2 * z.im, ‖z‖ ^ 2 - 1], 0))
    (B : BraneFamily σ ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)) :
    ∃ (φ : B.RelativeClass ≃+ ℤ × ℤ) (w : B.BoundaryGroup ≃+ ℤ),
      (∀ A, w (B.boundaryClass A) = (φ A).2) ∧
      (∀ s, φ (B.absoluteClass s (JHolomorphic.sphereClass P)) = (1, 0)) ∧
      ∀ (A : B.RelativeClass) (S : PerturbationScheme B A) w l k (f : SeriesSpace _ _),
        S.HasCoefficientsWith k w l f.coeff → f.HasWinding (φ A).2 := by
  obtain ⟨χ, hχ⟩ := ConifoldTransition.exists_homology_equiv e he he_range
  obtain ⟨φ, hdeg, hφχ, hφ⟩ := exists_relativeClass_equiv e he he_range χ B
  obtain ⟨w, hw⟩ := exists_addEquiv_of_ker (surjective_boundaryClass he he_range B)
    (g := (AddMonoidHom.snd ℤ ℤ).comp φ.toAddMonoidHom) (Prod.snd_surjective.comp φ.surjective) hdeg
  refine ⟨φ, w, hw, fun s => ?_, hφ⟩
  rw [← hχ s P hP hP', ← hφχ]
  exact congrArg φ (congrArg (fun g => g.hom (JHolomorphic.sphereClass P))
    (relativeHomology.map_comp ℤ (⟨fun x => (x, s), continuous_id.prodMk continuous_const⟩ :
      C(X, X × ℝ)) (ContinuousMap.id _) (subset_univ ∅) (subset_univ ∅)
      (subset_univ (track B.map)) (mapsTo_univ _ _) (mapsTo_empty _ _) (mapsTo_univ _ _)
      (mapsTo_empty _ _) 2))

end Conifold

/-- **Winding and any degree that grows by one with the zero section tell the classes apart.** -/
theorem bijective_degree_winding {G H : Type*} [AddCommGroup G] [AddCommGroup H] (φ : G ≃+ ℤ × ℤ)
    (b : G → H) (k : H ≃+ ℤ) (hk : ∀ A, k (b A) = (φ A).2) {p : G} (hp : φ p = (1, 0)) {d : G → ℤ}
    (hd : ∀ A, d (A + p) = d A + 1) : Function.Bijective fun A => (d A, k (b A)) := by
  -- on the classes of one winding the degree `d` differs from the first coordinate by a constant
  have hdφ (m n : ℤ) : d (φ.symm (m, n)) = d (φ.symm (0, n)) + m := by
    have h := AddConstMapClass.map_add_zsmul (⟨d, hd⟩ : AddConstMap G ℤ _ 1) (φ.symm (0, n)) m
    have h' : φ.symm (m, n) = φ.symm (0, n) + m • p := φ.symm_apply_eq.2 (by simp [hp])
    simpa [h'] using h
  refine Function.bijective_iff_has_inverse.2
    ⟨fun p => φ.symm (p.1 - d (φ.symm (0, p.2)), p.2), fun A => ?_, fun p => ?_⟩
  · have h := hdφ (φ A).1 (φ A).2
    rw [Prod.mk.eta, φ.symm_apply_apply] at h
    exact φ.symm_apply_eq.2 (by simp [h, hk])
  · simp [hk, hdφ (p.1 - _)]

section Count

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}

/-- A map without points has class zero. -/
theorem hasClass_eq_zero {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM} {M : Type} [TopologicalSpace M]
    [ChartedSpace HM M] [IsManifold IM ∞ M] {B : BraneFamily σ IM M} {s : ℝ}
    {u : NodalMap E X} [IsEmpty u.carrier] {A : B.RelativeClass} (h : u.HasClass B s A) :
    A = 0 := by
  obtain ⟨z, hz, -, rfl⟩ := h
  rw [relativeHomology.map_eq_zero_of_mapsTo ℤ _ _ _ _ _ fun p _ => isEmptyElim p]
  rfl

/-- **The counts of an adequate scheme are one element**, at all regular parameters, if the numbers
of components of its maps are locally bounded.  It is zero if there are no maps. -/
theorem exists_isLinkedCount_iff [T2Space X] (hdim : Module.finrank ℝ E = 6)
    {B : BraneFamily σ ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)} (κ : B.LinkingForm) {A : B.RelativeClass}
    {S : PerturbationScheme B A} {P : Set S.Param} {w : S.Param → S.Point → ℤ}
    (hS : S.IsAdequate P w)
    {J : S.Param → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : S.IsHolomorphic J) (hN : ∀ l₀, ∃ N : ℕ, ∀ᶠ l in nhds l₀, ∀ u ∈ S.moduli l,
      Nat.card (ConnectedComponents (S.curve u).carrier) ≤ N) :
    ∃ g : SeriesSpace ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ),
      ((∃ l ∈ P, ∃ k, S.HasCoefficientsWith k w l g.coeff) ∨ g = 0) ∧
      ((∀ l ∈ P, S.moduli l = ∅) → g = 0) ∧
      ∀ l ∈ P, ∀ x, S.IsLinkedCount κ P w l x ↔ x = CompletedSkein.mk B.orientation g := by
  rcases P.eq_empty_or_nonempty with rfl | ⟨l₀, hl₀⟩
  · exact ⟨0, Or.inr rfl, fun _ => rfl, fun l hl => hl.elim⟩
  have hex := fun l (hl : l ∈ P) => hS.exists_hasCoefficientsWith hl
    (fun c => κ.linkingNumber (S.time l) (S.curve c)) (S.bddAbove_smoothedEuler hN l)
  obtain ⟨g, hg⟩ := hex l₀ hl₀
  have huniq : ∀ l ∈ P, ∀ f : SeriesSpace ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ),
      S.HasCoefficientsWith (fun c => κ.linkingNumber (S.time l) (S.curve c)) w l f.coeff →
      CompletedSkein.mk B.orientation f = CompletedSkein.mk B.orientation g := fun l hl f hf => by
    refine hS.mk_eq_mk_linked hdim hJ hl hl₀ (fun γ n => ?_) hf hg
    refine (PerturbationScheme.finite_topologicalType hN (isCompact_range γ.continuous) n).subset ?_
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨q.2, ⟨⟨_, ⟨q.1, rfl⟩, hq.1⟩, hq.2⟩, rfl⟩
  refine ⟨g, Or.inl ⟨l₀, hl₀, _, hg⟩, fun h => SeriesSpace.ext fun n => ?_,
    fun l hl x => ⟨fun ⟨_, _, _, f, hf, hx⟩ => hx ▸ huniq l hl f hf, fun hx => ?_⟩⟩
  · obtain ⟨link, -, hg⟩ := hg
    refine (hg n).trans (finsum_mem_eq_zero_of_forall_eq_zero fun c hc => ?_)
    exact absurd hc.1 (h l₀ hl₀ ▸ notMem_empty c)
  · obtain ⟨f, hf⟩ := hex l hl
    exact ⟨hS, hl, fun n => (hS.finite hN hl n).subset fun c hc => ⟨hc.1, hc.2.ge⟩, f, hf,
      (huniq l hl f hf).trans hx.symm⟩

end Count

end StatementNotions
