/-
Tests for the parts of a holonomy manifold.
-/
import Canon.Geometry.Manifold.LoopGroup.HolonomyParts
import Canon.Geometry.Manifold.LoopGroup.Correspondence.Sanity
import Canon.Lemmas.Geometry.Manifold.LoopGroup.CorrespondenceModels
import Canon.Lemmas.Geometry.Manifold.LoopGroup.CorrespondenceParts
import Canon.Lemmas.Geometry.Manifold.LoopGroup.CorrespondenceSum
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.ClassExamples
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.ModuliSpace
import Canon.Lemmas.FurtherNotions.LoopGroup.SinglePart
import Canon.Lemmas.FurtherNotions.LoopGroup.UnitQuaternionClass
import Canon.Lemmas.StatementNotions.LoopGroup.InducedForm

/-!
# Tests for the parts of a holonomy manifold

* The loop group space over a point of the circle has parts; all their moment values are that
  point, and one of them is nonempty, so parts that are all empty or sit over another point are
  none.
* Every point lies over exactly one part, and the parts are the quotient by the based loops with
  the residual action and the holonomy as a map to `G` that is equivariant for conjugation.
* An induced form is unique and makes a part the holonomy manifold of the equivalence theorem;
  for a proper moment map it exists and is quasi-Hamiltonian.  On the torus that is the double of
  the circle the zero form is not induced.
* Every compact quasi-Hamiltonian space is a part with its own form as the induced one: for every
  compact connected group a conjugacy class, with the known values of its form, the space `G^{2g}`
  of flat connections on a surface with one boundary circle, and the double.
* For a proper moment map an induced form has, on the vector fields of the action, the values that
  the moment map condition of a conjugacy class prescribes; on a class of `SU(2)` it is not zero,
  and neither its opposite nor the zero form is induced.
* Two choices of parts of a space with proper moment map are isomorphic with their induced forms.
* For a proper moment map every choice of parts gives, with no further datum, one space of each
  part that is the holonomy manifold of the points over it.
* The space of a part is the part: every point over the part gives one of it, and it is the
  holonomy manifold exactly for the induced form.
-/

namespace LieGroup.HolonomyPartsSanity

open Set Function SobolevCircle
open scoped Manifold ContDiff commutatorElement Quaternion

noncomputable section

attribute [local instance 2000] chartedSpaceSelf

variable {s : ℝ} [hs : Fact (1 / 2 < s)]

section General

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G]
  [T2Space G] {m : OrthogonalStructure 𝓘(ℝ, E) G} {N : HamiltonianLoopSpace.{0} m s}

/-- Every point of the loop group space lies over exactly one part. -/
theorem existsUnique_mem (P : HolonomyParts N) (x : N.carrier) :
    ∃! d, x ∈ P.preimage d := by
  have hx : x ∈ (⨆ d, P.preimage d) := P.iSup_eq_top.symm ▸ TopologicalSpace.Opens.mem_top x
  obtain ⟨d, hd⟩ := TopologicalSpace.Opens.mem_iSup.1 hx
  refine ⟨d, hd, fun d' hd' => by_contra fun hne => ?_⟩
  exact (disjoint_iff.1 (P.pairwise_disjoint hne)).le ⟨hd', hd⟩

/-- Parts of a nonempty space are not all empty. -/
theorem exists_nonempty_part (P : HolonomyParts N) (x : N.carrier) :
    ∃ d, Nonempty (P.part d) :=
  ⟨_, ⟨P.proj _ ⟨x, (existsUnique_mem P x).exists.choose_spec⟩⟩⟩

/-- The source's notion given back: the parts together are the quotient `N / ΩG`, the loops act on
them through their value at `0`, and their moment values are the holonomies. -/
theorem exists_equiv_quotient (P : HolonomyParts N) :
    ∃ f : (Σ d, (P.part d)) ≃ HolonomyQuotient E G s N.carrier,
      ∀ d x (hx : x ∈ P.preimage d), f ⟨d, P.proj d ⟨x, hx⟩⟩ = Quotient.mk _ x ∧
        (∀ γ : SobolevLoop E G s,
          f ⟨d, γ (0 : AddCircle (1 : ℝ)) • P.proj d ⟨x, hx⟩⟩ = Quotient.mk _ (γ • x)) ∧
        P.momentMap d (P.proj d ⟨x, hx⟩) = loopHolonomy (N.momentMap x) 1 := by
  let g : (Σ d, (P.preimage d)) → Σ d, (P.part d) := fun z => ⟨z.1, P.proj z.1 z.2⟩
  have hH := P.isHolonomyManifold
  have hsurj : Surjective g := fun ⟨d, p⟩ => by
    obtain ⟨z, hz⟩ := (hH d).surjective p
    exact ⟨⟨d, z⟩, Sigma.ext rfl (heq_of_eq hz)⟩
  have hfib : ∀ z w : Σ d, (P.preimage d), g z = g w ↔
      (Quotient.mk _ (z.2 : N.carrier) : HolonomyQuotient E G s N.carrier) =
        Quotient.mk _ (w.2 : N.carrier) := by
    rintro ⟨d, z⟩ ⟨d', w⟩
    constructor
    · intro h
      obtain rfl : d = d' := congrArg Sigma.fst h
      obtain ⟨γ, hγ, hzw⟩ := ((hH d).eq_iff z w).1 (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
      refine (Quotient.sound ?_).symm
      exact MulAction.mem_orbit_iff.2 ⟨⟨γ, hγ⟩, congrArg Subtype.val hzw⟩
    · intro h
      obtain ⟨γ, hγ⟩ := Quotient.exact h.symm
      have hw : (γ : SobolevLoop E G s) • (z : N.carrier) = (w : N.carrier) := hγ
      obtain rfl : d = d' := (existsUnique_mem P (w : N.carrier)).unique
        (hw ▸ P.smul_mem d _ _ z.2) w.2
      exact Sigma.ext rfl (heq_of_eq (((hH d).eq_iff z w).2 ⟨γ, γ.2, Subtype.ext hw⟩))
  let f : (Σ d, (P.part d)) → HolonomyQuotient E G s N.carrier :=
    fun p => Quotient.mk _ ((surjInv hsurj p).2 : N.carrier)
  have hf : ∀ z : Σ d, (P.preimage d), f (g z) = Quotient.mk _ (z.2 : N.carrier) := fun z =>
    (hfib _ z).1 (surjInv_eq hsurj (g z))
  have hbij : Bijective f := by
    refine ⟨fun a b h => ?_, fun y => ?_⟩
    · rw [← surjInv_eq hsurj a, ← surjInv_eq hsurj b]
      exact (hfib _ _).2 h
    · obtain ⟨x, rfl⟩ := Quotient.exists_rep y
      exact ⟨g ⟨_, x, (existsUnique_mem P x).exists.choose_spec⟩, hf _⟩
  refine ⟨Equiv.ofBijective f hbij, fun d x hx => ⟨hf ⟨d, x, hx⟩, fun γ => ?_,
    (hH d).momentMap_eq ⟨x, hx⟩⟩⟩
  show f ⟨d, _⟩ = _
  rw [← (hH d).map_smul γ ⟨x, hx⟩]
  exact hf ⟨d, γ • x, P.smul_mem d γ x hx⟩

/-- An induced form makes a part with its action and map the holonomy manifold of the
equivalence theorem, and only an induced form does. -/
theorem isHolonomyManifoldOf_iff (P : HolonomyParts N) (d : ℕ)
    (τ : (p : P.part d) → TangentSpace (𝓡 d) p [⋀^Fin 2]→L[ℝ] ℝ)
    (h : IsQuasiHamiltonian (𝓡 d) m τ (P.momentMap d)) :
    QuasiHamiltonianSpace.IsHolonomyManifoldOf ⟨P.part d, τ, P.momentMap d, h⟩
        (N.restrict _ (P.smul_mem d)) (P.proj d) ↔ P.IsInducedForm d τ :=
  ⟨fun H => H.2, fun H => ⟨P.isHolonomyManifold d, H⟩⟩

/-- The space of a part with a two-form is the holonomy manifold of the points over that part
exactly when the form is the induced one. -/
theorem isHolonomyManifoldOf_space_iff (P : HolonomyParts N) (d : ℕ)
    (τ : (p : P.part d) → TangentSpace (𝓡 d) p [⋀^Fin 2]→L[ℝ] ℝ)
    (h : IsQuasiHamiltonian (𝓡 d) m τ (P.momentMap d)) :
    (P.space d τ h).IsHolonomyManifoldOf (N.restrict _ (P.smul_mem d)) (P.proj d) ↔
      P.IsInducedForm d τ :=
  isHolonomyManifoldOf_iff P d τ h

/-- A point of the loop group space over a part gives a point of the space of that part. -/
theorem nonempty_space (P : HolonomyParts N) (d : ℕ)
    (τ : (p : P.part d) → TangentSpace (𝓡 d) p [⋀^Fin 2]→L[ℝ] ℝ)
    (h : IsQuasiHamiltonian (𝓡 d) m τ (P.momentMap d)) (x : N.carrier) (hx : x ∈ P.preimage d) :
    Nonempty (P.space d τ h).carrier :=
  ⟨P.proj d ⟨x, hx⟩⟩

/-- There is at most one induced form. -/
theorem isInducedForm_unique (P : HolonomyParts N) (d : ℕ)
    (τ τ' : (p : P.part d) → TangentSpace (𝓡 d) p [⋀^Fin 2]→L[ℝ] ℝ)
    (h : P.IsInducedForm d τ) (h' : P.IsInducedForm d τ') : τ = τ' := by
  funext p
  obtain ⟨x, rfl⟩ := (P.isHolonomyManifold d).surjective p
  ext w
  choose u hu using fun i => (P.isHolonomyManifold d).surjective_mfderiv x (w i)
  have := congrArg (fun f => f u) (congrFun (h.trans h'.symm) x)
  simp only [Manifold.pullback_apply, hu] at this
  exact this

variable [ConnectedSpace G]

omit [ConnectedSpace G] in
/-- The map to `G` of a part is equivariant for conjugation. -/
theorem momentMap_smul_part (P : HolonomyParts N) (d : ℕ) (g : G) (p : P.part d) :
    P.momentMap d (g • p) = g * P.momentMap d p * g⁻¹ := by
  obtain ⟨x, rfl⟩ := (P.isHolonomyManifold d).surjective p
  obtain ⟨c, -, hc⟩ := SobolevLoop.exists_constLoop (E := E) (G := G) (s := s)
  obtain ⟨γ, rfl⟩ : ∃ γ : SobolevLoop E G s, γ (0 : AddCircle (1 : ℝ)) = g := ⟨c g, hc g 0⟩
  rw [← (P.isHolonomyManifold d).map_smul γ x, (P.isHolonomyManifold d).momentMap_eq,
    (P.isHolonomyManifold d).momentMap_eq,
    (P.isHolonomyManifold d).isHamiltonian.momentMap_smul, loopHolonomy_gaugeAction]

/-- A space with proper moment map has parts, compact and quasi-Hamiltonian for induced forms. -/
theorem exists_parts (hm : ∀ X, X ≠ 0 → 0 < m.form X X) (hN : IsProperMap N.momentMap) :
    ∃ P : HolonomyParts N, ∀ d, CompactSpace (P.part d) ∧
      ∃ τ, P.IsInducedForm d τ ∧ IsQuasiHamiltonian (𝓡 d) m τ (P.momentMap d) := by
  obtain ⟨P, e, h⟩ := HolonomyParts.exists_of_isProperMap hm N hN
  exact ⟨P, fun d => ⟨(h d).2.1, (h d).2.2.imp fun τ hτ => ⟨hτ.1, hτ.2.2⟩⟩⟩

/-- For a proper moment map the axioms of the space of a part follow from the law
`q^* τ = σ + Ψ^* ϖ` alone: one form obeys it, it has the axioms, and its space is the holonomy
manifold of the points over the part. -/
theorem existsUnique_space (hm : ∀ X, X ≠ 0 → 0 < m.form X X) (hN : IsProperMap N.momentMap)
    (P : HolonomyParts N) (d : ℕ) :
    ∃! τ : (p : P.part d) → TangentSpace (𝓡 d) p [⋀^Fin 2]→L[ℝ] ℝ,
      ∃ h : IsQuasiHamiltonian (𝓡 d) m τ (P.momentMap d),
        (P.space d τ h).IsHolonomyManifoldOf (N.restrict _ (P.smul_mem d)) (P.proj d) := by
  obtain ⟨τ, hτ, hQ, hu⟩ := StatementNotions.LoopGroup.exists_isInducedForm hm hN P d
  exact ⟨τ, ⟨hQ, P.isHolonomyManifold d, hτ⟩, fun τ' ⟨_, h'⟩ => hu τ' h'.2⟩

/-- Parts with their induced forms are unique up to isomorphism. -/
theorem isIsomorphic_part (hN : IsProperMap N.momentMap) (P P' : HolonomyParts N)
    (τ : ∀ d, (p : P.part d) → TangentSpace (𝓡 d) p [⋀^Fin 2]→L[ℝ] ℝ)
    (τ' : ∀ d, (p : P'.part d) → TangentSpace (𝓡 d) p [⋀^Fin 2]→L[ℝ] ℝ)
    (h : ∀ d, IsQuasiHamiltonian (𝓡 d) m (τ d) (P.momentMap d))
    (h' : ∀ d, IsQuasiHamiltonian (𝓡 d) m (τ' d) (P'.momentMap d))
    (hτ : ∀ d, P.IsInducedForm d (τ d)) (hτ' : ∀ d, P'.IsInducedForm d (τ' d)) (d : ℕ) :
    (P.space d (τ d) (h d)).IsIsomorphic (P'.space d (τ' d) (h' d)) :=
  (HamiltonianLoopSpace.isIsomorphic_iff_forall_isIsomorphic
    (M := fun d => P.space d (τ d) (h d)) (M' := fun d => P'.space d (τ' d) (h' d)) hN hN
    P.pairwise_disjoint
    P.iSup_eq_top P'.pairwise_disjoint P'.iSup_eq_top
    (fun d => ⟨P.isHolonomyManifold d, hτ d⟩) fun d => ⟨P'.isHolonomyManifold d, hτ' d⟩).1
    (CorrespondenceSanity.isIsomorphic_refl_loop N) d

/-- **Computed values.** An induced form pairs two generating fields by the formula of conjugacy
classes at the holonomy. -/
theorem isInducedForm_apply_generatingVectorField {N : HamiltonianLoopSpace.{0} m s}
    (hm : ∀ X, X ≠ 0 → 0 < m.form X X) (hN : IsProperMap N.momentMap) (P : HolonomyParts N) (d : ℕ)
    (τ : (p : P.part d) → TangentSpace (𝓡 d) p [⋀^Fin 2]→L[ℝ] ℝ) (hτ : P.IsInducedForm d τ)
    (p : P.part d) (ξ η : GroupLieAlgebra 𝓘(ℝ, E) G) :
    τ p ![generatingVectorField 𝓘(ℝ, E) (𝓡 d) ξ p, generatingVectorField 𝓘(ℝ, E) (𝓡 d) η p] =
      1 / 2 * (m.form (adjointRep 𝓘(ℝ, E) (P.momentMap d p) ξ) η -
        m.form (adjointRep 𝓘(ℝ, E) (P.momentMap d p) η) ξ) := by
  obtain ⟨τ', -, hQ, hu⟩ := StatementNotions.LoopGroup.exists_isInducedForm hm hN P d
  obtain rfl := hu τ hτ
  exact hQ.apply_generatingVectorField_pair p ξ η

/-- Every compact quasi-Hamiltonian space is the space of a part of a loop group space with proper
moment map, and its own two-form is the induced one. -/
theorem exists_space_eq (hm : ∀ X, X ≠ 0 → 0 < m.form X X)
    (hE : 0 < Module.finrank ℝ E) {d : ℕ} (M : QuasiHamiltonianSpace.{0} m d)
    [CompactSpace M.carrier] :
    ∃ (N : HamiltonianLoopSpace.{0} m s) (P : HolonomyParts N)
      (τ : (p : P.part d) → TangentSpace (𝓡 d) p [⋀^Fin 2]→L[ℝ] ℝ)
      (h : IsQuasiHamiltonian (𝓡 d) m τ (P.momentMap d)),
      IsProperMap N.momentMap ∧ P.IsInducedForm d τ ∧ P.space d τ h = M := by
  obtain ⟨F, N, V, hV, q, hF, hp, hd, hcov, hH⟩ :=
    FurtherNotions.LoopGroup.exists_single_part (s := s) hm hE M
  exact ⟨N,
    { part := fun k => (F k).carrier
      momentMap := fun k => (F k).momentMap
      preimage := V
      smul_mem := hV
      proj := q
      pairwise_disjoint := hd
      iSup_eq_top := hcov
      isHolonomyManifold := fun k => (hH k).1 }, (F d).form, (F d).isQuasiHamiltonian, hp,
    (hH d).2, hF⟩

/-- Example. The conjugacy class of `c` in any compact connected group of positive dimension is a
part, over the connections with holonomy in the class; the vector fields of the action span its
tangent spaces, so the induced form is that of the class. -/
theorem exists_conjugacyClass_part (hm : ∀ X, X ≠ 0 → 0 < m.form X X)
    (hE : 0 < Module.finrank ℝ E) (c : G) :
    ∃ (N : HamiltonianLoopSpace.{0} m s) (P : HolonomyParts N) (d : ℕ)
      (τ : (p : P.part d) → TangentSpace (𝓡 d) p [⋀^Fin 2]→L[ℝ] ℝ)
      (e : P.part d ≃ₜ conjugatesOf c), IsProperMap N.momentMap ∧ P.IsInducedForm d τ ∧
      ∀ p : P.part d, (e p : G) = P.momentMap d p ∧
        Surjective fun ξ : GroupLieAlgebra 𝓘(ℝ, E) G =>
          generatingVectorField 𝓘(ℝ, E) (𝓡 d) ξ p := by
  obtain ⟨d, M, N₀, q, e, hF, hH, hp, he, h⟩ :=
    HamiltonianLoopSpace.exists_classLoopSpace (s := s) hm c
  have : CompactSpace M.carrier := by
    have := (N₀.isHamiltonian.exists_holonomyManifold hm hp).2.2.1
    obtain ⟨f, -⟩ := hH.exists_homeomorph hm hp
    exact f.compactSpace
  obtain ⟨N, P, τ, hQ, hN, hτ, rfl⟩ := exists_space_eq (s := s) hm hE M
  exact ⟨N, P, d, τ, e, hN, hτ, fun p => ⟨he p, (h p).1⟩⟩

/-- Example. The flat connections on a surface of genus `g` with one boundary circle, modulo the
gauge transformations that are trivial at a point of it, are a part: it is `G^{2g}` with conjugation
and the product of the commutators as map to `G`. -/
theorem exists_surface_part (hm : ∀ X, X ≠ 0 → 0 < m.form X X)
    (hE : 0 < Module.finrank ℝ E) (g : ℕ) :
    ∃ (N : HamiltonianLoopSpace.{0} m s) (P : HolonomyParts N) (d : ℕ)
      (τ : (p : P.part d) → TangentSpace (𝓡 d) p [⋀^Fin 2]→L[ℝ] ℝ)
      (e : P.part d ≃ₜ (Fin g → G × G)), P.IsInducedForm d τ ∧
      (∀ (a : G) p i, e (a • p) i = (a * (e p i).1 * a⁻¹, a * (e p i).2 * a⁻¹)) ∧
        ∀ p, P.momentMap d p = (List.ofFn fun i => ⁅(e p i).1, (e p i).2⁆).prod := by
  obtain ⟨d, ch, mf, τ₀, -, -, -, -, -, -, hQ⟩ :=
    exists_moduliSpace (g := g) m hm (Fin.elim0 : Fin 0 → G)
  obtain ⟨M, e, he⟩ : ∃ (M : QuasiHamiltonianSpace.{0} m d) (e : M.carrier ≃ₜ (Fin g → G × G)),
      (∀ (a : G) p i, e (a • p) i = (a * (e p i).1 * a⁻¹, a * (e p i).2 * a⁻¹)) ∧
        ∀ p, M.momentMap p = (List.ofFn fun i => ⁅(e p i).1, (e p i).2⁆).prod :=
    ⟨{ carrier := (Fin g → G × G) × ((j : Fin 0) → MulAction.orbit (ConjAct G) (Fin.elim0 j : G))
       chartedSpace := ch
       isManifold := mf
       mulAction := MulAction.compHom _ (ConjAct.toConjAct (G := G)).toMonoidHom
       form := _
       momentMap := _
       isQuasiHamiltonian := hQ }, Homeomorph.prodUnique _ _, fun _ _ _ => rfl, fun _ => mul_one _⟩
  have : CompactSpace M.carrier := e.symm.compactSpace
  obtain ⟨N, P, τ, hQ, -, hτ, rfl⟩ := exists_space_eq (s := s) hm hE M
  exact ⟨N, P, d, τ, e, hτ, he⟩

/-- Example. For the torus with one boundary circle the part is `G × G` with the commutator, and
the induced form is that of the double. -/
theorem exists_double_part (hm : ∀ X, X ≠ 0 → 0 < m.form X X)
    (hE : 0 < Module.finrank ℝ E) :
    ∃ (N : HamiltonianLoopSpace.{0} m s) (P : HolonomyParts N) (d : ℕ) (e : P.part d ≃ₜ G × G),
      (∀ p, P.momentMap d p = (e p).1 * (e p).2 * (e p).1⁻¹ * (e p).2⁻¹) ∧
        P.IsInducedForm d
          (Manifold.pullback (𝓡 d) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) e m.doubleTwoForm) := by
  obtain ⟨d, M, e, -, -, -, he, hf⟩ := CorrespondenceSanity.exists_double m hm
  have : CompactSpace M.carrier := e.symm.compactSpace
  obtain ⟨N, P, τ, hQ, -, hτ, rfl⟩ := exists_space_eq (s := s) hm hE M
  exact ⟨N, P, d, e, he, hf ▸ hτ⟩

end General

section SpecialUnitary

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.lieGroup_infty_unitSphere

/-- On the class of `(3 + 4 i) / 5` in `SU(2)` the induced form is not zero, and neither its
opposite nor the zero form is induced. -/
theorem exists_class_not_isInducedForm :
    ∃ (m : OrthogonalStructure (𝓡 3) (Metric.sphere (0 : ℍ[ℝ]) 1))
      (N : HamiltonianLoopSpace.{0} m s) (P : HolonomyParts N) (d : ℕ)
      (τ : (p : P.part d) → TangentSpace (𝓡 d) p [⋀^Fin 2]→L[ℝ] ℝ), P.IsInducedForm d τ ∧
      Set.range (P.momentMap d) = conjugatesOf FurtherNotions.LoopGroup.oblique ∧
      ¬ P.IsInducedForm d (-τ) ∧ ¬ P.IsInducedForm d 0 := by
  obtain ⟨m, hm⟩ := exists_orthogonalStructure_unitQuaternions
  have : ConnectedSpace (Metric.sphere (0 : ℍ[ℝ]) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere (by
      rw [Quaternion.rank_eq_four]; norm_num) 0 zero_le_one)
  obtain ⟨N, P, d, τ, e, hN, hτ, he⟩ := exists_conjugacyClass_part (s := s) hm (by simp)
    FurtherNotions.LoopGroup.oblique
  obtain ⟨ξ, η, hne⟩ := FurtherNotions.LoopGroup.exists_pairing_ne m
  have h0 : τ ≠ 0 := fun h => by
    have := isInducedForm_apply_generatingVectorField hm hN P d τ hτ
      (e.symm ⟨_, mem_conjugatesOf_self⟩) ξ η
    rw [h, ← (he _).1, e.apply_symm_apply] at this
    refine hne (sub_eq_zero.1 ?_)
    simpa using this.symm
  refine ⟨m, N, P, d, τ, hτ, ?_, fun h => h0 ?_, fun h => h0 (isInducedForm_unique P d _ _ hτ h)⟩
  · ext x
    refine ⟨?_, fun hx => ⟨e.symm ⟨x, hx⟩, by rw [← (he _).1, e.apply_symm_apply]⟩⟩
    rintro ⟨p, rfl⟩
    exact (he p).1 ▸ (e p).2
  · have h1 := isInducedForm_unique P d _ _ hτ h
    funext p
    ext v
    have h2 : τ p v = -τ p v := congrArg (fun σ => σ p v) h1
    exact self_eq_neg.1 h2

end SpecialUnitary

/-- Non-example. For the circle empty parts are no parts of a nonempty space. -/
theorem exists_nonempty_circle_part {N : HamiltonianLoopSpace.{0} circleInner s}
    (P : HolonomyParts N) (x : N.carrier) : ∃ d, Nonempty (P.part d) :=
  exists_nonempty_part P x

/-- Non-example. Over the holonomy manifold `X` no parts take other moment values: parts sitting
over another point are none. -/
theorem momentMap_part_mem_range {N : HamiltonianLoopSpace.{0} circleInner s}
    {X : QuasiHamiltonianSpace.{0} circleInner 0} {q : N.carrier → X.carrier}
    (h : X.IsHolonomyManifoldOf N q) (P : HolonomyParts N) :
    ∀ d (p : (P.part d)), P.momentMap d p ∈ range X.momentMap := fun d p => by
  obtain ⟨y, rfl⟩ := (P.isHolonomyManifold d).surjective p
  exact ⟨q y.1, (h.1.momentMap_eq y.1).trans ((P.isHolonomyManifold d).momentMap_eq y).symm⟩

/-- Example. The loop group space over a point `a` of the circle has parts, not all empty, and
whatever the parts, their moment values are `a`. -/
theorem exists_circle_parts (a : Circle) :
    ∃ N : HamiltonianLoopSpace.{0} circleInner s, (∃ _ : HolonomyParts N, True) ∧
      ∀ P : HolonomyParts N, (∃ d, Nonempty (P.part d)) ∧
        ∀ d (p : (P.part d)), P.momentMap d p = a := by
  obtain ⟨N, X, q, -, hH, hp, ⟨x⟩, hX⟩ := CorrespondenceSanity.exists_fibreProduct (s := s) a
  obtain ⟨P, -⟩ := exists_parts (N := N) circleInner_pos hp
  refine ⟨N, ⟨P, trivial⟩, fun P' => ⟨exists_nonempty_part P' x, fun d p => ?_⟩⟩
  obtain ⟨y, rfl⟩ := (P'.isHolonomyManifold d).surjective p
  rw [(P'.isHolonomyManifold d).momentMap_eq y]
  exact (hH.1.momentMap_eq (y.1 : N.carrier)).symm.trans (hX _)

/-- Non-example. The parts of the loop group space over the double of the circle include a torus,
on which the induced form is not zero. -/
theorem exists_not_isInducedForm_zero :
    ∃ (N : HamiltonianLoopSpace.{0} circleInner s) (P : HolonomyParts N) (d : ℕ)
      (τ : (p : P.part d) → TangentSpace (𝓡 d) p [⋀^Fin 2]→L[ℝ] ℝ),
      P.IsInducedForm d τ ∧ ¬ P.IsInducedForm d 0 := by
  obtain ⟨d, M, e, -, -, -, -, -⟩ :=
    CorrespondenceSanity.exists_double circleInner circleInner_pos
  have : CompactSpace M.carrier := e.symm.compactSpace
  obtain ⟨N, P, τ, hQ, -, hτ, hM⟩ := exists_space_eq (s := s) circleInner_pos (by simp) M
  refine ⟨N, P, d, τ, hτ, fun h0 => ?_⟩
  have hzero : M.form = 0 := by
    subst hM
    exact isInducedForm_unique P d _ _ hτ h0
  have hv : ∀ (x : M.carrier) (v : TangentSpace (𝓡 d) x), v = 0 := fun x v => by
    obtain ⟨ξ, hξ, hgen⟩ := (M.isQuasiHamiltonian.kernel_eq x v).1 fun w => by simp [hzero]
    have hid : adjointRep (𝓡 1) (M.momentMap x) ξ = ξ := by
      have h : (fun A : Circle => M.momentMap x * A * (M.momentMap x)⁻¹) = id :=
        funext fun A => by simp [mul_comm (M.momentMap x) A]
      unfold adjointRep
      rw [h, mfderiv_id]
      rfl
    have h2 : (ξ : EuclideanSpace ℝ (Fin 1)) + ξ = 0 := eq_neg_iff_add_eq_zero.1 (hid.symm.trans hξ)
    have hξ0 : (ξ : EuclideanSpace ℝ (Fin 1)) = 0 :=
      (smul_eq_zero.1 ((two_smul ℝ _).trans h2)).resolve_left two_ne_zero
    rw [← hgen, hξ0]
    exact map_zero _
  have hd0 : Subsingleton (EuclideanSpace ℝ (Fin d)) :=
    ⟨fun a b => (hv (e.symm (1, 1)) a).trans (hv (e.symm (1, 1)) b).symm⟩
  have : DiscreteTopology M.carrier := ChartedSpace.discreteTopology (EuclideanSpace ℝ (Fin d)) _
  have : PreconnectedSpace (Circle × Circle) := inferInstance
  have : PreconnectedSpace M.carrier := DenseRange.preconnectedSpace
    (f := (e.symm : Circle × Circle → M.carrier)) e.symm.surjective.denseRange e.symm.continuous
  have : Subsingleton M.carrier := PreconnectedSpace.trivial_of_discrete
  obtain ⟨c, v, -, -, -, -, -, hhalf⟩ := exists_circle_winding
  exact hhalf (congrArg Prod.fst (e.symm.injective
    (Subsingleton.elim (e.symm (c (1 / 2), 1)) (e.symm (1, 1)))))

/-- Example. The loop group space over a point `a` of the circle has a part whose space, with the
induced form, is nonempty, has all moment values `a` and is isomorphic to no point with another
moment value. -/
theorem exists_circle_space (a : Circle) :
    ∃ (N : HamiltonianLoopSpace.{0} circleInner s) (P : HolonomyParts N) (d : ℕ)
      (τ : (p : P.part d) → TangentSpace (𝓡 d) p [⋀^Fin 2]→L[ℝ] ℝ)
      (h : IsQuasiHamiltonian (𝓡 d) circleInner τ (P.momentMap d)),
      (P.space d τ h).IsHolonomyManifoldOf (N.restrict _ (P.smul_mem d)) (P.proj d) ∧
      Nonempty (P.space d τ h).carrier ∧ (∀ p, (P.space d τ h).momentMap p = a) ∧
      ∀ X : QuasiHamiltonianSpace.{0} circleInner 0, (∀ p, X.momentMap p ≠ a) →
        ¬ (P.space d τ h).IsIsomorphic X := by
  obtain ⟨N, X, q, -, hH, hp, ⟨x⟩, hX⟩ := CorrespondenceSanity.exists_fibreProduct (s := s) a
  obtain ⟨P, hP⟩ := exists_parts (N := N) circleInner_pos hp
  obtain ⟨d, ⟨p₀⟩⟩ := exists_nonempty_part P x
  obtain ⟨τ, hτ, h⟩ := (hP d).2
  have ha : ∀ p, P.momentMap d p = a := fun p => by
    obtain ⟨p', hp'⟩ := momentMap_part_mem_range hH P d p
    exact hp'.symm.trans (hX p')
  refine ⟨N, P, d, τ, h, ⟨P.isHolonomyManifold d, hτ⟩, ⟨p₀⟩, ha, fun Y hY hiso => ?_⟩
  obtain ⟨f, -, -, hf⟩ := hiso
  exact hY (f p₀) ((hf p₀).trans (ha p₀))

end

end LieGroup.HolonomyPartsSanity
