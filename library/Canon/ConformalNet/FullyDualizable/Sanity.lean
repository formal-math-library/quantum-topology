/-
Tests of the fully dualisable objects of the 3-category of conformal nets.
-/
import Canon.Analysis.VonNeumannAlgebra.Factor.Sanity
import Canon.ConformalNet.FullyDualizable
import Canon.Lemmas.ConformalNet.DefectCentre
import Canon.Lemmas.ConformalNet.Dual.Adjunctions
import Canon.Lemmas.ConformalNet.Dual.IdentityDefect
import Canon.Lemmas.ConformalNet.Dual.Zigzag
import Canon.Lemmas.ConformalNet.Duality.Centre
import Canon.Lemmas.ConformalNet.Duality.SummandIndex
import Canon.Lemmas.ConformalNet.Duality.TypeOne
import Canon.Lemmas.ConformalNet.ProperlyInfinite
import Canon.Lemmas.ConformalNet.Reverse
import Canon.Lemmas.FurtherNotions.ConformalNets.ConstantDuality
import Canon.Lemmas.FurtherNotions.ConformalNets.ConstantFinite
import Canon.Lemmas.FurtherNotions.ConformalNets.DirectSumDefect
import Canon.Lemmas.FurtherNotions.ConformalNets.SemisimpleDefects
import Canon.Lemmas.FurtherNotions.FockNet.Dualizable
import Canon.Lemmas.FieldTheoryResults.ConformalNets.TensorFiniteNet
import Canon.Lemmas.VonNeumann.FactorTypes

/-!
# Tests of the fully dualisable objects
-/

noncomputable section

namespace ConformalNet.FullyDualizableTests

open VonNeumannAlgebra FurtherNotions.ConformalNets FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

variable {A B : Net}

/-! ### Semisimple defects -/

/-- A defect whose algebras are factors is semisimple. -/
theorem isSemisimple_of_isFactor {D : BicolouredNet A B} (hD : D.IsDefect)
    (h : ∀ I, (D.alg I).alg.IsFactor) : D.IsSemisimple :=
  ⟨hD, 1, fun _ => D, fun _ _ => StarAlgHom.id ℂ _, fun _ => ⟨hD, h⟩,
    fun _ => ⟨fun _ _ hxy => congrFun hxy 0, fun y => ⟨y 0, funext fun i => by
      rw [Subsingleton.elim i 0]
      rfl⟩⟩, fun _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩

/-- The centres of the algebras of a semisimple defect are finite-dimensional. -/
theorem finiteDimensional_centreAlgebra {D : BicolouredNet A B} (h : D.IsSemisimple)
    (I : BiInterval) : FiniteDimensional ℂ (centreAlgebra (D.alg I).alg).toStarSubalgebra := by
  classical
  obtain ⟨-, n, E, π, hE, hb, -⟩ := h
  choose e he using fun i => (hb I).2 (Pi.single i 1)
  have he' : ∀ i j, π j I (e i) = (Pi.single i 1 : ∀ k, ((E k).alg I).Elements) j :=
    fun i j => congrFun (he i) j
  have hs : ∀ i (y : ((E i).alg I).Elements), ∃ x, π i I x = y := fun i y => by
    obtain ⟨x, hx⟩ := (hb I).2 (Function.update (fun _ => 1) i y)
    exact ⟨x, by simpa using congrFun hx i⟩
  have := FiniteDimensional.span_of_finite ℂ (Set.finite_range e)
  refine FiniteDimensional.of_injective ((centreInclusion (D.alg I)).codRestrict
    (Submodule.span ℂ (Set.range e)) fun z => ?_) fun z z' hz =>
      centreInclusion_injective _ (congrArg Subtype.val hz)
  have hc : ∀ i, ∃ c : ℂ, π i I (centreInclusion _ z) = c • 1 := fun i => by
    obtain ⟨c, hc⟩ := isFactor_iff_isFactorB.1 ((hE i).2 I) _ (π i I (centreInclusion _ z)).2
      (mem_commutant_iff.2 fun y hy => by
        obtain ⟨x, hx⟩ := hs i ⟨y, hy⟩
        have h := congrArg (π i I) (commute_centreInclusion z x).eq
        rw [map_mul, map_mul, hx] at h
        exact congrArg Subtype.val h.symm)
    exact ⟨c, Subtype.ext hc⟩
  choose c hc using hc
  rw [(hb I).1 (funext fun j => ?_ : (fun i => π i I (centreInclusion _ z)) =
    fun i => π i I (∑ k, c k • e k))]
  · exact sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · rw [hc, map_sum, Finset.sum_eq_single j]
    · rw [map_smul, he', Pi.single_eq_same]
    · intro k _ hk
      rw [map_smul, he', Pi.single_eq_of_ne hk.symm, smul_zero]
    · exact fun h => absurd (Finset.mem_univ j) h

/-- The functions on a point are a factor. -/
theorem isFactor_point : (SubsetNet.alg Unit).alg.IsFactor :=
  isFactor_iff_isFactorB.2 fun z hz _ => ⟨SubsetNet.value () ⟨z, hz⟩,
    congrArg Subtype.val (isCoordinates_value.ext fun u => by
      rw [map_smul, map_one, smul_eq_mul, mul_one] :
        (⟨z, hz⟩ : (SubsetNet.alg Unit).Elements) = SubsetNet.value () ⟨z, hz⟩ • 1)⟩

/-- **The functions on a set are a semisimple defect exactly when the set is finite.** -/
theorem isSemisimple_functions_iff {R : Type} [DecidableEq R] (a : R → NetPoint A)
    (b : R → NetPoint B) : (functionDefect a b).IsSemisimple ↔ Finite R := by
  constructor
  · intro h
    by_contra hR
    have := not_finite_iff_infinite.1 hR
    have hc : FiniteDimensional ℂ (centreAlgebra (DiagonalOperators.diagonal R)).toStarSubalgebra :=
      finiteDimensional_centreAlgebra h BiInterval.standard
    rw [show centreAlgebra (DiagonalOperators.diagonal R) = DiagonalOperators.diagonal R from
      SetLike.ext fun x => (mem_centreAlgebra _).trans (by rw [commutant_diagonal, and_self])] at hc
    exact DiagonalOperators.not_finiteDimensional_diagonal hc
  · intro _
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin R
    refine ⟨isDefect_functionDefect a b, n,
      fun i => functionDefect (fun _ : Unit => a (e.symm i)) fun _ => b (e.symm i),
      fun i I => (restrictDefect (fun _ : Unit => functionPoint a b (e.symm i)) I).toStarAlgHom,
      fun i => ⟨isDefect_functionDefect _ _, fun _ => isFactor_point⟩, fun I => ⟨?_, ?_⟩,
      fun i I => ⟨fun f x => restrictDefect_map _ f x,
        fun g x => restrictDefect_white (fun _ => rfl) g x,
        fun g x => restrictDefect_black (fun _ => rfl) g x⟩⟩
    · intro x y h
      refine isCoordinates_value.ext fun r => ?_
      have h' : SubsetNet.value (e.symm (e r)) x = SubsetNet.value (e.symm (e r)) y :=
        (value_restrictDefect (fun _ : Unit => functionPoint a b _) I x ()).symm.trans
          ((congrArg (SubsetNet.value ()) (congrFun h (e r))).trans
            (value_restrictDefect (fun _ : Unit => functionPoint a b _) I y ()))
      rwa [e.symm_apply_apply] at h'
    · intro y
      have := Fintype.ofFinite R
      obtain ⟨x, hx⟩ := isCoordinates_value.exists_eq (fun r => SubsetNet.value () (y (e r)))
        (∑ r, ‖SubsetNet.value () (y (e r))‖) fun r =>
          Finset.single_le_sum (f := fun r => ‖SubsetNet.value () (y (e r))‖)
            (fun _ _ => norm_nonneg _) (Finset.mem_univ r)
      exact ⟨x, funext fun i => isCoordinates_value.ext fun _ =>
        (value_restrictDefect (fun _ : Unit => functionPoint a b _) I x ()).trans
          ((hx (e.symm i)).trans (congrArg (fun j => SubsetNet.value () (y j))
            (e.apply_symm_apply i)))⟩

/-- The functions on two points are a semisimple defect between trivial nets, although their algebra
is no factor. -/
theorem isSemisimple_functions_two :
    (functionDefect (fun _ : Bool => trivialPoint) fun _ => trivialPoint).IsSemisimple :=
  (isSemisimple_functions_iff _ _).2 inferInstance

/-- The functions on the natural numbers are a defect between trivial nets that is not
semisimple. -/
theorem not_isSemisimple_functions :
    ¬ (functionDefect (fun _ : ℕ => trivialPoint) fun _ => trivialPoint).IsSemisimple := fun h =>
  not_finite_iff_infinite.2 inferInstance ((isSemisimple_functions_iff _ _).1 h)

/-- The summands of a semisimple defect may be indexed by any finite type. -/
theorem isSemisimple_of_summands {D : BicolouredNet A B} (hD : D.IsDefect) {ι : Type} [Finite ι]
    (E : ι → BicolouredNet A B) (π : ∀ i I, (D.alg I).Elements →⋆ₐ[ℂ] ((E i).alg I).Elements)
    (hE : ∀ i, (E i).IsDefect ∧ ∀ I, ((E i).alg I).alg.IsFactor)
    (hb : ∀ I, Function.Bijective fun (x : (D.alg I).Elements) i => π i I x)
    (hn : ∀ i I,
      (∀ {J : BiInterval} (f : BiInterval.Emb J I) x, π i I (D.map f x) = (E i).map f (π i J x)) ∧
      (∀ {K : Interval} (g : BiInterval.WhiteEmb K I) x, π i I (D.white g x) = (E i).white g x) ∧
      ∀ {K : Interval} (g : BiInterval.BlackEmb K I) x, π i I (D.black g x) = (E i).black g x) :
    D.IsSemisimple := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  exact ⟨hD, n, fun i => E (e.symm i), fun i => π (e.symm i), fun i => hE _, fun I =>
    (Equiv.piCongrLeft' (fun i => ((E i).alg I).Elements) e).bijective.comp (hb I), fun i => hn _⟩

/-- **The direct sum of two semisimple defects is semisimple.** -/
theorem isSemisimple_sum {D E : BicolouredNet A B} (hD : D.IsSemisimple) (hE : E.IsSemisimple) :
    (sumDefect D E).IsSemisimple := by
  obtain ⟨hD, m, F, π, hF, hπ, hn⟩ := hD
  obtain ⟨hE, n, G, ρ, hG, hρ, hm⟩ := hE
  refine isSemisimple_of_summands (isDefect_sumDefect hD hE) (Sum.elim F G)
    (fun i I => match i with
      | .inl i => (π i I).comp (toFirst D E I)
      | .inr j => (ρ j I).comp (toSecond D E I)) ?_ (fun I => ⟨fun x y h => ext_sumDefect
        ((hπ I).1 (funext fun i => congrFun h (.inl i)))
        ((hρ I).1 (funext fun i => congrFun h (.inr i))), fun y => ?_⟩) ?_
  · rintro (i | i)
    exacts [hF i, hG i]
  · obtain ⟨x₁, h₁⟩ := (hπ I).2 fun i => y (.inl i)
    obtain ⟨x₂, h₂⟩ := (hρ I).2 fun i => y (.inr i)
    obtain ⟨x, hx⟩ := (bijective_toFirst_toSecond D E I).2 (x₁, x₂)
    refine ⟨x, funext fun i => ?_⟩
    rcases i with i | i
    · exact (congrArg (π i I) (congrArg Prod.fst hx)).trans (congrFun h₁ i)
    · exact (congrArg (ρ i I) (congrArg Prod.snd hx)).trans (congrFun h₂ i)
  · rintro (i | i) I
    · exact ⟨fun f x => (congrArg (π i I) (toFirst_map f x)).trans ((hn i I).1 f _),
        fun g x => (congrArg (π i I) (toFirst_white g x)).trans ((hn i I).2.1 g _),
        fun g x => (congrArg (π i I) (toFirst_black g x)).trans ((hn i I).2.2 g _)⟩
    · exact ⟨fun f x => (congrArg (ρ i I) (toSecond_map f x)).trans ((hm i I).1 f _),
        fun g x => (congrArg (ρ i I) (toSecond_white g x)).trans ((hm i I).2.1 g _),
        fun g x => (congrArg (ρ i I) (toSecond_black g x)).trans ((hm i I).2.2 g _)⟩

/-- **Factors do not decompose**: when the algebras of a direct sum of two defects are factors, one
of the summands is zero on each interval. -/
theorem subsingleton_of_isFactor_sum {D E : BicolouredNet A B} {I : BiInterval}
    (h : ((sumDefect D E).alg I).alg.IsFactor) :
    Subsingleton (D.alg I).Elements ∨ Subsingleton (E.alg I).Elements := by
  obtain ⟨p, hp⟩ := (bijective_toFirst_toSecond D E I).2 (1, 0)
  have h₁ : toFirst D E I p = 1 := congrArg Prod.fst hp
  have h₂ : toSecond D E I p = 0 := congrArg Prod.snd hp
  obtain ⟨c, hc⟩ := isFactor_iff_isFactorB.1 h _ p.2 (mem_commutant_iff.2 fun y hy =>
    congrArg Subtype.val (ext_sumDefect (by rw [map_mul, map_mul, h₁, mul_one, one_mul])
      (by rw [map_mul, map_mul, h₂, mul_zero, zero_mul]) :
        (⟨y, hy⟩ : ((sumDefect D E).alg I).Elements) * p = p * ⟨y, hy⟩))
  have hc' : p = c • 1 := Subtype.ext hc
  rw [hc', map_smul, map_one] at h₁ h₂
  by_cases h0 : c = 0
  · rw [h0, zero_smul] at h₁
    exact .inl (subsingleton_of_zero_eq_one h₁)
  · refine .inr (subsingleton_of_zero_eq_one ?_)
    have := congrArg (c⁻¹ • ·) h₂
    simpa [smul_smul, inv_mul_cancel₀ h0] using this.symm

/-- **A defect between conformal nets is irreducible exactly when its algebras are factors**: then
it has no direct sum decomposition but those with a zero summand. -/
theorem isFactor_iff_forall_sum (hA : A.SatisfiesAxioms) (hB : B.SatisfiesAxioms)
    {D : BicolouredNet A B} (hD : D.IsDefect) :
    (∀ I, (D.alg I).alg.IsFactor) ↔ ∀ E F : BicolouredNet A B, E.IsDefect → F.IsDefect →
      Nonempty (D.Iso (sumDefect E F)) →
        (∀ I, Subsingleton (E.alg I).Elements) ∨ ∀ I, Subsingleton (F.alg I).Elements := by
  constructor
  · rintro h E F - - ⟨φ⟩
    have hs : ((sumDefect E F).alg BiInterval.standard).alg.IsFactor :=
      IsOrientedHom.isFactor (p := True) (φ := (φ.hom _).toStarAlgHom.toAlgHom.toLinearMap)
        ⟨map_one (φ.hom _).toStarAlgHom, map_star (φ.hom _).toStarAlgHom,
          fun _ => map_mul (φ.hom _).toStarAlgHom, fun h => absurd trivial h, (φ.hom _).isNormal⟩
        (φ.bijective _) (h _)
    exact (subsingleton_of_isFactor_sum hs).imp E.subsingleton_elements F.subsingleton_elements
  · intro h I
    by_contra hI
    obtain ⟨E, F, ⟨hE, hF⟩, hφ, h₁, h₂⟩ := hD.exists_iso_sumDefect hA hB hI
    exact (h E F hE hF hφ).elim (fun h => not_subsingleton_iff_nontrivial.2 h₁ (h I))
      fun h => not_subsingleton_iff_nontrivial.2 h₂ (h I)

/-- The centres of the two parts of a direct sum decomposition, the second of which is nonzero. -/
theorem finrank_center_lt {R S T : Type} [Ring R] [Ring S] [Ring T] [Algebra ℂ R] [Algebra ℂ S]
    [Algebra ℂ T] [Nontrivial T] (e : R ≃ₐ[ℂ] S × T) [FiniteDimensional ℂ (Subalgebra.center ℂ R)] :
    FiniteDimensional ℂ (Subalgebra.center ℂ S) ∧
      Module.finrank ℂ (Subalgebra.center ℂ S) < Module.finrank ℂ (Subalgebra.center ℂ R) := by
  let f : Subalgebra.center ℂ R →ₗ[ℂ] Subalgebra.center ℂ S :=
    { toFun := fun x => ⟨(e x).1, Subalgebra.mem_center_iff.2 fun y => by
        obtain ⟨z, hz⟩ := e.surjective (y, 0)
        have h := congrArg (fun w => (e w).1) (Subalgebra.mem_center_iff.1 x.2 z)
        simpa [hz] using h⟩
      map_add' := fun x y => Subtype.ext (by simp)
      map_smul' := fun c x => Subtype.ext (by simp) }
  have hc : ∀ s : Subalgebra.center ℂ S, ∀ t : Subalgebra.center ℂ T,
      e.symm ((s : S), (t : T)) ∈ Subalgebra.center ℂ R := fun s t =>
    Subalgebra.mem_center_iff.2 fun y => e.injective (by
      rw [map_mul, map_mul, e.apply_symm_apply]
      exact Prod.ext (Subalgebra.mem_center_iff.1 s.2 _) (Subalgebra.mem_center_iff.1 t.2 _))
  have hf : Function.Surjective f := fun s => ⟨⟨_, hc s 0⟩, Subtype.ext (by simp [f])⟩
  refine ⟨Module.Finite.of_surjective f hf, ?_⟩
  have hk : LinearMap.ker f ≠ ⊥ := fun h => by
    have h1 : (⟨_, hc 0 1⟩ : Subalgebra.center ℂ R) ∈ LinearMap.ker f :=
      LinearMap.mem_ker.2 (Subtype.ext (by simp [f]))
    rw [h, Submodule.mem_bot] at h1
    have h2 := congrArg (fun x : Subalgebra.center ℂ R => (e x.1).2) h1
    simp at h2
  have h := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.2 hf, finrank_top] at h
  have h' := Submodule.one_le_finrank_iff.2 hk
  omega

/-- An isomorphic copy of a semisimple defect is semisimple. -/
theorem isSemisimple_of_iso {D E : BicolouredNet A B} (φ : D.Iso E) (hD : D.IsDefect)
    (hE : E.IsSemisimple) : D.IsSemisimple := by
  obtain ⟨-, n, F, π, hF, hb, hn⟩ := hE
  exact ⟨hD, n, F, fun i I => (π i I).comp (φ.hom I).toStarAlgHom, hF,
    fun I => (hb I).comp (φ.bijective I), fun i I =>
      ⟨fun f x => (congrArg (π i I) (φ.natural f x)).trans ((hn i I).1 f _),
        fun g x => (congrArg (π i I) (φ.natural_white g x)).trans ((hn i I).2.1 g x),
        fun g x => (congrArg (π i I) (φ.natural_black g x)).trans ((hn i I).2.2 g x)⟩⟩

/-- **A defect between conformal nets is semisimple exactly when its algebras have
finite-dimensional centres.** -/
theorem isSemisimple_iff_finiteDimensional (hA : A.SatisfiesAxioms) (hB : B.SatisfiesAxioms)
    {D : BicolouredNet A B} (hD : D.IsDefect) (I : BiInterval) :
    D.IsSemisimple ↔ FiniteDimensional ℂ (Subalgebra.center ℂ (D.alg I).Elements) := by
  constructor
  · intro h
    have := finiteDimensional_centreAlgebra h I
    let f : Subalgebra.center ℂ (D.alg I).Elements →ₗ[ℂ]
        (centreAlgebra (D.alg I).alg).toStarSubalgebra :=
      { toFun := fun x => ⟨x.1.1, (mem_centreAlgebra _).2 ⟨x.1.2, mem_commutant_iff.2 fun g hg =>
          congrArg Subtype.val (Subalgebra.mem_center_iff.1 x.2 ⟨g, hg⟩)⟩⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact FiniteDimensional.of_injective f fun x y h =>
      Subtype.ext (Subtype.ext (congrArg Subtype.val h :))
  · intro h
    obtain ⟨n, hn⟩ : ∃ n, Module.finrank ℂ (Subalgebra.center ℂ (D.alg I).Elements) = n := ⟨_, rfl⟩
    induction n using Nat.strong_induction_on generalizing D with
    | _ n ih =>
      by_cases hf : ∀ J, (D.alg J).alg.IsFactor
      · exact isSemisimple_of_isFactor hD hf
      · push Not at hf
        obtain ⟨J, hJ⟩ := hf
        obtain ⟨E, F, ⟨hE, hF⟩, ⟨φ⟩, h₁, h₂⟩ := hD.exists_iso_sumDefect hA hB hJ
        have hn₁ : Nontrivial (E.alg I).Elements := not_subsingleton_iff_nontrivial.1 fun h =>
          not_subsingleton_iff_nontrivial.2 h₁ (E.subsingleton_elements h J)
        have hn₂ : Nontrivial (F.alg I).Elements := not_subsingleton_iff_nontrivial.1 fun h =>
          not_subsingleton_iff_nontrivial.2 h₂ (F.subsingleton_elements h J)
        have hb := (bijective_toFirst_toSecond E F I).comp (φ.bijective I)
        obtain ⟨hE', hlt⟩ := finrank_center_lt (AlgEquiv.ofBijective
          (((toFirst E F I).toAlgHom.prod (toSecond E F I).toAlgHom).comp
            (φ.hom I).toStarAlgHom.toAlgHom) hb)
        obtain ⟨hF', hlt'⟩ := finrank_center_lt (AlgEquiv.ofBijective
          (((toSecond E F I).toAlgHom.prod (toFirst E F I).toAlgHom).comp
            (φ.hom I).toStarAlgHom.toAlgHom) (Prod.swap_bijective.comp hb))
        exact isSemisimple_of_iso φ hD (isSemisimple_sum (ih _ (hn ▸ hlt) hE hE' rfl)
          (ih _ (hn ▸ hlt') hF hF' rfl))

/-- **The identity defect of a finite conformal net is semisimple.** -/
theorem isSemisimple_identity (hA : A.IsConformal) (h : A.IsFinite) :
    (BicolouredNet.identity A).IsSemisimple :=
  isSemisimple_defect_of_isFinite h hA.toSatisfiesAxioms hA.toSatisfiesAxioms hA.isDefect_identity
    (K := fun I => I.oriented) (fun _ => StarAlgHom.id ℂ _) (fun _ => Function.bijective_id)
    fun f => ⟨f.oriented, fun _ => rfl⟩

/-! ### Fully dualisable defects -/

/-- A semisimple defect with one semisimple adjoint on both sides is fully dualisable when all units
and counits are. -/
theorem isFullyDualizable_of_ambidextrous {D : BicolouredNet A B} {E : BicolouredNet B A}
    (a : BicolouredNet.Adjunction D E) (b : BicolouredNet.Adjunction E D) (hD : D.IsSemisimple)
    (hE : E.IsSemisimple) (ha : a.unit.IsDualizable ∧ a.counit.IsDualizable)
    (hb : b.unit.IsDualizable ∧ b.counit.IsDualizable) : D.IsFullyDualizable :=
  ⟨fun _ => D, fun _ => E, fun _ => a, fun _ => b, rfl, fun _ => ⟨⟨hD, hE⟩, ha, hb⟩⟩

/-- A fully dualisable defect satisfies the axioms of a defect, and so do the adjoints below. -/
theorem isDefect_of_isFullyDualizable {D : BicolouredNet A B} (h : D.IsFullyDualizable) :
    D.IsDefect := by
  obtain ⟨F, G, a, b, rfl, h⟩ := h
  exact (h 0).1.1.1

/-- **A fully dualisable defect has fully dualisable adjoints on both sides.** -/
theorem exists_adjoints {D : BicolouredNet A B} (h : D.IsFullyDualizable) :
    (∃ R : BicolouredNet B A, R.IsFullyDualizable ∧ Nonempty (BicolouredNet.Adjunction D R)) ∧
      ∃ L : BicolouredNet B A, L.IsFullyDualizable ∧ Nonempty (BicolouredNet.Adjunction L D) := by
  obtain ⟨F, G, a, b, rfl, h⟩ := h
  refine ⟨⟨G 0, ⟨G, fun n => F (1 + n), b, fun n => a (1 + n), rfl, fun n =>
    ⟨⟨(h n).1.2, (h _).1.1⟩, (h n).2.2, (h _).2.1⟩⟩, ⟨a 0⟩⟩, ?_⟩
  have hb : ∀ n, ∃ c : BicolouredNet.Adjunction (G (n - 1)) (F n),
      c.unit.IsDualizable ∧ c.counit.IsDualizable := fun n => by
    obtain ⟨m, rfl⟩ : ∃ m, n = 1 + m := ⟨n - 1, by ring⟩
    rw [add_sub_cancel_left]
    exact ⟨b m, (h m).2.2⟩
  choose c hc using hb
  have ha : ∀ n, ∃ d : BicolouredNet.Adjunction (F n) (G (1 + n - 1)),
      d.unit.IsDualizable ∧ d.counit.IsDualizable := fun n => by
    rw [add_sub_cancel_left]
    exact ⟨a n, (h n).2.1⟩
  choose d hd using ha
  exact ⟨G (0 - 1), ⟨fun n => G (n - 1), F, c, d, rfl, fun n =>
    ⟨⟨(h _).1.2, (h n).1.1⟩, hc n, hd n⟩⟩, ⟨c 0⟩⟩

/-- **The functions on a set over two nets of functions are a fully dualisable defect exactly when
the set is finite.** -/
theorem isFullyDualizable_functions_iff {X Y S : Type} [DecidableEq S] {a : X → NetPoint A}
    (hA : IsPointNet a) {b : Y → NetPoint B} (hB : IsPointNet b) (w : S → X) (k : S → Y) :
    (spanDefect a b w k).IsFullyDualizable ↔ Finite S := by
  constructor
  · rintro ⟨F, G, a', b', h0, h⟩
    exact (isSemisimple_functions_iff _ _).1 (h0 ▸ (h 0).1.1)
  · intro _
    have hw : ∀ x, (w ⁻¹' {x}).encard ≤ Nat.card S := fun _ =>
      Set.encard_le_card.trans (ENat.card_eq_coe_natCard S).le
    have hk : ∀ y, (k ⁻¹' {y}).encard ≤ Nat.card S := fun _ =>
      Set.encard_le_card.trans (ENat.card_eq_coe_natCard S).le
    exact isFullyDualizable_of_ambidextrous (spanAdjunction hA hB w k) (spanAdjunction hB hA k w)
      ((isSemisimple_functions_iff _ _).2 ‹_›) ((isSemisimple_functions_iff _ _).2 ‹_›)
      ⟨isDualizable_diagonalUnit hB w k hk, isDualizable_diagonalCounit hA w k hw⟩
      ⟨isDualizable_diagonalUnit hA k w hw, isDualizable_diagonalCounit hB k w hk⟩

/-- For an infinite set this fails although the defect has an adjoint on both sides with dualisable
units and counits: the functions on the diagonal of the natural numbers. -/
theorem not_isFullyDualizable_diagonal :
    ¬ (spanDefect (constantPoint : ℕ → _) (constantPoint : ℕ → _) id id).IsFullyDualizable :=
  fun h => not_finite_iff_infinite.2 inferInstance
    ((isFullyDualizable_functions_iff isPointNet_constantPoint isPointNet_constantPoint _ _).1 h)

/-- The functions on two points are a fully dualisable defect between trivial nets. -/
theorem isFullyDualizable_functions_two :
    (functionDefect (fun _ : Bool => trivialPoint) fun _ => trivialPoint).IsFullyDualizable :=
  (isFullyDualizable_functions_iff isPointNet_trivialPoint isPointNet_trivialPoint (fun _ => ())
    fun _ => ()).2 inferInstance

/-- **A fully dualisable defect of factors between trivial nets is of type I.** -/
theorem isTypeI_of_isFullyDualizable {D : BicolouredNet Net.trivial Net.trivial}
    (h : D.IsFullyDualizable) (hf : ∀ I, (D.alg I).alg.IsFactor) (I : BiInterval) :
    (D.alg I).alg.IsTypeI := by
  obtain ⟨F, G, a, b, rfl, h⟩ := h
  exact (a 0).isTypeI (h 0).1.1.1 (h 0).2.1.1 hf I

/-- **A semisimple defect need not be fully dualisable**: a factor of type II₁ is not, as a defect
between trivial nets. -/
theorem exists_isSemisimple_not_isFullyDualizable :
    ∃ D : BicolouredNet Net.trivial Net.trivial, D.IsSemisimple ∧ ¬ D.IsFullyDualizable := by
  obtain ⟨⟨_, hM, hM', -⟩, -⟩ := FactorTypeSanity.isTypeIIOne_groupVN_finitaryPerm
  obtain ⟨S⟩ := nonempty_standardForm
    (GroupVonNeumann.groupVN (⊤ : Subgroup GroupVonNeumann.finitaryPerm))
  obtain ⟨D, θ, hD, hθ⟩ := BicolouredNet.exists_constantDefect ⟨_, _⟩ S
  have hf : ∀ I, (D.alg I).alg.IsFactor := fun I => (hθ I).1.isFactor (hθ I).2 hM
  refine ⟨D, isSemisimple_of_isFactor hD hf, fun h => hM' ?_⟩
  obtain ⟨-, X, _, _, _, ⟨g⟩⟩ := isTypeI_of_isFullyDualizable h hf BiInterval.standard
  exact ⟨hM, X, _, _, _, (hθ BiInterval.standard).1.nonempty_starAlgEquiv (hθ _).2 g⟩

/-! ### Fully dualisable objects -/

/-- **The functions on a set are a fully dualisable object exactly when the set is finite.** -/
theorem isFullyDualizableObject_functions_iff (ι : Type) [DecidableEq ι] :
    (constantNet ι).IsFullyDualizableObject ↔ Finite ι := by
  refine ⟨fun h => (isFinite_constantNet_iff ι).1 h.1.2, fun _ => ?_⟩
  have hA : (constantNet ι).IsConformal := isConformal_constantNet
  have hf : (constantNet ι).IsFinite := isFinite_constantNet ι
  let T : FiniteNet := ⟨constantNet (ι × ι), isConformal_constantNet, isFinite_constantNet _⟩
  exact ⟨⟨hA, hf⟩, ⟨(constantNet ι).reverse, hA.reverse, hf.reverse⟩, T, T, tensorSquare ι,
    tensorSquare' ι, evaluation ι, coevaluation ι,
    hA.isDuality (isEvaluation_evaluation ι) (isCoevaluation_coevaluation ι),
    (isFullyDualizable_functions_iff isPointNet_constantPoint isPointNet_trivialPoint
      (fun k : ι => (k, k)) fun _ => ()).2 ‹_›,
    (isFullyDualizable_functions_iff isPointNet_trivialPoint isPointNet_constantPoint
      (fun _ => ()) fun k : ι => (k, k)).2 ‹_›⟩

/-- **For a conformal net this is full dualisability of the duality with the opposite net**, in
which the evaluation and the coevaluation are the standard ones and have one adjoint each. -/
theorem isFullyDualizableObject_iff (hA : A.IsConformal) :
    A.IsFullyDualizableObject ↔ A.IsFullyDualizable := by
  constructor
  · rintro ⟨⟨-, h⟩, -⟩
    obtain ⟨T, τ, r, s, a₁, a₂, -, hr, hs, hrD, hsD, h₁, h₂⟩ := hA.exists_adjunctions h
    exact ⟨T, T, τ, τ.swap, r, s, s, r, a₁, a₂, a₂, a₁, hr, hs, hrD, hsD, hsD, hrD, h₁, h₂, h₂, h₁⟩
  · rintro ⟨_, _, _, _, _, _, _, _, a₁, _, _, _, he, -, hr, -, -, -, ⟨hu, hc⟩, -⟩
    have h : A.IsFinite := by
      obtain ⟨n, P, hirr, hP0, ho, hone⟩ := Net.IsEvaluation.exists_centralFamily hA he hr a₁ hu
      have := hA.separable Saddle.whole
      exact ⟨n, fun i => (P i).summand, fun i => ⟨(P i).isConformal_summand hA, hirr i,
        (P i).muIndex_summand_ne_top hA (hirr i) he hr a₁ hc (hP0 i Saddle.middle)
          (Net.IsConformal.scalar_or_exists_isometry ((P i).isConformal_summand hA) (hirr i) _ _)⟩,
        A.isDirectSum_summand P ho hone⟩
    obtain ⟨T, τ, r, s, a₁, a₂, hT, hr, hs, hrD, hsD, h₁, h₂⟩ := hA.exists_adjunctions h
    have hr' := isSemisimple_of_isEvaluation h hT.toSatisfiesAxioms hr hrD
    have hs' := isSemisimple_of_isCoevaluation h hT.toSatisfiesAxioms hs hsD
    let T₀ : FiniteNet := ⟨T, hT, isFinite_tensorProduct τ hA h hA.reverse h.reverse⟩
    exact ⟨⟨hA, h⟩, ⟨A.reverse, hA.reverse, h.reverse⟩, T₀, T₀, τ, τ.swap, r, s,
      hA.isDuality hr hs, isFullyDualizable_of_ambidextrous a₁ a₂ hr' hs' h₁ h₂,
      isFullyDualizable_of_ambidextrous a₂ a₁ hs' hr' h₂ h₁⟩

/-- **There is a fully dualisable object of factors in which a proper subinterval has a proper
subalgebra**: all operators on the Fock spaces of the square-integrable functions on intervals. -/
theorem exists_isFullyDualizableObject_not_surjective :
    ∃ A : Net, A.IsIrreducible ∧ A.IsFullyDualizableObject ∧
      ∀ {I J : Interval} (f : Interval.Emb I J), f.range ≠ J.carrier →
        ¬ Function.Surjective (A.map f) :=
  ⟨FurtherNotions.FockNet.net, FurtherNotions.FockNet.isIrreducible,
    (isFullyDualizableObject_iff FurtherNotions.FockNet.isConformal).2
      FurtherNotions.FockNet.isFullyDualizable, FurtherNotions.FockNet.not_surjective_map⟩

/-- **Not every conformal net is a fully dualisable object**: the functions on the natural numbers
are not, although they have a dual. -/
theorem not_isFullyDualizableObject_functions :
    (constantNet ℕ).IsConformal ∧ ¬ (constantNet ℕ).IsFullyDualizableObject :=
  ⟨isConformal_constantNet, fun h =>
    not_finite_iff_infinite.2 inferInstance ((isFullyDualizableObject_functions_iff ℕ).1 h)⟩

end ConformalNet.FullyDualizableTests

end
