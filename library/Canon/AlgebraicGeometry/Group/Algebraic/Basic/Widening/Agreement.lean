import Canon.AlgebraicGeometry.Group.Algebraic.Basic

universe u

namespace AlgebraicGeometry.AffineGroupScheme

open CategoryTheory AlgebraicGeometry.FunctorOfPoints

variable {K : Type u} [Field K]

/-- The dual numbers `K[ε]` are the algebra `K[t]/(t²)` used in the source: there is a
`K`-algebra isomorphism sending `a + bε` to `a + bt + (t²)`.
See more: clay-harmonic-analysis-trace-formula, §3, prose. -/
theorem exists_algEquiv_dualNumber_quotient_X_sq :
    ∃ e : DualNumber K ≃ₐ[K] Polynomial K ⧸ Ideal.span {(Polynomial.X ^ 2 : Polynomial K)},
      ∀ a b : K, e (TrivSqZeroExt.inl a + b • DualNumber.eps) =
        Ideal.Quotient.mk _ (Polynomial.C a + Polynomial.C b * Polynomial.X) := by
  set I := Ideal.span {(Polynomial.X ^ 2 : Polynomial K)}
  have hX : Ideal.Quotient.mk I Polynomial.X * Ideal.Quotient.mk I Polynomial.X = 0 := by
    rw [← map_mul, ← pow_two, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  have hI : ∀ p ∈ I, Polynomial.aeval (DualNumber.eps : DualNumber K) p = 0 := by
    intro p hp
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp hp
    simp [pow_two, DualNumber.eps_mul_eps]
  let f : DualNumber K →ₐ[K] Polynomial K ⧸ I :=
    DualNumber.lift ⟨(Algebra.ofId K _, Ideal.Quotient.mk I Polynomial.X), hX,
      fun _ => Commute.all _ _⟩
  let g : (Polynomial K ⧸ I) →ₐ[K] DualNumber K :=
    Ideal.Quotient.liftₐ I (Polynomial.aeval DualNumber.eps) hI
  refine ⟨AlgEquiv.ofAlgHom f g ?_ ?_, fun a b => ?_⟩
  · apply Ideal.Quotient.algHom_ext
    apply Polynomial.algHom_ext
    have h : g (Ideal.Quotient.mk I Polynomial.X) = DualNumber.eps :=
      (Ideal.Quotient.lift_mk I _ hI).trans (Polynomial.aeval_X _)
    simp [f, h]
  · apply DualNumber.algHom_ext
    have h : g (Ideal.Quotient.mk I Polynomial.X) = DualNumber.eps :=
      (Ideal.Quotient.lift_mk I _ hI).trans (Polynomial.aeval_X _)
    simp [f, h]
  · simp [f, DualNumber.lift_apply_apply, Algebra.smul_def, TrivSqZeroExt.algebraMap_eq_inl]
    rfl

variable (G : CommAlgCat.{u} K ⥤ GrpCat.{u})

/-- The tangent bundle `G(K[ε])` compared with its description in the source, written with the
dual numbers: for `G` corepresented by `K[G]`, the corepresenting bijection sends the
`K`-algebra maps `K[G] → K[ε]` one to one onto `tangentBundle G`, and it turns composition with
`a + bε ↦ a` into the map `G(K[ε]) → G(K)`.
See more: clay-harmonic-analysis-trace-formula, §3, prose. -/
theorem bijective_homEquiv_tangentBundle [(G ⋙ forget GrpCat).IsCorepresentable] :
    Function.Bijective (fun X : ringOfFunctions (C := CommAlgCat.{u} K) (G ⋙ forget GrpCat) →ₐ[K]
        DualNumber K =>
      ((G ⋙ forget GrpCat).corepresentableBy.homEquiv (CommAlgCat.ofHom X) : tangentBundle G)) ∧
    ∀ X : ringOfFunctions (C := CommAlgCat.{u} K) (G ⋙ forget GrpCat) →ₐ[K] DualNumber K,
      (G.map (CommAlgCat.ofHom (TrivSqZeroExt.fstHom K K K))).hom
          ((G ⋙ forget GrpCat).corepresentableBy.homEquiv (CommAlgCat.ofHom X)) =
        (G ⋙ forget GrpCat).corepresentableBy.homEquiv
          (CommAlgCat.ofHom ((TrivSqZeroExt.fstHom K K K).comp X)) := by
  refine ⟨(G ⋙ forget GrpCat).corepresentableBy.homEquiv.bijective.comp
    ⟨fun X Y h => congrArg CommAlgCat.Hom.hom h, fun f => ⟨f.hom, rfl⟩⟩, fun X => ?_⟩
  exact ((G ⋙ forget GrpCat).corepresentableBy.homEquiv_comp _ _).symm

/-- Helper lemma: under an isomorphism `e : K[ε] ≅ K[t]/(t²)` with `ε ↦ t`, the map `a + bε ↦ a`
corresponds to the map `K[t]/(t²) → K` used in the source, i.e. the `K`-algebra map `π` with
`π(t) = 0`.
See more: clay-harmonic-analysis-trace-formula, §3, prose. -/
theorem fstHom_comp_symm_eq
    (e : DualNumber K ≃ₐ[K] Polynomial K ⧸ Ideal.span {(Polynomial.X ^ 2 : Polynomial K)})
    (he : e DualNumber.eps = Ideal.Quotient.mk _ Polynomial.X)
    (π : (Polynomial K ⧸ Ideal.span {(Polynomial.X ^ 2 : Polynomial K)}) →ₐ[K] K)
    (hπ : π (Ideal.Quotient.mk _ Polynomial.X) = 0) :
    (TrivSqZeroExt.fstHom K K K).comp (e.symm : _ →ₐ[K] DualNumber K) = π := by
  apply Ideal.Quotient.algHom_ext
  apply Polynomial.algHom_ext
  have h : e.symm (Ideal.Quotient.mk _ Polynomial.X) = DualNumber.eps :=
    e.symm_apply_eq.mpr he.symm
  simp [h, hπ]

/-- The map `a + bt + (t²) ↦ a` from `K[t]/(t²)` to `K` used in the source exists: there is a
`K`-algebra map `π` with `π(a + bt + (t²)) = a`; it is the `K`-algebra map with `π(t) = 0`.
See more: clay-harmonic-analysis-trace-formula, §3, prose. -/
theorem exists_algHom_quotient_X_sq :
    ∃ π : (Polynomial K ⧸ Ideal.span {(Polynomial.X ^ 2 : Polynomial K)}) →ₐ[K] K,
      ∀ a b : K, π (Ideal.Quotient.mk _ (Polynomial.C a + Polynomial.C b * Polynomial.X)) = a := by
  obtain ⟨e, he⟩ := exists_algEquiv_dualNumber_quotient_X_sq (K := K)
  refine ⟨(TrivSqZeroExt.fstHom K K K).comp (e.symm : _ →ₐ[K] DualNumber K), fun a b => ?_⟩
  have h : e.symm (Ideal.Quotient.mk _ (Polynomial.C a + Polynomial.C b * Polynomial.X)) =
      TrivSqZeroExt.inl a + b • DualNumber.eps :=
    e.symm_apply_eq.mpr (he a b).symm
  show TrivSqZeroExt.fst (e.symm _) = a
  rw [h]
  simp

/-- Helper lemma: a `K`-algebra map `π : K[t]/(t²) → K` with `π(t) = 0` is the map used in the
source: it sends `a + bt + (t²)` to `a`.
See more: clay-harmonic-analysis-trace-formula, §3, prose. -/
theorem algHom_quotient_X_sq_apply
    (π : (Polynomial K ⧸ Ideal.span {(Polynomial.X ^ 2 : Polynomial K)}) →ₐ[K] K)
    (hπ : π (Ideal.Quotient.mk _ Polynomial.X) = 0) (a b : K) :
    π (Ideal.Quotient.mk _ (Polynomial.C a + Polynomial.C b * Polynomial.X)) = a := by
  have hC : ∀ c : K, π (Ideal.Quotient.mk _ (Polynomial.C c)) = c := fun c =>
    π.commutes c
  rw [map_add, map_mul, map_add, map_mul, hC, hC, hπ, mul_zero, add_zero]

/-- Helper lemma: a `K`-algebra isomorphism `e : K[ε] ≅ K[t]/(t²)` with `e(ε) = t` is the one
sending `a + bε` to `a + bt + (t²)`, matching the printed ⸤algebra K[t]/(t2 )⸥ with the dual
numbers.
See more: clay-harmonic-analysis-trace-formula, §3, prose. -/
theorem algEquiv_dualNumber_quotient_X_sq_apply
    (e : DualNumber K ≃ₐ[K] Polynomial K ⧸ Ideal.span {(Polynomial.X ^ 2 : Polynomial K)})
    (he : e DualNumber.eps = Ideal.Quotient.mk _ Polynomial.X) (a b : K) :
    e (TrivSqZeroExt.inl a + b • DualNumber.eps) =
      Ideal.Quotient.mk _ (Polynomial.C a + Polynomial.C b * Polynomial.X) := by
  have hs : b • Ideal.Quotient.mk (Ideal.span {(Polynomial.X ^ 2 : Polynomial K)}) Polynomial.X =
      Ideal.Quotient.mk _ (Polynomial.C b * Polynomial.X) := by
    rw [← Polynomial.smul_eq_C_mul]
    rfl
  rw [map_add, map_smul, he, ← TrivSqZeroExt.algebraMap_eq_inl, AlgEquiv.commutes, hs, map_add]
  rfl

/-- The tangent bundle `G(K[ε])` compared directly with its description in the source: for
`G` corepresented by `K[G]` and any isomorphism `e : K[ε] ≅ K[t]/(t²)` with `ε ↦ t`, sending
`X : K[G] → K[t]/(t²)` to the point of `G(K[ε])` corepresented by `e⁻¹ ∘ X` is a bijection onto
`tangentBundle G`; and for the map `K[t]/(t²) → K` of the source (the `π` with `π(t) = 0`) it
turns composition with `π` into the map `G(K[ε]) → G(K)`, i.e. the projection of the tangent
bundle described in the source.
See more: clay-harmonic-analysis-trace-formula, §3, prose. -/
theorem bijective_homEquiv_tangentBundle_quotient [(G ⋙ forget GrpCat).IsCorepresentable]
    (e : DualNumber K ≃ₐ[K] Polynomial K ⧸ Ideal.span {(Polynomial.X ^ 2 : Polynomial K)})
    (he : e DualNumber.eps = Ideal.Quotient.mk _ Polynomial.X) :
    Function.Bijective (fun X : ringOfFunctions (C := CommAlgCat.{u} K) (G ⋙ forget GrpCat) →ₐ[K]
        Polynomial K ⧸ Ideal.span {(Polynomial.X ^ 2 : Polynomial K)} =>
      ((G ⋙ forget GrpCat).corepresentableBy.homEquiv
        (CommAlgCat.ofHom ((e.symm : _ →ₐ[K] DualNumber K).comp X)) : tangentBundle G)) ∧
    ∀ (π : (Polynomial K ⧸ Ideal.span {(Polynomial.X ^ 2 : Polynomial K)}) →ₐ[K] K),
      π (Ideal.Quotient.mk _ Polynomial.X) = 0 →
      ∀ X : ringOfFunctions (C := CommAlgCat.{u} K) (G ⋙ forget GrpCat) →ₐ[K]
          Polynomial K ⧸ Ideal.span {(Polynomial.X ^ 2 : Polynomial K)},
        (G.map (CommAlgCat.ofHom (TrivSqZeroExt.fstHom K K K))).hom
            ((G ⋙ forget GrpCat).corepresentableBy.homEquiv
              (CommAlgCat.ofHom ((e.symm : _ →ₐ[K] DualNumber K).comp X))) =
          (G ⋙ forget GrpCat).corepresentableBy.homEquiv (CommAlgCat.ofHom (π.comp X)) := by
  refine ⟨(bijective_homEquiv_tangentBundle G).1.comp
    (Function.bijective_iff_has_inverse.mpr ⟨fun Y => (e : DualNumber K →ₐ[K] _).comp Y,
      fun X => AlgHom.ext fun x => e.apply_symm_apply (X x),
      fun Y => AlgHom.ext fun x => e.symm_apply_apply (Y x)⟩),
    fun π hπ X => ?_⟩
  have h : (TrivSqZeroExt.fstHom K K K).comp ((e.symm : _ →ₐ[K] DualNumber K).comp X) =
      π.comp X := by
    rw [← AlgHom.comp_assoc, fstHom_comp_symm_eq e he π hπ]
  exact ((bijective_homEquiv_tangentBundle G).2 _).trans
    (congrArg (fun Y => (G ⋙ forget GrpCat).corepresentableBy.homEquiv (CommAlgCat.ofHom Y)) h)

/-- A point of `G(K[ε])` corepresented by `X : K[G] → K[ε]` lies in `tangentSpaceAt G g` exactly
when `X` followed by `a + bε ↦ a` is evaluation at `g`, the map `K[G] → K` corepresenting `g`.
This is the source's description of the tangent space at a point, with `T(G)` written with the
dual numbers.
See more: clay-harmonic-analysis-trace-formula, §3, prose. -/
theorem homEquiv_mem_tangentSpaceAt_iff [(G ⋙ forget GrpCat).IsCorepresentable]
    (g : G.obj (.of K K))
    (X : ringOfFunctions (C := CommAlgCat.{u} K) (G ⋙ forget GrpCat) →ₐ[K] DualNumber K) :
    ((G ⋙ forget GrpCat).corepresentableBy.homEquiv (CommAlgCat.ofHom X) : tangentBundle G) ∈
        tangentSpaceAt G g ↔
      (TrivSqZeroExt.fstHom K K K).comp X =
        ((G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm g).hom := by
  change (G.map (CommAlgCat.ofHom (TrivSqZeroExt.fstHom K K K))).hom _ = g ↔ _
  refine (Eq.congr_left ((bijective_homEquiv_tangentBundle G).2 X)).trans ?_
  exact ⟨fun h => congrArg CommAlgCat.Hom.hom ((Equiv.eq_symm_apply _).mpr h),
    fun h => (Equiv.eq_symm_apply _).mp (CommAlgCat.hom_ext h)⟩

/-- The tangent space `tangentSpaceAt G g` compared with the fibre in the source, written with
the dual numbers: for `G` corepresented by `K[G]`, the corepresenting bijection carries the set
of `K`-algebra maps `X : K[G] → K[ε]` whose composite with `a + bε ↦ a` is evaluation at `g`
one to one onto `tangentSpaceAt G g`. At `g = 1` this gives the source's description of the
tangent space at the identity.
See more: clay-harmonic-analysis-trace-formula, §3. -/
theorem bijOn_homEquiv_tangentSpaceAt [(G ⋙ forget GrpCat).IsCorepresentable]
    (g : G.obj (.of K K)) :
    Set.BijOn (fun X : ringOfFunctions (C := CommAlgCat.{u} K) (G ⋙ forget GrpCat) →ₐ[K]
        DualNumber K =>
      ((G ⋙ forget GrpCat).corepresentableBy.homEquiv (CommAlgCat.ofHom X) : tangentBundle G))
      {X | (TrivSqZeroExt.fstHom K K K).comp X =
        ((G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm g).hom}
      (tangentSpaceAt G g) := by
  refine ⟨fun X hX => (homEquiv_mem_tangentSpaceAt_iff G g X).mpr hX,
    (bijective_homEquiv_tangentBundle G).1.injective.injOn, fun y hy => ?_⟩
  obtain ⟨X, rfl⟩ := (bijective_homEquiv_tangentBundle G).1.surjective y
  exact ⟨X, (homEquiv_mem_tangentSpaceAt_iff G g X).mp hy, rfl⟩

/-- The tangent space `tangentSpaceAt G g` compared with the fibre over `K[t]/(t²)` itself: for
`G` corepresented by `K[G]`, any isomorphism `e : K[ε] ≅ K[t]/(t²)` with `ε ↦ t`, and the
projection `π : K[t]/(t²) → K` with `π(t) = 0`, the map `X ↦` (the point corepresented by
`e⁻¹ ∘ X`) carries `{X : K[G] → K[t]/(t²) | π ∘ X = evaluation at g}` one to one onto
`tangentSpaceAt G g`. At `g = 1` this gives the source's description of the tangent space at
the identity.
See more: clay-harmonic-analysis-trace-formula, §3. -/
theorem bijOn_homEquiv_tangentSpaceAt_quotient [(G ⋙ forget GrpCat).IsCorepresentable]
    (e : DualNumber K ≃ₐ[K] Polynomial K ⧸ Ideal.span {(Polynomial.X ^ 2 : Polynomial K)})
    (he : e DualNumber.eps = Ideal.Quotient.mk _ Polynomial.X)
    (π : (Polynomial K ⧸ Ideal.span {(Polynomial.X ^ 2 : Polynomial K)}) →ₐ[K] K)
    (hπ : π (Ideal.Quotient.mk _ Polynomial.X) = 0) (g : G.obj (.of K K)) :
    Set.BijOn (fun X : ringOfFunctions (C := CommAlgCat.{u} K) (G ⋙ forget GrpCat) →ₐ[K]
        Polynomial K ⧸ Ideal.span {(Polynomial.X ^ 2 : Polynomial K)} =>
      ((G ⋙ forget GrpCat).corepresentableBy.homEquiv
        (CommAlgCat.ofHom ((e.symm : _ →ₐ[K] DualNumber K).comp X)) : tangentBundle G))
      {X | π.comp X = ((G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm g).hom}
      (tangentSpaceAt G g) := by
  have hmem : ∀ X : ringOfFunctions (C := CommAlgCat.{u} K) (G ⋙ forget GrpCat) →ₐ[K]
      Polynomial K ⧸ Ideal.span {(Polynomial.X ^ 2 : Polynomial K)},
      ((G ⋙ forget GrpCat).corepresentableBy.homEquiv
        (CommAlgCat.ofHom ((e.symm : _ →ₐ[K] DualNumber K).comp X)) : tangentBundle G) ∈
          tangentSpaceAt G g ↔
        π.comp X = ((G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm g).hom := by
    intro X
    have h : (TrivSqZeroExt.fstHom K K K).comp ((e.symm : _ →ₐ[K] DualNumber K).comp X) =
        π.comp X := by
      rw [← AlgHom.comp_assoc, fstHom_comp_symm_eq e he π hπ]
    exact (homEquiv_mem_tangentSpaceAt_iff G g _).trans (Eq.congr_left h)
  have hb := (bijective_homEquiv_tangentBundle_quotient G e he).1
  refine ⟨fun X hX => (hmem X).mpr hX, hb.injective.injOn, fun y hy => ?_⟩
  obtain ⟨X, rfl⟩ := hb.surjective y
  exact ⟨X, (hmem X).mp hy, rfl⟩

/-- The tangent space at `1` is the Lie algebra as a set: `tangentSpaceAt G 1` is the underlying
set of `lieAlgebra G`, the kernel of `G(K[ε]) → G(K)`, for every group functor `G`. This
compares the tangent space at `1` of the source with `lieAlgebra G`.
See more: clay-harmonic-analysis-trace-formula, §3. -/
theorem tangentSpaceAt_one_eq_lieAlgebra :
    tangentSpaceAt G 1 = (lieAlgebra G : Set (tangentBundle G)) :=
  Set.ext fun _ => MonoidHom.mem_ker.symm

end AlgebraicGeometry.AffineGroupScheme
