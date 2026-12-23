/-
Charts of curves at one curve, for families of structures with different parameters.
-/
import Canon.Lemmas.BareCurves.ChartTransfer

/-!
# Charts with other parameters

A chart of curves has coordinates, and the equation has parameters.  The difference of their numbers
depends on the curve and on the structures near it only.

## Main result

* `BareCurves.IsChart.finrank_add_finrank_eq`: **the coordinates of two charts** at one curve.
-/

open Filter Function Manifold Metric Module Set SkeinCount Topology
open BorderedRiemannSurface (IsBiholomorphism)
open scoped ContDiff

noncomputable section

namespace BareCurves

section Algebra

variable {V V' P P' H : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup V'] [Module ℝ V'] [FiniteDimensional ℝ V'] [AddCommGroup P] [Module ℝ P]
  [FiniteDimensional ℝ P] [AddCommGroup P'] [Module ℝ P'] [FiniteDimensional ℝ P'] [AddCommGroup H]
  [Module ℝ H]

/-- The dimension of a space that is mapped onto `P` with the kernel `V`, up to a subspace `T`. -/
private theorem finrank_quotient_eq {T : Submodule ℝ H} {π : H →ₗ[ℝ] P} {L : V →ₗ[ℝ] H}
    (hπ : Surjective π) (hT : T ≤ π.ker) (hL : ∀ a, π (L a) = 0)
    (h : ∀ x, π x = 0 → ∃! a, x - L a ∈ T) : finrank ℝ (H ⧸ T) = finrank ℝ V + finrank ℝ P := by
  let ψ : H ⧸ T →ₗ[ℝ] P := T.liftQ π hT
  have hψ : Surjective ψ := fun c => (hπ c).imp' T.mkQ fun x hx => hx
  let e : V ≃ₗ[ℝ] ψ.ker := .ofBijective ((T.mkQ ∘ₗ L).codRestrict ψ.ker hL) ⟨fun a b hab => by
    have h1 : T.mkQ (L a) = T.mkQ (L b) := congrArg Subtype.val hab
    exact (h (L a) (hL a)).unique (by simp) ((Submodule.Quotient.eq T).1 h1), fun ⟨x, hx⟩ => by
    obtain ⟨x, rfl⟩ := T.mkQ_surjective x
    obtain ⟨a, ha, -⟩ := h x hx
    exact ⟨a, Subtype.ext ((Submodule.Quotient.eq T).2 ha).symm⟩⟩
  have : FiniteDimensional ℝ ψ.ker := Module.Finite.equiv e
  have : FiniteDimensional ℝ ((H ⧸ T) ⧸ ψ.ker) := Module.Finite.equiv ψ.quotKerEquivRange.symm
  have : FiniteDimensional ℝ (H ⧸ T) := .of_submodule_quotient ψ.ker
  have h1 := ψ.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 hψ, finrank_top, ← e.finrank_eq] at h1
  omega

variable {U Q : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup Q] [Module ℝ Q]

/-- If two operators continue `D` by parameters and are onto, then the dimensions of their kernels,
up to a subspace `T`, differ by the numbers of the parameters. -/
private theorem finrank_add_finrank_eq_of_onto {D : U →ₗ[ℝ] Q} {T : Submodule ℝ U} {g : P →ₗ[ℝ] Q}
    {g' : P' →ₗ[ℝ] Q} {L : V →ₗ[ℝ] P × U} {L' : V' →ₗ[ℝ] P' × U}
    (h : ∀ a, g (L a).1 + D (L a).2 = 0) (h' : ∀ a, g' (L' a).1 + D (L' a).2 = 0)
    (hT : ∀ c ξ, g c + D ξ = 0 → ∃! a, (L a).1 = c ∧ ξ - (L a).2 ∈ T)
    (hT' : ∀ c ξ, g' c + D ξ = 0 → ∃! a, (L' a).1 = c ∧ ξ - (L' a).2 ∈ T)
    (hs : ∀ c', ∃ c ξ, g c + D ξ = g' c') (hs' : ∀ c, ∃ c' ξ, g' c' + D ξ = g c) :
    finrank ℝ V + finrank ℝ P' = finrank ℝ V' + finrank ℝ P := by
  let K := (g.coprod (g'.coprod D)).ker
  let T₀ : Submodule ℝ K := ((⊥ : Submodule ℝ P).prod ((⊥ : Submodule ℝ P').prod T)).comap K.subtype
  have hK (c c' ξ) (hx : g c + (g' c' + D ξ) = 0) : (c, c', ξ) ∈ K := hx
  have h1 := finrank_quotient_eq (T := T₀)
    (π := LinearMap.fst ℝ P' U ∘ₗ LinearMap.snd ℝ P (P' × U) ∘ₗ K.subtype)
    (L := (LinearMap.prod (.fst ℝ P U ∘ₗ L) (.inr ℝ P' U ∘ₗ .snd ℝ P U ∘ₗ L)).codRestrict K
      fun a => hK _ _ _ (by simpa using h a)) (fun c' => ?_) (fun x hx => hx.2.1) (fun a => rfl)
    fun x hx => ?_
  have h2 := finrank_quotient_eq (T := T₀) (π := LinearMap.fst ℝ P (P' × U) ∘ₗ K.subtype)
    (L := (LinearMap.prod 0 L').codRestrict K fun a => hK _ _ _ (by simpa using h' a))
    (fun c => ?_) (fun x hx => hx.1) (fun a => rfl) fun x hx => ?_
  · omega
  · obtain ⟨c', ξ, h2⟩ := hs' c
    exact ⟨⟨(c, -c', -ξ), hK _ _ _ (by rw [← h2]; simp; abel)⟩, rfl⟩
  · obtain ⟨⟨c, c', ξ⟩, hx'⟩ := x
    obtain rfl : c = 0 := hx
    have h3 : g 0 + (g' c' + D ξ) = 0 := hx'
    rw [map_zero, zero_add] at h3
    refine (existsUnique_congr fun a => ?_).1 (hT' c' ξ h3)
    change _ ↔ (0 : P) - 0 = 0 ∧ c' - (L' a).1 = 0 ∧ ξ - (L' a).2 ∈ T
    rw [sub_eq_zero (a := c'), eq_comm, sub_self, eq_self, true_and]
  · obtain ⟨c, ξ, h2⟩ := hs c'
    exact ⟨⟨(-c, c', -ξ), hK _ _ _ (by rw [← h2]; simp)⟩, rfl⟩
  · obtain ⟨⟨c, c', ξ⟩, hx'⟩ := x
    obtain rfl : c' = 0 := hx
    have h3 : g c + (g' 0 + D ξ) = 0 := hx'
    rw [map_zero, zero_add] at h3
    refine (existsUnique_congr fun a => ?_).1 (hT c ξ h3)
    change _ ↔ c - (L a).1 = 0 ∧ (0 : P') - 0 = 0 ∧ ξ - (L a).2 ∈ T
    rw [sub_eq_zero (a := c), eq_comm, sub_self, eq_self, true_and]

end Algebra

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X}

section Surfaces

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] {T : Type} [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]
  [BorderedRiemannSurface T]

/-- The values `ξ p b` are tangent to the curve `u` and come from a smooth field of endomorphisms of
the surface. -/
private def IsTangentForm (u : S → X) (ξ : S → EuclideanSpace ℝ (Fin 2) → E) : Prop :=
  ∃ β : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
    ContMDiff (𝓡∂ 2).tangent (𝓡∂ 2).tangent ∞ (fun b : TangentBundle (𝓡∂ 2) S =>
      (⟨b.1, β b.1 b.2⟩ : TangentBundle (𝓡∂ 2) S)) ∧ ∀ p b, ξ p b = curveDeriv u p (β p b)

/-- The field `ξ` is tangent to the curve `u`, and at the boundary to the boundary. -/
private def IsTangentField (u : S → X) (ξ : S → E) : Prop :=
  ∃ η : S → EuclideanSpace ℝ (Fin 2),
    ContMDiff (𝓡∂ 2) (𝓡∂ 2).tangent ∞ (fun p => (⟨p, η p⟩ : TangentBundle (𝓡∂ 2) S)) ∧
      (∀ p ∈ (𝓡∂ 2).boundary S, η p 0 = 0) ∧ ∀ p, ξ p = curveDeriv u p (η p)

/-- The smooth forms along the curve `u` that are antilinear for the structures `A`. -/
private def formsAlong (A : S → EndoField E X) (u : S → X) :
    Set (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E) :=
  {f | ContMDiff (𝓡∂ 2).tangent 𝓘(ℝ, E).tangent ∞ (fun b : TangentBundle (𝓡∂ 2) S =>
      (⟨u b.1, f b.1 b.2⟩ : TangentBundle 𝓘(ℝ, E) X)) ∧
    ∀ p b, f p (turn b) = -structureAt (A p) (u p) (f p b)}

omit [BorderedRiemannSurface S] in
/-- Linear combinations of smooth fields of tangent vectors are smooth. -/
private theorem contMDiff_vectors_add [IsManifold (𝓡∂ 2) ∞ S] {G H N : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [TopologicalSpace H] {K : ModelWithCorners ℝ G H} [TopologicalSpace N]
    [ChartedSpace H N] {g : N → S} {w w' : N → EuclideanSpace ℝ (Fin 2)}
    (hg : ContMDiff K (𝓡∂ 2) ∞ g)
    (hw : ContMDiff K (𝓡∂ 2).tangent ∞ fun q => (⟨g q, w q⟩ : TangentBundle (𝓡∂ 2) S))
    (hw' : ContMDiff K (𝓡∂ 2).tangent ∞ fun q => (⟨g q, w' q⟩ : TangentBundle (𝓡∂ 2) S)) (a b : ℝ) :
    ContMDiff K (𝓡∂ 2).tangent ∞
      fun q => (⟨g q, a • w q + b • w' q⟩ : TangentBundle (𝓡∂ 2) S) := fun q => by
  refine (contMDiffAt_vectors_sum (y := fun _ => ![a, b]) (w := ![w, w']) (hg q) contMDiffAt_const
    (Fin.forall_fin_two.2 ⟨hw q, hw' q⟩)).congr_of_eventuallyEq (.of_forall fun q => ?_)
  exact congrArg (fun x : EuclideanSpace ℝ (Fin 2) => (⟨g q, x⟩ : TangentBundle (𝓡∂ 2) S))
    (Fin.sum_univ_two fun k => ![a, b] k • ![w, w'] k q).symm

variable {e : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T} (he : IsBiholomorphism e) {u : T → X}

include he

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- Tangent fields in another parametrisation. -/
private theorem IsTangentField.of_comp {ξ : T → E} (h : IsTangentField (u ∘ e) (ξ ∘ e)) :
    IsTangentField u ξ := by
  obtain ⟨η, hη, hηb, h⟩ := h
  refine ⟨fun q => surfaceDeriv e (e.symm q) (η (e.symm q)), ?_, fun q hq => ?_, fun q => ?_⟩
  · refine ((e.contMDiff.contMDiff_tangentMap le_rfl).comp (hη.comp e.symm.contMDiff)).congr
      fun q => ?_
    exact congrArg (fun x : T => (⟨x, surfaceDeriv e (e.symm q) (η (e.symm q))⟩ :
      TangentBundle (𝓡∂ 2) T)) (e.apply_symm_apply q).symm
  · have h1 := (BorderedRiemannSurface.apply_mem_boundary_iff e.symm q).2 hq
    obtain ⟨c, -, h2⟩ := exists_surfaceDeriv_single_one he h1
    have h3 : η (e.symm q) = η (e.symm q) 1 • EuclideanSpace.single 1 1 := by
      ext k
      fin_cases k <;> simp [hηb _ h1]
    change surfaceDeriv e (e.symm q) (η (e.symm q)) 0 = 0
    rw [h3, map_smul, h2]
    simp
  · have h1 := h (e.symm q)
    rw [curveDeriv_comp, ContinuousLinearMap.comp_apply, e.apply_symm_apply, comp_apply,
      e.apply_symm_apply] at h1
    exact h1

/-- Solutions of the linearised equation in another parametrisation. -/
private theorem IsTangentForm.of_comp {J' : P → T → EndoField E X} {ε c : P} {ξ : T → E}
    (h : IsTangentForm (u ∘ e) (sheetEquation (fun ε p => J' ε (e p)) ε (u ∘ e) c (ξ ∘ e))) :
    IsTangentForm u (sheetEquation J' ε u c ξ) := by
  obtain ⟨β, hβ, h1⟩ := h
  refine ⟨fun q => (surfaceDeriv e (e.symm q)).comp
    ((β (e.symm q)).comp (surfaceDeriv e.symm q)), ?_, fun q b => ?_⟩
  · refine ((e.contMDiff.contMDiff_tangentMap le_rfl).comp (hβ.comp
      (e.symm.contMDiff.contMDiff_tangentMap le_rfl))).congr fun b => ?_
    exact congrArg (fun x : T => (⟨x, surfaceDeriv e (e.symm b.1) (β (e.symm b.1)
      (surfaceDeriv e.symm b.1 b.2))⟩ : TangentBundle (𝓡∂ 2) T)) (e.apply_symm_apply b.1).symm
  · obtain ⟨p, rfl⟩ : ∃ p, e p = q := ⟨e.symm q, e.apply_symm_apply q⟩
    have h2 := DFunLike.congr_fun (surfaceDeriv_symm_comp e.symm (e p)) b
    rw [ContinuousLinearMap.comp_apply, e.symm_apply_apply] at h2
    have h3 := h1 p (surfaceDeriv e.symm (e p) b)
    rw [sheetEquation, show ξ ∘ e = fun p => ξ (e p) from rfl] at h3
    simp only [linearisedEquation_comp he, curveDeriv_comp, ContinuousLinearMap.comp_apply,
      surfaceDeriv_turn he, show surfaceDeriv e p (surfaceDeriv e.symm (e p) b) = b from h2] at h3
    simp only [ContinuousLinearMap.comp_apply, e.symm_apply_apply]
    exact h3

end Surfaces

variable [FiniteDimensional ℝ E] [IsManifold (𝓡 3) ∞ M] {V : Type} [NormedAddCommGroup V]
  [NormedSpace ℝ V] {u : BareMap (range i)} {J' : P → u.carrier → EndoField E X} {r : ℝ} {y : V → P}
  {v : V → BareMap (range i)} {θ : ∀ z, u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (v z).carrier}

section Chart

variable (h : IsChart i u J' r y v θ)

include h

/-- The velocities of a chart at its first curve solve the linearised equation. -/
private theorem IsChart.isTangentForm_zero (hi : IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i) (a : V) :
    let ζ := familyVelocity E (fun z p => (v z).toFun (θ z p)) 0 a
    ζ ∈ bundleSections i u.toFun (fun _ => .id ℝ E) ∧
      IsTangentForm u.toFun (sheetEquation J' 0 u.toFun (fderiv ℝ y 0 a) ζ) := by
  intro ζ
  obtain ⟨h1, h2⟩ := h.exists_sheetEquation_eq (mem_ball_self h.pos) hi a
  obtain ⟨h3, h4, h5⟩ := h.apply_zero
  have h6 : (v 0).toFun = u.toFun ∘ (θ 0).symm := by
    rw [← h5]
    exact funext fun p => by simp
  rw [h6] at h1 h2
  rw [h3] at h2
  exact ⟨comp_mem_bundleSections_iff.1 h1, .of_comp h4.symm h2⟩

omit [FiniteDimensional ℝ E] [IsManifold (𝓡 3) ∞ M] in
/-- All solutions of the linearised equation are velocities, up to tangent fields. -/
private theorem IsChart.existsUnique_zero (c : P) {ξ : u.carrier → E}
    (hξ : ξ ∈ bundleSections i u.toFun fun _ => .id ℝ E)
    (hs : IsTangentForm u.toFun (sheetEquation J' 0 u.toFun c ξ)) :
    ∃! a : V, fderiv ℝ y 0 a = c ∧ IsTangentField u.toFun
      (ξ - familyVelocity E (fun z p => (v z).toFun (θ z p)) 0 a) := by
  obtain ⟨h3, h4, h5⟩ := h.apply_zero
  have h6 : (v 0).toFun = u.toFun ∘ (θ 0).symm := by
    rw [← h5]
    exact funext fun p => by simp
  have hc {Y : Type} (f : u.carrier → Y) : (f ∘ (θ 0).symm) ∘ θ 0 = f := funext fun p => by simp
  obtain ⟨β, hβ, h7⟩ := IsTangentForm.of_comp (J' := fun e q => J' e ((θ 0).symm q)) (ε := 0)
    (c := c) (u := (v 0).toFun) (ξ := ξ ∘ (θ 0).symm) h4 (by simpa [h5, hc] using hs)
  refine (existsUnique_congr fun a => and_congr_right' ⟨?_, fun h8 => ?_⟩).1
    (h.existsUnique_tangent 0 (mem_ball_self h.pos) c (ξ ∘ (θ 0).symm)
      (h6 ▸ comp_mem_bundleSections_iff.2 hξ) β hβ (h3 ▸ h7))
  · rintro ⟨η, hη, hηb, h8⟩
    refine .of_comp h4.symm ⟨η, hη, hηb, fun q => ?_⟩
    obtain ⟨p, rfl⟩ : ∃ p, θ 0 p = q := ⟨(θ 0).symm q, (θ 0).apply_symm_apply q⟩
    have h9 := h8 p
    rw [comp_apply, (θ 0).symm_apply_apply] at h9
    rw [← h6, comp_apply, (θ 0).symm_apply_apply]
    exact sub_eq_iff_eq_add'.2 h9
  · obtain ⟨η, hη, hηb, h9⟩ := IsTangentField.of_comp (u := (v 0).toFun)
      (ξ := (ξ - familyVelocity E (fun z p => (v z).toFun (θ z p)) 0 a) ∘ (θ 0).symm) h4
        (by rwa [hc, h5])
    refine ⟨η, hη, hηb, fun p => ?_⟩
    have h10 := h9 (θ 0 p)
    rw [comp_apply, (θ 0).symm_apply_apply] at h10 ⊢
    exact sub_eq_iff_eq_add'.1 h10

omit [FiniteDimensional ℝ E] [IsManifold (𝓡 3) ∞ M] in
/-- The first curve of a chart is holomorphic. -/
private theorem IsChart.curveDeriv_turn (p : u.carrier) (b : EuclideanSpace ℝ (Fin 2)) :
    curveDeriv (E := E) u.toFun p (turn b) =
      structureAt (J' 0 p) (u.toFun p) (curveDeriv u.toFun p b) := by
  obtain ⟨h1, h2, h3⟩ := h.apply_zero
  have h0 := mem_ball_self (x := (0 : V)) h.pos
  have h4 := (h.isHolomorphic 0 h0).curveDeriv_turn (p := θ 0 p)
    (((h.isSheetFamily 0 h0).1 _).isAlmostComplexStructure.comp_self _) (surfaceDeriv (θ 0) p b)
  rw [← h3, curveDeriv_comp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    surfaceDeriv_turn h2, h4, h1, Diffeomorph.symm_apply_apply]
  rfl

omit [FiniteDimensional ℝ E] [IsManifold (𝓡 3) ∞ M] in
/-- The first curve of a chart is smooth. -/
private theorem IsChart.contMDiff_zero : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun := by
  rw [← h.apply_zero.2.2]
  exact (h.isHolomorphic 0 (mem_ball_self h.pos)).1.comp (θ 0).contMDiff

/-- The linearised equation of a chart, up to tangent forms and fields of its first curve. -/
private theorem IsChart.exists_operators (hi : IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i)
    {U : Submodule ℝ (u.carrier → E)}
    (hU : ∀ ξ, ξ ∈ U ↔ ξ ∈ bundleSections i u.toFun fun _ => .id ℝ E) {T : Submodule ℝ U}
    (hT : ∀ ξ : U, ξ ∈ T ↔ IsTangentField u.toFun ξ.1)
    {Z : Submodule ℝ (u.carrier → EuclideanSpace ℝ (Fin 2) →L[ℝ] E)}
    (hZ : ∀ f, f ∈ Z ↔ IsTangentForm u.toFun fun p b => f p b)
    {D : U →ₗ[ℝ] (u.carrier → EuclideanSpace ℝ (Fin 2) →L[ℝ] E) ⧸ Z}
    (hD : ∀ ξ, D ξ = Z.mkQ fun p => linearisedEquation (J' 0 p) u.toFun ξ.1 p) :
    ∃ (g : P →ₗ[ℝ] (u.carrier → EuclideanSpace ℝ (Fin 2) →L[ℝ] E) ⧸ Z) (L : V →ₗ[ℝ] P × U),
      (∀ a, g (L a).1 + D (L a).2 = 0) ∧
      (∀ c ξ, g c + D ξ = 0 → ∃! a, (L a).1 = c ∧ ξ - (L a).2 ∈ T) ∧
      (∀ c, ∃ f ∈ formsAlong (J' 0) u.toFun, g c = Z.mkQ f) ∧
      ∀ f ∈ formsAlong (J' 0) u.toFun, ∃ c ξ, g c + D ξ = Z.mkQ f := by
  obtain ⟨h1, h2, h3⟩ := h.apply_zero
  have hJ : IsSheetFamily J' 0 u.toFun := by
    have h4 := h.isSheetFamily 0 (mem_ball_self h.pos)
    rwa [h1, h3] at h4
  let A (c : P) (p : u.carrier) : E →L[ℝ] E :=
    fderiv ℝ (fun e => structureAt (J' e p) (u.toFun p)) 0 c
  let g : P →ₗ[ℝ] u.carrier → EuclideanSpace ℝ (Fin 2) →L[ℝ] E :=
    { toFun c p := (A c p).comp ((curveDeriv u.toFun p).comp turn)
      map_add' c c' := funext fun p => by simp only [A, map_add, ContinuousLinearMap.add_comp]; rfl
      map_smul' r c := funext fun p => by
        simp only [A, map_smul, ContinuousLinearMap.smul_comp]
        rfl }
  have hg (c : P) (ξ : u.carrier → E) (p b) : sheetEquation J' 0 u.toFun c ξ p b =
      g c p b + linearisedEquation (J' 0 p) u.toFun ξ p b := by
    have h4 := ((hJ.1 p).differentiableAt_structureAt (u.toFun p)).hasFDerivAt.clm_apply
      (hasFDerivAt_const (curveDeriv (E := E) u.toFun p (turn b)) 0)
    rw [sheetEquation, h4.fderiv, add_comm]
    simp [g, A]
  have hgD (c : P) (ξ : U) (f) : Z.mkQ (g c) + D ξ = Z.mkQ f ↔
      IsTangentForm u.toFun fun p b => sheetEquation J' 0 u.toFun c ξ.1 p b - f p b := by
    rw [hD, ← map_add]
    refine (Submodule.Quotient.eq Z).trans ((hZ _).trans (iff_of_eq (congrArg _ ?_)))
    exact funext fun p => funext fun b => congrArg (· - f p b) (hg c ξ.1 p b).symm
  have hgD' (c : P) (ξ : U) : Z.mkQ (g c) + D ξ = 0 ↔
      IsTangentForm u.toFun (sheetEquation J' 0 u.toFun c ξ.1) := by
    simpa using hgD c ξ 0
  have hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun := h.contMDiff_zero
  let d (p : u.carrier) : V →L[ℝ] E :=
    mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (fun z => (v z).toFun (θ z p)) 0
  refine ⟨Z.mkQ ∘ₗ g,
    { toFun a := (fderiv ℝ y 0 a, ⟨familyVelocity E (fun z p => (v z).toFun (θ z p)) 0 a,
        (hU _).2 (h.isTangentForm_zero hi a).1⟩)
      map_add' a b := Prod.ext (map_add _ a b) (Subtype.ext (funext fun p => map_add (d p) a b))
      map_smul' r a :=
        Prod.ext (map_smul _ r a) (Subtype.ext (funext fun p => map_smul (d p) r a)) },
    fun a => (hgD' _ _).2 (h.isTangentForm_zero hi a).2, fun c ξ hξ => ?_, fun c => ⟨g c, ?_, rfl⟩,
    fun f hf => ?_⟩
  · exact (existsUnique_congr fun a => and_congr_right' (hT _).symm).1
      (h.existsUnique_zero c ((hU _).1 ξ.2) ((hgD' c ξ).1 hξ))
  · refine ⟨contMDiff_field_apply hu (fun w => hJ.isSmoothAlong c) (Bundle.contMDiff_proj _)
      ((hu.contMDiff_tangentMap (m := ∞) (by simp)).comp contMDiff_turn), fun p b => ?_⟩
    refine (congrArg (A c p) (h.curveDeriv_turn p (turn b))).trans ?_
    exact (hJ.1 p).fderiv_structureAt_apply (u.toFun p) c _
  · have h4 : IsOntoFor i J' 0 u.toFun := by
      refine (h.isOntoFor 0 (mem_ball_self h.pos)).transfer (g := (θ 0).symm) (f := .id ℝ P) h2.symm
        (by rw [← h3]; exact funext fun p => by simp) hJ.1 fun p => .of_forall fun q => by simp [h1]
    obtain ⟨c, ξ, hξ, h5⟩ := h4 f hf.1 hf.2
    exact ⟨c, ⟨ξ, (hU _).2 hξ⟩, (hgD c _ f).2 ⟨0, (Bundle.contMDiff_zeroSection ℝ _).comp
      (Bundle.contMDiff_proj _), fun p b => (sub_eq_zero.2 (h5 p b)).trans (map_zero _).symm⟩⟩

end Chart

/-- **The coordinates of two charts** at one curve: their numbers differ by the numbers of
parameters. -/
theorem IsChart.finrank_add_finrank_eq {P' V' : Type} [NormedAddCommGroup P'] [NormedSpace ℝ P']
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ P] [FiniteDimensional ℝ P']
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ V'] {J₁ : P' → u.carrier → EndoField E X} {r' : ℝ}
    {y' : V' → P'} {v' : V' → BareMap (range i)}
    {θ' : ∀ z, u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (v' z).carrier} (hi : IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i)
    (h : IsChart i u J' r y v θ) (h' : IsChart i u J₁ r' y' v' θ')
    (hJ : ∀ p, ∀ᶠ x in 𝓝 (u.toFun p), J₁ 0 p x = J' 0 p x) :
    finrank ℝ V + finrank ℝ P' = finrank ℝ V' + finrank ℝ P := by
  have hu := h.contMDiff_zero
  have hu' (p : u.carrier) (a b : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
      a • curveDeriv (E := E) u.toFun p x + b • curveDeriv u.toFun p y =
        curveDeriv u.toFun p (a • x + b • y) := by rw [map_add, map_smul, map_smul]
  let U : Submodule ℝ (u.carrier → E) := .ofLinearComb (bundleSections i u.toFun fun _ => .id ℝ E)
    ⟨0, contMDiff_field_zero hu, fun _ => rfl, fun p hp => (u.mapsTo_boundary hp).imp
      fun m hm => ⟨hm, 0, (map_zero (threefoldDeriv i m)).symm⟩⟩ <| by
    rintro ξ ⟨h1, -, h2⟩ ξ' ⟨h1', -, h2'⟩ a b
    refine ⟨contMDiff_field_add (contMDiff_field_smul a h1) (contMDiff_field_smul b h1'),
      fun _ => rfl, fun p hp => ?_⟩
    obtain ⟨m, hm, x, hx⟩ := h2 p hp
    obtain ⟨m', hm', x', hx'⟩ := h2' p hp
    obtain rfl := hi.isEmbedding.injective (hm.trans hm'.symm)
    exact ⟨m, hm, a • x + b • x', by simp [hx, hx']⟩
  let T : Submodule ℝ (u.carrier → E) := .ofLinearComb {ξ | IsTangentField u.toFun ξ}
    ⟨0, 0, Bundle.contMDiff_zeroSection ℝ _, fun _ _ => rfl, fun _ => (map_zero _).symm⟩ <| by
    rintro ξ ⟨η, hη, hηb, h1⟩ ξ' ⟨η', hη', hηb', h1'⟩ a b
    refine ⟨fun p => a • η p + b • η' p, contMDiff_vectors_add contMDiff_id hη hη' a b,
      fun p hp => by simp [hηb p hp, hηb' p hp], fun p => ?_⟩
    rw [← hu', ← h1, ← h1']
    rfl
  let Z : Submodule ℝ (u.carrier → EuclideanSpace ℝ (Fin 2) →L[ℝ] E) :=
    .ofLinearComb {f | IsTangentForm u.toFun fun p b => f p b} ⟨0, 0,
      (Bundle.contMDiff_zeroSection ℝ _).comp (Bundle.contMDiff_proj _),
        fun _ _ => (map_zero _).symm⟩ <| by
    rintro f ⟨β, hβ, h1⟩ f' ⟨β', hβ', h1'⟩ a b
    refine ⟨fun p => a • β p + b • β' p,
      contMDiff_vectors_add (Bundle.contMDiff_proj _) hβ hβ' a b, fun p x => ?_⟩
    exact (congrArg₂ (a • · + b • ·) (h1 p x) (h1' p x)).trans (hu' p a b _ _)
  let D : U →ₗ[ℝ] u.carrier → EuclideanSpace ℝ (Fin 2) →L[ℝ] E :=
    { toFun ξ p := linearisedEquation (J' 0 p) u.toFun ξ.1 p
      map_add' ξ ξ' := funext fun p => linearisedEquation_add ξ.2.1 ξ'.2.1 p
      map_smul' a ξ := funext fun p => linearisedEquation_smul ξ.2.1 a p }
  obtain ⟨g, L, h1, h2, h3, h4⟩ := h.exists_operators hi (fun _ => .rfl) (T := T.comap U.subtype)
    (fun _ => .rfl) (Z := Z) (fun _ => .rfl) (D := Z.mkQ ∘ₗ D) fun _ => rfl
  obtain ⟨g', L', h1', h2', h3', h4'⟩ := h'.exists_operators hi (fun _ => .rfl)
    (T := T.comap U.subtype) (fun _ => .rfl) (Z := Z) (fun _ => .rfl) (D := Z.mkQ ∘ₗ D) fun ξ =>
      congrArg Z.mkQ (funext fun p => (linearisedEquation_congr_structure (hJ p)).symm)
  have hA : formsAlong (J₁ 0) u.toFun = formsAlong (J' 0) u.toFun := by
    have h5 (p) : structureAt (J₁ 0 p) (u.toFun p) = structureAt (J' 0 p) (u.toFun p) :=
      (hJ p).self_of_nhds
    simp only [formsAlong, h5]
  refine finrank_add_finrank_eq_of_onto h1 h1' h2 h2' (fun c => ?_) fun c => ?_
  · obtain ⟨f, hf, hc⟩ := h3' c
    exact hc ▸ h4 f (hA ▸ hf)
  · obtain ⟨f, hf, hc⟩ := h3 c
    exact hc ▸ h4' f (hA ▸ hf)

end BareCurves
