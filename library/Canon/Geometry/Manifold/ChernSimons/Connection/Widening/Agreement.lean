import Canon.Geometry.Manifold.ChernSimons.Connection
import Mathlib.Geometry.Manifold.PartitionOfUnity

open Bundle MulOpposite Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace ChernSimonsConnectionAgreement

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM ∞ M] {P : PrincipalBundle.{u} G M} [ChartedSpace H' P.E] [IsManifold I' ∞ P.E]

omit [IsManifold I' ∞ P.E] in
/-- On a principal bundle whose right action `(p, g) ↦ p·g` is smooth (as in a smooth principal
bundle of module `Canon.Geometry.Manifold.ChernSimons.Connection`), the vertical law
`Θ_p(d(a ↦ p·a)_1 ξ) = ξ` of a `𝔤`-valued 1-form holds at every point iff `i^*Θ = θ` on every fibre:
for every `p`, the pullback of `Θ` along the orbit map `i : a ↦ p·a` is the left
Maurer–Cartan form, `Θ_{p·a}(di_a v) = (dL_{a⁻¹})_a v` for all `a ∈ G` and `v ∈ T_a G`.
Catalogue: qt-con-affine-space-of-connections-on-a-principal-bundle. -/
theorem vertical_iff_orbit_pullback
    (hsmul : ContMDiff (I'.prod I) I' ∞ fun x : P.E × G ↦ op x.2 • x.1)
    (Θ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G) :
    (∀ (p : P.E) (ξ : GroupLieAlgebra I G), Θ p (mfderiv I I' (fun a : G ↦ op a • p) 1 ξ) = ξ) ↔
      ∀ (p : P.E) (a : G) (v : TangentSpace I a),
        Θ (op a • p) (mfderiv I I' (fun b : G ↦ op b • p) a v) =
          @id (GroupLieAlgebra I G) (mfderiv I I (fun b : G ↦ a⁻¹ * b) a v) := by
  have horb : ∀ (p : P.E) (a : G), MDifferentiableAt I I' (fun b : G ↦ op b • p) a :=
    fun p a ↦ (hsmul.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt
      (by simp)
  have hmul : ∀ a b : G, MDifferentiableAt I I (a * ·) b :=
    fun a b ↦ (contMDiff_mul_left (n := ∞)).mdifferentiableAt (by simp)
  constructor
  · intro hv p a v
    have e₁ : (fun b : G ↦ op b • op a • p) = (fun b : G ↦ op b • p) ∘ (a * ·) := by
      funext b; simp [mul_smul]
    have e₂ : ((a * ·) ∘ (fun b : G ↦ a⁻¹ * b) : G → G) = id := by funext b; simp
    have hw : (mfderiv I I (a * ·) 1 (mfderiv I I (fun b : G ↦ a⁻¹ * b) a v) : E) = v := by
      rw [← mfderiv_comp_apply_of_eq a (hmul a 1) (hmul a⁻¹ a) (by simp) v, e₂, mfderiv_id]
      rfl
    have hc : (mfderiv I I' (fun b : G ↦ op b • op a • p) 1
        (mfderiv I I (fun b : G ↦ a⁻¹ * b) a v) : E') = mfderiv I I' (fun b : G ↦ op b • p) a
          (mfderiv I I (a * ·) 1 (mfderiv I I (fun b : G ↦ a⁻¹ * b) a v)) := by
      rw [e₁]
      exact mfderiv_comp_apply_of_eq 1 (horb p a) (hmul a 1) (by simp) _
    have key := hv (op a • p) (mfderiv I I (fun b : G ↦ a⁻¹ * b) a v)
    rw [hc, hw] at key
    exact key
  · intro h p ξ
    have key := h p 1 ξ
    have e : (fun b : G ↦ (1 : G)⁻¹ * b) = id := by funext b; simp
    rw [op_one, one_smul, e, mfderiv_id] at key
    exact key

/-- A `𝔤`-valued 1-form `Θ` on a smooth principal bundle lies in the affine space `𝒜_P` of
connections (module `Canon.Geometry.Manifold.ChernSimons.Connection`) iff it is smooth, satisfies
`R_g^*Θ = Ad_{g⁻¹} Θ`, and pulls back along every orbit map `i : a ↦ p·a` to the left
Maurer–Cartan form, `Θ_{p·a}(di_a v) = (dL_{a⁻¹})_a v` (the form `i^*Θ = θ` of the vertical law).
Catalogue: qt-con-affine-space-of-connections-on-a-principal-bundle. -/
theorem mem_connections_iff_orbit_pullback (hP : P.IsSmooth IM I I')
    (Θ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G) :
    Θ ∈ P.connections I I' hP ↔
      ContMDiff I'.tangent 𝓘(ℝ, E) ∞ (fun v : TangentBundle I' P.E ↦ @id E (Θ v.1 v.2)) ∧
      (∀ (g : G) (p : P.E) (v : TangentSpace I' p),
        Θ (op g • p) (mfderiv I' I' (fun q : P.E ↦ op g • q) p v) =
          LieGroup.adjoint I G g⁻¹ (Θ p v)) ∧
      ∀ (p : P.E) (a : G) (v : TangentSpace I a),
        Θ (op a • p) (mfderiv I I' (fun b : G ↦ op b • p) a v) =
          @id (GroupLieAlgebra I G) (mfderiv I I (fun b : G ↦ a⁻¹ * b) a v) := by
  show P.IsConnection I I' hP Θ ↔ _
  constructor
  · intro h
    exact ⟨h.contMDiff, h.equivariant,
      (vertical_iff_orbit_pullback hP.contMDiff_smul Θ).1 h.vertical⟩
  · rintro ⟨hs, he, ho⟩
    exact ⟨hs, he, (vertical_iff_orbit_pullback hP.contMDiff_smul Θ).2 ho⟩

/-- Given one connection `Θ₀` on the smooth principal bundle `P` (module
`Canon.Geometry.Manifold.ChernSimons.Connection`), the direction of the affine space `𝒜_P` of
connections is the space of smooth, `Ad`-equivariant (`R_g^*Φ = Ad_{g⁻¹} Φ`), horizontal
(`Φ_p(d(a ↦ p·a)_1 ξ) = 0`) `𝔤`-valued 1-forms `Φ` on the total space: Goldman's group of
translations, the `ad P`-valued 1-forms on the base once an adjoint bundle is given.
Catalogue: qt-con-affine-space-of-connections-on-a-principal-bundle. -/
theorem mem_direction_connections_iff (hP : P.IsSmooth IM I I')
    {Θ₀ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G}
    (h₀ : Θ₀ ∈ P.connections I I' hP)
    (Φ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G) :
    Φ ∈ (P.connections I I' hP).direction ↔
      ContMDiff I'.tangent 𝓘(ℝ, E) ∞ (fun v : TangentBundle I' P.E ↦ @id E (Φ v.1 v.2)) ∧
      (∀ (g : G) (p : P.E) (v : TangentSpace I' p),
        Φ (op g • p) (mfderiv I' I' (fun q : P.E ↦ op g • q) p v) =
          LieGroup.adjoint I G g⁻¹ (Φ p v)) ∧
      ∀ (p : P.E) (ξ : GroupLieAlgebra I G),
        Φ p (mfderiv I I' (fun a : G ↦ op a • p) 1 ξ) = 0 := by
  have h0 : P.IsConnection I I' hP Θ₀ := h₀
  rw [← AffineSubspace.vadd_mem_iff_mem_direction Φ h₀]
  show P.IsConnection I I' hP (Φ +ᵥ Θ₀) ↔ _
  constructor
  · intro h
    refine ⟨?_, fun g p v ↦ ?_, fun p ξ ↦ ?_⟩
    · convert h.contMDiff.sub h0.contMDiff using 1
      funext v
      exact (add_sub_cancel_right _ _).symm
    · have key : Φ (op g • p) (mfderiv I' I' (fun q : P.E ↦ op g • q) p v) +
          Θ₀ (op g • p) (mfderiv I' I' (fun q : P.E ↦ op g • q) p v) =
          LieGroup.adjoint I G g⁻¹ (Φ p v + Θ₀ p v) := h.equivariant g p v
      rw [map_add, h0.equivariant] at key
      exact add_right_cancel key
    · have key : Φ p (mfderiv I I' (fun a : G ↦ op a • p) 1 ξ) +
          Θ₀ p (mfderiv I I' (fun a : G ↦ op a • p) 1 ξ) = ξ := h.vertical p ξ
      rw [h0.vertical] at key
      exact add_eq_right.mp key
  · rintro ⟨hs, he, hv⟩
    refine ⟨?_, fun g p v ↦ ?_, fun p ξ ↦ ?_⟩
    · exact hs.add h0.contMDiff
    · show Φ (op g • p) (mfderiv I' I' (fun q : P.E ↦ op g • q) p v) +
          Θ₀ (op g • p) (mfderiv I' I' (fun q : P.E ↦ op g • q) p v) =
          LieGroup.adjoint I G g⁻¹ (Φ p v + Θ₀ p v)
      rw [map_add, he, h0.equivariant]
    · show Φ p (mfderiv I I' (fun a : G ↦ op a • p) 1 ξ) +
          Θ₀ p (mfderiv I I' (fun a : G ↦ op a • p) 1 ξ) = ξ
      rw [hv, h0.vertical, zero_add]

/-- Over a Hausdorff, σ-compact (hence paracompact) smooth base modelled on a finite-dimensional
space, local connections glue: if every point `b` of the base has an open neighbourhood `U` and a
`𝔤`-valued 1-form on the total space that is a connection over `π⁻¹(U)` (smooth there,
`R_g^*Θ = Ad_{g⁻¹} Θ` at the points of `π⁻¹(U)`, and `Θ_p(d(a ↦ p·a)_1 ξ) = ξ` there), then the
affine space `𝒜_P` of connections (module `Canon.Geometry.Manifold.ChernSimons.Connection`) is
nonempty: `Θ = ∑_b (ρ_b ∘ π) Θ_b` for a smooth partition of unity `ρ` on the base subordinate to
the cover. That a local connection exists over every trivializing open set (the pullback of the
Maurer–Cartan form along the trivialization) is a hypothesis here, not proved.
Catalogue: qt-con-affine-space-of-connections-on-a-principal-bundle. -/
theorem connections_nonempty_of_local [FiniteDimensional ℝ EM] [T2Space M] [SigmaCompactSpace M]
    (hP : P.IsSmooth IM I I')
    (hloc : ∀ b : M, ∃ U : Set M, IsOpen U ∧ b ∈ U ∧
      ∃ Θ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G,
        ContMDiffOn I'.tangent 𝓘(ℝ, E) ∞ (fun v : TangentBundle I' P.E ↦ @id E (Θ v.1 v.2))
          {v | P.proj v.1 ∈ U} ∧
        (∀ (g : G) (p : P.E), P.proj p ∈ U → ∀ v : TangentSpace I' p,
          Θ (op g • p) (mfderiv I' I' (fun q : P.E ↦ op g • q) p v) =
            LieGroup.adjoint I G g⁻¹ (Θ p v)) ∧
        ∀ p : P.E, P.proj p ∈ U → ∀ ξ : GroupLieAlgebra I G,
          Θ p (mfderiv I I' (fun a : G ↦ op a • p) 1 ξ) = ξ) :
    (P.connections I I' hP : Set (∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G)).Nonempty
    := by
  choose U hUo hbU Θ hs he hv using hloc
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate IM isClosed_univ U hUo
    (fun b _ ↦ mem_iUnion.2 ⟨b, hbU b⟩)
  have hfin : ∀ x : M, (Function.support fun b ↦ ρ b x).Finite :=
    fun x ↦ ρ.locallyFinite.point_finite x
  have hmem : ∀ (b : M) (x : M), ρ b x ≠ 0 → x ∈ U b := fun b x h ↦ hρ b (subset_tsupport _ h)
  let Θ' : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G :=
    fun p ↦ ∑ᶠ b, ρ b (P.proj p) • Θ b p
  have happ : ∀ (p : P.E) (v : TangentSpace I' p),
      Θ' p v = ∑ᶠ b, ρ b (P.proj p) • Θ b p v := by
    intro p v
    exact (AddMonoidHom.mk' (fun L : TangentSpace I' p →L[ℝ] GroupLieAlgebra I G ↦ L v)
      fun _ _ ↦ rfl).map_finsum ((hfin (P.proj p)).subset fun b hb h ↦ hb (by simp [h]))
  refine ⟨Θ', ?_⟩
  show P.IsConnection I I' hP Θ'
  have hsproj : ContMDiff I'.tangent IM ∞ fun v : TangentBundle I' P.E ↦ P.proj v.1 :=
    hP.contMDiff_proj.comp (Bundle.contMDiff_proj (TangentSpace I'))
  have hcont : Continuous fun v : TangentBundle I' P.E ↦ P.proj v.1 := hsproj.continuous
  refine ⟨?_, fun g p v ↦ ?_, fun p ξ ↦ ?_⟩
  · have heq : (fun v : TangentBundle I' P.E ↦ @id E (Θ' v.1 v.2)) =
        fun v ↦ ∑ᶠ b, ρ b (P.proj v.1) • @id E (Θ b v.1 v.2) :=
      funext fun v ↦ happ v.1 v.2
    rw [heq]
    refine contMDiff_finsum (fun b ↦ ?_) ?_
    · refine contMDiff_of_tsupport fun v hv ↦ ?_
      have hvU : P.proj v.1 ∈ U b :=
        hρ b (tsupport_comp_subset_preimage (ρ b) hcont (tsupport_smul_subset_left _ _ hv))
      exact ((ρ b).contMDiff.comp hsproj).contMDiffAt.smul
        ((hs b).contMDiffAt (((hUo b).preimage hcont).mem_nhds hvU))
    · exact (ρ.locallyFinite.preimage_continuous hcont).subset
        fun b ↦ Function.support_smul_subset_left _ _
  · have hpg : P.proj (op g • p) = P.proj p := P.proj_smul (op g) p
    rw [happ, happ, hpg, map_finsum (LieGroup.adjoint I G g⁻¹)
      (f := fun b ↦ ρ b (P.proj p) • Θ b p v)
      ((hfin (P.proj p)).subset (Function.support_smul_subset_left _ _))]
    refine finsum_congr fun b ↦ ?_
    by_cases h : ρ b (P.proj p) = 0
    · simp [h]
    · rw [he b g p (hmem b _ h) v, map_smul]
  · refine (happ p _).trans ?_
    calc _ = ∑ᶠ b, ρ b (P.proj p) • ξ := by
          refine finsum_congr fun b ↦ ?_
          by_cases h : ρ b (P.proj p) = 0
          · simp [h]
          · rw [hv b p (hmem b _ h) ξ]
      _ = (∑ᶠ b, ρ b (P.proj p)) • ξ := (finsum_smul' (hfin (P.proj p)) ξ).symm
      _ = ξ := by rw [ρ.sum_eq_one (mem_univ _), one_smul]

/-- Under the hypotheses of `connections_nonempty_of_local` (local connections over an open cover
of a Hausdorff, σ-compact base modelled on a finite-dimensional space), the affine space `𝒜_P` of
connections (module `Canon.Geometry.Manifold.ChernSimons.Connection`) is an affine space in
Goldman's sense: a torsor over its direction, the group of translations.
Catalogue: qt-con-affine-space-of-connections-on-a-principal-bundle. -/
theorem nonempty_addTorsor_connections_of_local [FiniteDimensional ℝ EM] [T2Space M]
    [SigmaCompactSpace M] (hP : P.IsSmooth IM I I')
    (hloc : ∀ b : M, ∃ U : Set M, IsOpen U ∧ b ∈ U ∧
      ∃ Θ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G,
        ContMDiffOn I'.tangent 𝓘(ℝ, E) ∞ (fun v : TangentBundle I' P.E ↦ @id E (Θ v.1 v.2))
          {v | P.proj v.1 ∈ U} ∧
        (∀ (g : G) (p : P.E), P.proj p ∈ U → ∀ v : TangentSpace I' p,
          Θ (op g • p) (mfderiv I' I' (fun q : P.E ↦ op g • q) p v) =
            LieGroup.adjoint I G g⁻¹ (Θ p v)) ∧
        ∀ p : P.E, P.proj p ∈ U → ∀ ξ : GroupLieAlgebra I G,
          Θ p (mfderiv I I' (fun a : G ↦ op a • p) 1 ξ) = ξ) :
    Nonempty (AddTorsor (P.connections I I' hP).direction (P.connections I I' hP)) := by
  have : Nonempty (P.connections I I' hP) :=
    (connections_nonempty_of_local hP hloc).to_subtype
  exact ⟨inferInstance⟩

end ChernSimonsConnectionAgreement
