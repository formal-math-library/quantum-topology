/-
Proof of the naturality of Goldman's symplectic form.
-/
import Canon.Goldman.Ergodicity.Proofs.MappingClass
import Canon.Goldman.SymplecticForm.Proofs
import Canon.Lemmas.Checks.Proofs.NielsenOuterAction
import Canon.Lemmas.FurtherTheorems.GoldmanNaturality.Automorphism
import Canon.Lemmas.FurtherTheorems.GoldmanNaturality.ClassForm
import Canon.Lemmas.FurtherTheorems.GoldmanNaturality.LieGroupHom
import Canon.FurtherTheorems.GoldmanNaturality.Statements

/-!
# Naturality of Goldman's symplectic form: proof

The cup product of cocycles is a symplectic structure on the classes of representations of the group
of a closed oriented surface.  The outer automorphisms of the group multiply it by their sign on
second homology, and act on the smooth quotients by diffeomorphisms that do the same.

## Main results

* `FurtherTheorems.GoldmanNaturality.goldmanForm_natural_proved`: the theorem.
-/

open CategoryTheory Goldman groupCohomology
open CharacterVariety (HomConj outAction)
open Homeomorph (MappingClassGroup)
open Manifold (pullbackTwoForm)
open StatementNotions (IsPairingForm)
open scoped Manifold ContDiff

noncomputable section

universe u

namespace FurtherTheorems.GoldmanNaturality

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] (oS : Manifold.Orientation (𝓡 2) S) {g : ℕ} {x : S}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type u} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]

/-- **The form is symplectic.**  A smooth quotient of representations whose infinitesimal
centraliser is the centre of the Lie algebra carries a symplectic form that is the form of Atiyah,
Bott and Goldman. -/
private theorem exists_symplecticForm_isPairingForm [T2Space G] [SecondCountableTopology G]
    [LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G] (hS : Surface.IsOfType S g 0 0) (hg : 1 ≤ g)
    (B : LieGroup.OrthogonalStructure 𝓘(ℝ, E) G) {d : ℕ} {M : Type u} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    {U : Set (FundamentalGroup.Concat S x →* G)} {p : U → M}
    (hU : ∀ φ ∈ U, Representation.invariants ((LieGroup.adRepresentation 𝓘(ℝ, E) G).comp φ) =
      (LieAlgebra.center ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)).toSubmodule)
    (hp : IsSmoothQuotient 𝓘(ℝ, E) (𝓡 d) U p) :
    ∃ σ : SymplecticForm (𝓡 d) M, IsPairingForm 𝓘(ℝ, E) (𝓡 d) oS B.form p σ.toFun := by
  obtain ⟨-, -, -, h⟩ := symplecticForm_characterVariety_proved oS g hS hg x B.form B.isSymm
    B.nondegenerate B.adjoint_invariant
  obtain ⟨Θ, hΘ, σ, hσ⟩ := h d M U p (fun φ hφ X => SetLike.ext_iff.1 (hU φ hφ) X) hp
  refine ⟨σ, ⟨g, hS⟩, ⟨B, rfl⟩, hp, fun c hc φ a b ha hb hsa hsb => ?_⟩
  have key : ∀ a : ℝ → U, a 0 = φ → IsSmoothCurve 𝓘(ℝ, E) (fun t => (a t).1) →
      ∃ z : cocycles₁ (Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, E) G).comp φ.1)),
        (z : FundamentalGroup.Concat S x → GroupLieAlgebra 𝓘(ℝ, E) G) =
          velocity 𝓘(ℝ, E) (fun t => (a t).1) ∧
        @id (EuclideanSpace ℝ (Fin d)) (mfderiv 𝓘(ℝ, ℝ) (𝓡 d) (p ∘ a) 0 (1 : ℝ)) =
          Θ φ (H1π _ z) := by
    rintro a rfl hsa
    obtain ⟨z, hz, hd⟩ := hΘ.exists_cocycle a hsa.contMDiffAt
    exact ⟨z, funext hz, (DFunLike.congr_fun hd.mfderiv (1 : ℝ)).trans (one_smul ℝ _)⟩
  obtain ⟨u, hu, hda⟩ := key a ha hsa
  obtain ⟨v, hv, hdb⟩ := key b hb hsb
  rw [← hu, ← hv, ← hσ φ c hc u v]
  exact congrArg₂ (fun X Y : EuclideanSpace ℝ (Fin d) => σ.toFun (p φ) ![X, Y]) hda hdb

omit [FiniteDimensional ℝ E] in
/-- The vectors fixed by a representation composed with an automorphism are the same. -/
private theorem invariants_comp_inv {π : Type} [Group π] (φ : π →* G) (α : MulAut π) :
    Representation.invariants ((LieGroup.adRepresentation 𝓘(ℝ, E) G).comp
        (φ.comp (α⁻¹ : MulAut π).toMonoidHom)) =
      Representation.invariants ((LieGroup.adRepresentation 𝓘(ℝ, E) G).comp φ) :=
  le_antisymm (fun X h γ => by simpa using h (α γ)) fun _ h γ => h ((α⁻¹ : MulAut π) γ)

/-- An alternating form in two variables, as a continuous bilinear form. -/
private theorem exists_bilinear {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (α : V [⋀^Fin 2]→L[ℝ] ℝ) : ∃ Ω : V →L[ℝ] V →L[ℝ] ℝ, ∀ v w, Ω v w = α ![v, w] :=
  let e : (V →L[ℝ] ℝ) ≃ₗᵢ[ℝ] V [⋀^Fin 1]→L[ℝ] ℝ := ContinuousAlternatingMap.ofSubsingletonLIE 0
  ⟨(e.symm : (V [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] V →L[ℝ] ℝ) ∘L α.curryLeft, fun v w =>
    show α (Matrix.vecCons v fun _ => w) = _ from
      congrArg α (funext fun i => by fin_cases i <;> rfl)⟩

open Classical in
omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] in
/-- An automorphism acts on second homology by a sign, which is `1` exactly when its class fixes
second homology. -/
private theorem exists_sign [PathConnectedSpace S] (hS : Surface.IsOfType S g 0 0) (hg : 1 ≤ g)
    (α : MulAut (FundamentalGroup.Concat S x)) :
    ∃ s : ℤ, s * s = 1 ∧
      groupHomology.map (MulEquiv.toMonoidHom α) (groupHomology.trivialResHom _) 2 =
        s • 𝟙 (groupHomology (Rep.trivial ℤ (FundamentalGroup.Concat S x) ℤ) 2) ∧
      (s : ℝ) = if QuotientGroup.mk α ∈
        OuterMulAut.secondHomologyFixing (FundamentalGroup.Concat S x) then 1 else -1 := by
  have hfix := (OuterMulAut.mk_mem_secondHomologyFixing_iff_mem α).trans
    (MulAut.mem_secondHomologyFixing_iff α)
  split_ifs with h
  · exact ⟨1, one_mul 1, (hfix.1 h).trans (one_zsmul _).symm, Int.cast_one⟩
  · exact ⟨-1, by norm_num,
      (((Surface.range_orientationPreserving_toOuterMulAut_proved hg hS x).2.2.2.1 α).resolve_left
        fun h' => h (hfix.2 h')).trans (neg_one_zsmul _).symm, by simp⟩

open Classical in
/-- **The action of the outer automorphisms.**  The form is symplectic and unique, and each outer
class acts on the manifold by a diffeomorphism that pulls the form back to itself times the sign by
which the class acts on second homology. -/
private theorem exists_symplecticForm_outAction [PathConnectedSpace S] [T2Space G]
    [SecondCountableTopology G] [LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G]
    (hS : Surface.IsOfType S g 0 0) (hg : 1 ≤ g)
    (B : LieGroup.OrthogonalStructure 𝓘(ℝ, E) G) {d : ℕ} {M : Type u} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    {U : Set (FundamentalGroup.Concat S x →* G)} {p : U → M}
    (hU : ∀ φ ∈ U, Representation.invariants ((LieGroup.adRepresentation 𝓘(ℝ, E) G).comp φ) =
      (LieAlgebra.center ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)).toSubmodule)
    (hp : IsSmoothQuotient 𝓘(ℝ, E) (𝓡 d) U p)
    (hα : ∀ α : MulAut (FundamentalGroup.Concat S x), ∀ φ ∈ U,
      φ.comp (α⁻¹ : MulAut (FundamentalGroup.Concat S x)).toMonoidHom ∈ U) :
    let P := OuterMulAut.secondHomologyFixing (FundamentalGroup.Concat S x)
    ∃ (σ : SymplecticForm (𝓡 d) M)
      (Ω : (y : M) → TangentSpace (𝓡 d) y →L[ℝ] TangentSpace (𝓡 d) y →L[ℝ] ℝ),
      (∀ w, IsPairingForm 𝓘(ℝ, E) (𝓡 d) oS B.form p w ↔ w = σ.toFun) ∧
      (∀ y v w, Ω y v w = σ.toFun y ![v, w]) ∧
      ∀ a, ∃ F : M ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ M,
        (∀ φ φ' : U, F (p φ) = p φ' ↔ outAction a (HomConj.mk φ.1) = HomConj.mk φ'.1) ∧
        pullbackTwoForm (𝓡 d) (𝓡 d) F σ.toFun = (if a ∈ P then 1 else -1 : ℝ) • σ.toFun ∧
        (a ∈ P → FurtherTheory.IsSymplectomorphism Ω Ω F) ∧
        (0 < d → Nonempty M → FurtherTheory.IsSymplectomorphism Ω Ω F → a ∈ P) := by
  intro P
  obtain ⟨σ, hσ⟩ := exists_symplecticForm_isPairingForm oS hS hg B hU hp
  obtain ⟨e⟩ := nonempty_fundamentalGroup_mulOpposite_mulEquiv hS x
  choose Ω hΩ using fun y : M => exists_bilinear (V := EuclideanSpace ℝ (Fin d)) (σ.toFun y)
  refine ⟨σ, Ω, fun w => ⟨eq_of_isPairingForm hσ, fun h => h ▸ hσ⟩, hΩ, fun a => ?_⟩
  obtain ⟨α, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨F, hF⟩ := exists_diffeomorph_comp_inv hp e hα α
  obtain ⟨s, hs, hαs, hsP⟩ := exists_sign hS hg α
  have hpull : pullbackTwoForm (𝓡 d) (𝓡 d) F σ.toFun =
      (if QuotientGroup.mk α ∈ P then 1 else -1 : ℝ) • σ.toFun := by
    rw [← hsP]
    exact (pullbackTwoForm_comp_inv hσ (fun _ hc => hc.mem_cycles₂ hS) hs hαs (hα α) F.contMDiff
      hF).trans (Int.cast_smul_eq_zsmul ℝ s σ.toFun).symm
  have hval : ∀ (y : M) (v w : TangentSpace (𝓡 d) y),
      Ω (F y) (mfderiv (𝓡 d) (𝓡 d) F y v) (mfderiv (𝓡 d) (𝓡 d) F y w) =
        (if QuotientGroup.mk α ∈ P then 1 else -1 : ℝ) * Ω y v w := fun y v w =>
    (hΩ _ _ _).trans <| (congrArg (σ.toFun (F y)) (funext fun i => by fin_cases i <;> rfl)).trans <|
      (DFunLike.congr_fun (congrFun hpull y) ![v, w]).trans (congrArg _ (hΩ y v w).symm)
  refine ⟨F, fun φ φ' => ?_, hpull, fun h => ⟨⟨σ, fun y v w => (hΩ y v w).symm⟩, ⟨F, rfl⟩,
    fun y v w => (hval y v w).trans (by rw [if_pos h]; exact one_mul _)⟩, fun hd ⟨y⟩ h => ?_⟩
  · rw [hF, hp.eq_iff]
    exact ⟨fun ⟨k, hk⟩ => Quotient.sound ⟨k, hk.symm⟩, fun h =>
      let ⟨k, hk⟩ := Quotient.exact h
      ⟨k, hk.symm⟩⟩
  · by_contra h'
    have := Fin.pos_iff_nonempty.1 hd
    obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin d))
    refine hv (σ.nondegenerate y v fun w => ?_)
    have h2 := (hval y v w).symm.trans (h.apply_mfderiv y v w)
    rw [if_neg h', neg_one_mul] at h2
    exact (hΩ y v w).symm.trans (self_eq_neg.1 h2.symm)

omit [FiniteDimensional ℝ E] in
/-- **Functoriality in the Lie group.**  Composition with a homomorphism along which one invariant
form restricts to the other descends to a smooth map that pulls one form back to the other. -/
private theorem exists_contMDiff_pullbackTwoForm_eq {E' : Type} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {G' : Type u} [TopologicalSpace G']
    [ChartedSpace E' G'] [Group G'] [LieGroup 𝓘(ℝ, E') ∞ G']
    {B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)}
    {B' : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E') G')} {f : G →* G'}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (hB : ∀ X Y, B' (lieDifferential 𝓘(ℝ, E) 𝓘(ℝ, E') f X)
      (lieDifferential 𝓘(ℝ, E) 𝓘(ℝ, E') f Y) = B X Y)
    {d d' : ℕ} {M M' : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    [TopologicalSpace M'] [T2Space M'] [ChartedSpace (EuclideanSpace ℝ (Fin d')) M']
    [IsManifold (𝓡 d') ∞ M'] {U : Set (FundamentalGroup.Concat S x →* G)}
    {U' : Set (FundamentalGroup.Concat S x →* G')} {p : U → M} {p' : U' → M'}
    {w : (y : M) → TangentSpace (𝓡 d) y [⋀^Fin 2]→L[ℝ] ℝ}
    {w' : (y : M') → TangentSpace (𝓡 d') y [⋀^Fin 2]→L[ℝ] ℝ}
    (hw : IsPairingForm 𝓘(ℝ, E) (𝓡 d) oS B p w) (hw' : IsPairingForm 𝓘(ℝ, E') (𝓡 d') oS B' p' w')
    (hU : ∀ φ ∈ U, f.comp φ ∈ U') :
    ∃ F : M → M', ContMDiff (𝓡 d) (𝓡 d') ∞ F ∧
      (∀ (φ : U) (φ' : U'), φ'.1 = f.comp φ.1 → F (p φ) = p' φ') ∧
      pullbackTwoForm (𝓡 d) (𝓡 d') F w' = w := by
  obtain ⟨g, hS⟩ := hw.isClosedSurface
  obtain ⟨e⟩ := nonempty_fundamentalGroup_mulOpposite_mulEquiv hS x
  obtain ⟨F, hF, hFp⟩ := exists_contMDiff_quotientMap hw.isSmoothQuotient hw'.isSmoothQuotient e
    (fun φ => ⟨_, hU φ.1 φ.2⟩) (fun φ ψ hφ => by
      obtain ⟨k, hk⟩ := (hw.isSmoothQuotient.eq_iff φ ψ).1 hφ
      refine (hw'.isSmoothQuotient.eq_iff _ _).2 ⟨f k, ?_⟩
      ext γ
      simpa using congrArg f (DFunLike.congr_fun hk γ))
    (fun _ _ hρ γ => (hf _).comp _ (hρ γ))
  refine ⟨F, hF, fun φ φ' h => (hFp φ).trans (congrArg p' (Subtype.ext h.symm)),
    (pullbackTwoForm_eq_zsmul hw hw' hF hFp 1
      (fun _ ⟨t, ht, h⟩ => ⟨t, ht, fun γ => hf.comp_contMDiffOn (h γ)⟩)
      fun c _ a b _ ha hb => ?_).trans (one_zsmul _)⟩
  rw [one_zsmul, ← cupPairing_hom hf hB]
  exact congrArg₂ (cupPairing _ B' _ c) (funext fun γ => velocity_hom hf (ha.contMDiffAt γ))
    (funext fun γ => velocity_hom hf (hb.contMDiffAt γ))

open Classical in
/-- **Naturality of Goldman's symplectic form.**

Route: the cup product is symplectic on all classes by
`FurtherTheorems.GoldmanNaturality.isSymplecticStructure_of_isFundamentalGroupCycle`, and on a smooth
quotient by `Goldman.symplecticForm_characterVariety_proved`.  Nielsen's theorem is
`Surface.toOuterMulAut_bijective_proved`, with
`Surface.range_orientationPreserving_toOuterMulAut_proved` for second homology and the sign.  The
naturality of the cup product is `FurtherTheorems.GoldmanNaturality.cupPairing_comp_inv` for
automorphisms and `FurtherTheorems.GoldmanNaturality.cupPairing_hom` for homomorphisms of Lie groups.
Departures: the cup product is taken on cycles of the bar complex, which an automorphism multiplies
by its sign up to a boundary (`FurtherTheorems.GoldmanNaturality.mapDomain_sub_zsmul_mem_boundaries₂`);
that it is closed, which the source takes from gauge theory, follows from the Maurer-Cartan equation
(`FurtherTheorems.GoldmanNaturality.exists_closed_twoForm`); that the induced maps of manifolds are
smooth, which the source leaves to the reader, is
`FurtherTheorems.GoldmanNaturality.exists_contMDiff_quotientMap`. -/
theorem goldmanForm_natural_proved
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] [PathConnectedSpace S] (oS : Manifold.Orientation (𝓡 2) S) (g : ℕ)
    (hS : Surface.IsOfType S g 0 0) (hg : 1 ≤ g) (x : S)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {G : Type u} [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [ChartedSpace E G]
    [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G]
    (B : LieGroup.OrthogonalStructure 𝓘(ℝ, E) G) :
    let π := FundamentalGroup.Concat S x
    let act : MulAut π → (π →* G) → π →* G := fun α φ => φ.comp (α⁻¹ : MulAut π).toMonoidHom
    let W : Set (π →* G) :=
      {φ | Representation.invariants ((LieGroup.adRepresentation 𝓘(ℝ, E) G).comp φ) =
        (LieAlgebra.center ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)).toSubmodule}
    let cl : (π →* G) → HomConj π G := HomConj.mk
    let P : Subgroup (OuterMulAut π) := OuterMulAut.secondHomologyFixing π
    let s : OuterMulAut π → ℝ := fun a => if a ∈ P then 1 else -1
    let cup := cupPairing 𝓘(ℝ, E) (π := π) B.form
    (∀ (α : MulAut π) (h : G) (φ : π →* G),
      act α ((MulAut.conj h).toMonoidHom.comp φ) = (MulAut.conj h).toMonoidHom.comp (act α φ)) ∧
    (∀ (a : π) (φ : π →* G), cl (act (MulAut.conj a) φ) = cl φ) ∧
    (∀ (α : MulAut π) (φ : π →* G),
      outAction (QuotientGroup.mk α) (cl φ) = cl (act α φ)) ∧
    (∀ y : HomConj π G, outAction 1 y = y) ∧
    (∀ (a b : OuterMulAut π) (y : HomConj π G),
      outAction (a * b) y = outAction a (outAction b y)) ∧
    (∀ α : MulAut π, ∀ φ ∈ W, act α φ ∈ W) ∧
    Nonempty (groupHomology (Rep.trivial ℤ π ℤ) 2 ≅ ModuleCat.of ℤ ℤ) ∧
    Function.Bijective (MappingClassGroup.toOuterMulAut x) ∧
    Function.Injective (Surface.HomeoMod.outerAction oS x) ∧
    (Surface.HomeoMod.outerAction oS x).range = P ∧
    (∃ c : π × π →₀ ℤ, IsFundamentalGroupCycle oS x c) ∧
    (∀ c : π × π →₀ ℤ, IsFundamentalGroupCycle oS x c →
      IsSymplecticStructure 𝓘(ℝ, E) (fun φ => cup φ c) ∧
      ∀ (α : MulAut π) (φ : π →* G)
        (u v : cocycles₁ (Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, E) G).comp φ))),
        cup (act α φ) c (u ∘ (α⁻¹ : MulAut π)) (v ∘ (α⁻¹ : MulAut π)) =
          s (QuotientGroup.mk α) * cup φ c u v) ∧
    (∀ (d : ℕ) (M : Type u) [TopologicalSpace M] [T2Space M]
      [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
      (U : Set (π →* G)) (p : U → M), U ⊆ W → IsSmoothQuotient 𝓘(ℝ, E) (𝓡 d) U p →
      (∀ α : MulAut π, ∀ φ ∈ U, act α φ ∈ U) →
      ∃ (σ : SymplecticForm (𝓡 d) M)
        (Ω : (y : M) → TangentSpace (𝓡 d) y →L[ℝ] TangentSpace (𝓡 d) y →L[ℝ] ℝ),
        (∀ w, IsPairingForm 𝓘(ℝ, E) (𝓡 d) oS B.form p w ↔ w = σ.toFun) ∧
        (∀ y v w, Ω y v w = σ.toFun y ![v, w]) ∧
        ∀ a : OuterMulAut π, ∃ F : M ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ M,
          (∀ φ φ' : U, F (p φ) = p φ' ↔ outAction a (cl φ.1) = cl φ'.1) ∧
          pullbackTwoForm (𝓡 d) (𝓡 d) F σ.toFun = s a • σ.toFun ∧
          (a ∈ P → FurtherTheory.IsSymplectomorphism Ω Ω F) ∧
          (0 < d → Nonempty M → FurtherTheory.IsSymplectomorphism Ω Ω F → a ∈ P)) ∧
    ∀ {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
      {G' : Type u} [TopologicalSpace G']
      [ChartedSpace E' G'] [Group G'] [LieGroup 𝓘(ℝ, E') ∞ G']
      (B' : LieGroup.OrthogonalStructure 𝓘(ℝ, E') G') (f : G →* G'),
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f →
      B'.form.comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f 1).toLinearMap
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f 1).toLinearMap = B.form →
      (∀ (a : OuterMulAut π) (φ φ' : π →* G), outAction a (cl φ) = cl φ' →
        outAction a (HomConj.mk (f.comp φ)) = HomConj.mk (f.comp φ')) ∧
      (∀ (φ : π →* G) (c : π × π →₀ ℤ) (u v : π → GroupLieAlgebra 𝓘(ℝ, E) G),
        cupPairing 𝓘(ℝ, E') B'.form (f.comp φ) c (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f 1 ∘ u)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f 1 ∘ v) = cup φ c u v) ∧
      ∀ (d d' : ℕ) (M M' : Type u) [TopologicalSpace M] [T2Space M]
        [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
        [TopologicalSpace M'] [T2Space M'] [ChartedSpace (EuclideanSpace ℝ (Fin d')) M']
        [IsManifold (𝓡 d') ∞ M'] (U : Set (π →* G)) (U' : Set (π →* G')) (p : U → M)
        (p' : U' → M') (w : (y : M) → TangentSpace (𝓡 d) y [⋀^Fin 2]→L[ℝ] ℝ)
        (w' : (y : M') → TangentSpace (𝓡 d') y [⋀^Fin 2]→L[ℝ] ℝ),
        IsPairingForm 𝓘(ℝ, E) (𝓡 d) oS B.form p w →
        IsPairingForm 𝓘(ℝ, E') (𝓡 d') oS B'.form p' w' →
        (∀ φ ∈ U, f.comp φ ∈ U') →
        ∃ F : M → M', ContMDiff (𝓡 d) (𝓡 d') ∞ F ∧
          (∀ (φ : U) (φ' : U'), φ'.1 = f.comp φ.1 → F (p φ) = p' φ') ∧
          pullbackTwoForm (𝓡 d) (𝓡 d') F w' = w := by
  intro π act W cl P s cup
  refine ⟨fun _ _ _ => rfl, fun a φ => ?_, outAction_mk, fun y => ?_, fun a b y => ?_,
    fun α φ hφ => (invariants_comp_inv φ α).trans hφ,
    (Surface.range_orientationPreserving_toOuterMulAut_proved hg hS x).2.2.1,
    (Surface.toOuterMulAut_bijective_proved hg hS x).2,
    Checks.NielsenOuterAction.outerAction_injective oS hg hS x,
    Checks.NielsenOuterAction.range_outerAction oS hg hS x,
    exists_isFundamentalGroupCycle oS hS,
    fun c hc => ⟨isSymplecticStructure_of_isFundamentalGroupCycle hS hg B hc, fun α φ u v => ?_⟩,
    fun _ _ _ _ _ _ _ _ hU hp hα => exists_symplecticForm_outAction oS hS hg B hU hp hα,
    fun B' f hf hB => ?_⟩
  · exact (congrArg (fun α => HomConj.mk (φ.comp (MulEquiv.toMonoidHom α)))
      (map_inv MulAut.conj a).symm).trans (HomConj.comap_conj a⁻¹ (HomConj.mk φ))
  · exact Quotient.inductionOn y fun _ => rfl
  · obtain ⟨α, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨β, rfl⟩ := QuotientGroup.mk_surjective b
    exact Quotient.inductionOn y fun _ => rfl
  · obtain ⟨t, ht, hαt, htP⟩ := exists_sign hS hg α
    have h := cupPairing_comp_inv 𝓘(ℝ, E) B.adjoint_invariant α t
      (mapDomain_sub_zsmul_mem_boundaries₂ α t hαt (hc.mem_cycles₂ hS))
      ((mem_cocycles₁_iff u).1 u.2) ((mem_cocycles₁_iff v).1 v.2)
    rw [show s (QuotientGroup.mk α) = t from htP.symm, show cup φ c u v = _ from h.symm,
      zsmul_eq_mul, ← mul_assoc, ← Int.cast_mul, ht, Int.cast_one, one_mul]
    rfl
  · have hB' := fun X Y => LinearMap.congr_fun₂ hB X Y
    refine ⟨fun a φ φ' h => ?_, cupPairing_hom hf hB',
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw hw' hU =>
        exists_contMDiff_pullbackTwoForm_eq oS hf hB' hw hw' hU⟩
    obtain ⟨α, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨k, hk⟩ := Quotient.exact h
    refine Quotient.sound ⟨f k, ?_⟩
    ext γ
    simpa using congrArg f (DFunLike.congr_fun hk γ)

end FurtherTheorems.GoldmanNaturality
