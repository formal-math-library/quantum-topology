import Canon.Lemmas.ClassicalLanglands.Coherent.Cohomology.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# Cohomology of pushforwards along affine morphisms

If a module is acyclic on every affine open, then its pushforward along an affine morphism is
acyclic on every open whose preimage it is acyclic on. In particular, on a separated scheme the
extensions of a quasi-coherent module from affine opens are acyclic.
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}}

/-- A map of modules that lifts sections locally is an epimorphism. -/
theorem epi_of_locally_surjective {M N : X.Modules} (φ : M ⟶ N)
    (h : ∀ (U : X.Opens) (s : Γ(N, U)), ∀ x ∈ U, ∃ (V : X.Opens) (hV : V ≤ U),
      x ∈ V ∧ ∃ t : Γ(M, V), φ.app V t = N.res hV s) : Epi φ := by
  refine Preadditive.epi_of_cancel_zero _ fun {P} ψ hψ ↦ ?_
  refine hom_ext _ _ fun U ↦ ?_
  ext s
  choose V hV hxV t ht using fun x : U ↦ h U s x.1 x.2
  let F : TopCat.Sheaf Ab X := ⟨_, P.isSheaf⟩
  refine F.eq_of_locally_eq' V U (fun x ↦ homOfLE (hV x))
    (fun x hx ↦ Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩) _ _ fun x ↦ ?_
  change P.res (hV x) (ψ.app U s) = P.res (hV x) ((0 : N ⟶ P).app U s)
  rw [res_app, res_app, ← ht]
  exact congr(($hψ).app (V x) (t x))

/-- A map of modules whose sections are surjective on affine opens is an epimorphism. -/
theorem epi_of_app_surjective {M N : X.Modules} (φ : M ⟶ N)
    (h : ∀ U : X.Opens, IsAffineOpen U → Function.Surjective (φ.app U)) : Epi φ :=
  epi_of_locally_surjective φ fun U s x hx ↦ by
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hx U.isOpen
    exact ⟨V, hVU, hxV, h V hV _⟩

/-- The pushforward of a flasque module is flasque. -/
theorem IsFlasque.pushforward {M : X.Modules} (hM : M.IsFlasque) (g : X ⟶ Y) :
    ((pushforward g).obj M).IsFlasque :=
  fun _ _ h ↦ hM (g.preimage_mono h)

/-- The pushforward along an affine morphism of a short exact sequence whose first term has no
`H¹` on affine opens is short exact. -/
theorem shortExact_map_pushforward {g : X ⟶ Y} [IsAffineHom g] {S : ShortComplex X.Modules}
    (hS : S.ShortExact)
    (h : ∀ U : X.Opens, IsAffineOpen U → ∀ α : openCohomology U S.X₁ 1, α = 0) :
    (S.map (Modules.pushforward g)).ShortExact := by
  have : PreservesFiniteLimits (Modules.pushforward g) :=
    PreservesLimitsOfSize.preservesFiniteLimits.{u, u} _
  have := hS.mono_f
  exact
    { exact := hS.exact.map_of_mono_of_preservesKernel _ inferInstance inferInstance
      mono_f := inferInstanceAs (Mono ((Modules.pushforward g).map S.f))
      epi_g := epi_of_app_surjective _ fun U hU ↦
        app_surjective_of_openCohomology_eq_zero hS (h _ (hU.preimage g)) }

/-- Acyclicity of pushforwards along affine morphisms. -/
theorem isAcyclicOn_pushforward (g : X ⟶ Y) [IsAffineHom g] {M : X.Modules} {W : Y.Opens}
    (hM : ∀ U : X.Opens, IsAffineOpen U → M.IsAcyclicOn U) (hW : M.IsAcyclicOn (g ⁻¹ᵁ W)) :
    ((pushforward g).obj M).IsAcyclicOn W := by
  intro n
  induction n generalizing M with
  | zero =>
    intro α
    refine eq_zero_of_app_surjective (shortExact_map_pushforward (g := g)
      (injectiveEmbedding_shortExact M) fun U hU ↦ hM U hU 0) ?_ α ?_
    · exact app_surjective_of_openCohomology_eq_zero (injectiveEmbedding_shortExact M) (hW 0)
    · exact ((isFlasque_of_injective (Injective.under M)).pushforward g).isAcyclicOn W 0 _
  | succ n ih =>
    intro α
    have hS := injectiveEmbedding_shortExact M
    have hQ : ∀ U : X.Opens, IsAffineOpen U → (injectiveEmbedding M).X₃.IsAcyclicOn U :=
      fun U hU ↦ isAcyclicOn_of_shortExact hS (hM U hU) (isAcyclicOn_of_injective _ U)
    have hQW : (injectiveEmbedding M).X₃.IsAcyclicOn (g ⁻¹ᵁ W) :=
      isAcyclicOn_of_shortExact hS hW (isAcyclicOn_of_injective _ _)
    have hS' := shortExact_map_pushforward (g := g) hS fun U hU ↦ hM U hU 0
    obtain ⟨β, rfl⟩ := Abelian.Ext.covariant_sequence_exact₁ _ hS' α
      (((isFlasque_of_injective (Injective.under M)).pushforward g).isAcyclicOn W (n + 1) _) rfl
    exact (congrArg (fun γ ↦ γ.comp hS'.extClass rfl) (ih hQ hQW β)).trans
      (Abelian.Ext.zero_comp _ _ _ _ _)

/-- The pushforward of a quasi-coherent module along an affine morphism is acyclic on every open
with affine preimage. -/
theorem isAcyclicOn_pushforward_of_isAffineOpen (g : X ⟶ Y) [IsAffineHom g] (M : X.Modules)
    [M.IsQuasicoherent] {W : Y.Opens} (hW : IsAffineOpen (g ⁻¹ᵁ W)) :
    ((pushforward g).obj M).IsAcyclicOn W :=
  isAcyclicOn_pushforward g (fun _ hU ↦ isAcyclicOn_of_isAffineOpen hU)
    (isAcyclicOn_of_isAffineOpen hW)

end AlgebraicGeometry.Scheme.Modules
