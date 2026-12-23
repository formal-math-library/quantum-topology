/-
Affine torsors and their maps descend to small subalgebras of the base.
-/
import Canon.Lemmas.AffineGroup.Torsor.HomInjective
import Canon.Lemmas.ClassicalLanglands.BunG.Isom.Chart
import Canon.Lemmas.ClassicalLanglands.BunG.Reduction.Frame

/-!
# Descent of affine torsors along injective maps of bases

Let `G = Spec H` be linearly reductive.  A torsor over `Spec B` is a base change of the universal
frames over their quotient, which is of finite type, so it comes from every subalgebra of `B` that
contains finitely many given elements.  A map into it from a torsor over an algebra comes from
such subalgebras as well, as a torsor is spanned over its base by a torsor it is the base change
of.

## Main results

* `HopfAlgebra.AffineTorsor.exists_hom_frameTorsor`: every torsor is a base change of frames.
* `HopfAlgebra.AffineTorsor.exists_finset_hom`: a torsor descends.
* `HopfAlgebra.AffineTorsor.Hom.exists_finset_factor`: a map into a torsor descends.
-/

noncomputable section

open TensorProduct RightComodule RightComodule.IsAlgebraCoaction

universe u

namespace HopfAlgebra.AffineTorsor

variable {k H B B' D : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B]
  [Algebra k B] [CommRing B'] [Algebra k B'] [CommRing D] [Algebra k D]
  {n : ℕ} {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c)
  {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)
  (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤)

/-- Every torsor receives a map from the universal frames of some size. -/
theorem exists_hom_frameTorsor (P : AffineTorsor k H B) :
    ∃ (N : ℕ) (φ : (FrameRing.isAlgebraCoaction (N := N) hc).invariantSubalgebra →ₐ[k] B),
      Nonempty (Hom φ (FrameRing.torsor hc hμ htop) P) := by
  obtain ⟨N, θ, hθ⟩ := P.isTorsor.exists_frame hμ hc
  exact ⟨N, P.isTorsor.framePoint θ hθ,
    ⟨⟨θ, hθ, fun q ↦ (P.isTorsor.algebraMap_framePoint θ hθ q).symm⟩⟩⟩

include hc hμ htop in
/-- A torsor comes from every algebra mapping injectively onto a subalgebra of the base that
contains finitely many given elements. -/
theorem exists_finset_hom (P : AffineTorsor k H B) :
    ∃ s : Finset B, ∀ (B' : Type u) [CommRing B'] [Algebra k B'] (ψ : B' →ₐ[k] B),
      Function.Injective ψ → (s : Set B) ⊆ Set.range ψ →
        ∃ P' : AffineTorsor k H B', Nonempty (Hom ψ P' P) := by
  classical
  obtain ⟨N, φ, ⟨g⟩⟩ := exists_hom_frameTorsor hc hμ htop P
  obtain ⟨G, hG⟩ := ((Subalgebra.fg_iff_finiteType _).1 (fg_invariantSubalgebra
    (FrameRing.isAlgebraCoaction (N := N) hc) hμ)).out
  refine ⟨G.image φ, fun B' _ _ ψ hψ hs ↦ ?_⟩
  have hr : ∀ q, φ q ∈ ψ.range := fun q ↦ by
    have hq : q ∈ Algebra.adjoin k (G : Set _) := hG ▸ Algebra.mem_top
    have := Algebra.adjoin_le (S := ψ.range.comap φ) (fun x hx ↦ hs ?_) hq
    · exact this
    · exact Finset.mem_coe.2 (Finset.mem_image_of_mem φ hx)
  let φ' := (AlgEquiv.ofInjective ψ hψ).symm.toAlgHom.comp (φ.codRestrict ψ.range hr)
  have hφ' : ∀ q, φ q = ψ (φ' q) := fun q ↦
    (congrArg Subtype.val ((AlgEquiv.ofInjective ψ hψ).apply_symm_apply ⟨φ q, hr q⟩)).symm
  obtain ⟨e, -, -⟩ := ((FrameRing.torsor hc hμ htop).baseChangeHom φ').existsUnique_extend hφ' g
  exact ⟨_, ⟨e⟩⟩

namespace Hom

variable {ψ : B' →ₐ[k] B} {P' : AffineTorsor k H B'} {P : AffineTorsor k H B}

/-- Each function on the target of a map is obtained from those on the source with coefficients
in every subalgebra of the base that contains finitely many given elements. -/
theorem exists_finset_mem_range (j : Hom ψ P' P) (x : P.A) :
    ∃ s : Finset B, ∀ (B'' : Type u) [CommRing B''] [Algebra k B''] (ψ'' : B'' →ₐ[k] B)
      (P'' : AffineTorsor k H B'') (j'' : Hom ψ'' P'' P),
        Set.range j.toAlgHom ⊆ Set.range j''.toAlgHom → (s : Set B) ⊆ Set.range ψ'' →
          x ∈ Set.range j''.toAlgHom := by
  classical
  have hx : x ∈ Submodule.span B (Set.range j.toAlgHom) := j.span_range ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx => exact ⟨∅, fun _ _ _ _ _ _ hj _ ↦ hj hx⟩
  | zero => exact ⟨∅, fun _ _ _ _ _ j'' _ _ ↦ ⟨0, map_zero j''.toAlgHom⟩⟩
  | add x y _ _ hx hy =>
    obtain ⟨s, hs⟩ := hx
    obtain ⟨t, ht⟩ := hy
    refine ⟨s ∪ t, fun B'' _ _ ψ'' P'' j'' hj hst ↦ ?_⟩
    rw [Finset.coe_union, Set.union_subset_iff] at hst
    obtain ⟨a, ha⟩ := hs B'' ψ'' P'' j'' hj hst.1
    obtain ⟨b, hb⟩ := ht B'' ψ'' P'' j'' hj hst.2
    exact ⟨a + b, by rw [map_add, ha, hb]⟩
  | smul b x _ hx =>
    obtain ⟨s, hs⟩ := hx
    refine ⟨insert b s, fun B'' _ _ ψ'' P'' j'' hj hst ↦ ?_⟩
    rw [Finset.coe_insert, Set.insert_subset_iff] at hst
    obtain ⟨b', hb'⟩ := hst.1
    obtain ⟨a, ha⟩ := hs B'' ψ'' P'' j'' hj hst.2
    exact ⟨algebraMap B'' P''.A b' * a, by
      rw [map_mul, j''.map_algebraMap, hb', ha, Algebra.smul_def]⟩

/-- A map into a torsor over `Spec B` factors through the torsors mapping injectively to it that
see the functions of a given one and finitely many given elements of `B`. -/
theorem exists_finset_factor [Algebra.FinitePresentation k H] (j : Hom ψ P' P)
    {χ : D →ₐ[k] B} {Q : AffineTorsor k H D} (g : Hom χ Q P) :
    ∃ s : Finset B, ∀ (B'' : Type u) [CommRing B''] [Algebra k B''] (ψ'' : B'' →ₐ[k] B)
      (P'' : AffineTorsor k H B'') (j'' : Hom ψ'' P'' P),
        Function.Injective ψ'' → Set.range j.toAlgHom ⊆ Set.range j''.toAlgHom →
          (s : Set B) ⊆ Set.range ψ'' → ∀ χ'' : D →ₐ[k] B'', (∀ d, χ d = ψ'' (χ'' d)) →
            ∃ g'' : Hom χ'' Q P'', j''.toAlgHom.comp g''.toAlgHom = g.toAlgHom := by
  classical
  have : Algebra.FinitePresentation D Q.A := Q.isTorsor.finitePresentation
  obtain ⟨G, hG⟩ := (inferInstance : Algebra.FiniteType D Q.A).out
  choose s hs using fun q ↦ j.exists_finset_mem_range (g.toAlgHom q)
  refine ⟨G.biUnion s, fun B'' _ _ ψ'' P'' j'' hψ'' hj hst χ'' hχ ↦ ?_⟩
  rw [Finset.coe_biUnion, Set.iUnion₂_subset_iff] at hst
  have hr : ∀ q, g.toAlgHom q ∈ j''.toAlgHom.range := fun q ↦ by
    have hq : q ∈ Algebra.adjoin D (G : Set Q.A) := hG ▸ Algebra.mem_top
    induction hq using Algebra.adjoin_induction with
    | mem q hq => exact hs q B'' ψ'' P'' j'' hj (hst q hq)
    | algebraMap d =>
      exact ⟨algebraMap B'' P''.A (χ'' d), (j''.map_algebraMap _).trans
        ((congrArg _ (hχ d).symm).trans (g.map_algebraMap d).symm)⟩
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb
  have hinj := j''.injective hψ''
  let f := (AlgEquiv.ofInjective j''.toAlgHom hinj).symm.toAlgHom.comp
    (g.toAlgHom.codRestrict j''.toAlgHom.range hr)
  have hf : ∀ q, j''.toAlgHom (f q) = g.toAlgHom q := fun q ↦ congrArg Subtype.val
    ((AlgEquiv.ofInjective j''.toAlgHom hinj).apply_symm_apply ⟨g.toAlgHom q, hr q⟩)
  exact ⟨j''.ofComp hinj hχ g f hf, AlgHom.ext hf⟩

end Hom

end HopfAlgebra.AffineTorsor

end
