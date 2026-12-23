/-
Proof that the Chern–Simons lines extend to bordered fields.
-/
import Canon.ChernSimons.Classical.LineExtension.Statements
import Canon.Lemmas.ChernSimons.Universal.Existence
import Canon.Lemmas.FurtherTheory.ChernSimons.ExtensionExists

/-!
# The extension of the Chern–Simons lines: proof

The lines of an extension with its structure maps (`ChernSimons.LineExtension`) are the values of a
functor to the Hermitian spaces, and its products are isometries from the tensor products.

## Main result

* `ChernSimons.chernSimons_lineExtension_proved`
-/

open CategoryTheory FurtherTheory.BorderedField FiniteGauge FurtherNotions.ClassicalLine Module
open scoped Manifold ContDiff TensorProduct ComplexConjugate

-- the binders and the arrows are those of the statement
set_option linter.unusedSectionVars false
attribute [local instance 10000] CategoryTheory.CategoryStruct.toQuiver

noncomputable section

namespace ChernSimons

/-- A bilinear map of Hermitian lines that is multiplicative on norms is an isometry from the
tensor product. -/
theorem exists_tensorIsometry {V₁ V₂ V : Type*} [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (h₁ : finrank ℂ V₁ = 1) (h₂ : finrank ℂ V₂ = 1) (h : finrank ℂ V = 1)
    (B : V₁ →ₗ[ℂ] V₂ →ₗ[ℂ] V) (hB : ∀ a b, ‖B a b‖ = ‖a‖ * ‖b‖) :
    ∃ e : V₁ ⊗[ℂ] V₂ ≃ₗᵢ[ℂ] V, ∀ a b, e (a ⊗ₜ b) = B a b := by
  have := finite_of_finrank_eq_succ h₁
  have := finite_of_finrank_eq_succ h₂
  have := finite_of_finrank_eq_succ h
  obtain ⟨a₀, -, ha₀⟩ := finrank_eq_one_iff'.1 h₁
  have hspan : ∀ t : V₁ ⊗[ℂ] V₂, ∃ b, t = a₀ ⊗ₜ b := fun t => by
    induction t with
    | zero => exact ⟨0, (TensorProduct.tmul_zero _ _).symm⟩
    | tmul a b =>
      obtain ⟨c, rfl⟩ := ha₀ a
      exact ⟨c • b, TensorProduct.smul_tmul _ _ _⟩
    | add s t hs ht =>
      obtain ⟨b, rfl⟩ := hs
      obtain ⟨b', rfl⟩ := ht
      exact ⟨b + b', (TensorProduct.tmul_add _ _ _).symm⟩
  let f : V₁ ⊗[ℂ] V₂ →ₗᵢ[ℂ] V := ⟨TensorProduct.lift B, fun t => by
    obtain ⟨b, rfl⟩ := hspan t
    rw [TensorProduct.lift.tmul, hB, TensorProduct.norm_tmul]⟩
  exact ⟨f.toLinearIsometryEquiv (by rw [finrank_tensorProduct, h₁, h₂, h]), fun a b =>
    TensorProduct.lift.tmul _ _⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [CompactSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}

section

variable {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} (D : UniversalData I G ξ lam)

omit [T2Space G] [SecondCountableTopology G] [CompactSpace G] in
/-- The norm of an element of the Hermitian line is the modulus of any of its values. -/
theorem norm_hermitianLine (S : SurfaceField I G) (σ : hermitianLine D S) (F y) :
    ‖σ‖ = ‖σ.1 F y‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  have h : inner ℂ σ σ = conj (σ.1 F y) * σ.1 F y := lineInner_eq D S σ σ F y
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), h, ← Complex.normSq_eq_conj_mul_self,
    ← Complex.normSq_eq_norm_sq]
  exact Complex.ofReal_re _

/-- The identification of an extension with the Hermitian line of a closed surface. -/
def closedIsometry (L : LineExtension D) (S : SurfaceField I G) :
    L.Line S.toBordered ≃ₗᵢ[ℂ] hermitianLine D S where
  toLinearEquiv := L.closed S
  norm_map' x := by
    obtain ⟨⟨F⟩, ⟨y⟩⟩ := exists_classifying_cycle D S
    exact (norm_hermitianLine D S _ F y).trans (L.norm_closed S x F y)

end

/-- The Chern–Simons lines extend to a functor from the bordered fields to the Hermitian lines.

Route: the published proof is for finite groups and integrates a cocycle over surfaces with
boundary, with the integration lines of its Proposition B.5; here the group is compact. Universal
data exist by `ChernSimons.Universal.nonempty_universalData`: the frames of `ℓ²` of a faithful
unitary representation pull back every connection
(`ChernSimons.Universal.connectionMaps_frameBundle_nonempty`), and two pull backs are homotopic
(`ChernSimons.Universal.exists_connectionFamily_frameBundle`). Phases of cylinders over relative
fundamental cycles take the place of the integration lines: modulo the integers the cochain of the
level and the integral of the Chern–Simons form differ by the coboundary of a homomorphism on
two-chains (`ChernSimons.UniversalData.exists_potential`), with which these phases compose, so that
the line of every bordered field has a generator (`ChernSimons.UniversalData.exists_generator`). The
maps of the lines and their laws are ratios of generators
(`ChernSimons.UniversalData.exists_lineExtension`), for gluing those of
`ChernSimons.UniversalData.exists_gluing_scalar`. A map of lines that agrees with the one of the
extension is the push-forward, as push-forwards exist
(`ChernSimons.UniversalData.exists_isPushforward`). -/
theorem chernSimons_lineExtension_proved (hξ : IsUniversalPrincipalBundle G ξ)
    (lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4) :
    Nonempty (UniversalData I G ξ lam) ∧ ∀ D : UniversalData I G ξ lam,
    ∃ (L : BorderedField I G ⥤ HermitianSpace.{0})
      (closed : ∀ S : SurfaceField I G, L.obj S.toBordered ≃ₗᵢ[ℂ] hermitianLine D S)
      (unit : ∀ (W : BorderedField I G) [IsEmpty W.carrier], L.obj W ≃ₗᵢ[ℂ] ℂ)
      (prod : ∀ {W₁ W₂ W : BorderedField I G}, DisjointUnion W₁ W₂ W →
        (L.obj W₁ ⊗[ℂ] L.obj W₂ ≃ₗᵢ[ℂ] L.obj W))
      (rev : ∀ W : BorderedField I G, L.obj W ≃ₛₗᵢ[starRingEnd ℂ] L.obj W.reverse)
      (glue : ∀ {W : BorderedField I G} (C : W.Cut), L.obj W ≃ₗᵢ[ℂ] L.obj C.cut),
      (∀ W, Module.finrank ℂ (L.obj W) = 1) ∧
      (∀ {S' S : SurfaceField I G} (h : S'.Iso S)
          (Ψ : hermitianLine D S' →ₗ[ℂ] hermitianLine D S),
        IsPushforwardOf D h Ψ ↔ ∀ x, Ψ (closed S' x) =
          closed S (L.map (X := S'.toBordered) (Y := S.toBordered) h.toBordered x)) ∧
      (∀ {W₁ W₂ W : BorderedField I G} (u : DisjointUnion W₁ W₂ W) (x : L.obj W₁) (y : L.obj W₂),
        (∀ {V₁ V₂ V : BorderedField I G} (v : DisjointUnion V₁ V₂ V) (g : W ⟶ V) (g₁ : W₁ ⟶ V₁)
            (g₂ : W₂ ⟶ V₂), g.map ∘ u.mapLeft = v.mapLeft ∘ g₁.map →
          g.map ∘ u.mapRight = v.mapRight ∘ g₂.map →
            L.map g (prod u (x ⊗ₜ y)) = prod v (L.map g₁ x ⊗ₜ L.map g₂ y)) ∧
        (∀ {W₃ W₂₃ V : BorderedField I G} (v : DisjointUnion W W₃ V) (u' : DisjointUnion W₂ W₃ W₂₃)
            (v' : DisjointUnion W₁ W₂₃ V), v'.mapLeft = v.mapLeft ∘ u.mapLeft →
          v'.mapRight ∘ u'.mapLeft = v.mapLeft ∘ u.mapRight →
          v'.mapRight ∘ u'.mapRight = v.mapRight → ∀ z,
            prod v (prod u (x ⊗ₜ y) ⊗ₜ z) = prod v' (x ⊗ₜ prod u' (y ⊗ₜ z))) ∧
        (∀ v : DisjointUnion W₂ W₁ W, v.mapLeft = u.mapRight → v.mapRight = u.mapLeft →
          prod u (x ⊗ₜ y) = prod v (y ⊗ₜ x)) ∧
        (∀ [IsEmpty W₂.carrier] (g : W₁ ⟶ W), g.map = u.mapLeft →
          prod u (x ⊗ₜ y) = unit W₂ y • L.map g x) ∧
        (∀ v : DisjointUnion W₁.reverse W₂.reverse W.reverse, v.mapLeft = u.mapLeft →
          v.mapRight = u.mapRight → rev W (prod u (x ⊗ₜ y)) = prod v (rev W₁ x ⊗ₜ rev W₂ y)) ∧
        ∀ (C₁ : W₁.Cut) (C₂ : W₂.Cut) (C : W.Cut) (v : DisjointUnion C₁.cut C₂.cut C.cut),
          C.glueMap ∘ v.mapLeft = u.mapLeft ∘ C₁.glueMap →
          C.glueMap ∘ v.mapRight = u.mapRight ∘ C₂.glueMap →
            glue C (prod u (x ⊗ₜ y)) = prod v (glue C₁ x ⊗ₜ glue C₂ y)) ∧
      ∀ {W V : BorderedField I G} (h : W ⟶ V),
        (L.map h).trans (rev V) =
          (rev W).trans (L.map (X := W.reverse) (Y := V.reverse) h.reverse) ∧
        ∀ C : W.Cut, (rev W).trans (glue C.reverse) = (glue C).trans (rev C.cut) ∧
          ∀ (B : V.Cut) (k : C.cut ⟶ B.cut), B.glueMap ∘ k.map = h.map ∘ C.glueMap →
            (L.map h).trans (glue B) = (glue C).trans (L.map k) := by
  refine ⟨Universal.nonempty_universalData I hξ lam, fun D => ?_⟩
  obtain ⟨M, hM⟩ := D.exists_lineExtension
  choose prod hprod using fun (W₁ W₂ W : BorderedField I G) (u : DisjointUnion W₁ W₂ W) =>
    exists_tensorIsometry (M.finrank_eq_one W₁) (M.finrank_eq_one W₂) (M.finrank_eq_one W)
      (M.product u) (M.norm_product u)
  refine ⟨{
      obj := fun W => ⟨M.Line W⟩
      map := fun h => M.map h
      map_id := fun W => LinearIsometryEquiv.ext (M.map_id _ rfl)
      map_comp := fun f g => LinearIsometryEquiv.ext (M.map_comp g f _ rfl) },
    closedIsometry D M, fun W _ => M.unit W, fun {W₁ W₂ W} u => prod W₁ W₂ W u,
    fun W => (M.reversal W).symm, fun C => M.gluing C, M.finrank_eq_one, ?_, ?_, ?_⟩
  · intro S' S h Ψ
    refine ⟨fun hΨ x => (M.closed_map h Ψ hΨ x).symm, fun hx => ?_⟩
    obtain ⟨Ξ, hΞ⟩ := D.exists_isPushforward (o := S.surface.orientation) h.mem_connectionMaps
      h.preserves h.proj_map
    have : Ψ = Ξ := LinearMap.ext fun s => by
      obtain ⟨x, rfl⟩ := (M.closed S').surjective s
      exact (hx x).trans (M.closed_map h Ξ hΞ x)
    exact this ▸ hΞ
  · intro W₁ W₂ W u x y
    refine ⟨fun v g g₁ g₂ e₁ e₂ => ?_, fun v u' v' e₁ e₂ e₃ z => ?_, fun v e₁ e₂ => ?_,
      fun g hg => ?_, fun v e₁ e₂ => ?_, fun C₁ C₂ C v e₁ e₂ => ?_⟩
    · show M.map g (prod _ _ _ u (x ⊗ₜ y)) = prod _ _ _ v (M.map g₁ x ⊗ₜ M.map g₂ y)
      rw [hprod, hprod, M.product_map v u g g₁ g₂ e₁ e₂]
    · show prod _ _ _ v (prod _ _ _ u (x ⊗ₜ y) ⊗ₜ z) = prod _ _ _ v' (x ⊗ₜ prod _ _ _ u' (y ⊗ₜ z))
      rw [hprod, hprod, hprod, hprod, M.product_assoc u v u' v' e₁ e₂ e₃]
    · exact (hprod _ _ _ u x y).trans
        ((M.product_comm u v e₁ e₂ x y).trans (hprod _ _ _ v y x).symm)
    · exact (hprod _ _ _ u x y).trans (M.product_unit u g hg x y)
    · refine (M.reversal W).injective ?_
      show M.reversal W ((M.reversal W).symm (prod _ _ _ u (x ⊗ₜ y))) = M.reversal W
        (prod _ _ _ v ((M.reversal W₁).symm x ⊗ₜ (M.reversal W₂).symm y))
      rw [LinearIsometryEquiv.apply_symm_apply, hprod, hprod, M.reversal_product u v e₁ e₂,
        LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
    · show M.gluing C (prod _ _ _ u (x ⊗ₜ y)) = prod _ _ _ v (M.gluing C₁ x ⊗ₜ M.gluing C₂ y)
      rw [hprod, hprod, M.gluing_product u C₁ C₂ C v e₁ e₂]
  · intro W V h
    refine ⟨LinearIsometryEquiv.ext fun x => ?_, fun C => ⟨LinearIsometryEquiv.ext fun x => ?_,
      fun B k hk => LinearIsometryEquiv.ext fun x => hM h C B k hk x⟩⟩
    · refine (M.reversal V).injective ?_
      show M.reversal V ((M.reversal V).symm (M.map h x)) =
        M.reversal V (M.map h.reverse ((M.reversal W).symm x))
      rw [M.reversal_map, LinearIsometryEquiv.apply_symm_apply,
        LinearIsometryEquiv.apply_symm_apply]
    · refine (M.reversal C.cut).injective ?_
      show M.reversal C.cut (M.gluing C.reverse ((M.reversal W).symm x)) =
        M.reversal C.cut ((M.reversal C.cut).symm (M.gluing C x))
      rw [← M.gluing_reversal, LinearIsometryEquiv.apply_symm_apply,
        LinearIsometryEquiv.apply_symm_apply]

end ChernSimons
