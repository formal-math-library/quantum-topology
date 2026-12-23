/-
The Young objects of `H^{N,K}` over every field of characteristic zero with a primitive root.
-/
import Canon.Homfly.SUNSkein.Proofs
import Canon.Lemmas.Homfly.SUNSkein.WordRetract
import Canon.Lemmas.SkeinStructure.GraphBasis.Descent.FamilyData
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The Young objects over every field of characteristic zero

The cyclotomic field of the root embeds in `ℂ`, where the properties of the Young objects are
those of `Homfly.sunSkeinCategory_modular`; they descend to it and extend to every larger field.

## Main results

* `SkeinStructure.GraphBasis.isModularFamily`: the properties over every such field.
-/

open CategoryTheory MonoidalCategory Homfly Idempotents

universe w

noncomputable section

namespace SkeinStructure.GraphBasis

variable {N K : ℕ}

/-- The empty diagram is admissible. -/
theorem bot_mem_admissible (hN : 0 < N) : (⊥ : YoungDiagram) ∈ YoungDiagram.admissible N K := by
  have hr : (⊥ : YoungDiagram).rowLen 0 = 0 := Nat.eq_zero_of_not_pos fun h =>
    YoungDiagram.notMem_bot (0, 0) (YoungDiagram.mem_iff_lt_rowLen.2 h)
  have hc : (⊥ : YoungDiagram).colLen 0 = 0 := Nat.eq_zero_of_not_pos fun h =>
    YoungDiagram.notMem_bot (0, 0) (YoungDiagram.mem_iff_lt_colLen.2 h)
  exact ⟨by omega, by omega⟩

/-- The order of `s²` for `s = x⁻ᴺ` and a primitive root `x` of order `2N(N+K)`. -/
theorem orderOf_sq_framingRoot {k : Type w} [Field k] (hN : 0 < N) {x s : kˣ}
    (hx : IsPrimitiveRoot (x : k) (2 * N * (N + K))) (hs : s = (x ^ N)⁻¹) :
    orderOf (s ^ 2) = N + K := by
  have hx' : IsPrimitiveRoot x (2 * N * (N + K)) :=
    hx.of_map_of_injective (f := Units.coeHom k) Units.val_injective
  have h : IsPrimitiveRoot (x ^ (2 * N)) (N + K) :=
    hx'.pow (Nat.mul_pos (by omega) (by omega)) rfl
  rw [hs, inv_pow, ← pow_mul, orderOf_inv, mul_comm, ← h.eq_orderOf]

/-- Admissible Young objects are carried to Young objects by a change of the field. -/
theorem nonempty_sunExtension_young_iso_of_admissible {K₁ : Type w} [Field K₁] {K₂ : Type*}
    [Field K₂] (φ : K₁ →+* K₂) (hN : 0 < N) {x s : K₁ˣ}
    (hx : IsPrimitiveRoot (x : K₁) (2 * N * (N + K))) (hs : s = (x ^ N)⁻¹)
    (μ : YoungDiagram) (hμ : μ ∈ YoungDiagram.admissible N K) :
    Nonempty ((sunExtension (N := N) φ x s).obj (SUNSkeinCategory.young x s μ).obj ≅
      (SUNSkeinCategory.young (Units.map (φ : K₁ →* K₂) x) (Units.map (φ : K₁ →* K₂) s) μ).obj) :=
  nonempty_sunExtension_young_iso φ x s (orderOf_sq_framingRoot hN hx hs) hμ.2
    (by rw [Nat.add_sub_cancel_left]; exact hμ.1)

/-- **The Young objects over `ℂ`.** -/
theorem isModularFamily_complex (hN : 2 ≤ N) (hK : 1 ≤ K) (x s : ℂˣ)
    (hx : IsPrimitiveRoot (x : ℂ) (2 * N * (N + K))) (hs : s = (x ^ N)⁻¹) :
    IsModularFamily N x s (YoungDiagram.admissible N K) := by
  have hx' : IsPrimitiveRoot x (2 * N * (N + K)) :=
    hx.of_map_of_injective (f := Units.coeHom ℂ) Units.val_injective
  have hs' : IsPrimitiveRoot s (2 * (N + K)) := by
    rw [hs]
    exact (hx'.pow (Nat.mul_pos (by omega) (by omega)) (by ring)).inv
  obtain ⟨-, hsimple, hinj, -, hdom, ⟨e₀⟩, -, hdet⟩ :=
    sunSkeinCategory_modular_proved N K hN hK x s hs' (by rw [hs, inv_inv]) hx'
  have hne : ∀ μ ∈ YoungDiagram.admissible N K,
      𝟙 (SUNSkeinCategory.young (k := ℂ) (N := N) x s μ) ≠ 0 := fun μ hμ h =>
    one_ne_zero (α := ℂ) ((hsimple μ hμ).1 (by rw [map_one, map_zero]; exact h))
  have hscalar : ∀ μ ∈ YoungDiagram.admissible N K, ∀ f : SUNSkeinCategory.young (k := ℂ) (N := N)
      x s μ ⟶ SUNSkeinCategory.young x s μ, ∃ c : ℂ, f = c • 𝟙 _ := fun μ hμ f => by
    obtain ⟨c, hc⟩ := (hsimple μ hμ).2 f
    exact ⟨c, hc.symm⟩
  let T := SUNSkeinCategory.toPurified ℂ N x s
  refine ⟨fun h => ?_, fun μ hμ h => hne μ hμ (T.map_injective h),
    fun μ hμ f => ?_, fun μ hμ ν hν hμν f => ?_, fun A => ?_, hdet⟩
  · have h1 : 𝟙 (𝟙_ (completedCouponSkein ℂ N x s)) = 0 := Karoubi.hom_ext _ _ h
    have h0 : 𝟙 (𝟙_ (SUNSkeinCategory ℂ N x s)) = 0 := ObjectProperty.hom_ext _
      (((sunNegligibleIdeal ℂ N x s).quotientFunctor.map_id _).symm.trans
        ((congrArg _ h1).trans (Functor.map_zero _ _ _)))
    refine hne ⊥ (bot_mem_admissible (by omega)) ?_
    rw [← e₀.hom_inv_id, ← Category.id_comp e₀.inv, h0, Limits.zero_comp, Limits.comp_zero]
  · obtain ⟨c, hc⟩ := hscalar μ hμ (ObjectProperty.homMk f)
    exact ⟨c, congrArg T.map hc⟩
  · by_contra hf
    obtain ⟨g, hg⟩ : ∃ g, TensorCat.ribbonTrace (SUNSkeinCategory.purifiedTwist x s) (f ≫ g) ≠
        0 := by
      by_contra h
      exact hf (eq_zero_of_forall_ribbonTrace_comp_eq_zero x s f fun g =>
        not_not.1 fun hg => h ⟨g, hg⟩)
    obtain ⟨c, hc⟩ := hscalar μ hμ (ObjectProperty.homMk (f ≫ g))
    obtain ⟨d, hd⟩ := hscalar ν hν (ObjectProperty.homMk (g ≫ f))
    replace hc : f ≫ g = c • 𝟙 _ := congrArg T.map hc
    replace hd : g ≫ f = d • 𝟙 _ := congrArg T.map hd
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [hc, zero_smul, TensorCat.ribbonTrace_zero] at hg
      exact hg rfl
    have hdc : d = c := by
      have h : (f ≫ g) ≫ f = f ≫ g ≫ f := Category.assoc _ _ _
      rw [hc, hd, Linear.smul_comp, Category.id_comp, Linear.comp_smul, Category.comp_id] at h
      exact (smul_left_injective ℂ hf h).symm
    let e : (SUNSkeinCategory.young (k := ℂ) (N := N) x s μ).obj ≅
        (SUNSkeinCategory.young (k := ℂ) (N := N) x s ν).obj :=
      { hom := f
        inv := c⁻¹ • g
        hom_inv_id := by rw [Linear.comp_smul, hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
        inv_hom_id := by rw [Linear.smul_comp, hd, hdc, smul_smul, inv_mul_cancel₀ hc0, one_smul] }
    exact hμν (hinj μ hμ ν hν ⟨T.preimageIso e⟩)
  · obtain ⟨X, ⟨r⟩⟩ := SUNSkeinCategory.exists_retract x s A
    let i : A ⟶ T.obj X := r.i
    let p : T.obj X ⟶ A := r.r
    have hip : i ≫ T.map (𝟙 X) ≫ p = 𝟙 A := by
      rw [T.map_id, Category.id_comp]; exact r.retract
    rw [← hip]
    refine Submodule.span_induction (p := fun u _ => i ≫ T.map u ≫ p ∈
      Submodule.span ℂ (factorSet x s (YoungDiagram.admissible N K) A A)) ?_ ?_ ?_ ?_
      (hdom X X (𝟙 X))
    · rintro _ ⟨j, a, b, rfl⟩
      exact Submodule.subset_span ⟨j.1, j.2, i ≫ T.map a, T.map b ≫ p, by
        rw [T.map_comp, Category.assoc]; exact (Category.assoc _ _ _).symm⟩
    · rw [Functor.map_zero, Limits.zero_comp, Limits.comp_zero]
      exact zero_mem _
    · intro a b _ _ ha hb
      rw [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]
      exact add_mem ha hb
    · intro c a _ ha
      rw [Functor.map_smul, Linear.smul_comp, Linear.comp_smul]
      exact Submodule.smul_mem _ _ ha

/-- **The Young objects over every field of characteristic zero with a primitive root.** -/
theorem isModularFamily {k : Type w} [Field k] [CharZero k] (hN : 2 ≤ N) (hK : 1 ≤ K) (x s : kˣ)
    (hx : IsPrimitiveRoot (x : k) (2 * N * (N + K))) (hs : s = (x ^ N)⁻¹) :
    IsModularFamily N x s (YoungDiagram.admissible N K) := by
  have hpos : 0 < 2 * N * (N + K) := Nat.mul_pos (by omega) (by omega)
  let L : IntermediateField ℚ k := IntermediateField.adjoin ℚ {(x : k)}
  have : FiniteDimensional ℚ L :=
    IntermediateField.adjoin.finiteDimensional (hx.isIntegral hpos).tower_top
  let σ : L →+* ℂ := (IsAlgClosed.lift : L →ₐ[ℚ] ℂ).toRingHom
  let ι : L →+* k := L.val.toRingHom
  let x₀ : Lˣ := Units.mk0 ⟨x, IntermediateField.mem_adjoin_simple_self ℚ _⟩
    (fun h => x.ne_zero (congrArg Subtype.val h))
  let s₀ : Lˣ := (x₀ ^ N)⁻¹
  have hx₀ : IsPrimitiveRoot (x₀ : L) (2 * N * (N + K)) :=
    IsPrimitiveRoot.of_map_of_injective (f := ι) hx ι.injective
  have hσx : IsPrimitiveRoot ((Units.map (σ : L →* ℂ) x₀ : ℂˣ) : ℂ) (2 * N * (N + K)) :=
    hx₀.map_of_injective (f := σ) σ.injective
  have hC := isModularFamily_complex hN hK (Units.map (σ : L →* ℂ) x₀)
    (Units.map (σ : L →* ℂ) s₀) hσx (by rw [map_inv, map_pow])
  have hneL : 𝟙 (𝟙_ (CouponSkeinCategory L N x₀ s₀)) ≠ 0 := fun h0 => hC.unit_ne_zero <| by
    have h' := congrArg (couponExtension σ x₀ s₀).map h0
    rw [CategoryTheory.Functor.map_id, Functor.map_zero] at h'
    let e := Functor.Monoidal.εIso (couponExtension (N := N) σ x₀ s₀)
    calc 𝟙 _ = e.hom ≫ 𝟙 _ ≫ e.inv := by simp
      _ = 0 := by rw [h', Limits.zero_comp, Limits.comp_zero]
  have hL : IsModularFamily N x₀ s₀ (YoungDiagram.admissible N K) :=
    IsModularFamily.of_extension σ
      (nonempty_sunExtension_young_iso_of_admissible σ (by omega) hx₀ rfl) (by omega)
      hneL hC
  have h := hL.extend ι (nonempty_sunExtension_young_iso_of_admissible ι (by omega) hx₀ rfl)
    (by omega)
  have hιx : Units.map (ι : L →* k) x₀ = x := Units.ext rfl
  have hιs : Units.map (ι : L →* k) s₀ = s := by rw [hs, map_inv, map_pow, hιx]
  rwa [hιx, hιs] at h

end SkeinStructure.GraphBasis

end
