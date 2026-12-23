import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Universal.TraceObject
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# A channel from traces

When every object has a dual and the trace formula, and the two closed values of the self-dual
object differ by `-2`, that object is a channel: its odd part is a line on which the symmetry is
`-1`, and products and images of the loop span every tensor product, by counting dimensions.

## Main definitions

* `Canon.SpinTQFT.TraceData`, `Canon.SpinTQFT.TraceData.toChannel`.
-/

noncomputable section

open CategoryTheory MonoidalCategory Module
open scoped TensorProduct

namespace Canon.SpinTQFT

universe v u

variable {𝒞 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞] [SymmetricCategory 𝒞]

/-- A self-dual object whose closed values differ by `-2`, every object having a dual and the
trace formula. -/
structure TraceData (τ : (𝟙_ 𝒞 ⟶ 𝟙_ 𝒞) → ℂ) extends ChannelBase τ where
  /-- Every object has a dual. -/
  exists_dual : ∀ X : 𝒞, ∃ Y, Nonempty (ExactPairing X Y)
  /-- Every object has the trace formula. -/
  isTraceObject : ∀ X : 𝒞, IsTraceObject τ flips X
  /-- The closed values of the object differ by `-2`. -/
  closedTrace_sub : τ (closedTrace obj obj (𝟙 obj)) - τ (closedTrace obj obj (flips.app obj)) = -2

namespace TraceData

open Space ChannelBase

variable {τ : (𝟙_ 𝒞 ⟶ 𝟙_ 𝒞) → ℂ} (C : TraceData τ) {X X' Y Y' : 𝒞}

/-- The trace of a tensor product of endomorphisms. -/
theorem trace_map_tensorHom [ExactPairing X X'] [ExactPairing Y Y'] (f : X ⟶ X) (g : Y ⟶ Y) :
    LinearMap.trace ℂ _ (Space.map (τ := τ) (f ⊗ₘ g)) =
      2⁻¹ * (τ (closedTrace X X' f) * τ (closedTrace Y Y' g) +
        τ (closedTrace X X' (f ≫ C.flips.app X)) * τ (closedTrace Y Y' (g ≫ C.flips.app Y))) := by
  rw [@IsTraceObject.trace_map _ _ _ _ _ _ _ (C.isTraceObject _) _ (tensorPairing X X' Y Y'),
    C.flips.app_tensor, tensorHom_comp_tensorHom, closedTrace_tensorHom, closedTrace_tensorHom,
    C.tau_comp, C.tau_comp]

/-- The dimension of a space. -/
theorem finrank_space [ExactPairing X X'] :
    (finrank ℂ (Space τ X) : ℂ) =
      2⁻¹ * (τ (closedTrace X X' (𝟙 X)) + τ (closedTrace X X' (C.flips.app X))) := by
  have := (C.isTraceObject X).finite
  rw [← LinearMap.trace_id, ← Space.map_id, (C.isTraceObject X).trace_map X', Category.id_comp]

/-- The dimension of an odd part. -/
theorem finrank_oddPart [ExactPairing X X'] :
    (finrank ℂ (C.oddPart X) : ℂ) =
      2⁻¹ * (τ (closedTrace X X' (C.flips.app X)) - τ (closedTrace X X' (𝟙 X))) := by
  have := (C.isTraceObject (X ⊗ C.obj)).finite
  have h : LinearMap.IsProj (C.oddPart X) (C.oddProj X) :=
    ⟨C.oddProj_mem, fun _ => C.oddProj_of_mem⟩
  have e : C.oddProj X = (2⁻¹ : ℂ) •
      (Space.map (τ := τ) (𝟙 X ⊗ₘ 𝟙 C.obj) - Space.map (𝟙 X ⊗ₘ C.phi)) := by
    rw [oddProj, id_tensorHom_id, id_tensorHom, map_id]
  rw [← h.trace, e, map_smul, map_sub, C.trace_map_tensorHom (X' := X') (Y' := C.obj),
    C.trace_map_tensorHom (X' := X') (Y' := C.obj)]
  simp only [Category.id_comp, phi, C.flips.app_app, smul_eq_mul]
  linear_combination (-4⁻¹ * (τ (closedTrace X X' (C.flips.app X)) -
    τ (closedTrace X X' (𝟙 X)))) * C.closedTrace_sub

theorem finrank_oddPart_obj : finrank ℂ (C.oddPart C.obj) = 1 := by
  have h := C.finrank_oddPart (X := C.obj) (X' := C.obj)
  have h' : (finrank ℂ (C.oddPart C.obj) : ℂ) = (1 : ℕ) := by
    rw [h, Nat.cast_one]
    linear_combination (-2⁻¹ : ℂ) * C.closedTrace_sub
  exact Nat.cast_injective h'

/-- The loop closed by the exchanged evaluation has the value `-1`. -/
theorem evaluate_braiding_lp :
    evaluate ((β_ C.obj C.obj).hom ≫ ε_ C.obj C.obj) C.lp = -1 := by
  have e : η_ C.obj C.obj ≫ C.obj ◁ C.phi = η_ C.obj C.obj ≫ C.phi ▷ C.obj := by
    have := C.flips.naturality (η_ C.obj C.obj)
    rw [C.flips.app_unit, Category.id_comp, C.flips.app_tensor, tensorHom_def] at this
    conv_rhs => rw [this, Category.assoc, Category.assoc, whisker_exchange,
      ← comp_whiskerRight_assoc, C.flips.app_app, id_whiskerRight, Category.id_comp]
  simp only [lp, loop, map_smul, map_sub, map_vector, evaluate_vector, smul_eq_mul, e]
  have hs := C.closedTrace_sub
  simp only [closedTrace, id_whiskerRight, Category.id_comp] at hs
  rw [Category.assoc]
  linear_combination (2⁻¹ : ℂ) * hs

theorem lp_ne_zero : C.lp ≠ 0 := fun h => by
  have := C.evaluate_braiding_lp
  rw [h, map_zero] at this
  norm_num at this

/-- The odd part of the object is the line of the loop. -/
theorem exists_eq_smul_lp {v : Space τ (C.obj ⊗ C.obj)} (hv : v ∈ C.oddPart C.obj) :
    ∃ r : ℂ, v = r • C.lp := by
  have hne : (⟨C.lp, C.lp_mem⟩ : C.oddPart C.obj) ≠ 0 := fun h =>
    C.lp_ne_zero (congrArg Subtype.val h)
  obtain ⟨r, hr⟩ := exists_smul_eq_of_finrank_eq_one C.finrank_oddPart_obj hne ⟨v, hv⟩
  exact ⟨r, (congrArg Subtype.val hr).symm⟩

/-- The symmetry negates the loop. -/
theorem map_braiding_lp : Space.map (β_ C.obj C.obj).hom C.lp = -C.lp := by
  have := (C.isTraceObject (C.obj ⊗ C.obj)).finite
  have hmem : Space.map (β_ C.obj C.obj).hom C.lp ∈ C.oddPart C.obj := by
    rw [mem_oddPart, map_map, ← BraidedCategory.braiding_naturality_left, ← map_map, map_left_lp,
      map_neg]
  obtain ⟨s, hs⟩ := C.exists_eq_smul_lp hmem
  have hm : (Space.map (β_ C.obj C.obj).hom).comp (C.oddProj C.obj) =
      s • C.oddProj C.obj := LinearMap.ext fun v => by
    obtain ⟨r, hr⟩ := C.exists_eq_smul_lp (C.oddProj_mem v)
    rw [LinearMap.comp_apply, LinearMap.smul_apply, hr, map_smul, hs, smul_comm]
  have tr : ∀ f g : C.obj ⟶ C.obj,
      LinearMap.trace ℂ _ (Space.map (τ := τ) ((β_ C.obj C.obj).hom ≫ (f ⊗ₘ g))) =
        τ (closedTrace C.obj C.obj (g ≫ f)) := fun f g => by
    rw [@IsTraceObject.trace_map _ _ _ _ _ _ _ (C.isTraceObject _) _
      (tensorPairing C.obj C.obj C.obj C.obj), C.flips.app_tensor, Category.assoc,
      tensorHom_comp_tensorHom, closedTrace_braiding_tensorHom, closedTrace_braiding_tensorHom]
    rw [Category.assoc, ← Category.assoc (C.flips.app C.obj), C.flips.naturality, Category.assoc,
      C.flips.app_app, Category.comp_id]
    ring
  have h := congrArg (LinearMap.trace ℂ _) hm
  have e : (Space.map (τ := τ) (β_ C.obj C.obj).hom).comp (C.oddProj C.obj) = (2⁻¹ : ℂ) •
      (Space.map ((β_ C.obj C.obj).hom ≫ (𝟙 C.obj ⊗ₘ 𝟙 C.obj)) -
        Space.map ((β_ C.obj C.obj).hom ≫ (C.phi ⊗ₘ 𝟙 C.obj))) := by
    rw [oddProj, LinearMap.comp_smul, LinearMap.comp_sub, LinearMap.comp_id, ← Space.map_comp,
      id_tensorHom_id, Category.comp_id, tensorHom_id, BraidedCategory.braiding_naturality_right]
  have hp : LinearMap.IsProj (C.oddPart C.obj) (C.oddProj C.obj) :=
    ⟨C.oddProj_mem, fun _ => C.oddProj_of_mem⟩
  rw [e, map_smul, map_sub, map_smul, tr, tr, hp.trace, C.finrank_oddPart_obj, Category.id_comp,
    Category.id_comp] at h
  have hs1 : s = -1 := by
    simp only [smul_eq_mul, Nat.cast_one, mul_one, phi] at h
    linear_combination -h + (2⁻¹ : ℂ) * C.closedTrace_sub
  rw [hs, hs1, neg_one_smul]

theorem evaluate_lp : evaluate (ε_ C.obj C.obj) C.lp = 1 := by
  have := C.evaluate_braiding_lp
  rw [← evaluate_map, map_braiding_lp, map_neg] at this
  exact neg_inj.1 this

theorem exists_smul_lp (f : C.obj ⟶ C.obj) :
    ∃ r : ℂ, Space.map (f ▷ C.obj) C.lp = r • C.lp ∧ Space.map (C.obj ◁ f) C.lp = r • C.lp := by
  obtain ⟨r, hr⟩ := C.exists_eq_smul_lp (C.oddVector_mem f)
  refine ⟨r, hr, ?_⟩
  have h := congrArg (Space.map (β_ C.obj C.obj).hom) hr
  rwa [oddVector, map_map, BraidedCategory.braiding_naturality_left, ← map_map, map_smul,
    map_braiding_lp, map_neg, smul_neg, neg_inj] at h

/-- The images of the loop at independent odd vectors are independent beside products. -/
theorem eq_zero_of_join_add_eq_zero {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι → (C.obj ⟶ X))
    (g : κ → (C.obj ⟶ Y)) (hf : LinearIndependent ℂ fun i => C.oddVector (f i))
    (hg : LinearIndependent ℂ fun j => C.oddVector (g j)) {t : Space τ X ⊗[ℂ] Space τ Y}
    {a : ι × κ → ℂ}
    (h : TensorProduct.lift join t + ∑ p, a p • Space.map (f p.1 ⊗ₘ g p.2) C.lp = 0) :
    t = 0 ∧ a = 0 := by
  have hjoin : ∀ u : Space τ X ⊗[ℂ] Space τ Y,
      Space.map (C.flips.app X ▷ Y) (TensorProduct.lift join u) = TensorProduct.lift join u :=
    fun u => by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul v w => simp [map_flip_join]
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  have h' := congrArg (Space.map (C.flips.app X ▷ Y)) h
  simp only [map_add, hjoin, map_sum, map_smul, C.map_flip_map_lp, smul_neg, Finset.sum_neg_distrib,
    map_zero] at h'
  have ht : TensorProduct.lift join t = 0 := by
    linear_combination (norm := module) (2⁻¹ : ℂ) • h + (2⁻¹ : ℂ) • h'
  refine ⟨injective_lift_join C.tau_comp (ht.trans (map_zero _).symm), ?_⟩
  have hs : ∑ p, a p • Space.map (f p.1 ⊗ₘ g p.2) C.lp = 0 := by rwa [ht, zero_add] at h
  have key : ∀ (y : X ⊗ C.obj ⟶ 𝟙_ 𝒞) (z : Y ⊗ C.obj ⟶ 𝟙_ 𝒞),
      ∑ p : ι × κ, a p * (evaluate y (C.oddVector (f p.1)) * evaluate z (C.oddVector (g p.2))) =
        0 := by
    intro y z
    obtain ⟨y', rfl⟩ := C.exists_bend_test y
    obtain ⟨z', rfl⟩ := C.exists_bend_test z
    have h := congrArg (evaluate ((y' ⊗ₘ z') ≫ ε_ C.obj C.obj)) hs
    simp only [map_sum, map_smul, map_zero, smul_eq_mul] at h
    rw [← h]
    refine Finset.sum_congr rfl fun p _ => congrArg (a p * ·) ?_
    obtain ⟨r, hr, -⟩ := C.exists_smul_lp (f p.1 ≫ y')
    obtain ⟨r', hr', hr''⟩ := C.exists_smul_lp (g p.2 ≫ z')
    simp only [← evaluate_map, map_oddVector, map_map, tensorHom_comp_tensorHom]
    rw [tensorHom_def, ← map_map (_ ▷ _), oddVector, oddVector, hr, hr', map_smul, map_smul,
      map_smul, hr'', map_smul, map_smul, evaluate_lp]
    simp only [smul_eq_mul, mul_one]
  funext p
  have h₁ : ∀ y : X ⊗ C.obj ⟶ 𝟙_ 𝒞, ∀ j, ∑ i, a (i, j) * evaluate y (C.oddVector (f i)) = 0 := by
    intro y
    refine Fintype.linearIndependent_iff.1 hg _ (ext_evaluate fun z => ?_)
    rw [map_zero, map_sum]
    simp only [map_smul, smul_eq_mul]
    rw [← key y z, Fintype.sum_prod_type_right]
    simp only [Finset.sum_mul, mul_assoc]
  refine Fintype.linearIndependent_iff.1 hf (fun i => a (i, p.2)) (ext_evaluate fun y => ?_) p.1
  rw [map_zero, map_sum]
  simpa [map_smul] using h₁ y p.2

/-- Products and images of the loop span. -/
theorem span_join_map_lp (X Y : 𝒞) : (⊤ : Submodule ℂ (Space τ (X ⊗ Y))) ≤
    Submodule.span ℂ (Set.range fun p : (𝟙_ 𝒞 ⟶ X) × (𝟙_ 𝒞 ⟶ Y) =>
        vector τ (side p.1 p.2)) ⊔
      Submodule.span ℂ (Set.range fun p : (C.obj ⟶ X) × (C.obj ⟶ Y) =>
        Space.map (p.1 ⊗ₘ p.2) C.lp) := by
  classical
  obtain ⟨X', ⟨_⟩⟩ := C.exists_dual X
  obtain ⟨Y', ⟨_⟩⟩ := C.exists_dual Y
  have := (C.isTraceObject X).finite
  have := (C.isTraceObject Y).finite
  have := (C.isTraceObject (X ⊗ Y)).finite
  have basis : ∀ Z : 𝒞, ∃ f : Fin (finrank ℂ (C.oddPart Z)) → (C.obj ⟶ Z),
      LinearIndependent ℂ fun i => C.oddVector (f i) := fun Z => by
    have := (C.isTraceObject (Z ⊗ C.obj)).finite
    obtain ⟨b, hb, hspan, hli⟩ :=
      exists_linearIndependent ℂ (Set.range fun f : C.obj ⟶ Z => C.oddVector f)
    rw [← oddPart_eq_span] at hspan
    have : Fintype b := hli.setFinite.fintype
    have hcard : Fintype.card b = finrank ℂ (C.oddPart Z) := by
      rw [← hspan, finrank_span_set_eq_card hli, Set.toFinset_card]
    choose f hf using fun i : b => hb i.2
    refine ⟨fun i => f ((Fintype.equivFinOfCardEq hcard).symm i), ?_⟩
    simp only [hf]
    exact hli.comp _ (Equiv.injective _)
  obtain ⟨f, hf⟩ := basis X
  obtain ⟨g, hg⟩ := basis Y
  let L : (Space τ X ⊗[ℂ] Space τ Y) ×
      (Fin (finrank ℂ (C.oddPart X)) × Fin (finrank ℂ (C.oddPart Y)) → ℂ) →ₗ[ℂ] Space τ (X ⊗ Y) :=
    (TensorProduct.lift join).coprod
      (Fintype.linearCombination ℂ fun p => Space.map (f p.1 ⊗ₘ g p.2) C.lp)
  have hL : Function.Injective L := (injective_iff_map_eq_zero _).2 fun v hv => by
    obtain ⟨h₁, h₂⟩ := C.eq_zero_of_join_add_eq_zero f g hf hg (t := v.1) (a := v.2)
      (by simpa [L, Fintype.linearCombination_apply] using hv)
    exact Prod.ext h₁ h₂
  have hdim : finrank ℂ ((Space τ X ⊗[ℂ] Space τ Y) ×
      (Fin (finrank ℂ (C.oddPart X)) × Fin (finrank ℂ (C.oddPart Y)) → ℂ)) =
      finrank ℂ (Space τ (X ⊗ Y)) := by
    rw [finrank_prod, finrank_tensorProduct, finrank_fintype_fun_eq_card, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
    refine Nat.cast_injective (R := ℂ) ?_
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, C.finrank_space (X' := X'),
      C.finrank_space (X' := Y'), C.finrank_oddPart (X' := X'), C.finrank_oddPart (X' := Y'),
      ← LinearMap.trace_id, ← Space.map_id, ← id_tensorHom_id,
      C.trace_map_tensorHom (X' := X') (Y' := Y'), Category.id_comp, Category.id_comp]
    ring
  intro w _
  obtain ⟨⟨t, a⟩, rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hL w
  rw [LinearMap.coprod_apply]
  refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
  · dsimp only
    generalize t = u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul v w =>
      have h := Submodule.apply_mem_map₂ (join (τ := τ) (X := X) (Y := Y))
        (show v ∈ Submodule.span ℂ (Set.range (vector τ)) by
          rw [show Submodule.span ℂ (Set.range (vector τ (X := X))) = ⊤ from
            universalSpace.span_vector]
          trivial)
        (show w ∈ Submodule.span ℂ (Set.range (vector τ)) by
          rw [show Submodule.span ℂ (Set.range (vector τ (X := Y))) = ⊤ from
            universalSpace.span_vector]
          trivial)
      rw [Submodule.map₂_span_span] at h
      rw [TensorProduct.lift.tmul]
      refine Submodule.span_mono ?_ h
      rintro _ ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩
      exact ⟨(x, y), (join_vector x y).symm⟩
    | add _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
  · rw [Fintype.linearCombination_apply]
    exact Submodule.sum_mem _ fun p _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨(_, _), rfl⟩)

/-- The channel of trace data. -/
def toChannel : Channel τ where
  toChannelBase := C.toChannelBase
  map_braiding_loop := C.map_braiding_lp
  evaluate_loop_ne_zero := by
    show evaluate (ε_ C.obj C.obj) C.lp ≠ 0
    rw [evaluate_lp]
    exact one_ne_zero
  map_whiskerRight_loop_mem f := by
    obtain ⟨r, hr, -⟩ := C.exists_smul_lp f
    exact Submodule.mem_span_singleton.2 ⟨r, hr.symm⟩
  span_join_map_loop := C.span_join_map_lp
  finite X := (C.isTraceObject X).finite

end TraceData

end Canon.SpinTQFT

end
