/-
Condensation of a cyclic group of bosons, read off the S-matrix.
-/
import Canon.Lemmas.TensorCat.LocalModule.BosonModular
import Canon.Lemmas.FrobeniusSchur.AxisTurn
import Canon.Lemmas.ModularExtension.SixteenFold
import Canon.Lemmas.Pivotal.AxisFubini
import Canon.Lemmas.TensorCat.FusionSubcategory
import Canon.Lemmas.TensorCat.FusionSystem
import Canon.Lemmas.TensorCat.Premodular
import Canon.Lemmas.TensorCat.SimpleEndScalar

/-!
# Orbits of a boson, read off the S-matrix

In a modular category the S-matrix determines tensor products of simple objects.  So it is enough to
know the S-matrix and the twists in order to condense a group of bosons.

* `ChernSimons.nonempty_tensor_iso_of_sMatrix`: a tensor product of two simple objects that is simple,
  read off the S-matrix.
* `ChernSimons.exists_isModular_orbits`: the modular category of the orbits of a boson.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe w v u

namespace ChernSimons

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C}

/-- In a modular category the tensor product of two simple objects is the simple object `c` as soon
as the S-matrix says so: `s_{za} s_{zb} = d(z) s_{zc}` for all simple `z`. -/
theorem nonempty_tensor_iso_of_sMatrix (hC : IsModular k θ) {a b c : SimpleClass C}
    (h : ∀ z, sMatrix k θ z a * sMatrix k θ z b = ribbonScalarDim k θ z.out * sMatrix k θ z c) :
    Nonempty (a.out ⊗ b.out ≅ c.out) := by
  classical
  have hF : IsFusion k C := hC.1.1
  obtain ⟨_, hS⟩ := hC.2
  have := Fintype.ofFinite (SimpleClass C)
  let v : SimpleClass C → k := fun w =>
    (fusionCoeff k a.out b.out w.out : k) - if w = c then 1 else 0
  have hv : v = 0 := by
    refine Matrix.separatingRight_iff_forall_mulVec_eq_zero.1 hS.separatingRight v ?_
    funext z
    have h1 := h z
    rw [sMatrix_mul_sMatrix k θ hC.1.2.1] at h1
    have h2 := mul_left_cancel₀ (ribbonScalarDim_ne_zero k θ z.out) h1
    simp only [Matrix.mulVec, dotProduct, v, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, Pi.zero_apply, sub_eq_zero]
    rw [← h2]
    exact Finset.sum_congr rfl fun w _ => mul_comm _ _
  refine nonempty_iso_of_finrank_hom_eq k fun w => ?_
  have h3 := congrFun hv w
  simp only [v, Pi.zero_apply, sub_eq_zero] at h3
  have h4 : fusionCoeff k a.out b.out w.out = if w = c then 1 else 0 := by
    split_ifs at h3 ⊢ with hw
    · exact_mod_cast h3
    · exact_mod_cast h3
  exact h4.trans (SimpleClass.finrank_hom_out (k := k) (fun X hX f =>
    IsLocallyFinite.exists_eq_smul_id_of_simple k X hX f) w c).symm

/-- **The orbits of a boson.**  Let `b` be a simple object of a modular category and `σ` a
self-map of the classes of simple objects with `b ⊗ a ≅ σ a`, as the S-matrix says.  Suppose that `b`
has twist and dimension `1`, that `σ^n` fixes the unit object, `n > 0`, and that `σ^i` fixes no simple
object for `0 < i < n`.  Then there is a modular category whose simple objects are the orbits, under
`σ`, of the simple objects with trivial double braiding with `b`; twists, dimensions and entries of
the S-matrix are those of the members of the orbits. -/
theorem exists_isModular_orbits (hC : IsModular k θ) (b : SimpleClass C)
    (σ : SimpleClass C → SimpleClass C) (n : ℕ) (hn : 0 < n)
    (hσ : ∀ a z, sMatrix k θ z b * sMatrix k θ z a =
      ribbonScalarDim k θ z.out * sMatrix k θ z (σ a))
    (hb : haveI := hC.1.1; σ^[n] (SimpleClass.unit k C) = SimpleClass.unit k C)
    (hθ : twistScalar k θ b.out = 1) (hd : ribbonScalarDim k θ b.out = 1)
    (hfree : ∀ a i, 0 < i → i < n → σ^[i] a ≠ a) :
    ∃ (D : LinearRibbonCat.{max u v, v} k)
      (Φ : {a : SimpleClass C // sMatrix k θ a b = ribbonScalarDim k θ a.out} → SimpleClass D.Obj),
      IsModularTensorCategory k D.twist ∧ Function.Surjective Φ ∧
      (∀ a c, Φ a = Φ c ↔ ∃ i, i < n ∧ σ^[i] a.1 = c.1) ∧
      (∀ a, twistScalar k D.twist (Φ a).out = twistScalar k θ a.1.out) ∧
      (∀ a, ribbonScalarDim k D.twist (Φ a).out = ribbonScalarDim k θ a.1.out) ∧
      ∀ a c, sMatrix k D.twist (Φ a) (Φ c) = sMatrix k θ a.1 c.1 := by
  classical
  have hF : IsFusion k C := hC.1.1
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hone : Simple (𝟙_ C) := IsFusion.simple_unit k C
  have htens (a : SimpleClass C) : Nonempty (b.out ⊗ a.out ≅ (σ a).out) :=
    nonempty_tensor_iso_of_sMatrix hC (hσ a)
  have hpow (i : ℕ) (a : SimpleClass C) :
      Nonempty (BraidRep.tensorPow b.out i ⊗ a.out ≅ (σ^[i] a).out) := by
    induction i with
    | zero => exact ⟨λ_ _⟩
    | succ i ih =>
      obtain ⟨e⟩ := ih
      obtain ⟨e'⟩ := htens (σ^[i] a)
      rw [Function.iterate_succ_apply']
      exact ⟨α_ _ _ _ ≪≫ whiskerLeftIso _ e ≪≫ e'⟩
  have hsimple (a : SimpleClass C) : Simple (b.out ⊗ a.out) := Simple.of_iso (htens a).some
  have hmod : IsModularTensorCategory k θ := (isModularTensorCategory_iff k).2 hC
  have hscal (X : C) (hX : Simple X) (f : X ⟶ X) : ∃ c : k, f = c • 𝟙 X :=
    IsLocallyFinite.exists_eq_smul_id_of_simple k X hX f
  have hend (f : 𝟙_ C ⟶ 𝟙_ C) (a : k) (h : endScalar k f = a) : f = a • 𝟙 (𝟙_ C) := by
    obtain ⟨c, rfl⟩ := hscal _ hone f
    rw [← h, endScalar_smul_id k (id_nonzero _)]
  have hdb : ribbonDim θ b.out = 𝟙 (𝟙_ C) := (hend _ 1 hd).trans (one_smul _ _)
  have hθb : θ.hom.app b.out = 𝟙 b.out := by
    rw [← twistScalar_smul_id k θ (IsLocallyFinite.bijective_algebraMap_end k b.out), hθ, one_smul]
  have hβ : (β_ b.out b.out).hom = 𝟙 (b.out ⊗ b.out) := by
    obtain ⟨c, hc⟩ := hscal _ (hsimple b) (β_ b.out b.out).hom
    have h := hC.1.2.ribbonTrace_eq_ribbonTrace_leftPartialTrace (β_ b.out b.out).hom
    rw [hC.1.2.leftPartialTrace_braiding_self, hθb, hc, ribbonTrace_smul] at h
    have h1 : ribbonTrace θ (𝟙 (b.out ⊗ b.out)) = 𝟙 (𝟙_ C) :=
      (ribbonDim_tensor hC.1.2.1 b.out b.out).trans (by rw [hdb, Category.comp_id])
    have h2 : ribbonTrace θ (𝟙 b.out) = 𝟙 (𝟙_ C) := hdb
    rw [h1, h2] at h
    have h3 : c = 1 := smul_left_injective k (id_nonzero (𝟙_ C)) (h.trans (one_smul _ _).symm)
    rw [hc, h3, one_smul]
  have hunit : Nonempty (BraidRep.tensorPow b.out n ≅ 𝟙_ C) := by
    obtain ⟨e⟩ := hpow n (SimpleClass.unit k C)
    obtain ⟨u⟩ := SimpleClass.nonempty_unit_out_iso (C := C) k
    rw [hb] at e
    exact ⟨(ρ_ _).symm ≪≫ whiskerLeftIso _ u.symm ≪≫ e ≪≫ u⟩
  have heq {a c : SimpleClass C} (h : Nonempty (a.out ≅ c.out)) : a = c :=
    (SimpleClass.mk_out a).symm.trans (((SimpleClass.mk_eq_mk_iff a.out c.out).2 h).trans
      (SimpleClass.mk_out c))
  obtain ⟨D, Φ, hD, hsurj, hiff, ht, hdim, hS⟩ := exists_modular_of_boson θ hmod b.out n hn hunit hβ
    hθb fun a i h0 hi => ⟨fun e => hfree a i h0 hi <| by
      obtain ⟨e'⟩ := hpow i a
      exact heq ⟨e'.symm ≪≫ e⟩⟩
  have hloc (a : SimpleClass C) (ha : sMatrix k θ a b = ribbonScalarDim k θ a.out) :
      (β_ a.out b.out).hom ≫ (β_ b.out a.out).hom = 𝟙 (a.out ⊗ b.out) := by
    have : Simple (a.out ⊗ b.out) := Simple.of_iso (β_ a.out b.out)
    obtain ⟨c, hc⟩ := hscal _ this ((β_ a.out b.out).hom ≫ (β_ b.out a.out).hom)
    have h1 : sPairing θ a.out b.out = c • ribbonDim θ a.out := by
      rw [sPairing, hc, ribbonTrace_smul]
      exact congrArg (c • ·) ((ribbonDim_tensor hC.1.2.1 a.out b.out).trans
        (by rw [hdb, Category.comp_id]))
    have h2 : ribbonScalarDim k θ a.out • 𝟙 (𝟙_ C) =
        c • ribbonScalarDim k θ a.out • 𝟙 (𝟙_ C) :=
      (hend _ _ ha).symm.trans (h1.trans (congrArg (c • ·) (hend _ _ rfl)))
    rw [smul_smul] at h2
    have h3 := smul_left_injective k (id_nonzero (𝟙_ C)) h2
    have h4 : c = 1 :=
      mul_right_cancel₀ (ribbonScalarDim_ne_zero k θ a.out) (h3.symm.trans (one_mul _).symm)
    rw [hc, h4, one_smul]
  refine ⟨D, fun a => Φ ⟨a.1, hloc a.1 a.2⟩, hD, ?_, ?_, fun a => ht _, fun a => hdim _,
    fun a c => hS _ _⟩
  · intro d
    obtain ⟨⟨a, ha⟩, rfl⟩ := hsurj d
    refine ⟨⟨a, ?_⟩, rfl⟩
    refine congrArg (endScalar k) ?_
    rw [sPairing, ha]
    exact (ribbonDim_tensor hC.1.2.1 a.out b.out).trans (by rw [hdb, Category.comp_id])
  · intro a c
    refine (hiff _ _).trans ⟨?_, ?_⟩
    · rintro ⟨i, hi, ⟨e⟩⟩
      obtain ⟨e'⟩ := hpow i a.1
      exact ⟨i, hi, heq ⟨e'.symm ≪≫ e⟩⟩
    · rintro ⟨i, hi, h⟩
      exact ⟨i, hi, h ▸ hpow i a.1⟩

end ChernSimons
