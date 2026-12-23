/-
Monoidal automorphisms of the identity functors of graded and of super vector spaces.
-/
import Canon.Lemmas.TensorCat.VecG.TwistedIdentity
import Canon.Lemmas.TensorCat.WittGroup.SuperPresentation
import Canon.Lemmas.TensorCat.WittGroup.SuperVecEmbedding

/-!
# Braided automorphisms of super vector spaces

The monoidal automorphisms of the identity functor of `G`-graded vector spaces are given by the
characters of `G`. So for super vector spaces there are two, when `2 ≠ 0`: the identity and the
parity. Over an algebraically closed field with `2 ≠ 0` every braided linear functor from super
vector spaces to themselves is isomorphic to the identity.

## Main results

* `ComplementaryLemmas.SuperVectorAutomorphism.exists_eq_characterIso`
* `ComplementaryLemmas.SuperVectorAutomorphism.exists_parity`
* `ComplementaryLemmas.SuperVectorAutomorphism.exists_iso_id`
-/

open CategoryTheory MonoidalCategory TensorCat TensorCat.VecG groupCohomology

universe u v

namespace ComplementaryLemmas.SuperVectorAutomorphism

section Graded

variable {k : Type u} [Field k] {G : Type v} [Group G] {ω : mulCocycles₃ G kˣ}

/-- A natural family of endomorphisms of graded vector spaces is a scalar on each degree. -/
theorem mat_natural {a : ∀ X : VecG k ω, X ⟶ X}
    (ha : ∀ {X Y : VecG k ω} (f : X ⟶ Y), f ≫ a Y = a X ≫ f) (X : VecG k ω) (x y : X.ι) :
    mat (a X) x y =
      if x = y then mat (a (single k ω (X.deg x))) PUnit.unit PUnit.unit else 0 := by
  let i : single k ω (X.deg x) ⟶ X := ofMat (Matrix.of fun _ y => if x = y then 1 else 0)
    fun _ y h => if_neg fun e => h (congrArg X.deg e)
  have hi : ∀ j, mat i PUnit.unit j = if x = j then 1 else 0 := fun _ => rfl
  have h := (mat_comp_apply _ _ _ _).symm.trans
    ((congrArg (fun f => mat f PUnit.unit y) (ha i)).trans (mat_comp_apply _ _ _ _))
  simp only [hi, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
  refine h.trans ((Fintype.sum_unique _).trans ?_)
  rw [mul_ite, mul_one, mul_zero]

/-- The trivial character gives the identity. -/
theorem characterIso_one : characterIso ω (1 : G →* kˣ) = Iso.refl _ :=
  Iso.ext (NatTrans.ext (funext fun X => (VecG.id_eq_mono X).symm))

/-- The product of two characters gives the composite. -/
theorem characterIso_trans (χ χ' : G →* kˣ) :
    characterIso ω χ ≪≫ characterIso ω χ' = characterIso ω (χ * χ') :=
  Iso.ext (NatTrans.ext (funext fun X => (mono_comp_mono (Equiv.refl X.ι)
    (Obj.DegPreserving.refl X) (fun i => (χ (X.deg i) : k)) (Equiv.refl X.ι)
    (Obj.DegPreserving.refl X) fun i => (χ' (X.deg i) : k)).trans
      (mono_congr (he' := Obj.DegPreserving.refl X) (fun _ => rfl) fun _ => rfl)))

/-- The character is determined by the automorphism. -/
theorem characterIso_injective : Function.Injective (characterIso ω (k := k)) := fun χ χ' h => by
  have hv : ∀ (χ : G →* kˣ) (g : G), mat ((characterIso ω χ).hom.app (single k ω g)) PUnit.unit
      PUnit.unit = χ g := fun _ _ => (mat_mono_apply _ (.refl _) _ _ _).trans (if_pos rfl)
  exact MonoidHom.ext fun g => Units.ext (by rw [← hv, h, hv])

/-- A monoidal automorphism of the identity functor of graded vector spaces is given by a
character. -/
theorem exists_eq_characterIso (τ : 𝟭 (VecG k ω) ≅ 𝟭 (VecG k ω)) (hτ : NatTrans.IsMonoidal τ.hom) :
    ∃ χ : G →* kˣ, τ = characterIso ω χ := by
  let a : ∀ X : VecG k ω, X ⟶ X := τ.hom.app
  let c : G → k := fun g => mat (a (single k ω g)) PUnit.unit PUnit.unit
  have ha := mat_natural (a := a) fun f => τ.hom.naturality f
  have h1 : c 1 = 1 := by
    have h : a (𝟙_ (VecG k ω)) = 𝟙 _ := (Category.id_comp _).symm.trans hτ.unit
    exact (congrFun (congrFun ((congrArg mat h).trans (mat_id _)) PUnit.unit) PUnit.unit).trans
      (Matrix.one_apply_eq _)
  have hm : ∀ g h, c (g * h) = c g * c h := fun g h => by
    have e : a (single k ω g ⊗ single k ω h) = a (single k ω g) ⊗ₘ a (single k ω h) :=
      (Category.id_comp _).symm.trans
        ((hτ.tensor (single k ω g) (single k ω h)).trans (Category.comp_id _))
    have e' := congrArg (fun f => mat f (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit)) e
    exact ((if_pos rfl).symm.trans (ha (single k ω g ⊗ single k ω h)
      (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit)).symm).trans
        (e'.trans (mat_tensorHom _ _ _ _))
  exact ⟨MonoidHom.toHomUnits ⟨⟨c, h1⟩, hm⟩,
    Iso.ext (NatTrans.ext (funext fun X => hom_ext fun x y => ha X x y))⟩

end Graded

section Super

variable (k : Type u) [Field k]

/-- The monoidal automorphisms of the identity functor of super vector spaces are the identity and
one other, whose square is the identity. -/
theorem exists_parity (h2 : (2 : k) ≠ 0) : ∃ σ : 𝟭 (SuperVec k).1 ≅ 𝟭 (SuperVec k).1,
    σ ≠ Iso.refl _ ∧ σ ≪≫ σ = Iso.refl _ ∧
      ∀ τ : 𝟭 (SuperVec k).1 ≅ 𝟭 (SuperVec k).1,
        NatTrans.IsMonoidal τ.hom ↔ τ = Iso.refl _ ∨ τ = σ := by
  let ω := mulAbelianCocycles₃.toCocycle (sVecCocycle k)
  let s : Multiplicative (ZMod 2) →* kˣ :=
    { toFun := fun g => zsign k g.toAdd
      map_one' := zsign_zero k
      map_mul' := fun g h => zsign_add k g.toAdd h.toAdd }
  have hs : s ≠ 1 := fun h => h2 (by
    have h' : ((zsign k 1 : kˣ) : k) = 1 :=
      congrArg Units.val (DFunLike.congr_fun h (Multiplicative.ofAdd 1))
    rw [zsign_one, Units.val_neg, Units.val_one] at h'
    linear_combination -h')
  refine ⟨characterIso ω s, fun h => hs (characterIso_injective (h.trans characterIso_one.symm)),
    (characterIso_trans s s).trans (Eq.trans (congrArg _ ?_) characterIso_one),
    fun τ => ⟨fun hτ => ?_, ?_⟩⟩
  · refine MonoidHom.ext fun g => (zsign_add k g.toAdd g.toAdd).symm.trans ?_
    rw [CharTwo.add_self_eq_zero, zsign_zero]
    rfl
  · obtain ⟨χ, rfl⟩ := exists_eq_characterIso (ω := ω) τ hτ
    have hχ : χ (Multiplicative.ofAdd 1) * χ (Multiplicative.ofAdd 1) = 1 := by
      rw [← map_mul, show Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 by decide,
        map_one]
    have hg : ∀ g : Multiplicative (ZMod 2), g = 1 ∨ g = Multiplicative.ofAdd 1 := by decide
    have ext : ∀ χ' : Multiplicative (ZMod 2) →* kˣ,
        χ (Multiplicative.ofAdd 1) = χ' (Multiplicative.ofAdd 1) → χ = χ' := fun χ' h =>
      MonoidHom.ext fun g => by
        rcases hg g with rfl | rfl
        · rw [map_one, map_one]
        · exact h
    rcases mul_self_eq_one_iff.1 ((Units.val_mul _ _).symm.trans (congrArg Units.val hχ)) with h | h
    · exact Or.inl ((congrArg _ (ext 1 (Units.ext h))).trans characterIso_one)
    · exact Or.inr (congrArg _ (ext s (Units.ext (h.trans (by
        show (-1 : k) = ((zsign k 1 : kˣ) : k)
        rw [zsign_one, Units.val_neg, Units.val_one])))))
  · rintro (rfl | rfl)
    · exact inferInstanceAs (NatTrans.IsMonoidal (𝟙 _))
    · exact ⟨(Category.id_comp _).trans (characterIso_hom_app_unit ω s), fun X Y =>
        (Category.id_comp _).trans ((characterIso_hom_app_tensor ω s X Y).trans
          (Category.comp_id _).symm)⟩

/-- Over an algebraically closed field in which `2 ≠ 0` every braided linear functor from super
vector spaces to themselves is isomorphic to the identity, by a monoidal isomorphism. -/
theorem exists_iso_id [IsAlgClosed k] (h2 : (2 : k) ≠ 0) (F : (SuperVec k).1 ⥤ (SuperVec k).1)
    [F.Braided] [F.Additive] [F.Linear k] : ∃ e : F ≅ 𝟭 _, NatTrans.IsMonoidal e.hom := by
  have : IsFusion k (SuperVec k).1 := SuperVec.isFusion k
  have : Simple (F.obj (SuperVec.fermionLine k)) := simple_of_tensor_self_iso_unit k
    (SuperVec.nonempty_map_fermionLine_tensor_iso_unit k F).some
  rcases SuperVec.iso_unit_or_fermionLine_of_simple (F.obj (SuperVec.fermionLine k)) with
    ⟨⟨i⟩⟩ | ⟨⟨i⟩⟩
  · have := IsFusion.simple_unit k (SuperVec k).1
    have := IsMultitensor.monoidalPreadditiveB (k := k) (C := (SuperVec k).1)
    have hb : (β_ (𝟙_ (SuperVec k).1) (𝟙_ _)).hom = -𝟙 _ := braiding_self_eq_neg_id_of_iso i.symm
      ((SuperVec.braiding_map_fermionLine k F).trans (neg_one_smul k _))
    rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id, eq_neg_iff_add_eq_zero,
      ← two_smul k, smul_eq_zero] at hb
    have : Simple (𝟙_ (SuperVec k).1 ⊗ 𝟙_ _) := Simple.of_iso (λ_ _)
    exact (hb.elim h2 (id_nonzero _)).elim
  · exact SuperVec.exists_monoidal_natIso F (𝟭 (SuperVec k).1) i

end Super

end ComplementaryLemmas.SuperVectorAutomorphism
