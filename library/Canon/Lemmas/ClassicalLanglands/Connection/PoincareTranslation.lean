import Canon.ClassicalLanglands.AbelianVariety.Dual
import Canon.ClassicalLanglands.ConnectionLineBundle
import Canon.Lemmas.ClassicalLanglands.Connection.AbelianGeometry
import Canon.Lemmas.ClassicalLanglands.Connection.Seesaw
import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.TrivialOnReduced

/-!
# Families in `Pic⁰` over a reduced base

A rigidified family of line bundles on an abelian variety with fibres in `Pic⁰`, over a reduced
base locally of finite type, satisfies `μ^*N ≅ p^*N ⊗ q^*N` over the whole base, by the seesaw
theorem on `A × A`.  So `N` turns sums of points of `A` into tensor products: it is carried to its
dual by the inverse, and near each point of the base an infinitesimal translation fixes it.

## Main results

* `ClassicalLanglands.isPicZero_of_hasPicZeroFibres`: the isomorphism over the base.
* `ClassicalLanglands.exists_translationInvariant_chart`: invariance under translation.
* `ClassicalLanglands.nonempty_tensorObj_pullback_inv`: the inverse.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite
  TopologicalSpace DerivedGeometry Limits
open AlgebraicGeometry.Scheme.LineClass

open scoped DualNumber

namespace ClassicalLanglands

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {A B T U Y : Over (Spec (CommRingCat.of k))} [GrpObj A]
  {N : (A ⊗ B).left.Modules}

/-- A bundle in `Pic⁰` turns sums of points into products of classes. -/
theorem along_mul_of_isPicZero (hN : Scheme.Modules.IsInvertible N) (h : IsPicZero A N)
    (a b : Y ⟶ A) (t : Y ⟶ B) :
    along (lift (a * b) t) (mk N hN) = along (lift a t) (mk N hN) * along (lift b t) (mk N hN) := by
  have h' : along (μ[A] ▷ B) (mk N hN) =
      along (fst A A ▷ B) (mk N hN) * along (snd A A ▷ B) (mk N hN) :=
    mk_eq_mk_iff.2 h.2
  have hc : ∀ f : A ⊗ A ⟶ A, lift (lift a b) t ≫ f ▷ B = lift (lift a b ≫ f) t := fun f => by
    ext1 <;> simp
  have := congrArg (along (lift (lift a b) t)) h'
  simpa only [along_mul, along_along, hc, lift_fst, lift_snd, ← Hom.mul_def] using this

section Family

variable [IsAlgClosed k] [IsAbelianVariety A]

/-- A rigidified family with fibres in `Pic⁰` over a reduced base locally of finite type satisfies
the condition of `Pic⁰` over the base. -/
theorem isPicZero_of_hasPicZeroFibres [IsReduced B.left] [LocallyOfFiniteType B.hom]
    (hN : Scheme.Modules.IsInvertible N)
    (hzero : Nonempty ((Scheme.Modules.pullback (zeroSection A B).left).obj N ≅
      SheafOfModules.unit B.left.ringCatSheaf))
    (hpic : HasPicZeroFibres N) : IsPicZero A N := by
  have := IsAbelianVariety.smooth A
  have : ConnectedSpace A.left := IsAbelianVariety.connectedSpace (A := A)
  have : IsIntegral (A ⊗ A).left := isIntegral_pullback_of_smooth A.hom A.hom
  have : IsProper (snd A A).left :=
    MorphismProperty.of_isPullback (P := @IsProper) (IsPullback.of_hasPullback A.hom A.hom)
      inferInstance
  have : IsProper (A ⊗ A).hom := by rw [← Over.w (snd A A)]; infer_instance
  let n := mk N hN
  let d := along (μ[A] ▷ B) n / (along (fst A A ▷ B) n * along (snd A A ▷ B) n)
  suffices h : d = 1 from ⟨hN, mk_eq_mk_iff.1 (div_eq_one.1 h)⟩
  have hn : along (zeroSection A B) n = 1 := mk_eq_one_iff.2 hzero
  refine eq_one_of_forall_rational_point (lift η[A] η[A]) d ?_ fun s => ?_
  · have hc : ∀ f : A ⊗ A ⟶ A, lift η[A] η[A] ≫ f = η[A] →
        lift (toUnit B ≫ lift η[A] η[A]) (𝟙 B) ≫ f ▷ B = zeroSection A B := fun f hf => by
      ext1
      · rw [zeroSection, lift_fst, Category.assoc, whiskerRight_fst, lift_fst_assoc,
          Category.assoc, hf]
      · simp [zeroSection]
    have hμ : lift η[A] η[A] ≫ μ[A] = η[A] := by
      have : (η[A] : 𝟙_ _ ⟶ A) = 1 := by simp [Hom.one_def]
      rw [← Hom.mul_def, this, _root_.mul_one]
    simp only [d, along_div, along_mul, along_along, hc _ hμ, hc _ (lift_fst _ _),
      hc _ (lift_snd _ _), hn, _root_.mul_one, div_one]
  · have h : along (μ[A] ▷ 𝟙_ _) (along (A ◁ s) n) = along (fst A A ▷ 𝟙_ _) (along (A ◁ s) n) *
        along (snd A A ▷ 𝟙_ _) (along (A ◁ s) n) :=
      mk_eq_mk_iff.2 (hpic k (𝟙 _) s).2
    have hc : ∀ f : A ⊗ A ⟶ A, ((A ⊗ A) ◁ s) ≫ f ▷ B = f ▷ 𝟙_ _ ≫ A ◁ s := fun f =>
      whisker_exchange f s
    simp only [along_along] at h
    simp only [d, along_div, along_mul, along_along, hc, h, div_self']

end Family

/-- **Invariance under infinitesimal translation.**  Near each point of the base an infinitesimal
translation fixes a bundle in `Pic⁰`. -/
theorem exists_translationInvariant_chart (hN : Scheme.Modules.IsInvertible N)
    (hP : IsPicZero A N) (b : B.left) :
    ∃ W : B.left.Opens, IsAffineOpen W ∧ b ∈ W ∧
      ∀ {U : Over (Spec (CommRingCat.of k))} (j : U ⟶ B), (∀ u, j.left u ∈ W) →
        ∀ v : TangentVector k A,
        Nonempty ((Scheme.Modules.pullback
            (tangentTranslate (snd (A ⊗ U) _) v (fst (A ⊗ U) _)).left).obj
              ((Scheme.Modules.pullback (A ◁ j).left).obj N) ≅
          (Scheme.Modules.pullback (fst (A ⊗ U)
            ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k[ε])))).left).obj
              ((Scheme.Modules.pullback (A ◁ j).left).obj N)) := by
  -- a generator near the zero section
  obtain ⟨O, hbO, e, he⟩ := hN.exists_isGenerator ((zeroSection A B).left b)
  obtain ⟨W, hW, hbW, hWO⟩ :=
    exists_isAffineOpen_mem_and_subset (U := (zeroSection A B).left ⁻¹ᵁ O) (x := b) hbO
  refine ⟨W, hW, hbW, fun {U} j hj v => ?_⟩
  let D := (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k[ε]))
  let n := mk N hN
  let w : U ⊗ D ⟶ A ⊗ B := lift (snd U D ≫ v.1) (fst U D ≫ j)
  -- the tangent points of the zero section lie where the generator is
  have hw : along w n = 1 := by
    have hpre : w.left ⁻¹ᵁ O = ⊤ := by
      rw [preimage_eq_of_forall_exists_comp_eq (f' := fst U D ≫ j ≫ zeroSection A B) (fun y => ?_)]
      · exact top_le_iff.1 fun y _ => hWO (hj _)
      · obtain ⟨Z, z, hy, hz⟩ := exists_point_comp_tangent_eq_one (snd U D) v y
        refine ⟨Z, z, hy, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
        · simp [w, zeroSection, hz, ← Hom.one_def, MonObj.comp_one]
        · simp [w, zeroSection]
    have hgen := he.pullbackSection w.left hN.isQuasicoherent
    obtain ⟨z, hz⟩ : ∃ z : Γ((Scheme.Modules.pullback w.left).obj N, ⊤),
        Scheme.Modules.IsGenerator _ z := hpre ▸ ⟨_, hgen⟩
    obtain ⟨φ, -⟩ := hz.exists_iso_unit
    exact mk_eq_one_iff.2 ⟨φ⟩
  have hb : lift (snd (A ⊗ U) D ≫ v.1) (fst (A ⊗ U) D ≫ snd A U ≫ j) = (snd A U ▷ D) ≫ w := by
    ext1 <;> simp [w]
  have hf : tangentTranslate (snd (A ⊗ U) D) v (fst (A ⊗ U) D) ≫ A ◁ j =
      lift ((fst (A ⊗ U) D ≫ fst A U) * (snd (A ⊗ U) D ≫ v.1))
        (fst (A ⊗ U) D ≫ snd A U ≫ j) := by
    ext1 <;> simp [tangentTranslate]
  have hg : fst (A ⊗ U) D ≫ A ◁ j =
      lift (fst (A ⊗ U) D ≫ fst A U) (fst (A ⊗ U) D ≫ snd A U ≫ j) := by
    ext1 <;> simp
  refine mk_eq_mk_iff.1 (show along _ (along (A ◁ j) n) = along _ (along (A ◁ j) n) from ?_)
  rw [along_along, along_along, hf, hg, along_mul_of_isPicZero hN hP, hb, ← along_along, hw,
    along_one, _root_.mul_one]

/-- **The inverse.**  Pulled back along a change of the base, a rigidified bundle in `Pic⁰` is
inverse to its inverse image under the inverse of `A`. -/
theorem nonempty_tensorObj_pullback_inv (hN : Scheme.Modules.IsInvertible N)
    (hzero : Nonempty ((Scheme.Modules.pullback (zeroSection A B).left).obj N ≅
      SheafOfModules.unit B.left.ringCatSheaf))
    (hP : IsPicZero A N) (j : U ⟶ B) :
    Nonempty (Scheme.Modules.tensorObj ((Scheme.Modules.pullback (A ◁ j).left).obj N)
        ((Scheme.Modules.pullback (ι[A] ▷ U).left).obj
          ((Scheme.Modules.pullback (A ◁ j).left).obj N)) ≅
      SheafOfModules.unit (A ⊗ U).left.ringCatSheaf) := by
  let n := mk N hN
  have hn : along (zeroSection A B) n = 1 := mk_eq_one_iff.2 hzero
  refine mk_eq_one_iff.1
    (show along (A ◁ j) n * along (ι[A] ▷ U) (along (A ◁ j) n) = 1 from ?_)
  have e₁ : A ◁ j = lift (fst A U) (snd A U ≫ j) := by ext1 <;> simp
  have e₂ : (ι[A] ▷ U) ≫ A ◁ j = lift (fst A U)⁻¹ (snd A U ≫ j) := by
    ext1 <;> simp [Hom.inv_def]
  have e₃ : lift (1 : A ⊗ U ⟶ A) (snd A U ≫ j) = (snd A U ≫ j) ≫ zeroSection A B := by
    ext1 <;> simp [zeroSection, ← Hom.one_def, MonObj.comp_one]
  rw [along_along, e₂, e₁, ← along_mul_of_isPicZero hN hP, _root_.mul_inv_cancel, e₃,
    ← along_along, hn, along_one]

end ClassicalLanglands

end
