/-
The braiding morphisms of the R-matrix of Rep_q(G), and their naturality.
-/
import Canon.ChainFactorization.RMatrix
import Canon.Lemmas.QuantumGroup.LusztigRep.Pivotal
import Canon.Lemmas.QuantumGroup.LusztigRep.QuasiBraiding
import Canon.Lemmas.QuantumGroup.LusztigRep.QuasiBraidingHom

/-!
# The R-matrix of `Rep_q(G)` at every unit gives morphisms

* `ChainFactorization.exists_braiding`: the R-matrix followed by the exchange is a morphism, also
  at roots of unity.
* `ChainFactorization.rMatrix_natural`: the R-matrix commutes with morphisms.
* `ChainFactorization.exists_endo_twistSqInv`: `θ⁻²` is an endomorphism in `Rep_q(G)`, and
  `ChainFactorization.rMatrixOp_comm_rTensor_twistSqInv`: it commutes with `R₂₁` on a factor.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup

universe u

noncomputable section

namespace ChainFactorization

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}

open scoped CategoryTheory.MonoidalCategory in
/-- The mate of a pairing `X ⊗ B ⟶ 𝟙`, paired with `B`, gives it back. -/
theorem mate_whiskerRight_evaluation {C : Type*} [Category C] [MonoidalCategory C] {X B B' : C}
    [ExactPairing B B'] (m : X ⊗ B ⟶ 𝟙_ C) :
    ((ρ_ X).inv ≫ X ◁ η_ B B' ≫ (α_ X B B').inv ≫ m ▷ B' ≫ (λ_ B').hom) ▷ B ≫ ε_ B B' = m := by
  calc _ = 𝟙 _ ⊗≫ X ◁ (η_ B B' ▷ B) ⊗≫ (m ▷ (B' ⊗ B) ≫ 𝟙_ C ◁ ε_ B B') ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (η_ B B' ▷ B ⊗≫ B ◁ ε_ B B') ⊗≫ m := by
        rw [← whisker_exchange]; monoidal
    _ = m := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

variable (D : RibbonDatum G k q)

/-- **The R-matrix followed by the exchange is a morphism** `V ⊗ W ⟶ W ⊗ V`, at every unit. -/
theorem exists_braiding (V W : FreeLusztigRep G k q) :
    ∃ c : V ⊗ W ⟶ W ⊗ V,
      c.hom.1 = (TensorProduct.comm k V.obj.V W.obj.V).toLinearMap ∘ₗ rMatrix D V W := by
  refine FreeLusztigRep.exists_hom_of_isLusztigBraidingInvAt (D := D) isQuasiRMatrix_quasiFamily
    fun x y v w hv hw => ?_
  change TensorProduct.comm k V.obj.V W.obj.V
    (quasiOperator V W (diagonalOperator _ V W (w ⊗ₜ[k] v))) = _
  rw [diagonalOperator_tmul _ V W hw hv, map_smul, map_smul, quasiOperator_eq_conj,
    LinearEquiv.conjAlgEquiv_apply_apply, TensorProduct.comm_comm, TensorProduct.comm_symm,
    TensorProduct.comm_tmul,
    FreeLusztigRep.finsum_flipAction_apply W V isQuasiRMatrix_quasiFamily]
  congr 3
  exact congrArg (D.qRoot ^ ·) (D.form_symm y x)

variable {D}

/-- The action of the tensor square commutes with morphisms. -/
theorem map_comp_legAction {V V' W W' : FreeLusztigRep G k q} (f : V ⟶ V') (g : W ⟶ W')
    (t : RestrictedUq (RootDatum.rootLattice G.cartan) k q ⊗[k]
      RestrictedUq (RootDatum.rootLattice G.cartan) k q) :
    TensorProduct.map f.hom.1 g.hom.1 ∘ₗ legAction V.obj W.obj t =
      legAction V'.obj W'.obj t ∘ₗ TensorProduct.map f.hom.1 g.hom.1 := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    refine TensorProduct.ext' fun v w => ?_
    change f.hom.1 (V.obj.ρ _ v) ⊗ₜ[k] g.hom.1 (W.obj.ρ _ w) =
      V'.obj.ρ _ (f.hom.1 v) ⊗ₜ[k] W'.obj.ρ _ (g.hom.1 w)
    congr 1
    · exact LinearMap.congr_fun (f.hom.2.1 _) v
    · exact LinearMap.congr_fun (g.hom.2.1 _) w
  | add s t hs ht => rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hs, ht]

/-- **The R-matrix commutes with morphisms.** -/
theorem rMatrix_natural {V V' W W' : FreeLusztigRep G k q} (f : V ⟶ V') (g : W ⟶ W') :
    TensorProduct.map f.hom.1 g.hom.1 ∘ₗ rMatrix D V W =
      rMatrix D V' W' ∘ₗ TensorProduct.map f.hom.1 g.hom.1 := by
  classical
  have hΘ := isQuasiRMatrix_quasiFamily (G := G) (k := k) (q := q)
  have hfin : ∀ A B : FreeLusztigRep G k q,
      (fun ν => legAction A.obj B.obj (quasiFamily G q ν)).HasFiniteSupport := fun A B => by
    refine (FreeLusztigRep.hasFiniteSupport_flipAction B A hΘ).subset fun ν hν h0 => hν ?_
    exact (legAction_eq_conj _ _ _).trans ((congrArg _ h0).trans (map_zero _))
  refine tensor_ext_homogeneous fun x v hv y w hw => ?_
  simp only [rMatrix, LinearMap.comp_apply, Module.End.mul_apply, diagonalOperator_tmul _ V W hv hw,
    TensorProduct.map_tmul, diagonalOperator_tmul _ V' W' (f.hom.2.2 x v hv) (g.hom.2.2 y w hw),
    map_smul]
  congr 1
  rw [quasiOperator, quasiOperator]
  let t : V.obj.V ⊗[k] W.obj.V := v ⊗ₜ[k] w
  have h1 : (∑ᶠ ν, legAction V.obj W.obj (quasiFamily G q ν)) t =
      ∑ᶠ ν, legAction V.obj W.obj (quasiFamily G q ν) t :=
    map_finsum (LinearMap.applyₗ (R := k) t) (hfin V W)
  have h2 : (∑ᶠ ν, legAction V'.obj W'.obj (quasiFamily G q ν))
      (TensorProduct.map f.hom.1 g.hom.1 t) =
      ∑ᶠ ν, legAction V'.obj W'.obj (quasiFamily G q ν) (TensorProduct.map f.hom.1 g.hom.1 t) :=
    map_finsum (LinearMap.applyₗ (R := k) (TensorProduct.map f.hom.1 g.hom.1 t)) (hfin V' W')
  rw [h1, map_finsum _ ((hfin V W).subset fun ν hν h0 => hν (by simp_all))]
  refine Eq.trans (finsum_congr fun ν => ?_) h2.symm
  exact LinearMap.congr_fun (map_comp_legAction f g _) t

/-- `R₂₁` commutes with morphisms. -/
theorem rMatrixOp_natural {V V' W W' : FreeLusztigRep G k q} (f : V ⟶ V') (g : W ⟶ W') :
    TensorProduct.map f.hom.1 g.hom.1 ∘ₗ rMatrixOp D V W =
      rMatrixOp D V' W' ∘ₗ TensorProduct.map f.hom.1 g.hom.1 := by
  refine LinearMap.ext fun t => ?_
  simp only [rMatrixOp, LinearMap.comp_apply, LinearEquiv.coe_coe]
  have h := LinearMap.congr_fun (rMatrix_natural (D := D) g f)
    (TensorProduct.comm k V.obj.V W.obj.V t)
  simp only [LinearMap.comp_apply, TensorProduct.map_comm] at h
  rw [TensorProduct.map_comm, h]

variable (D)

/-- **`θ⁻²` is an endomorphism** in `Rep_q(G)`. -/
theorem exists_endo_twistSqInv (V : FreeLusztigRep G k q) :
    ∃ f : V ⟶ V, f.hom.1 = twistSqInv D V := by
  classical
  have : Module.Finite k V.obj.V := V.property.1
  have : Module.Free k V.obj.V := V.property.2
  obtain ⟨c, hc⟩ := exists_braiding D V (Vᘁ : FreeLusztigRep G k q)
  let m := c ≫ ε_ V (Vᘁ : FreeLusztigRep G k q)
  let d : V ⟶ ((Vᘁ : FreeLusztigRep G k q)ᘁ : FreeLusztigRep G k q) :=
    (ρ_ V).inv ≫
      V ◁ η_ (Vᘁ : FreeLusztigRep G k q) ((Vᘁ : FreeLusztigRep G k q)ᘁ : FreeLusztigRep G k q) ≫
      (α_ V _ _).inv ≫ m ▷ ((Vᘁ : FreeLusztigRep G k q)ᘁ : FreeLusztigRep G k q) ≫ (λ_ _).hom
  have hd : ∀ v, d.hom.1 v = Module.evalEquiv k V.obj.V (drinfeldOperator D V v) := fun v =>
    LinearMap.ext fun (f : Module.Dual k V.obj.V) => by
    refine (congrArg (fun u : V ⊗ (Vᘁ : FreeLusztigRep G k q) ⟶ 𝟙_ (FreeLusztigRep G k q) =>
      u.hom.1 (v ⊗ₜ[k] f)) (mate_whiskerRight_evaluation
        (B' := ((Vᘁ : FreeLusztigRep G k q)ᘁ : FreeLusztigRep G k q)) m)).trans ?_
    change m.hom.1 (v ⊗ₜ[k] f) = f (drinfeldOperator D V v)
    rw [drinfeldOperator, LinearMap.comp_apply, LinearEquiv.coe_coe]
    refine Eq.trans ?_ (Module.apply_evalEquiv_symm_apply k V.obj.V f _).symm
    change (ε_ V (Vᘁ : FreeLusztigRep G k q)).hom.1 (c.hom.1 (v ⊗ₜ[k] f)) = _
    rw [hc]
    rfl
  let p := FreeLusztigRep.pivotalIso (k := k) (q := q) (0 : Λ →+ ZMod 2) (fun _ => rfl) V
  let u := d ≫ p.inv
  refine ⟨u ≫ u, ?_⟩
  have hK : ∀ y, ∀ w ∈ V.obj.weight y, (∑ᶠ x : Λ, (((D.bicharacter x G.twoRho)⁻¹ : kˣ) : k) •
      V.obj.proj x) w = (((D.bicharacter y G.twoRho)⁻¹ : kˣ) : k) • w := by
    intro y w hw
    obtain ⟨S, hS⟩ := V.obj.exists_finset_weight
    have hsupp : (Function.support fun x : Λ =>
        (((D.bicharacter x G.twoRho)⁻¹ : kˣ) : k) • V.obj.proj x) ⊆ ↑(insert y S) := by
      intro x hx
      by_contra hxS
      refine hx ?_
      dsimp only
      rw [V.obj.linearMap_ext_of_finset (f := V.obj.proj x) (g := 0) hS fun z hz w' hw' =>
        V.obj.proj_of_mem_of_ne hw' fun e => hxS (Finset.mem_insert_of_mem (e ▸ hz)), smul_zero]
    rw [finsum_eq_sum_of_support_subset _ hsupp, LinearMap.sum_apply,
      Finset.sum_eq_single y (fun x _ hx => by
        rw [LinearMap.smul_apply, V.obj.proj_of_mem_of_ne hw hx.symm, smul_zero])
        (fun hy => absurd (Finset.mem_insert_self y S) hy), LinearMap.smul_apply,
      V.obj.proj_of_mem hw]
  have hp : ∀ w, Module.evalEquiv k V.obj.V w =
      p.hom.hom.1 ((∑ᶠ x : Λ, (((D.bicharacter x G.twoRho)⁻¹ : kˣ) : k) • V.obj.proj x) w) :=
    fun w => LinearMap.congr_fun (V.obj.linearMap_ext
      (f := (Module.evalEquiv k V.obj.V).toLinearMap)
      (g := p.hom.hom.1 ∘ₗ ∑ᶠ x : Λ, (((D.bicharacter x G.twoRho)⁻¹ : kˣ) : k) • V.obj.proj x)
      fun y w hw => LinearMap.ext fun (f : Module.Dual k V.obj.V) => by
        change f w = (show Module.Dual k (Module.Dual k V.obj.V) from p.hom.hom.1
          ((∑ᶠ x : Λ, (((D.bicharacter x G.twoRho)⁻¹ : kˣ) : k) • V.obj.proj x) w)) f
        rw [hK y w hw]
        refine Eq.trans ?_ (FreeLusztigRep.pivotalIso_hom_apply _ _ V _ f).symm
        rw [map_smul, V.obj.pivot_apply_of_mem _ hw, smul_smul,
          show G.pivotUnit q 0 y = D.bicharacter y G.twoRho by
            rw [ReductiveDatum.pivotUnit, ReductiveDatum.zpow_twoRhoCoweight D.qRoot_zpow
              D.form_root]
            simp [weightSign, RibbonDatum.bicharacter, ReductiveDatum.twoRho],
          Units.inv_mul, one_smul]) w
  have hu : ∀ v, u.hom.1 v =
      (∑ᶠ x : Λ, (((D.bicharacter x G.twoRho)⁻¹ : kˣ) : k) • V.obj.proj x)
        (drinfeldOperator D V v) := fun v => by
    change p.inv.hom.1 (d.hom.1 v) = _
    rw [hd, hp]
    exact congrArg (fun f : V ⟶ V => f.hom.1 _) p.hom_inv_id
  refine LinearMap.ext fun v => ?_
  change u.hom.1 (u.hom.1 v) = _
  rw [hu, hu]
  rfl

/-- `θ⁻²` on the first factor commutes with `R₂₁`. -/
theorem rMatrixOp_comm_rTensor_twistSqInv (V W : FreeLusztigRep G k q) :
    Commute ((twistSqInv D V).rTensor W.obj.V) (rMatrixOp D V W) := by
  obtain ⟨f, hf⟩ := exists_endo_twistSqInv D V
  have h := rMatrixOp_natural (D := D) f (𝟙 W)
  rw [hf] at h
  exact h

end ChainFactorization

end
