import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunBundle
import Canon.Lemmas.ClassicalLanglands.SquareRoot.InducedProductSections
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Values of equivariant sections at rational points

A section of an associated bundle has a value at each rational point of the torsor, and its
values at `p` and at `p g` differ by the action of `g` on the representation. The values of a frame
form a basis of the representation.

## Main statements

* `ClassicalLanglands.evalSection_eq_pointOp`.
* `ClassicalLanglands.exists_basis_evalSection`.
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace TensorProduct AlgebraicGeometry WithConv

namespace ClassicalLanglands

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- The action of a rational point of the group on a representation. -/
def pointOp (V : FDComod.{u, u} k H) (g : WithConv (H →ₐ[k] k)) : V →ₗ[k] V :=
  (TensorProduct.rid k V).toLinearMap ∘ₗ g.ofConv.toLinearMap.lTensor V ∘ₗ V.coact

/-- The value at a rational point of the functions on an open containing it. -/
def functionEval {Z : Scheme.{u}} {z : Z ⟶ Spec (.of k)} (W : Z.Opens) (x : Spec (.of k) ⟶ Z)
    (hx : x ≫ z = Spec.map (CommRingCat.ofHom (algebraMap k k))) (hW : ⊤ ≤ x ⁻¹ᵁ W) :
    overSections z W →ₐ[k] k :=
  (AlgEquiv.ofBijective (toSpecSections (k := k) k) bijective_toSpecSections).symm.toAlgHom.comp
    (overMap x hx hW)

theorem toSpecSections_functionEval {Z : Scheme.{u}} {z : Z ⟶ Spec (.of k)} (W : Z.Opens)
    (x : Spec (.of k) ⟶ Z) (hx : x ≫ z = Spec.map (CommRingCat.ofHom (algebraMap k k)))
    (hW : ⊤ ≤ x ⁻¹ᵁ W) (a : overSections z W) :
    toSpecSections k (functionEval W x hx hW a) = overMap x hx hW a :=
  (AlgEquiv.ofBijective (toSpecSections (k := k) k) bijective_toSpecSections).apply_symm_apply _

/-- Values are compatible with pullback of functions. -/
theorem functionEval_overMap {Z Z' : Scheme.{u}} {z : Z ⟶ Spec (.of k)} {z' : Z' ⟶ Spec (.of k)}
    {W : Z.Opens} {W' : Z'.Opens} (q : Z' ⟶ Z) (hq : q ≫ z = z') (e : W' ≤ q ⁻¹ᵁ W)
    (x : Spec (.of k) ⟶ Z') (hx : x ≫ z' = Spec.map (CommRingCat.ofHom (algebraMap k k)))
    (hW' : ⊤ ≤ x ⁻¹ᵁ W') {y : Spec (.of k) ⟶ Z} (hxy : x ≫ q = y)
    (hy : y ≫ z = Spec.map (CommRingCat.ofHom (algebraMap k k))) (hW : ⊤ ≤ y ⁻¹ᵁ W)
    (a : overSections z W) :
    functionEval W' x hx hW' (overMap q hq e a) = functionEval W y hy hW a := by
  refine (bijective_toSpecSections (k := k) (H := k)).1 ?_
  refine (toSpecSections_functionEval W' x hx hW' _).trans ?_
  refine Eq.trans ?_ (toSpecSections_functionEval W y hy hW a).symm
  exact (overMap_comp q hq x hx e hW' a).trans (overMap_congr hxy _ hy _ hW a)

/-- The value of a coordinate function is the coordinate. -/
theorem functionEval_toSpecSections (g : WithConv (H →ₐ[k] k))
    (hg : Spec.map (CommRingCat.ofHom g.ofConv.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k H)) =
        Spec.map (CommRingCat.ofHom (algebraMap k k))) (b : H) :
    functionEval (z := Spec.map (CommRingCat.ofHom (algebraMap k H))) ⊤
      (Spec.map (CommRingCat.ofHom g.ofConv.toRingHom)) hg le_rfl (toSpecSections H b) =
        g.ofConv b := by
  refine (bijective_toSpecSections (k := k) (H := k)).1 ?_
  exact (toSpecSections_functionEval _ _ hg le_rfl _).trans (toSpecSections_map g.ofConv hg b)

variable {Y P : Scheme.{u}} (f : Y ⟶ Spec (.of k)) (π : P ⟶ Y)
  (α : pullback (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⟶ P)
  (hα : α ≫ π = pullback.fst _ _ ≫ π)

/-- The value at a rational point of the functions on `P`. -/
def pointEval (σ : Spec (.of k) ⟶ P)
    (hσ : σ ≫ π ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k k))) :
    totalSections f π ⊤ →ₐ[k] k :=
  functionEval (π ⁻¹ᵁ ⊤) σ hσ (fun _ _ => trivial)

variable (V : FDComod.{u, u} k H)

/-- The value of a `V`-valued function at a rational point. -/
def evalSection (σ : Spec (.of k) ⟶ P)
    (hσ : σ ≫ π ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k k))) :
    totalSections f π ⊤ ⊗[k] V →ₗ[k] V :=
  (TensorProduct.lid k V).toLinearMap ∘ₗ (pointEval f π σ hσ).toLinearMap.rTensor V

theorem evalSection_smul (σ : Spec (.of k) ⟶ P)
    (hσ : σ ≫ π ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k k))) (a : totalSections f π ⊤)
    (s : totalSections f π ⊤ ⊗[k] V) :
    evalSection f π V σ hσ (a • s) = pointEval f π σ hσ a • evalSection f π V σ hσ s := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul b v => simp [evalSection, TensorProduct.smul_tmul', mul_smul]
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

variable (σ : Spec (.of k) ⟶ P)
  (hσ : σ ≫ π ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k k))) (g : WithConv (H →ₐ[k] k))

include hα hσ in
/-- The translate of a rational point is one. -/
theorem translatePoint_over :
    (productPoint f π σ hσ g ≫ α) ≫ π ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap k k)) := by
  rw [Category.assoc, reassoc_of% hα, productPoint_fst_assoc, hσ]

include hσ in
theorem productPoint_over :
    productPoint f π σ hσ g ≫ pullback.fst _ _ ≫ π ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap k k)) := by
  rw [productPoint_fst_assoc, hσ]

/-- The value at the pair of a rational point and `g` of the functions on `P × G`. -/
def productEval : productSections (H := H) f π ⊤ →ₐ[k] k :=
  functionEval (pullback.fst (π ≫ f) _ ⁻¹ᵁ (π ⁻¹ᵁ ⊤)) (productPoint f π σ hσ g)
    (productPoint_over f π σ hσ g) (by simp)

theorem productEval_projMap (a : totalSections f π ⊤) :
    productEval f π σ hσ g (projMap f π ⊤ a) = pointEval f π σ hσ a :=
  functionEval_overMap _ _ _ _ _ _ (productPoint_fst f π σ hσ g) hσ _ a

theorem productEval_actMap (a : totalSections f π ⊤) :
    productEval f π σ hσ g (actMap f π α hα ⊤ a) = pointEval f π (productPoint f π σ hσ g ≫ α)
      (translatePoint_over f π α hα σ hσ g) a :=
  functionEval_overMap _ _ _ _ _ _ rfl (translatePoint_over f π α hα σ hσ g) _ a

theorem productEval_groupMap (b : H) :
    productEval f π σ hσ g (groupMap f π ⊤ b) = g.ofConv b := by
  have h : Spec.map (CommRingCat.ofHom g.ofConv.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k H)) =
        Spec.map (CommRingCat.ofHom (algebraMap k k)) := by
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext g.ofConv.comp_algebraMap)
  exact (functionEval_overMap _ pullback.condition.symm _ _ (productPoint_over f π σ hσ g) _
    (productPoint_snd f π σ hσ g) h le_rfl (toSpecSections H b)).trans
    (functionEval_toSpecSections g h b)

/-- The value of a `V`-valued function on `P × G` at the pair of a rational point and `g`. -/
def evalProduct : productSections (H := H) f π ⊤ ⊗[k] V →ₗ[k] V :=
  (TensorProduct.lid k V).toLinearMap ∘ₗ (productEval f π σ hσ g).toLinearMap.rTensor V

theorem evalProduct_constTwist (z : totalSections f π ⊤ ⊗[k] V) :
    evalProduct f π V σ hσ g (constTwist f π V ⊤ z) = evalSection f π V σ hσ z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a v => simp [evalProduct, constTwist, evalSection, productEval_projMap]
  | add a b ha hb => simp only [map_add, ha, hb]

theorem evalProduct_smul (c : productSections (H := H) f π ⊤)
    (z : productSections (H := H) f π ⊤ ⊗[k] V) :
    evalProduct f π V σ hσ g (c • z) = productEval f π σ hσ g c • evalProduct f π V σ hσ g z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a v => simp [evalProduct, TensorProduct.smul_tmul', mul_smul]
  | add a b ha hb => simp only [smul_add, map_add, ha, hb]

theorem evalProduct_evalCoact (v : V) :
    evalProduct f π V σ hσ g (evalCoact f π V ⊤ v) = pointOp V g v := by
  have : ∀ z : V ⊗[k] H, evalProduct f π V σ hσ g (TensorProduct.comm k V _
      ((groupMap f π ⊤).toLinearMap.lTensor V z)) =
        TensorProduct.rid k V (g.ofConv.toLinearMap.lTensor V z) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul w b => simp [evalProduct, productEval_groupMap]
    | add a b ha hb => simp only [map_add, ha, hb]
  exact this (V.coact v)

theorem evalProduct_actTwist (z : totalSections f π ⊤ ⊗[k] V) :
    evalProduct f π V σ hσ g (actTwist f π α hα V ⊤ z) = pointOp V g
      (evalSection f π V (productPoint f π σ hσ g ≫ α)
        (translatePoint_over f π α hα σ hσ g) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a v =>
    rw [actTwist_tmul, evalProduct_smul, evalProduct_evalCoact, productEval_actMap f π α hα]
    simp [evalSection]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- An equivariant function takes at `p` the value `g` times its value at `p g`. -/
theorem evalSection_eq_pointOp (s : equivariantSections f π α hα V ⊤) :
    evalSection f π V σ hσ s.1 = pointOp V g
      (evalSection f π V (productPoint f π σ hσ g ≫ α)
        (translatePoint_over f π α hα σ hσ g) s.1) :=
  (evalProduct_constTwist f π V σ hσ g s.1).symm.trans
    ((congrArg (evalProduct f π V σ hσ g)
      (show constTwist f π V ⊤ s.1 = _ from s.2)).trans (evalProduct_actTwist f π α hα V σ hσ g s.1))

/-- The values of a spanning family at a rational point form a basis. -/
theorem exists_basis_evalSection (e : Fin (Module.finrank k V) → equivariantSections f π α hα V ⊤)
    (he : Submodule.span (totalSections f π ⊤) (Set.range fun i => (e i).1) = ⊤) :
    ∃ b : Module.Basis (Fin (Module.finrank k V)) k V,
      ∀ i, b i = evalSection f π V σ hσ (e i).1 := by
  let v := fun i => evalSection f π V σ hσ (e i).1
  have h : ⊤ ≤ Submodule.span k (Set.range v) := fun w _ => by
    have key : ∀ z ∈ Submodule.span (totalSections f π ⊤) (Set.range fun i => (e i).1),
        evalSection f π V σ hσ z ∈ Submodule.span k (Set.range v) := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨i, rfl⟩ := hz
        exact Submodule.subset_span ⟨i, rfl⟩
      | zero => simp
      | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
      | smul c a _ ha => rw [evalSection_smul]; exact Submodule.smul_mem _ _ ha
    simpa [evalSection] using key (1 ⊗ₜ w) (he.symm ▸ Submodule.mem_top)
  exact ⟨basisOfTopLeSpanOfCardEqFinrank v h (Fintype.card_fin _),
    fun i => congrFun (coe_basisOfTopLeSpanOfCardEqFinrank v h _) i⟩

/-- Pulling back functions moves the point of evaluation. -/
theorem evalSection_pullback {P₁ Y₁ : Scheme.{u}} (f₁ : Y₁ ⟶ Spec (.of k)) (π₁ : P₁ ⟶ Y₁)
    (t : Y₁ ⟶ Y) (ht : t ≫ f = f₁) (q : P₁ ⟶ P) (hq : q ≫ π = π₁ ≫ t) (τ : Spec (.of k) ⟶ P₁)
    (hτ : τ ≫ π₁ ≫ f₁ = Spec.map (CommRingCat.ofHom (algebraMap k k))) (e : τ ≫ q = σ)
    (s : totalSections f π ⊤ ⊗[k] V) :
    evalSection f₁ π₁ V τ hτ
        ((totalPullback f f₁ π π₁ t ht q hq ⊤).toLinearMap.rTensor V s) =
      evalSection f π V σ hσ s := by
  have h : ∀ a, pointEval f₁ π₁ τ hτ (totalPullback f f₁ π π₁ t ht q hq ⊤ a) =
      pointEval f π σ hσ a := fun a => by
    exact functionEval_overMap _ _ _ _ hτ _ e hσ _ a
  induction s using TensorProduct.induction_on with
  | zero =>
    rw [map_zero, map_zero]
    exact map_zero (evalSection f₁ π₁ V τ hτ)
  | tmul a v => exact congrArg (· • v) (h a)
  | add a b ha hb =>
    rw [map_add, map_add]
    exact (map_add (evalSection f₁ π₁ V τ hτ) _ _).trans (congrArg₂ (· + ·) ha hb)

end ClassicalLanglands
