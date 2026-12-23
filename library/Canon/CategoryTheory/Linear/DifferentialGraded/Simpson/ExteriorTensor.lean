import Canon.CategoryTheory.Linear.DifferentialGraded.Simpson
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Tactic.Module

universe w v u

namespace CategoryTheory.DGCategory
open TensorProduct

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [DGCategory k C]

variable (C) in
/-- The objects `U ⊠ U'` of the exterior tensor square `V ⊠ V`: a type synonym of `C × C`.
See more: Simpson, Higgs bundles and local systems, p. 40, prose.
Catalogue: rt-con-deligne-tensor-product-categories. -/
def ExtTensorSquare : Type u := C × C

/-- On `Hom^i`, `gradedScale c` is multiplication by `c i`.
See more: Simpson, Higgs bundles and local systems, p. 40, prose.
Catalogue: rt-con-deligne-tensor-product-categories. -/
private theorem gradedScale_of_mem' (c : ℕ → k) {X Y : C} {i : ℕ} {f : X ⟶ Y}
    (hf : f ∈ homDeg X Y i) : gradedScale c X Y f = c i • f := by
  have h : (LinearEquiv.ofBijective (DirectSum.coeLinearMap (homDeg X Y)) (isInternal X Y)).symm f
      = DirectSum.lof k ℕ (fun i => homDeg X Y i) i ⟨f, hf⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    exact (by simp : DirectSum.coeLinearMap (homDeg X Y)
      (DirectSum.lof k ℕ (fun i => homDeg X Y i) i ⟨f, hf⟩) = f).symm
  simp [gradedScale, h]

/-- Induction over the homogeneous decomposition of a morphism.
See more: Simpson, Higgs bundles and local systems, p. 40, prose.
Catalogue: rt-con-deligne-tensor-product-categories. -/
private theorem homog_induction {X Y : C} {motive : (X ⟶ Y) → Prop}
    (mem : ∀ i, ∀ g ∈ homDeg X Y i, motive g) (zero : motive 0)
    (add : ∀ g g', motive g → motive g' → motive (g + g')) (f : X ⟶ Y) : motive f := by
  have hf : f ∈ ⨆ i, homDeg X Y i := by
    rw [(isInternal X Y).submodule_iSup_eq_top]; exact Submodule.mem_top
  exact Submodule.iSup_induction _ (motive := motive) hf mem zero add

/-- Koszul sign of the composition on homogeneous tensors.
See more: Simpson, Higgs bundles and local systems, p. 40, prose.
Catalogue: rt-con-deligne-tensor-product-categories. -/
private theorem comp_tmul {U U' V V' W W' : C} {i j : ℕ} {b : U ⟶ V} (b' : U' ⟶ V')
    (a : V ⟶ W) {a' : V' ⟶ W'} (hb : b ∈ homDeg U V j) (ha' : a' ∈ homDeg V' W' i) :
    extTensorComp U U' V V' W W' (b ⊗ₜ b') (a ⊗ₜ a') =
      (-1 : k) ^ (j * i) • ((b ≫ a) ⊗ₜ (b' ≫ a')) := by
  rcases Nat.even_or_odd j with hj | hj
  · simp [extTensorComp, gradedScale_of_mem' _ hb, hj, Even.mul_right hj i]
  · simp [extTensorComp, gradedScale_of_mem' _ hb, gradedScale_of_mem' _ ha',
      Nat.not_even_iff_odd.2 hj, pow_mul, Odd.neg_one_pow hj, TensorProduct.tmul_smul]

/-- The differential on homogeneous tensors.
See more: Simpson, Higgs bundles and local systems, p. 40, prose.
Catalogue: rt-con-deligne-tensor-product-categories. -/
private theorem d_tmul {U U' V V' : C} {i : ℕ} {a : U ⟶ V} (ha : a ∈ homDeg U V i)
    (a' : U' ⟶ V') :
    extTensorD U U' V V' (a ⊗ₜ a') = d U V a ⊗ₜ a' + (-1 : k) ^ i • (a ⊗ₜ d U' V' a') := by
  simp only [extTensorD, LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    gradedScale_of_mem' _ ha, TensorProduct.smul_tmul']

/-- `a ⊗ a'` with `a ∈ Hom^i`, `a' ∈ Hom^j` has degree `i + j`.
See more: Simpson, Higgs bundles and local systems, p. 40, prose.
Catalogue: rt-con-deligne-tensor-product-categories. -/
private theorem tmul_mem {U U' V V' : C} {i j : ℕ} {a : U ⟶ V} {a' : U' ⟶ V'}
    (ha : a ∈ homDeg U V i) (ha' : a' ∈ homDeg U' V' j) :
    a ⊗ₜ[k] a' ∈ extTensorHomDeg U U' V V' (i + j) :=
  Submodule.mem_iSup_of_mem (i, j)
    (Submodule.mem_iSup_of_mem rfl (Submodule.apply_mem_map₂ _ ha ha'))

/-- `d ∘ parity = - parity ∘ d`.
See more: Simpson, Higgs bundles and local systems, p. 40, prose.
Catalogue: rt-con-deligne-tensor-product-categories. -/
private theorem d_parity {X Y : C} (f : X ⟶ Y) :
    d X Y (parity X Y f) = -parity X Y (d X Y f) := by
  induction f using homog_induction with
  | mem i x hx =>
    rw [gradedScale_of_mem' _ hx, gradedScale_of_mem' _ (d_mem hx), map_smul, pow_succ]
    simp
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, neg_add]

/-- The projection `Σ_{i + j = n} π_i ⊗ π_j` onto the degree-`n` part.
See more: Simpson, Higgs bundles and local systems, p. 40, prose.
Catalogue: rt-con-deligne-tensor-product-categories. -/
private noncomputable def proj (U U' V V' : C) (n : ℕ) :
    ExtTensorHom k U U' V V' →ₗ[k] ExtTensorHom k U U' V V' :=
  ∑ p ∈ Finset.antidiagonal n,
    TensorProduct.map (gradedScale (fun m => if m = p.1 then 1 else 0) U V)
      (gradedScale (fun m => if m = p.2 then 1 else 0) U' V')

/-- The projection on homogeneous tensors.
See more: Simpson, Higgs bundles and local systems, p. 40, prose.
Catalogue: rt-con-deligne-tensor-product-categories. -/
private theorem proj_tmul {U U' V V' : C} {n i j : ℕ} {a : U ⟶ V} {a' : U' ⟶ V'}
    (ha : a ∈ homDeg U V i) (ha' : a' ∈ homDeg U' V' j) :
    proj U U' V V' n (a ⊗ₜ[k] a') = if i + j = n then a ⊗ₜ a' else 0 := by
  have h : ∀ p : ℕ × ℕ, ((if i = p.1 then (1 : k) else 0) • a) ⊗ₜ[k]
      ((if j = p.2 then (1 : k) else 0) • a') = if (i, j) = p then a ⊗ₜ a' else 0 := by
    rintro ⟨p1, p2⟩
    by_cases h1 : i = p1 <;> by_cases h2 : j = p2 <;> simp [h1, h2]
  simp only [proj, LinearMap.sum_apply, TensorProduct.map_tmul,
    gradedScale_of_mem' _ ha, gradedScale_of_mem' _ ha', h, Finset.sum_ite_eq,
    Finset.mem_antidiagonal]

/-- Objects and morphisms of `V ⊠ V`: `𝟙 = 𝟙 ⊗ 𝟙`, composition `extTensorComp`.
See more: Simpson, Higgs bundles and local systems, p. 40, prose.
Catalogue: rt-con-deligne-tensor-product-categories. -/
noncomputable instance ExtTensorSquare.instCategory : Category.{v} (ExtTensorSquare C) where
  Hom X Y := ExtTensorHom k X.1 X.2 Y.1 Y.2
  id X := 𝟙 X.1 ⊗ₜ 𝟙 X.2
  comp f g := extTensorComp _ _ _ _ _ _ f g
  id_comp {X Y} f := by
    induction f using TensorProduct.induction_on with
    | zero => simp
    | add f f' hf hf' => rw [map_add, hf, hf']
    | tmul a a' =>
      induction a' using homog_induction with
      | mem i a' ha' => rw [comp_tmul _ _ (id_mem _) ha']; simp
      | zero => simp
      | add g g' h h' => rw [tmul_add, map_add, h, h']
  comp_id {X Y} f := by
    induction f using TensorProduct.induction_on with
    | zero => simp
    | add f f' hf hf' => rw [map_add, LinearMap.add_apply, hf, hf']
    | tmul b b' =>
      induction b using homog_induction with
      | mem j b hb => rw [comp_tmul _ _ hb (id_mem _)]; simp
      | zero => simp
      | add g g' h h' => rw [add_tmul, map_add, LinearMap.add_apply, h, h']
  assoc {X Y Z T} f g h := by
    induction f using TensorProduct.induction_on with
    | zero => simp
    | add f f' hf hf' => simp only [map_add, LinearMap.add_apply, hf, hf']
    | tmul b b' =>
    induction g using TensorProduct.induction_on with
    | zero => simp
    | add g g' hg hg' => simp only [map_add, LinearMap.add_apply, hg, hg']
    | tmul a a' =>
    induction h using TensorProduct.induction_on with
    | zero => simp
    | add h h' hh hh' => simp only [map_add, hh, hh']
    | tmul c c' =>
    induction b using homog_induction with
    | zero => simp
    | add g g' h h' => simp only [add_tmul, map_add, LinearMap.add_apply, h, h']
    | mem j b hb =>
    induction a using homog_induction with
    | zero => simp
    | add g g' h h' => simp only [add_tmul, map_add, LinearMap.add_apply, h, h']
    | mem i a ha =>
    induction a' using homog_induction with
    | zero => simp
    | add g g' h h' => simp only [tmul_add, map_add, LinearMap.add_apply, h, h']
    | mem i' a' ha' =>
    induction c' using homog_induction with
    | zero => simp
    | add g g' h h' => simp only [tmul_add, map_add, h, h']
    | mem l c' hc' =>
    rw [comp_tmul b' a hb ha', map_smul, LinearMap.smul_apply,
      comp_tmul (b' ≫ a') c (comp_mem hb ha) hc', comp_tmul a' c ha hc', map_smul,
      comp_tmul b' (a ≫ c) hb (comp_mem ha' hc'), smul_smul, smul_smul, ← pow_add, ← pow_add,
      Category.assoc, Category.assoc]
    congr 2
    ring

/-- `V ⊠ V` is preadditive: Hom modules are the tensor products, composition is bilinear.
See more: Simpson, Higgs bundles and local systems, p. 40, prose.
Catalogue: rt-con-deligne-tensor-product-categories. -/
noncomputable instance ExtTensorSquare.instPreadditive : Preadditive (ExtTensorSquare C) where
  homGroup X Y := inferInstanceAs (AddCommGroup (ExtTensorHom k X.1 X.2 Y.1 Y.2))
  add_comp X Y Z f f' g :=
    LinearMap.congr_fun ((extTensorComp X.1 X.2 Y.1 Y.2 Z.1 Z.2).map_add f f') g
  comp_add X Y Z f g g' := (extTensorComp X.1 X.2 Y.1 Y.2 Z.1 Z.2 f).map_add g g'

/-- `V ⊠ V` is `k`-linear: composition is `k`-bilinear.
See more: Simpson, Higgs bundles and local systems, p. 40, prose.
Catalogue: rt-con-deligne-tensor-product-categories. -/
noncomputable instance ExtTensorSquare.instLinear : Linear k (ExtTensorSquare C) where
  homModule X Y := inferInstanceAs (Module k (ExtTensorHom k X.1 X.2 Y.1 Y.2))
  smul_comp X Y Z r f g :=
    LinearMap.congr_fun ((extTensorComp X.1 X.2 Y.1 Y.2 Z.1 Z.2).map_smul r f) g
  comp_smul X Y Z f r g := (extTensorComp X.1 X.2 Y.1 Y.2 Z.1 Z.2 f).map_smul r g

/-- The d.g.c. `V ⊠ V`: grading `extTensorHomDeg`, differential `extTensorD`.
See more: Simpson, Higgs bundles and local systems, p. 40, prose.
Catalogue: rt-con-deligne-tensor-product-categories. -/
noncomputable instance ExtTensorSquare.instDGCategory : DGCategory k (ExtTensorSquare C) where
  homDeg X Y n := extTensorHomDeg X.1 X.2 Y.1 Y.2 n
  isInternal X Y := by
    change DirectSum.IsInternal (fun n => extTensorHomDeg (k := k) X.1 X.2 Y.1 Y.2 n)
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    constructor
    · rw [iSupIndep_def]
      intro n
      rw [Submodule.disjoint_def]
      intro x hx hx'
      have h1 : extTensorHomDeg X.1 X.2 Y.1 Y.2 n ≤
          LinearMap.eqLocus (proj X.1 X.2 Y.1 Y.2 n) LinearMap.id :=
        iSup₂_le fun p hp => Submodule.map₂_le.2 fun a ha a' ha' => by
          rw [LinearMap.mem_eqLocus, TensorProduct.mk_apply, proj_tmul ha ha', if_pos hp,
            LinearMap.id_apply]
      have h2 : (⨆ (m : ℕ) (_ : m ≠ n), extTensorHomDeg X.1 X.2 Y.1 Y.2 m) ≤
          LinearMap.ker (proj X.1 X.2 Y.1 Y.2 n) :=
        iSup₂_le fun m hm => iSup₂_le fun p hp => Submodule.map₂_le.2 fun a ha a' ha' => by
          rw [LinearMap.mem_ker, TensorProduct.mk_apply, proj_tmul ha ha', if_neg (by omega)]
      have e1 := LinearMap.mem_eqLocus.1 (h1 hx)
      rw [LinearMap.id_apply, LinearMap.mem_ker.1 (h2 hx')] at e1
      exact e1.symm
    · rw [eq_top_iff]
      rintro x -
      induction x using TensorProduct.induction_on with
      | zero => exact zero_mem _
      | add x y hx hy => exact add_mem hx hy
      | tmul a a' =>
        induction a using homog_induction with
        | zero => rw [zero_tmul]; exact zero_mem _
        | add g g' h h' => rw [add_tmul]; exact add_mem h h'
        | mem i a ha =>
        induction a' using homog_induction with
        | zero => rw [tmul_zero]; exact zero_mem _
        | add g g' h h' => rw [tmul_add]; exact add_mem h h'
        | mem j a' ha' => exact Submodule.mem_iSup_of_mem (i + j) (tmul_mem (k := k) ha ha')
  id_mem X := by
    have h := tmul_mem (k := k) (id_mem X.1) (id_mem X.2)
    rw [add_zero] at h
    exact h
  comp_mem := by
    intro X Y Z i j f g hf hg
    have key : ∀ p : ℕ × ℕ, p.1 + p.2 = i → ∀ b ∈ homDeg X.1 Y.1 p.1,
        ∀ b' ∈ homDeg X.2 Y.2 p.2, extTensorHomDeg Y.1 Y.2 Z.1 Z.2 j ≤
          (extTensorHomDeg X.1 X.2 Z.1 Z.2 (i + j)).comap
            (extTensorComp X.1 X.2 Y.1 Y.2 Z.1 Z.2 (b ⊗ₜ b')) := by
      intro p hp b hb b' hb'
      refine iSup₂_le fun q hq => Submodule.map₂_le.2 fun a ha a' ha' => ?_
      rw [Submodule.mem_comap, TensorProduct.mk_apply, comp_tmul b' a hb ha']
      refine Submodule.smul_mem _ _ ?_
      have := tmul_mem (k := k) (comp_mem hb ha) (comp_mem hb' ha')
      rwa [show p.1 + q.1 + (p.2 + q.2) = i + j by omega] at this
    have : extTensorHomDeg X.1 X.2 Y.1 Y.2 i ≤ (extTensorHomDeg X.1 X.2 Z.1 Z.2 (i + j)).comap
        ((extTensorComp X.1 X.2 Y.1 Y.2 Z.1 Z.2).flip g) :=
      iSup₂_le fun p hp => Submodule.map₂_le.2 fun b hb b' hb' => key p hp b hb b' hb' hg
    exact this hf
  d X Y := extTensorD X.1 X.2 Y.1 Y.2
  d_mem := by
    intro X Y n x hx
    have : extTensorHomDeg X.1 X.2 Y.1 Y.2 n ≤
        (extTensorHomDeg X.1 X.2 Y.1 Y.2 (n + 1)).comap (extTensorD X.1 X.2 Y.1 Y.2) := by
      refine iSup₂_le fun p hp => Submodule.map₂_le.2 fun a ha a' ha' => ?_
      rw [Submodule.mem_comap, TensorProduct.mk_apply, d_tmul ha]
      refine add_mem ?_ (Submodule.smul_mem _ _ ?_)
      · have := tmul_mem (k := k) (d_mem ha) ha'
        rwa [show p.1 + 1 + p.2 = n + 1 by omega] at this
      · have := tmul_mem (k := k) ha (d_mem ha')
        rwa [show p.1 + (p.2 + 1) = n + 1 by omega] at this
    exact this hx
  d_d := by
    intro X Y x
    change extTensorD X.1 X.2 Y.1 Y.2 (extTensorD X.1 X.2 Y.1 Y.2 x) = 0
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a a' => simp [extTensorD, d_d, d_parity, TensorProduct.neg_tmul]
    | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  d_id X := by
    change extTensorD X.1 X.2 X.1 X.2 (𝟙 X.1 ⊗ₜ 𝟙 X.2) = 0
    simp [extTensorD, d_id]
  d_comp := by
    intro X Y Z i x y hy
    change extTensorD X.1 X.2 Z.1 Z.2 (extTensorComp _ _ _ _ _ _ x y) =
      extTensorComp _ _ _ _ _ _ x (extTensorD Y.1 Y.2 Z.1 Z.2 y) +
        (-1 : k) ^ i • extTensorComp _ _ _ _ _ _ (extTensorD X.1 X.2 Y.1 Y.2 x) y
    revert y
    change extTensorHomDeg Y.1 Y.2 Z.1 Z.2 i ≤ LinearMap.eqLocus
      (extTensorD X.1 X.2 Z.1 Z.2 ∘ₗ extTensorComp _ _ _ _ _ _ x)
      (extTensorComp _ _ _ _ _ _ x ∘ₗ extTensorD Y.1 Y.2 Z.1 Z.2 +
        (-1 : k) ^ i • extTensorComp _ _ _ _ _ _ (extTensorD X.1 X.2 Y.1 Y.2 x))
    refine iSup₂_le fun q hq => Submodule.map₂_le.2 fun a ha a' ha' => ?_
    rw [LinearMap.mem_eqLocus, TensorProduct.mk_apply, LinearMap.comp_apply,
      LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, ← hq]
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x x' hx hx' =>
      simp only [map_add, LinearMap.add_apply, smul_add, hx, hx']
      abel
    | tmul b b' =>
    induction b using homog_induction with
    | zero => simp
    | add g g' h h' =>
      simp only [add_tmul, map_add, LinearMap.add_apply, smul_add, h, h']
      abel
    | mem j b hb =>
    rw [comp_tmul b' a hb ha', map_smul, d_tmul (comp_mem hb ha), d_comp b ha, d_comp b' ha',
      d_tmul ha, map_add, map_smul, comp_tmul b' _ hb ha', comp_tmul b' a hb (d_mem ha'),
      d_tmul hb, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      comp_tmul b' a (d_mem hb) ha', comp_tmul _ a hb ha']
    by_cases hj : Even j <;> by_cases h1 : Even q.1 <;> by_cases h2 : Even q.2 <;>
      simp [neg_one_pow_eq_ite, Nat.even_add, Nat.even_mul, Nat.even_add_one, hj, h1, h2,
        add_tmul, tmul_add, smul_add, tmul_neg, neg_tmul] <;>
      abel

end CategoryTheory.DGCategory
