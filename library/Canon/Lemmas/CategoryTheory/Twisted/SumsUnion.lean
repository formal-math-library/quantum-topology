/-
The tensor product of formal direct sums.
-/
import Canon.Lemmas.CategoryTheory.Twisted.ClosedMorphisms
import Canon.Lemmas.CategoryTheory.Twisted.Sums

/-!
# Formal direct sums form a dg symmetric monoidal category

## Main results

* The formal direct sums of objects of a dg symmetric monoidal category are one, with
  `(⊕ Xᵢ) ⊗ (⊕ Yⱼ) = ⊕ Xᵢ ⊗ Yⱼ`.
-/

universe t w v u

noncomputable section

namespace CategoryTheory

open ChainDGCategory DGSymmetricMonoidalCategory
open scoped DirectSum

namespace Sums

variable {R : Type w} [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  [ChainDGCategory R C] [DGSymmetricMonoidalCategory R C] {Z Z' Z'' : C}
  {U U' U'' V V' V'' W W' : Sums.{t} R C}

/-- The tensor product of formal direct sums. -/
abbrev tensor (U V : Sums.{t} R C) : Sums.{t} R C :=
  ⟨U.ι × V.ι, fun i => tensorObj (U.obj i.1) (V.obj i.2)⟩

variable (U V) in
/-- The tensor product of rows. -/
def rowTensor : Row Z U →ₗ[R] Row Z' V →ₗ[R] Row (tensorObj Z Z') (U.tensor V) :=
  lift fun j => (lift fun l =>
    ((tensorHom (X := Z) (X' := U.obj j) (Y := Z') (Y' := V.obj l)).compr₂
      (single (U.tensor V) (j, l))).flip).flip

theorem rowTensor_single (j : U.ι) (a : Z ⟶ U.obj j) (l : V.ι) (b : Z' ⟶ V.obj l) :
    rowTensor U V (single U j a) (single V l b) = single (U.tensor V) (j, l) (tensorHom a b) := by
  rw [rowTensor, lift_single, LinearMap.flip_apply, lift_single]
  rfl

omit [ChainDGCategory R C] [DGSymmetricMonoidalCategory R C] in
/-- Bilinear maps on rows that agree on the morphisms to summands are equal. -/
theorem lift_ext₂ {M : Type*} [AddCommGroup M] [Module R M] {F G : Row Z U →ₗ[R] Row Z' V →ₗ[R] M}
    (h : ∀ j a l b, F (single U j a) (single V l b) = G (single U j a) (single V l b))
    (r : Row Z U) (s : Row Z' V) : F r s = G r s :=
  lift_ext (fun l b => lift_ext (F := F.flip (single V l b)) (G := G.flip (single V l b))
    (fun j a => h j a l b) r) s

theorem rowTensor_apply (r : Row Z U) (s : Row Z' V) (j : U.ι) (l : V.ι) :
    rowTensor U V r s (j, l) = tensorHom (r j) (s l) := by
  refine lift_ext₂ (F := (rowTensor U V).compr₂ (DirectSum.component R (U.ι × V.ι) _ (j, l)))
    (G := (tensorHom (X := Z) (X' := U.obj j) (Y := Z') (Y' := V.obj l)).compl₁₂
      (DirectSum.component R U.ι _ j) (DirectSum.component R V.ι _ l)) (fun j' a l' b => ?_) r s
  change rowTensor U V (single U j' a) (single V l' b) (j, l) =
    tensorHom (single U j' a j) (single V l' b l)
  rw [rowTensor_single]
  by_cases hj : j = j'
  · subst hj
    by_cases hl : l = l'
    · subst hl
      rw [single_apply_self (Y := U.tensor V), single_apply_self, single_apply_self]
    · rw [single_apply_of_ne (Y := U.tensor V) (fun h => hl (Prod.mk.inj h).2),
        single_apply_of_ne hl, map_zero]
  · rw [single_apply_of_ne (Y := U.tensor V) (fun h => hj (Prod.mk.inj h).1),
      single_apply_of_ne hj, map_zero, LinearMap.zero_apply]

theorem rowTensor_precomp {Y Y' : C} {a : Y ⟶ Z} (b : Y' ⟶ Z') {p q : ℤ} (r : Row Z U)
    {s : Row Z' V} (ha : a ∈ homDeg Y Z p) (hs : ∀ l, s l ∈ homDeg Z' (V.obj l) q) :
    precomp (U.tensor V) (tensorHom a b) (rowTensor U V r s) =
      (((p * q).negOnePow : ℤ) : R) • rowTensor U V (precomp U a r) (precomp V b s) :=
  row_ext fun ⟨j, l⟩ => by
    have h := tensorHom_comp (r j) b ha (hs l)
    rw [← negOnePow_smul_cast (R := R)] at h
    refine (precomp_apply _ _ _).trans ((congrArg _ (rowTensor_apply r s j l)).trans (h.trans ?_))
    exact congrArg _ (rowTensor_apply (precomp U a r) (precomp V b s) j l).symm

/-- The tensor product of matrices. -/
def matTensor (f : Mat U U') (g : Mat V V') : Mat (U.tensor V) (U'.tensor V') :=
  fun i => rowTensor U' V' (f i.1) (g i.2)

theorem mul_matTensor {p q : ℤ} {r : Row Z U} (s : Row Z' V) (f : Mat U U') {g : Mat V V'}
    (hr : ∀ j, r j ∈ homDeg Z (U.obj j) p) (hg : g ∈ matDeg V V' q) :
    mul (matTensor f g) (rowTensor U V r s) =
      (((p * q).negOnePow : ℤ) : R) • rowTensor U' V' (mul f r) (mul g s) := by
  refine row_induction (P := fun r => mul (matTensor f g) (rowTensor U V r s) =
      (((p * q).negOnePow : ℤ) : R) • rowTensor U' V' (mul f r) (mul g s)) hr (by simp)
    (fun r r' h h' => by simp only [map_add, LinearMap.add_apply, h, h', smul_add])
    fun j a ha => ?_
  refine lift_ext (F := mul (matTensor f g) ∘ₗ rowTensor U V (single U j a))
    (G := (((p * q).negOnePow : ℤ) : R) • rowTensor U' V' (mul f (single U j a)) ∘ₗ mul g)
    (fun l b => ?_) s
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, rowTensor_single, mul_single]
  exact (mul_single (X := U.tensor V) _ (j, l) _).trans (rowTensor_precomp b (f j) ha (hg l))

theorem rowD_rowTensor {p : ℤ} {r : Row Z U} (s : Row Z' V) (hr : ∀ j, r j ∈ homDeg Z (U.obj j) p) :
    rowD _ (U.tensor V) (rowTensor U V r s) = rowTensor U V (rowD Z U r) s +
      ((p.negOnePow : ℤ) : R) • rowTensor U V r (rowD Z' V s) :=
  row_ext fun ⟨j, l⟩ => by
    have h := d_tensorHom (s l) (hr j)
    rw [← negOnePow_smul_cast (R := R)] at h
    refine (rowD_apply _ _).trans ((congrArg _ (rowTensor_apply r s j l)).trans (h.trans ?_))
    exact congrArg₂ (fun a b => a + ((p.negOnePow : ℤ) : R) • b)
      (rowTensor_apply (rowD Z U r) s j l).symm (rowTensor_apply r (rowD Z' V s) j l).symm

theorem matTensor_mem {f : Mat U U'} {g : Mat V V'} {p q : ℤ} (hf : f ∈ matDeg U U' p)
    (hg : g ∈ matDeg V V' q) : matTensor f g ∈ matDeg (U.tensor V) (U'.tensor V') (p + q) :=
  fun i ⟨j, l⟩ => by
    have h := tensorHom_mem (hf i.1 j) (hg i.2 l)
    rwa [← rowTensor_apply (f i.1) (g i.2) j l] at h

theorem matTensor_mem_bounded {f : Mat U U'} {g : Mat V V'} (hf : f ∈ bounded U U')
    (hg : g ∈ bounded V V') : matTensor f g ∈ bounded (U.tensor V) (U'.tensor V') := by
  have h₀ (g : Mat V V') : matTensor (0 : Mat U U') g = 0 := funext fun i => by
    simp [matTensor]
  have h₀' (f : Mat U U') : matTensor f (0 : Mat V V') = 0 := funext fun i => by
    simp [matTensor]
  have h₁ (f f' : Mat U U') (g : Mat V V') :
      matTensor (f + f') g = matTensor f g + matTensor f' g := funext fun i => by simp [matTensor]
  have h₁' (f : Mat U U') (g g' : Mat V V') :
      matTensor f (g + g') = matTensor f g + matTensor f g' := funext fun i => by simp [matTensor]
  refine bounded_induction (P := fun f => matTensor f g ∈ bounded _ _) hf
    (by rw [h₀]; exact zero_mem _) (fun f f' h h' => by rw [h₁]; exact add_mem h h')
    fun p f hf => ?_
  exact bounded_induction (P := fun g => matTensor f g ∈ bounded _ _) hg
    (by rw [h₀']; exact zero_mem _) (fun g g' h h' => by rw [h₁']; exact add_mem h h')
    fun q g hg => matDeg_le_bounded _ (matTensor_mem hf hg)

/-- A matrix with one entry in each row. -/
def diag (σ : U.ι → V.ι) (φ : ∀ i, U.obj i ⟶ V.obj (σ i)) : Mat U V := fun i => single V (σ i) (φ i)

section Diag

omit [DGSymmetricMonoidalCategory R C]

theorem diag_mem {σ : U.ι → V.ι} {φ : ∀ i, U.obj i ⟶ V.obj (σ i)} {n : ℤ}
    (h : ∀ i, φ i ∈ homDeg _ _ n) : diag σ φ ∈ matDeg U V n := fun i j => by
  by_cases hj : j = σ i
  · subst hj
    rw [diag, single_apply_self]
    exact h i
  · rw [diag, single_apply_of_ne hj]
    exact zero_mem _

theorem rowD_diag {σ : U.ι → V.ι} {φ : ∀ i, U.obj i ⟶ V.obj (σ i)} (h : ∀ i, d _ _ (φ i) = 0)
    (i : U.ι) : rowD _ V (diag σ φ i) = 0 := by
  rw [diag, rowD_single, h, map_zero]

omit [ChainDGCategory R C] in
theorem mul_diag (σ : U.ι → V.ι) (φ : ∀ i, U.obj i ⟶ V.obj (σ i)) (i : U.ι) (a : Z ⟶ U.obj i) :
    mul (diag σ φ) (single U i a) = single V (σ i) (a ≫ φ i) := by
  rw [mul_single, diag, precomp_single]

end Diag

variable (U V W) in
/-- The associator of formal direct sums. -/
abbrev assoc : Mat ((U.tensor V).tensor W) (U.tensor (V.tensor W)) :=
  diag (U := (U.tensor V).tensor W) (V := U.tensor (V.tensor W)) (fun i => (i.1.1, i.1.2, i.2))
    fun _ => (associator _ _ _).hom

theorem mul_assoc (r : Row Z U) (s : Row Z' V) (t : Row Z'' W) :
    mul (assoc U V W) (rowTensor (U.tensor V) W (rowTensor U V r s) t) =
      precomp _ (associator Z Z' Z'').hom (rowTensor U (V.tensor W) r (rowTensor V W s t)) := by
  refine lift_ext (F := mul (assoc U V W) ∘ₗ rowTensor (U.tensor V) W (rowTensor U V r s))
    (G := precomp _ (associator Z Z' Z'').hom ∘ₗ rowTensor U (V.tensor W) r ∘ₗ rowTensor V W s)
    (fun n c => ?_) t
  refine lift_ext (F := mul (assoc U V W) ∘ₗ (rowTensor (U.tensor V) W).flip (single W n c) ∘ₗ
      rowTensor U V r)
    (G := precomp _ (associator Z Z' Z'').hom ∘ₗ rowTensor U (V.tensor W) r ∘ₗ
      (rowTensor V W).flip (single W n c)) (fun l b => ?_) s
  refine lift_ext (F := mul (assoc U V W) ∘ₗ (rowTensor (U.tensor V) W).flip (single W n c) ∘ₗ
      (rowTensor U V).flip (single V l b))
    (G := precomp _ (associator Z Z' Z'').hom ∘ₗ
      (rowTensor U (V.tensor W)).flip (rowTensor V W (single V l b) (single W n c)))
    (fun j a => ?_) r
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, rowTensor_single]
  rw [rowTensor_single (U := U.tensor V) (j, l) _ n c,
    rowTensor_single (V := V.tensor W) j a (l, n) _]
  refine (mul_diag (U := (U.tensor V).tensor W) (V := U.tensor (V.tensor W)) _ _
    ((j, l), n) _).trans
      (Eq.trans ?_ (precomp_single (Y := U.tensor (V.tensor W)) _ (j, l, n) _).symm)
  exact congrArg _ (associator_naturality a b c)

variable (U V) in
/-- The braiding of formal direct sums. -/
abbrev braid : Mat (U.tensor V) (V.tensor U) :=
  diag (U := U.tensor V) (V := V.tensor U) (fun i => (i.2, i.1)) fun _ => (braiding _ _).hom

theorem mul_braid {p q : ℤ} {r : Row Z U} {s : Row Z' V} (hr : ∀ j, r j ∈ homDeg Z (U.obj j) p)
    (hs : ∀ l, s l ∈ homDeg Z' (V.obj l) q) :
    mul (braid U V) (rowTensor U V r s) = (((p * q).negOnePow : ℤ) : R) •
      precomp (V.tensor U) (braiding Z Z').hom (rowTensor V U s r) := by
  refine row_induction (P := fun r => mul (braid U V) (rowTensor U V r s) =
      (((p * q).negOnePow : ℤ) : R) • precomp (V.tensor U) (braiding Z Z').hom (rowTensor V U s r))
    hr (by simp) (fun r r' h h' => by simp only [map_add, LinearMap.add_apply, h, h', smul_add])
    fun j a ha => ?_
  refine row_induction (P := fun s => mul (braid U V) (rowTensor U V (single U j a) s) =
      (((p * q).negOnePow : ℤ) : R) • precomp (V.tensor U) (braiding Z Z').hom
        (rowTensor V U s (single U j a)))
    hs (by simp) (fun r r' h h' => by simp only [map_add, LinearMap.add_apply, h, h', smul_add])
    fun l b hb => ?_
  rw [rowTensor_single, rowTensor_single]
  refine (mul_diag (U := U.tensor V) (V := V.tensor U) _ _ (j, l) _).trans ?_
  refine Eq.trans ?_ (congrArg _ (precomp_single (Y := V.tensor U) _ (l, j) _).symm)
  rw [← map_smul, negOnePow_smul_cast]
  exact congrArg _ (braiding_naturality ha hb)

/-- An isomorphism given by matrices with one entry in each row. -/
def diagIso (σ : U.ι → V.ι) (τ : V.ι → U.ι) {φ : ∀ i, U.obj i ⟶ V.obj (σ i)}
    {ψ : ∀ j, V.obj j ⟶ U.obj (τ j)} (hφ : ∀ i, φ i ∈ homDeg _ _ 0) (hψ : ∀ i, ψ i ∈ homDeg _ _ 0)
    (h : ∀ i, single U (τ (σ i)) (φ i ≫ ψ (σ i)) = one U i)
    (h' : ∀ j, single V (σ (τ j)) (ψ j ≫ φ (τ j)) = one V j) : U ≅ V where
  hom := ⟨diag σ φ, matDeg_le_bounded 0 (diag_mem hφ)⟩
  inv := ⟨diag τ ψ, matDeg_le_bounded 0 (diag_mem hψ)⟩
  hom_inv_id := Subtype.ext (funext fun i => (mul_diag τ ψ (σ i) (φ i)).trans (h i))
  inv_hom_id := Subtype.ext (funext fun j => (mul_diag σ φ (τ j) (ψ j)).trans (h' j))

variable (U V W) in
/-- The associator of formal direct sums, as an isomorphism. -/
def assocIso : (U.tensor V).tensor W ≅ U.tensor (V.tensor W) :=
  diagIso (U := (U.tensor V).tensor W) (V := U.tensor (V.tensor W)) (fun i => (i.1.1, i.1.2, i.2))
    (fun i => ((i.1, i.2.1), i.2.2)) (fun _ => (associator_mem _ _ _).1)
    (fun _ => (closedDegZero_iso_inv _ (associator_mem _ _ _)).1)
    (fun _ => congrArg _ (Iso.hom_inv_id _)) (fun _ => congrArg _ (Iso.inv_hom_id _))

variable (U V) in
/-- The braiding of formal direct sums, as an isomorphism. -/
def braidIso : U.tensor V ≅ V.tensor U :=
  diagIso (U := U.tensor V) (V := V.tensor U) (fun i => (i.2, i.1)) (fun i => (i.2, i.1))
    (fun _ => (braiding_mem _ _).1) (fun _ => (closedDegZero_iso_inv _ (braiding_mem _ _)).1)
    (fun _ => congrArg _ (Iso.hom_inv_id _)) (fun _ => congrArg _ (Iso.inv_hom_id _))

theorem matTensor_diag (σ : U.ι → U'.ι) (φ : ∀ i, U.obj i ⟶ U'.obj (σ i)) (τ : V.ι → V'.ι)
    (ψ : ∀ i, V.obj i ⟶ V'.obj (τ i)) : matTensor (diag σ φ) (diag τ ψ) =
      diag (U := U.tensor V) (V := U'.tensor V') (fun i => (σ i.1, τ i.2))
        fun i => tensorHom (φ i.1) (ψ i.2) :=
  funext fun _ => rowTensor_single _ _ _ _

omit [ChainDGCategory R C] [DGSymmetricMonoidalCategory R C] in
theorem diag_diag (σ : U.ι → V.ι) (φ : ∀ i, U.obj i ⟶ V.obj (σ i)) (τ : V.ι → W.ι)
    (ψ : ∀ i, V.obj i ⟶ W.obj (τ i)) :
    (fun i => mul (diag τ ψ) (diag σ φ i)) = diag (fun i => τ (σ i)) fun i => φ i ≫ ψ (σ i) :=
  funext fun _ => mul_diag _ _ _ _

theorem assoc_pentagon (U V W W' : Sums.{t} R C) :
    (fun i => mul (fun i => mul (matTensor (one U) (assoc V W W')) (assoc U (V.tensor W) W' i))
      (matTensor (assoc U V W) (one W') i)) =
    fun i => mul (assoc U V (W.tensor W')) (assoc (U.tensor V) W W' i) := by
  have h₁ : matTensor (one U) (assoc V W W') = _ := matTensor_diag id (fun _ => 𝟙 _) _ _
  have h₂ : matTensor (assoc U V W) (one W') = _ := matTensor_diag _ _ id (fun _ => 𝟙 _)
  rw [h₁, h₂, diag_diag, diag_diag, diag_diag]
  exact funext fun _ => congrArg _ (pentagon _ _ _ _)

theorem braid_hexagon (U V W : Sums.{t} R C) :
    (fun i => mul (fun i => mul (assoc V W U) (braid U (V.tensor W) i)) (assoc U V W i)) =
    fun i => mul (fun i => mul (matTensor (one V) (braid U W)) (assoc V U W i))
      (matTensor (braid U V) (one W) i) := by
  have h₁ : matTensor (one V) (braid U W) = _ := matTensor_diag id (fun _ => 𝟙 _) _ _
  have h₂ : matTensor (braid U V) (one W) = _ := matTensor_diag _ _ id (fun _ => 𝟙 _)
  rw [h₁, h₂, diag_diag, diag_diag, diag_diag, diag_diag]
  exact funext fun _ => congrArg _ (hexagon _ _ _)

theorem braid_naturality {f : Mat U U'} {g : Mat V V'} {p q : ℤ} (hf : f ∈ matDeg U U' p)
    (hg : g ∈ matDeg V V' q) : (fun i => mul (braid U' V') (matTensor f g i)) =
      (((p * q).negOnePow : ℤ) : R) • fun i => mul (matTensor g f) (braid U V i) :=
  funext fun i => (mul_braid (hf i.1) (hg i.2)).trans
    (congrArg _ (mul_single (X := V.tensor U) (matTensor g f) (i.2, i.1) _).symm)

theorem assoc_naturality (f : Mat U U') (g : Mat V V') (h : Mat W W') :
    (fun i => mul (assoc U' V' W') (matTensor (matTensor f g) h i)) =
      fun i => mul (matTensor f (matTensor g h)) (assoc U V W i) :=
  funext fun i => (mul_assoc (f i.1.1) (g i.1.2) (h i.2)).trans
    (mul_single (X := U.tensor (V.tensor W)) (matTensor f (matTensor g h))
      (i.1.1, i.1.2, i.2) _).symm

theorem d_assocIso (U V W : Sums.{t} R C) : d _ _ (assocIso U V W).hom = 0 :=
  Subtype.ext (funext (rowD_diag (σ := fun i : ((U.tensor V).tensor W).ι => (i.1.1, i.1.2, i.2))
    (V := U.tensor (V.tensor W)) fun _ => (associator_mem _ _ _).2))

theorem d_braidIso (U V : Sums.{t} R C) : d _ _ (braidIso U V).hom = 0 :=
  Subtype.ext (funext (rowD_diag (σ := fun i : (U.tensor V).ι => (i.2, i.1))
    (V := V.tensor U) fun _ => (braiding_mem _ _).2))

instance : DGSymmetricMonoidalCategory R (Sums.{t} R C) where
  tensorObj := tensor
  tensorHom {U U' V V'} := LinearMap.mk₂ R
    (fun f g => ⟨matTensor f.1 g.1, matTensor_mem_bounded f.2 g.2⟩)
    (fun _ _ _ => Subtype.ext (funext fun _ => LinearMap.map_add₂ _ _ _ _))
    (fun _ _ _ => Subtype.ext (funext fun _ => LinearMap.map_smul₂ _ _ _ _))
    (fun _ _ _ => Subtype.ext (funext fun _ => map_add _ _ _))
    (fun c f g => Subtype.ext (funext fun i => map_smul (rowTensor U' V' (f.1 i.1)) c (g.1 i.2)))
  tensorHom_mem hf hg := matTensor_mem hf hg
  d_tensorHom {_ _ _ _ p f} g hf := by
    rw [← negOnePow_smul_cast (R := R)]
    exact Subtype.ext (funext fun i => rowD_rowTensor (g.1 i.2) (hf i.1))
  tensorHom_id U V := Subtype.ext (funext fun i =>
    (rowTensor_single _ _ _ _).trans (congrArg _ (tensorHom_id _ _)))
  tensorHom_comp f' g _ hf hg' := by
    rw [← negOnePow_smul_cast (R := R)]
    exact Subtype.ext (funext fun i => mul_matTensor (g.1 i.2) f'.1 (hf i.1) hg')
  associator := assocIso
  associator_mem U V W := ⟨diag_mem fun _ => (associator_mem _ _ _).1, d_assocIso U V W⟩
  associator_naturality f g h := Subtype.ext (assoc_naturality f.1 g.1 h.1)
  braiding := braidIso
  braiding_mem U V := ⟨diag_mem fun _ => (braiding_mem _ _).1, d_braidIso U V⟩
  braiding_naturality hf hg := by
    rw [← negOnePow_smul_cast (R := R)]
    exact Subtype.ext (braid_naturality hf hg)
  pentagon U V W W' := Subtype.ext (assoc_pentagon U V W W')
  hexagon U V W := Subtype.ext (braid_hexagon U V W)
  symmetry U V := Subtype.ext (funext fun i =>
    (mul_diag _ _ _ _).trans (congrArg _ (symmetry _ _)))

end Sums

end CategoryTheory
