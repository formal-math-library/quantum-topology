import Canon.AlgebraicTopology.Quasicategory.Operad.LittleCubes
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The symmetric monoidal envelope of the little cubes

Disjoint union makes the envelope of `LittleCubesTensor k` a symmetric monoidal category, with
the empty union as unit and the relabellings of components as structural isomorphisms.
-/

open CategoryTheory MonoidalCategory

namespace Operad

/-- The identity little cube is a right unit for composition: `c ∘ 1 = c`.
See more: Lurie, Higher Algebra, Definition 5.1.0.1, pdf p. 758.
Catalogue: ht-con-symmetric-monoidal-envelope. -/
@[simp]
theorem LittleCube.comp_unit' {n : ℕ} (c : LittleCube n) : c.comp LittleCube.unit = c := by
  ext i <;> simp [LittleCube.comp, LittleCube.unit]

/-- The identity little cube is a left unit for composition: `1 ∘ c = c`.
See more: Lurie, Higher Algebra, Definition 5.1.0.1, pdf p. 758.
Catalogue: ht-con-symmetric-monoidal-envelope. -/
@[simp]
theorem LittleCube.unit_comp' {n : ℕ} (c : LittleCube n) : LittleCube.unit.comp c = c := by
  ext i <;> simp [LittleCube.comp, LittleCube.unit]

namespace LittleCubesTensor

/-- The morphism `⟨m⟩ → ⟨n⟩` of `tE⊗_k` that sends the `a`-th cube onto the `e a`-th cube by the
identity map, for a bijection `e` of the components: a relabelling of the components.
See more: Lurie, Higher Algebra, Remark 5.1.0.5, pdf p. 759.
Catalogue: ht-con-symmetric-monoidal-envelope. -/
def Hom.ofEquiv {k m n : ℕ} (e : Fin m ≃ Fin n) : Hom k m n :=
  ⟨fun a ↦ some (e a, LittleCube.unit), fun _ _ _ _ _ hab ha hb ↦ (hab (e.injective
    ((congrArg Prod.fst (Option.some.inj ha)).trans
      (congrArg Prod.fst (Option.some.inj hb)).symm))).elim⟩

/-- Renumbering `(l + m) + n = l + (m + n)` on the first block.
See more: Lurie, Higher Algebra, Remark 5.1.0.5, pdf p. 759.
Catalogue: ht-con-symmetric-monoidal-envelope. -/
theorem cast_castAdd_castAdd {l m n : ℕ} (h : l + m + n = l + (m + n)) (a : Fin l) :
    Fin.cast h (Fin.castAdd n (Fin.castAdd m a)) = Fin.castAdd (m + n) a := rfl

/-- Renumbering `(l + m) + n = l + (m + n)` on the second block.
See more: Lurie, Higher Algebra, Remark 5.1.0.5, pdf p. 759.
Catalogue: ht-con-symmetric-monoidal-envelope. -/
theorem cast_castAdd_natAdd {l m n : ℕ} (h : l + m + n = l + (m + n)) (a : Fin m) :
    Fin.cast h (Fin.castAdd n (Fin.natAdd l a)) = Fin.natAdd l (Fin.castAdd n a) := rfl

/-- Renumbering `(l + m) + n = l + (m + n)` on the third block.
See more: Lurie, Higher Algebra, Remark 5.1.0.5, pdf p. 759.
Catalogue: ht-con-symmetric-monoidal-envelope. -/
theorem cast_natAdd_add {l m n : ℕ} (h : l + m + n = l + (m + n)) (a : Fin n) :
    Fin.cast h (Fin.natAdd (l + m) a) = Fin.natAdd l (Fin.natAdd m a) :=
  Fin.ext (Nat.add_assoc _ _ _)

/-- Renumbering `l + (m + n) = (l + m) + n` on the first block.
See more: Lurie, Higher Algebra, Remark 5.1.0.5, pdf p. 759.
Catalogue: ht-con-symmetric-monoidal-envelope. -/
theorem cast_castAdd_add {l m n : ℕ} (h : l + (m + n) = l + m + n) (a : Fin l) :
    Fin.cast h (Fin.castAdd (m + n) a) = Fin.castAdd n (Fin.castAdd m a) := rfl

/-- Renumbering `l + (m + n) = (l + m) + n` on the second block.
See more: Lurie, Higher Algebra, Remark 5.1.0.5, pdf p. 759.
Catalogue: ht-con-symmetric-monoidal-envelope. -/
theorem cast_natAdd_castAdd {l m n : ℕ} (h : l + (m + n) = l + m + n) (a : Fin m) :
    Fin.cast h (Fin.natAdd l (Fin.castAdd n a)) = Fin.castAdd n (Fin.natAdd l a) := rfl

/-- Renumbering `l + (m + n) = (l + m) + n` on the third block.
See more: Lurie, Higher Algebra, Remark 5.1.0.5, pdf p. 759.
Catalogue: ht-con-symmetric-monoidal-envelope. -/
theorem cast_natAdd_natAdd {l m n : ℕ} (h : l + (m + n) = l + m + n) (a : Fin n) :
    Fin.cast h (Fin.natAdd l (Fin.natAdd m a)) = Fin.natAdd (l + m) a :=
  Fin.ext (Nat.add_assoc _ _ _).symm

/-- Renumbering `0 + n = n`.
See more: Lurie, Higher Algebra, Remark 5.1.0.5, pdf p. 759.
Catalogue: ht-con-symmetric-monoidal-envelope. -/
theorem cast_natAdd_zero {n : ℕ} (h : 0 + n = n) (a : Fin n) :
    Fin.cast h (Fin.natAdd 0 a) = a :=
  Fin.ext (Nat.zero_add _)

attribute [local simp] cast_castAdd_castAdd cast_castAdd_natAdd cast_natAdd_add cast_castAdd_add
  cast_natAdd_castAdd cast_natAdd_natAdd cast_natAdd_zero

namespace Hom

variable {k : ℕ}

/-- The relabelling, on components.
See more: Lurie, Higher Algebra, Remark 5.1.0.5, pdf p. 759.
Catalogue: ht-con-symmetric-monoidal-envelope. -/
@[simp]
theorem val_ofEquiv {m n : ℕ} (e : Fin m ≃ Fin n) (a : Fin m) :
    (ofEquiv (k := k) e).1 a = some (e a, LittleCube.unit) := rfl

/-- The identity of `⟨n⟩`, on components.
See more: Lurie, Higher Algebra, Definition 5.1.0.2, pdf p. 758.
Catalogue: ht-con-symmetric-monoidal-envelope. -/
@[simp]
theorem val_id (n : ℕ) (a : Fin n) : (Hom.id k n).1 a = some (a, LittleCube.unit) := rfl

/-- Composition in `tE⊗_k`, on components.
See more: Lurie, Higher Algebra, Definition 5.1.0.2, pdf p. 758.
Catalogue: ht-con-symmetric-monoidal-envelope. -/
@[simp]
theorem val_comp {l m n : ℕ} (f : Hom k l m) (g : Hom k m n) (a : Fin l) :
    (f.comp g).1 a = (f.1 a).bind fun p ↦ (g.1 p.1).map fun q ↦ (q.1, q.2.comp p.2) := rfl

/-- The disjoint union `f ⊔ g` on a component of the first block.
See more: Lurie, Higher Algebra, Remark 5.1.0.5, pdf p. 759.
Catalogue: ht-con-symmetric-monoidal-envelope. -/
@[simp]
theorem val_sum_castAdd {m n m' n' : ℕ} (f : Hom k m n) (g : Hom k m' n') (a : Fin m) :
    (f.sum g).1 (Fin.castAdd m' a) = (f.1 a).map fun p ↦ (Fin.castAdd n' p.1, p.2) := by
  simp only [Hom.sum, finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl]

/-- The disjoint union `f ⊔ g` on a component of the second block.
See more: Lurie, Higher Algebra, Remark 5.1.0.5, pdf p. 759.
Catalogue: ht-con-symmetric-monoidal-envelope. -/
@[simp]
theorem val_sum_natAdd {m n m' n' : ℕ} (f : Hom k m n) (g : Hom k m' n') (a : Fin m') :
    (f.sum g).1 (Fin.natAdd m a) = (g.1 a).map fun p ↦ (Fin.natAdd n p.1, p.2) := by
  simp only [Hom.sum, finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr]

/-- Naturality of the associator, in `tE⊗_k`: `((f ⊔ g) ⊔ h) ∘ α = α ∘ (f ⊔ (g ⊔ h))`.
See more: Lurie, Higher Algebra, Remark 5.1.0.5, pdf p. 759.
Catalogue: ht-con-symmetric-monoidal-envelope. -/
theorem sum_sum_comp_assoc {l m n l' m' n' : ℕ} (f : Hom k l l') (g : Hom k m m')
    (h : Hom k n n') :
    ((f.sum g).sum h).comp (ofEquiv (finCongr (Nat.add_assoc l' m' n'))) =
      (ofEquiv (finCongr (Nat.add_assoc l m n))).comp (f.sum (g.sum h)) := by
  refine Subtype.ext (funext fun a ↦ ?_)
  induction a using Fin.addCases with
  | left a =>
    induction a using Fin.addCases with
    | left a => simp; rcases f.1 a with _ | ⟨j, c⟩ <;> simp
    | right a => simp; rcases g.1 a with _ | ⟨j, c⟩ <;> simp
  | right a => simp; rcases h.1 a with _ | ⟨j, c⟩ <;> simp

/-- Naturality of the left unitor, in `tE⊗_k`: `(1_∅ ⊔ f) ∘ λ = λ ∘ f`.
See more: Lurie, Higher Algebra, Remark 5.1.0.5, pdf p. 759.
Catalogue: ht-con-symmetric-monoidal-envelope. -/
theorem id_zero_sum_comp {m n : ℕ} (f : Hom k m n) :
    ((Hom.id k 0).sum f).comp (ofEquiv (finCongr (Nat.zero_add n))) =
      (ofEquiv (finCongr (Nat.zero_add m))).comp f := by
  refine Subtype.ext (funext fun a ↦ ?_)
  induction a using Fin.addCases with
  | left a => exact a.elim0
  | right a =>
    simp [-Fin.natAdd_zero]
    rcases f.1 a with _ | ⟨j, c⟩ <;> simp [-Fin.natAdd_zero]

/-- Naturality of the right unitor, in `tE⊗_k`: `(f ⊔ 1_∅) ∘ ρ = ρ ∘ f`.
See more: Lurie, Higher Algebra, Remark 5.1.0.5, pdf p. 759.
Catalogue: ht-con-symmetric-monoidal-envelope. -/
theorem sum_id_zero_comp {m n : ℕ} (f : Hom k m n) :
    (f.sum (Hom.id k 0)).comp (ofEquiv (finCongr (Nat.add_zero n))) =
      (ofEquiv (finCongr (Nat.add_zero m))).comp f := by
  refine Subtype.ext (funext fun a ↦ ?_)
  induction a using Fin.addCases with
  | left a =>
    simp only [val_comp, val_sum_castAdd, val_ofEquiv, finCongr_apply, Option.bind_some]
    rw [show (Fin.cast (Nat.add_zero m) (Fin.castAdd 0 a) : Fin m) = a from rfl]
    rcases f.1 a with _ | ⟨j, c⟩
    · rfl
    · simp only [Option.map_some, Option.bind_some, LittleCube.comp_unit', LittleCube.unit_comp']
      rfl
  | right a => exact a.elim0

/-- The pentagon, in `tE⊗_k`: the two renumberings `((w ⊔ x) ⊔ y) ⊔ z → w ⊔ (x ⊔ (y ⊔ z))`
agree.
See more: Lurie, Higher Algebra, Remark 5.1.0.5, pdf p. 759.
Catalogue: ht-con-symmetric-monoidal-envelope. -/
theorem pentagon (w x y z : ℕ) :
    ((ofEquiv (finCongr (Nat.add_assoc w x y))).sum (Hom.id k z)).comp
      ((ofEquiv (finCongr (Nat.add_assoc w (x + y) z))).comp
        ((Hom.id k w).sum (ofEquiv (finCongr (Nat.add_assoc x y z))))) =
      (ofEquiv (finCongr (Nat.add_assoc (w + x) y z))).comp
        (ofEquiv (finCongr (Nat.add_assoc w x (y + z)))) := by
  refine Subtype.ext (funext fun a ↦ ?_)
  induction a using Fin.addCases with
  | left a =>
    induction a using Fin.addCases with
    | left a =>
      induction a using Fin.addCases with
      | left a => simp
      | right a => simp
    | right a => simp
  | right a => simp

/-- The triangle, in `tE⊗_k`: `(x ⊔ ∅) ⊔ y → x ⊔ (∅ ⊔ y) → x ⊔ y` is `ρ ⊔ 1`.
See more: Lurie, Higher Algebra, Remark 5.1.0.5, pdf p. 759.
Catalogue: ht-con-symmetric-monoidal-envelope. -/
theorem triangle (x y : ℕ) :
    (ofEquiv (finCongr (Nat.add_assoc x 0 y))).comp
        ((Hom.id k x).sum (ofEquiv (finCongr (Nat.zero_add y)))) =
      (ofEquiv (finCongr (Nat.add_zero x))).sum (Hom.id k y) := by
  refine Subtype.ext (funext fun a ↦ ?_)
  induction a using Fin.addCases with
  | left a =>
    induction a using Fin.addCases with
    | left a => simp [-Fin.castAdd_zero]
    | right a => exact a.elim0
  | right a => simp [-Fin.natAdd_zero, -Nat.add_zero, -add_zero]

/-- Naturality of the symmetry in its second variable, in `tE⊗_k`.
See more: Lurie, Higher Algebra, Remark 5.1.0.5, pdf p. 759.
Catalogue: ht-con-symmetric-monoidal-envelope. -/
theorem id_sum_comp_flip (l : ℕ) {m n : ℕ} (g : Hom k m n) :
    ((Hom.id k l).sum g).comp (ofEquiv finAddFlip) =
      (ofEquiv finAddFlip).comp (g.sum (Hom.id k l)) := by
  refine Subtype.ext (funext fun a ↦ ?_)
  induction a using Fin.addCases with
  | left a => simp
  | right a => simp; rcases g.1 a with _ | ⟨j, c⟩ <;> simp

/-- Naturality of the symmetry in its first variable, in `tE⊗_k`.
See more: Lurie, Higher Algebra, Remark 5.1.0.5, pdf p. 759.
Catalogue: ht-con-symmetric-monoidal-envelope. -/
theorem sum_id_comp_flip {m n : ℕ} (f : Hom k m n) (l : ℕ) :
    (f.sum (Hom.id k l)).comp (ofEquiv finAddFlip) =
      (ofEquiv finAddFlip).comp ((Hom.id k l).sum f) := by
  refine Subtype.ext (funext fun a ↦ ?_)
  induction a using Fin.addCases with
  | left a => simp; rcases f.1 a with _ | ⟨j, c⟩ <;> simp
  | right a => simp

/-- The first hexagon, in `tE⊗_k`.
See more: Lurie, Higher Algebra, Remark 5.1.0.5, pdf p. 759.
Catalogue: ht-con-symmetric-monoidal-envelope. -/
theorem hexagon_forward (x y z : ℕ) :
    (ofEquiv (k := k) (finCongr (Nat.add_assoc x y z))).comp
        ((ofEquiv (finAddFlip (m := x) (n := y + z))).comp
          (ofEquiv (finCongr (Nat.add_assoc y z x)))) =
      ((ofEquiv (finAddFlip (m := x) (n := y))).sum (Hom.id k z)).comp
        ((ofEquiv (finCongr (Nat.add_assoc y x z))).comp
          ((Hom.id k y).sum (ofEquiv (finAddFlip (m := x) (n := z))))) := by
  refine Subtype.ext (funext fun a ↦ ?_)
  induction a using Fin.addCases with
  | left a =>
    induction a using Fin.addCases with
    | left a => simp
    | right a => simp
  | right a => simp

/-- The second hexagon, in `tE⊗_k`.
See more: Lurie, Higher Algebra, Remark 5.1.0.5, pdf p. 759.
Catalogue: ht-con-symmetric-monoidal-envelope. -/
theorem hexagon_reverse (x y z : ℕ) :
    (ofEquiv (k := k) (finCongr (Nat.add_assoc x y z)).symm).comp
        ((ofEquiv (finAddFlip (m := x + y) (n := z))).comp
          (ofEquiv (finCongr (Nat.add_assoc z x y)).symm)) =
      ((Hom.id k x).sum (ofEquiv (finAddFlip (m := y) (n := z)))).comp
        ((ofEquiv (finCongr (Nat.add_assoc x z y)).symm).comp
          ((ofEquiv (finAddFlip (m := x) (n := z))).sum (Hom.id k y))) := by
  refine Subtype.ext (funext fun a ↦ ?_)
  induction a using Fin.addCases with
  | left a => simp
  | right a =>
    induction a using Fin.addCases with
    | left a => simp
    | right a => simp

/-- The symmetry is its own inverse, in `tE⊗_k`.
See more: Lurie, Higher Algebra, Remark 5.1.0.5, pdf p. 759.
Catalogue: ht-con-symmetric-monoidal-envelope. -/
theorem flip_comp_flip (m n : ℕ) :
    (ofEquiv (k := k) (finAddFlip (m := m) (n := n))).comp (ofEquiv finAddFlip) =
      Hom.id k (m + n) := by
  refine Subtype.ext (funext fun a ↦ ?_)
  induction a using Fin.addCases with
  | left a => simp
  | right a => simp

end Hom

namespace Envelope

/-- The isomorphism `⟨m⟩ ≅ ⟨n⟩` of `Env(E_k)` that relabels the components along a bijection
`e`, each cube mapped onto its image by the identity.
See more: Lurie, Higher Algebra, Remark 5.1.0.5, pdf p. 759.
Catalogue: ht-con-symmetric-monoidal-envelope. -/
def relabel (k : ℕ) {m n : ℕ} (e : Fin m ≃ Fin n) : (⟨m⟩ : Envelope k) ≅ ⟨n⟩ where
  hom := ⟨Hom.ofEquiv e, fun _ ↦ Option.some_ne_none _⟩
  inv := ⟨Hom.ofEquiv e.symm, fun _ ↦ Option.some_ne_none _⟩
  hom_inv_id := WideSubcategory.hom_ext _ (Subtype.ext (funext fun a ↦ by
    change some (e.symm (e a), LittleCube.unit.comp LittleCube.unit) = some (a, LittleCube.unit)
    rw [Equiv.symm_apply_apply, LittleCube.unit_comp']))
  inv_hom_id := WideSubcategory.hom_ext _ (Subtype.ext (funext fun a ↦ by
    change some (e (e.symm a), LittleCube.unit.comp LittleCube.unit) = some (a, LittleCube.unit)
    rw [Equiv.apply_symm_apply, LittleCube.unit_comp']))

/-- The monoidal data (without the symmetry, which is `braidedCategory`) of the structure of
`Env(E_k)` by disjoint union: `⟨m⟩ ⊔ ⟨n⟩ = ⟨m + n⟩` and `f ⊔ g` (`Hom.sum`), the unit
the empty union `⟨0⟩`, the associator and the unitors the identity embeddings (relabellings along
`finCongr`).
See more: Lurie, Higher Algebra, Remark 5.1.0.5, pdf p. 759.
Catalogue: ht-con-symmetric-monoidal-envelope. -/
instance monoidalCategoryStruct (k : ℕ) : MonoidalCategoryStruct (Envelope k) where
  tensorObj X Y := ⟨Nat.add X.obj Y.obj⟩
  whiskerLeft X _ _ g :=
    ⟨Hom.sum (k := k) (𝟙 X : X ⟶ X).1 g.1, activeMorphisms_sum _ _ (𝟙 X : X ⟶ X).2 g.2⟩
  whiskerRight f Y :=
    ⟨Hom.sum (k := k) f.1 (𝟙 Y : Y ⟶ Y).1, activeMorphisms_sum _ _ f.2 (𝟙 Y : Y ⟶ Y).2⟩
  tensorHom f g := ⟨Hom.sum (k := k) f.1 g.1, activeMorphisms_sum _ _ f.2 g.2⟩
  tensorUnit := ⟨(0 : ℕ)⟩
  associator X Y Z := relabel k (finCongr (Nat.add_assoc X.obj Y.obj Z.obj))
  leftUnitor X := relabel k (finCongr (Nat.zero_add X.obj))
  rightUnitor X := relabel k (finCongr (Nat.add_zero X.obj))

/-- `Env(E_k)` is a monoidal category under disjoint union, with the empty union `⟨0⟩` as unit.
See more: Lurie, Higher Algebra, Remark 5.1.0.5, pdf p. 759.
Catalogue: ht-con-symmetric-monoidal-envelope. -/
instance monoidalCategory (k : ℕ) : MonoidalCategory (Envelope k) where
  tensorHom_def f g := WideSubcategory.hom_ext _
    ((congrArg₂ Hom.sum (Category.comp_id f.1).symm (Category.id_comp g.1).symm).trans
      (Hom.sum_comp _ _ _ _))
  id_tensorHom_id X Y := WideSubcategory.hom_ext _ (Hom.sum_id k X.obj Y.obj)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ :=
    WideSubcategory.hom_ext _ (Hom.sum_comp f₁.1 g₁.1 f₂.1 g₂.1).symm
  whiskerLeft_id X Y := WideSubcategory.hom_ext _ (Hom.sum_id k X.obj Y.obj)
  id_whiskerRight X Y := WideSubcategory.hom_ext _ (Hom.sum_id k X.obj Y.obj)
  associator_naturality f₁ f₂ f₃ :=
    WideSubcategory.hom_ext _ (Hom.sum_sum_comp_assoc f₁.hom f₂.hom f₃.hom)
  leftUnitor_naturality f := WideSubcategory.hom_ext _ (Hom.id_zero_sum_comp f.hom)
  rightUnitor_naturality f := WideSubcategory.hom_ext _ (Hom.sum_id_zero_comp f.hom)
  pentagon W X Y Z := WideSubcategory.hom_ext _ (Hom.pentagon (k := k) W.obj X.obj Y.obj Z.obj)
  triangle X Y := WideSubcategory.hom_ext _ (Hom.triangle (k := k) X.obj Y.obj)

/-- The symmetry of `Env(E_k)`: `⟨m⟩ ⊔ ⟨n⟩ ≅ ⟨n⟩ ⊔ ⟨m⟩` exchanges the two blocks of components,
each cube mapped identically (the relabelling along `finAddFlip`); it is natural and satisfies the
hexagons.
See more: Lurie, Higher Algebra, Remark 5.1.0.5, pdf p. 759.
Catalogue: ht-con-symmetric-monoidal-envelope. -/
instance braidedCategory (k : ℕ) : BraidedCategory (Envelope k) where
  braiding X Y := relabel k (finAddFlip (m := X.obj) (n := Y.obj))
  braiding_naturality_right X _ _ g :=
    WideSubcategory.hom_ext _ (Hom.id_sum_comp_flip X.obj g.hom)
  braiding_naturality_left f Z := WideSubcategory.hom_ext _ (Hom.sum_id_comp_flip f.hom Z.obj)
  hexagon_forward X Y Z :=
    WideSubcategory.hom_ext _ (Hom.hexagon_forward (k := k) X.obj Y.obj Z.obj)
  hexagon_reverse X Y Z :=
    WideSubcategory.hom_ext _ (Hom.hexagon_reverse (k := k) X.obj Y.obj Z.obj)

/-- `Env(E_k)` is a symmetric monoidal category under disjoint union: the symmetry is its own
inverse.
See more: Lurie, Higher Algebra, Remark 5.1.0.5, pdf p. 759.
Catalogue: ht-con-symmetric-monoidal-envelope. -/
instance symmetricCategory (k : ℕ) : SymmetricCategory (Envelope k) where
  symmetry X Y := WideSubcategory.hom_ext _ (Hom.flip_comp_flip (k := k) X.obj Y.obj)

/-- The disjoint union `(f, g) ↦ f ⊔ g` of morphisms of `tE⊗_k` is continuous on hom-spaces.
See more: Lurie, Higher Algebra, Remark 5.1.0.5, pdf p. 759.
Catalogue: ht-con-symmetric-monoidal-envelope. -/
theorem _root_.Operad.LittleCubesTensor.Hom.continuous_sum {k m n m' n' : ℕ} :
    Continuous fun p : Hom k m n × Hom k m' n' ↦ p.1.sum p.2 := by
  have hopt : ∀ {α β : Type} (g : α → β) (o : Option α),
      Equiv.optionEquivSumPUnit.{0} _ (o.map g) =
        Sum.map g id (Equiv.optionEquivSumPUnit.{0} _ o) := by
    intro α β g o
    cases o <;> rfl
  have hφ : Continuous fun (f : Hom k m n) (a : Fin m) ↦
      Equiv.optionEquivSumPUnit.{0} _ (f.1 a) := continuous_induced_dom
  have hψ : Continuous fun (g : Hom k m' n') (a : Fin m') ↦
      Equiv.optionEquivSumPUnit.{0} _ (g.1 a) := continuous_induced_dom
  refine continuous_induced_rng.2 (continuous_pi fun a ↦ ?_)
  induction a using Fin.addCases with
  | left a =>
    have h1 : Continuous fun p : Hom k m n × Hom k m' n' ↦
        Equiv.optionEquivSumPUnit.{0} _ (p.1.1 a) :=
      (continuous_apply a).comp (hφ.comp continuous_fst)
    exact ((((continuous_of_discreteTopology
      (f := fun j : Fin n ↦ Fin.castAdd n' j)).prodMap continuous_id).sumMap
        continuous_id).comp h1).congr fun p ↦
      (hopt _ _).symm.trans (congrArg _ (Hom.val_sum_castAdd p.1 p.2 a).symm)
  | right a =>
    have h2 : Continuous fun p : Hom k m n × Hom k m' n' ↦
        Equiv.optionEquivSumPUnit.{0} _ (p.2.1 a) :=
      (continuous_apply a).comp (hψ.comp continuous_snd)
    exact ((((continuous_of_discreteTopology
      (f := fun j : Fin n' ↦ Fin.natAdd n j)).prodMap continuous_id).sumMap
        continuous_id).comp h2).congr fun p ↦
      (hopt _ _).symm.trans (congrArg _ (Hom.val_sum_natAdd p.1 p.2 a).symm)

/-- The tensor product of morphisms of `Env(E_k)` is continuous on hom-spaces: disjoint union is a
structure of topological categories.
See more: Lurie, Higher Algebra, Remark 5.1.0.5, pdf p. 759.
Catalogue: ht-con-symmetric-monoidal-envelope. -/
theorem continuous_tensorHom {k : ℕ} (X₁ Y₁ X₂ Y₂ : Envelope k) :
    Continuous fun p : (X₁ ⟶ Y₁) × (X₂ ⟶ Y₂) ↦ p.1 ⊗ₘ p.2 := by
  have h₁ : Continuous fun f : X₁ ⟶ Y₁ ↦ f.hom := continuous_induced_dom
  have h₂ : Continuous fun f : X₂ ⟶ Y₂ ↦ f.hom := continuous_induced_dom
  have h₁₂ : Continuous fun p : (X₁ ⟶ Y₁) × (X₂ ⟶ Y₂) ↦ (p.1.hom, p.2.hom) := h₁.prodMap h₂
  refine continuous_induced_rng.2 ?_
  change Continuous ((fun q : Hom k X₁.obj Y₁.obj × Hom k X₂.obj Y₂.obj ↦ q.1.sum q.2) ∘
    fun p : (X₁ ⟶ Y₁) × (X₂ ⟶ Y₂) ↦ (p.1.hom, p.2.hom))
  exact @Continuous.comp _ _ _ _ (@instTopologicalSpaceProd _ _
    (instTopologicalSpaceHom k X₁.obj Y₁.obj) (instTopologicalSpaceHom k X₂.obj Y₂.obj)) _ _ _
      Hom.continuous_sum h₁₂

end Envelope

end LittleCubesTensor

end Operad
