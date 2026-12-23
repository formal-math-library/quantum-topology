/-
Functoriality, associator and unitors of the Day convolution of linear presheaves.
-/
import Canon.Lemmas.CategoryTheory.Linear.DayTensor.Basic

/-!
# Functoriality, associator and unitors of Day convolution

For linear presheaves on a small linear monoidal category `A`, the Day convolution is a functor
of its two arguments; the associator and the unitors of `A` induce natural isomorphisms, whose
values on the elements `tmul a b` are given here. The unit is the presheaf represented by the
unit of `A`.

## Main definitions and results

* `CategoryTheory.Linear.DayTensor.map φ ψ`
* `CategoryTheory.Linear.DayTensor.assoc`, `DayTensor.leftUnit`, `DayTensor.rightUnit`
* `CategoryTheory.Linear.DayTensor.hom_ext₃`: morphisms out of a threefold convolution agree if
  they agree on the elements `tmul (tmul a b) c`.
-/

noncomputable section

universe w

namespace CategoryTheory

open Opposite MonoidalCategory

namespace Linear.DayTensor

variable {k : Type w} [CommRing k] {A : Type w} [SmallCategory A] [Preadditive A] [Linear k A]
  [MonoidalCategory A]
  {F F' F'' G G' G'' H T : LeftModule k A}

/-- Day convolution of two morphisms. -/
def map (φ : F ⟶ F') (ψ : G ⟶ G') : conv F G ⟶ conv F' G' :=
  desc (fun Y Z => (tmul (F := F') (G := G')).compl₁₂ (comp' φ Y) (comp' ψ Z))
    fun ⦃_ _ _ _⦄ g h a b => by
    simp only [LinearMap.compl₁₂_apply]
    rw [comp'_restr, comp'_restr, tmul_restr]

theorem map_tmul (φ : F ⟶ F') (ψ : G ⟶ G') {Y Z : A} (a : F.obj.obj (op Y))
    (b : G.obj.obj (op Z)) :
    comp' (map φ ψ) (Y ⊗ Z) (tmul a b) = tmul (comp' φ Y a) (comp' ψ Z b) := by
  rw [map, desc_tmul]
  rfl

theorem map_id : map (𝟙 F) (𝟙 G) = 𝟙 (conv F G) :=
  hom_ext fun Y Z a b => by rw [map_tmul, comp'_id, comp'_id, comp'_id]

theorem map_comp (φ : F ⟶ F') (φ' : F' ⟶ F'') (ψ : G ⟶ G') (ψ' : G' ⟶ G'') :
    map (φ ≫ φ') (ψ ≫ ψ') = map φ ψ ≫ map φ' ψ' :=
  hom_ext fun Y Z a b => by rw [comp'_comp, map_tmul, map_tmul, map_tmul, comp'_comp, comp'_comp]

/-- Morphisms out of a convolution with a convolution on the left agree if they agree on the
elements `tmul (tmul a b) c`. -/
theorem hom_ext₃ {φ ψ : conv (conv F G) H ⟶ T}
    (h : ∀ (X Y Z : A) (a : F.obj.obj (op X)) (b : G.obj.obj (op Y)) (c : H.obj.obj (op Z)),
      comp' φ _ (tmul (tmul a b) c) = comp' ψ _ (tmul (tmul a b) c)) : φ = ψ := by
  refine hom_ext fun W Z x c => ?_
  induction x using induction with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]
  | gen X Y f a b => rw [tmul_restr_left, comp'_restr, comp'_restr, h]

/-- Morphisms out of a convolution with a convolution on the right agree if they agree on the
elements `tmul a (tmul b c)`. -/
theorem hom_ext₃' {φ ψ : conv F (conv G H) ⟶ T}
    (h : ∀ (X Y Z : A) (a : F.obj.obj (op X)) (b : G.obj.obj (op Y)) (c : H.obj.obj (op Z)),
      comp' φ _ (tmul a (tmul b c)) = comp' ψ _ (tmul a (tmul b c))) : φ = ψ := by
  refine hom_ext fun X W a x => ?_
  induction x using induction with
  | zero => simp only [map_zero]
  | add u v hu hv => simp only [map_add, hu, hv]
  | gen Y Z f b c => rw [tmul_restr_right, comp'_restr, comp'_restr, h]

/-- Morphisms out of a fourfold convolution agree if they agree on the elements
`tmul (tmul (tmul a b) c) d`. -/
theorem hom_ext₄ {K : LeftModule k A} {φ ψ : conv (conv (conv F G) H) K ⟶ T}
    (h : ∀ (X Y Z W : A) (a : F.obj.obj (op X)) (b : G.obj.obj (op Y)) (c : H.obj.obj (op Z))
      (d : K.obj.obj (op W)),
      comp' φ _ (tmul (tmul (tmul a b) c) d) = comp' ψ _ (tmul (tmul (tmul a b) c) d)) :
    φ = ψ := by
  refine hom_ext₃ fun U Z W x c d => ?_
  induction x using induction with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]
  | gen X Y f a b => rw [tmul_restr_left, tmul_restr_left, comp'_restr, comp'_restr, h]

section Assoc

variable [MonoidalPreadditive A] [MonoidalLinear k A]

variable (F G) in
/-- The associator at a fixed element of the third presheaf. -/
def assocAux {Z : A} (c : H.obj.obj (op Z)) :
    conv F G ⟶ (pullback k (tensorRight Z)).obj (conv F (conv G H)) :=
  desc (fun X Y => LinearMap.mk₂ k
    (fun a b => restr (conv F (conv G H)) (α_ X Y Z).hom (tmul a (tmul b c)))
    (fun a a' b => by rw [map_add, LinearMap.add_apply, map_add]; rfl)
    (fun r a b => by rw [map_smul, LinearMap.smul_apply, map_smul]; rfl)
    (fun a b b' => by rw [map_add, LinearMap.add_apply, map_add, map_add]; rfl)
    (fun r a b => by rw [map_smul, LinearMap.smul_apply, map_smul, map_smul]; rfl))
    fun ⦃X X' Y Y'⦄ g h a b => by
      change restr (conv F (conv G H)) (α_ X Y Z).hom (tmul (restr F g a) (tmul (restr G h b) c)) =
        restr (conv F (conv G H)) ((g ⊗ₘ h) ▷ Z)
          (restr (conv F (conv G H)) (α_ X' Y' Z).hom (tmul a (tmul b c)))
      rw [tmul_restr_left h b c, tmul_restr, restr_restr, restr_restr, ← tensorHom_id (g ⊗ₘ h),
        associator_naturality, tensorHom_id]

theorem assocAux_tmul {X Y Z : A} (c : H.obj.obj (op Z)) (a : F.obj.obj (op X))
    (b : G.obj.obj (op Y)) :
    comp' (assocAux F G c) (X ⊗ Y) (tmul a b) =
      restr (conv F (conv G H)) (α_ X Y Z).hom (tmul a (tmul b c)) := by
  rw [assocAux, desc_tmul]
  rfl

theorem assocAux_add {Z : A} (c c' : H.obj.obj (op Z)) :
    assocAux F G (c + c') = assocAux F G c + assocAux F G c' :=
  hom_ext fun X Y a b => by
    rw [comp'_add, assocAux_tmul, assocAux_tmul, assocAux_tmul, map_add, map_add, map_add]
    rfl

theorem assocAux_smul {Z : A} (r : k) (c : H.obj.obj (op Z)) :
    assocAux F G (r • c) = r • assocAux F G c :=
  hom_ext fun X Y a b => by
    rw [comp'_smul, assocAux_tmul, assocAux_tmul, map_smul, map_smul, map_smul]
    rfl

variable (F G H) in
/-- The associator of Day convolution, from the left bracketing. -/
def assocHom : conv (conv F G) H ⟶ conv F (conv G H) :=
  desc (fun W Z => LinearMap.mk₂ k
    (fun x c => (comp' (assocAux F G c) W x : (conv F (conv G H)).obj.obj (op (W ⊗ Z))))
    (fun x x' c => map_add (comp' (assocAux F G c) W) x x')
    (fun r x c => map_smul (comp' (assocAux F G c) W) r x)
    (fun x c c' => congrArg (fun φ => comp' φ W x) (assocAux_add c c'))
    (fun r x c => congrArg (fun φ => comp' φ W x) (assocAux_smul r c)))
    fun ⦃W W' Z Z'⦄ g h x c => by
      change comp' (assocAux F G (restr H h c)) W (restr (conv F G) g x) =
        restr (conv F (conv G H)) (g ⊗ₘ h) (comp' (assocAux F G c) W' x)
      rw [comp'_restr]
      induction x using induction with
      | zero => simp only [map_zero]; exact (map_zero (restr (conv F (conv G H)) _)).symm
      | add u v hu hv =>
        simp only [map_add]
        exact (congrArg₂ (· + ·) hu hv).trans (map_add (restr (conv F (conv G H)) _) _ _).symm
      | gen X Y f a b =>
        rw [comp'_restr, comp'_restr, assocAux_tmul, assocAux_tmul, tmul_restr_right h b c,
          tmul_restr_right]
        change restr (conv F (conv G H)) (g ▷ Z) (restr (conv F (conv G H)) (f ▷ Z)
            (restr (conv F (conv G H)) (α_ X Y Z).hom
              (restr (conv F (conv G H)) (X ◁ Y ◁ h) (tmul a (tmul b c))))) =
          restr (conv F (conv G H)) (g ⊗ₘ h) (restr (conv F (conv G H)) (f ▷ Z')
            (restr (conv F (conv G H)) (α_ X Y Z').hom (tmul a (tmul b c))))
        simp only [restr_restr]
        congr 2
        rw [tensorHom_def, ← associator_naturality_right]
        simp only [Category.assoc, whisker_exchange_assoc]

theorem assocHom_tmul {X Y Z : A} (a : F.obj.obj (op X)) (b : G.obj.obj (op Y))
    (c : H.obj.obj (op Z)) :
    comp' (assocHom F G H) ((X ⊗ Y) ⊗ Z) (tmul (tmul a b) c) =
      restr (conv F (conv G H)) (α_ X Y Z).hom (tmul a (tmul b c)) :=
  by rw [assocHom, desc_tmul]; exact assocAux_tmul c a b

variable (G H) in
/-- The inverse of the associator at a fixed element of the first presheaf. -/
def assocInvAux {X : A} (a : F.obj.obj (op X)) :
    conv G H ⟶ (pullback k (tensorLeft X)).obj (conv (conv F G) H) :=
  desc (fun Y Z => LinearMap.mk₂ k
    (fun b c => restr (conv (conv F G) H) (α_ X Y Z).inv (tmul (tmul a b) c))
    (fun b b' c => by rw [map_add, map_add, LinearMap.add_apply, map_add]; rfl)
    (fun r b c => by rw [map_smul, map_smul, LinearMap.smul_apply, map_smul]; rfl)
    (fun b c c' => by rw [map_add, map_add]; rfl)
    (fun r b c => by rw [map_smul, map_smul]; rfl))
    fun ⦃Y Y' Z Z'⦄ g h b c => by
      change restr (conv (conv F G) H) (α_ X Y Z).inv
          (tmul (tmul a (restr G g b)) (restr H h c)) =
        restr (conv (conv F G) H) (X ◁ (g ⊗ₘ h))
          (restr (conv (conv F G) H) (α_ X Y' Z').inv (tmul (tmul a b) c))
      rw [tmul_restr_right g a b, tmul_restr, restr_restr, restr_restr,
        ← id_tensorHom X (g ⊗ₘ h), associator_inv_naturality, id_tensorHom]

theorem assocInvAux_tmul {X Y Z : A} (a : F.obj.obj (op X)) (b : G.obj.obj (op Y))
    (c : H.obj.obj (op Z)) :
    comp' (assocInvAux G H a) (Y ⊗ Z) (tmul b c) =
      restr (conv (conv F G) H) (α_ X Y Z).inv (tmul (tmul a b) c) := by
  rw [assocInvAux, desc_tmul]
  rfl

theorem assocInvAux_add {X : A} (a a' : F.obj.obj (op X)) :
    assocInvAux G H (a + a') = assocInvAux G H a + assocInvAux G H a' :=
  hom_ext fun Y Z b c => by
    rw [comp'_add, assocInvAux_tmul, assocInvAux_tmul, assocInvAux_tmul, map_add,
      LinearMap.add_apply, map_add, LinearMap.add_apply, map_add]
    rfl

theorem assocInvAux_smul {X : A} (r : k) (a : F.obj.obj (op X)) :
    assocInvAux G H (r • a) = r • assocInvAux G H a :=
  hom_ext fun Y Z b c => by
    rw [comp'_smul, assocInvAux_tmul, assocInvAux_tmul, map_smul,
      LinearMap.smul_apply, map_smul, LinearMap.smul_apply, map_smul]
    rfl

variable (F G H) in
/-- The associator of Day convolution, from the right bracketing. -/
def assocInv : conv F (conv G H) ⟶ conv (conv F G) H :=
  desc (fun X W => LinearMap.mk₂ k
    (fun a x => (comp' (assocInvAux G H a) W x : (conv (conv F G) H).obj.obj (op (X ⊗ W))))
    (fun a a' x => congrArg (fun φ => comp' φ W x) (assocInvAux_add a a'))
    (fun r a x => congrArg (fun φ => comp' φ W x) (assocInvAux_smul r a))
    (fun a x x' => map_add (comp' (assocInvAux G H a) W) x x')
    (fun r a x => map_smul (comp' (assocInvAux G H a) W) r x))
    fun ⦃X X' W W'⦄ g h a x => by
      change comp' (assocInvAux G H (restr F g a)) W (restr (conv G H) h x) =
        restr (conv (conv F G) H) (g ⊗ₘ h) (comp' (assocInvAux G H a) W' x)
      rw [comp'_restr]
      induction x using induction with
      | zero => simp only [map_zero]; exact (map_zero (restr (conv (conv F G) H) _)).symm
      | add u v hu hv =>
        simp only [map_add]
        exact (congrArg₂ (· + ·) hu hv).trans (map_add (restr (conv (conv F G) H) _) _ _).symm
      | gen Y Z f b c =>
        rw [comp'_restr, comp'_restr, assocInvAux_tmul, assocInvAux_tmul, tmul_restr_left g a b,
          tmul_restr_left]
        change restr (conv (conv F G) H) (X ◁ h) (restr (conv (conv F G) H) (X ◁ f)
            (restr (conv (conv F G) H) (α_ X Y Z).inv
              (restr (conv (conv F G) H) ((g ▷ Y) ▷ Z) (tmul (tmul a b) c)))) =
          restr (conv (conv F G) H) (g ⊗ₘ h) (restr (conv (conv F G) H) (X' ◁ f)
            (restr (conv (conv F G) H) (α_ X' Y Z).inv (tmul (tmul a b) c)))
        simp only [restr_restr]
        congr 2
        rw [tensorHom_def', ← associator_inv_naturality_left]
        simp only [Category.assoc, whisker_exchange_assoc]

theorem assocInv_tmul {X Y Z : A} (a : F.obj.obj (op X)) (b : G.obj.obj (op Y))
    (c : H.obj.obj (op Z)) :
    comp' (assocInv F G H) (X ⊗ Y ⊗ Z) (tmul a (tmul b c)) =
      restr (conv (conv F G) H) (α_ X Y Z).inv (tmul (tmul a b) c) :=
  by rw [assocInv, desc_tmul]; exact assocInvAux_tmul a b c

variable (F G H) in
/-- The associator of Day convolution. -/
def assoc : conv (conv F G) H ≅ conv F (conv G H) where
  hom := assocHom F G H
  inv := assocInv F G H
  hom_inv_id := hom_ext₃ fun X Y Z a b c => by
    rw [comp'_comp, assocHom_tmul, comp'_restr, assocInv_tmul, restr_restr, Iso.hom_inv_id,
      restr_id, comp'_id]
  inv_hom_id := hom_ext₃' fun X Y Z a b c => by
    rw [comp'_comp, assocInv_tmul, comp'_restr, assocHom_tmul, restr_restr, Iso.inv_hom_id,
      restr_id, comp'_id]

end Assoc

section Unit

variable (k A) in
/-- The unit of Day convolution: the presheaf represented by the unit object. -/
abbrev unit : LeftModule k A := (yonedaModule k A).obj (𝟙_ A)

variable (k A) in
/-- The universal element of the unit of Day convolution. -/
def unitElt : (unit k A).obj.obj (op (𝟙_ A)) := 𝟙 (𝟙_ A)

theorem restr_unitElt {X : A} (f : X ⟶ 𝟙_ A) : restr (unit k A) f (unitElt k A) = f :=
  Category.comp_id f

variable [MonoidalPreadditive A] [MonoidalLinear k A]

variable (F) in
/-- The action of the morphisms into the unit object, from the left. -/
def leftAct (X Y : A) : (X ⟶ 𝟙_ A) →ₗ[k] F.obj.obj (op Y) →ₗ[k] F.obj.obj (op (X ⊗ Y)) :=
  LinearMap.mk₂ k (fun f a => restr F (f ▷ Y ≫ (λ_ Y).hom) a)
    (fun f f' a => by
      rw [MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, restr_add])
    (fun r f a => by rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, restr_smul])
    (fun _ a a' => map_add _ a a') (fun r _ a => map_smul _ r a)

variable (F) in
/-- The left unitor of Day convolution. -/
def leftUnitHom : conv (unit k A) F ⟶ F :=
  desc (F := unit k A) (leftAct F)
    fun ⦃X X' Y Y'⦄ g h f a => by
      have key (f : X' ⟶ 𝟙_ A) : restr F ((g ≫ f) ▷ Y ≫ (λ_ Y).hom) (restr F h a) =
          restr F (g ⊗ₘ h) (restr F (f ▷ Y' ≫ (λ_ Y').hom) a) := by
        rw [restr_restr, restr_restr]
        congr 2
        rw [tensorHom_def, comp_whiskerRight]
        simp only [Category.assoc]
        rw [← leftUnitor_naturality, whisker_exchange_assoc]
      exact key f

theorem leftUnitHom_tmul {X Y : A} (f : X ⟶ 𝟙_ A) (a : F.obj.obj (op Y)) :
    comp' (leftUnitHom F) (X ⊗ Y) (tmul (F := unit k A) f a) =
      restr F (f ▷ Y ≫ (λ_ Y).hom) a := by
  unfold leftUnitHom
  exact desc_tmul (F := unit k A) (leftAct F) _ f a

variable (F) in
/-- The left unitor of Day convolution. -/
def leftUnit : conv (unit k A) F ≅ F where
  hom := leftUnitHom F
  inv := homMk' (fun X => restr (conv (unit k A) F) (λ_ X).inv ∘ₗ
      tmul (unitElt k A)) fun {X Y} g a => by
    simp only [LinearMap.comp_apply]
    rw [tmul_restr_right, restr_restr, restr_restr, leftUnitor_inv_naturality]
  hom_inv_id := hom_ext fun X Y f a => by
    have key (f : X ⟶ 𝟙_ A) : restr (conv (unit k A) F) (λ_ (X ⊗ Y)).inv
        (tmul (unitElt k A) (restr F (f ▷ Y ≫ (λ_ Y).hom) a)) =
          tmul (restr (unit k A) f (unitElt k A)) a := by
      rw [tmul_restr_right, restr_restr, tmul_restr_left]
      congr 2
      rw [← leftUnitor_inv_naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [comp'_comp, comp'_id]
    exact (congrArg (comp' (homMk' _ _) (X ⊗ Y)) (leftUnitHom_tmul f a)).trans ((key f).trans
      (congrArg (fun f' => tmul f' a) (restr_unitElt f)))
  inv_hom_id := hom_ext_comp' fun X a => by
    change comp' (leftUnitHom F) _ (restr (conv (unit k A) F) (λ_ X).inv
      (tmul (unitElt k A) a)) = a
    refine (comp'_restr _ _ _).trans ((congrArg (restr F (λ_ X).inv)
      (leftUnitHom_tmul (𝟙 (𝟙_ A)) a)).trans ?_)
    rw [restr_restr, id_whiskerRight, Category.id_comp, Iso.inv_hom_id, restr_id]

variable (F) in
/-- The action of the morphisms into the unit object, from the right. -/
def rightAct (X Y : A) : F.obj.obj (op X) →ₗ[k] (Y ⟶ 𝟙_ A) →ₗ[k] F.obj.obj (op (X ⊗ Y)) :=
  LinearMap.mk₂ k (fun a f => restr F (X ◁ f ≫ (ρ_ X).hom) a)
    (fun a a' _ => map_add _ a a') (fun r a _ => map_smul _ r a)
    (fun a f f' => by rw [MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, restr_add])
    (fun r a f => by rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, restr_smul])

variable (F) in
/-- The right unitor of Day convolution. -/
def rightUnitHom : conv F (unit k A) ⟶ F :=
  desc (G := unit k A) (rightAct F)
    fun ⦃X X' Y Y'⦄ g h a f => by
      have key (f : Y' ⟶ 𝟙_ A) : restr F (X ◁ (h ≫ f) ≫ (ρ_ X).hom) (restr F g a) =
          restr F (g ⊗ₘ h) (restr F (X' ◁ f ≫ (ρ_ X').hom) a) := by
        rw [restr_restr, restr_restr]
        congr 2
        rw [tensorHom_def', MonoidalCategory.whiskerLeft_comp]
        simp only [Category.assoc]
        rw [← rightUnitor_naturality, whisker_exchange_assoc]
      exact key f

theorem rightUnitHom_tmul {X Y : A} (a : F.obj.obj (op X)) (f : Y ⟶ 𝟙_ A) :
    comp' (rightUnitHom F) (X ⊗ Y) (tmul (G := unit k A) a f) =
      restr F (X ◁ f ≫ (ρ_ X).hom) a := by
  unfold rightUnitHom
  exact desc_tmul (G := unit k A) (rightAct F) _ a f

variable (F) in
/-- The right unitor of Day convolution. -/
def rightUnit : conv F (unit k A) ≅ F where
  hom := rightUnitHom F
  inv := homMk' (fun X => restr (conv F (unit k A)) (ρ_ X).inv ∘ₗ
      (tmul).flip (unitElt k A)) fun {X Y} g a => by
    simp only [LinearMap.comp_apply, LinearMap.flip_apply]
    rw [tmul_restr_left, restr_restr, restr_restr, rightUnitor_inv_naturality]
  hom_inv_id := hom_ext fun X Y a f => by
    have key (f : Y ⟶ 𝟙_ A) : restr (conv F (unit k A)) (ρ_ (X ⊗ Y)).inv
        (tmul (restr F (X ◁ f ≫ (ρ_ X).hom) a) (unitElt k A)) =
          tmul a (restr (unit k A) f (unitElt k A)) := by
      rw [tmul_restr_left, restr_restr, tmul_restr_right]
      congr 2
      rw [← rightUnitor_inv_naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [comp'_comp, comp'_id]
    exact (congrArg (comp' (homMk' _ _) (X ⊗ Y)) (rightUnitHom_tmul a f)).trans ((key f).trans
      (congrArg (fun f' => tmul a f') (restr_unitElt f)))
  inv_hom_id := hom_ext_comp' fun X a => by
    change comp' (rightUnitHom F) _ (restr (conv F (unit k A)) (ρ_ X).inv
      (tmul a (unitElt k A))) = a
    refine (comp'_restr _ _ _).trans ((congrArg (restr F (ρ_ X).inv)
      (rightUnitHom_tmul a (𝟙 (𝟙_ A)))).trans ?_)
    rw [restr_restr, MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.inv_hom_id, restr_id]

end Unit

end Linear.DayTensor

end CategoryTheory
