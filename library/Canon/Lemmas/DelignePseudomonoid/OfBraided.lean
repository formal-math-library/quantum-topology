/-
The cells on a finite semisimple braided linear category in the Deligne monoidal bicategory.
-/
import Canon.Lemmas.DelignePseudomonoid.Extension
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The cells of a braided monoidal linear category

Let `A` be a finite semisimple `k`-linear category with a `k`-bilinear braided monoidal
structure and `V` a Deligne symmetric monoidal structure.

* `DeligneSymMonBicat.BraidedCells V A`: a 1-cell `m : A ⊗ A → A` with `m (x ⊠ y) ≅ x ⊗ y`, a
  1-cell `e : 1 → A` with `e 1 ≅ 𝟙`, and invertible 2-cells whose components at the pure tensors
  are the associator, the unitors and the braiding of `A`.
* `DeligneSymMonBicat.BraidedCells.assocIso`, `leftUnitIso`, `rightUnitIso`, `braidIso`: the
  isomorphisms between the values of `m` which these components are.
* `DeligneSymMonBicat.nonempty_braidedCells`: such cells exist.
-/

universe w v u

open CategoryTheory Bicategory MonoidalCategory
open scoped CategoryTheory.Prod TensorProduct

namespace CategoryTheory.FinSemisimpleLinCat

variable {k : Type w} [Field k]

namespace DeligneSymMonBicat

variable (V : DeligneSymMonBicat.{w, v, u} k) {C D : FinSemisimpleLinCat.{w, v, u} k}

/-- The pure tensor of two isomorphisms. -/
def pureIso {x x' : C} {y y' : D} (f : x ≅ x') (g : y ≅ y') :
    V.box.pure x y ≅ V.box.pure x' y' where
  hom := V.box.pureHom f.hom g.hom
  inv := V.box.pureHom f.inv g.inv
  hom_inv_id := by rw [← DeligneBox.pureHom_comp, f.hom_inv_id, g.hom_inv_id, DeligneBox.pureHom_id]
  inv_hom_id := by rw [← DeligneBox.pureHom_comp, f.inv_hom_id, g.inv_hom_id, DeligneBox.pureHom_id]

section Natural

variable {A : FinSemisimpleLinCat.{w, v, u} k} (m : V.monoidal.tensorObj A A ⟶ A)

/-- The images under `m` of pure tensors of morphisms compose factorwise. -/
theorem map_pureHom_comp {x x' x'' y y' y'' : A} (f : x ⟶ x') (f' : x' ⟶ x'') (g : y ⟶ y')
    (g' : y' ⟶ y'') :
    m.functor.map (V.box.pureHom f g) ≫ m.functor.map (V.box.pureHom f' g') =
      m.functor.map (V.box.pureHom (f ≫ f') (g ≫ g')) :=
  (m.functor.map_comp _ _).symm.trans (congrArg m.functor.map (V.box.pureHom_comp f f' g g').symm)

/-- The identification `(F ⊗ G)(x ⊠ y) ≅ F x ⊠ G y` is natural. -/
theorem mapPure_natural {C C' D D' : FinSemisimpleLinCat.{w, v, u} k} (F : C ⟶ C') (G : D ⟶ D')
    {x x' : C} {y y' : D} (f : x ⟶ x') (g : y ⟶ y') :
    (V.monoidal.tensorHom F G).functor.map (V.box.pureHom f g) ≫ (V.box.mapPure F G x' y').hom =
      (V.box.mapPure F G x y).hom ≫ V.box.pureHom (F.functor.map f) (G.functor.map g) :=
  (V.box.boxMap F G).hom.naturality (X := (x, y)) (Y := (x', y')) (f ×ₘ g)

/-- The right-hand side of the associativity isomorphism is natural. -/
theorem assocTarget_natural {x x' y y' z z' : A} (f : x ⟶ x') (g : y ⟶ y') (h : z ⟶ z') :
    (V.monoidal.assocApp A A A ≫ V.monoidal.tensorHom (𝟙 A) m ≫ m).functor.map
        (V.box.pureHom (V.box.pureHom f g) h) ≫
      (m.functor.mapIso ((V.monoidal.tensorHom (𝟙 A) m).functor.mapIso (V.assocPure x' y' z') ≪≫
        V.box.mapPure (𝟙 A) m x' (V.box.pure y' z'))).hom =
    (m.functor.mapIso ((V.monoidal.tensorHom (𝟙 A) m).functor.mapIso (V.assocPure x y z) ≪≫
        V.box.mapPure (𝟙 A) m x (V.box.pure y z))).hom ≫
      m.functor.map (V.box.pureHom f (m.functor.map (V.box.pureHom g h))) := by
  have h2 : (V.monoidal.tensorHom (𝟙 A) m).functor.map
        ((V.monoidal.assocApp A A A).functor.map (V.box.pureHom (V.box.pureHom f g) h)) ≫
      (V.monoidal.tensorHom (𝟙 A) m).functor.map (V.assocPure x' y' z').hom ≫
        (V.box.mapPure (𝟙 A) m x' (V.box.pure y' z')).hom =
      (V.monoidal.tensorHom (𝟙 A) m).functor.map (V.assocPure x y z).hom ≫
        (V.box.mapPure (𝟙 A) m x (V.box.pure y z)).hom ≫
          V.box.pureHom f (m.functor.map (V.box.pureHom g h)) := by
    rw [← Functor.map_comp_assoc, V.assocPure_natural, Functor.map_comp_assoc, mapPure_natural]
    rfl
  have h2' := congrArg m.functor.map h2
  simp only [Functor.map_comp] at h2'
  simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc]
  exact h2'

omit m in
/-- A composite `u ≫ v ≫ t⁻¹` of three isomorphisms is natural when each of them is. -/
theorem conj_natural {P P' R R' S S' Q Q' : A} {a : P ⟶ P'} {b : Q ⟶ Q'} {a' : R ⟶ R'}
    {b' : S ⟶ S'} {u : P ≅ R} {u' : P' ≅ R'} {v : R ≅ S} {v' : R' ≅ S'} {t : Q ≅ S}
    {t' : Q' ≅ S'} (hu : a ≫ u'.hom = u.hom ≫ a') (hv : a' ≫ v'.hom = v.hom ≫ b')
    (ht : b ≫ t'.hom = t.hom ≫ b') :
    a ≫ (u' ≪≫ v' ≪≫ t'.symm).hom = (u ≪≫ v ≪≫ t.symm).hom ≫ b := by
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [reassoc_of% hu, reassoc_of% hv]
  congr 2
  rw [Iso.comp_inv_eq, Category.assoc, ht, Iso.inv_hom_id_assoc]

end Natural

variable (A : FinSemisimpleLinCat.{w, v, u} k) [MonoidalCategory A] [BraidedCategory A]

/-- Cells on `A` in `LinCat^ss_k` which give to `A` its braided monoidal structure: the product
and the unit on the generators, and the components of the 2-cells at the pure tensors, read
through the identifications of the structure 1-cells, are those of `A`. -/
structure BraidedCells where
  /-- The multiplication. -/
  m : V.monoidal.tensorObj A A ⟶ A
  /-- The unit. -/
  e : V.monoidal.tensorUnit.unit ⟶ A
  /-- The associator cell. -/
  α : V.monoidal.tensorHom m (𝟙 A) ≫ m ≅
    V.monoidal.assocApp A A A ≫ V.monoidal.tensorHom (𝟙 A) m ≫ m
  /-- The left unitor cell. -/
  l : V.monoidal.tensorHom e (𝟙 A) ≫ m ≅ V.monoidal.tensorUnit.lApp A
  /-- The right unitor cell. -/
  r : V.monoidal.tensorHom (𝟙 A) e ≫ m ≅ V.monoidal.tensorUnit.rApp A
  /-- The braiding cell. -/
  c : m ≅ V.symmetric.braiding.bApp A A ≫ m
  /-- `x ⊗ y ≅ m (x ⊠ y)`. -/
  μ (x y : A) : x ⊗ y ≅ m.functor.obj (V.box.pure x y)
  μ_natural {x x' y y' : A} (f : x ⟶ x') (g : y ⟶ y') :
    (f ⊗ₘ g) ≫ (μ x' y').hom = (μ x y).hom ≫ m.functor.map (V.box.pureHom f g)
  /-- `𝟙 ≅ e 1`. -/
  ν : 𝟙_ A ≅ e.functor.obj V.unitObj
  assoc_pure (x y z : A) :
    appIso α (V.box.pure (V.box.pure x y) z) =
      m.functor.mapIso (V.box.mapPure m (𝟙 A) (V.box.pure x y) z) ≪≫
        (m.functor.mapIso (V.pureIso (μ x y).symm (Iso.refl z)) ≪≫ (μ (x ⊗ y) z).symm ≪≫
          α_ x y z ≪≫ μ x (y ⊗ z) ≪≫ m.functor.mapIso (V.pureIso (Iso.refl x) (μ y z))) ≪≫
        (m.functor.mapIso ((V.monoidal.tensorHom (𝟙 A) m).functor.mapIso (V.assocPure x y z) ≪≫
          V.box.mapPure (𝟙 A) m x (V.box.pure y z))).symm
  leftUnit_pure (x : A) :
    appIso l (V.box.pure V.unitObj x) =
      m.functor.mapIso (V.box.mapPure e (𝟙 A) V.unitObj x) ≪≫
        (m.functor.mapIso (V.pureIso ν.symm (Iso.refl x)) ≪≫ (μ (𝟙_ A) x).symm ≪≫ λ_ x) ≪≫
        (V.leftPure x).symm
  rightUnit_pure (x : A) :
    appIso r (V.box.pure x V.unitObj) =
      m.functor.mapIso (V.box.mapPure (𝟙 A) e x V.unitObj) ≪≫
        (m.functor.mapIso (V.pureIso (Iso.refl x) ν.symm) ≪≫ (μ x (𝟙_ A)).symm ≪≫ ρ_ x) ≪≫
        (V.rightPure x).symm
  braid_pure (x y : A) :
    appIso c (V.box.pure x y) =
      (μ x y).symm ≪≫ (β_ x y ≪≫ μ y x) ≪≫ (m.functor.mapIso (V.braidPure x y)).symm

variable [MonoidalPreadditive A] [MonoidalLinear k A]

/-- The cells of a braided monoidal linear structure on a finite semisimple category exist. -/
theorem nonempty_braidedCells : Nonempty (V.BraidedCells A) := by
  obtain ⟨m, ⟨i⟩⟩ := V.box.exists_hom_of_bilinear (A := A) (MonoidalCategory.tensor A)
    fun X X' Y Y' => ⟨TensorProduct.lift (LinearMap.mk₂ k (fun f g => f ⊗ₘ g)
      (fun f f' g => by simp [tensorHom_def]) (fun a f g => by simp [tensorHom_def])
      (fun f g g' => by simp [tensorHom_def]) (fun a f g => by simp [tensorHom_def])),
      fun f g => TensorProduct.lift.tmul f g⟩
  let mf {x x' y y' : A} (f : x ⟶ x') (g : y ⟶ y') := m.functor.map (V.box.pureHom f g)
  let μ : ∀ x y : A, x ⊗ y ≅ m.functor.obj (V.box.pure x y) := fun x y => (i.app (x, y)).symm
  have μn : ∀ {x x' y y' : A} (f : x ⟶ x') (g : y ⟶ y'),
      (f ⊗ₘ g) ≫ (μ x' y').hom = (μ x y).hom ≫ mf f g :=
    fun {x x' y y'} f g => i.inv.naturality (X := (x, y)) (Y := (x', y')) (f ×ₘ g)
  have μn' : ∀ {x x' y y' : A} (f : x ⟶ x') (g : y ⟶ y'),
      mf f g ≫ (μ x' y').inv = (μ x y).inv ≫ (f ⊗ₘ g) := fun f g => by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, μn]
  obtain ⟨e, ⟨ν⟩⟩ := V.exists_hom_of_obj (A := A) (𝟙_ A)
  obtain ⟨α, hα⟩ := V.box.exists_iso_of_pure₃
    (F := V.monoidal.tensorHom m (𝟙 A) ≫ m)
    (F' := V.monoidal.assocApp A A A ≫ V.monoidal.tensorHom (𝟙 A) m ≫ m)
    (fun x y z => m.functor.mapIso (V.box.mapPure m (𝟙 A) (V.box.pure x y) z) ≪≫
      (m.functor.mapIso (V.pureIso (μ x y).symm (Iso.refl z)) ≪≫ (μ (x ⊗ y) z).symm ≪≫ α_ x y z ≪≫
        μ x (y ⊗ z) ≪≫ m.functor.mapIso (V.pureIso (Iso.refl x) (μ y z))) ≪≫
      (m.functor.mapIso ((V.monoidal.tensorHom (𝟙 A) m).functor.mapIso (V.assocPure x y z) ≪≫
        V.box.mapPure (𝟙 A) m x (V.box.pure y z))).symm)
    fun {x x' y y' z z'} f g h => by
      refine conj_natural (a' := mf (mf f g) h)
        (b' := mf f (mf g h)) ?_ ?_ (V.assocTarget_natural m f g h)
      · exact ((m.functor.map_comp _ _).symm.trans (congrArg m.functor.map
          (V.mapPure_natural m (𝟙 A) (V.box.pureHom f g) h))).trans (m.functor.map_comp _ _)
      · simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, pureIso, Iso.refl_hom, Category.assoc]
        rw [← Category.assoc, map_pureHom_comp, μn', Category.comp_id, ← Category.id_comp h,
          ← map_pureHom_comp]
        simp only [Category.assoc, Category.id_comp]
        rw [reassoc_of% μn', associator_naturality_assoc, reassoc_of% μn, map_pureHom_comp,
          μn, Category.comp_id, map_pureHom_comp, Category.id_comp]
  obtain ⟨l, hl⟩ := V.exists_iso_of_unit_pure (F := V.monoidal.tensorHom e (𝟙 A) ≫ m)
    (F' := V.monoidal.tensorUnit.lApp A)
    (fun x => m.functor.mapIso (V.box.mapPure e (𝟙 A) V.unitObj x) ≪≫
      (m.functor.mapIso (V.pureIso ν (Iso.refl x)) ≪≫ (μ (𝟙_ A) x).symm ≪≫ λ_ x) ≪≫ (V.leftPure x).symm)
    fun {x x'} g => by
      refine conj_natural (a' := mf (𝟙 _) g) (b' := g) ?_ ?_ (V.leftPure_natural g)
      · refine (((m.functor.map_comp _ _).symm.trans (congrArg m.functor.map
          (V.mapPure_natural e (𝟙 A) (𝟙 V.unitObj) g))).trans (m.functor.map_comp _ _)).trans ?_
        rw [e.functor.map_id]
        rfl
      · simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, pureIso, Iso.refl_hom, Category.assoc]
        rw [← Category.assoc, map_pureHom_comp, Category.id_comp, Category.comp_id,
          ← Category.comp_id ν.hom, ← Category.id_comp g, ← map_pureHom_comp]
        simp only [Category.assoc, Category.id_comp, Category.comp_id]
        rw [reassoc_of% μn', id_tensorHom, MonoidalCategory.leftUnitor_naturality]
  obtain ⟨r, hr⟩ := V.exists_iso_of_pure_unit (F := V.monoidal.tensorHom (𝟙 A) e ≫ m)
    (F' := V.monoidal.tensorUnit.rApp A)
    (fun x => m.functor.mapIso (V.box.mapPure (𝟙 A) e x V.unitObj) ≪≫
      (m.functor.mapIso (V.pureIso (Iso.refl x) ν) ≪≫ (μ x (𝟙_ A)).symm ≪≫ ρ_ x) ≪≫ (V.rightPure x).symm)
    fun {x x'} g => by
      refine conj_natural (a' := mf g (𝟙 _)) (b' := g) ?_ ?_ (V.rightPure_natural g)
      · refine (((m.functor.map_comp _ _).symm.trans (congrArg m.functor.map
          (V.mapPure_natural (𝟙 A) e g (𝟙 V.unitObj)))).trans (m.functor.map_comp _ _)).trans ?_
        rw [e.functor.map_id]
        rfl
      · simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, pureIso, Iso.refl_hom, Category.assoc]
        rw [← Category.assoc, map_pureHom_comp, Category.id_comp, Category.comp_id,
          ← Category.comp_id ν.hom, ← Category.id_comp g, ← map_pureHom_comp]
        simp only [Category.assoc, Category.id_comp, Category.comp_id]
        rw [reassoc_of% μn', tensorHom_id, MonoidalCategory.rightUnitor_naturality]
  obtain ⟨c, hc⟩ := V.box.exists_iso_of_pure (F := m)
    (F' := V.symmetric.braiding.bApp A A ≫ m)
    (fun x y => (μ x y).symm ≪≫ (β_ x y ≪≫ μ y x) ≪≫ (m.functor.mapIso (V.braidPure x y)).symm)
    fun {x x' y y'} f g => conj_natural (μn' f g)
      (by simp only [Iso.trans_hom, Category.assoc]
          rw [BraidedCategory.braiding_naturality_assoc, μn])
      (((m.functor.map_comp _ _).symm.trans (congrArg m.functor.map
        (V.braidPure_natural f g))).trans (m.functor.map_comp _ _))
  exact ⟨{ m := m, e := e, α := α, l := l, r := r, c := c, μ := μ, μ_natural := μn,
           ν := ν.symm, assoc_pure := hα, leftUnit_pure := hl, rightUnit_pure := hr,
           braid_pure := hc }⟩

variable {V A}

omit [MonoidalPreadditive A] [MonoidalLinear k A]

/-- The value of the multiplication at a pure tensor. -/
abbrev BraidedCells.mul (K : V.BraidedCells A) (x y : A) : A := K.m.functor.obj (V.box.pure x y)

/-- The image under the multiplication of a pure tensor of morphisms. -/
abbrev BraidedCells.mulMap (K : V.BraidedCells A) {x x' y y' : A} (f : x ⟶ x') (g : y ⟶ y') :
    K.mul x y ⟶ K.mul x' y' :=
  K.m.functor.map (V.box.pureHom f g)

/-- The associativity isomorphism of the cells: the associator of `A`, read through `μ`. -/
def BraidedCells.assocIso (K : V.BraidedCells A) (x y z : A) :
    K.mul (K.mul x y) z ≅ K.mul x (K.mul y z) :=
  K.m.functor.mapIso (V.pureIso (K.μ x y).symm (Iso.refl z)) ≪≫ (K.μ (x ⊗ y) z).symm ≪≫
    α_ x y z ≪≫ K.μ x (y ⊗ z) ≪≫ K.m.functor.mapIso (V.pureIso (Iso.refl x) (K.μ y z))

/-- The left unit isomorphism of the cells: the left unitor of `A`, read through `μ` and `ν`. -/
def BraidedCells.leftUnitIso (K : V.BraidedCells A) (x : A) :
    K.mul (K.e.functor.obj V.unitObj) x ≅ x :=
  K.m.functor.mapIso (V.pureIso K.ν.symm (Iso.refl x)) ≪≫ (K.μ (𝟙_ A) x).symm ≪≫ λ_ x

/-- The right unit isomorphism of the cells: the right unitor of `A`, read through `μ` and `ν`. -/
def BraidedCells.rightUnitIso (K : V.BraidedCells A) (x : A) :
    K.mul x (K.e.functor.obj V.unitObj) ≅ x :=
  K.m.functor.mapIso (V.pureIso (Iso.refl x) K.ν.symm) ≪≫ (K.μ x (𝟙_ A)).symm ≪≫ ρ_ x

/-- The braiding isomorphism of the cells: the braiding of `A`, read through `μ`. -/
def BraidedCells.braidIso (K : V.BraidedCells A) (x y : A) : K.mul x y ≅ K.mul y x :=
  (K.μ x y).symm ≪≫ β_ x y ≪≫ K.μ y x

/-- The component of the associator cell at a pure tensor, through the associativity
isomorphism. -/
theorem BraidedCells.appIso_assoc (K : V.BraidedCells A) (x y z : A) :
    appIso K.α (V.box.pure (V.box.pure x y) z) =
      K.m.functor.mapIso (V.box.mapPure K.m (𝟙 A) (V.box.pure x y) z) ≪≫ K.assocIso x y z ≪≫
        (K.m.functor.mapIso ((V.monoidal.tensorHom (𝟙 A) K.m).functor.mapIso (V.assocPure x y z) ≪≫
          V.box.mapPure (𝟙 A) K.m x (V.box.pure y z))).symm :=
  K.assoc_pure x y z

/-- The component of the left unitor cell at a pure tensor, through the left unit isomorphism. -/
theorem BraidedCells.appIso_leftUnit (K : V.BraidedCells A) (x : A) :
    appIso K.l (V.box.pure V.unitObj x) =
      K.m.functor.mapIso (V.box.mapPure K.e (𝟙 A) V.unitObj x) ≪≫ K.leftUnitIso x ≪≫
        (V.leftPure x).symm :=
  K.leftUnit_pure x

/-- The component of the right unitor cell at a pure tensor, through the right unit
isomorphism. -/
theorem BraidedCells.appIso_rightUnit (K : V.BraidedCells A) (x : A) :
    appIso K.r (V.box.pure x V.unitObj) =
      K.m.functor.mapIso (V.box.mapPure (𝟙 A) K.e x V.unitObj) ≪≫ K.rightUnitIso x ≪≫
        (V.rightPure x).symm :=
  K.rightUnit_pure x

/-- The component of the braiding cell at a pure tensor, through the braiding isomorphism. -/
theorem BraidedCells.appIso_braid (K : V.BraidedCells A) (x y : A) :
    appIso K.c (V.box.pure x y) =
      K.braidIso x y ≪≫ (K.m.functor.mapIso (V.braidPure x y)).symm := by
  rw [K.braid_pure, braidIso]
  simp only [Iso.trans_assoc]

/-- A product of morphisms is the tensor product of `A`, read through `μ`. -/
theorem BraidedCells.mulMap_eq (K : V.BraidedCells A) {x x' y y' : A} (f : x ⟶ x') (g : y ⟶ y') :
    K.mulMap f g = (K.μ x y).inv ≫ (f ⊗ₘ g) ≫ (K.μ x' y').hom := by
  rw [K.μ_natural, Iso.inv_hom_id_assoc]

/-- The associativity isomorphism of the cells, as a composite of morphisms of `A`. -/
theorem BraidedCells.assocIso_hom (K : V.BraidedCells A) (x y z : A) :
    (K.assocIso x y z).hom =
      (K.μ (K.mul x y) z).inv ≫ (K.μ x y).inv ▷ z ≫ (α_ x y z).hom ≫ x ◁ (K.μ y z).hom ≫
        (K.μ x (K.mul y z)).hom := by
  simp only [assocIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, pureIso, Iso.refl_hom]
  change K.mulMap (K.μ x y).inv (𝟙 z) ≫ (K.μ (x ⊗ y) z).inv ≫ (α_ x y z).hom ≫
    (K.μ x (y ⊗ z)).hom ≫ K.mulMap (𝟙 x) (K.μ y z).hom = _
  simp only [K.mulMap_eq, id_tensorHom, tensorHom_id, Category.assoc, Iso.hom_inv_id_assoc]

end DeligneSymMonBicat

end CategoryTheory.FinSemisimpleLinCat
