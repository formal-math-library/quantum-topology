import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Preadditive.Opposite

/-!
# Preadditive categories split by a finite family of reflective subcategories

Let `r i : C ⥤ D i` be finitely many additive functors with fully faithful right adjoints `e i`,
orthogonal in the sense that `r j ∘ e i = 0` for `i ≠ j`, and jointly conservative. Then every
object is the finite sum of its parts `e i (r i M)`, morphisms and natural transformations may be
given part by part, each `e i` is also a left adjoint of `r i`, and adjunctions glue from the
parts.

## Main definitions

* `CategoryTheory.SplitFamily`: such a family.
* `CategoryTheory.SplitFamily.homEquiv`: morphisms are given part by part.
* `CategoryTheory.SplitFamily.natIso`: natural isomorphisms are given part by part.
* `CategoryTheory.SplitFamily.leftAdjunction`: `e i` is left adjoint to `r i`.
* `CategoryTheory.SplitFamily.whiskerIsoOfParts`, `whiskerIsoOfPartsOp`: a functor killing some
  parts only sees the others.
* `CategoryTheory.SplitFamily.adjunctionOfParts`, `adjunctionOfParts'`: adjunctions glue.
-/

noncomputable section

open CategoryTheory Limits

universe v v₁ v₂ u u₁ u₂ t

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C] {ι : Type t}
  [Finite ι] {D : ι → Type u₁} [∀ i, Category.{v₁} (D i)] [∀ i, Preadditive (D i)]
  (r : ∀ i, C ⥤ D i) (e : ∀ i, D i ⥤ C)

/-- A finite family of additive functors with fully faithful right adjoints, orthogonal and
jointly conservative. -/
structure SplitFamily where
  /-- The adjunctions. -/
  adj : ∀ i, r i ⊣ e i
  additive : ∀ i, (r i).Additive
  isIso_counit : ∀ i N, IsIso ((adj i).counit.app N)
  isZero : ∀ i j, i ≠ j → ∀ N, IsZero ((r j).obj ((e i).obj N))
  isIso : ∀ {M N : C} (f : M ⟶ N), (∀ i, IsIso ((r i).map f)) → IsIso f

namespace SplitFamily

variable {r e} (S : SplitFamily r e)
include S

/-- The map of an object to the sum of its parts. -/
def decomposeHom (M : C) : M ⟶ ⨁ fun i => (e i).obj ((r i).obj M) :=
  biproduct.lift fun i => (S.adj i).unit.app M

omit [HasFiniteBiproducts C] [Finite ι] in
lemma isIso_map_unit (i : ι) (M : C) : IsIso ((r i).map ((S.adj i).unit.app M)) := by
  have := S.isIso_counit i ((r i).obj M)
  have : IsIso ((r i).map ((S.adj i).unit.app M) ≫ (S.adj i).counit.app ((r i).obj M)) := by
    rw [(S.adj i).left_triangle_components M]
    exact inferInstanceAs (IsIso (𝟙 ((r i).obj M)))
  exact IsIso.of_isIso_comp_right _ ((S.adj i).counit.app ((r i).obj M))

/-- An object is the sum of its parts. -/
theorem isIso_decomposeHom (M : C) : IsIso (S.decomposeHom M) := by
  refine S.isIso _ fun j => ?_
  classical
  have := S.additive j
  have := S.isIso_map_unit j M
  have := Fintype.ofFinite ι
  let f : ι → C := fun i => (e i).obj ((r i).obj M)
  have hz : ∀ i, i ≠ j → (r j).map (biproduct.π f i ≫ biproduct.ι f i) = 0 := fun i hi => by
    rw [Functor.map_comp, (S.isZero i j hi _).eq_of_tgt ((r j).map (biproduct.π f i)) 0, zero_comp]
  have : IsIso ((r j).map (biproduct.π f j)) := by
    refine ⟨(r j).map (biproduct.ι f j), ?_, ?_⟩
    · rw [← Functor.map_comp, ← Functor.map_id]
      have htot : ∑ i, biproduct.π f i ≫ biproduct.ι f i = 𝟙 (⨁ f) := IsBilimit.total (biproduct.isBilimit f)
      rw [← htot, Functor.map_sum]
      exact (Finset.sum_eq_single_of_mem (f := fun i => (r j).map (biproduct.π f i ≫
        biproduct.ι f i)) j (Finset.mem_univ _) fun i _ hi => hz i hi).symm
    · rw [← Functor.map_comp, biproduct.ι_π_self, Functor.map_id]
  have : IsIso ((r j).map (S.decomposeHom M) ≫ (r j).map (biproduct.π f j)) := by
    rw [← Functor.map_comp, decomposeHom, biproduct.lift_π]
    infer_instance
  exact IsIso.of_isIso_comp_right _ ((r j).map (biproduct.π f j))

/-- An object is the sum of its parts. -/
def decompose (M : C) : M ≅ ⨁ fun i => (e i).obj ((r i).obj M) :=
  haveI := S.isIso_decomposeHom M
  asIso (S.decomposeHom M)

@[reassoc]
lemma decompose_hom_π (M : C) (i : ι) :
    (S.decompose M).hom ≫ biproduct.π (fun i => (e i).obj ((r i).obj M)) i =
      (S.adj i).unit.app M :=
  biproduct.lift_π _ _

/-- The inclusion of a part. -/
def partι (M : C) (i : ι) : (e i).obj ((r i).obj M) ⟶ M :=
  biproduct.ι (fun i => (e i).obj ((r i).obj M)) i ≫ (S.decompose M).inv

@[reassoc]
lemma partι_unit (M : C) (i : ι) : S.partι M i ≫ (S.adj i).unit.app M = 𝟙 _ := by
  rw [partι, ← S.decompose_hom_π M i, Category.assoc, Iso.inv_hom_id_assoc, biproduct.ι_π_self]

@[reassoc]
lemma map_partι (M : C) (i : ι) :
    (r i).map (S.partι M i) = (S.adj i).counit.app ((r i).obj M) := by
  have := S.isIso_map_unit i M
  rw [← cancel_mono ((r i).map ((S.adj i).unit.app M))]
  refine ((Functor.map_comp _ _ _).symm.trans ((congrArg (r i).map (S.partι_unit M i)).trans
    ((r i).map_id _))).trans ?_
  rw [← cancel_epi ((r i).map ((S.adj i).unit.app M))]
  exact (Category.comp_id _).trans ((Category.id_comp _).symm.trans
    ((congrArg (· ≫ _) ((S.adj i).left_triangle_components M).symm).trans (Category.assoc _ _ _)))

/-- Morphisms which agree on every part are equal. -/
theorem hom_ext {M N : C} {f g : M ⟶ N} (h : ∀ i, (r i).map f = (r i).map g) : f = g := by
  rw [← cancel_mono (S.decompose N).hom]
  refine biproduct.hom_ext _ _ fun i => ?_
  have nat := fun k : M ⟶ N => (S.adj i).unit.naturality k
  dsimp at nat
  rw [Category.assoc, Category.assoc, S.decompose_hom_π, nat f, nat g, h i]

/-- The morphism with given parts. -/
def glue {M N : C} (φ : ∀ i, (r i).obj M ⟶ (r i).obj N) : M ⟶ N :=
  biproduct.lift (fun i => (S.adj i).homEquiv M ((r i).obj N) (φ i)) ≫ (S.decompose N).inv

lemma map_glue {M N : C} (φ : ∀ i, (r i).obj M ⟶ (r i).obj N) (i : ι) :
    (r i).map (S.glue φ) = φ i := by
  have h : S.glue φ ≫ (S.adj i).unit.app N = (S.adj i).homEquiv M ((r i).obj N) (φ i) := by
    rw [glue, ← S.decompose_hom_π N i, Category.assoc, Iso.inv_hom_id_assoc, biproduct.lift_π]
  apply ((S.adj i).homEquiv M ((r i).obj N)).injective
  rw [← h, Adjunction.homEquiv_unit]
  exact ((S.adj i).unit.naturality (S.glue φ)).symm

/-- Morphisms are given part by part. -/
def homEquiv (M N : C) : (M ⟶ N) ≃ ∀ i, (r i).obj M ⟶ (r i).obj N where
  toFun f i := (r i).map f
  invFun := S.glue
  left_inv _ := S.hom_ext fun i => S.map_glue _ i
  right_inv φ := funext (S.map_glue φ)

/-- The isomorphism with given parts. -/
def glueIso {M N : C} (φ : ∀ i, (r i).obj M ≅ (r i).obj N) : M ≅ N where
  hom := S.glue fun i => (φ i).hom
  inv := S.glue fun i => (φ i).inv
  hom_inv_id := S.hom_ext fun i => by simp [S.map_glue]
  inv_hom_id := S.hom_ext fun i => by simp [S.map_glue]

/-- Natural isomorphisms are given part by part. -/
def natIso {B : Type u₂} [Category.{v₂} B] {F G : B ⥤ C} (φ : ∀ i, F ⋙ r i ≅ G ⋙ r i) :
    F ≅ G :=
  NatIso.ofComponents (fun X => S.glueIso fun i => (φ i).app X) fun f =>
    S.hom_ext fun i => by
      simp only [glueIso, Functor.map_comp, S.map_glue, Iso.app_hom]
      exact (φ i).hom.naturality f

lemma natIso_map {B : Type u₂} [Category.{v₂} B] {F G : B ⥤ C}
    (φ : ∀ i, F ⋙ r i ≅ G ⋙ r i) (i : ι) (X : B) :
    (r i).map ((S.natIso φ).hom.app X) = (φ i).hom.app X :=
  S.map_glue _ i

/-- The extension from a part is left adjoint to taking the part. -/
def leftAdjunction (i : ι) : e i ⊣ r i :=
  haveI := S.isIso_counit i
  haveI := S.additive
  Adjunction.mkOfHomEquiv
    { homEquiv := fun N M =>
        { toFun := fun f => inv ((S.adj i).counit.app N) ≫ (r i).map f
          invFun := fun g => (e i).map g ≫ S.partι M i
          left_inv := fun f => S.hom_ext fun j => by
            by_cases hj : i = j
            · subst hj
              have nat := fun {X Y : D i} (k : X ⟶ Y) => (S.adj i).counit.naturality k
              dsimp at nat
              simp only [Functor.map_comp, S.map_partι, Category.assoc, nat]
              have h : (r i).map ((e i).map ((S.adj i).counit.app N)) =
                  (S.adj i).counit.app ((r i).obj ((e i).obj N)) :=
                (cancel_mono ((S.adj i).counit.app N)).1 (nat ((S.adj i).counit.app N))
              rw [← cancel_epi ((r i).map ((e i).map ((S.adj i).counit.app N))),
                ← Functor.map_comp_assoc, ← Functor.map_comp, IsIso.hom_inv_id, Functor.map_id,
                Functor.map_id, h]
              exact (Category.id_comp _)
            · exact (S.isZero i j hj N).eq_of_src _ _
          right_inv := fun g => by simp [S.map_partι] }
      homEquiv_naturality_left_symm := fun f g => by
        simp only [Equiv.coe_fn_symm_mk, Functor.map_comp, Category.assoc]
      homEquiv_naturality_right := fun f g => by
        simp only [Equiv.coe_fn_mk, Functor.map_comp, Category.assoc] }

@[reassoc]
lemma partι_unit_of_ne (M : C) {i j : ι} (h : i ≠ j) :
    S.partι M i ≫ (S.adj j).unit.app M = 0 := by
  rw [partι, ← S.decompose_hom_π M j, Category.assoc, Iso.inv_hom_id_assoc,
    biproduct.ι_π_ne _ h]

lemma sum_unit_partι [Fintype ι] (M : C) :
    ∑ i, (S.adj i).unit.app M ≫ S.partι M i = 𝟙 M := by
  classical
  refine S.hom_ext fun j => ?_
  have := S.additive j
  rw [Functor.map_sum, Finset.sum_eq_single j]
  · exact ((r j).map_comp _ _).trans ((congrArg (_ ≫ ·) (S.map_partι M j)).trans
      (((S.adj j).left_triangle_components M).trans ((r j).map_id M).symm))
  · intro i _ hi
    rw [Functor.map_comp, (S.isZero i j hi _).eq_of_tgt ((r j).map ((S.adj i).unit.app M)) 0,
      zero_comp]
  · simp

@[reassoc]
lemma partι_naturality {M M' : C} (f : M ⟶ M') (i : ι) :
    S.partι M i ≫ f = (e i).map ((r i).map f) ≫ S.partι M' i :=
  S.hom_ext fun j => by
    by_cases hj : i = j
    · subst hj
      simp only [Functor.map_comp, S.map_partι]
      exact ((S.adj i).counit.naturality ((r i).map f)).symm
    · exact (S.isZero i j hj _).eq_of_src _ _

variable {E : Type u₂} [Category.{v₂} E] [Preadditive E] (F : C ⥤ E) [F.Additive]

/-- Maps out of an additive image of an object are given on the parts. -/
def mapOutEquiv (M : C) (Y : E) :
    (F.obj M ⟶ Y) ≃ ∀ i, F.obj ((e i).obj ((r i).obj M)) ⟶ Y where
  toFun f i := F.map (S.partι M i) ≫ f
  invFun φ :=
    letI := Fintype.ofFinite ι
    ∑ i, F.map ((S.adj i).unit.app M) ≫ φ i
  left_inv f := by
    let := Fintype.ofFinite ι
    simp only [← Category.assoc, ← Functor.map_comp, ← Preadditive.sum_comp, ← Functor.map_sum,
      S.sum_unit_partι, Functor.map_id, Category.id_comp]
  right_inv φ := by
    classical
    let := Fintype.ofFinite ι
    funext i
    dsimp only
    rw [Preadditive.comp_sum, Finset.sum_eq_single i]
    · rw [← Functor.map_comp_assoc, S.partι_unit, Functor.map_id, Category.id_comp]
    · intro j _ hj
      rw [← Functor.map_comp_assoc, S.partι_unit_of_ne M (Ne.symm hj), Functor.map_zero, zero_comp]
    · simp

/-- Maps into an additive image of an object are given on the parts. -/
def mapInEquiv (Y : E) (M : C) :
    (Y ⟶ F.obj M) ≃ ∀ i, Y ⟶ F.obj ((e i).obj ((r i).obj M)) where
  toFun f i := f ≫ F.map ((S.adj i).unit.app M)
  invFun φ :=
    letI := Fintype.ofFinite ι
    ∑ i, φ i ≫ F.map (S.partι M i)
  left_inv f := by
    let := Fintype.ofFinite ι
    simp only [Category.assoc, ← Functor.map_comp, ← Preadditive.comp_sum, ← Functor.map_sum,
      S.sum_unit_partι, Functor.map_id, Category.comp_id]
  right_inv φ := by
    classical
    let := Fintype.ofFinite ι
    funext i
    dsimp only
    rw [Preadditive.sum_comp, Finset.sum_eq_single i]
    · rw [Category.assoc, ← Functor.map_comp, S.partι_unit, Functor.map_id, Category.comp_id]
    · intro j _ hj
      rw [Category.assoc, ← Functor.map_comp, S.partι_unit_of_ne M hj, Functor.map_zero, comp_zero]
    · simp

section Support

variable {F} {s : Set ι} (hF : ∀ i, i ∉ s → ∀ N, IsZero (F.obj ((e i).obj N)))
include hF

/-- An additive functor killing some parts only sees the others. -/
theorem map_eq_of_parts {M M' : C} {f g : M ⟶ M'}
    (h : ∀ i ∈ s, (r i).map f = (r i).map g) : F.map f = F.map g := by
  let := Fintype.ofFinite ι
  rw [← Category.id_comp f, ← Category.id_comp g, ← S.sum_unit_partι M, Preadditive.sum_comp,
    Preadditive.sum_comp, F.map_sum, F.map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Category.assoc, Category.assoc]
  by_cases hi : i ∈ s
  · rw [S.partι_naturality, S.partι_naturality, h i hi]
  · rw [F.map_comp, F.map_comp _ (S.partι M i ≫ g)]
    exact congrArg _ ((hF i hi _).eq_of_src _ _)

/-- After an additive functor killing some parts, a natural isomorphism need only be given on the
others. -/
def whiskerIsoOfParts {B : Type*} [Category B] {Φ Φ' : B ⥤ C}
    (φ : ∀ i ∈ s, Φ ⋙ r i ≅ Φ' ⋙ r i) : Φ ⋙ F ≅ Φ' ⋙ F :=
  open Classical in
  haveI := S.additive
  NatIso.ofComponents
    (fun X =>
      { hom := F.map (S.glue fun i => if hi : i ∈ s then (φ i hi).hom.app X else 0)
        inv := F.map (S.glue fun i => if hi : i ∈ s then (φ i hi).inv.app X else 0)
        hom_inv_id := (F.map_comp _ _).symm.trans ((S.map_eq_of_parts hF fun i hi => by
          rw [Functor.map_comp, S.map_glue, S.map_glue, dif_pos hi, dif_pos hi,
            Iso.hom_inv_id_app, Functor.map_id]
          rfl).trans (F.map_id _))
        inv_hom_id := (F.map_comp _ _).symm.trans ((S.map_eq_of_parts hF fun i hi => by
          rw [Functor.map_comp, S.map_glue, S.map_glue, dif_pos hi, dif_pos hi,
            Iso.inv_hom_id_app, Functor.map_id]
          rfl).trans (F.map_id _)) })
    fun f => (F.map_comp _ _).symm.trans ((S.map_eq_of_parts hF fun i hi => by
      rw [Functor.map_comp, Functor.map_comp, S.map_glue, S.map_glue, dif_pos hi, dif_pos hi]
      exact (φ i hi).hom.naturality f).trans (F.map_comp _ _))

end Support

omit [Preadditive C] [HasFiniteBiproducts C] [Finite ι] [∀ i, Preadditive (D i)] [Preadditive E]
  S in
lemma isZero_op_obj {F : Cᵒᵖ ⥤ E} {i : ι} (hF : ∀ N, IsZero (F.obj (Opposite.op ((e i).obj N))))
    (N : D i) : IsZero (F.rightOp.obj ((e i).obj N)) :=
  (hF N).op

/-- After a contravariant additive functor killing some parts, a natural isomorphism need only be
given on the others. -/
def whiskerIsoOfPartsOp {F : Cᵒᵖ ⥤ E} [F.Additive] {s : Set ι}
    (hF : ∀ i, i ∉ s → ∀ N, IsZero (F.obj (Opposite.op ((e i).obj N))))
    {B : Type*} [Category B] {Φ Φ' : B ⥤ C} (φ : ∀ i ∈ s, Φ ⋙ r i ≅ Φ' ⋙ r i) :
    Φ.op ⋙ F ≅ Φ'.op ⋙ F :=
  haveI : F.rightOp.Additive := ⟨fun {_ _ _ _} => congrArg Quiver.Hom.op F.map_add⟩
  let ψ := S.whiskerIsoOfParts (F := F.rightOp) (fun i hi => isZero_op_obj (hF i hi)) φ
  NatIso.ofComponents (fun X => (ψ.app X.unop).unop.symm)
    fun f => Quiver.Hom.op_inj (ψ.inv.naturality f.unop).symm

/-- An adjunction with an additive left adjoint glues from the parts. -/
def adjunctionOfParts {G : E ⥤ C} (a : ∀ i, e i ⋙ F ⊣ G ⋙ r i) : F ⊣ G :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun M Y => (S.mapOutEquiv F M Y).trans
        ((Equiv.piCongrRight fun i => (a i).homEquiv ((r i).obj M) Y).trans
          (S.homEquiv M (G.obj Y)).symm)
      homEquiv_naturality_left_symm := fun {M M' Y} f g => by
        apply (S.mapOutEquiv F M Y).injective
        simp only [Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
        funext i
        have h := congrFun ((S.mapOutEquiv F M' Y).apply_symm_apply
          fun i => ((a i).homEquiv ((r i).obj M') Y).symm ((r i).map g)) i
        simp only [mapOutEquiv, Equiv.coe_fn_mk] at h
        change ((a i).homEquiv _ _).symm ((r i).map (f ≫ g)) = F.map (S.partι M i) ≫ F.map f ≫ _
        rw [Functor.map_comp, ← Functor.map_comp_assoc, S.partι_naturality, Functor.map_comp,
          Category.assoc]
        exact ((a i).homEquiv_naturality_left_symm _ _).trans
          (congrArg (F.map ((e i).map ((r i).map f)) ≫ ·) h.symm)
      homEquiv_naturality_right := fun {M Y Y'} f g => by
        refine S.hom_ext fun i => ?_
        simp only [Equiv.trans_apply]
        change (r i).map (S.glue _) = (r i).map (S.glue _ ≫ G.map g)
        rw [Functor.map_comp, S.map_glue, S.map_glue]
        change (a i).homEquiv _ _ (F.map (S.partι M i) ≫ f ≫ g) = _
        rw [← Category.assoc]
        exact (a i).homEquiv_naturality_right _ g }

/-- An adjunction with an additive right adjoint glues from the parts. -/
def adjunctionOfParts' {G : E ⥤ C} (a : ∀ i, G ⋙ r i ⊣ e i ⋙ F) : G ⊣ F :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun Y M => (S.homEquiv (G.obj Y) M).trans
        ((Equiv.piCongrRight fun i => (a i).homEquiv Y ((r i).obj M)).trans
          (S.mapInEquiv F Y M).symm)
      homEquiv_naturality_left_symm := fun {Y Y' M} f g => by
        refine S.hom_ext fun i => ?_
        simp only [Equiv.symm_trans_apply, Equiv.symm_symm]
        change (r i).map (S.glue _) = (r i).map (G.map f ≫ S.glue _)
        rw [Functor.map_comp, S.map_glue, S.map_glue]
        change ((a i).homEquiv _ _).symm ((f ≫ g) ≫ F.map ((S.adj i).unit.app M)) = _
        rw [Category.assoc]
        exact (a i).homEquiv_naturality_left_symm f _
      homEquiv_naturality_right := fun {Y M M'} g h => by
        let := Fintype.ofFinite ι
        simp only [Equiv.trans_apply]
        change ∑ i, (a i).homEquiv Y _ ((r i).map (g ≫ h)) ≫ F.map (S.partι M' i) =
          (∑ i, (a i).homEquiv Y _ ((r i).map g) ≫ F.map (S.partι M i)) ≫ F.map h
        rw [Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Category.assoc, ← Functor.map_comp, S.partι_naturality, Functor.map_comp,
          Functor.map_comp]
        exact ((congrArg (· ≫ _) ((a i).homEquiv_naturality_right _ _)).trans
          (Category.assoc _ _ _)) }

end SplitFamily

end CategoryTheory
