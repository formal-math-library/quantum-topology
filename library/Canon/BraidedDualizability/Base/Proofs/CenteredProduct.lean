import Canon.BraidedDualizability.Base.Proofs.AlgebraProduct
import Canon.BraidedDualizability.Base.Proofs.Centered
import Canon.BraidedDualizability.Base.Proofs.ComponentwiseCrossing
import Canon.BraidedDualizability.Base.Proofs.ExternalProduct
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.ProductStructure.Bimodule

/-!
# Products of centered bimodule categories

A `PrTensor.CentralAlg.Product` gives, on the slots, a `Canon.CentralAlgebraProduct`. So two
centered bimodule categories have a `Canon.CenteredBimoduleProduct` over it, and this is a
`PrTensor.CenteredBimod.Product`: its centered structure at pairs, built from the slots, is the
pair of the centered structures.
-/

universe u

namespace BraidedDualizability

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor Canon.Bridge.PrTensorCells
open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal brBraided bimoduleCategory
  carrier_monoidalPreadditive carrier_monoidalLinear leftFunctorMonoidal rightFunctorMonoidal
  algLeftMonoidal algRightMonoidal

variable {k : Type u} [Field k] {A A' AA B B' BB : BrTensCat k} {C : CentralAlg A B}
  {C' : CentralAlg A' B'} {PA : BrTensCat.Product A A' AA} {PB : BrTensCat.Product B B' BB}
  {E : CentralAlg AA BB} (P : CentralAlg.Product C C' PA PB E)

/-- A square through two isomorphisms of acting objects, read through their inverses. -/
theorem inv_actionHomLeft_comp {X Y Z : Type (u + 1)} [Category.{u} X] [MonoidalCategory X]
    [Category.{u} Y] [MonoidalCategory Y] [Category.{u} Z] [MonoidalLeftAction X Z]
    [MonoidalRightAction Y Z] {a a' : X} {b b' : Y} (i : a ≅ a') (j : b ≅ b') {z t t' : Z}
    {e : a ⊙ₗ z ⟶ z ⊙ᵣ b} (r : z ⊙ᵣ b' ≅ t') {l : a' ⊙ₗ z ⟶ t} {c : t ⟶ t'}
    (h : e ≫ z ⊴ᵣ j.hom ≫ r.hom = i.hom ⊵ₗ z ≫ l ≫ c) :
    i.inv ⊵ₗ z ≫ e = l ≫ c ≫ r.inv ≫ z ⊴ᵣ j.inv := by
  have h' := congrArg (fun f => i.inv ⊵ₗ z ≫ f ≫ r.inv ≫ z ⊴ᵣ j.inv) h
  simpa [← MonoidalLeftAction.comp_actionHomLeft_assoc,
    ← MonoidalRightAction.actionHomRight_comp] using h'

/-- The unit of a monoidal functor, tensored with itself. -/
theorem ε_tensor_ε_μ_map_leftUnitor {X Y : Type (u + 1)} [Category.{u} X] [MonoidalCategory X]
    [Category.{u} Y] [MonoidalCategory Y] (F : X ⥤ Y) [F.Monoidal] :
    (ε F ⊗ₘ ε F) ≫ μ F (𝟙_ X) (𝟙_ X) ≫ F.map (λ_ (𝟙_ X)).hom = (λ_ (𝟙_ Y)).hom ≫ ε F := by
  rw [MonoidalCategory.tensorHom_def', Category.assoc, ← Functor.LaxMonoidal.left_unitality,
    leftUnitor_naturality]

/-- Two morphisms that cross a given object compose to one that does. -/
theorem crossing_comp_of_comm {X : Type (u + 1)} [Category.{u} X] [MonoidalCategory X]
    {a b c W : X}
    {βa : a ⊗ W ⟶ W ⊗ a} {βb : b ⊗ W ⟶ W ⊗ b} {γ : c ⊗ W ⟶ W ⊗ c} {f : a ⟶ b} {g : b ⟶ c}
    (hf : f ▷ W ≫ βb = βa ≫ W ◁ f) (hg : g ▷ W ≫ γ = βb ≫ W ◁ g) :
    βa ≫ W ◁ (f ≫ g) = (f ≫ g) ▷ W ≫ γ := by
  rw [MonoidalCategory.whiskerLeft_comp, ← reassoc_of% hf, ← hg,
    MonoidalCategory.comp_whiskerRight, Category.assoc]

/-- The comparison of a product of central algebras at the pairs of the first slots. -/
noncomputable def slotIsoLeft (x : A.carrier × A'.carrier) :
    (E.left.obj (PA.functor.obj x)).1 ≅
      P.toProduct.functor.obj ((C.left.obj x.1).1, (C'.left.obj x.2).1) :=
  (Center.forget E.carrier).mapIso (E.functor.mapIso
      (Iso.prod (Iso.refl (PA.functor.obj x)) (Functor.Monoidal.εIso PB.functor))) ≪≫
    (P.centralIso (x.1, 𝟙_ B.bop.carrier) (x.2, 𝟙_ B'.bop.carrier)).symm

/-- The comparison of a product of central algebras at the pairs of the second slots. -/
noncomputable def slotIsoRight (y : B.carrier × B'.carrier) :
    (E.right.obj (PB.functor.obj y)).1 ≅
      P.toProduct.functor.obj ((C.right.obj y.1).1, (C'.right.obj y.2).1) :=
  (Center.forget E.carrier).mapIso (E.functor.mapIso
      (Iso.prod (Functor.Monoidal.εIso PA.functor) (Iso.refl (PB.functor.obj y)))) ≪≫
    (P.centralIso (𝟙_ A.carrier, y.1) (𝟙_ A'.carrier, y.2)).symm

theorem slotIsoLeft_hom (x : A.carrier × A'.carrier) :
    (slotIsoLeft P x).hom =
      (E.functor.map (Prod.mkHom (𝟙 (PA.functor.obj x)) (ε PB.functor))).f ≫
        (P.centralIso (x.1, 𝟙_ B.bop.carrier) (x.2, 𝟙_ B'.bop.carrier)).inv :=
  rfl

theorem slotIsoRight_hom (y : B.carrier × B'.carrier) :
    (slotIsoRight P y).hom =
      (E.functor.map (Prod.mkHom (ε PA.functor) (𝟙 (PB.functor.obj y)))).f ≫
        (P.centralIso (𝟙_ A.carrier, y.1) (𝟙_ A'.carrier, y.2)).inv :=
  rfl

/-- The comparison of a product of central algebras at a pair carries the half-braiding to the
pair of half-braidings. -/
theorem centralIso_inv_pairCrossing (p : A.carrier × B.bop.carrier)
    (p' : A'.carrier × B'.bop.carrier) (c : C.carrier × C'.carrier) :
    (P.centralIso p p').inv ▷ P.toProduct.functor.obj c ≫
        Canon.pairCrossing P.toProduct.functor (C.functor.obj p) (C'.functor.obj p') c =
      ((E.functor.obj (PA.functor.obj (p.1, p'.1), PB.functor.obj (p.2, p'.2))).2.β
          (P.toProduct.functor.obj c)).hom ≫
        P.toProduct.functor.obj c ◁ (P.centralIso p p').inv := by
  rw [← cancel_mono (P.toProduct.functor.obj c ◁ (P.centralIso p p').hom), Category.assoc,
    Category.assoc, whiskerLeft_inv_hom, Category.comp_id]
  have h := P.centralIso_halfBraiding p p' c.1 c.2
  rw [← cancel_epi ((P.centralIso p p').hom ▷ P.toProduct.functor.obj c),
    hom_inv_whiskerRight_assoc]
  simp only [Canon.pairCrossing, Category.assoc]
  exact h.symm

/-- The comparisons at the first slots cross the half-braidings on pure tensors. -/
theorem slotIsoLeft_crossing (x : A.carrier × A'.carrier) (c : C.carrier × C'.carrier) :
    ((E.left.obj (PA.functor.obj x)).2.β (P.toProduct.functor.obj c)).hom ≫
        P.toProduct.functor.obj c ◁ (slotIsoLeft P x).hom =
      (slotIsoLeft P x).hom ▷ P.toProduct.functor.obj c ≫
        Canon.pairCrossing P.toProduct.functor (C.left.obj x.1) (C'.left.obj x.2) c := by
  have h := (E.functor.map (Prod.mkHom (𝟙 (PA.functor.obj x)) (ε PB.functor))).comm
    (P.toProduct.functor.obj c)
  have h' := centralIso_inv_pairCrossing P (x.1, 𝟙_ B.bop.carrier) (x.2, 𝟙_ B'.bop.carrier) c
  exact crossing_comp_of_comm h h'

/-- The comparisons at the second slots cross the half-braidings on pure tensors. -/
theorem slotIsoRight_crossing (y : B.carrier × B'.carrier) (c : C.carrier × C'.carrier) :
    ((E.right.obj (PB.functor.obj y)).2.β (P.toProduct.functor.obj c)).hom ≫
        P.toProduct.functor.obj c ◁ (slotIsoRight P y).hom =
      (slotIsoRight P y).hom ▷ P.toProduct.functor.obj c ≫
        Canon.pairCrossing P.toProduct.functor (C.right.obj y.1) (C'.right.obj y.2) c :=
  crossing_comp_of_comm
    ((E.functor.map (Prod.mkHom (ε PA.functor) (𝟙 (PB.functor.obj y)))).comm
      (P.toProduct.functor.obj c))
    (centralIso_inv_pairCrossing P (𝟙_ A.carrier, y.1) (𝟙_ A'.carrier, y.2) c)

section Slots

set_option backward.isDefEq.respectTransparency false

/-- The central functor of an algebra on composites, on underlying morphisms. -/
theorem map_f_comp {X Y : BrTensCat k} (Z : CentralAlg X Y) {a b c : X.carrier × Y.bop.carrier}
    (f : a ⟶ b) (g : b ⟶ c) :
    (Z.functor.map f).f ≫ (Z.functor.map g).f = (Z.functor.map (f ≫ g)).f :=
  (congrArg Center.Hom.f (Z.functor.map_comp f g)).symm

/-- A morphism into the images of a pair, followed by the comparison, is natural. -/
theorem map_centralIso_inv_naturality {p q : A.carrier × B.bop.carrier}
    {p' q' : A'.carrier × B'.bop.carrier} (f : p ⟶ q) (f' : p' ⟶ q')
    {u v : AA.carrier × BB.bop.carrier}
    {su : u ⟶ (PA.functor.obj (p.1, p'.1), PB.functor.obj (p.2, p'.2))}
    {sv : v ⟶ (PA.functor.obj (q.1, q'.1), PB.functor.obj (q.2, q'.2))} {m : u ⟶ v}
    (hm : m ≫ sv = su ≫ Prod.mkHom (PA.functor.map (Prod.mkHom f.1 f'.1))
      (PB.functor.map (Prod.mkHom f.2 f'.2))) :
    (E.functor.map m).f ≫ (E.functor.map sv).f ≫ (P.centralIso q q').inv =
      ((E.functor.map su).f ≫ (P.centralIso p p').inv) ≫
        P.toProduct.functor.map (Prod.mkHom (C.functor.map f).f (C'.functor.map f').f) := by
  rw [← Category.assoc, Iso.comp_inv_eq, Category.assoc, Category.assoc, P.centralIso_naturality,
    Iso.inv_hom_id_assoc, ← Center.comp_f, ← Center.comp_f, ← Functor.map_comp,
    ← Functor.map_comp, hm]

/-- Morphisms into the images of pairs, followed by the comparison, respect tensor products. -/
theorem map_centralIso_inv_tensor {p q r : A.carrier × B.bop.carrier}
    {p' q' r' : A'.carrier × B'.bop.carrier} (g : p ⊗ q ⟶ r) (g' : p' ⊗ q' ⟶ r')
    {u v w : AA.carrier × BB.bop.carrier}
    {su : u ⟶ (PA.functor.obj (p.1, p'.1), PB.functor.obj (p.2, p'.2))}
    {sv : v ⟶ (PA.functor.obj (q.1, q'.1), PB.functor.obj (q.2, q'.2))}
    {sw : w ⟶ (PA.functor.obj (r.1, r'.1), PB.functor.obj (r.2, r'.2))} {m : u ⊗ v ⟶ w}
    (hm : m ≫ sw = (su ⊗ₘ sv) ≫ Prod.mkHom
      (μ PA.functor (p.1, p'.1) (q.1, q'.1) ≫ PA.functor.map (Prod.mkHom g.1 g'.1))
      (μ PB.functor (p.2, p'.2) (q.2, q'.2) ≫ PB.functor.map (Prod.mkHom g.2 g'.2))) :
    (μ E.functor u v).f ≫ (E.functor.map m).f ≫ (E.functor.map sw).f ≫
        (P.centralIso r r').inv =
      (((E.functor.map su).f ≫ (P.centralIso p p').inv) ⊗ₘ
          ((E.functor.map sv).f ≫ (P.centralIso q q').inv)) ≫
        μ P.toProduct.functor ((C.functor.obj p).1, (C'.functor.obj p').1)
            ((C.functor.obj q).1, (C'.functor.obj q').1) ≫
          P.toProduct.functor.map (Prod.mkHom ((μ C.functor p q).f ≫ (C.functor.map g).f)
            ((μ C'.functor p' q').f ≫ (C'.functor.map g').f)) := by
  have hμ : ((E.functor.map su).f ⊗ₘ (E.functor.map sv).f) ≫ (μ E.functor _ _).f =
      (μ E.functor u v).f ≫ (E.functor.map (su ⊗ₘ sv)).f :=
    congrArg Center.Hom.f (μ_natural E.functor su sv)
  rw [← cancel_mono (P.centralIso r r').hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hb : P.toProduct.functor.map (Prod.mkHom ((μ C.functor p q).f ≫ (C.functor.map g).f)
      ((μ C'.functor p' q').f ≫ (C'.functor.map g').f)) =
      P.toProduct.functor.map (Prod.mkHom (μ C.functor p q).f (μ C'.functor p' q').f) ≫
        P.toProduct.functor.map (Prod.mkHom (C.functor.map g).f (C'.functor.map g').f) :=
    P.toProduct.functor.map_comp (Prod.mkHom (μ C.functor p q).f (μ C'.functor p' q').f)
      (Prod.mkHom (C.functor.map g).f (C'.functor.map g').f)
  rw [hb]
  simp only [Category.assoc]
  rw [P.centralIso_naturality g g', reassoc_of% (P.centralIso_tensor p q p' q'),
    tensorHom_comp_tensorHom_assoc]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [reassoc_of% hμ]
  simp only [map_f_comp]
  rw [hm]
  rfl

/-- The comparisons at the first slots are natural. -/
theorem slotIsoLeft_naturality {x x' : A.carrier × A'.carrier} (f : x ⟶ x') :
    (E.functor.map (Prod.mkHom (PA.functor.map f) (𝟙 _))).f ≫ (slotIsoLeft P x').hom =
      (slotIsoLeft P x).hom ≫ P.toProduct.functor.map
        (Prod.mkHom (C.left.map f.1).f (C'.left.map f.2).f) := by
  refine map_centralIso_inv_naturality P (Prod.mkHom f.1 (𝟙 _)) (Prod.mkHom f.2 (𝟙 _)) ?_
  refine Prod.ext ?_ ?_
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact ((Category.id_comp _).trans (Category.comp_id _).symm).trans
      (congrArg (_ ≫ ·) (PB.functor.map_id _).symm)

/-- The comparisons at the second slots are natural. -/
theorem slotIsoRight_naturality {y y' : B.carrier × B'.carrier} (f : y ⟶ y') :
    (E.functor.map (Prod.mkHom (𝟙 _) (PB.functor.map f))).f ≫ (slotIsoRight P y').hom =
      (slotIsoRight P y).hom ≫ P.toProduct.functor.map
        (Prod.mkHom (C.right.map f.1).f (C'.right.map f.2).f) := by
  refine map_centralIso_inv_naturality P (Prod.mkHom (𝟙 _) f.1) (Prod.mkHom (𝟙 _) f.2) ?_
  refine Prod.ext ?_ ?_
  · exact ((Category.id_comp _).trans (Category.comp_id _).symm).trans
      (congrArg (_ ≫ ·) (PA.functor.map_id _).symm)
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The comparisons at the first slots respect tensor products. -/
theorem slotIsoLeft_tensor (x y : A.carrier × A'.carrier) :
    ((μ E.left (PA.functor.obj x) (PA.functor.obj y)).f ≫
        (E.left.map (μ PA.functor x y)).f) ≫ (slotIsoLeft P (x ⊗ y)).hom =
      ((slotIsoLeft P x).hom ⊗ₘ (slotIsoLeft P y).hom) ≫
        μ P.toProduct.functor ((C.left.obj x.1).1, (C'.left.obj x.2).1)
            ((C.left.obj y.1).1, (C'.left.obj y.2).1) ≫
          P.toProduct.functor.map
            (Prod.mkHom (μ C.left x.1 y.1).f (μ C'.left x.2 y.2).f) := by
  rw [Category.assoc]
  refine Eq.trans ?_ (map_centralIso_inv_tensor P
    (μ (Prod.sectL A.carrier (𝟙_ B.bop.carrier)) x.1 y.1)
    (μ (Prod.sectL A'.carrier (𝟙_ B'.bop.carrier)) x.2 y.2)
    (m := Prod.mkHom (μ PA.functor x y) (λ_ (𝟙_ BB.bop.carrier)).hom)
    (sw := Prod.mkHom (𝟙 _) (ε PB.functor)) ?_)
  · change ((μ E.functor _ _).f ≫ (E.functor.map _).f) ≫ (E.functor.map _).f ≫
      (E.functor.map _).f ≫ _ = _
    rw [Category.assoc, ← Category.assoc (E.functor.map _).f (E.functor.map _).f, map_f_comp]
    congr 4
    exact Prod.ext (Category.id_comp _) (Category.comp_id _)
  · refine Prod.ext ?_ ((ε_tensor_ε_μ_map_leftUnitor PB.functor).symm)
    change μ PA.functor x y ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ PA.functor x y ≫ PA.functor.map (𝟙 _)
    simp

/-- The comparisons at the second slots respect tensor products. -/
theorem slotIsoRight_tensor (x y : B.carrier × B'.carrier) :
    ((μ E.right (PB.functor.obj x) (PB.functor.obj y)).f ≫
        (E.right.map (μ PB.functor x y)).f) ≫ (slotIsoRight P (x ⊗ y)).hom =
      ((slotIsoRight P x).hom ⊗ₘ (slotIsoRight P y).hom) ≫
        μ P.toProduct.functor ((C.right.obj x.1).1, (C'.right.obj x.2).1)
            ((C.right.obj y.1).1, (C'.right.obj y.2).1) ≫
          P.toProduct.functor.map
            (Prod.mkHom (μ C.right x.1 y.1).f (μ C'.right x.2 y.2).f) := by
  rw [Category.assoc]
  refine Eq.trans ?_ (map_centralIso_inv_tensor P
    (μ (Prod.sectR (𝟙_ A.carrier) B.bop.carrier) x.1 y.1)
    (μ (Prod.sectR (𝟙_ A'.carrier) B'.bop.carrier) x.2 y.2)
    (m := Prod.mkHom (λ_ (𝟙_ AA.carrier)).hom (μ PB.functor x y))
    (sw := Prod.mkHom (ε PA.functor) (𝟙 _)) ?_)
  · change ((μ E.functor _ _).f ≫ (E.functor.map _).f) ≫ (E.functor.map _).f ≫
      (E.functor.map _).f ≫ _ = _
    rw [Category.assoc, ← Category.assoc (E.functor.map _).f (E.functor.map _).f, map_f_comp]
    congr 4
    exact Prod.ext (Category.comp_id _) (Category.id_comp _)
  · refine Prod.ext ((ε_tensor_ε_μ_map_leftUnitor PA.functor).symm) ?_
    change μ PB.functor x y ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ PB.functor x y ≫ PB.functor.map (𝟙 _)
    simp

/-- The comparison at the first slots respects the units. -/
theorem slotIsoLeft_unit :
    ((ε E.left).f ≫ (E.left.map (ε PA.functor)).f) ≫
        (slotIsoLeft P (𝟙_ (A.carrier × A'.carrier))).hom =
      ε P.toProduct.functor ≫
        P.toProduct.functor.map (Prod.mkHom (ε C.left).f (ε C'.left).f) := by
  have hε : ∀ {X Y : BrTensCat k} (Z : CentralAlg X Y), (ε Z.left).f = (ε Z.functor).f := by
    intro X Y Z
    change (ε Z.functor ≫ Z.functor.map (𝟙 _)).f = _
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
  rw [hε, hε, hε, slotIsoLeft_hom, ← Category.assoc, Iso.comp_inv_eq]
  simp only [Category.assoc]
  refine Eq.trans ?_ P.centralIso_unit.symm
  change (ε E.functor).f ≫ (E.functor.map _).f ≫ (E.functor.map _).f = _
  rw [map_f_comp]
  congr 3
  exact Prod.ext (Category.comp_id _) (Category.id_comp _)

/-- The comparison at the second slots respects the units. -/
theorem slotIsoRight_unit :
    ((ε E.right).f ≫ (E.right.map (ε PB.functor)).f) ≫
        (slotIsoRight P (𝟙_ (B.carrier × B'.carrier))).hom =
      ε P.toProduct.functor ≫
        P.toProduct.functor.map (Prod.mkHom (ε C.right).f (ε C'.right).f) := by
  have hε : ∀ {X Y : BrTensCat k} (Z : CentralAlg X Y), (ε Z.right).f = (ε Z.functor).f := by
    intro X Y Z
    change (ε Z.functor ≫ Z.functor.map (𝟙 _)).f = _
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
  rw [hε, hε, hε, slotIsoRight_hom, ← Category.assoc, Iso.comp_inv_eq]
  simp only [Category.assoc]
  refine Eq.trans ?_ P.centralIso_unit.symm
  change (ε E.functor).f ≫ (E.functor.map _).f ≫ (E.functor.map _).f = _
  rw [map_f_comp]
  congr 3
  exact Prod.ext (Category.id_comp _) (Category.comp_id _)

/-- A `PrTensor.CentralAlg.Product` as a `Canon.CentralAlgebraProduct`. -/
noncomputable def algProduct :
    Canon.CentralAlgebraProduct (brProduct PA) (brProduct PB) (alg C) (alg C') (alg E) where
  toTensorCatProduct := tensProduct P.toProduct
  leftIso := NatIso.ofComponents (slotIsoLeft P) (slotIsoLeft_naturality P)
  leftIso_isMonoidal := by
    let _ : (brProduct PA).box.Monoidal := PA.monoidal
    refine @NatTrans.IsMonoidal.mk _ _ _ _ _ _ _ _ _ _ _ ?_ fun x y => ?_
    · have h := slotIsoLeft_unit P
      change ((𝟙 _ ≫ _) ≫ _) ≫ _ = _ ≫ P.toProduct.functor.map
        (Prod.mkHom (𝟙 _ ≫ _) (𝟙 _ ≫ _))
      erw [Category.id_comp, Category.id_comp, Category.id_comp]
      exact h
    · have h := slotIsoLeft_tensor P x y
      change ((𝟙 _ ≫ _) ≫ _) ≫ _ = _ ≫ _ ≫ P.toProduct.functor.map
        (Prod.mkHom (𝟙 _ ≫ _) (𝟙 _ ≫ _))
      erw [Category.id_comp, Category.id_comp, Category.id_comp]
      exact h
  leftIso_crossing := slotIsoLeft_crossing P
  rightIso := NatIso.ofComponents (slotIsoRight P) (slotIsoRight_naturality P)
  rightIso_isMonoidal := by
    let _ : (brProduct PB).box.Monoidal := PB.monoidal
    refine @NatTrans.IsMonoidal.mk _ _ _ _ _ _ _ _ _ _ _ ?_ fun x y => ?_
    · have h := slotIsoRight_unit P
      change ((𝟙 _ ≫ _) ≫ _) ≫ _ = _ ≫ P.toProduct.functor.map
        (Prod.mkHom (𝟙 _ ≫ _) (𝟙 _ ≫ _))
      erw [Category.id_comp, Category.id_comp, Category.id_comp]
      exact h
    · have h := slotIsoRight_tensor P x y
      change ((𝟙 _ ≫ _) ≫ _) ≫ _ = _ ≫ _ ≫ P.toProduct.functor.map
        (Prod.mkHom (𝟙 _ ≫ _) (𝟙 _ ≫ _))
      erw [Category.id_comp, Category.id_comp, Category.id_comp]
      exact h
  rightIso_crossing := slotIsoRight_crossing P

/-- The comparison of a product of central algebras at pairs is the product of those at slots. -/
theorem slots_comp_prodSectIso (p : A.carrier × B.bop.carrier) (p' : A'.carrier × B'.bop.carrier) :
    ((slotIsoLeft P (p.1, p'.1)).inv ⊗ₘ (slotIsoRight P (p.2, p'.2)).inv) ≫
        ((PrTensorLemmas.prodSectIso E.functor).hom.app
          (PA.functor.obj (p.1, p'.1), PB.functor.obj (p.2, p'.2))).f =
      μ P.toProduct.functor ((C.left.obj p.1).1, (C'.left.obj p'.1).1)
          ((C.right.obj p.2).1, (C'.right.obj p'.2).1) ≫
        P.toProduct.functor.map (Prod.mkHom ((PrTensorLemmas.prodSectIso C.functor).hom.app p).f
          ((PrTensorLemmas.prodSectIso C'.functor).hom.app p').f) ≫
          (P.centralIso p p').hom := by
  have h := map_centralIso_inv_tensor P
    (Prod.mkHom (ρ_ p.1).hom (λ_ p.2).hom :
      (p.1, 𝟙_ B.bop.carrier) ⊗ (𝟙_ A.carrier, p.2) ⟶ p)
    (Prod.mkHom (ρ_ p'.1).hom (λ_ p'.2).hom :
      (p'.1, 𝟙_ B'.bop.carrier) ⊗ (𝟙_ A'.carrier, p'.2) ⟶ p')
    (su := Prod.mkHom (𝟙 (PA.functor.obj (p.1, p'.1))) (ε PB.functor))
    (sv := Prod.mkHom (ε PA.functor) (𝟙 (PB.functor.obj (p.2, p'.2))))
    (sw := 𝟙 _)
    (m := Prod.mkHom (ρ_ (PA.functor.obj (p.1, p'.1))).hom (λ_ (PB.functor.obj (p.2, p'.2))).hom)
    (by
      rw [Category.comp_id]
      refine Prod.ext ?_ ?_
      · change (ρ_ _).hom = (𝟙 _ ⊗ₘ ε PA.functor) ≫ μ PA.functor _ _ ≫
          PA.functor.map (ρ_ ((p.1, p'.1) : A.carrier × A'.carrier)).hom
        rw [id_tensorHom, ← Functor.LaxMonoidal.right_unitality]
      · change (λ_ _).hom = (ε PB.functor ⊗ₘ 𝟙 _) ≫ μ PB.functor _ _ ≫
          PB.functor.map (λ_ ((p.2, p'.2) : B.carrier × B'.carrier)).hom
        rw [tensorHom_id, ← Functor.LaxMonoidal.left_unitality])
  rw [CategoryTheory.Functor.map_id, Center.id_f, Category.id_comp] at h
  rw [← cancel_epi ((slotIsoLeft P (p.1, p'.1)).hom ⊗ₘ (slotIsoRight P (p.2, p'.2)).hom),
    tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id, Iso.hom_inv_id, id_tensorHom_id,
    Category.id_comp]
  have h' := congrArg (· ≫ (P.centralIso p p').hom) h
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h'
  exact h'

end Slots

set_option backward.isDefEq.respectTransparency false in
/-- The comparison at pairs is the product of those at slots, read through the decompositions. -/
theorem map_inv_comp_slots (p : A.carrier × B.bop.carrier) (p' : A'.carrier × B'.bop.carrier) :
    P.toProduct.functor.map (Prod.mkHom ((PrTensorLemmas.prodSectIso C.functor).inv.app p).f
        ((PrTensorLemmas.prodSectIso C'.functor).inv.app p').f) ≫
      (δ P.toProduct.functor ((C.left.obj p.1).1, (C'.left.obj p'.1).1)
            ((C.right.obj p.2).1, (C'.right.obj p'.2).1) ≫
          ((slotIsoLeft P (p.1, p'.1)).inv ⊗ₘ (slotIsoRight P (p.2, p'.2)).inv)) ≫
        ((PrTensorLemmas.prodSectIso E.functor).hom.app
          (PA.functor.obj (p.1, p'.1), PB.functor.obj (p.2, p'.2))).f =
      (P.centralIso p p').hom := by
  have h : Prod.mkHom ((PrTensorLemmas.prodSectIso C.functor).inv.app p).f
      ((PrTensorLemmas.prodSectIso C'.functor).inv.app p').f ≫
        Prod.mkHom ((PrTensorLemmas.prodSectIso C.functor).hom.app p).f
          ((PrTensorLemmas.prodSectIso C'.functor).hom.app p').f =
      𝟙 ((C.functor.obj p).1, (C'.functor.obj p').1) :=
    Prod.ext (congrArg Center.Hom.f ((PrTensorLemmas.prodSectIso C.functor).inv_hom_id_app p))
      (congrArg Center.Hom.f ((PrTensorLemmas.prodSectIso C'.functor).inv_hom_id_app p'))
  rw [Category.assoc, slots_comp_prodSectIso, Functor.Monoidal.δ_μ_assoc, ← Functor.map_comp_assoc,
    h, CategoryTheory.Functor.map_id, Category.id_comp]

/-- The decomposition of the central functors carries the centered structure at a pair to the
tensor product of those at its slots. -/
theorem intertwines_slots {X Y : BrTensCat k} {V W : CentralAlg X Y} (N : CenteredBimod V W)
    (p : X.carrier × Y.bop.carrier) :
    Crossing.Intertwines ((PrTensorLemmas.prodSectIso V.functor).inv.app p).f
      ((PrTensorLemmas.prodSectIso W.functor).inv.app p).f (N.centering p)
      (Crossing.tensor (N.centering (p.1, 𝟙_ Y.bop.carrier))
        (N.centering (𝟙_ X.carrier, p.2))) :=
  ((Crossing.intertwines_μ (F := V.functor) (G := W.functor) N.centering _ _
      fun m => N.centering_tensor _ _ m).comp
    (intertwines_centering N (Prod.mkHom (ρ_ p.1).hom (λ_ p.2).hom :
      (p.1, 𝟙_ Y.bop.carrier) ⊗ (𝟙_ X.carrier, p.2) ⟶ p))).of_inverse
    (congrArg Center.Hom.f ((PrTensorLemmas.prodSectIso V.functor).inv_hom_id_app p))
    (congrArg Center.Hom.f ((PrTensorLemmas.prodSectIso W.functor).hom_inv_id_app p))

section Bimodule

variable {D : CentralAlg A B} {D' : CentralAlg A' B'} {F : CentralAlg AA BB}
  (P' : CentralAlg.Product D D' PA PB F) (M : CenteredBimod C D) (M' : CenteredBimod C' D')

set_option backward.isDefEq.respectTransparency false in
/-- Componentwise centered structures at the slots give a componentwise centered structure at
pairs. -/
theorem pairCentering_box {W : BimodCatB E.toTensCat F.toTensCat}
    (Lc : Canon.CenteredStructure k (alg E).central.left (alg F).central.left W.carrier)
    (Rc : Canon.CenteredStructure k (alg E).central.right (alg F).central.right W.carrier)
    {box : M.carrier × M'.carrier ⥤ W.carrier}
    (L : Canon.ComponentwiseLeft P.toProduct.functor box)
    (R : Canon.ComponentwiseRight P'.toProduct.functor box)
    (hLR : ∀ p m n q, (L.iso p m n).hom ⊵ᵣ P'.toProduct.functor.obj q ≫ (R.iso _ _ q).hom ≫
        box.map ((TensorCat.BimoduleCategory.middleAssocIso p.1 m q.1).hom ×ₘ
          (TensorCat.BimoduleCategory.middleAssocIso p.2 n q.2).hom) =
      (TensorCat.BimoduleCategory.middleAssocIso (P.toProduct.functor.obj p) (box.obj (m, n))
          (P'.toProduct.functor.obj q)).hom ≫
        P.toProduct.functor.obj p ⊴ₗ (R.iso m n q).hom ≫ (L.iso p _ _).hom)
    (hl : ∀ (x : A.carrier × A'.carrier) (m : M.carrier) (n : M'.carrier),
      (Lc.iso (PA.functor.obj x) (box.obj (m, n))).hom ≫
          box.obj (m, n) ⊴ᵣ (slotIsoLeft P' x).hom ≫
            (R.iso m n ((D.left.obj x.1).1, (D'.left.obj x.2).1)).hom =
        (slotIsoLeft P x).hom ⊵ₗ box.obj (m, n) ≫
          (L.iso ((C.left.obj x.1).1, (C'.left.obj x.2).1) m n).hom ≫
            box.map ((M.centering (x.1, 𝟙_ B.bop.carrier) m).hom ×ₘ
              (M'.centering (x.2, 𝟙_ B'.bop.carrier) n).hom))
    (hr : ∀ (y : B.carrier × B'.carrier) (m : M.carrier) (n : M'.carrier),
      (Rc.iso (PB.functor.obj y) (box.obj (m, n))).hom ≫
          box.obj (m, n) ⊴ᵣ (slotIsoRight P' y).hom ≫
            (R.iso m n ((D.right.obj y.1).1, (D'.right.obj y.2).1)).hom =
        (slotIsoRight P y).hom ⊵ₗ box.obj (m, n) ≫
          (L.iso ((C.right.obj y.1).1, (C'.right.obj y.2).1) m n).hom ≫
            box.map ((M.centering (𝟙_ A.carrier, y.1) m).hom ×ₘ
              (M'.centering (𝟙_ A'.carrier, y.2) n).hom))
    (p : A.carrier × B.bop.carrier) (p' : A'.carrier × B'.bop.carrier) :
    Crossing.IsComponentwise L R (p := ((C.functor.obj p).1, (C'.functor.obj p').1))
      (q := ((D.functor.obj p).1, (D'.functor.obj p').1)) (P.centralIso p p').hom
      (P'.centralIso p p').hom (M.centering p) (M'.centering p')
      (pairCentering W Lc Rc (PA.functor.obj (p.1, p'.1), PB.functor.obj (p.2, p'.2))) := by
  have hL : Crossing.IsComponentwise L R
      (p := ((C.left.obj p.1).1, (C'.left.obj p'.1).1))
      (q := ((D.left.obj p.1).1, (D'.left.obj p'.1).1)) (slotIsoLeft P (p.1, p'.1)).inv
      (slotIsoLeft P' (p.1, p'.1)).inv (M.centering (p.1, 𝟙_ _)) (M'.centering (p'.1, 𝟙_ _))
      (fun z => Lc.iso (PA.functor.obj (p.1, p'.1)) z) := by
    intro m n
    exact inv_actionHomLeft_comp _ _ _ (hl (p.1, p'.1) m n)
  have hR : Crossing.IsComponentwise L R
      (p := ((C.right.obj p.2).1, (C'.right.obj p'.2).1))
      (q := ((D.right.obj p.2).1, (D'.right.obj p'.2).1)) (slotIsoRight P (p.2, p'.2)).inv
      (slotIsoRight P' (p.2, p'.2)).inv (M.centering (𝟙_ _, p.2)) (M'.centering (𝟙_ _, p'.2))
      (fun z => Rc.iso (PB.functor.obj (p.2, p'.2)) z) := by
    intro m n
    exact inv_actionHomLeft_comp _ _ _ (hr (p.2, p'.2) m n)
  have h := ((hL.tensor hLR hR).comp_intertwines (intertwines_pairCentering W Lc Rc
    (PA.functor.obj (p.1, p'.1), PB.functor.obj (p.2, p'.2))))
  have h' := h.of_intertwines
    (g := Prod.mkHom ((PrTensorLemmas.prodSectIso C.functor).inv.app p).f
      ((PrTensorLemmas.prodSectIso C'.functor).inv.app p').f)
    (g' := Prod.mkHom ((PrTensorLemmas.prodSectIso D.functor).inv.app p).f
      ((PrTensorLemmas.prodSectIso D'.functor).inv.app p').f)
    (intertwines_slots M p) (intertwines_slots M' p')
  convert h' using 1
  · exact (map_inv_comp_slots P p p').symm
  · exact (map_inv_comp_slots P' p p').symm

set_option backward.isDefEq.respectTransparency false in
/-- A `Canon.CenteredBimoduleProduct` as a `PrTensor.CenteredBimod.Product`. -/
noncomputable def centeredProductBack {Z : Canon.CenteredBimodule (alg E) (alg F)}
    (b : Canon.CenteredBimoduleProduct (algProduct P) (algProduct P') (centered M) (centered M')
      Z) :
    CenteredBimod.Product M M' P P' (centeredBack Z) :=
  let W : BimodCatB E.toTensCat F.toTensCat := bimodBack Z.toTensorCatBimodule
  letI : MonoidalLeftAction E.toTensCat.carrier W.carrier := W.leftAction
  letI : MonoidalRightAction F.toTensCat.carrier W.carrier := W.rightAction
  letI : TensorCat.BimoduleCategory E.toTensCat.carrier F.toTensCat.carrier W.carrier := W.bimodule
  let box : M.carrier × M'.carrier ⥤ W.carrier := b.box
  let L : Canon.ComponentwiseLeft P.toProduct.functor box :=
    { iso := b.leftIso
      naturality := b.leftIso_naturality
      assoc := b.leftIso_assoc
      unit := b.leftIso_unit }
  let R : Canon.ComponentwiseRight P'.toProduct.functor box :=
    { iso := b.rightIso
      naturality := b.rightIso_naturality
      assoc := b.rightIso_assoc
      unit := b.rightIso_unit }
  { toExternalProduct := externalProductOfComponentwise (P := W) box
      (isDeligneKellyProduct_iff.2 b.isDeligneKellyProduct) L R b.leftIso_rightIso
    centering_eq := fun p p' m m' => by
      have h := pairCentering_box P P' M M' (W := W) Z.centeredLeft Z.centeredRight L R
        b.leftIso_rightIso b.centeredLeft b.centeredRight p p' m m'
      have h' := congrArg ((P.centralIso p p').inv ⊵ₗ box.obj (m, m') ≫ ·) h
      rw [← MonoidalLeftAction.comp_actionHomLeft_assoc, Iso.inv_hom_id,
        MonoidalLeftAction.id_actionHomLeft, Category.id_comp] at h'
      refine h'.trans ?_
      congr 2
      change _ = box.map _ ≫ box.map _ ≫ _
      rw [← Functor.map_comp_assoc, prod_comp, Category.comp_id, Category.id_comp]
      rfl }

/-- Two centered bimodule categories have a product over any products of their algebras. -/
theorem exists_centeredProduct :
    ∃ Q : CenteredBimod E F, Nonempty (CenteredBimod.Product M M' P P' Q) := by
  obtain ⟨Q, box, h⟩ := (centered M).toPresentableLinearCategory.exists_deligneKellyProduct
    (centered M').toPresentableLinearCategory
  obtain ⟨Z, -, ⟨b⟩⟩ :=
    h.exists_centeredBimoduleProduct (algProduct P) (algProduct P') (centered M) (centered M')
  exact ⟨centeredBack Z, ⟨centeredProductBack P P' M M' b⟩⟩

end Bimodule

end BraidedDualizability
