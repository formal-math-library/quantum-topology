import Canon.AlgebraicTopology.Quasicategory.CocartesianFibration
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.CategoryTheory.Monoidal.Braided.Transport
import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence

/-!
# Duals in nerves

The duals of a symmetric monoidal category are duals in its nerve.  In the classifying simplicial
set of a commutative monoid a morphism of the homotopy category has an element as its value.
-/

universe u v w v' w'

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite SSet

namespace AdditionalLemmas.DualityDataSanity

section

open Functor

variable {C : Type w} [Category.{v} C] [MonoidalCategory C] {H : Type w'} [Category.{v'} H]
    [MonoidalCategory H] (F : H ⥤ C)

theorem map_evaluation [F.Monoidal] {m a u : H} {e : C} (τ : a ⟶ m) (f : m ⟶ u) (j : u ⟶ 𝟙_ H)
    (σ : e ⟶ F.obj m) (δ : F.obj a ⟶ e) (i : F.obj u ⟶ 𝟙_ C) (p : e ⟶ 𝟙_ C)
    (hτ : F.map τ = δ ≫ σ) (hj : F.map j = i ≫ LaxMonoidal.ε F) (h : p = σ ≫ F.map f ≫ i) :
    F.map (τ ≫ f ≫ j) = δ ≫ p ≫ LaxMonoidal.ε F := by
  simp [hτ, hj, h]

theorem map_coevaluation [F.Monoidal] {m a u : H} {e : C} (τ : m ⟶ a) (f : u ⟶ m) (j : 𝟙_ H ⟶ u)
    (σ : F.obj m ⟶ e) (δ : e ⟶ F.obj a) (i : 𝟙_ C ⟶ F.obj u) (p : 𝟙_ C ⟶ e)
    (hτ : F.map τ = σ ≫ δ) (hj : F.map j = OplaxMonoidal.η F ≫ i) (h : p = i ≫ F.map f ≫ σ) :
    F.map (j ≫ f ≫ τ) = OplaxMonoidal.η F ≫ p ≫ δ := by
  simp [hτ, hj, h]

theorem map_contraction [BraidedCategory C] [BraidedCategory H] [F.Braided]
    {a b b' c m₁ m₂ m₃ m₄ : H} (k : m₄ ⟶ m₃) (τ₃ : m₃ ⟶ a ⊗ c) (τ₄ : m₄ ⟶ m₁ ⊗ m₂)
    (τ₁ : m₁ ⟶ a ⊗ b) (τ₂ : m₂ ⟶ b' ⊗ c) (ε : b' ⊗ b ⟶ 𝟙_ H)
    (σ₃ : F.obj m₃ ⟶ F.obj a ⊗ F.obj c) (σ₄ : F.obj m₄ ⟶ F.obj m₁ ⊗ F.obj m₂)
    (σ₁ : F.obj m₁ ⟶ F.obj a ⊗ F.obj b) (σ₂ : F.obj m₂ ⟶ F.obj b' ⊗ F.obj c)
    (ε' : F.obj b' ⊗ F.obj b ⟶ 𝟙_ C) (h₁ : F.map τ₁ = σ₁ ≫ LaxMonoidal.μ F _ _)
    (h₂ : F.map τ₂ = σ₂ ≫ LaxMonoidal.μ F _ _) (h₃ : F.map τ₃ = σ₃ ≫ LaxMonoidal.μ F _ _)
    (h₄ : F.map τ₄ = σ₄ ≫ LaxMonoidal.μ F _ _)
    (hε : F.map ε = OplaxMonoidal.δ F _ _ ≫ ε' ≫ LaxMonoidal.ε F)
    (h : F.map k ≫ σ₃ = σ₄ ≫ (σ₁ ⊗ₘ σ₂) ≫ (α_ (F.obj a) (F.obj b) (F.obj b' ⊗ F.obj c)).hom ≫
      F.obj a ◁ ((α_ _ _ _).inv ≫ ((β_ (F.obj b) (F.obj b')).hom ≫ ε') ▷ F.obj c ≫
        (λ_ (F.obj c)).hom)) :
    F.map (k ≫ τ₃) = F.map (τ₄ ≫ (τ₁ ⊗ₘ τ₂) ≫ (α_ a b (b' ⊗ c)).hom ≫
      a ◁ ((α_ _ _ _).inv ≫ ((β_ b b').hom ≫ ε) ▷ c ≫ (λ_ c).hom)) := by
  rw [F.map_comp, h₃, reassoc_of% h]
  simp only [F.map_comp, h₁, h₂, h₄, hε, Functor.Monoidal.map_tensor,
    Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_associator, Functor.Monoidal.map_associator_inv, Functor.map_braiding,
    Functor.Monoidal.map_leftUnitor, Category.assoc, Functor.Monoidal.μ_δ_assoc]
  have hδ : (σ₁ ≫ LaxMonoidal.μ F a b ⊗ₘ σ₂ ≫ LaxMonoidal.μ F b' c) ≫
      OplaxMonoidal.δ F a b ▷ F.obj (b' ⊗ c) =
        (σ₁ ⊗ₘ σ₂) ≫ (F.obj a ⊗ F.obj b) ◁ LaxMonoidal.μ F b' c := by
    simp [← tensorHom_id, ← id_tensorHom]
  have hμ : F.obj b ◁ LaxMonoidal.μ F b' c ≫ LaxMonoidal.μ F b (b' ⊗ c) ≫
      OplaxMonoidal.δ F b (b' ⊗ c) ≫ F.obj b ◁ OplaxMonoidal.δ F b' c ≫
        (α_ (F.obj b) (F.obj b') (F.obj c)).inv ≫ LaxMonoidal.μ F b b' ▷ F.obj c ≫
          (OplaxMonoidal.δ F b b' ≫ (β_ (F.obj b) (F.obj b')).hom ≫ ε' ≫ LaxMonoidal.ε F) ▷
            F.obj c ≫ OplaxMonoidal.η F ▷ F.obj c ≫ (λ_ (F.obj c)).hom =
      (α_ (F.obj b) (F.obj b') (F.obj c)).inv ≫ ((β_ (F.obj b) (F.obj b')).hom ≫ ε') ▷ F.obj c ≫
        (λ_ (F.obj c)).hom := by
    rw [Functor.Monoidal.μ_δ_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, Functor.Monoidal.μ_δ,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
    simp only [← comp_whiskerRight_assoc, Category.assoc, Functor.Monoidal.μ_δ_assoc,
      Functor.Monoidal.ε_η, Category.comp_id]
  rw [reassoc_of% hδ, associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, hμ]

end

variable {B : SSet.{u}} {μ : B ⊗ B ⟶ B} {unit : B _⦋0⦌} {dual : B _⦋0⦌ → B _⦋0⦌}
  {ev : ∀ X, Edge (μ.app _ (dual X, X)) unit} {coev : ∀ X, Edge unit (μ.app _ (X, dual X))}
  {contract : ∀ X Y Z, Edge (μ.app _ (μ.app _ (dual X, Y), μ.app _ (dual Y, Z)))
    (μ.app _ (dual X, Z))}

/-- Duals are found in a symmetric monoidal category equivalent to the homotopy category. -/
theorem isDuality_of_functor {C : Type w} [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] [MonoidalCategory (hoFunctor.obj B)]
    [SymmetricCategory (hoFunctor.obj B)] (F : hoFunctor.obj B ⥤ C) [F.Full] [F.Faithful]
    [F.Braided] (s : homotopyTensor μ ⋙ F ≅ F.prod F ⋙ tensor C)
    (i : F.obj (hoVertex unit) ≅ 𝟙_ C)
    (pairing : ∀ X, ExactPairing (F.obj (hoVertex X)) (F.obj (hoVertex (dual X))))
    (hcoev : ∀ X, (pairing X).coevaluation' = i.inv ≫ F.map (hoEdge (coev X)) ≫
      s.hom.app (hoVertex X, hoVertex (dual X)))
    (hev : ∀ X, (pairing X).evaluation' = s.inv.app (hoVertex (dual X), hoVertex X) ≫
      F.map (hoEdge (ev X)) ≫ i.hom)
    (hcontract : ∀ X Y Z, F.map (hoEdge (contract X Y Z)) ≫
        s.hom.app (hoVertex (dual X), hoVertex Z) =
      s.hom.app (hoVertex (μ.app _ (dual X, Y)), hoVertex (μ.app _ (dual Y, Z))) ≫
        (s.hom.app (hoVertex (dual X), hoVertex Y) ⊗ₘ s.hom.app (hoVertex (dual Y), hoVertex Z)) ≫
        (α_ (F.obj (hoVertex (dual X))) (F.obj (hoVertex Y))
          (F.obj (hoVertex (dual Y)) ⊗ F.obj (hoVertex Z))).hom ≫
        F.obj (hoVertex (dual X)) ◁ ((α_ _ _ _).inv ≫
          ((β_ (F.obj (hoVertex Y)) (F.obj (hoVertex (dual Y)))).hom ≫
            (pairing Y).evaluation') ▷ F.obj (hoVertex Z) ≫ (λ_ _).hom)) :
    IsDuality μ unit dual ev coev contract := by
  let t : homotopyTensor μ ≅ tensor (hoFunctor.obj B) :=
    NatIso.ofComponents (fun p => F.preimageIso (s.app p ≪≫ Functor.Monoidal.μIso F p.1 p.2))
      fun f => F.map_injective (by
        have h := s.hom.naturality f
        simp [Functor.Monoidal.μIso] at h ⊢
        rw [reassoc_of% h, Functor.LaxMonoidal.μ_natural])
  let j : hoVertex unit ≅ 𝟙_ (hoFunctor.obj B) :=
    F.preimageIso (i ≪≫ Functor.Monoidal.εIso F)
  have ht (p) : F.map (t.hom.app p) = s.hom.app p ≫ Functor.LaxMonoidal.μ F p.1 p.2 := by
    simp [t]
  have ht' (p) : F.map (t.inv.app p) = Functor.OplaxMonoidal.δ F p.1 p.2 ≫ s.inv.app p := by
    simp [t]
  have hj : F.map j.hom = i.hom ≫ Functor.LaxMonoidal.ε F := by simp [j]
  have hj' : F.map j.inv = Functor.OplaxMonoidal.η F ≫ i.inv := by simp [j]
  have he (X) := map_evaluation F _ (hoEdge (ev X)) _ _ _ _ _ (ht' (hoVertex (dual X), hoVertex X))
    hj (hev X)
  exact ⟨inferInstance, inferInstance, t, j,
    fun X =>
      letI := pairing X
      ExactPairing.ofFaithful F (t.inv.app (hoVertex (dual X), hoVertex X) ≫ hoEdge (ev X) ≫ j.hom)
        (j.inv ≫ hoEdge (coev X) ≫ t.hom.app (hoVertex X, hoVertex (dual X))) (he X)
        (map_coevaluation F _ _ _ _ _ _ _ (ht _) hj' (hcoev X)),
    fun _ => rfl, fun _ => rfl, fun X Y Z => F.map_injective
      (map_contraction F _ _ _ _ _ _ _ _ _ _ _ (ht _) (ht _) (ht _) (ht _) (he Y)
        (hcontract X Y Z))⟩

theorem isDuality_of_isEquivalence {B : SSet.{u}} {μ : B ⊗ B ⟶ B} {unit : B _⦋0⦌}
    {dual : B _⦋0⦌ → B _⦋0⦌}
    {ev : ∀ X, Edge (μ.app _ (dual X, X)) unit} {coev : ∀ X, Edge unit (μ.app _ (X, dual X))}
    {contract : ∀ X Y Z, Edge (μ.app _ (μ.app _ (dual X, Y), μ.app _ (dual Y, Z)))
      (μ.app _ (dual X, Z))} {C : Type w} [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] (F : hoFunctor.obj B ⥤ C) [F.IsEquivalence]
    (s : homotopyTensor μ ⋙ F ≅ F.prod F ⋙ tensor C)
    (i : F.obj (hoVertex unit) ≅ 𝟙_ C)
    (pairing : ∀ X, ExactPairing (F.obj (hoVertex X)) (F.obj (hoVertex (dual X))))
    (hcoev : ∀ X, (pairing X).coevaluation' = i.inv ≫ F.map (hoEdge (coev X)) ≫
      s.hom.app (hoVertex X, hoVertex (dual X)))
    (hev : ∀ X, (pairing X).evaluation' = s.inv.app (hoVertex (dual X), hoVertex X) ≫
      F.map (hoEdge (ev X)) ≫ i.hom)
    (hcontract : ∀ X Y Z, F.map (hoEdge (contract X Y Z)) ≫
        s.hom.app (hoVertex (dual X), hoVertex Z) =
      s.hom.app (hoVertex (μ.app _ (dual X, Y)), hoVertex (μ.app _ (dual Y, Z))) ≫
        (s.hom.app (hoVertex (dual X), hoVertex Y) ⊗ₘ s.hom.app (hoVertex (dual Y), hoVertex Z)) ≫
        (α_ (F.obj (hoVertex (dual X))) (F.obj (hoVertex Y))
          (F.obj (hoVertex (dual Y)) ⊗ F.obj (hoVertex Z))).hom ≫
        F.obj (hoVertex (dual X)) ◁ ((α_ _ _ _).inv ≫
          ((β_ (F.obj (hoVertex Y)) (F.obj (hoVertex (dual Y)))).hom ≫
            (pairing Y).evaluation') ▷ F.obj (hoVertex Z) ≫ (λ_ _).hom)) :
    IsDuality μ unit dual ev coev contract :=
  let e : C ≌ hoFunctor.obj B := F.asEquivalence.symm
  @isDuality_of_functor B μ unit dual ev coev contract C _ _ _
    (Monoidal.Transported.instMonoidalCategory e) (Monoidal.Transported.instSymmetricCategory e)
    F _ _
    (inferInstance : (Monoidal.equivalenceTransported e).inverse.Braided) s i pairing hcoev hev
    hcontract

/-- The functor from the homotopy category of the nerve of `C` to `C`. -/
def ofNerve (C : Type w) [Category.{v} C] : hoFunctor.obj (nerve C) ⥤ C :=
  Truncated.HomotopyCategory.lift (V := (truncation 2).obj (nerve C))
    (fun x => nerveEquiv (C := C) x) (fun e => nerve.homEquiv (Edge.ofTruncated e))
    (fun x => nerve.homEquiv_id x) (fun h => nerve.homEquiv_comp (Edge.CompStruct.ofTruncated h))

theorem ofNerve_map_hoEdge {C : Type w} [Category.{v} C] {x y : (nerve C) _⦋0⦌} (e : Edge x y) :
    (ofNerve C).map (hoEdge e) = nerve.homEquiv e :=
  Category.id_comp _

/-- The morphism of an edge that is given by a morphism. -/
theorem homEquiv_mk₁ {C : Type w} [Category.{v} C] {x y : (nerve C) _⦋0⦌}
    (f : nerveEquiv x ⟶ nerveEquiv y) (h₁ : (nerve C).δ 1 (ComposableArrows.mk₁ f) = x)
    (h₀ : (nerve C).δ 0 (ComposableArrows.mk₁ f) = y) :
    nerve.homEquiv (Edge.mk (ComposableArrows.mk₁ f) h₁ h₀) = f :=
  (Category.id_comp _).trans (Category.comp_id _)
theorem exists_hoEdge_comp {C : Type w} [Category.{v} C] {x y z : (nerve C) _⦋0⦌} (e : Edge x y)
    (e' : Edge y z) : ∃ e'' : Edge x z, hoEdge e'' = hoEdge e ≫ hoEdge e' := by
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨z, rfl⟩ := nerveEquiv.symm.surjective z
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
  obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective e'
  obtain ⟨h⟩ := (nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl
  exact ⟨_, (Truncated.HomotopyCategory.homMk_comp_homMk h.toTruncated).symm⟩

/-- Every morphism of the homotopy category of a nerve is the class of an edge. -/
theorem exists_hoEdge {C : Type w} [Category.{v} C] {x y : (nerve C) _⦋0⦌}
    (f : hoVertex x ⟶ hoVertex y) : ∃ e : Edge x y, hoEdge e = f := by
  let W : MorphismProperty ((truncation 2).obj (nerve C)).HomotopyCategory := fun X Y f =>
    ∃ e : Edge (X := nerve C) X.as.as Y.as.as, hoEdge e = f
  have : W.IsMultiplicative :=
    { id_mem X := ⟨.id _, Truncated.HomotopyCategory.homMk_id _⟩
      comp_mem f g := by
        rintro ⟨e, rfl⟩ ⟨e', rfl⟩
        exact exists_hoEdge_comp e e' }
  have h : W f := (Truncated.HomotopyCategory.morphismProperty_eq_top (W := W)
    (fun e => ⟨Edge.ofTruncated e, rfl⟩)).symm ▸ trivial
  exact h

instance isEquivalence_ofNerve (C : Type w) [Category.{v} C] : (ofNerve C).IsEquivalence where
  faithful := ⟨fun {X Y} f g h => by
    obtain ⟨X, rfl⟩ := Truncated.HomotopyCategory.mk_surjective X
    obtain ⟨Y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective Y
    obtain ⟨e, rfl⟩ := exists_hoEdge f
    obtain ⟨e', rfl⟩ := exists_hoEdge g
    exact congrArg hoEdge (nerve.homEquiv.injective ((ofNerve_map_hoEdge e).symm.trans
      (h.trans (ofNerve_map_hoEdge e'))))⟩
  full := ⟨fun {X Y} f => by
    obtain ⟨X, rfl⟩ := Truncated.HomotopyCategory.mk_surjective X
    obtain ⟨Y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective Y
    exact ⟨hoEdge (nerve.homEquiv.symm f), (ofNerve_map_hoEdge _).trans
      (nerve.homEquiv.apply_symm_apply f)⟩⟩
  essSurj := ⟨fun x => ⟨hoVertex (nerveEquiv.symm x), ⟨Iso.refl _⟩⟩⟩

/-- The product of the nerve of a monoidal category. -/
def tensorNerve (C : Type w) [Category.{v} C] [MonoidalCategory C] :
    nerve C ⊗ nerve C ⟶ nerve C where
  app _ := TypeCat.ofHom fun p => p.1.prod' p.2 ⋙ tensor C

theorem homotopyTensor_map_hoEdge {B : SSet.{u}} (μ : B ⊗ B ⟶ B) {x x' y y' : B _⦋0⦌}
    (e : Edge x x') (e' : Edge y y') :
    (homotopyTensor μ).map (Prod.mkHom (hoEdge e) (hoEdge e')) =
      hoEdge ((Edge.mk (X := B ⊗ B) (x₀ := (x, y)) (x₁ := (x', y')) (e.edge, e'.edge)
        (Prod.ext e.src_eq e'.src_eq) (Prod.ext e.tgt_eq e'.tgt_eq)).map μ) :=
  congrArg (hoFunctor.map μ).toFunctor.map
    (Truncated.HomotopyCategory.BinaryProduct.inverse_map_mkHom_homMk_homMk
      e.toTruncated e'.toTruncated)

variable (C : Type w) [Category.{v} C] [MonoidalCategory C]

noncomputable def tensorNerveIso : homotopyTensor (tensorNerve C) ⋙ ofNerve C ≅
    (ofNerve C).prod (ofNerve C) ⋙ tensor C :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {p q} f => by
    obtain ⟨p₁, p₂⟩ := p
    obtain ⟨q₁, q₂⟩ := q
    obtain ⟨f₁, f₂⟩ := f
    obtain ⟨p₁, rfl⟩ := Truncated.HomotopyCategory.mk_surjective p₁
    obtain ⟨p₂, rfl⟩ := Truncated.HomotopyCategory.mk_surjective p₂
    obtain ⟨q₁, rfl⟩ := Truncated.HomotopyCategory.mk_surjective q₁
    obtain ⟨q₂, rfl⟩ := Truncated.HomotopyCategory.mk_surjective q₂
    obtain ⟨e, rfl⟩ := exists_hoEdge f₁
    obtain ⟨e', rfl⟩ := exists_hoEdge f₂
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    refine (congrArg (ofNerve C).map (homotopyTensor_map_hoEdge (tensorNerve C) e e')).trans ?_
    refine (ofNerve_map_hoEdge _).trans ?_
    refine Eq.trans ?_ (congrArg₂ (fun a b => a ⊗ₘ b) (ofNerve_map_hoEdge e).symm
      (ofNerve_map_hoEdge e').symm)
    obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective p₁
    obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective p₂
    obtain ⟨x', rfl⟩ := nerveEquiv.symm.surjective q₁
    obtain ⟨y', rfl⟩ := nerveEquiv.symm.surjective q₂
    obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
    obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective e'
    rw [nerve.homEquiv_edgeMk, nerve.homEquiv_edgeMk]
    exact (Category.id_comp _).trans (Category.comp_id _)

/-- Duals of the objects of a symmetric monoidal category, as duals in its nerve. -/
noncomputable def dualityDataNerve [SymmetricCategory C] (dual : C → C)
    [∀ X, ExactPairing X (dual X)] : DualityData (nerve C) (tensorNerve C) where
  unit := nerveEquiv.symm (𝟙_ C)
  dual X := nerveEquiv.symm (dual (nerveEquiv X))
  ev X := ComposableArrows.mk₁ (ε_ (nerveEquiv X) (dual (nerveEquiv X)))
  ev_src _ := ComposableArrows.ext₀ rfl
  ev_tgt _ := ComposableArrows.ext₀ rfl
  coev X := ComposableArrows.mk₁ (η_ (nerveEquiv X) (dual (nerveEquiv X)))
  coev_src _ := ComposableArrows.ext₀ rfl
  coev_tgt _ := ComposableArrows.ext₀ rfl
  contract X Y Z := ComposableArrows.mk₁
    ((α_ (dual (nerveEquiv X)) (nerveEquiv Y) (dual (nerveEquiv Y) ⊗ nerveEquiv Z)).hom ≫
      dual (nerveEquiv X) ◁ ((α_ _ _ _).inv ≫
        ((β_ (nerveEquiv Y) (dual (nerveEquiv Y))).hom ≫ ε_ (nerveEquiv Y) (dual (nerveEquiv Y))) ▷
          nerveEquiv Z ≫ (λ_ (nerveEquiv Z)).hom))
  contract_src _ _ _ := ComposableArrows.ext₀ rfl
  contract_tgt _ _ _ := ComposableArrows.ext₀ rfl
  isDuality := isDuality_of_isEquivalence (ofNerve C) (tensorNerveIso C) (Iso.refl _)
    (fun X => inferInstanceAs (ExactPairing (nerveEquiv X) (dual (nerveEquiv X))))
    (fun X => by
      refine (((Category.id_comp _).trans (Category.comp_id _)).trans ?_).symm
      exact (ofNerve_map_hoEdge _).trans ((Category.id_comp _).trans (Category.comp_id _)))
    (fun X => by
      refine (((Category.id_comp _).trans (Category.comp_id _)).trans ?_).symm
      exact (ofNerve_map_hoEdge _).trans ((Category.id_comp _).trans (Category.comp_id _)))
    (fun X Y Z => by
      refine (Category.comp_id _).trans ?_
      refine (ofNerve_map_hoEdge _).trans ?_
      refine ((Category.id_comp _).trans (Category.comp_id _)).trans ?_
      refine Eq.trans ?_ (Category.id_comp _).symm
      refine Eq.trans ?_ (congrArg (· ≫ _) (id_tensorHom_id _ _)).symm
      exact (Category.id_comp _).symm)

variable {M : Type} [CommMonoid M]

/-- The classifying simplicial set of `M`. -/
abbrev BM (M : Type) [CommMonoid M] : SSet.{0} := nerve (SingleObj M)

/-- The functor that multiplies morphisms. -/
def mulFunctor (M : Type) [CommMonoid M] : SingleObj M × SingleObj M ⥤ SingleObj M where
  obj _ := SingleObj.star M
  map f := show M from (show M from f.1) * (show M from f.2)
  map_id _ := show (1 : M) * 1 = 1 from mul_one 1
  map_comp f g := by
    show ((show M from g.1) * (show M from f.1)) * ((show M from g.2) * (show M from f.2)) =
      ((show M from g.1) * (show M from g.2)) * ((show M from f.1) * (show M from f.2))
    simp only [mul_comm, mul_left_comm]

/-- The product of `BM`. -/
def mulBM (M : Type) [CommMonoid M] : BM M ⊗ BM M ⟶ BM M where
  app _ := TypeCat.ofHom fun p => p.1.prod' p.2 ⋙ mulFunctor M

/-- The homotopy category of `BM` maps to the one-object category. -/
def valFunctor (M : Type) [CommMonoid M] : hoFunctor.obj (BM M) ⥤ SingleObj M :=
  Truncated.HomotopyCategory.descOfTruncation (𝟙 _)

def val {x y : hoFunctor.obj (BM M)} (f : x ⟶ y) : M := (valFunctor M).map f

theorem val_comp {x y z : hoFunctor.obj (BM M)} (f : x ⟶ y) (g : y ⟶ z) :
    val (f ≫ g) = val g * val f :=
  (valFunctor M).map_comp f g

theorem val_id (x : hoFunctor.obj (BM M)) : val (𝟙 x) = 1 := (valFunctor M).map_id x

theorem isUnit_val {x y : hoFunctor.obj (BM M)} (f : x ≅ y) : IsUnit (val f.hom) :=
  IsUnit.of_mul_eq_one (val f.inv) (by rw [mul_comm, ← val_comp, f.hom_inv_id, val_id])

theorem val_hoEdge {x y : (BM M) _⦋0⦌} (e : Edge x y) : val (hoEdge e) = (e.edge.hom : M) := by
  refine (Truncated.HomotopyCategory.descOfTruncation_map_homMk (𝟙 _) e.toTruncated).trans ?_
  simp [nerve.homEquiv]
  rfl

theorem val_homotopyTensor_map {x y x' y' : hoFunctor.obj (BM M)} (f : x ⟶ x') (g : y ⟶ y') :
    val ((homotopyTensor (mulBM M)).map (Prod.mkHom f g)) = val f * val g := by
  obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective x
  obtain ⟨x', rfl⟩ := Truncated.HomotopyCategory.mk_surjective x'
  obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective y
  obtain ⟨y', rfl⟩ := Truncated.HomotopyCategory.mk_surjective y'
  obtain ⟨e, rfl⟩ := exists_hoEdge f
  obtain ⟨e', rfl⟩ := exists_hoEdge g
  refine (congrArg val (homotopyTensor_map_hoEdge (mulBM M) e e')).trans ?_
  exact (val_hoEdge _).trans
    (congrArg₂ (fun a b : M => a * b) (val_hoEdge e).symm (val_hoEdge e').symm)

/-- The homotopy category of `BM` has one object. -/
theorem eq_of_BM (x y : hoFunctor.obj (BM M)) : x = y :=
  Truncated.HomotopyCategory.ext (ComposableArrows.ext₀ rfl)

/-- In a monoidal structure with product induced by multiplication, values multiply. -/
theorem val_tensorHom [MonoidalCategory (hoFunctor.obj (BM M))]
    (t : homotopyTensor (mulBM M) ≅ tensor (hoFunctor.obj (BM M)))
    {x y x' y' : hoFunctor.obj (BM M)} (f : x ⟶ x') (g : y ⟶ y') :
    val (f ⊗ₘ g) = val f * val g := by
  obtain rfl := eq_of_BM x x'
  obtain rfl := eq_of_BM y y'
  have h := congrArg val (t.hom.naturality (Prod.mkHom f g))
  rw [val_comp, val_comp, val_homotopyTensor_map] at h
  exact (isUnit_val (t.app (x, y))).mul_right_cancel (h.symm.trans (mul_comm _ _))

variable [MonoidalCategory (hoFunctor.obj (BM M))]

theorem val_whiskerLeft (t : homotopyTensor (mulBM M) ≅ tensor (hoFunctor.obj (BM M)))
    (x : hoFunctor.obj (BM M)) {y y' : hoFunctor.obj (BM M)} (g : y ⟶ y') :
    val (x ◁ g) = val g := by
  rw [← id_tensorHom, val_tensorHom t, val_id, one_mul]

theorem val_whiskerRight (t : homotopyTensor (mulBM M) ≅ tensor (hoFunctor.obj (BM M)))
    {x x' : hoFunctor.obj (BM M)} (f : x ⟶ x') (y : hoFunctor.obj (BM M)) :
    val (f ▷ y) = val f := by
  rw [← tensorHom_id, val_tensorHom t, val_id, mul_one]

/-- The associators of such a structure have value `1`, by the pentagon. -/
theorem val_associator (t : homotopyTensor (mulBM M) ≅ tensor (hoFunctor.obj (BM M)))
    (x y z : hoFunctor.obj (BM M)) : val (α_ x y z).hom = 1 := by
  have hα (x' y' z' : hoFunctor.obj (BM M)) : val (α_ x' y' z').hom = val (α_ x y z).hom := by
    obtain rfl := eq_of_BM x x'
    obtain rfl := eq_of_BM y y'
    obtain rfl := eq_of_BM z z'
    rfl
  have h := congrArg val (pentagon x x x x)
  simp only [val_comp, val_whiskerLeft t, val_whiskerRight t, hα] at h
  exact (isUnit_val (α_ x y z)).mul_left_cancel ((isUnit_val (α_ x y z)).mul_left_cancel
    (by rw [mul_one]; exact (mul_assoc _ _ _).symm.trans h))

theorem val_rightUnitor (t : homotopyTensor (mulBM M) ≅ tensor (hoFunctor.obj (BM M)))
    (x : hoFunctor.obj (BM M)) : val (ρ_ x).hom = val (λ_ x).hom := by
  have h := congrArg val (triangle x x)
  rw [val_comp, val_whiskerLeft t, val_whiskerRight t, val_associator t, mul_one] at h
  exact h.symm

theorem val_hom_app_mul_val_inv_app
    (t : homotopyTensor (mulBM M) ≅ tensor (hoFunctor.obj (BM M)))
    (p q : hoFunctor.obj (BM M) × hoFunctor.obj (BM M)) :
    val (t.hom.app p) * val (t.inv.app q) = 1 := by
  obtain rfl : p = q := Prod.ext (eq_of_BM _ _) (eq_of_BM _ _)
  rw [← val_comp, Iso.inv_hom_id_app, val_id]

omit [MonoidalCategory (hoFunctor.obj (BM M))] in
theorem isUnit_val_comp {x y z : hoFunctor.obj (BM M)} {f : x ⟶ y} {g : y ⟶ z}
    (hf : IsUnit (val f)) (hg : IsUnit (val g)) : IsUnit (val (f ≫ g)) :=
  (val_comp f g).symm ▸ hg.mul hf

/-- A commutative monoid, as a symmetric monoidal category with one object. -/
local instance monoidalCategorySingleObj : MonoidalCategory (SingleObj M) where
  tensorObj _ _ := SingleObj.star M
  whiskerLeft _ _ _ f := f
  whiskerRight f _ := f
  tensorHom f g := (mulFunctor M).map (Prod.mkHom f g)
  tensorUnit := SingleObj.star M
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  tensorHom_def f g := mul_comm (f : M) g
  id_tensorHom_id _ _ := mul_one (1 : M)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ :=
    ((mulFunctor M).map_comp (Prod.mkHom f₁ f₂) (Prod.mkHom g₁ g₂)).symm
  associator_naturality f₁ f₂ f₃ := (Category.comp_id _).trans
    ((mul_assoc (f₁ : M) f₂ f₃).trans (Category.id_comp _).symm)

local instance symmetricCategorySingleObj : SymmetricCategory (SingleObj M) where
  braiding _ _ := Iso.refl _

/-- The product of `BM`, with isomorphisms of value `g` to the product of the monoidal category. -/
noncomputable def mulIso (g : Mˣ) : homotopyTensor (mulBM M) ⋙ ofNerve (SingleObj M) ≅
    (ofNerve (SingleObj M)).prod (ofNerve (SingleObj M)) ⋙ tensor (SingleObj M) :=
  tensorNerveIso (SingleObj M) ≪≫ NatIso.ofComponents
    (fun _ =>
      { hom := (g : M)
        inv := (↑g⁻¹ : M)
        hom_inv_id := g.inv_mul
        inv_hom_id := g.mul_inv })
    fun _ => mul_comm (G := M) _ _

/-- Duals in `BM` with evaluation `a`, coevaluation `a⁻¹` and contraction `c`. -/
noncomputable def dualityDataBM (a c : Mˣ) : DualityData (BM M) (mulBM M) where
  unit := nerveEquiv.symm (SingleObj.star M)
  dual X := X
  ev _ := ComposableArrows.mk₁ (show SingleObj.star M ⟶ SingleObj.star M from (a : M))
  ev_src _ := ComposableArrows.ext₀ rfl
  ev_tgt _ := ComposableArrows.ext₀ rfl
  coev _ := ComposableArrows.mk₁ (show SingleObj.star M ⟶ SingleObj.star M from (↑a⁻¹ : M))
  coev_src _ := ComposableArrows.ext₀ rfl
  coev_tgt _ := ComposableArrows.ext₀ rfl
  contract _ _ _ := ComposableArrows.mk₁ (show SingleObj.star M ⟶ SingleObj.star M from (c : M))
  contract_src _ _ _ := ComposableArrows.ext₀ rfl
  contract_tgt _ _ _ := ComposableArrows.ext₀ rfl
  isDuality := by
    have h (m : M) (x y : (BM M) _⦋0⦌) (h₁ h₀) : (ofNerve (SingleObj M)).map (hoEdge (Edge.mk
        (X := BM M) (x₀ := x) (x₁ := y) (ComposableArrows.mk₁
          (show SingleObj.star M ⟶ SingleObj.star M from m)) h₁ h₀)) = (show M from m) :=
      (ofNerve_map_hoEdge _).trans (homEquiv_mk₁ (x := x) (y := y) _ _ _)
    refine isDuality_of_isEquivalence (ofNerve (SingleObj M)) (mulIso (c * a⁻¹)) (Iso.refl _)
      (fun _ =>
        { coevaluation' := (↑(c * a⁻¹ * a⁻¹) : M)
          evaluation' := (↑(a * (c * a⁻¹)⁻¹) : M)
          coevaluation_evaluation' := ?_
          evaluation_coevaluation' := ?_ })
      (fun X => ?_) (fun X => ?_) (fun X Y Z => ?_)
    · change (↑(a * (c * a⁻¹)⁻¹) : M) * 1 * ↑(c * a⁻¹ * a⁻¹) = 1 * 1
      rw [mul_one, mul_one, ← Units.val_mul, ← Units.val_one]
      exact congrArg _ (by group)
    · change (↑(a * (c * a⁻¹)⁻¹) : M) * 1 * ↑(c * a⁻¹ * a⁻¹) = 1 * 1
      rw [mul_one, mul_one, ← Units.val_mul, ← Units.val_one]
      exact congrArg _ (by group)
    · refine Eq.trans ?_ (congrArg (fun m : M => (↑(c * a⁻¹) * 1 : M) * m * 1) (h _ _ _ _ _)).symm
      simp
    · refine Eq.trans ?_ (congrArg (fun m : M => 1 * m * (1 * ↑(c * a⁻¹)⁻¹)) (h _ _ _ _ _)).symm
      simp
    · refine (congrArg (fun m : M => (↑(c * a⁻¹) * 1 : M) * m) (h _ _ _ _ _)).trans ?_
      change (↑(c * a⁻¹) * 1 : M) * c = 1 * (↑(a * (c * a⁻¹)⁻¹) * 1) * 1 * 1 *
        ((↑(c * a⁻¹) * 1) * (↑(c * a⁻¹) * 1)) * (↑(c * a⁻¹) * 1)
      obtain ⟨g, rfl⟩ : ∃ g, c = g * a := ⟨c * a⁻¹, (inv_mul_cancel_right c a).symm⟩
      simp only [mul_one, one_mul, ← Units.val_mul, mul_inv_cancel_right]
      exact congrArg _ (by simp [mul_comm, mul_left_comm])

end AdditionalLemmas.DualityDataSanity
