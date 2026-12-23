import Canon.CategoryTheory.Monoidal.QuasiTensor
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Defs

universe w v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄ v u

namespace CategoryTheory

open MonoidalCategory MonoidalCategory.MonoidalLeftAction Limits ZeroObject

/-- The bifunctor `(a, b) ↦ op a b` on the discrete category `ℕ`. -/
def discreteNatBifunctor (op : ℕ → ℕ → ℕ) : Discrete ℕ ⥤ Discrete ℕ ⥤ Discrete ℕ :=
  Discrete.functor fun a => Discrete.functor fun b => ⟨op a b⟩

/-- A monoidal category is a quasi-tensor category under its own tensor product, its
associator witnessing `⊗ ∘ (⊗ × Id) ≅ ⊗ ∘ (Id × ⊗)`. -/
theorem QuasiTensorCategory.exists_of_monoidal (C : Type u) [Category.{v} C]
    [MonoidalCategory C] : ∃ Q : QuasiTensorCategory C, Q.tensor = curriedTensor C :=
  ⟨⟨curriedTensor C, ⟨curriedAssociatorNatIso C⟩⟩, rfl⟩

/-- Non-instance: `(a, b) ↦ 2a + b` on discrete `ℕ` is not a quasi-tensor product, since
`(1 ⊗ 0) ⊗ 0 = 4 ≠ 2 = 1 ⊗ (0 ⊗ 0)`. -/
theorem QuasiTensorCategory.not_exists_twoMulAdd :
    ¬ ∃ Q : QuasiTensorCategory (Discrete ℕ),
      Q.tensor = discreteNatBifunctor (fun a b => 2 * a + b) := by
  rintro ⟨⟨T, ⟨e⟩⟩, rfl⟩
  have h := Discrete.eq_of_hom (((e.app ⟨1⟩).app ⟨0⟩).app ⟨0⟩).hom
  change 2 * (2 * 1 + 0) + 0 = 2 * 1 + (2 * 0 + 0) at h
  omega

/-- A quasi-tensor category need not have a unit: `(a, b) ↦ a + b + 1` on discrete `ℕ` is
associative up to (identity) isomorphism, but no `I` has `I ⊗ b = b`. -/
theorem QuasiTensorCategory.exists_addSucc :
    ∃ Q : QuasiTensorCategory (Discrete ℕ),
      Q.tensor = discreteNatBifunctor (fun a b => a + b + 1) :=
  ⟨⟨discreteNatBifunctor (fun a b => a + b + 1),
    ⟨Discrete.natIso fun a => Discrete.natIso fun b => Discrete.natIso fun c =>
      eqToIso (Discrete.ext (by
        change a.as + b.as + 1 + c.as + 1 = a.as + (b.as + c.as + 1) + 1
        omega))⟩⟩, rfl⟩

section RelativeTensorProduct

variable {k : Type w} [CommRing k] {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  {N : Type u₃} [Category.{v₃} N] [Preadditive N] [Linear k N]
  [MonoidalRightAction A M] [MonoidalLeftAction A N]
  {E : Type u₄} [Category.{v₄} E] [Preadditive E] [Linear k E] [HasFiniteBiproducts E]

/-- Degenerate case: if `M` has no objects then `M ⊠_A N = 0`, so a balanced functor into a
category with a non-zero object never exhibits it as `M ⊠_A N`. -/
theorem BalancedFunctor.not_isRelativeTensorProduct_of_isEmpty [IsEmpty M]
    (B : BalancedFunctor k A M N E) {Y : E} (hY : ¬ IsZero Y) : ¬ B.IsRelativeTensorProduct := by
  rintro ⟨L, _, _, _, _, _, _, _, hret⟩
  obtain ⟨n, x, i, r, hir⟩ := hret Y
  apply hY
  have hi : i = 0 := biproduct.hom_ext _ _ fun j => isEmptyElim
    (show RelativeTensor.Obj A M N from
      (show Quotient (RelativeTensor.Congr k A M N) from x j).as).fst
  rw [IsZero.iff_id_eq_zero, ← hir, hi, zero_comp]

end RelativeTensorProduct

section SystemOfProducts

variable {k : Type w} [Field k] {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]
  {G : Type u} [Group G] {C : G → Type u₂} [∀ g, Category.{v₂} (C g)] [∀ g, Preadditive (C g)]
  [∀ g, Linear k (C g)] [∀ g, HasFiniteBiproducts (C g)] [∀ g, MonoidalLeftAction D (C g)]
  [∀ g, MonoidalRightAction D (C g)] [∀ g, BimoduleAction D D (C g)]

/-- Non-instance: there is no system of products when some `C_g` has no objects but some `C_{gh}`
has a non-zero object (`M_{g,h} : C_g ⊠_D C_h ≃ C_{gh}` cannot be an equivalence). -/
theorem SystemOfProducts.isEmpty_of_isEmpty_of_not_isZero {g h : G} [IsEmpty (C g)]
    {Y : C (g * h)} (hY : ¬ IsZero Y) : IsEmpty (SystemOfProducts k D G C) :=
  ⟨fun S => BalancedFunctor.not_isRelativeTensorProduct_of_isEmpty (S.product g h (g * h) rfl) hY
    (S.isRelativeTensorProduct g h (g * h) rfl)⟩

/-- Positive instance (degenerate): the zero family, every object of every `C_g` zero, admits a
system of products. Tambara's `C_g ⊗_D C_h` is then zero as well, so the zero functor exhibits
`C_{gh}` as `C_g ⊠_D C_h`, and every coherence condition holds in the zero category. -/
theorem SystemOfProducts.nonempty_of_isZero (hC : ∀ g (X : C g), IsZero X) :
    Nonempty (SystemOfProducts k D G C) := by
  let B : ∀ g h l : G, BalancedFunctor k D (C g) (C h) (C l) := fun g h l =>
    { functor := (Functor.const _).obj ((Functor.const _).obj 0)
      additive := ⟨fun {_ _ _ _} => by ext; exact (hC _ _).eq_of_src _ _⟩
      linear := ⟨fun {_ _} _ _ => by ext; exact (hC _ _).eq_of_src _ _⟩
      additive_obj := fun _ => ⟨fun {_ _ _ _} => (hC _ _).eq_of_src _ _⟩
      linear_obj := fun _ => ⟨fun {_ _} _ _ => (hC _ _).eq_of_src _ _⟩
      balancing := fun _ _ _ => (hC _ _).iso (hC _ _)
      naturality_left := by intros; exact (hC _ _).eq_of_src _ _
      naturality_mid := by intros; exact (hC _ _).eq_of_src _ _
      naturality_right := by intros; exact (hC _ _).eq_of_src _ _
      balancing_assoc := fun _ _ _ _ => (hC _ _).eq_of_src _ _
      balancing_unit := fun _ _ => (hC _ _).eq_of_src _ _ }
  have hR : ∀ g h (X : RelativeTensor k D (C g) (C h)), IsZero X := fun g h X => by
    have := (RelativeTensor.proj k D (C g) (C h)).additive
    let x : RelativeTensor.Obj D (C g) (C h) :=
      (show Quotient (RelativeTensor.Congr k D (C g) (C h)) from X).as
    rw [IsZero.iff_id_eq_zero]
    have e : 𝟙 X = ((RelativeTensor.proj k D (C g) (C h)).functor.map (𝟙 x.fst)).app x.snd := by
      rw [Functor.map_id]
      rfl
    rw [e, (hC _ _).eq_of_src (𝟙 _) 0, Functor.map_zero, NatTrans.app_zero]
    rfl
  have IR : ∀ g h l, (B g h l).IsRelativeTensorProduct := fun g h l =>
    ⟨(Functor.const _).obj 0,
      NatIso.ofComponents (fun _ => NatIso.ofComponents (fun _ => (hC _ _).iso (hC _ _))
        (by intros; exact (hC _ _).eq_of_src _ _)) (by intros; ext; exact (hC _ _).eq_of_src _ _),
      ⟨fun {_ _ _ _} => (hC _ _).eq_of_src _ _⟩, ⟨fun {_ _} _ _ => (hC _ _).eq_of_src _ _⟩,
      ⟨fun {_ _} _ => ⟨0, (hC _ _).eq_of_src _ _⟩⟩,
      ⟨fun {X _ _ _} _ => (hR g h X).eq_of_src _ _⟩,
      fun _ _ _ => (hC _ _).eq_of_src _ _,
      ⟨fun X _ _ => ⟨X, 𝟙 X, 𝟙 X, (hC _ _).eq_of_src _ _, (hC _ _).eq_of_src _ _⟩⟩,
      fun _ => ⟨0, Fin.elim0, 0, 0, (hC _ _).eq_of_src _ _⟩⟩
  let LL : ∀ g h l (y : C h), ((B g h l).functor.flip.obj y).LeftLinear D := fun g h l y =>
    { μₗ := fun _ _ => (hC _ _).to_ _
      δₗ := fun _ _ => (hC _ _).to_ _
      μₗ_naturality_left := by intros; exact (hC _ _).eq_of_src _ _
      μₗ_naturality_right := by intros; exact (hC _ _).eq_of_src _ _
      μₗ_associativity := by intros; exact (hC _ _).eq_of_src _ _
      μₗ_unitality := by intros; exact (hC _ _).eq_of_src _ _
      δₗ_naturality_left := by intros; exact (hC _ _).eq_of_src _ _
      δₗ_naturality_right := by intros; exact (hC _ _).eq_of_src _ _
      δₗ_associativity := by intros; exact (hC _ _).eq_of_src _ _
      δₗ_unitality_inv := by intros; exact (hC _ _).eq_of_src _ _
      μₗ_comp_δₗ := by intros; exact (hC _ _).eq_of_src _ _
      δₗ_comp_μₗ := by intros; exact (hC _ _).eq_of_src _ _ }
  let RL : ∀ g h l (x : C g), ((B g h l).functor.obj x).RightLinear D := fun g h l x =>
    { μᵣ := fun _ _ => (hC _ _).to_ _
      δᵣ := fun _ _ => (hC _ _).to_ _
      μᵣ_naturality_left := by intros; exact (hC _ _).eq_of_src _ _
      μᵣ_naturality_right := by intros; exact (hC _ _).eq_of_src _ _
      μᵣ_associativity := by intros; exact (hC _ _).eq_of_src _ _
      μᵣ_unitality := by intros; exact (hC _ _).eq_of_src _ _
      δᵣ_naturality_left := by intros; exact (hC _ _).eq_of_src _ _
      δᵣ_naturality_right := by intros; exact (hC _ _).eq_of_src _ _
      δᵣ_associativity := by intros; exact (hC _ _).eq_of_src _ _
      δᵣ_unitality_inv := by intros; exact (hC _ _).eq_of_src _ _
      μᵣ_comp_δᵣ := by intros; exact (hC _ _).eq_of_src _ _
      δᵣ_comp_μᵣ := by intros; exact (hC _ _).eq_of_src _ _ }
  exact ⟨{ product := fun g h l _ => B g h l
           leftLinear := fun g h l _ => LL g h l
           rightLinear := fun g h l _ => RL g h l
           leftLinear_naturality := by intros; exact (hC _ _).eq_of_src _ _
           rightLinear_naturality := by intros; exact (hC _ _).eq_of_src _ _
           balancing_leftLinear := by intros; exact (hC _ _).eq_of_src _ _
           balancing_rightLinear := by intros; exact (hC _ _).eq_of_src _ _
           leftLinear_rightLinear := by intros; exact (hC _ _).eq_of_src _ _
           isRelativeTensorProduct := fun g h l _ => IR g h l
           associator := fun _ _ _ _ _ _ _ _ _ _ =>
             NatIso.ofComponents (fun _ => NatIso.ofComponents (fun _ => NatIso.ofComponents
               (fun _ => (hC _ _).iso (hC _ _)) fun _ => (hC _ _).eq_of_src _ _)
               fun _ => by ext; exact (hC _ _).eq_of_src _ _)
               fun _ => by ext; exact (hC _ _).eq_of_src _ _
           associator_leftLinear := by intros; exact (hC _ _).eq_of_src _ _
           associator_rightLinear := by intros; exact (hC _ _).eq_of_src _ _
           associator_balancing_left := by intros; exact (hC _ _).eq_of_src _ _
           associator_balancing_right := by intros; exact (hC _ _).eq_of_src _ _ }⟩

/-- Non-instance: twisting the associator of a system of products by a natural automorphism `θ`
of `⊗_{fg,h} ∘ (⊗_{f,g} × Id)` that does not commute with the left `D`-action on the first
variable violates `associator_leftLinear`, so `θ ≪≫ α` is not the associator of any system of
products with these products. In particular `α` is not determined only up to arbitrary natural
automorphisms of the trifunctor. -/
theorem SystemOfProducts.not_associator_leftLinear_of_not_leftLinear
    (S : SystemOfProducts k D G C) {f g h u v w : G} (hu : f * g = u) (hv : g * h = v)
    (hw : u * h = w) (hw' : f * v = w)
    (θ : bifunctorComp₁₂ (S.product f g u hu).functor (S.product u h w hw).functor ≅
      bifunctorComp₁₂ (S.product f g u hu).functor (S.product u h w hw).functor)
    (d : D) (x : C f) (y : C g) (z : C h)
    (hθ : ¬ d ⊴ₗ ((θ.hom.app x).app y).app z ≫
        (S.leftLinear u h w hw z).μₗ d (((S.product f g u hu).functor.obj x).obj y) ≫
          ((S.product u h w hw).functor.map ((S.leftLinear f g u hu y).μₗ d x)).app z =
      (S.leftLinear u h w hw z).μₗ d (((S.product f g u hu).functor.obj x).obj y) ≫
        ((S.product u h w hw).functor.map ((S.leftLinear f g u hu y).μₗ d x)).app z ≫
          ((θ.hom.app (d ⊙ₗ x)).app y).app z) :
    ¬ d ⊴ₗ ((((θ ≪≫ S.associator f g h u v w hu hv hw hw').hom.app x).app y).app z) ≫
        (S.leftLinear f v w hw' (((S.product g h v hv).functor.obj y).obj z)).μₗ d x =
      (S.leftLinear u h w hw z).μₗ d (((S.product f g u hu).functor.obj x).obj y) ≫
        ((S.product u h w hw).functor.map ((S.leftLinear f g u hu y).μₗ d x)).app z ≫
          (((θ ≪≫ S.associator f g h u v w hu hv hw hw').hom.app (d ⊙ₗ x)).app y).app z := by
  intro H
  apply hθ
  refine (cancel_mono
    ((((S.associator f g h u v w hu hv hw hw').hom.app (d ⊙ₗ x)).app y).app z)).1 ?_
  simp only [Iso.trans_hom, NatTrans.comp_app, actionHomRight_comp] at H
  have hS := S.associator_leftLinear f g h u v w hu hv hw hw' d x y z
  exact (Category.assoc _ _ _).trans <|
    (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans hS.symm)).trans <|
    (Category.assoc _ _ _).symm.trans <| H.trans <|
    (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm

/-- For the trivial group, `X ⊗ Y` is the single product `X_1 ⊗_{1,1} Y_1`. -/
theorem SystemOfProducts.tensor_subsingleton [Finite G] [Subsingleton G]
    (S : SystemOfProducts k D G C) (X Y : ∀ g, C g) :
    Nonempty (((S.tensor.obj X).obj Y) 1 ≅
      ((S.product 1 1 1 (mul_one 1)).functor.obj (X 1)).obj (Y 1)) := by
  change Nonempty ((⨁ fun p : {p : G × G // p.1 * p.2 = 1} =>
    ((S.product p.1.1 p.1.2 1 p.2).functor.obj (X p.1.1)).obj (Y p.1.2)) ≅ _)
  let _ : Unique {p : G × G // p.1 * p.2 = 1} :=
    ⟨⟨⟨(1, 1), mul_one 1⟩⟩, fun _ => Subsingleton.elim _ _⟩
  exact ⟨biproductUniqueIso _⟩

/-- Grading of the induced product: if `X` is concentrated in degree `g` and `Y` in degree `h`,
then `X ⊗ Y` vanishes in every degree `w ≠ g * h` (in particular `X ⊗ Y` is not `Y ⊗ X` when
`gh ≠ hg`). -/
theorem SystemOfProducts.isZero_tensor_obj_obj [Finite G] (S : SystemOfProducts k D G C)
    {X Y : ∀ g, C g} {g h w : G} (hX : ∀ g', g' ≠ g → IsZero (X g'))
    (hY : ∀ h', h' ≠ h → IsZero (Y h')) (hw : w ≠ g * h) :
    IsZero (((S.tensor.obj X).obj Y) w) := by
  change IsZero (⨁ fun p : {p : G × G // p.1 * p.2 = w} =>
    ((S.product p.1.1 p.1.2 w p.2).functor.obj (X p.1.1)).obj (Y p.1.2))
  rw [IsZero.iff_id_eq_zero]
  refine biproduct.hom_ext _ _ fun p => ?_
  have hp : IsZero (((S.product p.1.1 p.1.2 w p.2).functor.obj (X p.1.1)).obj (Y p.1.2)) := by
    by_cases h1 : p.1.1 = g
    · have h2 : p.1.2 ≠ h := fun h2 => hw (p.2.symm.trans (by rw [h1, h2]))
      have := (S.product p.1.1 p.1.2 w p.2).additive_obj (X p.1.1)
      exact Functor.map_isZero ((S.product p.1.1 p.1.2 w p.2).functor.obj (X p.1.1)) (hY _ h2)
    · have := (S.product p.1.1 p.1.2 w p.2).additive
      exact (Functor.map_isZero (S.product p.1.1 p.1.2 w p.2).functor (hX _ h1)).obj _
  exact hp.eq_of_tgt _ _

end SystemOfProducts

/-- The right tensor powers of `X`: `tpowR X 0 = 𝟙_ C` and
`tpowR X (n + 1) = tpowR X n ⊗ X`. -/
noncomputable def tpowR {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] (X : C) : ℕ → C
  | 0 => 𝟙_ C
  | n + 1 => tpowR X n ⊗ X

section TensorPower

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

private lemma tpowR_add (X : C) (a b : ℕ) :
    Nonempty (tpowR X (a + b) ≅ tpowR X a ⊗ tpowR X b) := by
  induction b with
  | zero => exact ⟨(ρ_ _).symm⟩
  | succ b ih => exact ⟨whiskerRightIso ih.some X ≪≫ α_ _ _ _⟩

private lemma tpowR_mul_iso_unit (X : C) {p : ℕ} (e : tpowR X p ≅ 𝟙_ C) (q : ℕ) :
    Nonempty (tpowR X (p * q) ≅ 𝟙_ C) := by
  induction q with
  | zero => exact ⟨Iso.refl _⟩
  | succ q ih => exact ⟨(tpowR_add X (p * q) p).some ≪≫ tensorIso ih.some e ≪≫ λ_ _⟩

end TensorPower

section FusionSubcategory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [HasBinaryBiproducts C]

private lemma mem_of_iso {P : ObjectProperty C} (hP : P.IsFusionSubcategory) {X Y : C}
    (e : Y ≅ X) (hX : P X) : P Y :=
  hP.retract_mem e.hom e.inv e.hom_inv_id hX

private lemma mem_tpowR {P : ObjectProperty C} (hP : P.IsFusionSubcategory) {X : C} (hX : P X)
    (n : ℕ) : P (tpowR X n) := by
  induction n with
  | zero => exact hP.unit_mem
  | succ n ih => exact hP.tensor_mem ih hX

private lemma mem_tpowR_mul {P : ObjectProperty C} (hP : P.IsFusionSubcategory) (X : C) {n : ℕ}
    (hX : P (tpowR X n)) (m : ℕ) : P (tpowR X (n * m)) := by
  induction m with
  | zero => exact hP.unit_mem
  | succ m ih => exact mem_of_iso hP (tpowR_add X (n * m) n).some (hP.tensor_mem ih hX)

private lemma mem_biproduct [HasFiniteBiproducts C] {P : ObjectProperty C}
    (hP : P.IsFusionSubcategory) :
    ∀ {n : ℕ} (f : Fin n → C), (∀ i, P (f i)) → P (⨁ f)
  | 0, f, _ => hP.retract_mem 0 0 (biproduct.hom_ext _ _ fun j => j.elim0) hP.unit_mem
  | n + 1, f, hf => by
    refine hP.retract_mem
      (biprod.lift (biproduct.π f 0) (biproduct.lift fun j : Fin n => biproduct.π f j.succ))
      (biprod.desc (biproduct.ι f 0) (biproduct.desc fun j : Fin n => biproduct.ι f j.succ)) ?_
      (hP.biprod_mem (hf 0) (mem_biproduct hP (fun j : Fin n => f j.succ) fun j => hf j.succ))
    rw [biprod.lift_desc, biproduct.lift_desc, ← biproduct.total, Fin.sum_univ_succ]

end FusionSubcategory

section Fusion

attribute [local instance] Abelian.hasFiniteBiproducts

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]

/-- Degenerate case decided by the source: a fusion category in which every simple object is
`≅ 𝟙` (i.e. `Vec`) is not simple. -/
theorem IsSimpleFusionCategory.not_of_forall_simple_iso_unit
    (h : ∀ X : C, Simple X → Nonempty (X ≅ 𝟙_ C)) : ¬ IsSimpleFusionCategory k C := by
  intro hC
  obtain ⟨X, hX, hne⟩ := hC.exists_simple_not_iso_unit
  exact (h X hX).elim hne.false

/-- A non-trivial fusion category whose fusion subcategories are all either everything or
trivial (only `𝟙` among their simple objects) is simple. -/
theorem IsSimpleFusionCategory.of_forall [hF : IsFusionCategory k C]
    (hne : ∃ X : C, Simple X ∧ IsEmpty (X ≅ 𝟙_ C))
    (h : ∀ P : ObjectProperty C, P.IsFusionSubcategory →
      (∀ X, P X) ∨ ∀ X, P X → Simple X → Nonempty (X ≅ 𝟙_ C)) :
    IsSimpleFusionCategory k C :=
  { toIsFusionCategory := hF, exists_simple_not_iso_unit := hne, eq_top_or_trivial := h }

/-- In a simple fusion category, a fusion subcategory containing a simple object not isomorphic
to `𝟙` contains every object. -/
theorem IsSimpleFusionCategory.mem_of_simple_not_iso_unit [hC : IsSimpleFusionCategory k C]
    {P : ObjectProperty C} (hP : P.IsFusionSubcategory) {X : C} (hX : Simple X) (hXP : P X)
    (hne : IsEmpty (X ≅ 𝟙_ C)) (Y : C) : P Y :=
  (hC.eq_top_or_trivial P hP).elim (fun h => h Y) fun h => ((h X hXP hX).elim hne.false).elim

/-- Test, abstract form of `Vec_{ℤ/p,ω}`: a fusion category whose simple objects are the tensor
powers of one simple `X ≇ 𝟙` with `X^{⊗p} ≅ 𝟙`, `p` prime, is a simple fusion category. -/
theorem IsSimpleFusionCategory.of_pointed_prime [hF : IsFusionCategory k C] {p : ℕ}
    (hp : p.Prime) (X : C) (hX : Simple X) (hX1 : IsEmpty (X ≅ 𝟙_ C))
    (hXp : Nonempty (tpowR X p ≅ 𝟙_ C))
    (hsimple : ∀ Y : C, Simple Y → ∃ n, Nonempty (Y ≅ tpowR X n)) :
    IsSimpleFusionCategory k C := by
  refine { toIsFusionCategory := hF
           exists_simple_not_iso_unit := ⟨X, hX, hX1⟩
           eq_top_or_trivial := fun P hP => ?_ }
  by_cases hex : ∃ Y, P Y ∧ Simple Y ∧ IsEmpty (Y ≅ 𝟙_ C)
  · left
    obtain ⟨Y, hYP, hY, hY1⟩ := hex
    obtain ⟨n, ⟨eY⟩⟩ := hsimple Y hY
    have hnd : ¬ p ∣ n := by
      rintro ⟨q, rfl⟩
      exact hY1.false (eY ≪≫ (tpowR_mul_iso_unit X hXp.some q).some)
    obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime
      (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hnd)) hp.one_lt
    have hnm : n * m = p * (n * m / p) + 1 := by
      have := Nat.div_add_mod (n * m) p
      omega
    have hXP : P X := by
      have h1 := mem_tpowR_mul hP X (mem_of_iso hP eY.symm hYP) m
      rw [hnm] at h1
      exact mem_of_iso hP ((λ_ X).symm ≪≫
        whiskerRightIso (tpowR_mul_iso_unit X hXp.some (n * m / p)).some.symm X) h1
    intro Z
    obtain ⟨r, S, hS, ⟨eZ⟩⟩ := hF.exists_iso_biproduct_simple Z
    refine mem_of_iso hP eZ (mem_biproduct hP S fun i => ?_)
    obtain ⟨j, ⟨e⟩⟩ := hsimple (S i) (hS i)
    exact mem_of_iso hP e (mem_tpowR hP hXP j)
  · right
    intro Y hYP hY
    by_contra hne
    exact hex ⟨Y, hYP, hY, not_nonempty_iff.1 hne⟩

end Fusion

end CategoryTheory
