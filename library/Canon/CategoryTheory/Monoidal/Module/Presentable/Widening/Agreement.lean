import Canon.CategoryTheory.Monoidal.Module.Presentable

universe w v u

namespace CategoryTheory.MonoidalCategory

open MonoidalLeftAction MonoidalRightAction

variable (A B M : Type*) [Category A] [MonoidalCategory A] [Category B] [MonoidalCategory B]
  [Category M] [MonoidalLeftAction A M] [MonoidalRightAction B M]

/-- The printed bimodule category: a left `A`-action and a right `B`-action on `M` with middle
associativity constraints `(a ⊙ₗ m) ⊙ᵣ b ≅ a ⊙ₗ (m ⊙ᵣ b)`, natural in all three variables,
such that the two pentagons commute. No triangle is asked for.

See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 7.1.7. -/
structure PentagonBimoduleAction where
  /-- The middle associativity constraint `(a ⊙ₗ m) ⊙ᵣ b ≅ a ⊙ₗ (m ⊙ᵣ b)`. -/
  middleAssoc (a : A) (m : M) (b : B) : (a ⊙ₗ m) ⊙ᵣ b ≅ a ⊙ₗ (m ⊙ᵣ b)
  /-- Naturality of the middle associativity constraint in the left variable. -/
  middleAssoc_naturality_left {a a' : A} (f : a ⟶ a') (m : M) (b : B) :
    (f ⊵ₗ m) ⊵ᵣ b ≫ (middleAssoc a' m b).hom = (middleAssoc a m b).hom ≫ f ⊵ₗ (m ⊙ᵣ b)
  /-- Naturality of the middle associativity constraint in the middle variable. -/
  middleAssoc_naturality_mid (a : A) {m m' : M} (g : m ⟶ m') (b : B) :
    (a ⊴ₗ g) ⊵ᵣ b ≫ (middleAssoc a m' b).hom = (middleAssoc a m b).hom ≫ a ⊴ₗ (g ⊵ᵣ b)
  /-- Naturality of the middle associativity constraint in the right variable. -/
  middleAssoc_naturality_right (a : A) (m : M) {b b' : B} (h : b ⟶ b') :
    (a ⊙ₗ m) ⊴ᵣ h ≫ (middleAssoc a m b').hom = (middleAssoc a m b).hom ≫ a ⊴ₗ (m ⊴ᵣ h)
  /-- The pentagon with two left actions. -/
  pentagon_left (a a' : A) (m : M) (b : B) :
    (middleAssoc (a ⊗ a') m b).hom ≫ (αₗ a a' (m ⊙ᵣ b)).hom =
      (αₗ a a' m).hom ⊵ᵣ b ≫ (middleAssoc a (a' ⊙ₗ m) b).hom ≫ a ⊴ₗ (middleAssoc a' m b).hom
  /-- The pentagon with two right actions. -/
  pentagon_right (a : A) (m : M) (b b' : B) :
    (middleAssoc a m (b ⊗ b')).hom ≫ a ⊴ₗ (αᵣ m b b').hom =
      (αᵣ (a ⊙ₗ m) b b').hom ≫ (middleAssoc a m b).hom ⊵ᵣ b' ≫ (middleAssoc a (m ⊙ᵣ b) b').hom

namespace PentagonBimoduleAction

variable {A B M}

/-- The left triangle follows from the left pentagon and naturality (Kelly's argument): the
middle associativity constraint at the unit of `A`, followed by the left unitor, is the left
unitor acted on by `b`. -/
theorem triangle_left (P : PentagonBimoduleAction A B M) (m : M) (b : B) :
    (P.middleAssoc (𝟙_ A) m b).hom ≫ (λₗ (m ⊙ᵣ b)).hom = (λₗ m).hom ⊵ᵣ b := by
  have key : 𝟙_ A ⊴ₗ ((P.middleAssoc (𝟙_ A) m b).hom ≫ (λₗ (m ⊙ᵣ b)).hom) =
      𝟙_ A ⊴ₗ ((λₗ m).hom ⊵ᵣ b) := by
    rw [← cancel_epi ((αₗ (𝟙_ A) (𝟙_ A) m).hom ⊵ᵣ b ≫
      (P.middleAssoc (𝟙_ A) (𝟙_ A ⊙ₗ m) b).hom)]
    calc ((αₗ (𝟙_ A) (𝟙_ A) m).hom ⊵ᵣ b ≫ (P.middleAssoc (𝟙_ A) (𝟙_ A ⊙ₗ m) b).hom) ≫
          𝟙_ A ⊴ₗ ((P.middleAssoc (𝟙_ A) m b).hom ≫ (λₗ (m ⊙ᵣ b)).hom)
        = ((P.middleAssoc (𝟙_ A ⊗ 𝟙_ A) m b).hom ≫ (αₗ (𝟙_ A) (𝟙_ A) (m ⊙ᵣ b)).hom) ≫
            𝟙_ A ⊴ₗ (λₗ (m ⊙ᵣ b)).hom := by
          rw [P.pentagon_left, MonoidalLeftAction.actionHomRight_comp]
          simp only [Category.assoc]
      _ = (P.middleAssoc (𝟙_ A ⊗ 𝟙_ A) m b).hom ≫ (ρ_ (𝟙_ A)).hom ⊵ₗ (m ⊙ᵣ b) := by
          rw [Category.assoc, MonoidalLeftAction.rightUnitor_actionHom]
      _ = ((ρ_ (𝟙_ A)).hom ⊵ₗ m) ⊵ᵣ b ≫ (P.middleAssoc (𝟙_ A) m b).hom := by
          rw [P.middleAssoc_naturality_left]
      _ = (αₗ (𝟙_ A) (𝟙_ A) m).hom ⊵ᵣ b ≫ (𝟙_ A ⊴ₗ (λₗ m).hom) ⊵ᵣ b ≫
            (P.middleAssoc (𝟙_ A) m b).hom := by
          rw [MonoidalLeftAction.rightUnitor_actionHom, MonoidalRightAction.comp_actionHomLeft,
            Category.assoc]
      _ = ((αₗ (𝟙_ A) (𝟙_ A) m).hom ⊵ᵣ b ≫ (P.middleAssoc (𝟙_ A) (𝟙_ A ⊙ₗ m) b).hom) ≫
            𝟙_ A ⊴ₗ ((λₗ m).hom ⊵ᵣ b) := by
          rw [P.middleAssoc_naturality_mid, Category.assoc]
  rw [← cancel_epi (λₗ[A] ((𝟙_ A ⊙ₗ m) ⊙ᵣ b)).hom,
    MonoidalLeftAction.actionUnitIso_hom_naturality, key]
  exact (MonoidalLeftAction.actionUnitIso_hom_naturality _).symm

/-- The right triangle follows from the right pentagon and naturality (Kelly's argument): the
middle associativity constraint at the unit of `B`, followed by `a` acting on the right unitor,
is the right unitor. -/
theorem triangle_right (P : PentagonBimoduleAction A B M) (a : A) (m : M) :
    (P.middleAssoc a m (𝟙_ B)).hom ≫ a ⊴ₗ (ρᵣ m).hom = (ρᵣ (a ⊙ₗ m)).hom := by
  have key : ((P.middleAssoc a m (𝟙_ B)).hom ≫ a ⊴ₗ (ρᵣ m).hom) ⊵ᵣ 𝟙_ B =
      (ρᵣ (a ⊙ₗ m)).hom ⊵ᵣ 𝟙_ B := by
    rw [← cancel_epi (αᵣ (a ⊙ₗ m) (𝟙_ B) (𝟙_ B)).hom,
      ← cancel_mono (P.middleAssoc a m (𝟙_ B)).hom]
    simp only [Category.assoc]
    calc (αᵣ (a ⊙ₗ m) (𝟙_ B) (𝟙_ B)).hom ≫
          ((P.middleAssoc a m (𝟙_ B)).hom ≫ a ⊴ₗ (ρᵣ m).hom) ⊵ᵣ 𝟙_ B ≫
            (P.middleAssoc a m (𝟙_ B)).hom
        = (αᵣ (a ⊙ₗ m) (𝟙_ B) (𝟙_ B)).hom ≫ (P.middleAssoc a m (𝟙_ B)).hom ⊵ᵣ 𝟙_ B ≫
            (P.middleAssoc a (m ⊙ᵣ 𝟙_ B) (𝟙_ B)).hom ≫ a ⊴ₗ ((ρᵣ m).hom ⊵ᵣ 𝟙_ B) := by
          rw [MonoidalRightAction.comp_actionHomLeft, Category.assoc,
            P.middleAssoc_naturality_mid]
      _ = (P.middleAssoc a m (𝟙_ B ⊗ 𝟙_ B)).hom ≫ a ⊴ₗ (αᵣ m (𝟙_ B) (𝟙_ B)).hom ≫
            a ⊴ₗ ((ρᵣ m).hom ⊵ᵣ 𝟙_ B) := by
          rw [reassoc_of% P.pentagon_right]
      _ = (P.middleAssoc a m (𝟙_ B ⊗ 𝟙_ B)).hom ≫ a ⊴ₗ (m ⊴ᵣ (λ_ (𝟙_ B)).hom) := by
          rw [← MonoidalLeftAction.actionHomRight_comp,
            MonoidalRightAction.actionHom_leftUnitor]
      _ = (a ⊙ₗ m) ⊴ᵣ (λ_ (𝟙_ B)).hom ≫ (P.middleAssoc a m (𝟙_ B)).hom := by
          rw [P.middleAssoc_naturality_right]
      _ = (αᵣ (a ⊙ₗ m) (𝟙_ B) (𝟙_ B)).hom ≫ (ρᵣ (a ⊙ₗ m)).hom ⊵ᵣ 𝟙_ B ≫
            (P.middleAssoc a m (𝟙_ B)).hom := by
          rw [MonoidalRightAction.actionHom_leftUnitor, Category.assoc]
  rw [← cancel_epi (ρᵣ[B] ((a ⊙ₗ m) ⊙ᵣ 𝟙_ B)).hom,
    MonoidalRightAction.actionUnitIso_hom_naturality, key]
  exact (MonoidalRightAction.actionUnitIso_hom_naturality _).symm

end PentagonBimoduleAction

/-- The printed data of a bimodule category (two pentagons, no triangle) gives a
`BimoduleAction`: the two triangle fields are filled by `PentagonBimoduleAction.triangle_left`
and `PentagonBimoduleAction.triangle_right`. -/
@[reducible]
def BimoduleAction.ofPentagons {A B M} [Category A] [MonoidalCategory A] [Category B]
    [MonoidalCategory B] [Category M] [MonoidalLeftAction A M] [MonoidalRightAction B M]
    (P : PentagonBimoduleAction A B M) : BimoduleAction A B M where
  middleAssoc := P.middleAssoc
  middleAssoc_naturality_left := P.middleAssoc_naturality_left
  middleAssoc_naturality_mid := P.middleAssoc_naturality_mid
  middleAssoc_naturality_right := P.middleAssoc_naturality_right
  pentagon_left := P.pentagon_left
  pentagon_right := P.pentagon_right
  triangle_left := P.triangle_left
  triangle_right := P.triangle_right

/-- A `BimoduleAction` forgets to the printed data (its two triangles are dropped). -/
def BimoduleAction.toPentagons (H : BimoduleAction A B M) : PentagonBimoduleAction A B M where
  middleAssoc := H.middleAssoc
  middleAssoc_naturality_left := H.middleAssoc_naturality_left
  middleAssoc_naturality_mid := H.middleAssoc_naturality_mid
  middleAssoc_naturality_right := H.middleAssoc_naturality_right
  pentagon_left := H.pentagon_left
  pentagon_right := H.pentagon_right

/-- `BimoduleAction A B M` and the printed bimodule categories (two pentagons only) are the same
structures: the two triangle fields of `BimoduleAction` carry no information. The bijection
keeps the middle associativity constraint. -/
def BimoduleAction.equivPentagons : BimoduleAction A B M ≃ PentagonBimoduleAction A B M where
  toFun H := BimoduleAction.toPentagons A B M H
  invFun P := BimoduleAction.ofPentagons P
  left_inv H := by cases H; rfl
  right_inv P := by cases P; rfl

/-- Under `BimoduleAction.equivPentagons` the middle associativity constraint is unchanged. -/
theorem BimoduleAction.equivPentagons_middleAssoc (H : BimoduleAction A B M) (a : A) (m : M)
    (b : B) : (BimoduleAction.equivPentagons A B M H).middleAssoc a m b = H.middleAssoc a m b :=
  rfl

end CategoryTheory.MonoidalCategory

namespace CategoryTheory.Pr

open MonoidalCategory MonoidalCategory.MonoidalLeftAction MonoidalCategory.MonoidalRightAction
  Functor.LaxLeftLinear Functor.LaxRightLinear Functor.OplaxLeftLinear Functor.OplaxRightLinear

variable {k : Type w} [CommRing k] (A B : Pr.{w, v, u} k) [MonoidalCategory A]
  [IsTensorCategory k A] [MonoidalCategory B] [IsTensorCategory k B]

/-- The compatibility of a bimodule functor written with the printed direction of its two
structure isomorphisms, `δₗ : F (a ⊙ₗ m) → a ⊙ₗ F m` and `δᵣ : F (m ⊙ᵣ b) → F m ⊙ᵣ b`: the
two ways from `F ((a ⊙ₗ m) ⊙ᵣ b)` to `a ⊙ₗ (F m ⊙ᵣ b)` agree, one through `F (a ⊙ₗ (m ⊙ᵣ b))`
by the middle associativity constraint of `M`, the other through `(a ⊙ₗ F m) ⊙ᵣ b` and the
middle associativity constraint of `N`.

The source prints only the left `f`; `δᵣ` and this hexagon are the library's reading of the
source's remark that the right structure is defined in the same way (a choice the source does
not print).

See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 2.24. -/
def IsDeltaHexagon {M N : Pr.{w, v, u} k} [MonoidalLeftAction A M] [MonoidalRightAction B M]
    [MonoidalLeftAction A N] [MonoidalRightAction B N] [BimoduleCategory A B M]
    [BimoduleCategory A B N] (F : M ⟶ N) [F.functor.LeftLinear A] [F.functor.RightLinear B] :
    Prop :=
  ∀ (a : A) (m : M) (b : B),
    F.functor.map (BimoduleAction.middleAssoc (B := B) a m b).hom ≫
        δₗ F.functor a (m ⊙ᵣ b) ≫ a ⊴ₗ δᵣ F.functor m b =
      δᵣ F.functor (a ⊙ₗ m) b ≫ δₗ F.functor a m ⊵ᵣ b ≫
        (BimoduleAction.middleAssoc (B := B) a (F.functor.obj m) b).hom

variable {A B}

/-- The hexagon in the printed direction (with `δₗ`, `δᵣ`) holds if and only if the hexagon of
`BimoduleFunctor.μ_middleAssoc` (with `μₗ`, `μᵣ`) holds. -/
theorem isDeltaHexagon_iff {M N : Pr.{w, v, u} k} [MonoidalLeftAction A M]
    [MonoidalRightAction B M] [MonoidalLeftAction A N] [MonoidalRightAction B N]
    [BimoduleCategory A B M] [BimoduleCategory A B N] (F : M ⟶ N) [F.functor.LeftLinear A]
    [F.functor.RightLinear B] :
    IsDeltaHexagon A B F ↔ ∀ (a : A) (m : M) (b : B),
      μₗ F.functor a m ⊵ᵣ b ≫ μᵣ F.functor (a ⊙ₗ m) b ≫
          F.functor.map (BimoduleAction.middleAssoc a m b).hom =
        (BimoduleAction.middleAssoc (B := B) a (F.functor.obj m) b).hom ≫
          a ⊴ₗ μᵣ F.functor m b ≫ μₗ F.functor a (m ⊙ᵣ b) := by
  refine forall_congr' fun a => forall_congr' fun m => forall_congr' fun b => ?_
  have hX : inv (μₗ F.functor a m ⊵ᵣ b ≫ μᵣ F.functor (a ⊙ₗ m) b) =
      δᵣ F.functor (a ⊙ₗ m) b ≫ δₗ F.functor a m ⊵ᵣ b := by
    simp [Functor.LeftLinear.inv_μₗ, Functor.RightLinear.inv_μᵣ]
  have hY : inv (a ⊴ₗ μᵣ F.functor m b ≫ μₗ F.functor a (m ⊙ᵣ b)) =
      δₗ F.functor a (m ⊙ᵣ b) ≫ a ⊴ₗ δᵣ F.functor m b := by
    simp [Functor.LeftLinear.inv_μₗ, Functor.RightLinear.inv_μᵣ]
  rw [← hY, ← Category.assoc (δᵣ F.functor (a ⊙ₗ m) b), ← hX, IsIso.comp_inv_eq,
    Category.assoc, IsIso.eq_inv_comp]
  simp only [Category.assoc]

/-- Every bimodule functor satisfies the hexagon in the printed direction. -/
theorem BimoduleFunctor.isDeltaHexagon {M N : Pr.{w, v, u} k} [MonoidalLeftAction A M]
    [MonoidalRightAction B M] [MonoidalLeftAction A N] [MonoidalRightAction B N]
    [BimoduleCategory A B M] [BimoduleCategory A B N] (F : BimoduleFunctor A B M N) :
    IsDeltaHexagon A B F.toHom :=
  (isDeltaHexagon_iff F.toHom).2 F.μ_middleAssoc

/-- A left module functor that is right `B`-linear and satisfies the hexagon in the printed
direction is a bimodule functor. -/
def BimoduleFunctor.ofIsDeltaHexagon {M N : Pr.{w, v, u} k} [MonoidalLeftAction A M]
    [MonoidalRightAction B M] [MonoidalLeftAction A N] [MonoidalRightAction B N]
    [BimoduleCategory A B M] [BimoduleCategory A B N] (F : LeftModuleFunctor A M N)
    [F.functor.RightLinear B] (h : IsDeltaHexagon A B F.toHom) : BimoduleFunctor A B M N where
  toLeftModuleFunctor := F
  μ_middleAssoc := (isDeltaHexagon_iff F.toHom).1 h

/-- The underlying right `B`-module functor of a bimodule functor. -/
def BimoduleFunctor.toRightModuleFunctor {M N : Pr.{w, v, u} k} [MonoidalLeftAction A M]
    [MonoidalRightAction B M] [MonoidalLeftAction A N] [MonoidalRightAction B N]
    [BimoduleCategory A B M] [BimoduleCategory A B N] (F : BimoduleFunctor A B M N) :
    RightModuleFunctor B M N where
  toHom := F.toHom

/-- The underlying right `B`-module functor has the same underlying 1-morphism of `Pr k`. -/
@[simp]
theorem BimoduleFunctor.toRightModuleFunctor_toHom {M N : Pr.{w, v, u} k}
    [MonoidalLeftAction A M] [MonoidalRightAction B M] [MonoidalLeftAction A N]
    [MonoidalRightAction B N] [BimoduleCategory A B M] [BimoduleCategory A B N]
    (F : BimoduleFunctor A B M N) : F.toRightModuleFunctor.toHom = F.toHom :=
  rfl

section Balanced

variable (A) {M N : Pr.{w, v, u} k} [MonoidalRightAction A M] [MonoidalLeftAction A N]
  [IsRightModuleCategory k A M] [IsLeftModuleCategory k A N]

/-- The printed balanced functor out of a chosen Deligne–Kelly tensor product `T` of `M` and `N`:
a 1-morphism `F : M ⊠ N ⟶ E` of `Pr k` with a natural isomorphism
`f : F ((m ⊙ᵣ a) ⊠ n) ≅ F (m ⊠ (a ⊙ₗ n))` between its two pullbacks along `M × A × N`,
satisfying the pentagon (against `αᵣ` and `αₗ`) and the unit triangle (against `ρᵣ` and `λₗ`).

See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 2.25. -/
structure BalancedHom (T : DeligneKellyTensor M N) (E : Pr.{w, v, u} k) where
  /-- The 1-morphism `M ⊠ N ⟶ E` of `Pr k`. -/
  hom : T.pt ⟶ E
  /-- The balancing `F ((m ⊙ᵣ a) ⊠ n) ≅ F (m ⊠ (a ⊙ₗ n))`. -/
  balancing (m : M) (a : A) (n : N) :
    hom.functor.obj ((T.ι.obj (m ⊙ᵣ a)).obj n) ≅ hom.functor.obj ((T.ι.obj m).obj (a ⊙ₗ n))
  /-- Naturality of the balancing in `m`. -/
  naturality_left {m m' : M} (f : m ⟶ m') (a : A) (n : N) :
    hom.functor.map ((T.ι.map (f ⊵ᵣ a)).app n) ≫ (balancing m' a n).hom =
      (balancing m a n).hom ≫ hom.functor.map ((T.ι.map f).app (a ⊙ₗ n))
  /-- Naturality of the balancing in `a`. -/
  naturality_mid (m : M) {a a' : A} (g : a ⟶ a') (n : N) :
    hom.functor.map ((T.ι.map (m ⊴ᵣ g)).app n) ≫ (balancing m a' n).hom =
      (balancing m a n).hom ≫ hom.functor.map ((T.ι.obj m).map (g ⊵ₗ n))
  /-- Naturality of the balancing in `n`. -/
  naturality_right (m : M) (a : A) {n n' : N} (h : n ⟶ n') :
    hom.functor.map ((T.ι.obj (m ⊙ᵣ a)).map h) ≫ (balancing m a n').hom =
      (balancing m a n).hom ≫ hom.functor.map ((T.ι.obj m).map (a ⊴ₗ h))
  /-- The pentagon. -/
  balancing_assoc (m : M) (a a' : A) (n : N) :
    (balancing m (a ⊗ a') n).hom ≫ hom.functor.map ((T.ι.obj m).map (αₗ a a' n).hom) =
      hom.functor.map ((T.ι.map (αᵣ m a a').hom).app n) ≫ (balancing (m ⊙ᵣ a) a' n).hom ≫
        (balancing m a (a' ⊙ₗ n)).hom
  /-- The unit triangle. -/
  balancing_unit (m : M) (n : N) :
    (balancing m (𝟙_ A) n).hom ≫ hom.functor.map ((T.ι.obj m).map (λₗ n).hom) =
      hom.functor.map ((T.ι.map (ρᵣ m).hom).app n)

variable {A}

/-- A 2-morphism `θ : F ⟶ F'` of `Pr k` is a morphism of printed balanced functors: it
intertwines the two balancings on the pullbacks. -/
def BalancedHom.IsHom {T : DeligneKellyTensor M N} {E : Pr.{w, v, u} k}
    (P P' : BalancedHom A T E) (θ : P.hom ⟶ P'.hom) : Prop :=
  ∀ (m : M) (a : A) (n : N),
    (P.balancing m a n).hom ≫ θ.app ((T.ι.obj m).obj (a ⊙ₗ n)) =
      θ.app ((T.ι.obj (m ⊙ᵣ a)).obj n) ≫ (P'.balancing m a n).hom

/-- Precomposition with the universal functor of a Deligne–Kelly tensor product gives functors
that are `k`-linear and cocontinuous in each variable. -/
theorem DeligneKellyTensor.isBilinearCocontinuous_precomp' {C D : Pr.{w, v, u} k}
    (T : DeligneKellyTensor C D) (E : Pr.{w, v, u} k) (F : T.pt ⟶ E) :
    IsBilinearCocontinuous k ((precomp T.ι E).obj F) := by
  obtain ⟨h₁, h₂⟩ := T.isBilinearCocontinuous
  refine ⟨fun X => ?_, fun Y => ?_⟩
  · obtain ⟨_, _, _⟩ := h₁ X
    exact ⟨inferInstanceAs (T.ι.obj X ⋙ F.functor).Additive,
      inferInstanceAs ((T.ι.obj X ⋙ F.functor).Linear k),
      inferInstanceAs (Limits.PreservesColimitsOfSize.{v, v} (T.ι.obj X ⋙ F.functor))⟩
  · obtain ⟨_, _, _⟩ := h₂ Y
    exact ⟨inferInstanceAs (T.ι.flip.obj Y ⋙ F.functor).Additive,
      inferInstanceAs ((T.ι.flip.obj Y ⋙ F.functor).Linear k),
      inferInstanceAs (Limits.PreservesColimitsOfSize.{v, v} (T.ι.flip.obj Y ⋙ F.functor))⟩

/-- Restriction along the universal functor: a printed balanced functor `M ⊠ N ⟶ E` gives the
`A`-balanced functor `M ⥤ N ⥤ E` of this module, with the same balancing. -/
def BalancedHom.restrict {T : DeligneKellyTensor M N} {E : Pr.{w, v, u} k}
    (P : BalancedHom A T E) : BalancedFunctor A M N E where
  functor := (precomp T.ι E).obj P.hom
  isBilinearCocontinuous := T.isBilinearCocontinuous_precomp' E P.hom
  balancing := P.balancing
  naturality_left := P.naturality_left
  naturality_mid := P.naturality_mid
  naturality_right := P.naturality_right
  balancing_assoc := P.balancing_assoc
  balancing_unit := P.balancing_unit

/-- An `A`-balanced structure transported along a natural isomorphism `e : Q ≅ G.functor` of
functors `M ⥤ N ⥤ E`: the balancing of `Q` is `e`, then the balancing of `G`, then `e⁻¹`. -/
def BalancedFunctor.transport {E : Pr.{w, v, u} k} (G : BalancedFunctor A M N E)
    (Q : M ⥤ N ⥤ E) (hQ : IsBilinearCocontinuous k Q) (e : Q ≅ G.functor) :
    BalancedFunctor A M N E where
  functor := Q
  isBilinearCocontinuous := hQ
  balancing m a n := (e.app (m ⊙ᵣ a)).app n ≪≫ G.balancing m a n ≪≫ ((e.app m).app (a ⊙ₗ n)).symm
  naturality_left := by
    intro m m' f a n
    have h := G.naturality_left f a n
    simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv, Category.assoc]
    rw [NatTrans.naturality_app_assoc e.hom, reassoc_of% h, NatTrans.naturality_app e.inv]
  naturality_mid := by
    intro m a a' g n
    have h := G.naturality_mid m g n
    simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv, Category.assoc]
    rw [NatTrans.naturality_app_assoc e.hom, reassoc_of% h, NatTrans.naturality (e.inv.app m)]
  naturality_right := by
    intro m a n n' h
    have h' := G.naturality_right m a h
    simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv, Category.assoc]
    rw [NatTrans.naturality_assoc (e.hom.app (m ⊙ᵣ a)), reassoc_of% h',
      NatTrans.naturality (e.inv.app m)]
  balancing_assoc := by
    intro m a a' n
    have h := G.balancing_assoc m a a' n
    simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv, Category.assoc,
      Iso.inv_hom_id_app_app_assoc]
    rw [← NatTrans.naturality (e.inv.app m), reassoc_of% h, NatTrans.naturality_app_assoc e.hom]
  balancing_unit := by
    intro m n
    have h := G.balancing_unit m n
    simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv, Category.assoc]
    rw [← NatTrans.naturality (e.inv.app m), reassoc_of% h,
      ← NatTrans.naturality_app_assoc e.hom, Iso.hom_inv_id_app_app, Category.comp_id]

/-- The transported balancing makes `e` a balanced natural isomorphism. -/
theorem BalancedFunctor.isBalancedNatTrans_transport {E : Pr.{w, v, u} k}
    (G : BalancedFunctor A M N E) (Q : M ⥤ N ⥤ E) (hQ : IsBilinearCocontinuous k Q)
    (e : Q ≅ G.functor) :
    IsBalancedNatTrans A e.hom (G.transport Q hQ e).balancing G.balancing := by
  intro m a n
  simp [BalancedFunctor.transport]

/-- Restriction along the universal functor is essentially surjective: every `A`-balanced
functor `M ⥤ N ⥤ E` is isomorphic, by a balanced natural isomorphism, to the restriction of a
printed balanced functor `M ⊠ N ⟶ E`. -/
theorem BalancedHom.exists_restrict_iso (T : DeligneKellyTensor M N) {E : Pr.{w, v, u} k}
    (G : BalancedFunctor A M N E) :
    ∃ (P : BalancedHom A T E) (e : P.restrict.functor ≅ G.functor),
      IsBalancedNatTrans A e.hom P.restrict.balancing G.balancing := by
  obtain ⟨F, ⟨e⟩⟩ := T.exists_iso E G.functor G.isBilinearCocontinuous
  let G' := G.transport ((precomp T.ι E).obj F) (T.isBilinearCocontinuous_precomp' E F) e
  let P : BalancedHom A T E :=
    { hom := F
      balancing := G'.balancing
      naturality_left := G'.naturality_left
      naturality_mid := G'.naturality_mid
      naturality_right := G'.naturality_right
      balancing_assoc := G'.balancing_assoc
      balancing_unit := G'.balancing_unit }
  exact ⟨P, e, G.isBalancedNatTrans_transport _ (T.isBilinearCocontinuous_precomp' E F) e⟩

/-- A 2-morphism of `Pr k` is a morphism of printed balanced functors if and only if its
restriction along the universal functor is a balanced natural transformation. -/
theorem BalancedHom.isHom_iff {T : DeligneKellyTensor M N} {E : Pr.{w, v, u} k}
    (P P' : BalancedHom A T E) (θ : P.hom ⟶ P'.hom) :
    P.IsHom P' θ ↔
      IsBalancedNatTrans A ((precomp T.ι E).map θ) P.restrict.balancing P'.restrict.balancing :=
  Iff.rfl

/-- Restriction along the universal functor is full and faithful on isomorphisms: a balanced
natural isomorphism between the restrictions of two printed balanced functors is the restriction
of exactly one 2-isomorphism of `Pr k` between them, and that 2-isomorphism is a morphism of
printed balanced functors. -/
theorem BalancedHom.existsUnique_iso {T : DeligneKellyTensor M N} {E : Pr.{w, v, u} k}
    (P P' : BalancedHom A T E) (η : P.restrict.functor ≅ P'.restrict.functor)
    (hη : IsBalancedNatTrans A η.hom P.restrict.balancing P'.restrict.balancing) :
    ∃! θ : P.hom ≅ P'.hom, (precomp T.ι E).map θ.hom = η.hom ∧ P.IsHom P' θ.hom := by
  have := T.core_full E
  have := T.core_faithful E
  obtain ⟨f, hf⟩ := (precomp T.ι E).core.map_surjective (X := ⟨P.hom⟩) (Y := ⟨P'.hom⟩)
    ⟨by exact η⟩
  have hf' : (precomp T.ι E).map f.iso.hom = η.hom := congrArg (fun x => x.iso.hom) hf
  refine ⟨f.iso, ⟨hf', ?_⟩, fun θ hθ => ?_⟩
  · rw [BalancedHom.isHom_iff, hf']
    exact hη
  · have h : (⟨θ⟩ : (⟨P.hom⟩ : Core (T.pt ⟶ E)) ⟶ ⟨P'.hom⟩) = f :=
      (precomp T.ι E).core.map_injective (Core.hom_ext (hθ.1.trans hf'.symm))
    exact congrArg CoreHom.iso h

/-- Restriction along the universal functor of a Deligne–Kelly tensor product `T` is an
equivalence between printed balanced functors `M ⊠ N ⟶ E` (with 2-isomorphisms that intertwine
the balancings) and `A`-balanced functors `M ⥤ N ⥤ E` of this module (with balanced natural
isomorphisms): it is essentially surjective, and full and faithful on isomorphisms. -/
theorem BalancedHom.restrict_equivalence (T : DeligneKellyTensor M N) (E : Pr.{w, v, u} k) :
    (∀ G : BalancedFunctor A M N E, ∃ (P : BalancedHom A T E)
      (e : P.restrict.functor ≅ G.functor),
        IsBalancedNatTrans A e.hom P.restrict.balancing G.balancing) ∧
    ∀ (P P' : BalancedHom A T E) (η : P.restrict.functor ≅ P'.restrict.functor),
      IsBalancedNatTrans A η.hom P.restrict.balancing P'.restrict.balancing →
        ∃! θ : P.hom ≅ P'.hom, (precomp T.ι E).map θ.hom = η.hom ∧ P.IsHom P' θ.hom :=
  ⟨BalancedHom.exists_restrict_iso T, BalancedHom.existsUnique_iso⟩

end Balanced

end CategoryTheory.Pr
