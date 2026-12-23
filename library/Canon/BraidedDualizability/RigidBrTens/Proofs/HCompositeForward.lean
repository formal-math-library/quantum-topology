/-
Horizontal composites of centered bimodule categories, read in the other part of the library.
-/
import Canon.BraidedDualizability.Base.Proofs.HComposite

/-!
# Horizontal composites as horizontal compositions of the other part of the library

`BraidedDualizability.hcompositeForward` reads a presentation of a horizontal composite of
centered bimodule categories as a horizontal composition of the other part of the library, relative to the
translated composites of central algebras. It is the converse of
`BraidedDualizability.hcompositeBack`.

The laws of the middle isomorphisms and of the two outer centered structures are those of the
presentation, specialised at the units.
-/

universe u

namespace BraidedDualizability

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod

open Canon.Bridge.PrTensorCells TensorCat.BimoduleCategory

attribute [local instance] endofunctorMonoidalCategory PrTensor.sectLMonoidal
  PrTensor.sectRMonoidal brBraided bimoduleCategory carrier_monoidalPreadditive
  carrier_monoidalLinear leftFunctorMonoidal rightFunctorMonoidal algLeftMonoidal algRightMonoidal
  PrTensor.CentralAlg.leftAction PrTensor.CentralAlg.rightAction
  PrTensor.CenteredBimod.leftAction PrTensor.CenteredBimod.rightAction
  PrTensor.CentralAlg.Composite.monoidal

variable {k : Type u} [Field k] {A₁ A₂ A₃ : PrTensor.BrTensCat k}
  {C₁ D₁ : PrTensor.CentralAlg A₁ A₂} {C₂ D₂ : PrTensor.CentralAlg A₂ A₃}
  {CC DD : PrTensor.CentralAlg A₁ A₃} {M : PrTensor.CenteredBimod C₁ D₁}
  {N : PrTensor.CenteredBimod C₂ D₂} {cC : PrTensor.CentralAlg.Composite C₁ C₂ CC}
  {cD : PrTensor.CentralAlg.Composite D₁ D₂ DD} {Q : PrTensor.CenteredBimod CC DD}
  (c : PrTensor.CenteredBimod.HComposite M N cC cD Q)

/-- The balanced functor of a horizontal composite, in the other part of the library. -/
@[reducible]
noncomputable def hcompositeBalanced :
    letI : MonoidalRightAction A₂.carrier M.carrier := (centered M).outerRightAction
    letI : MonoidalLeftAction A₂.carrier N.carrier := (centered N).outerLeftAction
    Canon.BalancedFunctor k A₂.carrier M.carrier N.carrier Q.carrier :=
  let T := c.functor.toOther
  let el := T.rightExactLinear_left
  let er := T.rightExactLinear_right
  let hl := @T.balance_naturality_left
  let hm := @T.balance_naturality_middle
  let hr := @T.balance_naturality_right
  let hp := T.pentagon
  let ht := T.triangle
  let bal := c.functor.balancing
  let F := c.functor.functor
  letI : MonoidalRightAction A₂.carrier M.carrier := (centered M).outerRightAction
  letI : MonoidalLeftAction A₂.carrier N.carrier := (centered N).outerLeftAction
  { toFunctor := F
    rightExactLinear_left := el
    rightExactLinear_right := er
    balance := bal
    balance_naturality_left := hl
    balance_naturality_middle := hm
    balance_naturality_right := hr
    pentagon := hp
    triangle := ht }

/-- The balanced functor of a horizontal composite is a balanced product. -/
theorem isBalancedDeligneKellyProduct_hcompositeBalanced :
    letI : MonoidalRightAction A₂.carrier M.carrier := (centered M).outerRightAction
    letI : MonoidalLeftAction A₂.carrier N.carrier := (centered N).outerLeftAction
    (hcompositeBalanced c).IsBalancedDeligneKellyProduct :=
  isBalancedDeligneKellyProduct_congr (outerRightAction_eq M) (outerLeftAction_eq N)
    c.functor.toOther (hcompositeBalanced c) rfl (heq_of_eq rfl)
    ((isRelativeDeligneKellyProduct_iff _).1 c.isRelativeDeligneKellyProduct)

/-- The centered structure at the unit of the last category is the comparison of the unit
isomorphisms of the two actions. -/
theorem centering_unit_snd (N : PrTensor.CenteredBimod C₂ D₂) (n : N.carrier) :
    (N.centering (𝟙_ A₂.carrier, 𝟙_ A₃.bop.carrier) n).hom ≫
        (n ⊴ᵣ (η D₂.right).f) ≫ (ρᵣ[D₂.carrier] n).hom =
      (η C₂.right).f ⊵ₗ n ≫ (λₗ[C₂.carrier] n).hom := by
  have h := Crossing.intertwines_η (M := N.carrier) (F := C₂.right) (G := D₂.right)
    (fun b m => N.centering (𝟙_ A₂.carrier, b) m)
    (fun f m => intertwines_centering N (Prod.mkHom (𝟙 _) f) m)
    (intertwines_centering_right_tensor N _ _) n
  refine Eq.trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h.symm)) ?_
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  exact (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _))

/-- The centered structure at the unit of the first category is the comparison of the unit
isomorphisms of the two actions. -/
theorem centering_unit_fst (M : PrTensor.CenteredBimod C₁ D₁) (m : M.carrier) :
    (M.centering (𝟙_ A₁.carrier, 𝟙_ A₂.bop.carrier) m).hom ≫
        (m ⊴ᵣ (η D₁.left).f) ≫ (ρᵣ[D₁.carrier] m).hom =
      (η C₁.left).f ⊵ₗ m ≫ (λₗ[C₁.carrier] m).hom := by
  have h := Crossing.intertwines_η (M := M.carrier) (F := C₁.left) (G := D₁.left)
    (fun a m => M.centering (a, 𝟙_ A₂.bop.carrier) m)
    (fun f m => intertwines_centering M (Prod.mkHom f (𝟙 _)) m)
    (intertwines_centering_left_tensor M _ _) m
  refine Eq.trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h.symm)) ?_
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  exact (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _))

/-- The comparison of the left actions is natural in the two acting objects. -/
theorem hleftIso_map {x x' : C₁.carrier} (f : x ⟶ x') {y y' : C₂.carrier} (g : y ⟶ y')
    (m : M.carrier) (n : N.carrier) :
    (c.functor.functor.map (f ⊵ₗ m)).app (y ⊙ₗ n) ≫
        (c.functor.functor.obj (x' ⊙ₗ m)).map (g ⊵ₗ n) ≫ (c.leftIso x' y' m n).hom =
      (c.leftIso x y m n).hom ≫ ((cC.balanced.functor.map f).app y ≫
        (cC.balanced.functor.obj x').map g) ⊵ₗ (c.functor.functor.obj m).obj n := by
  simpa using c.leftIso_naturality f g (𝟙 m) (𝟙 n)

/-- The comparison of the right actions is natural in the two acting objects. -/
theorem hrightIso_map (m : M.carrier) (n : N.carrier) {x x' : D₁.carrier} (f : x ⟶ x')
    {y y' : D₂.carrier} (g : y ⟶ y') :
    (c.functor.functor.map (m ⊴ᵣ f)).app (n ⊙ᵣ y) ≫
        (c.functor.functor.obj (m ⊙ᵣ x')).map (n ⊴ᵣ g) ≫ (c.rightIso m n x' y').hom =
      (c.rightIso m n x y).hom ≫ (c.functor.functor.obj m).obj n ⊴ᵣ
        ((cD.balanced.functor.map f).app y ≫ (cD.balanced.functor.obj x').map g) := by
  simpa using c.rightIso_naturality (𝟙 m) (𝟙 n) f g

/-- Solving a law of the balancing for the inverted comparisons. -/
theorem balance_back {K : Type*} [Category K] {a a' b b' d d' : K} {e : a' ≅ a} {e' : b' ≅ b}
    {p : a ⟶ b} {f : a' ⟶ d} {g : d ⟶ d'} {y : d' ⟶ b'} {x : b' ⟶ d'}
    (w : e.hom ≫ p = f ≫ g ≫ y ≫ e'.hom) (hy : y ≫ x = 𝟙 d') :
    p ≫ e'.inv ≫ x = e.inv ≫ f ≫ g := by
  rw [Iso.eq_inv_comp, reassoc_of% w, Iso.hom_inv_id_assoc, hy, Category.comp_id]

/-- The associativity of the comparison of the left actions, inverted. -/
theorem hleftIso_inv_assoc (x x' : C₁.carrier) (y y' : C₂.carrier) (m : M.carrier)
    (n : N.carrier) :
    (c.leftIso (x ⊗ x') (y ⊗ y') m n).inv ≫
        (c.functor.functor.map (αₗ x x' m).hom).app ((y ⊗ y') ⊙ₗ n) ≫
          (c.functor.functor.obj (x ⊙ₗ x' ⊙ₗ m)).map (αₗ y y' n).hom =
      δ (Functor.uncurry.obj cC.balanced.functor) (x, y) (x', y') ⊵ₗ
          (c.functor.functor.obj m).obj n ≫
        (αₗ ((cC.balanced.functor.obj x).obj y) ((cC.balanced.functor.obj x').obj y')
            ((c.functor.functor.obj m).obj n)).hom ≫
          (cC.balanced.functor.obj x).obj y ⊴ₗ (c.leftIso x' y' m n).inv ≫
            (c.leftIso x y (x' ⊙ₗ m) (y' ⊙ₗ n)).inv := by
  rw [Iso.inv_comp_eq, ← reassoc_of% (c.leftIso_associativity x x' y y' m n)]
  simp [← MonoidalLeftAction.actionHomRight_comp_assoc]

/-- The associativity of the comparison of the right actions, inverted. -/
theorem hrightIso_inv_assoc (m : M.carrier) (n : N.carrier) (x x' : D₁.carrier)
    (y y' : D₂.carrier) :
    (c.rightIso m n (x ⊗ x') (y ⊗ y')).inv ≫
        (c.functor.functor.map (αᵣ m x x').hom).app (n ⊙ᵣ (y ⊗ y')) ≫
          (c.functor.functor.obj ((m ⊙ᵣ x) ⊙ᵣ x')).map (αᵣ n y y').hom =
      (c.functor.functor.obj m).obj n ⊴ᵣ
          δ (Functor.uncurry.obj cD.balanced.functor) (x, y) (x', y') ≫
        (αᵣ ((c.functor.functor.obj m).obj n) ((cD.balanced.functor.obj x).obj y)
            ((cD.balanced.functor.obj x').obj y')).hom ≫
          (c.rightIso m n x y).inv ⊵ᵣ (cD.balanced.functor.obj x').obj y' ≫
            (c.rightIso (m ⊙ᵣ x) (n ⊙ᵣ y) x' y').inv := by
  rw [Iso.inv_comp_eq, ← reassoc_of% (c.rightIso_associativity m n x x' y y')]
  simp [← MonoidalRightAction.comp_actionHomLeft_assoc]

/-- The commutation of the balancing with the left actions, inverted. -/
theorem hbalancing_leftIso_inv (x : C₁.carrier) (y : C₂.carrier) (m : M.carrier) (a : A₂.carrier)
    (n : N.carrier) :
    (cC.balanced.functor.obj x).obj y ⊴ₗ (c.functor.balancing m a n).hom ≫
        (c.leftIso x y m (a ⊙ₗ n)).inv ≫
          (c.functor.functor.obj (x ⊙ₗ m)).map ((αₗ y (C₂.left.obj a).1 n).inv ≫
            (((C₂.left.obj a).2.β y).inv ⊵ₗ n) ≫ (αₗ (C₂.left.obj a).1 y n).hom) =
      (c.leftIso x y (m ⊙ᵣ a) n).inv ≫
        (c.functor.functor.map (middleAssocIso x m (D₁.right.obj a).1).inv).app (y ⊙ₗ n) ≫
          (c.functor.balancing (x ⊙ₗ m) a (y ⊙ₗ n)).hom := by
  refine balance_back (c.balancing_leftIso x y m a n) ?_
  refine ((Functor.map_comp _ _ _).symm.trans (congrArg _ ?_)).trans
    (CategoryTheory.Functor.map_id _ _)
  exact conj_inv_comp_conj ((C₂.left.obj a).2.β y).symm n

/-- The commutation of the balancing with the right actions, inverted. -/
theorem hbalancing_rightIso_inv (m : M.carrier) (a : A₂.carrier) (n : N.carrier)
    (x : D₁.carrier) (y : D₂.carrier) :
    (c.functor.balancing m a n).hom ⊵ᵣ (cD.balanced.functor.obj x).obj y ≫
        (c.rightIso m (a ⊙ₗ n) x y).inv ≫
          (c.functor.functor.obj (m ⊙ᵣ x)).map
            (middleAssocIso (C₂.left.obj a).1 n y).hom =
      (c.rightIso (m ⊙ᵣ a) n x y).inv ≫
        (c.functor.functor.map ((αᵣ m (D₁.right.obj a).1 x).inv ≫
            (m ⊴ᵣ ((D₁.right.obj a).2.β x).hom) ≫ (αᵣ m x (D₁.right.obj a).1).hom)).app
          (n ⊙ᵣ y) ≫
          (c.functor.balancing (m ⊙ᵣ x) a (n ⊙ᵣ y)).hom := by
  refine balance_back (c.balancing_rightIso m a n x y) ?_
  exact ((Functor.map_comp _ _ _).symm.trans (congrArg _ (Iso.inv_hom_id _))).trans
    (CategoryTheory.Functor.map_id _ _)

/-- The two componentwise actions commute, for the inverted comparisons. -/
theorem hactions_commute (x : C₁.carrier) (y : C₂.carrier) (m : M.carrier) (n : N.carrier)
    (x' : D₁.carrier) (y' : D₂.carrier) :
    (c.leftIso x y m n).inv ⊵ᵣ (cD.balanced.functor.obj x').obj y' ≫
        (c.rightIso (x ⊙ₗ m) (y ⊙ₗ n) x' y').inv ≫
          (c.functor.functor.map (middleAssocIso x m x').hom).app ((y ⊙ₗ n) ⊙ᵣ y') ≫
            (c.functor.functor.obj (x ⊙ₗ m ⊙ᵣ x')).map (middleAssocIso y n y').hom =
      (middleAssocIso ((cC.balanced.functor.obj x).obj y) ((c.functor.functor.obj m).obj n)
          ((cD.balanced.functor.obj x').obj y')).hom ≫
        (cC.balanced.functor.obj x).obj y ⊴ₗ (c.rightIso m n x' y').inv ≫
          (c.leftIso x y (m ⊙ᵣ x') (n ⊙ᵣ y')).inv := by
  rw [← cancel_mono ((c.leftIso x y (m ⊙ᵣ x') (n ⊙ᵣ y')).hom ≫
    (cC.balanced.functor.obj x).obj y ⊴ₗ (c.rightIso m n x' y').hom)]
  simp only [Category.assoc]
  rw [c.middle x y m n x' y']
  simp [← MonoidalRightAction.comp_actionHomLeft_assoc,
    ← MonoidalLeftAction.actionHomRight_comp]

/-- A balancing between two pairs of mutually inverse morphisms. -/
theorem balance_sandwich {K : Type*} [Category K] {p q r t q' q'' r' p' : K} {u : p ⟶ q}
    {b : q ⟶ r} {w : r ⟶ t} {v : t ⟶ r'} {w' : q ⟶ q'} {b₁ : q' ⟶ t} {v' : q' ⟶ q''}
    {b₀ : q'' ⟶ r'} {w'' : p ⟶ p'} {u' : p' ⟶ q'} {i : p' ⟶ q''} (e₁ : b ≫ w = w' ≫ b₁)
    (e₂ : b₁ ≫ v = v' ≫ b₀) (e₃ : u ≫ w' = w'' ≫ u') (e₄ : u' ≫ v' = i) :
    u ≫ b ≫ w ≫ v = w'' ≫ i ≫ b₀ := by
  rw [reassoc_of% e₁, e₂, reassoc_of% e₃, reassoc_of% e₄]

/-- The balancing of a horizontal composite at the units of the acting objects. -/
theorem hbalancing_unit (m : M.carrier) (a : A₂.carrier) (n : N.carrier) :
    (c.functor.functor.map ((λₗ[C₁.carrier] m).inv ⊵ᵣ (D₁.right.obj a).1)).app
          (𝟙_ C₂.carrier ⊙ₗ n) ≫
        (c.functor.balancing (𝟙_ C₁.carrier ⊙ₗ m) a (𝟙_ C₂.carrier ⊙ₗ n)).hom ≫
          (c.functor.functor.obj (𝟙_ C₁.carrier ⊙ₗ m)).map
              ((C₂.left.obj a).1 ⊴ₗ (λₗ[C₂.carrier] n).hom) ≫
            (c.functor.functor.map (λₗ[C₁.carrier] m).hom).app ((C₂.left.obj a).1 ⊙ₗ n) =
      (c.functor.functor.obj (m ⊙ᵣ (D₁.right.obj a).1)).map (λₗ[C₂.carrier] n).hom ≫
        (c.functor.balancing m a n).hom := by
  refine (balance_sandwich ((c.functor.toOther.balance_naturality_right _ a _).symm)
    ((c.functor.toOther.balance_naturality_left (λₗ[C₁.carrier] m).hom a n).symm)
    ((c.functor.functor.map _).naturality _).symm
    (((NatTrans.comp_app _ _ _).symm).trans ((congrArg (fun t => NatTrans.app t n)
      ((Functor.map_comp _ _ _).symm.trans (congrArg _ ?_))).trans
        (congrArg (fun t => NatTrans.app t n) (CategoryTheory.Functor.map_id _ _))))).trans ?_
  · exact (MonoidalRightAction.comp_actionHomLeft _ _ _).symm.trans
      ((congrArg (· ⊵ᵣ _) (Iso.inv_hom_id _)).trans (MonoidalRightAction.id_actionHomLeft _ _))
  · exact congrArg (_ ≫ ·) (Category.id_comp _)

/-- Bracketing the first three of four morphisms. -/
theorem bracket_three {K : Type*} [Category K] {a b c d e : K} {x : a ⟶ e} {p : a ⟶ b}
    {q : b ⟶ c} {r : c ⟶ d} {s : d ⟶ e} (h : x = p ≫ q ≫ r ≫ s) : x = (p ≫ q ≫ r) ≫ s := by
  simp [h]

/-- Three comparisons in turn, moved across. -/
theorem transport_three {K : Type*} [Category K] {p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ t : K} {i₀ : q₀ ≅ p₀}
    {i₁ : q₁ ≅ p₁} {i₂ : q₂ ≅ p₂} {i₃ : q₃ ≅ p₃} {a : p₀ ⟶ p₁} {b : p₁ ⟶ p₂} {c : p₂ ⟶ p₃}
    {a' : q₀ ⟶ q₁} {b' : q₁ ⟶ q₂} {c' : q₂ ⟶ q₃} {X : q₀ ⟶ t} {Y : q₃ ⟶ t}
    (ha : a' ≫ i₁.hom = i₀.hom ≫ a) (hb : i₁.hom ≫ b = b' ≫ i₂.hom)
    (hc : c' ≫ i₃.hom = i₂.hom ≫ c) (hX : X = a' ≫ b' ≫ c' ≫ Y) :
    i₀.inv ≫ X = (a ≫ b ≫ c) ≫ i₃.inv ≫ Y := by
  rw [hX, Iso.inv_comp_eq, Category.assoc, Category.assoc, ← reassoc_of% ha, reassoc_of% hb,
    ← reassoc_of% hc, Iso.hom_inv_id_assoc]

/-- Assembling a middle comparison at the units. -/
theorem middle_assemble {K : Type*} [Category K] {p p₁ p₂ p₃ p₄ p₅ p₆ q : K} {u : p ⟶ p₁}
    {U : p₁ ⟶ p₁} {P : p₁ ⟶ p₂} {b : p₂ ⟶ p₃} {al : p₃ ⟶ p₄} {V : p₄ ⟶ p₄} {r : p₄ ⟶ p₅}
    {y : p₅ ⟶ p₆} {cent : p ⟶ q} {v : q ⟶ p₂} {l : p₃ ⟶ p₅} {X : q ⟶ p₆}
    (hU : U = 𝟙 p₁) (hV : V = 𝟙 p₄) (hP : u ≫ P = cent ≫ v) (hl : al ≫ r = l)
    (hX : v ≫ b ≫ l ≫ y = X) :
    cent ≫ X = (u ≫ U) ≫ (P ≫ b ≫ al) ≫ (V ≫ r) ≫ y := by
  subst hU hV hX hl
  simp [reassoc_of% hP]

/-- Crossing at the left unit. -/
theorem leftUnit_crossing {C D X : Type (u + 1)} [Category.{u} C] [MonoidalCategory C]
    [Category.{u} D] [MonoidalCategory D] [Category.{u} X] [MonoidalLeftAction C X]
    [MonoidalRightAction D X] [TensorCat.BimoduleCategory C D X] {r : C} {r' : D} {m : X}
    (f : r ⊙ₗ m ⟶ m ⊙ᵣ r') :
    (λ_ r).inv ⊵ₗ m ≫ (αₗ (𝟙_ C) r m).hom ≫ (𝟙_ C ⊴ₗ f) ≫ (middleAssocIso (𝟙_ C) m r').inv =
      f ≫ (λₗ[C] m).inv ⊵ᵣ r' := by
  have h₁ : (middleAssocIso (𝟙_ C) m r').inv ≫ (λₗ[C] m).hom ⊵ᵣ r' =
      (λₗ[C] (m ⊙ᵣ r')).hom := by
    rw [Iso.inv_comp_eq]
    exact (TensorCat.BimoduleCategory.triangle_left m r').symm
  have h₂ : (λ_ r).inv ⊵ₗ m ≫ (αₗ (𝟙_ C) r m).hom ≫ (λₗ[C] (r ⊙ₗ m)).hom = 𝟙 _ := by
    rw [← MonoidalLeftAction.leftUnitor_actionHom, ← MonoidalLeftAction.comp_actionHomLeft,
      Iso.inv_hom_id, MonoidalLeftAction.id_actionHomLeft]
  rw [← cancel_mono ((λₗ[C] m).hom ⊵ᵣ r')]
  simp only [Category.assoc, h₁, ← MonoidalRightAction.comp_actionHomLeft, Iso.inv_hom_id,
    MonoidalRightAction.id_actionHomLeft, Category.comp_id]
  simp [reassoc_of% h₂]

/-- The middle comparison of the first composite acts by the centered structure and the
balancing. -/
theorem hleftIso_middle (a : A₂.carrier) (m : M.carrier) (n : N.carrier) :
    (c.leftIso (C₁.right.obj a).1 (𝟙_ C₂.carrier) m n).inv ≫
      (c.functor.functor.map (M.centering (𝟙_ A₁.carrier, a) m).hom).app (𝟙_ C₂.carrier ⊙ₗ n) ≫
        (c.functor.functor.obj (m ⊙ᵣ (D₁.right.obj a).1)).map (λₗ[C₂.carrier] n).hom ≫
          (c.functor.balancing m a n).hom =
    ((((compositeProj cC).map ((λ_ (C₁.right.obj a).1).inv ×ₘ 𝟙 (𝟙_ C₂.carrier))) ≫
      (cC.balanced.balancing (𝟙_ _) a (𝟙_ _)).hom ≫
        (compositeProj cC).map (𝟙 (𝟙_ C₁.carrier) ×ₘ (ρ_ (C₂.left.obj a).1).hom))) ⊵ₗ
          (c.functor.functor.obj m).obj n ≫
      (c.leftIso (𝟙_ C₁.carrier) (C₂.left.obj a).1 m n).inv ≫
        (c.functor.functor.map (λₗ[C₁.carrier] m).hom).app ((C₂.left.obj a).1 ⊙ₗ n) := by
  refine (transport_three
    ((Category.assoc _ _ _).trans (hleftIso_map c (λ_ (C₁.right.obj a).1).inv
      (𝟙 (𝟙_ C₂.carrier)) m n))
    (bracket_three (c.leftIso_balancing (𝟙_ _) a (𝟙_ _) m n))
    ((Category.assoc _ _ _).trans (hleftIso_map c (𝟙 (𝟙_ C₁.carrier))
      (ρ_ (C₂.left.obj a).1).hom m n)) ?_).trans (congrArg (· ≫ _)
    ((congrArg (_ ≫ ·) (MonoidalLeftAction.comp_actionHomLeft _ _ _).symm).trans
      (MonoidalLeftAction.comp_actionHomLeft _ _ _).symm))
  have e₁ := leftUnit_crossing (M.centering (𝟙_ A₁.carrier, a) m).hom
  have e₂ : (αₗ (C₂.left.obj a).1 (𝟙_ C₂.carrier) n).inv ≫ (ρ_ (C₂.left.obj a).1).hom ⊵ₗ n =
      (C₂.left.obj a).1 ⊴ₗ (λₗ[C₂.carrier] n).hom := by
    simp [MonoidalLeftAction.rightUnitor_actionHom]
  have e₃ := hbalancing_unit c m a n
  refine middle_assemble ?_ ?_ ?_
    ((Functor.map_comp _ _ _).symm.trans (congrArg _ e₂)) e₃
  · exact (congrArg _ (MonoidalLeftAction.id_actionHomLeft _ _)).trans
      (CategoryTheory.Functor.map_id _ _)
  · refine (congrArg (fun t => NatTrans.app (c.functor.functor.map t) _)
      (MonoidalLeftAction.id_actionHomLeft _ _)).trans ?_
    rw [CategoryTheory.Functor.map_id, NatTrans.id_app]
  · exact (NatTrans.comp_app _ _ _).symm.trans
      ((congrArg (fun t => NatTrans.app t (𝟙_ C₂.carrier ⊙ₗ n))
        ((Functor.map_comp _ _ _).symm.trans
          ((congrArg _ e₁).trans (Functor.map_comp _ _ _)))).trans (NatTrans.comp_app _ _ _))

/-- The balancing of a horizontal composite at the units of the right acting objects. -/
theorem hbalancing_unit_right (m : M.carrier) (a : A₂.carrier) (n : N.carrier) :
    (c.functor.functor.map ((ρᵣ[D₁.carrier] m).inv ⊵ᵣ (D₁.right.obj a).1)).app
          (n ⊙ᵣ 𝟙_ D₂.carrier) ≫
        (c.functor.balancing (m ⊙ᵣ 𝟙_ D₁.carrier) a (n ⊙ᵣ 𝟙_ D₂.carrier)).hom ≫
          (c.functor.functor.obj (m ⊙ᵣ 𝟙_ D₁.carrier)).map
              ((C₂.left.obj a).1 ⊴ₗ (ρᵣ[D₂.carrier] n).hom) ≫
            (c.functor.functor.map (ρᵣ[D₁.carrier] m).hom).app ((C₂.left.obj a).1 ⊙ₗ n) =
      (c.functor.functor.obj (m ⊙ᵣ (D₁.right.obj a).1)).map (ρᵣ[D₂.carrier] n).hom ≫
        (c.functor.balancing m a n).hom := by
  refine (balance_sandwich ((c.functor.toOther.balance_naturality_right _ a _).symm)
    ((c.functor.toOther.balance_naturality_left (ρᵣ[D₁.carrier] m).hom a n).symm)
    ((c.functor.functor.map _).naturality _).symm
    (((NatTrans.comp_app _ _ _).symm).trans ((congrArg (fun t => NatTrans.app t n)
      ((Functor.map_comp _ _ _).symm.trans (congrArg _ ?_))).trans
        (congrArg (fun t => NatTrans.app t n) (CategoryTheory.Functor.map_id _ _))))).trans ?_
  · exact (MonoidalRightAction.comp_actionHomLeft _ _ _).symm.trans
      ((congrArg (· ⊵ᵣ _) (Iso.inv_hom_id _)).trans (MonoidalRightAction.id_actionHomLeft _ _))
  · exact congrArg (_ ≫ ·) (Category.id_comp _)

/-- Crossing at the right unit. -/
theorem rightUnit_crossing {C D X : Type (u + 1)} [Category.{u} C] [MonoidalCategory C]
    [Category.{u} D] [MonoidalCategory D] [Category.{u} X] [MonoidalLeftAction C X]
    [MonoidalRightAction D X] [TensorCat.BimoduleCategory C D X] {r : C} {r' : D} {n : X}
    (f : r ⊙ₗ n ⟶ n ⊙ᵣ r') :
    ((middleAssocIso r n (𝟙_ D)).inv ≫ (f ⊵ᵣ 𝟙_ D) ≫ (αᵣ n r' (𝟙_ D)).inv) ≫
        (n ⊴ᵣ (ρ_ r').hom) =
      (r ⊴ₗ (ρᵣ[D] n).hom) ≫ f := by
  have h₁ := TensorCat.BimoduleCategory.triangle_right (D := D) r n
  simp only [Category.assoc, MonoidalRightAction.actionHom_rightUnitor, Iso.inv_hom_id_assoc]
  rw [MonoidalRightAction.unit_actionHomRight, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, Iso.inv_comp_eq, reassoc_of% h₁]

/-- A square followed by one more morphism. -/
theorem extend_right {K : Type*} [Category K] {a b c d e f g : K} {p : a ⟶ b} {q : b ⟶ c}
    {r : c ⟶ d} {s : d ⟶ e} {x : a ⟶ f} {y : f ⟶ e} (h : p ≫ q ≫ r ≫ s = x ≫ y) (t : e ⟶ g) :
    p ≫ q ≫ r ≫ s ≫ t = x ≫ y ≫ t := by
  rw [← reassoc_of% h]

/-- The right unit inserted before an associator. -/
theorem leftUnitor_inv_actionAssocIso {D X : Type (u + 1)} [Category.{u} D] [MonoidalCategory D]
    [Category.{u} X] [MonoidalRightAction D X] (m : X) (r : D) :
    m ⊴ᵣ (λ_ r).inv ≫ (αᵣ m (𝟙_ D) r).hom = (ρᵣ[D] m).inv ⊵ᵣ r := by
  rw [← cancel_mono ((ρᵣ[D] m).hom ⊵ᵣ r), Category.assoc,
    ← MonoidalRightAction.comp_actionHomLeft, Iso.inv_hom_id,
    MonoidalRightAction.id_actionHomLeft, ← MonoidalRightAction.actionHom_leftUnitor,
    ← MonoidalRightAction.actionHomRight_comp, Iso.inv_hom_id,
    MonoidalRightAction.actionHomRight_id]

/-- The middle comparison of the second composite acts by the balancing and the centered
structure. -/
theorem hrightIso_middle (a : A₂.carrier) (m : M.carrier) (n : N.carrier) :
    (c.rightIso m n (D₁.right.obj a).1 (𝟙_ D₂.carrier)).inv ≫
      (c.functor.functor.obj (m ⊙ᵣ (D₁.right.obj a).1)).map (ρᵣ[D₂.carrier] n).hom ≫
        (c.functor.balancing m a n).hom ≫
          (c.functor.functor.obj m).map (N.centering (a, 𝟙_ A₃.bop.carrier) n).hom =
    (c.functor.functor.obj m).obj n ⊴ᵣ
        ((compositeProj cD).map ((λ_ (D₁.right.obj a).1).inv ×ₘ 𝟙 (𝟙_ D₂.carrier)) ≫
          (cD.balanced.balancing (𝟙_ _) a (𝟙_ _)).hom ≫
            (compositeProj cD).map (𝟙 (𝟙_ D₁.carrier) ×ₘ (ρ_ (D₂.left.obj a).1).hom)) ≫
      (c.rightIso m n (𝟙_ D₁.carrier) (D₂.left.obj a).1).inv ≫
        (c.functor.functor.map (ρᵣ[D₁.carrier] m).hom).app (n ⊙ᵣ (D₂.left.obj a).1) := by
  refine (transport_three
    ((Category.assoc _ _ _).trans (hrightIso_map c m n (λ_ (D₁.right.obj a).1).inv
      (𝟙 (𝟙_ D₂.carrier))))
    (bracket_three (c.rightIso_balancing m n (𝟙_ _) a (𝟙_ _)))
    ((Category.assoc _ _ _).trans (hrightIso_map c m n (𝟙 (𝟙_ D₁.carrier))
      (ρ_ (D₂.left.obj a).1).hom)) ?_).trans (congrArg (· ≫ _)
    ((congrArg (_ ≫ ·) (MonoidalRightAction.actionHomRight_comp _ _ _).symm).trans
      (MonoidalRightAction.actionHomRight_comp _ _ _).symm))
  refine (Category.id_comp _).symm.trans (middle_assemble
    (v := (c.functor.functor.map ((ρᵣ[D₁.carrier] m).inv ⊵ᵣ (D₁.right.obj a).1)).app
      (n ⊙ᵣ 𝟙_ D₂.carrier)) ?_ ?_ ?_
    ((Functor.map_comp _ _ _).symm.trans ((congrArg _
      (rightUnit_crossing (N.centering (a, 𝟙_ A₃.bop.carrier) n).hom)).trans
        (Functor.map_comp _ _ _))) ?_)
  · exact (congrArg _ (MonoidalRightAction.actionHomRight_id _ _)).trans
      (CategoryTheory.Functor.map_id _ _)
  · refine (congrArg (fun t => NatTrans.app (c.functor.functor.map t) _)
      (MonoidalRightAction.actionHomRight_id _ _)).trans ?_
    rw [CategoryTheory.Functor.map_id, NatTrans.id_app]
  · refine (NatTrans.comp_app _ _ _).symm.trans ((congrArg (fun t => NatTrans.app t _)
      ((Functor.map_comp _ _ _).symm.trans (congrArg _ ?_))).trans (Category.id_comp _).symm)
    exact leftUnitor_inv_actionAssocIso m _
  · refine (congrArg (fun t => _ ≫ _ ≫ t) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      ((c.functor.functor.map (ρᵣ[D₁.carrier] m).hom).naturality
        (N.centering (a, 𝟙_ A₃.bop.carrier) n).hom)))).trans ?_
    exact extend_right (hbalancing_unit_right c m a n) _

/-- A unit square in the second variable of a bifunctor. -/
theorem key_snd {K L V : Type*} [Category K] [Category L] [Category V] (T : K ⥤ L ⥤ V) {m m' : K}
    {n₀ n₁ n₂ n₃ n₄ : L} (f : m ⟶ m') {u : m' ⟶ m'} {u' : m ⟶ m} {N : n₂ ⟶ n₃} {g : n₃ ⟶ n₄}
    {r : n₄ ⟶ n₀} {e : n₂ ⟶ n₁} {l : n₁ ⟶ n₀} (hu : u = 𝟙 m') (hu' : u' = 𝟙 m)
    (h : N ≫ g ≫ r = e ≫ l) :
    (T.map f).app n₂ ≫ (T.obj m').map N ≫ ((T.map u).app n₃ ≫ (T.obj m').map g) ≫
        (T.obj m').map r =
      ((T.map u').app n₂ ≫ (T.obj m).map e) ≫ (T.map f).app n₁ ≫ (T.obj m').map l := by
  subst hu hu'
  simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
    ← Functor.map_comp, h]
  simp only [Functor.map_comp, NatTrans.naturality_assoc]

/-- A unit square in the first variable of a bifunctor. -/
theorem key_fst {K L V : Type*} [Category K] [Category L] [Category V] (T : K ⥤ L ⥤ V)
    {m₀ m₁ m₂ m₃ m₄ : K} {n n' : L} (N : n ⟶ n') {u : n' ⟶ n'} {u' : n ⟶ n} {f : m₂ ⟶ m₃}
    {g : m₃ ⟶ m₄} {r : m₄ ⟶ m₀} {e : m₂ ⟶ m₁} {l : m₁ ⟶ m₀} (hu : u = 𝟙 n') (hu' : u' = 𝟙 n)
    (h : f ≫ g ≫ r = e ≫ l) :
    (T.map f).app n ≫ (T.obj m₃).map N ≫ ((T.map g).app n' ≫ (T.obj m₄).map u) ≫
        (T.map r).app n' =
      ((T.map e).app n ≫ (T.obj m₁).map u') ≫ (T.obj m₁).map N ≫ (T.map l).app n' := by
  subst hu hu'
  simp only [CategoryTheory.Functor.map_id, Category.comp_id, NatTrans.naturality_assoc,
    NatTrans.naturality, ← NatTrans.comp_app_assoc, ← Functor.map_comp, h]

/-- A centered structure read through two comparisons at the units. -/
theorem centered_assemble {K : Type*} [Category K] {p p₁ p₂ q₁ q₂ q₃ r r₁ w w₁ o v : K}
    {I : p ⟶ p₁} {L : q₁ ≅ p₁} {L₁ : q₂ ≅ p₂} {tM : q₁ ⟶ q₃} {tN : q₃ ⟶ r} {R : r ≅ w}
    {R₁ : r₁ ≅ w₁} {H : w ⟶ o} {H' : o ⟶ w} {G : w ⟶ w₁} {tG : r ⟶ r₁} {rho : r₁ ⟶ v}
    {G' : p₁ ⟶ p₂} {tη : q₁ ⟶ q₂} {Y : q₂ ⟶ v}
    (hH : H ≫ H' = 𝟙 w) (hG : tG ≫ R₁.hom = R.hom ≫ G) (hK : tη ≫ L₁.hom = L.hom ≫ G')
    (key : tM ≫ tN ≫ tG ≫ rho = tη ≫ Y) :
    (I ≫ L.inv ≫ tM ≫ tN ≫ R.hom ≫ H) ≫ (H' ≫ G) ≫ R₁.inv ≫ rho =
      (I ≫ G') ≫ L₁.inv ≫ Y := by
  have e : G' ≫ L₁.inv = L.inv ≫ tη := by
    rw [Iso.eq_inv_comp, ← reassoc_of% hK, Iso.hom_inv_id, Category.comp_id]
  simp only [Category.assoc]
  rw [reassoc_of% hH, ← reassoc_of% hG, Iso.hom_inv_id_assoc, key, reassoc_of% e]

/-- The centered structure of a horizontal composite for the first category. -/
theorem hcenteredLeft (a : A₁.carrier) (m : M.carrier) (n : N.carrier) :
    (Q.centering (a, 𝟙_ A₃.bop.carrier) ((c.functor.functor.obj m).obj n)).hom ≫
      ((c.functor.functor.obj m).obj n ⊴ᵣ (compositeLeftIso cD).hom.app a) ≫
        (c.rightIso m n (D₁.left.obj a).1 (𝟙_ D₂.carrier)).inv ≫
          (c.functor.functor.obj (m ⊙ᵣ (D₁.left.obj a).1)).map (ρᵣ[D₂.carrier] n).hom =
    ((compositeLeftIso cC).hom.app a ⊵ₗ (c.functor.functor.obj m).obj n) ≫
      (c.leftIso (C₁.left.obj a).1 (𝟙_ C₂.carrier) m n).inv ≫
        (c.functor.functor.map (M.centering (a, 𝟙_ A₂.bop.carrier) m).hom).app
            (𝟙_ C₂.carrier ⊙ₗ n) ≫
          (c.functor.functor.obj (m ⊙ᵣ (D₁.left.obj a).1)).map (λₗ[C₂.carrier] n).hom := by
  rw [compositeLeftIso_hom_app, compositeLeftIso_hom_app]
  refine Eq.trans (congr (congrArg _ (c.centering_eq (a, 𝟙_ A₃.bop.carrier) m n))
      (congrArg (· ≫ _) (MonoidalRightAction.actionHomRight_comp _ _ _))) (Eq.trans ?_
    (congrArg (· ≫ _) (MonoidalLeftAction.comp_actionHomLeft _ _ _)).symm)
  refine centered_assemble ?_
    ((Category.assoc _ _ _).trans (hrightIso_map c m n (𝟙 (D₁.left.obj a).1)
      (η (D₂.right ⋙ Center.forget D₂.carrier))))
    ((Category.assoc _ _ _).trans (hleftIso_map c (𝟙 (C₁.left.obj a).1)
      (η (C₂.right ⋙ Center.forget C₂.carrier)) m n)) ?_
  · refine (MonoidalRightAction.actionHomRight_comp _ _ _).symm.trans ?_
    exact (congrArg _ (cD.centralIso.hom_inv_id_app _)).trans
      (MonoidalRightAction.actionHomRight_id _ _)
  · exact key_snd c.functor.functor (M.centering (a, 𝟙_ A₂.bop.carrier) m).hom
      (MonoidalRightAction.actionHomRight_id _ _) (MonoidalLeftAction.id_actionHomLeft _ _)
      ((congrArg (fun t => _ ≫ (n ⊴ᵣ t) ≫ _) (Category.comp_id (η D₂.right).f)).trans
        ((centering_unit_snd N n).trans
          (congrArg (fun t => t ⊵ₗ n ≫ _) (Category.comp_id (η C₂.right).f).symm)))

/-- The centered structure of a horizontal composite for the last category. -/
theorem hcenteredRight (e : A₃.bop.carrier) (m : M.carrier) (n : N.carrier) :
    (Q.centering (𝟙_ A₁.carrier, e) ((c.functor.functor.obj m).obj n)).hom ≫
      ((c.functor.functor.obj m).obj n ⊴ᵣ (compositeRightIso cD).hom.app e) ≫
        (c.rightIso m n (𝟙_ D₁.carrier) (D₂.right.obj e).1).inv ≫
          (c.functor.functor.map (ρᵣ[D₁.carrier] m).hom).app (n ⊙ᵣ (D₂.right.obj e).1) =
    ((compositeRightIso cC).hom.app e ⊵ₗ (c.functor.functor.obj m).obj n) ≫
      (c.leftIso (𝟙_ C₁.carrier) (C₂.right.obj e).1 m n).inv ≫
        (c.functor.functor.obj (𝟙_ C₁.carrier ⊙ₗ m)).map
            (N.centering (𝟙_ A₂.carrier, e) n).hom ≫
          (c.functor.functor.map (λₗ[C₁.carrier] m).hom).app (n ⊙ᵣ (D₂.right.obj e).1) := by
  rw [compositeRightIso_hom_app, compositeRightIso_hom_app]
  refine Eq.trans (congr (congrArg _ (c.centering_eq (𝟙_ A₁.carrier, e) m n))
      (congrArg (· ≫ _) (MonoidalRightAction.actionHomRight_comp _ _ _))) (Eq.trans ?_
    (congrArg (· ≫ _) (MonoidalLeftAction.comp_actionHomLeft _ _ _)).symm)
  refine centered_assemble ?_
    ((Category.assoc _ _ _).trans (hrightIso_map c m n
      (η (D₁.left ⋙ Center.forget D₁.carrier)) (𝟙 (D₂.right.obj e).1)))
    ((Category.assoc _ _ _).trans (hleftIso_map c
      (η (C₁.left ⋙ Center.forget C₁.carrier)) (𝟙 (C₂.right.obj e).1) m n)) ?_
  · refine (MonoidalRightAction.actionHomRight_comp _ _ _).symm.trans ?_
    exact (congrArg _ (cD.centralIso.hom_inv_id_app _)).trans
      (MonoidalRightAction.actionHomRight_id _ _)
  · exact key_fst c.functor.functor (N.centering (𝟙_ A₂.carrier, e) n).hom
      (MonoidalRightAction.actionHomRight_id _ _) (MonoidalLeftAction.id_actionHomLeft _ _)
      ((congrArg (fun t => _ ≫ (m ⊴ᵣ t) ≫ _) (Category.comp_id (η D₁.left).f)).trans
        ((centering_unit_fst M m).trans
          (congrArg (fun t => t ⊵ₗ m ≫ _) (Category.comp_id (η C₁.left).f).symm)))

/-- A horizontal composite as a horizontal composition of the other part of the library. -/
noncomputable def hcompositeForward :
    Canon.HorizontalComposition (algComposition cC) (algComposition cD) (centered M) (centered N)
      (centered Q) :=
  letI : MonoidalRightAction A₂.carrier M.carrier := (centered M).outerRightAction
  letI : MonoidalLeftAction A₂.carrier N.carrier := (centered N).outerLeftAction
  { toBalancedFunctor := hcompositeBalanced c
    leftIso := fun p m n => (c.leftIso p.1 p.2 m n).symm
    rightIso := fun m n q => (c.rightIso m n q.1 q.2).symm
    leftIso_naturality := fun {p p'} f {m m'} g {n n'} v => by
      exact (Eq.trans (invert_square ((Category.assoc _ _ _).trans
        (c.leftIso_naturality f.1 f.2 g v))) rfl)
    rightIso_naturality := fun {m m'} g {n n'} v {q q'} f => by
      exact (Eq.trans (invert_square ((Category.assoc _ _ _).trans
        (c.rightIso_naturality g v f.1 f.2))) rfl)
    leftIso_assoc := fun p p' m n => by
      exact hleftIso_inv_assoc c p.1 p'.1 p.2 p'.2 m n
    leftIso_unit := fun m n => by
      exact (Iso.inv_comp_eq _).2 (c.leftIso_unitality m n).symm
    leftIso_balance := fun p m a n => by
      exact hbalancing_leftIso_inv c p.1 p.2 m a n
    leftIso_middle := fun a m n => by
      exact hleftIso_middle c a m n
    rightIso_assoc := fun m n q q' => by
      exact hrightIso_inv_assoc c m n q.1 q'.1 q.2 q'.2
    rightIso_unit := fun m n => by
      exact (Iso.inv_comp_eq _).2 (c.rightIso_unitality m n).symm
    rightIso_balance := fun m a n q => by
      exact hbalancing_rightIso_inv c m a n q.1 q.2
    rightIso_middle := fun a m n => by
      exact hrightIso_middle c a m n
    actions_commute := fun p m n q => by
      exact hactions_commute c p.1 p.2 m n q.1 q.2
    universal := isBalancedDeligneKellyProduct_hcompositeBalanced c
    centeredLeft := fun a m n => by
      exact hcenteredLeft c a m n
    centeredRight := fun e m n => by
      exact hcenteredRight c e m n }

end BraidedDualizability
