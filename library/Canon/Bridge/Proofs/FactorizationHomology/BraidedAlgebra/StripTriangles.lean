/-
The isomorphisms of the cells of strips, compared with the units.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.StripRound
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.UnitTurn

/-!
# Triangles of strips

The isomorphisms of the cells of a multiplication by strips satisfy the three triangles, with the
unit first, in the middle and last, and are compatible with the braiding at the unit: put a unit
among two planes, or beside one, and compare the moves, which are along paths in a row.

## Main results

* `StripMultiplication.HasCells.triangle_first`, `triangle_middle`, `triangle_last`.
* `StripMultiplication.HasCells.braiding_unit_left`, `braiding_unit_right`.
-/

universe vA uA v u w

open CategoryTheory MonoidalCategory Canon InfinityCat InfinityCat.OperadicNerve
  FactorizationHomology.Disk2Op
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

open DiskFunctor DiskFunctor.Elements PlaneCoordinates

theorem comp_leg {C : Type*} [Category C] {X Y Y' Z W V : C} {x : X ⟶ Y} {y : Y ⟶ Z} {x' : X ⟶ Y'}
    {y' : Y' ⟶ Z} (h : x ≫ y = x' ≫ y') (m : Z ⟶ W) (n : W ⟶ V) :
    x ≫ (y ≫ m) ≫ n = x' ≫ (y' ≫ m) ≫ n := by
  simp [reassoc_of% h]

variable {hC : ContinuousComp (OperadicNerve.Fam (Surface.forget.{w} false)
    (Surface.continuous_comp.{w} false))}
  {P : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) → Prop}
  {F : DiskFunctor.{v, u} hC P} {A : Type uA} [Category.{vA} A]
  {K : PlaneCoordinates F A}

namespace PlaneCoordinates

/-- A morphism of pairs from its two components. -/
def pairHom {a a' b b' : A} (f : a ⟶ a') (g : b ⟶ b') : pairObj a b ⟶ pairObj a' b' :=
  Fin.cases (motive := fun i => pairObj a b i ⟶ pairObj a' b' i) f
    (Fin.cases (motive := fun i : Fin 1 => pairObj a b i.succ ⟶ pairObj a' b' i.succ) g
      fun i => i.elim0)

variable (K) in
/-- One of two planes. -/
def selOneOf (a b : A) (j : Fin 2) :
    K.pt 2 (pairObj a b) ⟶ K.pt 1 (Fin.cons (pairObj a b j) Fin.elim0) :=
  K.sel (fun _ => j) (Function.injective_of_subsingleton _) _ _
    (Fin.cases rfl fun i => i.elim0)

theorem selOneOf_π (a b : A) (j : Fin 2) :
    K.selOneOf a b j ≫ K.π (Fin.cons (pairObj a b j) Fin.elim0) (0 : Fin 1) =
      K.π (pairObj a b) j :=
  (K.sel_π _ _ _ _ _).trans (K.πTo_rfl _ _)

theorem RowEq.refl {l : ℕ} {x : Fin l → A} {a : A} (f : K.pt l x ⟶ K.val a)
    {E : PlanesEmbedding l 1} (hE : IsAxial E) (h : Hom.base f = E.toHom) : RowEq f f :=
  RowEq.of_move (Path.refl _) (IsRowPath.refl hE h) (move_refl f)

/-- A morphism row related to the identity of a plane is the identity moved along the isotopy of
the half-plane below it. -/
theorem RowEq.move_unitIsotopy {a : A} {w : K.pt 1 (Fin.cons a Fin.elim0) ⟶ K.val a}
    (h : RowEq (K.π (Fin.cons a Fin.elim0) (0 : Fin 1)) w) (A₀ : IncreasingMap)
    (hw : Hom.base w = (unitIsotopy A₀ 1).toHom)
    (γ : Path (Hom.base (K.π (Fin.cons a Fin.elim0) (0 : Fin 1))) (unitIsotopy A₀ 1).toHom)
    (hγ : ∀ t, γ t = (unitIsotopy A₀ t).toHom) :
    Elements.move (K.π (Fin.cons a Fin.elim0) (0 : Fin 1)) γ = w :=
  (RowEq.of_family (fun t => isAxial_unitIsotopy A₀ t) (isTame_unitIsotopy A₀) γ hγ).eq_of_base
    h hw.symm

end PlaneCoordinates

variable [MonoidalCategory A]

namespace StripMultiplication

variable (S : StripMultiplication K) {k l : ℕ}

theorem comp_unitS {z : Fin k → A} {x : Fin l → A} (e : K.pt k z ⟶ K.pt l x) :
    e ≫ S.unitS x = S.unitS z :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (K.hom_ext fun i => i.elim0))

/-- Multiplying two picked planes, with their objects named. -/
theorem sel_mulS_congr {s : Fin 2 → Fin l} (hs : Function.Injective s) (x : Fin l → A)
    {y y' : Fin 2 → A} (e : y = y') (h : ∀ j, x (s j) = y j) (h' : ∀ j, x (s j) = y' j) :
    K.sel s hs x y h ≫ S.mulS y ≫ Elements.lift (K.one.map (eqToHom (by rw [e]))) =
      K.sel s hs x y' h' ≫ S.mulS y' := by
  subst e
  rw [eqToHom_refl, CategoryTheory.Functor.map_id, lift_id, Category.comp_id]

variable (a b c : A)

theorem leftS_π_zero :
    S.leftS (Fin.cons a (pairObj b c)) ≫ K.π (pairObj (a ⊗ b) c) 0 =
      K.sel (firstTwo 1) (firstTwo_injective 1) (Fin.cons a (pairObj b c)) (pairObj a b)
        (Fin.cases rfl (Fin.cases rfl fun i => i.elim0)) ≫ S.mulS (pairObj a b) := by
  refine (K.pairTo_π_zero _ _ _ _ _).trans (Eq.trans ?_ (S.sel_mulS_congr (firstTwo_injective 1) _
    (y := fun j => (Fin.cons a (pairObj b c) : Fin 3 → A) (firstTwo 1 j)) (y' := pairObj a b)
    (funext fun j => by fin_cases j <;> rfl) (fun _ => rfl) _))
  exact congrArg (_ ≫ ·) ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·)
    ((lift_id _).symm.trans (congrArg Elements.lift (K.one.map_id _).symm))))

theorem rightS_π_one :
    S.rightS (Fin.cons a (pairObj b c)) ≫ K.π (pairObj a (b ⊗ c)) 1 =
      K.sel Fin.succ (Fin.succ_injective 2) (Fin.cons a (pairObj b c)) (pairObj b c)
        (fun _ => rfl) ≫ S.mulS (pairObj b c) :=
  K.pairTo_π_one _ _ _ _ _

theorem unitLeftS_π_zero :
    S.unitLeftS (Fin.cons a Fin.elim0) ≫ K.π (pairObj (𝟙_ A) a) 0 =
      S.unitS (Fin.cons a Fin.elim0) :=
  K.pairTo_π_zero _ _ _ _ _

theorem unitLeftS_π_one :
    S.unitLeftS (Fin.cons a Fin.elim0) ≫ K.π (pairObj (𝟙_ A) a) 1 =
      K.π (Fin.cons a Fin.elim0) (0 : Fin 1) :=
  K.pairTo_π_one _ _ _ _ _

theorem unitRightS_π_zero :
    S.unitRightS (Fin.cons a Fin.elim0) ≫ K.π (pairObj a (𝟙_ A)) 0 =
      K.π (Fin.cons a Fin.elim0) (0 : Fin 1) :=
  K.pairTo_π_zero _ _ _ _ _

theorem unitRightS_π_one :
    S.unitRightS (Fin.cons a Fin.elim0) ≫ K.π (pairObj a (𝟙_ A)) 1 =
      S.unitS (Fin.cons a Fin.elim0) :=
  K.pairTo_π_one _ _ _ _ _

/-- A unit put before two planes. -/
def insertFirst : K.pt 2 (pairObj a b) ⟶ K.pt 3 (Fin.cons (𝟙_ A) (pairObj a b)) :=
  S.toPlane.dropTo (pairObj a b) _ (addUnit_eq_cons _)

/-- A unit put between two planes. -/
def insertMiddle : K.pt 2 (pairObj a b) ⟶ K.pt 3 (Fin.cons a (pairObj (𝟙_ A) b)) :=
  S.insertFirst a b ≫
    K.sel _ (swapFirst 1).symm.injective _ _ (cons_swapFirst_symm (𝟙_ A) a (Fin.cons b Fin.elim0))

/-- A unit put after two planes. -/
def insertLast : K.pt 2 (pairObj a b) ⟶ K.pt 3 (Fin.cons a (pairObj b (𝟙_ A))) :=
  S.insertFirst a b ≫
    K.sel _ (rotateThree 0).symm.injective _ _ (cons_rotateThree_symm (𝟙_ A) a b Fin.elim0)

theorem insertFirst_πTo_zero :
    S.insertFirst a b ≫ K.πTo (Fin.cons (𝟙_ A) (pairObj a b)) 0 rfl = S.unitS (pairObj a b) :=
  (S.toPlane.dropTo_πTo_zero _ _ _ _).trans (S.unitAt_eq _)

theorem insertFirst_πTo_succ (j : Fin 2) {d : A} (h : pairObj a b j = d) :
    S.insertFirst a b ≫ K.πTo (Fin.cons (𝟙_ A) (pairObj a b)) j.succ h =
      K.πTo (pairObj a b) j h :=
  S.toPlane.dropTo_πTo_succ _ _ _ j h

theorem insertMiddle_πTo (i : Fin 3) {d : A}
    (h : (Fin.cons a (pairObj (𝟙_ A) b) : Fin 3 → A) i = d) :
    S.insertMiddle a b ≫ K.πTo (Fin.cons a (pairObj (𝟙_ A) b)) i h =
      S.insertFirst a b ≫ K.πTo (Fin.cons (𝟙_ A) (pairObj a b)) ((swapFirst 1).symm i)
        ((cons_swapFirst_symm (𝟙_ A) a (Fin.cons b Fin.elim0) i).trans h) :=
  (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (K.sel_πTo _ _ _ _ i h))

theorem insertLast_πTo (i : Fin 3) {d : A}
    (h : (Fin.cons a (pairObj b (𝟙_ A)) : Fin 3 → A) i = d) :
    S.insertLast a b ≫ K.πTo (Fin.cons a (pairObj b (𝟙_ A))) i h =
      S.insertFirst a b ≫ K.πTo (Fin.cons (𝟙_ A) (pairObj a b)) ((rotateThree 0).symm i)
        ((cons_rotateThree_symm (𝟙_ A) a b Fin.elim0 i).trans h) :=
  (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (K.sel_πTo _ _ _ _ i h))

theorem insertMiddle_πTo_zero :
    S.insertMiddle a b ≫ K.πTo (Fin.cons a (pairObj (𝟙_ A) b) : Fin 3 → A) 0 (a := a) rfl =
      K.π (pairObj a b) 0 :=
  (S.insertMiddle_πTo a b 0 rfl).trans
    ((S.insertFirst_πTo_succ a b 0 (d := a) rfl).trans (K.πTo_rfl _ _))

theorem insertMiddle_πTo_one :
    S.insertMiddle a b ≫ K.πTo (Fin.cons a (pairObj (𝟙_ A) b) : Fin 3 → A) 1 (a := 𝟙_ A) rfl =
      S.unitS (pairObj a b) :=
  (S.insertMiddle_πTo a b 1 rfl).trans (S.insertFirst_πTo_zero a b)

theorem insertMiddle_πTo_two :
    S.insertMiddle a b ≫ K.πTo (Fin.cons a (pairObj (𝟙_ A) b) : Fin 3 → A) 2 (a := b) rfl =
      K.π (pairObj a b) 1 :=
  (S.insertMiddle_πTo a b 2 rfl).trans
    ((S.insertFirst_πTo_succ a b 1 (d := b) rfl).trans (K.πTo_rfl _ _))

theorem insertLast_πTo_zero :
    S.insertLast a b ≫ K.πTo (Fin.cons a (pairObj b (𝟙_ A)) : Fin 3 → A) 0 (a := a) rfl =
      K.π (pairObj a b) 0 :=
  (S.insertLast_πTo a b 0 rfl).trans
    ((S.insertFirst_πTo_succ a b 0 (d := a) rfl).trans (K.πTo_rfl _ _))

theorem insertLast_πTo_one :
    S.insertLast a b ≫ K.πTo (Fin.cons a (pairObj b (𝟙_ A)) : Fin 3 → A) 1 (a := b) rfl =
      K.π (pairObj a b) 1 :=
  (S.insertLast_πTo a b 1 rfl).trans
    ((S.insertFirst_πTo_succ a b 1 (d := b) rfl).trans (K.πTo_rfl _ _))

theorem insertLast_πTo_two :
    S.insertLast a b ≫ K.πTo (Fin.cons a (pairObj b (𝟙_ A)) : Fin 3 → A) 2 (a := 𝟙_ A) rfl =
      S.unitS (pairObj a b) :=
  (S.insertLast_πTo a b 2 rfl).trans (S.insertFirst_πTo_zero a b)

theorem insertFirst_base :
    Hom.base (S.insertFirst a b) = (spreadConfig (DiscConfiguration.drop 2)).toHom :=
  S.toPlane.dropTo_base _

theorem insertMiddle_base : Hom.base (S.insertMiddle a b) =
    (spreadConfig (compConfig (DiscConfiguration.drop 2)
      (DiscConfiguration.relabel (swapFirst 1)))).toHom := by
  refine ((congrArg (· ≫ _) (S.toPlane.dropTo_base _)).trans ?_).trans (configHom_comp _ _)
  exact congrArg (_ ≫ ·) (configHom_relabel _).symm

theorem insertLast_base : Hom.base (S.insertLast a b) =
    (spreadConfig (compConfig (DiscConfiguration.drop 2)
      (DiscConfiguration.relabel (rotateThree 0)))).toHom := by
  refine ((congrArg (· ≫ _) (S.toPlane.dropTo_base _)).trans ?_).trans (configHom_comp _ _)
  exact congrArg (_ ≫ ·) (configHom_relabel _).symm

theorem isAxial_drop_two : IsAxial (spreadConfig (DiscConfiguration.drop 2)) :=
  isAxial_spreadConfig_standard _ (Fin.strictMono_succ) (fun _ => rfl) fun _ => rfl

theorem isAxial_dropMiddle : IsAxial (spreadConfig (compConfig (DiscConfiguration.drop 2)
    (DiscConfiguration.relabel (swapFirst 1)))) := by
  refine isAxial_spreadConfig_standard _ ?_ (fun i => ?_) fun i => ?_
  · intro i j h
    obtain ⟨rfl, rfl⟩ := fin_two_lt h
    decide
  all_goals simp [compConfig, DiscConfiguration.comp, DiscConfiguration.drop,
    DiscConfiguration.relabel]

theorem isAxial_dropLast : IsAxial (spreadConfig (compConfig (DiscConfiguration.drop 2)
    (DiscConfiguration.relabel (rotateThree 0)))) := by
  refine isAxial_spreadConfig_standard _ ?_ (fun i => ?_) fun i => ?_
  · intro i j h
    obtain ⟨rfl, rfl⟩ := fin_two_lt h
    decide
  all_goals simp [compConfig, DiscConfiguration.comp, DiscConfiguration.drop,
    DiscConfiguration.relabel]

/-- The product of two planes, as a morphism into one plane. -/
def toOne : K.pt 2 (pairObj a b) ⟶ K.pt 1 (Fin.cons (a ⊗ b) Fin.elim0) :=
  K.ofProj mulMap.toHom (Fin.cases (S.mulS (pairObj a b)) fun i => i.elim0)
    (Fin.cases ((congrArg (_ ≫ ·) planeProj_zero).trans (Category.comp_id _)) fun i => i.elim0)

theorem toOne_π : S.toOne a b ≫ K.π (Fin.cons (a ⊗ b) Fin.elim0) (0 : Fin 1) =
    S.mulS (pairObj a b) :=
  K.ofProj_π _ _ _ 0

/-! ### Legs -/

theorem insertFirst_rightS :
    S.insertFirst a b ≫ S.rightS (Fin.cons (𝟙_ A) (pairObj a b)) =
      S.toOne a b ≫ S.unitLeftS (Fin.cons (a ⊗ b) Fin.elim0) := by
  refine K.hom_ext (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (K.pairTo_π_zero _ _ _ _ _)).trans ?_)
    refine ((congrArg (_ ≫ ·) (K.πTo_rfl _ _).symm).trans (S.insertFirst_πTo_zero a b)).trans ?_
    exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (K.pairTo_π_zero _ _ _ _ _)).trans
      (S.comp_unitS _))).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (K.pairTo_π_one _ _ _ _ _)).trans ?_)
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)).trans
      ((Category.id_comp _).trans ?_)
    · refine K.hom_ext_πTo fun i => ?_
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (K.sel_πTo _ _ _ _ i rfl)).trans ?_)
      exact (S.insertFirst_πTo_succ a b i rfl).trans (Category.id_comp _).symm
    · exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (K.pairTo_π_one _ _ _ _ _)).trans (S.toOne_π a b))).symm

theorem insertFirst_sel_firstTwo :
    S.insertFirst a b ≫ K.sel (firstTwo 1) (firstTwo_injective 1)
        (Fin.cons (𝟙_ A) (pairObj a b)) (pairObj (𝟙_ A) a)
        (Fin.cases rfl (Fin.cases rfl fun i => i.elim0)) =
      K.selOneOf a b 0 ≫ S.unitLeftS (Fin.cons a Fin.elim0) := by
  refine K.hom_ext (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (K.sel_π _ _ _ _ _)).trans ?_)
    refine (S.insertFirst_πTo_zero a b).trans ?_
    exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (S.unitLeftS_π_zero a)).trans
      (S.comp_unitS _))).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (K.sel_π _ _ _ _ _)).trans ?_)
    refine (S.insertFirst_πTo_succ a b 0 rfl).trans ((K.πTo_rfl _ _).trans ?_)
    exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (S.unitLeftS_π_one a)).trans
      (selOneOf_π a b 0))).symm

theorem insertMiddle_sel_firstTwo :
    S.insertMiddle a b ≫ K.sel (firstTwo 1) (firstTwo_injective 1)
        (Fin.cons a (pairObj (𝟙_ A) b)) (pairObj a (𝟙_ A))
        (Fin.cases rfl (Fin.cases rfl fun i => i.elim0)) =
      K.selOneOf a b 0 ≫ S.unitRightS (Fin.cons a Fin.elim0) := by
  refine K.hom_ext (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (K.sel_π _ _ _ _ _)).trans ?_)
    refine (S.insertMiddle_πTo_zero a b).trans ?_
    exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (S.unitRightS_π_zero a)).trans
      (selOneOf_π a b 0))).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (K.sel_π _ _ _ _ _)).trans ?_)
    refine (S.insertMiddle_πTo_one a b).trans ?_
    exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (S.unitRightS_π_one a)).trans
      (S.comp_unitS _))).symm

theorem insertMiddle_sel_succ :
    S.insertMiddle a b ≫ K.sel Fin.succ (Fin.succ_injective 2)
        (Fin.cons a (pairObj (𝟙_ A) b)) (pairObj (𝟙_ A) b) (fun _ => rfl) =
      K.selOneOf a b 1 ≫ S.unitLeftS (Fin.cons b Fin.elim0) := by
  refine K.hom_ext (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (K.sel_π _ _ _ _ _)).trans ?_)
    refine (S.insertMiddle_πTo_one a b).trans ?_
    exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (S.unitLeftS_π_zero b)).trans
      (S.comp_unitS _))).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (K.sel_π _ _ _ _ _)).trans ?_)
    refine (S.insertMiddle_πTo_two a b).trans ?_
    exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (S.unitLeftS_π_one b)).trans
      (selOneOf_π a b 1))).symm

theorem insertLast_sel_succ :
    S.insertLast a b ≫ K.sel Fin.succ (Fin.succ_injective 2)
        (Fin.cons a (pairObj b (𝟙_ A))) (pairObj b (𝟙_ A)) (fun _ => rfl) =
      K.selOneOf a b 1 ≫ S.unitRightS (Fin.cons b Fin.elim0) := by
  refine K.hom_ext (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (K.sel_π _ _ _ _ _)).trans ?_)
    refine (S.insertLast_πTo_one a b).trans ?_
    exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (S.unitRightS_π_zero b)).trans
      (selOneOf_π a b 1))).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (K.sel_π _ _ _ _ _)).trans ?_)
    refine (S.insertLast_πTo_two a b).trans ?_
    exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (S.unitRightS_π_one b)).trans
      (S.comp_unitS _))).symm

theorem insertLast_leftS :
    S.insertLast a b ≫ S.leftS (Fin.cons a (pairObj b (𝟙_ A))) =
      S.toOne a b ≫ S.unitRightS (Fin.cons (a ⊗ b) Fin.elim0) := by
  refine K.hom_ext (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (S.leftS_π_zero a b (𝟙_ A))).trans ?_)
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)).trans
      ((Category.id_comp _).trans ?_)
    · refine K.hom_ext_πTo (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))
      · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (K.sel_πTo _ _ _ _ 0 rfl)).trans ?_)
        exact (S.insertLast_πTo_zero a b).trans
          ((K.πTo_rfl _ _).symm.trans (Category.id_comp _).symm)
      · refine (Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (K.sel_πTo _ _ _ _ (Fin.succ 0) rfl)).trans ?_)
        exact (S.insertLast_πTo_one a b).trans
          ((K.πTo_rfl _ _).symm.trans (Category.id_comp _).symm)
    · exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (K.pairTo_π_zero _ _ _ _ _)).trans (S.toOne_π a b))).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (K.pairTo_π_one _ _ _ _ _)).trans ?_)
    refine ((congrArg (_ ≫ ·) (K.πTo_rfl _ _).symm).trans (S.insertLast_πTo_two a b)).trans ?_
    exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (K.pairTo_π_one _ _ _ _ _)).trans
      (S.comp_unitS _))).symm

/-! ### Moving both planes -/

variable {a b} in
/-- Two planes, each moved along the isotopy of a half-plane, then multiplied. -/
theorem rowEq_stripPair {w₀ : K.pt 1 (Fin.cons a Fin.elim0) ⟶ K.val a}
    {w₁ : K.pt 1 (Fin.cons b Fin.elim0) ⟶ K.val b} {A₀ A₁ : IncreasingMap}
    (h₀ : RowEq (K.π (Fin.cons a Fin.elim0) (0 : Fin 1)) w₀)
    (h₁ : RowEq (K.π (Fin.cons b Fin.elim0) (0 : Fin 1)) w₁)
    (b₀ : Hom.base w₀ = (unitIsotopy A₀ 1).toHom) (b₁ : Hom.base w₁ = (unitIsotopy A₁ 1).toHom)
    (e : K.pt 2 (pairObj a b) ⟶ K.pt 2 (pairObj a b))
    (e₀ : e ≫ K.π (pairObj a b) 0 = K.selOneOf a b 0 ≫ w₀)
    (e₁ : e ≫ K.π (pairObj a b) 1 = K.selOneOf a b 1 ≫ w₁) :
    RowEq (S.mulS (pairObj a b)) (e ≫ S.mulS (pairObj a b)) := by
  let q := familyPath (H := stripPair A₀ A₁) (isTame_stripPair A₀ A₁)
    (a := Hom.base (𝟙 (K.pt 2 (pairObj a b)))) (b := (stripPair A₀ A₁ 1).toHom)
    (by rw [stripPair_zero, PlanesEmbedding.toHom_refl]; rfl) rfl
  have key : ∀ (d : A) (j : Fin 2) (B : IncreasingMap) (w : K.pt 1 (Fin.cons d Fin.elim0) ⟶ K.val d)
      (hd : pairObj a b j = d) (hB : ![A₀, A₁] j = B),
      RowEq (K.π (Fin.cons d Fin.elim0) (0 : Fin 1)) w → Hom.base w = (unitIsotopy B 1).toHom →
      Elements.move (𝟙 (K.pt 2 (pairObj a b))) q ≫ K.πTo (pairObj a b) j hd =
        K.sel (fun _ : Fin 1 => j) (Function.injective_of_subsingleton _) (pairObj a b)
          (Fin.cons d Fin.elim0) (Fin.cases hd fun i => i.elim0) ≫ w := by
    rintro _ j _ w rfl rfl hw hb
    let γ := familyPath (H := fun t => unitIsotopy (![A₀, A₁] j) t) (isTame_unitIsotopy _)
      (a := Hom.base (K.π (Fin.cons (pairObj a b j) Fin.elim0) (0 : Fin 1)))
      (b := (unitIsotopy (![A₀, A₁] j) 1).toHom)
      (by rw [unitIsotopy_zero, PlanesEmbedding.toHom_refl]; exact planeProj_zero) rfl
    rw [← hw.move_unitIsotopy _ hb γ fun _ => rfl]
    refine (move_comp _ _ q).trans (Eq.trans ?_ (comp_move _ _ γ).symm)
    refine move_ext (((Category.id_comp _).trans (K.πTo_rfl _ _)).trans
      (selOneOf_π a b j).symm) _ _ fun t => ?_
    show (stripPair A₀ A₁ t).toHom ≫ Hom.base (K.πTo (pairObj a b) j rfl) =
      planeProj j ≫ (unitIsotopy (![A₀, A₁] j) t).toHom
    rw [K.πTo_base]
    exact stripPair_comp_planeProj A₀ A₁ t j
  have he : Elements.move (𝟙 _) q = e := K.hom_ext (Fin.cases
    ((congrArg (_ ≫ ·) (K.πTo_rfl _ _).symm).trans ((key a 0 A₀ w₀ rfl rfl h₀ b₀).trans e₀.symm))
    (Fin.cases
      ((congrArg (_ ≫ ·) (K.πTo_rfl _ _).symm).trans
        ((key b 1 A₁ w₁ rfl rfl h₁ b₁).trans e₁.symm))
      fun i => i.elim0))
  rw [← he]
  refine (congrArg (fun z => RowEq z (Elements.move (𝟙 _) q ≫ S.mulS (pairObj a b)))
    (Category.id_comp _)).mp ?_
  refine RowEq.of_move (pathPostcomp hC q mulMap.toHom rfl rfl)
    ⟨fun t => (stripPair A₀ A₁ t).comp mulMap, (isTame_stripPair A₀ A₁).comp (isTame_const _),
      fun t => (isAxial_stripPair A₀ A₁ t).comp isAxial_mulMap,
      fun t => (PlanesEmbedding.toHom_comp _ _).symm⟩
    (move_comp _ _ q).symm

variable {S} {α' : ∀ a b c : A, (a ⊗ b) ⊗ c ≅ a ⊗ (b ⊗ c)} {l' : ∀ a : A, 𝟙_ A ⊗ a ≅ a}
  {r' : ∀ a : A, a ⊗ 𝟙_ A ≅ a} {β' : ∀ a b : A, a ⊗ b ≅ b ⊗ a} {θ : ∀ a : A, a ≅ a}
  (h : S.HasCells α' l' r' β' θ)
include h

omit h in
theorem unitIsotopy_id_one : unitIsotopy .id 1 = PlanesEmbedding.refl 1 :=
  eq_of_complexMap (funext fun i => Subsingleton.elim (α := Fin 1) _ _) fun i z => by
    rw [unitIsotopy, complexMap_strips]
    simp [complexMap, PlanesEmbedding.refl, Complex.re_add_im]

omit h [MonoidalCategory A] in
theorem rowEq_π : RowEq (K.π (Fin.cons a Fin.elim0) (0 : Fin 1))
    (K.π (Fin.cons a Fin.elim0) (0 : Fin 1)) :=
  RowEq.refl _ (isAxial_refl 1) (planeProj_zero.trans (PlanesEmbedding.toHom_refl 1).symm)

omit h in
theorem unitLeftStart_one' : unitLeftStart 1 = unitIsotopy .exp 1 :=
  eq_of_complexMap (funext fun i => Subsingleton.elim (α := Fin 1) _ _) fun i z => by
    rw [Subsingleton.elim i 0, complexMap_unitLeftStart, pairFamily_one, unitIsotopy, mulMap,
      complexMap_strips, complexMap_strips]
    simp

omit h in
theorem unitRightStart_one' : unitRightStart 1 = unitIsotopy .negExp 1 :=
  eq_of_complexMap (funext fun i => Subsingleton.elim (α := Fin 1) _ _) fun i z => by
    rw [Subsingleton.elim i 0, complexMap_unitRightStart, pairFamily_one, unitIsotopy, mulMap,
      complexMap_strips, complexMap_strips]
    simp

omit h in
theorem base_unitLeft (φ : 𝟙_ A ⊗ a ⟶ a) :
    Hom.base ((S.unitLeftS (Fin.cons a Fin.elim0) ≫ S.mulS (pairObj (𝟙_ A) a)) ≫
      Elements.lift (K.one.map φ)) = (unitIsotopy .exp 1).toHom :=
  (Category.comp_id _).trans
    ((unitLeftS_mulS_base a).trans (congrArg PlanesEmbedding.toHom unitLeftStart_one'))

omit h in
theorem base_unitRight (φ : a ⊗ 𝟙_ A ⟶ a) :
    Hom.base ((S.unitRightS (Fin.cons a Fin.elim0) ≫ S.mulS (pairObj a (𝟙_ A))) ≫
      Elements.lift (K.one.map φ)) = (unitIsotopy .negExp 1).toHom :=
  (Category.comp_id _).trans
    ((unitRightS_mulS_base a).trans (congrArg PlanesEmbedding.toHom unitRightStart_one'))

theorem HasCells.rowEq_insertLeft : RowEq (S.mulS (pairObj a b))
    ((S.insertFirst a b ≫ S.leftS (Fin.cons (𝟙_ A) (pairObj a b)) ≫
      S.mulS (pairObj (𝟙_ A ⊗ a) b)) ≫
        Elements.lift (K.one.map (whiskerRightIso (l' a) b).hom)) := by
  let φ := pairHom (l' a).hom (𝟙 b)
  let e := S.insertFirst a b ≫ S.leftS (Fin.cons (𝟙_ A) (pairObj a b)) ≫
    Elements.lift ((K.mult 2).map φ)
  have he : e ≫ S.mulS (pairObj a b) = (S.insertFirst a b ≫
      S.leftS (Fin.cons (𝟙_ A) (pairObj a b)) ≫ S.mulS (pairObj (𝟙_ A ⊗ a) b)) ≫
        Elements.lift (K.one.map (whiskerRightIso (l' a) b).hom) := by
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine congrArg (S.insertFirst a b ≫ ·) ((Category.assoc _ _ _).trans
      (Eq.trans ?_ (Category.assoc _ _ _).symm))
    refine congrArg (S.leftS _ ≫ ·) ((K.lift_comp_ofNatIso S.mul φ).trans ?_)
    exact congrArg (fun f => S.mulS _ ≫ Elements.lift (K.one.map f)) (tensorHom_id (l' a).hom b)
  refine (congrArg (RowEq _) he).mp ?_
  refine S.rowEq_stripPair (A₀ := .exp) (A₁ := .id) (h.unit_left a) (rowEq_π b)
    (base_unitLeft a _) ?_ e ?_ ?_
  · rw [unitIsotopy_id_one, PlanesEmbedding.toHom_refl]
    exact planeProj_zero
  · simp only [e, Category.assoc]
    refine (congrArg (fun z => _ ≫ _ ≫ z) (K.lift_comp_π φ 0)).trans ?_
    refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (S.leftS_π_zero (𝟙_ A) a b)))).trans ?_
    exact comp_leg (S.insertFirst_sel_firstTwo a b) _ _
  · simp only [e, Category.assoc]
    refine (congrArg (fun z => _ ≫ _ ≫ z) (K.lift_comp_π φ 1)).trans ?_
    refine (congrArg (_ ≫ ·) (K.pairTo_π_one_assoc _ _ _ _ _ _)).trans ?_
    refine ((congrArg (_ ≫ ·) ?_).trans (S.insertFirst_πTo_succ a b 1 rfl)).trans
      ((K.πTo_rfl _ _).trans (selOneOf_π a b 1).symm)
    exact ((congrArg (_ ≫ ·) ((congrArg Elements.lift (K.one.map_id _)).trans (lift_id _))).trans
      (Category.comp_id _)).trans (K.πTo_rfl _ _).symm

theorem HasCells.rowEq_insertMiddleLeft : RowEq (S.mulS (pairObj a b))
    ((S.insertMiddle a b ≫ S.leftS (Fin.cons a (pairObj (𝟙_ A) b)) ≫
      S.mulS (pairObj (a ⊗ 𝟙_ A) b)) ≫
        Elements.lift (K.one.map (whiskerRightIso (r' a) b).hom)) := by
  let φ := pairHom (r' a).hom (𝟙 b)
  let e := S.insertMiddle a b ≫ S.leftS (Fin.cons a (pairObj (𝟙_ A) b)) ≫
    Elements.lift ((K.mult 2).map φ)
  have he : e ≫ S.mulS (pairObj a b) = (S.insertMiddle a b ≫
      S.leftS (Fin.cons a (pairObj (𝟙_ A) b)) ≫ S.mulS (pairObj (a ⊗ 𝟙_ A) b)) ≫
        Elements.lift (K.one.map (whiskerRightIso (r' a) b).hom) := by
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine congrArg (S.insertMiddle a b ≫ ·) ((Category.assoc _ _ _).trans
      (Eq.trans ?_ (Category.assoc _ _ _).symm))
    refine congrArg (S.leftS _ ≫ ·) ((K.lift_comp_ofNatIso S.mul φ).trans ?_)
    exact congrArg (fun f => S.mulS _ ≫ Elements.lift (K.one.map f)) (tensorHom_id (r' a).hom b)
  refine (congrArg (RowEq _) he).mp ?_
  refine S.rowEq_stripPair (A₀ := .negExp) (A₁ := .id) (h.unit_right a) (rowEq_π b)
    (base_unitRight a _) ?_ e ?_ ?_
  · rw [unitIsotopy_id_one, PlanesEmbedding.toHom_refl]
    exact planeProj_zero
  · simp only [e, Category.assoc]
    refine (congrArg (fun z => _ ≫ _ ≫ z) (K.lift_comp_π φ 0)).trans ?_
    refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (S.leftS_π_zero a (𝟙_ A) b)))).trans ?_
    exact comp_leg (S.insertMiddle_sel_firstTwo a b) _ _
  · simp only [e, Category.assoc]
    refine (congrArg (fun z => _ ≫ _ ≫ z) (K.lift_comp_π φ 1)).trans ?_
    refine (congrArg (_ ≫ ·) (K.pairTo_π_one_assoc _ _ _ _ _ _)).trans ?_
    refine ((congrArg (_ ≫ ·) ?_).trans (S.insertMiddle_πTo_two a b)).trans
      (selOneOf_π a b 1).symm
    exact ((congrArg (_ ≫ ·) ((congrArg Elements.lift (K.one.map_id _)).trans (lift_id _))).trans
      (Category.comp_id _)).trans (K.πTo_rfl _ _).symm

theorem HasCells.rowEq_insertMiddleRight : RowEq (S.mulS (pairObj a b))
    ((S.insertMiddle a b ≫ S.rightS (Fin.cons a (pairObj (𝟙_ A) b)) ≫
      S.mulS (pairObj a (𝟙_ A ⊗ b))) ≫
        Elements.lift (K.one.map (whiskerLeftIso a (l' b)).hom)) := by
  let φ := pairHom (𝟙 a) (l' b).hom
  let e := S.insertMiddle a b ≫ S.rightS (Fin.cons a (pairObj (𝟙_ A) b)) ≫
    Elements.lift ((K.mult 2).map φ)
  have he : e ≫ S.mulS (pairObj a b) = (S.insertMiddle a b ≫
      S.rightS (Fin.cons a (pairObj (𝟙_ A) b)) ≫ S.mulS (pairObj a (𝟙_ A ⊗ b))) ≫
        Elements.lift (K.one.map (whiskerLeftIso a (l' b)).hom) := by
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine congrArg (S.insertMiddle a b ≫ ·) ((Category.assoc _ _ _).trans
      (Eq.trans ?_ (Category.assoc _ _ _).symm))
    refine congrArg (S.rightS _ ≫ ·) ((K.lift_comp_ofNatIso S.mul φ).trans ?_)
    exact congrArg (fun f => S.mulS _ ≫ Elements.lift (K.one.map f)) (id_tensorHom a (l' b).hom)
  refine (congrArg (RowEq _) he).mp ?_
  refine S.rowEq_stripPair (A₀ := .id) (A₁ := .exp) (rowEq_π a) (h.unit_left b) ?_
    (base_unitLeft b _) e ?_ ?_
  · rw [unitIsotopy_id_one, PlanesEmbedding.toHom_refl]
    exact planeProj_zero
  · simp only [e, Category.assoc]
    refine (congrArg (fun z => _ ≫ _ ≫ z) (K.lift_comp_π φ 0)).trans ?_
    refine (congrArg (_ ≫ ·) (K.pairTo_π_zero_assoc _ _ _ _ _ _)).trans ?_
    refine ((congrArg (_ ≫ ·) ?_).trans (S.insertMiddle_πTo_zero a b)).trans
      (selOneOf_π a b 0).symm
    exact ((congrArg (_ ≫ ·) ((congrArg Elements.lift (K.one.map_id _)).trans (lift_id _))).trans
      (Category.comp_id _)).trans (K.πTo_rfl _ _).symm
  · simp only [e, Category.assoc]
    refine (congrArg (fun z => _ ≫ _ ≫ z) (K.lift_comp_π φ 1)).trans ?_
    refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (S.rightS_π_one a (𝟙_ A) b)))).trans ?_
    exact comp_leg (S.insertMiddle_sel_succ a b) _ _

theorem HasCells.rowEq_insertRight : RowEq (S.mulS (pairObj a b))
    ((S.insertLast a b ≫ S.rightS (Fin.cons a (pairObj b (𝟙_ A))) ≫
      S.mulS (pairObj a (b ⊗ 𝟙_ A))) ≫
        Elements.lift (K.one.map (whiskerLeftIso a (r' b)).hom)) := by
  let φ := pairHom (𝟙 a) (r' b).hom
  let e := S.insertLast a b ≫ S.rightS (Fin.cons a (pairObj b (𝟙_ A))) ≫
    Elements.lift ((K.mult 2).map φ)
  have he : e ≫ S.mulS (pairObj a b) = (S.insertLast a b ≫
      S.rightS (Fin.cons a (pairObj b (𝟙_ A))) ≫ S.mulS (pairObj a (b ⊗ 𝟙_ A))) ≫
        Elements.lift (K.one.map (whiskerLeftIso a (r' b)).hom) := by
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine congrArg (S.insertLast a b ≫ ·) ((Category.assoc _ _ _).trans
      (Eq.trans ?_ (Category.assoc _ _ _).symm))
    refine congrArg (S.rightS _ ≫ ·) ((K.lift_comp_ofNatIso S.mul φ).trans ?_)
    exact congrArg (fun f => S.mulS _ ≫ Elements.lift (K.one.map f)) (id_tensorHom a (r' b).hom)
  refine (congrArg (RowEq _) he).mp ?_
  refine S.rowEq_stripPair (A₀ := .id) (A₁ := .negExp) (rowEq_π a) (h.unit_right b) ?_
    (base_unitRight b _) e ?_ ?_
  · rw [unitIsotopy_id_one, PlanesEmbedding.toHom_refl]
    exact planeProj_zero
  · simp only [e, Category.assoc]
    refine (congrArg (fun z => _ ≫ _ ≫ z) (K.lift_comp_π φ 0)).trans ?_
    refine (congrArg (_ ≫ ·) (K.pairTo_π_zero_assoc _ _ _ _ _ _)).trans ?_
    refine ((congrArg (_ ≫ ·) ?_).trans (S.insertLast_πTo_zero a b)).trans
      (selOneOf_π a b 0).symm
    exact ((congrArg (_ ≫ ·) ((congrArg Elements.lift (K.one.map_id _)).trans (lift_id _))).trans
      (Category.comp_id _)).trans (K.πTo_rfl _ _).symm
  · simp only [e, Category.assoc]
    refine (congrArg (fun z => _ ≫ _ ≫ z) (K.lift_comp_π φ 1)).trans ?_
    refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (S.rightS_π_one a b (𝟙_ A))))).trans ?_
    exact comp_leg (S.insertLast_sel_succ a b) _ _

/-! ### Triangles -/

variable [K.one.Full] [K.one.Faithful]

omit h [MonoidalCategory A] [K.one.Full] [K.one.Faithful] in
theorem comp_lift_lift {z : Fin k → A} {X : F.Elements} {d d' d'' : A} (e : K.pt k z ⟶ X)
    (f : X ⟶ K.val d) (φ : d ⟶ d') (ψ : d' ⟶ d'') :
    (e ≫ f ≫ Elements.lift (K.one.map φ)) ≫ Elements.lift (K.one.map ψ) =
      (e ≫ f) ≫ Elements.lift (K.one.map (φ ≫ ψ)) := by
  simp only [Category.assoc, lift_comp_lift, K.one.map_comp]

omit h [MonoidalCategory A] [K.one.Full] [K.one.Faithful] in
theorem rowEq_precomp_lift {z : Fin k → A} {x : Fin l → A} {d d' : A} (e : K.pt k z ⟶ K.pt l x)
    {E : PlanesEmbedding k l} (he : Hom.base e = E.toHom) (hE : IsAxial E)
    {f : K.pt l x ⟶ K.val d'} {g : K.pt l x ⟶ K.val d} {φ : d ⟶ d'}
    (hfg : RowEq f (g ≫ Elements.lift (K.one.map φ))) :
    RowEq (e ≫ f) ((e ≫ g) ≫ Elements.lift (K.one.map φ)) :=
  (congrArg (RowEq _) (Category.assoc _ _ _)).mpr (hfg.precomp e he hE)

omit h [MonoidalCategory A] [K.one.Full] [K.one.Faithful] in
theorem rowEq_trans_lift {x : Fin l → A} {d d' d'' : A} {m : K.pt l x ⟶ K.val d''}
    {f : K.pt l x ⟶ K.val d'} {g : K.pt l x ⟶ K.val d} {φ : d' ⟶ d''} {ψ : d ⟶ d'}
    (h₁ : RowEq m (f ≫ Elements.lift (K.one.map φ)))
    (h₂ : RowEq f (g ≫ Elements.lift (K.one.map ψ))) :
    RowEq m (g ≫ Elements.lift (K.one.map (ψ ≫ φ))) := by
  refine h₁.trans ((congrArg (RowEq _) ?_).mp (h₂.comp_lift φ))
  rw [Category.assoc, lift_comp_lift, ← K.one.map_comp]

omit h [K.one.Full] [K.one.Faithful] in
theorem rowEq_toOne {d : A} {g : K.pt 1 (Fin.cons (a ⊗ b) Fin.elim0) ⟶ K.val d}
    {φ : d ⟶ a ⊗ b} (hg : RowEq (K.π (Fin.cons (a ⊗ b) Fin.elim0) (0 : Fin 1))
      (g ≫ Elements.lift (K.one.map φ))) :
    RowEq (S.mulS (pairObj a b)) ((S.toOne a b ≫ g) ≫ Elements.lift (K.one.map φ)) :=
  (congrArg (RowEq · _) (S.toOne_π a b)).mp
    (rowEq_precomp_lift (S.toOne a b) (E := mulMap) rfl isAxial_mulMap hg)

/-- The triangle with the unit first. -/
theorem HasCells.triangle_first :
    α' (𝟙_ A) a b ≪≫ l' (a ⊗ b) = whiskerRightIso (l' a) b := by
  refine RowEq.iso_eq (f := S.mulS (pairObj a b)) ?_ (h.rowEq_insertLeft a b)
  refine rowEq_trans_lift ?_ (rowEq_precomp_lift (S.insertFirst a b) (S.insertFirst_base a b)
    isAxial_drop_two (h.assoc (𝟙_ A) a b))
  refine (congrArg (fun w => RowEq _ (w ≫ _)) ?_).mp (rowEq_toOne a b (h.unit_left (a ⊗ b)))
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (S.insertFirst_rightS a b).symm).trans (Category.assoc _ _ _))

/-- The triangle with the unit last. -/
theorem HasCells.triangle_last :
    α' a b (𝟙_ A) ≪≫ whiskerLeftIso a (r' b) = r' (a ⊗ b) := by
  refine RowEq.iso_eq (f := S.mulS (pairObj a b))
    (g := S.insertLast a b ≫ S.leftS (Fin.cons a (pairObj b (𝟙_ A))) ≫
      S.mulS (pairObj (a ⊗ b) (𝟙_ A))) ?_ ?_
  · exact rowEq_trans_lift (h.rowEq_insertRight a b) (rowEq_precomp_lift (S.insertLast a b)
      (S.insertLast_base a b) isAxial_dropLast (h.assoc a b (𝟙_ A)))
  · refine (congrArg (fun w => RowEq _ (w ≫ _)) ?_).mp (rowEq_toOne a b (h.unit_right (a ⊗ b)))
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (S.insertLast_leftS a b).symm).trans (Category.assoc _ _ _))

/-- The triangle with the unit in the middle. -/
theorem HasCells.triangle_middle :
    α' a (𝟙_ A) b ≪≫ whiskerLeftIso a (l' b) = whiskerRightIso (r' a) b := by
  refine RowEq.iso_eq (f := S.mulS (pairObj a b))
    (g := S.insertMiddle a b ≫ S.leftS (Fin.cons a (pairObj (𝟙_ A) b)) ≫
      S.mulS (pairObj (a ⊗ 𝟙_ A) b)) ?_ (h.rowEq_insertMiddleLeft a b)
  exact rowEq_trans_lift (h.rowEq_insertMiddleRight a b) (rowEq_precomp_lift (S.insertMiddle a b)
    (S.insertMiddle_base a b) isAxial_dropMiddle (h.assoc a (𝟙_ A) b))

/-! ### The braiding at the unit -/

omit h [K.one.Full] [K.one.Faithful] in
theorem unitLeftS_swapS :
    S.unitLeftS (Fin.cons a Fin.elim0) ≫ swapS K (𝟙_ A) a =
      S.unitRightS (Fin.cons a Fin.elim0) := by
  refine K.hom_ext (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (K.sel_π _ _ _ _ _)).trans ?_)
    refine ((congrArg (_ ≫ ·) (K.πTo_rfl _ _)).trans (S.unitLeftS_π_one a)).trans ?_
    exact (S.unitRightS_π_zero a).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (K.sel_π _ _ _ _ _)).trans ?_)
    refine ((congrArg (_ ≫ ·) (K.πTo_rfl _ _)).trans (S.unitLeftS_π_zero a)).trans ?_
    exact (S.unitRightS_π_one a).symm

omit h [K.one.Full] [K.one.Faithful] in
theorem unitRightS_swapS :
    S.unitRightS (Fin.cons a Fin.elim0) ≫ swapS K a (𝟙_ A) =
      S.unitLeftS (Fin.cons a Fin.elim0) := by
  refine K.hom_ext (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (K.sel_π _ _ _ _ _)).trans ?_)
    refine ((congrArg (_ ≫ ·) (K.πTo_rfl _ _)).trans (S.unitRightS_π_one a)).trans ?_
    exact (S.unitLeftS_π_zero a).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (K.sel_π _ _ _ _ _)).trans ?_)
    refine ((congrArg (_ ≫ ·) (K.πTo_rfl _ _)).trans (S.unitRightS_π_zero a)).trans ?_
    exact (S.unitLeftS_π_one a).symm

omit h [MonoidalCategory A] [K.one.Full] [K.one.Faithful] in
/-- A plane moved into a half-plane, turned, is the plane moved into the opposite half-plane. -/
theorem move_turned {A₀ A₁ : IncreasingMap} (hA : ∀ x, A₁ x = -A₀ (-x))
    {M₀ M₁ : K.pt 1 (Fin.cons a Fin.elim0) ⟶ K.val a}
    (h₀ : RowEq (K.π (Fin.cons a Fin.elim0) (0 : Fin 1)) M₀)
    (b₀ : Hom.base M₀ = (unitIsotopy A₀ 1).toHom)
    (h₁ : RowEq (K.π (Fin.cons a Fin.elim0) (0 : Fin 1)) M₁)
    (b₁ : Hom.base M₁ = (unitIsotopy A₁ 1).toHom) {g : planes.{w} 1 ⟶ planes.{w} 1}
    (γ : Path (Hom.base M₁) g) (hγ : ∀ t, γ t = (turnedIsotopy A₀ (σ t, 1)).toHom) :
    Elements.move M₁ γ = M₀ := by
  obtain rfl : g = (unitIsotopy A₀ 1).toHom := by
    rw [← γ.target, hγ, unitInterval.symm_one, turnedIsotopy_zero]
  let p (B : IncreasingMap) := familyPath (H := fun t => unitIsotopy B t) (isTame_unitIsotopy B)
    (a := Hom.base (K.π (Fin.cons a Fin.elim0) (0 : Fin 1))) (b := (unitIsotopy B 1).toHom)
    (by rw [unitIsotopy_zero, PlanesEmbedding.toHom_refl]; exact planeProj_zero) rfl
  let γ' : Path (unitIsotopy A₁ 1).toHom (unitIsotopy A₀ 1).toHom := γ.cast b₁.symm rfl
  rw [← h₀.move_unitIsotopy A₀ b₀ (p A₀) fun _ => rfl]
  refine (move_ext (h₁.move_unitIsotopy A₁ b₁ (p A₁) fun _ => rfl).symm _ γ' fun _ => rfl).trans ?_
  refine (move_trans _ _ _).trans (move_congr_class _ ?_)
  have e := pathClass_unitTurn hA (p A₀) γ'.symm (p A₁) (fun _ => rfl)
    (fun t => (hγ (σ t)).trans (by rw [unitInterval.symm_symm])) fun _ => rfl
  rw [pathClass_trans, ← e, Category.assoc, ← pathClass_trans,
    pathClass_eq ⟨(Path.Homotopy.reflSymmTrans γ').symm⟩, pathClass_refl, Category.comp_id]

/-- The braiding with the unit first. -/
theorem HasCells.braiding_unit_left : β' (𝟙_ A) a ≪≫ r' a = l' a := by
  refine RowEq.iso_eq (f := K.π (Fin.cons a Fin.elim0) (0 : Fin 1))
    (g := S.unitLeftS (Fin.cons a Fin.elim0) ≫ S.mulS (pairObj (𝟙_ A) a)) ?_ (h.unit_left a)
  let δ := familyPath (H := fun t => braidIsotopy (σ t))
    (isTame_braidIsotopy.comp_right unitInterval.continuous_symm)
    (a := Hom.base (swapS K (𝟙_ A) a ≫ S.mulS (pairObj a (𝟙_ A)))) (b := mulMap.toHom)
    (by rw [unitInterval.symm_zero, braidIsotopy_one']; exact swapS_mulS_base (𝟙_ A) a)
    (by rw [unitInterval.symm_one, braidIsotopy_zero'])
  let V := S.unitRightS (Fin.cons a Fin.elim0) ≫ S.mulS (pairObj a (𝟙_ A))
  have hV : S.unitLeftS (Fin.cons a Fin.elim0) ≫ swapS K (𝟙_ A) a ≫
      S.mulS (pairObj a (𝟙_ A)) = V :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (S.unitLeftS_swapS a))
  have hmove : Elements.move (V ≫ Elements.lift (K.one.map (r' a).hom))
      (pathPostcomp hC ((pathPrecomp hC (Hom.base (S.unitLeftS (Fin.cons a Fin.elim0))) δ rfl
        rfl).cast (congrArg Hom.base hV).symm rfl) (𝟙 _) rfl rfl) =
      (S.unitLeftS (Fin.cons a Fin.elim0) ≫ S.mulS (pairObj (𝟙_ A) a)) ≫
        Elements.lift (K.one.map (β' (𝟙_ A) a ≪≫ r' a).hom) := by
    refine (move_comp V _ _).symm.trans ((congrArg (· ≫ _)
      ((move_ext hV.symm _ _ fun _ => rfl).trans
      ((comp_move _ _ δ).symm.trans
        (congrArg (_ ≫ ·) (h.braiding (𝟙_ A) a _ δ fun _ => rfl))))).trans ?_)
    exact comp_lift_lift _ _ _ _
  refine (congrArg (RowEq _) hmove).mp ?_
  refine (congrArg (RowEq _) (move_turned a (fun x => negExp_eq_neg_exp x)
    (h.unit_left a) (base_unitLeft a _)
    (h.unit_right a) (base_unitRight a _) _ fun t => ?_)).mpr (h.unit_left a)
  show ((Hom.base (S.unitLeftS (Fin.cons a Fin.elim0))) ≫ (braidIsotopy (σ t)).toHom) ≫ 𝟙 _ = _
  rw [Category.comp_id, ← unitLeftMap_comp_braidIsotopy]
  exact (PlanesEmbedding.toHom_comp _ _).symm

/-- The braiding with the unit last. -/
theorem HasCells.braiding_unit_right : β' a (𝟙_ A) ≪≫ l' a = r' a := by
  refine RowEq.iso_eq (f := K.π (Fin.cons a Fin.elim0) (0 : Fin 1))
    (g := S.unitRightS (Fin.cons a Fin.elim0) ≫ S.mulS (pairObj a (𝟙_ A))) ?_ (h.unit_right a)
  let δ := familyPath (H := fun t => braidIsotopy (σ t))
    (isTame_braidIsotopy.comp_right unitInterval.continuous_symm)
    (a := Hom.base (swapS K a (𝟙_ A) ≫ S.mulS (pairObj (𝟙_ A) a))) (b := mulMap.toHom)
    (by rw [unitInterval.symm_zero, braidIsotopy_one']; exact swapS_mulS_base a (𝟙_ A))
    (by rw [unitInterval.symm_one, braidIsotopy_zero'])
  let V := S.unitLeftS (Fin.cons a Fin.elim0) ≫ S.mulS (pairObj (𝟙_ A) a)
  have hV : S.unitRightS (Fin.cons a Fin.elim0) ≫ swapS K a (𝟙_ A) ≫
      S.mulS (pairObj (𝟙_ A) a) = V :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (S.unitRightS_swapS a))
  have hmove : Elements.move (V ≫ Elements.lift (K.one.map (l' a).hom))
      (pathPostcomp hC ((pathPrecomp hC (Hom.base (S.unitRightS (Fin.cons a Fin.elim0))) δ rfl
        rfl).cast (congrArg Hom.base hV).symm rfl) (𝟙 _) rfl rfl) =
      (S.unitRightS (Fin.cons a Fin.elim0) ≫ S.mulS (pairObj a (𝟙_ A))) ≫
        Elements.lift (K.one.map (β' a (𝟙_ A) ≪≫ l' a).hom) := by
    refine (move_comp V _ _).symm.trans ((congrArg (· ≫ _)
      ((move_ext hV.symm _ _ fun _ => rfl).trans
      ((comp_move _ _ δ).symm.trans
        (congrArg (_ ≫ ·) (h.braiding a (𝟙_ A) _ δ fun _ => rfl))))).trans ?_)
    exact comp_lift_lift _ _ _ _
  refine (congrArg (RowEq _) hmove).mp ?_
  refine (congrArg (RowEq _) (move_turned a (fun x => exp_eq_neg_negExp x)
    (h.unit_right a) (base_unitRight a _)
    (h.unit_left a) (base_unitLeft a _) _ fun t => ?_)).mpr (h.unit_right a)
  show ((Hom.base (S.unitRightS (Fin.cons a Fin.elim0))) ≫ (braidIsotopy (σ t)).toHom) ≫ 𝟙 _ = _
  rw [Category.comp_id, ← unitRightMap_comp_braidIsotopy]
  exact (PlanesEmbedding.toHom_comp _ _).symm

end StripMultiplication

end FactorizationHomology.Bridge

end
