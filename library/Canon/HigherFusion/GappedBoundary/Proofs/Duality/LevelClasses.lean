/-
Families of arrows over a level as morphisms of a homotopy category.
-/
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.PowerReduction
import Canon.FusionFieldTheory.Proofs.Powers.HomSpace
import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.HigherCat.HoCat.Witnesses.IsoEquivalent
import Canon.Lemmas.HigherCat.HoCat
import Canon.Lemmas.HigherCat.HoPullbackLift
import Canon.Lemmas.HigherCat.PathArrow

/-!
# Classes of families of arrows over a level

For a multi-index `M` and a simplicial set `L` the families over `L` of the cells of shape `M`
form a `1`-fold space, whose objects include the constant families at the objects.  Its arrows
between two of these are the families of arrows over `M`, so classes of such families are
morphisms of its homotopy category, naturally in the space and compatibly with composition.

* `HigherFusion.LevelClasses.levelFamilies`, `levelObj`: the space and its constant objects.
* `HigherFusion.LevelClasses.homFamilies`, `compFamilies`: arrows and witnesses.
* `HigherFusion.LevelClasses.homClass`, `bijective_homClass`: classes as morphisms.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  HigherCat HigherCat.NUpleSimplicialSpace
open FusionFieldTheory (powerPoint)

noncomputable section

namespace HigherFusion.LevelClasses

section Pair

variable {L : SSet.{0}}

/-- Families of pairs as pairs of families. -/
abbrev pairFamilies (A B : SSet.{0}) : (ihom L).obj (A ⊗ B) ⟶ (ihom L).obj A ⊗ (ihom L).obj B :=
  lift ((ihom L).map (fst A B)) ((ihom L).map (snd A B))

/-- Families of triples as triples of families. -/
abbrev tripleFamilies (A : SSet.{0}) :
    (ihom L).obj (A ⊗ (A ⊗ A)) ⟶ (ihom L).obj A ⊗ ((ihom L).obj A ⊗ (ihom L).obj A) :=
  pairFamilies A (A ⊗ A) ≫ (_ ◁ pairFamilies A A)

/-- A family of pairs has the families of its components. -/
theorem map_lift_pairFamilies {X A B : SSet.{0}} (u : X ⟶ A) (v : X ⟶ B) :
    (ihom L).map (lift u v) ≫ pairFamilies A B = lift ((ihom L).map u) ((ihom L).map v) := by
  rw [comp_lift, ← Functor.map_comp, ← Functor.map_comp, lift_fst, lift_snd]

/-- A family of triples has the families of its components. -/
theorem map_lift_tripleFamilies {X A : SSet.{0}} (u v w : X ⟶ A) :
    (ihom L).map (lift u (lift v w)) ≫ tripleFamilies A =
      lift ((ihom L).map u) (lift ((ihom L).map v) ((ihom L).map w)) := by
  rw [tripleFamilies, ← Category.assoc, map_lift_pairFamilies, lift_whiskerLeft,
    map_lift_pairFamilies]

/-- Families of pairs are natural. -/
theorem map_tensorHom_pairFamilies {A B A' B' : SSet.{0}} (f : A ⟶ A') (g : B ⟶ B') :
    (ihom L).map (f ⊗ₘ g) ≫ pairFamilies A' B' =
      pairFamilies A B ≫ ((ihom L).map f ⊗ₘ (ihom L).map g) := by
  rw [lift_map, comp_lift, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
    ← Functor.map_comp, tensorHom_fst, tensorHom_snd]

instance isIso_pairFamilies (A B : SSet.{0}) : IsIso (pairFamilies (L := L) A B) :=
  inferInstanceAs (IsIso (prodComparison (ihom L) A B))

/-- The constant family at the value of a map. -/
theorem constantFamily_app {A B : SSet.{0}} (f : A ⟶ B) (a : A _⦋0⦌) :
    ((ihom L).map f).app (op ⦋0⦌) ((Canon.constantFamilyMaps L A).app (op ⦋0⦌) a) =
      (Canon.constantFamilyMaps L B).app (op ⦋0⦌) (f.app (op ⦋0⦌) a) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app
    (CobordismLow.DimensionOne.constantFamilyMaps_naturality (K := L) f) (op ⦋0⦌)) a).symm

/-- The families of a constant map. -/
theorem map_const_eq {A : SSet.{0}} (a : A _⦋0⦌) :
    (ihom L).map (SSet.const a : Δ[0] ⟶ A) = SSet.stdSimplex.isTerminalObj₀.from _ ≫
      SSet.const ((Canon.constantFamilyMaps L A).app (op ⦋0⦌) a) := by
  rw [← SSet.const_comp, CobordismLow.DimensionOne.constantFamilyMaps_naturality, ← Category.assoc]
  exact ((congrArg (· ≫ _) (FusionFieldTheory.ihom_obj₀_hom_ext L _ (𝟙 _))).trans
    (Category.id_comp _)).symm

/-- The map to the point on families of points is invertible. -/
theorem isIso_terminalFrom :
    IsIso (SSet.stdSimplex.isTerminalObj₀.from ((ihom L).obj (Δ[0] : SSet.{0}))) :=
  ⟨Canon.constantFamilyMaps L Δ[0], FusionFieldTheory.ihom_obj₀_hom_ext L _ _,
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩

/-- Carried families around a square of maps of homotopy fibre products. -/
theorem powerPoint_square {X Y Z X₂ Y₂ Z₂ X' Y' Z' X₂' Y₂' Z₂' : SSet.{0}} {f : X ⟶ Z}
    {g : Y ⟶ Z} {f₂ : X₂ ⟶ Z₂} {g₂ : Y₂ ⟶ Z₂} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'} {f₂' : X₂' ⟶ Z₂'}
    {g₂' : Y₂' ⟶ Z₂'} {a : (ihom L).obj X ⟶ X'} {b : (ihom L).obj Y ⟶ Y'}
    {c : (ihom L).obj Z ⟶ Z'} {h₁ : (ihom L).map f ≫ c = a ≫ f'}
    {h₂ : (ihom L).map g ≫ c = b ≫ g'} {a₂ : (ihom L).obj X₂ ⟶ X₂'}
    {b₂ : (ihom L).obj Y₂ ⟶ Y₂'} {c₂ : (ihom L).obj Z₂ ⟶ Z₂'}
    {h₁' : (ihom L).map f₂ ≫ c₂ = a₂ ≫ f₂'} {h₂' : (ihom L).map g₂ ≫ c₂ = b₂ ≫ g₂'}
    {p : X ⟶ X₂} {q : Y ⟶ Y₂} {r : Z ⟶ Z₂} {k₁ : f ≫ r = p ≫ f₂} {k₂ : g ≫ r = q ≫ g₂}
    {p' : X' ⟶ X₂'} {q' : Y' ⟶ Y₂'} {r' : Z' ⟶ Z₂'} {k₁' : f' ≫ r' = p' ≫ f₂'}
    {k₂' : g' ≫ r' = q' ≫ g₂'} (e₁ : (ihom L).map p ≫ a₂ = a ≫ p')
    (e₂ : (ihom L).map q ≫ b₂ = b ≫ q') (e₃ : (ihom L).map r ≫ c₂ = c ≫ r') :
    (ihom L).map (hoPullback.map p q r k₁ k₂) ≫ powerPoint a₂ b₂ c₂ h₁' h₂' =
      powerPoint a b c h₁ h₂ ≫ hoPullback.map p' q' r' k₁' k₂' := by
  refine (FusionFieldTheory.map_powerPoint _ _ _ _ _ _ _ _ _ _).trans
    (Eq.trans ?_ (FusionFieldTheory.powerPoint_map _ _ _ _ _ _ _ _ _ _).symm)
  congr 1

variable {X A : SSet.{0}} (u v w : X ⟶ A) (a b d : A _⦋0⦌)
  (u' v' w' : (ihom L).obj X ⟶ (ihom L).obj A)

/-- Families in a fibre over two points as points over the constant families. -/
def pairPoint (g' : Δ[0] ⟶ (ihom L).obj A ⊗ (ihom L).obj A) (hu : (ihom L).map u = u')
    (hv : (ihom L).map v = v')
    (hg : lift (SSet.const ((Canon.constantFamilyMaps L A).app (op ⦋0⦌) a))
      (SSet.const ((Canon.constantFamilyMaps L A).app (op ⦋0⦌) b)) = g') :
    (ihom L).obj (hoPullback (lift u v) (lift (SSet.const a : Δ[0] ⟶ A) (SSet.const b))) ⟶
      hoPullback (lift u' v') g' :=
  powerPoint (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) (pairFamilies _ _)
    (by rw [map_lift_pairFamilies, hu, hv, Category.id_comp])
    (by rw [map_lift_pairFamilies, map_const_eq, map_const_eq, ← comp_lift, hg])

/-- Families in a fibre over three points as points over the constant families. -/
def triplePoint (g' : Δ[0] ⟶ (ihom L).obj A ⊗ ((ihom L).obj A ⊗ (ihom L).obj A))
    (hu : (ihom L).map u = u') (hv : (ihom L).map v = v') (hw : (ihom L).map w = w')
    (hg : lift (SSet.const ((Canon.constantFamilyMaps L A).app (op ⦋0⦌) a))
      (lift (SSet.const ((Canon.constantFamilyMaps L A).app (op ⦋0⦌) b))
        (SSet.const ((Canon.constantFamilyMaps L A).app (op ⦋0⦌) d))) = g') :
    (ihom L).obj (hoPullback (lift u (lift v w))
        (lift (SSet.const a : Δ[0] ⟶ A) (lift (SSet.const b) (SSet.const d)))) ⟶
      hoPullback (lift u' (lift v' w')) g' :=
  powerPoint (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) (tripleFamilies _)
    (by rw [map_lift_tripleFamilies, hu, hv, hw, Category.id_comp])
    (by rw [map_lift_tripleFamilies, map_const_eq, map_const_eq, map_const_eq, ← comp_lift,
      ← comp_lift, hg])

/-- Families in a fibre over two points are the points over the constant families. -/
theorem isIso_pairPoint {g' hu hv hg} : IsIso (pairPoint (L := L) u v a b u' v' g' hu hv hg) :=
  have := isIso_terminalFrom (L := L)
  FusionFieldTheory.isIso_powerPoint _ _ _ _ _

/-- The family of a map into a fibre over two points at the constant family. -/
theorem lift_map_constantFamily_pairPoint {S : SSet.{0}} {g' hu hv hg} {p : S ⟶ X} {q : S ⟶ Δ[0]}
    (hp : p ≫ lift u v = q ≫ lift (SSet.const a) (SSet.const b))
    (hp' : (p ≫ Canon.constantFamilyMaps L X) ≫ lift u' v' = q ≫ g') :
    (hoPullback.lift hp ≫ Canon.constantFamilyMaps L _) ≫
        pairPoint (L := L) u v a b u' v' g' hu hv hg = hoPullback.lift hp' := by
  rw [Category.assoc, pairPoint, FusionFieldTheory.constantFamilyMaps_powerPoint,
    hoPullback.lift_map]
  exact hoPullback.lift_congr _ (by rw [Category.comp_id])
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- Families in fibres over two points are natural. -/
theorem map_pairPoint {X₂ A₂ : SSet.{0}} {u₂ v₂ : X₂ ⟶ A₂} {a₂ b₂ : A₂ _⦋0⦌}
    {u₂' v₂' : (ihom L).obj X₂ ⟶ (ihom L).obj A₂} {g' hu hv hg g₂' hu₂ hv₂ hg₂} {p : X ⟶ X₂}
    {r : A ⟶ A₂} {k₁ : lift u v ≫ (r ⊗ₘ r) = p ≫ lift u₂ v₂}
    {k₂ : lift (SSet.const a) (SSet.const b) ≫ (r ⊗ₘ r) =
      𝟙 Δ[0] ≫ lift (SSet.const a₂) (SSet.const b₂)}
    {p' : (ihom L).obj X ⟶ (ihom L).obj X₂} {r' : (ihom L).obj A ⟶ (ihom L).obj A₂}
    {k₁' : lift u' v' ≫ (r' ⊗ₘ r') = p' ≫ lift u₂' v₂'}
    {k₂' : g' ≫ (r' ⊗ₘ r') = 𝟙 Δ[0] ≫ g₂'} (hp : (ihom L).map p = p')
    (hr : (ihom L).map r = r') :
    (ihom L).map (hoPullback.map p (𝟙 _) (r ⊗ₘ r) k₁ k₂) ≫
        pairPoint (L := L) u₂ v₂ a₂ b₂ u₂' v₂' g₂' hu₂ hv₂ hg₂ =
      pairPoint (L := L) u v a b u' v' g' hu hv hg ≫
        hoPullback.map p' (𝟙 _) (r' ⊗ₘ r') k₁' k₂' :=
  powerPoint_square (by rw [hp, Category.id_comp, Category.comp_id])
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (by rw [map_tensorHom_pairFamilies, hr])

/-- Families in fibres over three points and over two of them. -/
theorem map_triplePoint_pairPoint {X₂ : SSet.{0}} {u₂ v₂ : X₂ ⟶ A} {a₂ b₂ : A _⦋0⦌}
    {u₂' v₂' : (ihom L).obj X₂ ⟶ (ihom L).obj A} {g' hu hv hw hg g₂' hu₂ hv₂ hg₂} {p : X ⟶ X₂}
    {r : A ⊗ (A ⊗ A) ⟶ A ⊗ A}
    {k₁ : lift u (lift v w) ≫ r = p ≫ lift u₂ v₂}
    {k₂ : lift (SSet.const a) (lift (SSet.const b) (SSet.const d)) ≫ r =
      𝟙 Δ[0] ≫ lift (SSet.const a₂) (SSet.const b₂)}
    {p' : (ihom L).obj X ⟶ (ihom L).obj X₂}
    {r' : (ihom L).obj A ⊗ ((ihom L).obj A ⊗ (ihom L).obj A) ⟶ (ihom L).obj A ⊗ (ihom L).obj A}
    {k₁' : lift u' (lift v' w') ≫ r' = p' ≫ lift u₂' v₂'}
    {k₂' : g' ≫ r' = 𝟙 Δ[0] ≫ g₂'} (hp : (ihom L).map p = p')
    (hr : (ihom L).map r ≫ pairFamilies A A = tripleFamilies A ≫ r') :
    (ihom L).map (hoPullback.map p (𝟙 _) r k₁ k₂) ≫
        pairPoint (L := L) u₂ v₂ a₂ b₂ u₂' v₂' g₂' hu₂ hv₂ hg₂ =
      triplePoint (L := L) u v w a b d u' v' w' g' hu hv hw hg ≫
        hoPullback.map p' (𝟙 _) r' k₁' k₂' :=
  powerPoint_square (by rw [hp, Category.id_comp, Category.comp_id])
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) hr

omit u v w in
/-- The first two of a family of triples. -/
theorem pairFamilies_first (A : SSet.{0}) :
    (ihom L).map (lift (fst A (A ⊗ A)) (snd _ _ ≫ fst A A)) ≫ pairFamilies A A =
      tripleFamilies A ≫ lift (fst _ _) (snd _ _ ≫ fst _ _) := by
  rw [map_lift_pairFamilies, comp_lift, tripleFamilies, Category.assoc, whiskerLeft_fst,
    lift_fst, Category.assoc, whiskerLeft_snd_assoc, lift_fst, lift_snd_assoc, ← Functor.map_comp]

/-- The last two of a family of triples. -/
theorem pairFamilies_second (A : SSet.{0}) :
    (ihom L).map (snd A (A ⊗ A)) ≫ pairFamilies A A = tripleFamilies A ≫ snd _ _ := by
  rw [tripleFamilies, Category.assoc, whiskerLeft_snd, lift_snd_assoc]

/-- The outer two of a family of triples. -/
theorem pairFamilies_composite (A : SSet.{0}) :
    (ihom L).map (lift (fst A (A ⊗ A)) (snd _ _ ≫ snd A A)) ≫ pairFamilies A A =
      tripleFamilies A ≫ lift (fst _ _) (snd _ _ ≫ snd _ _) := by
  rw [map_lift_pairFamilies, comp_lift, tripleFamilies, Category.assoc, whiskerLeft_fst,
    lift_fst, Category.assoc, whiskerLeft_snd_assoc, lift_snd, lift_snd_assoc, ← Functor.map_comp]

end Pair

/-- Families in fibres over two points carry constant paths to constant paths. -/
theorem pairPoint_vertex {L X A : SSet.{0}} {u v : X ⟶ A} {a b : A _⦋0⦌}
    {u' v' : (ihom L).obj X ⟶ (ihom L).obj A} {g' hu hv hg} (x : X _⦋0⦌)
    (hp : (SSet.const x : Δ[0] ⟶ X) ≫ lift u v =
      𝟙 Δ[0] ≫ lift (SSet.const a) (SSet.const b))
    (hp' : (SSet.const ((Canon.constantFamilyMaps L X).app (op ⦋0⦌) x) :
        Δ[0] ⟶ (ihom L).obj X) ≫ lift u' v' = 𝟙 Δ[0] ≫ g') :
    (pairPoint (L := L) u v a b u' v' g' hu hv hg).app (op ⦋0⦌)
        ((Canon.constantFamilyMaps L _).app (op ⦋0⦌) (SSet.yonedaEquiv (hoPullback.lift hp))) =
      SSet.yonedaEquiv (hoPullback.lift hp') := by
  refine ((congrArg _ (SSet.yonedaEquiv_comp _ _).symm).trans
    (SSet.yonedaEquiv_comp _ _).symm).trans (congrArg SSet.yonedaEquiv ?_)
  have hp'' : ((SSet.const x : Δ[0] ⟶ X) ≫ Canon.constantFamilyMaps L X) ≫ lift u' v' =
      𝟙 Δ[0] ≫ g' := by rw [SSet.const_comp]; exact hp'
  rw [lift_map_constantFamily_pairPoint u v a b u' v' hp hp'']
  exact hoPullback.lift_congr _ (SSet.const_comp _ _) rfl

/-- The degenerate image of an object at a level. -/
abbrev degenAt {m : ℕ} (W : NUpleSimplicialSpace.{0} (m + 1)) (q : SimplexCategory)
    (N : Fin m → SimplexCategory) (z : W.Obj) :
    ((W.obj (op ((consFunctor m).obj (q, N))))) _⦋0⦌ :=
  (W.map (toZero ((consFunctor m).obj (q, N))).op).app (op ⦋0⦌) z

/-- The space of objects at a level. -/
abbrev objSet {m : ℕ} (W : NUpleSimplicialSpace.{0} (m + 1)) (N : Fin m → SimplexCategory) :
    SSet.{0} :=
  (W.curry.obj (op ⦋0⦌)).obj (op N)

/-- A map of spaces of arrows at one level. -/
theorem homSpaceMapOfEq_app {m : ℕ} {W W' : NUpleSimplicialSpace.{0} (m + 1)} (f : W ⟶ W')
    {z w : W.Obj} {z' w' : W'.Obj} (hz : objMap f z = z') (hw : objMap f w = w')
    (N : Fin m → SimplexCategory) :
    ∃ k₁ k₂, (homSpaceMapOfEq f hz hw).app (op N) =
      hoPullback.map
        (f := lift ((W.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op N))
          ((W.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op N)))
        (g := lift (SSet.const (degenAt W ⦋0⦌ N z) :
            Δ[0] ⟶ objSet W N)
          (SSet.const (degenAt W ⦋0⦌ N w)))
        (f' := lift ((W'.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op N))
          ((W'.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op N)))
        (g' := lift
          (SSet.const (degenAt W' ⦋0⦌ N z') :
            Δ[0] ⟶ objSet W' N)
          (SSet.const (degenAt W' ⦋0⦌ N w')))
        (((curryMap f).app (op ⦋1⦌)).app (op N)) (𝟙 _)
        (((curryMap f).app (op ⦋0⦌)).app (op N) ⊗ₘ ((curryMap f).app (op ⦋0⦌)).app (op N))
        k₁ k₂ :=
  have h₁ := fun φ => NatTrans.congr_app
    (curryMap_naturality f (a := op ⦋1⦌) (b := op ⦋0⦌) φ) (op N)
  have h₂ := fun x => NatTrans.congr_app (objPoint_comp_curryMap f x) (op N)
  ⟨(lift_map _ _ _ _).trans ((congrArg₂ lift (h₁ _) (h₁ _)).trans (comp_lift _ _ _).symm),
    (lift_map _ _ _ _).trans ((congrArg₂ lift ((h₂ z).trans (by rw [hz]; rfl))
      ((h₂ w).trans (by rw [hw]; rfl))).trans (Category.id_comp _).symm), rfl⟩

/-- The first arrow of witnesses at one level. -/
theorem compFirst_app {m : ℕ} (W : NUpleSimplicialSpace.{0} (m + 1)) (x y z : W.Obj)
    (N : Fin m → SimplexCategory) :
    ∃ k₁ k₂, (W.compFirst x y z).app (op N) =
      hoPullback.map
        (f := lift ((W.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op).app (op N))
          (lift ((W.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op).app (op N))
            ((W.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op).app (op N))))
        (g := lift (SSet.const (degenAt W ⦋0⦌ N x) :
            Δ[0] ⟶ objSet W N)
          (lift (SSet.const (degenAt W ⦋0⦌ N y))
            (SSet.const (degenAt W ⦋0⦌ N z))))
        (f' := lift ((W.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op N))
          ((W.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op N)))
        (g' := lift (SSet.const (degenAt W ⦋0⦌ N x) :
            Δ[0] ⟶ objSet W N)
          (SSet.const (degenAt W ⦋0⦌ N y)))
        ((W.curry.δ 2).app (op N)) (𝟙 _)
        (lift (fst (objSet W N) _) (snd _ _ ≫ fst (objSet W N) (objSet W N))) k₁ k₂ :=
  have h₁ : lift (W.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op)
      (lift (W.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op)
        (W.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op)) ≫ (lift (fst _ _) (snd _ _ ≫ fst _ _)) =
      W.curry.δ 2 ≫ lift (W.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (W.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) := by
    ext : 1 <;> simp [SimplicialObject.δ, ← Functor.map_comp, ← op_comp,
      SimplexCategory.const_comp] <;> rfl
  have h₂ : lift (W.objPoint x) (lift (W.objPoint y) (W.objPoint z)) ≫
      (lift (fst _ _) (snd _ _ ≫ fst _ _)) =
      𝟙 _ ≫ lift (W.objPoint x) (W.objPoint y) := by
    ext : 1 <;> simp
  ⟨NatTrans.congr_app h₁ (op N), NatTrans.congr_app h₂ (op N), rfl⟩

/-- The second arrow of witnesses at one level. -/
theorem compSecond_app {m : ℕ} (W : NUpleSimplicialSpace.{0} (m + 1)) (x y z : W.Obj)
    (N : Fin m → SimplexCategory) :
    ∃ k₁ k₂, (W.compSecond x y z).app (op N) =
      hoPullback.map
        (f := lift ((W.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op).app (op N))
          (lift ((W.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op).app (op N))
            ((W.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op).app (op N))))
        (g := lift (SSet.const (degenAt W ⦋0⦌ N x) :
            Δ[0] ⟶ objSet W N)
          (lift (SSet.const (degenAt W ⦋0⦌ N y))
            (SSet.const (degenAt W ⦋0⦌ N z))))
        (f' := lift ((W.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op N))
          ((W.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op N)))
        (g' := lift (SSet.const (degenAt W ⦋0⦌ N y) :
            Δ[0] ⟶ objSet W N)
          (SSet.const (degenAt W ⦋0⦌ N z)))
        ((W.curry.δ 0).app (op N)) (𝟙 _)
        (snd (objSet W N) ((objSet W N) ⊗ (objSet W N))) k₁ k₂ :=
  have h₁ : lift (W.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op)
      (lift (W.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op)
        (W.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op)) ≫ (snd _ _) =
      W.curry.δ 0 ≫ lift (W.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (W.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) := by
    ext : 1 <;> simp [SimplicialObject.δ, ← Functor.map_comp, ← op_comp,
      SimplexCategory.const_comp] <;> rfl
  have h₂ : lift (W.objPoint x) (lift (W.objPoint y) (W.objPoint z)) ≫
      (snd _ _) =
      𝟙 _ ≫ lift (W.objPoint y) (W.objPoint z) := by
    ext : 1 <;> simp
  ⟨NatTrans.congr_app h₁ (op N), NatTrans.congr_app h₂ (op N), rfl⟩

/-- The composite arrow of witnesses at one level. -/
theorem compComposite_app {m : ℕ} (W : NUpleSimplicialSpace.{0} (m + 1)) (x y z : W.Obj)
    (N : Fin m → SimplexCategory) :
    ∃ k₁ k₂, (W.compComposite x y z).app (op N) =
      hoPullback.map
        (f := lift ((W.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op).app (op N))
          (lift ((W.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op).app (op N))
            ((W.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op).app (op N))))
        (g := lift (SSet.const (degenAt W ⦋0⦌ N x) :
            Δ[0] ⟶ objSet W N)
          (lift (SSet.const (degenAt W ⦋0⦌ N y))
            (SSet.const (degenAt W ⦋0⦌ N z))))
        (f' := lift ((W.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op N))
          ((W.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op N)))
        (g' := lift (SSet.const (degenAt W ⦋0⦌ N x) :
            Δ[0] ⟶ objSet W N)
          (SSet.const (degenAt W ⦋0⦌ N z)))
        ((W.curry.δ 1).app (op N)) (𝟙 _)
        (lift (fst (objSet W N) _) (snd _ _ ≫ snd (objSet W N) (objSet W N))) k₁ k₂ :=
  have h₁ : lift (W.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op)
      (lift (W.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op)
        (W.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op)) ≫ (lift (fst _ _) (snd _ _ ≫ snd _ _)) =
      W.curry.δ 1 ≫ lift (W.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (W.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) := by
    ext : 1 <;> simp [SimplicialObject.δ, ← Functor.map_comp, ← op_comp,
      SimplexCategory.const_comp] <;> rfl
  have h₂ : lift (W.objPoint x) (lift (W.objPoint y) (W.objPoint z)) ≫
      (lift (fst _ _) (snd _ _ ≫ snd _ _)) =
      𝟙 _ ≫ lift (W.objPoint x) (W.objPoint z) := by
    ext : 1 <;> simp
  ⟨NatTrans.congr_app h₁ (op N), NatTrans.congr_app h₂ (op N), rfl⟩

/-- The identity arrow at a level is the degenerate point with a constant path. -/
theorem exists_idHom_at {m : ℕ} (W : NUpleSimplicialSpace.{0} (m + 1)) (z : W.Obj)
    (N : Fin m → SimplexCategory) :
    ∃ hp : (SSet.const (degenAt W ⦋1⦌ N z) :
          Δ[0] ⟶ (W.curry.obj (op ⦋1⦌)).obj (op N)) ≫
        lift ((W.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op N))
          ((W.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op N)) =
      𝟙 Δ[0] ≫ lift (SSet.const (degenAt W ⦋0⦌ N z) :
          Δ[0] ⟶ objSet W N)
        (SSet.const (degenAt W ⦋0⦌ N z)),
      ((W.homSpace z z).map (toZero N).op).app (op ⦋0⦌) (W.idHom z) =
        SSet.yonedaEquiv (hoPullback.lift hp) := by
  have e : ((W.objPoint z).app (op (zeroIndex m)) ≫ (W.curry.σ 0).app (op (zeroIndex m))) ≫
      (W.curry.obj (op ⦋1⦌)).map (toZero N).op =
      SSet.const (degenAt W ⦋1⦌ N z) := by
    refine ((congrArg (· ≫ _) (SSet.const_comp _ _)).trans (SSet.const_comp _ _)).trans
      (congrArg SSet.const ?_)
    exact ((congrArg _ (ConcreteCategory.congr_hom (NatTrans.congr_app
      (W.map_comp _ _) (op ⦋0⦌)) z).symm).trans (ConcreteCategory.congr_hom (NatTrans.congr_app
      (W.map_comp _ _) (op ⦋0⦌)) z).symm).trans
        (congrArg (fun t => (W.map (Quiver.Hom.op t)).app (op ⦋0⦌) z) (hom_zeroIndex_ext _ _))
  refine ⟨?_, ?_⟩
  · have hv : ∀ j : Fin 2, (SSet.const
        (degenAt W ⦋1⦌ N z) :
          Δ[0] ⟶ (W.curry.obj (op ⦋1⦌)).obj (op N)) ≫
        (W.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op N) =
          SSet.const (degenAt W ⦋0⦌ N z) :=
      fun j => (SSet.const_comp _ _).trans (congrArg SSet.const
        ((ConcreteCategory.congr_hom (NatTrans.congr_app (W.map_comp _ _) (op ⦋0⦌)) z).symm.trans
          (congrArg (fun t => (W.map (Quiver.Hom.op t)).app (op ⦋0⦌) z) (hom_zeroIndex_ext _ _))))
    exact (comp_lift _ _ _).trans ((congrArg₂ lift (hv 0) (hv 1)).trans (Category.id_comp _).symm)
  · unfold idHom
    refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
    dsimp only [homSpace, hoPullbackFunctor]
    rw [hoPullback.lift_map]
    exact hoPullback.lift_congr _ e (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

variable {n : ℕ}

/-- The indices of the cells over a level. -/
abbrev levelIndex (M : Fin n → SimplexCategory) :
    (Fin 1 → SimplexCategory) ⥤ (Fin (n + 1) → SimplexCategory) :=
  (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).prod' ((Functor.const _).obj M) ⋙ consFunctor n

/-- The families over `L` of the cells over a level. -/
abbrev levelFamilies (L : SSet.{0}) (M : Fin n → SimplexCategory)
    (Z : NUpleSimplicialSpace.{0} (n + 1)) : NUpleSimplicialSpace.{0} 1 :=
  ((levelIndex M).op ⋙ Z) ⋙ ihom L

/-- A map carries families of cells over a level. -/
abbrev levelFamiliesMap (L : SSet.{0}) (M : Fin n → SimplexCategory)
    {Z Z' : NUpleSimplicialSpace.{0} (n + 1)} (φ : Z ⟶ Z') :
    levelFamilies L M Z ⟶ levelFamilies L M Z' :=
  Functor.whiskerRight (Functor.whiskerLeft _ φ) (ihom L)

/-- A map into a fibre over two points as a map into a space of arrows. -/
def toHomSpace {m : ℕ} {W : NUpleSimplicialSpace.{0} (m + 1)} {z w : W.Obj}
    {N : Fin m → SimplexCategory} {S : SSet.{0}}
    (φ : S ⟶ hoPullback
      (lift ((W.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op N))
        ((W.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op N)))
      (lift (SSet.const (degenAt W ⦋0⦌ N z) :
          Δ[0] ⟶ objSet W N)
        (SSet.const (degenAt W ⦋0⦌ N w)))) :
    S ⟶ (W.homSpace z w).obj (op N) :=
  φ

/-- A map out of the families in a fibre over two points as one out of families of arrows. -/
def fromHomSpace {L : SSet.{0}} {m : ℕ} {W : NUpleSimplicialSpace.{0} (m + 1)} {z w : W.Obj}
    {N : Fin m → SimplexCategory} {S : SSet.{0}}
    (φ : (ihom L).obj (hoPullback
      (lift ((W.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op N))
        ((W.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op N)))
      (lift (SSet.const (degenAt W ⦋0⦌ N z) :
          Δ[0] ⟶ objSet W N)
        (SSet.const (degenAt W ⦋0⦌ N w)))) ⟶ S) :
    (ihom L).obj ((W.homSpace z w).obj (op N)) ⟶ S :=
  φ

variable (L : SSet.{0}) (M : Fin n → SimplexCategory) (Z : NUpleSimplicialSpace.{0} (n + 1))

/-- The constant family at an object. -/
def levelObj (z : Z.Obj) : (levelFamilies L M Z).Obj :=
  (Canon.constantFamilyMaps L _).app (op ⦋0⦌)
    (degenAt Z ⦋0⦌ M z)

/-- A map carries constant families to constant families. -/
theorem objMap_levelFamiliesMap_levelObj {Z' : NUpleSimplicialSpace.{0} (n + 1)} (φ : Z ⟶ Z')
    (z : Z.Obj) : objMap (levelFamiliesMap L M φ) (levelObj L M Z z) =
      levelObj L M Z' (objMap φ z) :=
  (constantFamily_app _ _).trans (congrArg _
    (ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality _) (op ⦋0⦌)) z))

/-- The degenerate image of a constant family is that family. -/
theorem objPoint_levelObj (z : Z.Obj) :
    (SSet.const (((levelFamilies L M Z).map
        (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op).app (op ⦋0⦌) (levelObj L M Z z)) :
          Δ[0] ⟶ _) = SSet.const (levelObj L M Z z) := by
  have e : (levelIndex M).map (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))) ≫
      toZero ((consFunctor n).obj (⦋0⦌, M)) = toZero _ := hom_zeroIndex_ext _ _
  have k := congrArg (fun t => (Z.map t.op).app (op ⦋0⦌) z) e
  have c := ConcreteCategory.congr_hom (NatTrans.congr_app (Z.map_comp
    (toZero ((consFunctor n).obj (⦋0⦌, M))).op
    ((levelIndex M).map (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)))).op) (op ⦋0⦌)) z
  exact congrArg SSet.const ((constantFamily_app _ _).trans (congrArg _ (c.symm.trans k)))

/-- Faces and vertices of families of cells. -/
theorem vertexMap_eq {q q' : SimplexCategory} (φ : q' ⟶ q) :
    (ihom L).map ((Z.curry.map φ.op).app (op M)) =
      ((levelFamilies L M Z).curry.map φ.op).app (op (zeroIndex 0)) :=
  rfl

/-- **Families of arrows over a level are arrows of the families over it.** -/
def homFamilies (z w : Z.Obj) : (ihom L).obj ((Z.homSpace z w).obj (op M)) ⟶
    ((levelFamilies L M Z).homSpace (levelObj L M Z z) (levelObj L M Z w)).obj
      (op (zeroIndex 0)) :=
  fromHomSpace (toHomSpace
    (pairPoint ((Z.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op M))
      ((Z.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op M))
      (degenAt Z ⦋0⦌ M z)
      (degenAt Z ⦋0⦌ M w)
      (((levelFamilies L M Z).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app
        (op (zeroIndex 0)))
      (((levelFamilies L M Z).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app
        (op (zeroIndex 0)))
      _ (vertexMap_eq L M Z _) (vertexMap_eq L M Z _)
      (congrArg₂ lift (objPoint_levelObj L M Z z) (objPoint_levelObj L M Z w)).symm))

/-- Families of arrows over a level are all arrows of the families over it. -/
theorem isIso_homFamilies (z w : Z.Obj) : IsIso (homFamilies L M Z z w) := by
  unfold homFamilies fromHomSpace toHomSpace
  exact isIso_pairPoint _ _ _ _ _ _

/-- The value of a map on families of cells. -/
theorem curryMap_app_eq {Z' : NUpleSimplicialSpace.{0} (n + 1)} (φ : Z ⟶ Z') (q : SimplexCategory) :
    (ihom L).map (((curryMap φ).app (op q)).app (op M)) =
      ((curryMap (levelFamiliesMap L M φ)).app (op q)).app (op (zeroIndex 0)) :=
  rfl

/-- **Families of arrows over a level are natural in the space.** -/
theorem map_homFamilies {Z' : NUpleSimplicialSpace.{0} (n + 1)} (φ : Z ⟶ Z') {z w : Z.Obj}
    {z' w' : Z'.Obj} (hz : objMap φ z = z') (hw : objMap φ w = w')
    (ez : objMap (levelFamiliesMap L M φ) (levelObj L M Z z) = levelObj L M Z' z')
    (ew : objMap (levelFamiliesMap L M φ) (levelObj L M Z w) = levelObj L M Z' w') :
    (ihom L).map ((homSpaceMapOfEq φ hz hw).app (op M)) ≫ homFamilies L M Z' z' w' =
      homFamilies L M Z z w ≫
        (homSpaceMapOfEq (levelFamiliesMap L M φ) ez ew).app (op (zeroIndex 0)) := by
  obtain ⟨_, _, e₁⟩ := homSpaceMapOfEq_app φ hz hw M
  obtain ⟨_, _, e₂⟩ := homSpaceMapOfEq_app (levelFamiliesMap L M φ) ez ew (zeroIndex 0)
  refine ((congrArg (fun t => (ihom L).map t ≫ homFamilies L M Z' z' w') e₁).trans ?_).trans
    (congrArg (fun t => homFamilies L M Z z w ≫ t) e₂).symm
  unfold homFamilies fromHomSpace toHomSpace
  exact map_pairPoint _ _ _ _ _ _ (curryMap_app_eq L M Z φ _) (curryMap_app_eq L M Z φ _)

/-- The degenerate images of an object at arrows, in families. -/
theorem levelObj_arrow (z : Z.Obj) :
    ((levelFamilies L M Z).map (toZero ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))).op).app (op ⦋0⦌)
        (levelObj L M Z z) =
      (Canon.constantFamilyMaps L _).app (op ⦋0⦌)
        (degenAt Z ⦋1⦌ M z) := by
  refine (constantFamily_app _ _).trans (congrArg _ ?_)
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (Z.map_comp _ _) (op ⦋0⦌)) z).symm.trans
    (congrArg (fun t => (Z.map (Quiver.Hom.op t)).app (op ⦋0⦌) z) (hom_zeroIndex_ext _ _))

/-- The identity arrow at a level in families is the identity arrow of the constant family. -/
theorem homFamilies_idHom (z : Z.Obj) :
    (homFamilies L M Z z z).app (op ⦋0⦌) ((Canon.constantFamilyMaps L _).app (op ⦋0⦌)
        (((Z.homSpace z z).map (toZero M).op).app (op ⦋0⦌) (Z.idHom z))) =
      (levelFamilies L M Z).idHom (levelObj L M Z z) := by
  obtain ⟨hp, e⟩ := exists_idHom_at Z z M
  obtain ⟨hp', e'⟩ := exists_idHom_at (levelFamilies L M Z) (levelObj L M Z z) (zeroIndex 0)
  have hid : ((levelFamilies L M Z).homSpace (levelObj L M Z z) (levelObj L M Z z)).map
      (toZero (zeroIndex 0)).op = 𝟙 _ := by
    rw [show toZero (zeroIndex 0) = 𝟙 _ from hom_zeroIndex_ext _ _]
    exact CategoryTheory.Functor.map_id _ _
  rw [hid] at e'
  refine ((congrArg (fun t => (homFamilies L M Z z z).app (op ⦋0⦌)
    ((Canon.constantFamilyMaps L _).app (op ⦋0⦌) t)) e).trans ?_).trans e'.symm
  unfold homFamilies fromHomSpace toHomSpace
  exact (pairPoint_vertex _ hp
    ((congrArg (fun t => SSet.const t ≫ _) (levelObj_arrow L M Z z).symm).trans hp')).trans
    (congrArg SSet.yonedaEquiv (hoPullback.lift_congr _
      (congrArg SSet.const (levelObj_arrow L M Z z).symm) rfl))

/-- A map out of families in a fibre over three points as one out of families of witnesses. -/
def fromCompSpace {m : ℕ} {W : NUpleSimplicialSpace.{0} (m + 1)} {x y z : W.Obj}
    {N : Fin m → SimplexCategory} {S : SSet.{0}}
    (φ : (ihom L).obj (hoPullback
      (lift ((W.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op).app (op N))
        (lift ((W.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op).app (op N))
          ((W.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op).app (op N))))
      (lift (SSet.const (degenAt W ⦋0⦌ N x) :
          Δ[0] ⟶ objSet W N)
        (lift (SSet.const (degenAt W ⦋0⦌ N y))
          (SSet.const (degenAt W ⦋0⦌ N z))))) ⟶
      S) :
    (ihom L).obj ((W.compSpace x y z).obj (op N)) ⟶ S :=
  φ

/-- A map into a fibre over three points as a map into a space of witnesses. -/
def toCompSpace {m : ℕ} {W : NUpleSimplicialSpace.{0} (m + 1)} {x y z : W.Obj}
    {N : Fin m → SimplexCategory} {S : SSet.{0}}
    (φ : S ⟶ hoPullback
      (lift ((W.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op).app (op N))
        (lift ((W.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op).app (op N))
          ((W.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op).app (op N))))
      (lift (SSet.const (degenAt W ⦋0⦌ N x) :
          Δ[0] ⟶ objSet W N)
        (lift (SSet.const (degenAt W ⦋0⦌ N y))
          (SSet.const (degenAt W ⦋0⦌ N z))))) :
    S ⟶ (W.compSpace x y z).obj (op N) :=
  φ

/-- **Families of witnesses over a level are witnesses of the families over it.** -/
def compFamilies (x y z : Z.Obj) : (ihom L).obj ((Z.compSpace x y z).obj (op M)) ⟶
    ((levelFamilies L M Z).compSpace (levelObj L M Z x) (levelObj L M Z y)
      (levelObj L M Z z)).obj (op (zeroIndex 0)) :=
  fromCompSpace L (toCompSpace
    (triplePoint ((Z.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op).app (op M))
      ((Z.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op).app (op M))
      ((Z.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op).app (op M))
      (degenAt Z ⦋0⦌ M x)
      (degenAt Z ⦋0⦌ M y)
      (degenAt Z ⦋0⦌ M z)
      (((levelFamilies L M Z).curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op).app
        (op (zeroIndex 0)))
      (((levelFamilies L M Z).curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op).app
        (op (zeroIndex 0)))
      (((levelFamilies L M Z).curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op).app
        (op (zeroIndex 0)))
      _ (vertexMap_eq L M Z _) (vertexMap_eq L M Z _) (vertexMap_eq L M Z _)
      (congrArg₂ lift (objPoint_levelObj L M Z x)
        (congrArg₂ lift (objPoint_levelObj L M Z y) (objPoint_levelObj L M Z z))).symm))

/-- The first arrow of a family of witnesses. -/
theorem compFamilies_compFirst (x y z : Z.Obj) :
    (ihom L).map ((Z.compFirst x y z).app (op M)) ≫ homFamilies L M Z x y =
      compFamilies L M Z x y z ≫
        ((levelFamilies L M Z).compFirst (levelObj L M Z x) (levelObj L M Z y)
          (levelObj L M Z z)).app (op (zeroIndex 0)) := by
  obtain ⟨_, _, e₁⟩ := compFirst_app Z x y z M
  obtain ⟨_, _, e₂⟩ := compFirst_app (levelFamilies L M Z) (levelObj L M Z x) (levelObj L M Z y)
    (levelObj L M Z z) (zeroIndex 0)
  refine ((congrArg (fun t => (ihom L).map t ≫ homFamilies L M Z x y) e₁).trans ?_).trans
    (congrArg (fun t => compFamilies L M Z x y z ≫ t) e₂).symm
  unfold homFamilies compFamilies fromHomSpace toHomSpace fromCompSpace toCompSpace
  exact map_triplePoint_pairPoint _ _ _ _ _ _ _ _ _ (vertexMap_eq L M Z _)
    (pairFamilies_first _)

/-- The second arrow of a family of witnesses. -/
theorem compFamilies_compSecond (x y z : Z.Obj) :
    (ihom L).map ((Z.compSecond x y z).app (op M)) ≫ homFamilies L M Z y z =
      compFamilies L M Z x y z ≫
        ((levelFamilies L M Z).compSecond (levelObj L M Z x) (levelObj L M Z y)
          (levelObj L M Z z)).app (op (zeroIndex 0)) := by
  obtain ⟨_, _, e₁⟩ := compSecond_app Z x y z M
  obtain ⟨_, _, e₂⟩ := compSecond_app (levelFamilies L M Z) (levelObj L M Z x) (levelObj L M Z y)
    (levelObj L M Z z) (zeroIndex 0)
  refine ((congrArg (fun t => (ihom L).map t ≫ homFamilies L M Z y z) e₁).trans ?_).trans
    (congrArg (fun t => compFamilies L M Z x y z ≫ t) e₂).symm
  unfold homFamilies compFamilies fromHomSpace toHomSpace fromCompSpace toCompSpace
  exact map_triplePoint_pairPoint _ _ _ _ _ _ _ _ _ (vertexMap_eq L M Z _)
    (pairFamilies_second _)

/-- The composite arrow of a family of witnesses. -/
theorem compFamilies_compComposite (x y z : Z.Obj) :
    (ihom L).map ((Z.compComposite x y z).app (op M)) ≫ homFamilies L M Z x z =
      compFamilies L M Z x y z ≫
        ((levelFamilies L M Z).compComposite (levelObj L M Z x) (levelObj L M Z y)
          (levelObj L M Z z)).app (op (zeroIndex 0)) := by
  obtain ⟨_, _, e₁⟩ := compComposite_app Z x y z M
  obtain ⟨_, _, e₂⟩ := compComposite_app (levelFamilies L M Z) (levelObj L M Z x)
    (levelObj L M Z y) (levelObj L M Z z) (zeroIndex 0)
  refine ((congrArg (fun t => (ihom L).map t ≫ homFamilies L M Z x z) e₁).trans ?_).trans
    (congrArg (fun t => compFamilies L M Z x y z ≫ t) e₂).symm
  unfold homFamilies compFamilies fromHomSpace toHomSpace fromCompSpace toCompSpace
  exact map_triplePoint_pairPoint _ _ _ _ _ _ _ _ _ (vertexMap_eq L M Z _)
    (pairFamilies_composite _)

/-- The morphism of the class of a family of arrows over a level. -/
def homClass {z w : Z.Obj} (c : SSet.π₀ ((ihom L).obj ((Z.homSpace z w).obj (op M)))) :
    hoCat.mk (levelObj L M Z z) ⟶ hoCat.mk (levelObj L M Z w) :=
  hoCat.homMk ((homFamilies L M Z z w).app (op ⦋0⦌) c.mk_surjective.choose)

/-- Families in one class give arrows with one morphism. -/
theorem homMk_eq_of_π₀_eq {W : NUpleSimplicialSpace.{0} 1} {p q : W.Obj}
    {a b : (W.homSpace p q).Obj}
    (h : (SSet.π₀.mk a : SSet.π₀ ((W.homSpace p q).obj (op (zeroIndex 0)))) = SSet.π₀.mk b) :
    hoCat.homMk a = hoCat.homMk b :=
  hoCat.homMk_eq_of_isEquivalentObj h

/-- The morphism of the class of a given family. -/
theorem homClass_mk {z w : Z.Obj} (e : ((ihom L).obj ((Z.homSpace z w).obj (op M))) _⦋0⦌) :
    homClass L M Z (SSet.π₀.mk e) = hoCat.homMk ((homFamilies L M Z z w).app (op ⦋0⦌) e) := by
  refine homMk_eq_of_π₀_eq ?_
  rw [← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk, (SSet.π₀.mk e).mk_surjective.choose_spec]

/-- The constant family at an identity arrow gives the identity. -/
theorem homClass_idHom (z : Z.Obj) :
    homClass L M Z (SSet.π₀.mk ((Canon.constantFamilyMaps L _).app (op ⦋0⦌)
        (((Z.homSpace z z).map (toZero M).op).app (op ⦋0⦌) (Z.idHom z)))) = 𝟙 _ := by
  rw [homClass_mk, homFamilies_idHom, hoCat.homMk_idHom]

/-- Images of arrows between named objects, as morphisms. -/
theorem homMk_objMap_homSpaceMapOfEq {m : ℕ} {W W' : NUpleSimplicialSpace.{0} (m + 1)}
    (f : W ⟶ W') {p q : W.Obj} {p' q' : W'.Obj} (hp : objMap f p = p') (hq : objMap f q = q')
    (a : (W.homSpace p q).Obj) :
    hoCat.homMk (objMap (homSpaceMapOfEq f hp hq) a) =
      eqToHom (congrArg hoCat.mk hp.symm) ≫ (hoCat.map f).map (hoCat.homMk a) ≫
        eqToHom (congrArg hoCat.mk hq) := by
  subst hp hq
  exact (hoCat.map_map_homMk f a).symm.trans
    ((Category.comp_id _).symm.trans (Category.id_comp _).symm)

/-- **Classes are natural.** -/
theorem homClass_map {Z' : NUpleSimplicialSpace.{0} (n + 1)} (φ : Z ⟶ Z') {z w : Z.Obj}
    {z' w' : Z'.Obj} (hz : objMap φ z = z') (hw : objMap φ w = w')
    (ez : objMap (levelFamiliesMap L M φ) (levelObj L M Z z) = levelObj L M Z' z')
    (ew : objMap (levelFamiliesMap L M φ) (levelObj L M Z w) = levelObj L M Z' w')
    (c : SSet.π₀ ((ihom L).obj ((Z.homSpace z w).obj (op M)))) :
    homClass L M Z' (SSet.mapπ₀ ((ihom L).map ((homSpaceMapOfEq φ hz hw).app (op M))) c) =
      eqToHom (congrArg hoCat.mk ez.symm) ≫
        (hoCat.map (levelFamiliesMap L M φ)).map (homClass L M Z c) ≫
          eqToHom (congrArg hoCat.mk ew) := by
  obtain ⟨e, rfl⟩ := c.mk_surjective
  rw [SSet.mapπ₀_mk, homClass_mk, homClass_mk]
  exact (congrArg hoCat.homMk (ConcreteCategory.congr_hom
    (NatTrans.congr_app (map_homFamilies L M Z φ hz hw ez ew) (op ⦋0⦌)) e)).trans
      (homMk_objMap_homSpaceMapOfEq _ ez ew _)

/-- **Classes of witnesses compose.** -/
theorem homClass_comp {x y z : Z.Obj}
    (t : SSet.π₀ ((ihom L).obj ((Z.compSpace x y z).obj (op M)))) :
    homClass L M Z (SSet.mapπ₀ ((ihom L).map ((Z.compFirst x y z).app (op M))) t) ≫
        homClass L M Z (SSet.mapπ₀ ((ihom L).map ((Z.compSecond x y z).app (op M))) t) =
      homClass L M Z (SSet.mapπ₀ ((ihom L).map ((Z.compComposite x y z).app (op M))) t) := by
  obtain ⟨e, rfl⟩ := t.mk_surjective
  have h := fun {S T U : SSet.{0}} {f : S ⟶ T} {g : T ⟶ U} {k : S ⟶ U} (w : f ≫ g = k) =>
    ConcreteCategory.congr_hom (NatTrans.congr_app w (op ⦋0⦌))
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, SSet.mapπ₀_mk, homClass_mk, homClass_mk, homClass_mk]
  exact ((congrArg₂ (fun a b => hoCat.homMk a ≫ hoCat.homMk b)
    (h (compFamilies_compFirst L M Z x y z) e) (h (compFamilies_compSecond L M Z x y z) e)).trans
      (hoCat.homMk_comp ((compFamilies L M Z x y z).app (op ⦋0⦌) e))).trans
        (congrArg hoCat.homMk (h (compFamilies_compComposite L M Z x y z) e)).symm

/-- **Classes of families of arrows over a level are the morphisms between constant families.** -/
theorem bijective_homClass (hW : IsCompleteNFoldSegal (levelFamilies L M Z)) (z w : Z.Obj) :
    Function.Bijective (homClass L M Z (z := z) (w := w)) := by
  have := isIso_homFamilies L M Z z w
  have hb := (isWeakEquivalence_of_isIso (homFamilies L M Z z w)).bijective_mapπ₀
  refine ⟨fun c d h => ?_, fun f => ?_⟩
  · obtain ⟨e, rfl⟩ := c.mk_surjective
    obtain ⟨e', rfl⟩ := d.mk_surjective
    rw [homClass_mk, homClass_mk] at h
    refine hb.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    exact π₀_mk_eq_of_homMk_eq hW h
  · obtain ⟨a, rfl⟩ := hoCat.exists_homMk_eq hW.1.isSegalSpace_zeroSlice f
    refine ⟨SSet.π₀.mk ((inv (homFamilies L M Z z w)).app (op ⦋0⦌) a), (homClass_mk _ _ _ _).trans
      (congrArg hoCat.homMk ?_)⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (IsIso.inv_hom_id (homFamilies L M Z z w)) (op ⦋0⦌)) a

end HigherFusion.LevelClasses

end
