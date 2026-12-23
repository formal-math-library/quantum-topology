/-
The coordinates of configurations inside planes, read as morphisms of elements.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.CoordinateComparison
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.Laws

/-!
# Coordinates read in products at planes

When the values of a cocone of the half plane at configurations in the whole disc compare with the
values of products inside one plane, each coordinate of a configuration inside several planes is
read by a morphism of elements: the planes of one disc are picked and compared there. This does
not depend on the numbering, and carries renumbering, splitting and forgetting to the operations
on coordinates.

## Main definitions

* `PlaneMultiplication.coordProj`: a coordinate read as a morphism of elements.
-/

universe w' vA uA v u w

open CategoryTheory MonoidalCategory Canon InfinityCat InfinityCat.OperadicNerve
  FactorizationHomology.Disk2Op

noncomputable section

namespace FactorizationHomology.Bridge

open DiskFunctor DiskFunctor.Elements HalfPlane

/-- A triangle of isomorphisms read backwards. -/
theorem comp_inv_of_triangle {D : Type*} [Category D] {a p q : D} (i : a ≅ p) (j : a ≅ q)
    {g : p ⟶ q} (h : i.hom ≫ g = j.hom) : g ≫ j.inv = i.inv := by
  rw [← cancel_epi i.hom, reassoc_of% h, Iso.hom_inv_id, Iso.hom_inv_id]

/-- A square of isomorphisms read backwards. -/
theorem comp_inv_of_square {D : Type*} [Category D] {a b : D} {p q : D} {f : a ⟶ b} (i : a ≅ p)
    (j : b ≅ q) {g : p ⟶ q} (h : f ≫ j.hom = i.hom ≫ g) : g ≫ j.inv = i.inv ≫ f := by
  rw [← cancel_epi i.hom, Iso.hom_inv_id_assoc, ← Category.assoc, ← h, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- Two commuting squares side by side. -/
theorem comp_glue {D : Type*} [Category D] {a b c a' c' d : D} {g : a ⟶ a'} {q : a' ⟶ b}
    {t : b ⟶ d} {p : a ⟶ c} {W : c ⟶ b} {t' : c ⟶ c'} {l : c' ⟶ d} (hq : g ≫ q = p ≫ W)
    (ht : t' ≫ l = W ≫ t) : g ≫ q ≫ t = (p ≫ t') ≫ l := by
  rw [reassoc_of% hq, Category.assoc, ht]

variable {hC : ContinuousComp (OperadicNerve.Fam (Surface.forget.{w} false)
    (Surface.continuous_comp.{w} false))}
  {P : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) → Prop}
  {F : DiskFunctor.{v, u} hC P} {A : Type uA} [Category.{vA} A]
  {K : PlaneCoordinates F A} {m n r s : ℕ}

/-- The discs inside one disc are picked by the projection to it. -/
theorem configHom_comp_planeProj (d : DiscConfiguration r n) {i : Fin n}
    (ν : Fin m ≃ Fibre (Mor.ofConfig d).index i) :
    configHom.{w} d ≫ planeProj i = pick (fun a => (ν a).1) ≫ configHom (subConfig d ν) :=
  toHom_comp_planeProj_eq_pick (spreadConfig d) (spreadConfig (subConfig d ν))
    (Subtype.val_injective.comp ν.injective) (fun a => Option.some_injective _ (ν a).2)
    (fun j hj e => hj (ν.symm ⟨j, congrArg some e⟩)
      (congrArg Subtype.val (ν.apply_symm_apply _)))
    fun _ => rfl

namespace PlaneCoordinates

/-- Picking along equal maps. -/
theorem sel_congr {σ σ' : Fin n → Fin m} (e : σ = σ') (hσ : Function.Injective σ)
    (hσ' : Function.Injective σ') (x : Fin m → A) (y : Fin n → A) (h : ∀ j, x (σ j) = y j)
    (h' : ∀ j, x (σ' j) = y j) : K.sel σ hσ x y h = K.sel σ' hσ' x y h' := by
  subst e
  rfl

/-- A change of the picked objects is absorbed. -/
theorem sel_comp_lift_eqToHom {σ : Fin n → Fin m} (hσ : Function.Injective σ) (x : Fin m → A)
    {y z : Fin n → A} (h : ∀ j, x (σ j) = y j) (e : y = z) :
    K.sel σ hσ x y h ≫ Elements.lift ((K.mult n).map (eqToHom e)) =
      K.sel σ hσ x z fun j => (h j).trans (congrFun e j) := by
  subst e
  rw [eqToHom_refl, CategoryTheory.Functor.map_id, lift_id, Category.comp_id]

end PlaneCoordinates

variable [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A]
  {k : Type w'} [CommRing k] [Preadditive A] [Linear k A] (O : PlaneMultiplication K)

namespace PlaneMultiplication

variable {O}

omit [BraidedCategory A] [BalancedBraided A] [Preadditive A] in
/-- A map out of a value inside planes, followed by a map. -/
theorem toElements_comp {e : DiscConfiguration r n} {X : Fin r → A}
    {z z' : F.obj (K.planesObj n)} (f : (O.products.selfValue n).obj e X ⟶ z) (φ : z ⟶ z') :
    O.toElements (f ≫ φ) = O.toElements f ≫ Elements.lift φ :=
  (comp_lift (O.toElements f) φ).symm

omit [BraidedCategory A] [BalancedBraided A] [Preadditive A] in
/-- A map of labels before a map out of a value inside planes. -/
theorem toElements_map {e : DiscConfiguration r n} {X X' : Fin r → A}
    {z : F.obj (K.planesObj n)} (φ : X ⟶ X')
    (f : (O.products.selfValue n).obj e X' ⟶ z) :
    O.toElements (((O.products.selfValue n r).obj ⟨e⟩).map φ ≫ f) =
      Elements.lift ((K.mult r).map φ) ≫ O.toElements f :=
  (lift_comp _ (O.toElements f)).symm

variable {σ : DiscCocone k A A orientation}
  (κ : DiscSystem.Comparison (wholeCocone σ).ops (O.products.selfOps 1)
    (DiscSystem.Map.id _) K.one)

/-- A coordinate read as a morphism of elements: the planes of one disc are picked and compared
inside it. -/
def coordProj (d : DiscConfiguration r n) {i : Fin n}
    (ν : Fin m ≃ Fibre (Mor.ofConfig d).index i) (X : Fin r → A) :
    K.pt r X ⟶ K.val (((coordValue σ n r).obj ⟨d⟩).obj X i) :=
  K.sel (fun a => (ν a).1) (Subtype.val_injective.comp ν.injective) X (fun a => X (ν a).1)
      (fun _ => rfl) ≫ O.toElements (coordTo κ d ν X).inv

theorem coordProj_base (d : DiscConfiguration r n) {i : Fin n}
    (ν : Fin m ≃ Fibre (Mor.ofConfig d).index i) (X : Fin r → A) :
    Hom.base (coordProj κ d ν X) = configHom d ≫ planeProj i :=
  (configHom_comp_planeProj d ν).symm

instance isIso_coordProj (d : DiscConfiguration r n) {i : Fin n}
    (ν : Fin m ≃ Fibre (Mor.ofConfig d).index i) (X : Fin r → A) :
    IsIso (Hom.fibre (coordProj κ d ν X)) :=
  have : IsIso (Hom.fibre (O.toElements (coordTo κ d ν X).inv)) := (coordTo κ d ν X).isIso_inv
  PlaneMultiplication.isIso_fibre_comp _ _

/-- Coordinates are natural in the labels. -/
theorem coordProj_natural (d : DiscConfiguration r n) {i : Fin n}
    (ν : Fin m ≃ Fibre (Mor.ofConfig d).index i) {X Y : Fin r → A} (φ : X ⟶ Y) :
    Elements.lift ((K.mult r).map φ) ≫ coordProj κ d ν Y = coordProj κ d ν X ≫
      Elements.lift (K.one.map (((coordValue σ n r).obj ⟨d⟩).map φ i)) := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (K.lift_comp_sel (Subtype.val_injective.comp ν.injective) φ)).trans
      ((Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)))
  refine congrArg (K.sel _ _ X _ _ ≫ ·) ?_
  exact (toElements_map _ _).symm.trans ((congrArg O.toElements
    (comp_inv_of_square _ _ (coordTo_natural κ d ν φ))).trans (toElements_comp _ _))

/-- A changed numbering gives the same coordinate. -/
theorem coordProj_trans (d : DiscConfiguration r n) {i : Fin n}
    (ν : Fin m ≃ Fibre (Mor.ofConfig d).index i) (π : Equiv.Perm (Fin m)) (X : Fin r → A) :
    coordProj κ d (π.trans ν) X = coordProj κ d ν X := by
  let Y : Fin m → A := fun a => X (ν a).1
  have h : ((O.products.selfValue 1).cast (subConfig_trans d ν π) rfl).hom ≫
      ((O.products.selfOps 1).relabelAt π (subConfig d ν) Y).hom ≫ (coordTo κ d ν X).inv =
      (coordTo κ d (π.trans ν) X).inv :=
    (Category.assoc _ _ _).symm.trans (comp_inv_of_triangle (coordTo κ d (π.trans ν) X)
      (coordTo κ d ν X) (coordTo_trans κ d ν π X))
  have e : O.toElements (coordTo κ d (π.trans ν) X).inv =
      K.sel π.symm π.symm.injective (Y ∘ π) Y (fun j => congrArg Y (π.apply_symm_apply j)) ≫
        O.toElements (coordTo κ d ν X).inv :=
    ((congrArg O.toElements h).symm.trans ((congrArg O.toElements (Category.assoc _ _ _).symm).trans
      (((O.reads_cast (subConfig_trans d ν π) rfl).trans (O.reads_relabel π _ Y)) _ _))).trans
        (congrArg (· ≫ _) (K.lift_eqToHom_sel (rfl : Y ∘ π = Y ∘ π) π.symm.injective Y
          fun j => congrArg Y (π.apply_symm_apply j)))
  refine (congrArg (K.sel _ _ X _ _ ≫ ·) e).trans ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) ?_))
  exact (K.sel_sel (Subtype.val_injective.comp (π.trans ν).injective) X (Y ∘ π) (fun _ => rfl)
    π.symm.injective Y fun j => congrArg Y (π.apply_symm_apply j)).trans
      (K.sel_congr (funext fun a => congrArg (fun b => (ν b).1) (π.apply_symm_apply a)) _ _ _ _ _ _)

/-- Coordinates do not depend on the numbering. -/
theorem coordProj_congr (d : DiscConfiguration r n) {i : Fin n}
    (ν : Fin m ≃ Fibre (Mor.ofConfig d).index i) {m' : ℕ}
    (μ : Fin m' ≃ Fibre (Mor.ofConfig d).index i) (X : Fin r → A) :
    coordProj κ d μ X = coordProj κ d ν X := by
  obtain rfl : m' = m := Fin.equiv_iff_eq.1 ⟨μ.trans ν.symm⟩
  rw [← coordProj_trans κ d ν (μ.trans ν.symm) X, Equiv.trans_assoc, Equiv.symm_trans_self,
    Equiv.trans_refl]

/-- Renumbering is read by renumbering. -/
theorem relabelHom_coordProj (τ : Equiv.Perm (Fin r)) (d : DiscConfiguration r n) {i : Fin n}
    (μ : Fin m ≃ Fibre (Mor.ofConfig (compConfig (DiscConfiguration.relabel τ) d)).index i)
    (ν : Fin m ≃ Fibre (Mor.ofConfig d).index i) (h : ∀ a, τ (μ a).1 = (ν a).1)
    (X : Fin r → A) :
    relabelHom K τ X ≫ coordProj κ d ν X =
      coordProj κ (compConfig (DiscConfiguration.relabel τ) d) μ (X ∘ τ) ≫
        Elements.lift (K.one.map (((coordOps σ n).relabelAt τ d X).hom i)) := by
  have hX : (fun a => (X ∘ τ) (μ a).1) = fun a => X (ν a).1 := funext fun a => congrArg X (h a)
  refine comp_glue (W := Elements.lift ((K.mult m).map (eqToHom hX))) ?_
    ((toElements_comp _ _).symm.trans ((congrArg O.toElements
      (comp_inv_of_square _ _ (coordTo_relabel κ τ d μ ν h X hX))).symm.trans
        (O.toElements_cast (subConfig_relabel τ d μ ν h) hX _)))
  rw [relabelHom_eq_sel, K.sel_sel, K.sel_comp_lift_eqToHom]
  exact K.sel_congr (funext fun a => by
    show τ.symm (ν a).1 = (μ a).1
    rw [← h a, Equiv.symm_apply_apply]) _ _ _ _ _ _

/-- In the disc of the split disc, splitting is read by the product. -/
theorem fuseHom_coordProj (d : DiscConfiguration (r + 1) n) {i : Fin n}
    (h : (Mor.ofConfig d).index 0 = some i)
    (ν : Fin s ≃ {j : Fin r // (Mor.ofConfig d).index j.succ = some i}) (X : Fin (r + 2) → A) :
    O.fuseHom X ≫ coordProj κ d (firstNumbering r (Mor.ofConfig d).index i h ν)
        ((DiscTuple.merge A r).obj X) =
      coordProj κ (compConfig (DiscConfiguration.pair r) d)
          (pairNumbering r (Mor.ofConfig d).index i h ν) X ≫
        Elements.lift (K.one.map (((coordOps σ n).fuseAt d X).hom i)) := by
  let ν₁ := firstNumbering r (Mor.ofConfig d).index i h ν
  let ν₂ := pairNumbering r (Mor.ofConfig d).index i h ν
  have hX : (DiscTuple.merge A s).obj (fun a => X (ν₂ a).1) =
      fun a => (DiscTuple.merge A r).obj X (ν₁ a).1 := funext (Fin.cases rfl fun _ => rfl)
  let Y : Fin (s + 2) → A := fun a => X (ν₂ a).1
  refine comp_glue (W := O.fuseTo Y _ hX) ?_
    ((toElements_comp _ _).symm.trans ((congrArg O.toElements
      ((comp_inv_of_square _ _ (coordTo_fuse κ d h ν X hX)).symm.trans rfl)).trans
        ((((O.reads_cast (subConfig_pair d h ν) rfl).trans ((O.reads_fuse _ Y).trans
          (O.reads_cast rfl hX))) _ _).trans (congrArg (· ≫ _) ?_))))
  · refine K.hom_ext_πTo (Fin.cases ?_ fun a => ?_)
    · rw [Category.assoc, Category.assoc, K.sel_πTo, O.fuseTo_πTo_zero]
      exact (O.fuseHom_πTo_zero X _).trans
        ((O.mulAt_congr X (funext fun a => by fin_cases a <;> rfl) _ _ _ _).trans
          (O.sel_mulAt _ X Y _ (firstTwo_injective s) _).symm)
    · rw [Category.assoc, Category.assoc, K.sel_πTo, O.fuseTo_πTo_succ]
      exact (O.fuseHom_πTo_succ X (ν a).1 _).trans (K.sel_πTo (σ := fun a => (ν₂ a).1)
        (Subtype.val_injective.comp ν₂.injective) X Y (fun _ => rfl) a.succ.succ _).symm
  · refine (congrArg (· ≫ _) (K.lift_eqToHom_refl Y)).trans ((Category.id_comp _).trans ?_)
    exact congrArg (· ≫ _) (O.fuseTo_rfl Y)

/-- Away from the disc of the split disc, splitting keeps the coordinate. -/
theorem fuseHom_coordProj_of_ne (d : DiscConfiguration (r + 1) n) {i : Fin n}
    (h : ¬(Mor.ofConfig d).index 0 = some i)
    (μ : Fin m ≃ Fibre (Mor.ofConfig (compConfig (DiscConfiguration.pair r) d)).index i)
    (ν : Fin m ≃ Fibre (Mor.ofConfig d).index i) (hμ : ∀ a, (μ a).1 = (ν a).1.succ)
    (X : Fin (r + 2) → A) :
    O.fuseHom X ≫ coordProj κ d ν ((DiscTuple.merge A r).obj X) =
      coordProj κ (compConfig (DiscConfiguration.pair r) d) μ X ≫
        Elements.lift (K.one.map (((coordOps σ n).fuseAt d X).hom i)) := by
  have h₀ : ∀ a, ∃ j : Fin r, (ν a).1 = j.succ := fun a =>
    Fin.exists_succ_eq.2 (fun e => h (e ▸ (ν a).2)) |>.imp fun _ => Eq.symm
  have hX : (fun a => X (μ a).1) = fun a => (DiscTuple.merge A r).obj X (ν a).1 :=
    funext fun a => by
      obtain ⟨j, hj⟩ := h₀ a
      rw [hμ a, hj]
      rfl
  refine comp_glue (W := Elements.lift ((K.mult m).map (eqToHom hX))) ?_
    ((toElements_comp _ _).symm.trans ((congrArg O.toElements
      (comp_inv_of_square _ _ (coordTo_fuse_of_ne κ d h μ ν hμ X hX))).symm.trans
        (O.toElements_cast (subConfig_pair_of_ne d μ ν h hμ) hX _)))
  rw [K.sel_comp_lift_eqToHom]
  refine K.hom_ext_πTo fun a => ?_
  obtain ⟨j, hj⟩ := h₀ a
  rw [Category.assoc, K.sel_πTo, K.sel_πTo]
  have key : ∀ (p : Fin (r + 1)) (q : Fin (r + 2)) {c : A}
      (hc : (DiscTuple.merge A r).obj X p = c) (hq : X q = c), p = j.succ → q = p.succ →
      O.fuseHom X ≫ K.πTo _ p hc = K.πTo X q hq := by
    rintro p q c hc hq rfl rfl
    exact O.fuseHom_πTo_succ X j hc
  exact key _ _ _ _ hj (hμ a)

/-- In the disc of the forgotten disc, forgetting is read by the unit. -/
theorem dropHom_coordProj (d : DiscConfiguration (r + 1) n) {i : Fin n}
    (h : (Mor.ofConfig d).index 0 = some i)
    (ν : Fin s ≃ {j : Fin r // (Mor.ofConfig d).index j.succ = some i}) (X : Fin r → A) :
    O.dropHom X ≫ coordProj κ d (firstNumbering r (Mor.ofConfig d).index i h ν)
        ((DiscTuple.addUnit A r).obj X) =
      coordProj κ (compConfig (DiscConfiguration.drop r) d)
          (dropNumbering r (Mor.ofConfig d).index i ν) X ≫
        Elements.lift (K.one.map (((coordOps σ n).unitAt d X).hom i)) := by
  let ν₁ := firstNumbering r (Mor.ofConfig d).index i h ν
  let ν₂ := dropNumbering r (Mor.ofConfig d).index i ν
  have hX : (DiscTuple.addUnit A s).obj (fun a => X (ν₂ a).1) =
      fun a => (DiscTuple.addUnit A r).obj X (ν₁ a).1 := funext (Fin.cases rfl fun _ => rfl)
  let Y : Fin s → A := fun a => X (ν₂ a).1
  refine comp_glue (W := O.dropTo Y _ hX) ?_
    ((toElements_comp _ _).symm.trans ((congrArg O.toElements
      ((comp_inv_of_square _ _ (coordTo_unit κ d h ν X hX)).symm.trans rfl)).trans
        ((((O.reads_cast (subConfig_drop d h ν) rfl).trans ((O.reads_unit _ Y).trans
          (O.reads_cast rfl hX))) _ _).trans (congrArg (· ≫ _) ?_))))
  · refine K.hom_ext_πTo (Fin.cases ?_ fun a => ?_)
    · rw [Category.assoc, Category.assoc, K.sel_πTo, O.dropTo_πTo_zero]
      exact (O.dropHom_πTo_zero X _).trans (O.sel_unitAt _ X Y _ _).symm
    · rw [Category.assoc, Category.assoc, K.sel_πTo, O.dropTo_πTo_succ]
      exact (O.dropHom_πTo_succ X (ν a).1 _).trans (K.sel_πTo (σ := fun a => (ν₂ a).1)
        (Subtype.val_injective.comp ν₂.injective) X Y (fun _ => rfl) a _).symm
  · refine (congrArg (· ≫ _) (K.lift_eqToHom_refl Y)).trans ((Category.id_comp _).trans ?_)
    exact congrArg (· ≫ _) (O.dropTo_rfl Y)

/-- Away from the disc of the forgotten disc, forgetting keeps the coordinate. -/
theorem dropHom_coordProj_of_ne (d : DiscConfiguration (r + 1) n) {i : Fin n}
    (h : ¬(Mor.ofConfig d).index 0 = some i)
    (μ : Fin m ≃ Fibre (Mor.ofConfig (compConfig (DiscConfiguration.drop r) d)).index i)
    (ν : Fin m ≃ Fibre (Mor.ofConfig d).index i) (hμ : ∀ a, (μ a).1.succ = (ν a).1)
    (X : Fin r → A) :
    O.dropHom X ≫ coordProj κ d ν ((DiscTuple.addUnit A r).obj X) =
      coordProj κ (compConfig (DiscConfiguration.drop r) d) μ X ≫
        Elements.lift (K.one.map (((coordOps σ n).unitAt d X).hom i)) := by
  have hX : (fun a => X (μ a).1) = fun a => (DiscTuple.addUnit A r).obj X (ν a).1 :=
    funext fun a => by
      rw [← hμ a]
      rfl
  refine comp_glue (W := Elements.lift ((K.mult m).map (eqToHom hX))) ?_
    ((toElements_comp _ _).symm.trans ((congrArg O.toElements
      (comp_inv_of_square _ _ (coordTo_unit_of_ne κ d h μ ν hμ X hX))).symm.trans
        (O.toElements_cast (subConfig_drop_of_ne d μ ν hμ) hX _)))
  rw [K.sel_comp_lift_eqToHom]
  refine K.hom_ext_πTo fun a => ?_
  rw [Category.assoc, K.sel_πTo, K.sel_πTo]
  have key : ∀ (p : Fin (r + 1)) (q : Fin r) {c : A}
      (hc : (DiscTuple.addUnit A r).obj X p = c) (hq : X q = c), p = q.succ →
      O.dropHom X ≫ K.πTo _ p hc = K.πTo X q hq := by
    rintro p q c hc hq rfl
    exact O.dropHom_πTo_succ X q hc
  exact key _ _ _ _ (hμ a).symm

end PlaneMultiplication

end FactorizationHomology.Bridge

end
