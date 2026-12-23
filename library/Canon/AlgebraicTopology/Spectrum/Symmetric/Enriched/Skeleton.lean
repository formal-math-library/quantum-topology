import Canon.AlgebraicTopology.Spectrum.Symmetric.Enriched.SmashProduct
import Canon.AlgebraicTopology.Spectrum.Symmetric.SuspensionSpectrum
import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Subfunctor.Image

universe v u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial ZeroObject

namespace SSet.SymmetricSpectrum

def sphereLevelTruncation (keep : ℕ → Prop) (n : ℕ) : (sphereLevel.{u} n).Subcomplex where
  obj _ := {x | keep n ∨ x = none}
  map _ := by
    rintro x (h | rfl)
    exacts [Or.inl h, Or.inr rfl]

noncomputable def sphereTruncation (keep : ℕ → Prop) (hkeep : ∀ n, keep n → keep (n + 1)) :
    SymmetricSpectrum.{u} :=
  let T := sphereLevelTruncation.{u} keep
  have hext {n : ℕ} {Y : SSet.{u}} (a b : Y ⟶ (T n).toSSet)
      (h : ∀ k y, (a.app k y).1 = (b.app k y).1) : a = b :=
    NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun y => Subtype.ext (h k y))
  let ρ (n : ℕ) (γ : Equiv.Perm (Fin n)) : (T n).toSSet ⟶ (T n).toSSet :=
    Subfunctor.lift ((T n).ι ≫ sphereLevelPerm n γ) (by
      rintro k _ ⟨⟨x, hx | rfl⟩, rfl⟩
      exacts [Or.inl hx, Or.inr rfl])
  let σ' (n : ℕ) : (T n).toSSet ⊗ Δ[1] ⟶ (T (n + 1)).toSSet :=
    Subfunctor.lift (((T n).ι ▷ Δ[1]) ≫ sphereLevelσ n) (by
      rintro k _ ⟨⟨⟨x, hx | rfl⟩, t⟩, rfl⟩
      exacts [Or.inl (hkeep n hx), Or.inr rfl])
  { X n := (T n).toSSet
    base n := Subfunctor.lift (sphereSpectrum.base n) (by rintro k _ ⟨_, rfl⟩; exact Or.inr rfl)
    act n :=
      { toFun γ := ⟨ρ n γ, ρ n γ⁻¹,
          hext _ _ fun k x => congrArg (fun g => g.app k x.1) (sphereLevelAction n γ).hom_inv_id,
          hext _ _ fun k x => congrArg (fun g => g.app k x.1) (sphereLevelAction n γ).inv_hom_id⟩
        map_one' := Iso.ext (hext _ _ fun k x =>
          congrArg (fun g => g.app k x.1) (congrArg Iso.hom (map_one (sphereLevelAction n))))
        map_mul' γ δ := Iso.ext (hext _ _ fun k x =>
          congrArg (fun g => g.app k x.1) (congrArg Iso.hom (map_mul (sphereLevelAction n) γ δ))) }
    act_base _ _ := rfl
    σ := σ'
    σ_base _ := rfl
    σ_boundary n := hext _ _ fun k p =>
      congrArg (fun g => g.app k (p.1.1, p.2)) (sphereSpectrum.σ_boundary n)
    equivariant n m γ τ k x v := by
      have key : ∀ m (x : (T n).toSSet.obj k) v, (iterStructureMap σ' n k m x v).1 =
          iterStructureMap sphereLevelσ n k m x.1 v := by
        intro m
        induction m with
        | zero => intro x v; rfl
        | succ m ih => intro x v; exact congrArg (fun y => (sphereLevelσ (n + m)).app k
            (y, v (Fin.last m))) (ih x (Fin.init v))
      exact Subtype.ext ((key m _ _).trans ((sphereSpectrum.equivariant n m γ τ k x.1 v).trans
        (congrArg ((sphereLevelAction (n + m) _).hom.app k) (key m x v).symm))) }

noncomputable def sphereTruncationι (keep : ℕ → Prop) (hkeep : ∀ n, keep n → keep (n + 1)) :
    sphereTruncation.{u} keep hkeep ⟶ sphereSpectrum :=
  show Hom _ _ from ⟨fun n => (sphereLevelTruncation keep n).ι, fun _ => rfl, fun _ _ => rfl,
    fun _ => rfl⟩

noncomputable def barSphere : SymmetricSpectrum.{u} :=
  sphereTruncation (fun n => n ≠ 0) fun n _ => n.succ_ne_zero

noncomputable def barSphereι : barSphere.{u} ⟶ sphereSpectrum := sphereTruncationι _ _

noncomputable def truncatedSphere (k : ℕ) : SymmetricSpectrum.{u} :=
  sphereTruncation (fun n => k ≤ n) fun _ h => Nat.le_succ_of_le h

end SSet.SymmetricSpectrum

namespace CategoryTheory.SimplicialCategory.SymmetricSpectrum

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] [HasZeroMorphisms C]

def Bimorphism.precompRight {X Z : SymmetricSpectrum C} {A B : SSet.SymmetricSpectrum.{v}}
    (β : Bimorphism X B Z) (g : A ⟶ B) : Bimorphism X A Z where
  b p q k h := SSet.SymmetricSpectrum.Hom.app g q ≫ β.b p q k h
  base p q k h := by rw [← Category.assoc, SSet.SymmetricSpectrum.Hom.base g q, β.base]
  equivariant p q k h γ τ j a := (congrArg (fun x => (toLevel C j).map (X.act p γ).hom ≫
      levelHom (C := C) ((β.b p q k h).app j x))
      (congrArg (fun φ => φ.app j a) (SSet.SymmetricSpectrum.Hom.act g q τ))).trans
    (β.equivariant p q k h γ τ j _)
  σ_right p q j a t := (congrArg
      (fun x => levelHom (C := C) ((β.b p (q + 1) (p + q + 1) rfl).app j x))
      (congrArg (fun φ => φ.app j ⟨a, t⟩) (SSet.SymmetricSpectrum.Hom.σ g q))).trans
    (β.σ_right p q j _ t)
  σ_left p q j a t := β.σ_left p q j _ t

def barLatchingObject {X : SymmetricSpectrum C}
    (P : SmashProduct X SSet.SymmetricSpectrum.barSphere) (n : ℕ) : Action C (Equiv.Perm (Fin n)) :=
  (ev C n).obj P.pt

variable [PointedSimplicialCategory C]

omit [HasZeroMorphisms C] in
private theorem subsingleton_hom_obj_of_isZero {Z : C} (hZ : IsZero Z) (Y : C)
    (k : SimplexCategoryᵒᵖ) : Subsingleton ((Z ⟶[SSet.{v}] Y).obj k) := by
  obtain ⟨P⟩ := EnrichedCategory.Cotensored.nonempty_cotensor (V := SSet.{v})
    (SSet.stdSimplex.obj k.unop) Y
  have : Subsingleton (Z ⟶ P.obj) := ⟨fun _ _ => hZ.eq_of_src _ _⟩
  have h : Subsingleton
      (𝟙_ SSet.{v} ⟶ (ihom (SSet.stdSimplex.obj k.unop)).obj (Z ⟶[SSet.{v}] Y)) :=
    ((Iso.refl _).homCongr (P.homIso Z) |>.symm.trans (eHomEquiv SSet.{v}).symm).subsingleton
  exact ((SSet.yonedaEquiv.symm.trans ((ρ_ _).homCongr (Iso.refl _)).symm).trans
    ((ihom.adjunction (SSet.stdSimplex.obj k.unop)).homEquiv _ _)).subsingleton

omit [HasZeroMorphisms C] in
private theorem subsingleton_hom_obj_to_isZero (Y : C) {Z : C} (hZ : IsZero Z)
    (k : SimplexCategoryᵒᵖ) : Subsingleton ((Y ⟶[SSet.{v}] Z).obj k) := by
  obtain ⟨T⟩ := EnrichedCategory.Tensored.nonempty_tensor (V := SSet.{v})
    (SSet.stdSimplex.obj k.unop) Y
  have : Subsingleton (T.obj ⟶ Z) := ⟨fun _ _ => hZ.eq_of_tgt _ _⟩
  have h : Subsingleton
      (𝟙_ SSet.{v} ⟶ (ihom (SSet.stdSimplex.obj k.unop)).obj (Y ⟶[SSet.{v}] Z)) :=
    ((Iso.refl _).homCongr (T.homIso Z) |>.symm.trans (eHomEquiv SSet.{v}).symm).subsingleton
  exact ((SSet.yonedaEquiv.symm.trans ((ρ_ _).homCongr (Iso.refl _)).symm).trans
    ((ihom.adjunction (SSet.stdSimplex.obj k.unop)).homEquiv _ _)).subsingleton

private theorem comp_toLevel_zero {X Y W : C} {k : SimplexCategoryᵒᵖ}
    (f : Quiver.Hom (V := EnrichedLevel C k) X Y) :
    f ≫ (toLevel C k).map (0 : Y ⟶ W) = (toLevel C k).map (0 : X ⟶ W) := by
  have := subsingleton_hom_obj_to_isZero (C := C) X (isZero_zero C) k
  rw [← zero_comp (X := Y) (f := (0 : (0 : C) ⟶ W)), ← zero_comp (X := X) (f := (0 : (0 : C) ⟶ W)),
    (toLevel C k).map_comp, (toLevel C k).map_comp]
  exact (Category.assoc (obj := EnrichedLevel C k) _ _ _).symm.trans
    (congrArg (· ≫ (toLevel C k).map (0 : (0 : C) ⟶ W)) (@Subsingleton.elim _ this _ _))

private theorem toLevel_zero_comp {X Y W : C} {k : SimplexCategoryᵒᵖ}
    (f : Quiver.Hom (V := EnrichedLevel C k) Y W) :
    (toLevel C k).map (0 : X ⟶ Y) ≫ f = (toLevel C k).map (0 : X ⟶ W) := by
  have := subsingleton_hom_obj_of_isZero (C := C) (isZero_zero C) W k
  rw [← comp_zero (X := X) (f := (0 : X ⟶ (0 : C))), ← comp_zero (X := X) (Z := W)
    (f := (0 : X ⟶ (0 : C))), (toLevel C k).map_comp, (toLevel C k).map_comp]
  exact (Category.assoc (obj := EnrichedLevel C k) _ _ _).trans
    (congrArg ((toLevel C k).map (0 : X ⟶ (0 : C)) ≫ ·) (@Subsingleton.elim _ this _ _))

omit [HasZeroMorphisms C] [PointedSimplicialCategory C] in
private theorem toLevel_map_naturality {x y : C} (g : x ⟶ y) {j j' : SimplexCategoryᵒᵖ}
    (θ : j ⟶ j') : (x ⟶[SSet.{v}] y).map θ ((toLevel C j).map g) = (toLevel C j').map g :=
  (NatTrans.naturality_apply (eHomEquiv SSet.{v} g) θ PUnit.unit).symm

omit [PointedSimplicialCategory C] in
private theorem levelMap_iterStructureMap (X : SymmetricSpectrum C) (p : ℕ)
    {j j' : SimplexCategoryᵒᵖ} (θ : j ⟶ j') : ∀ q (v : Fin q → (Δ[1] : SSet.{v}).obj j),
    (X.X p ⟶[SSet.{v}] X.X (p + q)).map θ (iterStructureMap X.σ p j q v) =
      iterStructureMap X.σ p j' q (fun i => (Δ[1] : SSet.{v}).map θ (v i)) := by
  intro q
  induction q with
  | zero => exact fun _ => (levelMap C θ).map_id _
  | succ q ih =>
    intro v
    refine ((levelMap C θ).map_comp _ _).trans ?_
    rw [show (levelMap C θ).map (iterStructureMap X.σ p j q (Fin.init v)) = _ from ih (Fin.init v)]
    exact congrArg (iterStructureMap X.σ p j' q _ ≫ ·)
      (NatTrans.naturality_apply (X.σ (p + q)) θ (v (Fin.last q))).symm

omit [PointedSimplicialCategory C] in
private theorem σ_eq_zero (X : SymmetricSpectrum C) (n : ℕ) {j : SimplexCategoryᵒᵖ}
    (t : (Δ[1] : SSet.{v}).obj j) (ht : ¬ SSet.CubeInterior j t) :
    levelHom (C := C) ((X.σ n).app j t) = (toLevel C j).map 0 :=
  congrArg (fun g => g.app j ⟨t, not_not.1 ht⟩) (X.σ_boundary n)

private theorem iterStructureMap_eq_zero (X : SymmetricSpectrum C) (p : ℕ)
    {j : SimplexCategoryᵒᵖ} : ∀ q (v : Fin q → (Δ[1] : SSet.{v}).obj j) (i : Fin q),
    ¬ SSet.CubeInterior j (v i) → iterStructureMap X.σ p j q v = (toLevel C j).map 0 := by
  intro q
  induction q with
  | zero => exact fun _ i => i.elim0
  | succ q ih =>
    intro v i hi
    change iterStructureMap X.σ p j q (Fin.init v) ≫ levelHom ((X.σ (p + q)).app j _) = _
    induction i using Fin.lastCases with
    | last => rw [σ_eq_zero X _ _ hi]; exact comp_toLevel_zero (C := C) _
    | cast i =>
      rw [ih (Fin.init v) i hi]
      exact toLevel_zero_comp (C := C) _

omit [PointedSimplicialCategory C] in
private theorem iterStructureMap_snoc (X : SymmetricSpectrum C) (p q : ℕ)
    {j : SimplexCategoryᵒᵖ} (v : Fin q → (Δ[1] : SSet.{v}).obj j) (t : (Δ[1] : SSet.{v}).obj j) :
    iterStructureMap X.σ p j (q + 1) (Fin.snoc (α := fun _ => _) v t) =
      iterStructureMap X.σ p j q v ≫ levelHom ((X.σ (p + q)).app j t) := by
  change iterStructureMap X.σ p j q (Fin.init (Fin.snoc (α := fun _ => _) v t)) ≫
    levelHom ((X.σ (p + q)).app j (Fin.snoc (α := fun _ => _) v t (Fin.last q))) = _
  rw [Fin.init_snoc, Fin.snoc_last]

omit [PointedSimplicialCategory C] in
private theorem eqToHom_σ (X : SymmetricSpectrum C) {a b : ℕ} (h : a = b) {j : SimplexCategoryᵒᵖ}
    (s : (Δ[1] : SSet.{v}).obj j) :
    (toLevel C j).map (eqToHom (congrArg X.X h)) ≫ levelHom (C := C) ((X.σ b).app j s) =
      levelHom (C := C) ((X.σ a).app j s) ≫
        (toLevel C j).map (eqToHom (congrArg X.X (congrArg (· + 1) h))) := by
  subst h
  rw [eqToHom_refl, eqToHom_refl, (toLevel C j).map_id, (toLevel C j).map_id]
  exact (Category.id_comp (obj := EnrichedLevel C j) _).trans
    (Category.comp_id (obj := EnrichedLevel C j) _).symm

omit [PointedSimplicialCategory C] in
private theorem iterStructureMap_cons (X : SymmetricSpectrum C) (p : ℕ) {j : SimplexCategoryᵒᵖ}
    (t : (Δ[1] : SSet.{v}).obj j) : ∀ q (v : Fin q → (Δ[1] : SSet.{v}).obj j),
    iterStructureMap X.σ p j (q + 1) (Fin.cons (α := fun _ => _) t v) =
      levelHom (C := C) ((X.σ p).app j t) ≫ iterStructureMap X.σ (p + 1) j q v ≫
        (toLevel C j).map (eqToHom (congrArg X.X (Nat.add_right_comm p 1 q))) := by
  intro q
  induction q with
  | zero =>
    intro v
    rw [eqToHom_refl, (toLevel C j).map_id]
    refine (Category.id_comp (obj := EnrichedLevel C j) _).trans ?_
    exact (Category.comp_id (obj := EnrichedLevel C j) _).symm.trans
      (congrArg (levelHom (C := C) ((X.σ p).app j t) ≫ ·)
        (Category.id_comp (obj := EnrichedLevel C j) _).symm)
  | succ q ih =>
    intro v
    change iterStructureMap X.σ p j (q + 1) (Fin.init (Fin.cons (α := fun _ => _) t v)) ≫
      levelHom (C := C) ((X.σ (p + (q + 1))).app j
        (Fin.cons (α := fun _ => _) t v (Fin.last q).succ)) = _
    rw [Fin.cons_succ, show Fin.init (Fin.cons (α := fun _ => _) t v) =
      Fin.cons (α := fun _ => _) t (Fin.init v) from funext fun i => by
        induction i using Fin.cases with
        | zero => rfl
        | succ i => exact Fin.cons_succ (α := fun _ => _) t v i.castSucc]
    rw [ih (Fin.init v)]
    exact (Category.assoc (obj := EnrichedLevel C j) _ _ _).trans
      (congrArg (levelHom (C := C) ((X.σ p).app j t) ≫ ·)
        ((Category.assoc (obj := EnrichedLevel C j) _ _ _).trans
          ((congrArg (iterStructureMap X.σ (p + 1) j q (Fin.init v) ≫ ·)
            (eqToHom_σ X (Nat.add_right_comm p 1 q) _)).trans
            (Category.assoc (obj := EnrichedLevel C j) _ _ _).symm)))

private theorem blockShuffleTo_val (a b k : ℕ) (h : a + b = k) (i : Fin k) :
    (Equiv.Perm.blockShuffleTo a b k h i : ℕ) = if (i : ℕ) < a then i + b else i - a := by
  obtain ⟨i, hi⟩ := i
  simp only [Equiv.Perm.blockShuffleTo, Equiv.permCongr_apply, finCongr_apply, finCongr_symm,
    Fin.val_cast, Equiv.Perm.blockShuffle, Equiv.trans_apply, Fin.cast_mk]
  split_ifs with h'
  · rw [finAddFlip_apply_mk_left h']; exact Nat.add_comm b i
  · rw [finAddFlip_apply_mk_right (not_lt.1 h') (by omega)]

private theorem cons_blockShuffleTo {α : Type*} {q : ℕ} (t : α) (v : Fin q → α) :
    (fun i => Fin.cons (α := fun _ => α) t v
      ((Equiv.Perm.blockShuffleTo 1 q (q + 1) (Nat.add_comm 1 q)).symm i)) =
      Fin.snoc (α := fun _ => α) v t := by
  have key : ∀ i, Fin.cons (α := fun _ => α) t v i =
      Fin.snoc (α := fun _ => α) v t
        (Equiv.Perm.blockShuffleTo 1 q (q + 1) (Nat.add_comm 1 q) i) := by
    intro i
    induction i using Fin.cases with
    | zero =>
      rw [Fin.cons_zero, show Equiv.Perm.blockShuffleTo 1 q (q + 1) (Nat.add_comm 1 q) 0 =
        Fin.last q from Fin.ext (by
          rw [blockShuffleTo_val]
          simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Order.lt_one_iff, ↓reduceIte, zero_add,
            Fin.val_last]), Fin.snoc_last]
    | succ b =>
      rw [Fin.cons_succ, show Equiv.Perm.blockShuffleTo 1 q (q + 1) (Nat.add_comm 1 q) b.succ =
        b.castSucc from Fin.ext (by
          rw [blockShuffleTo_val]
          simp only [Fin.val_succ, Order.lt_one_iff, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            ↓reduceIte, add_tsub_cancel_right, Fin.val_castSucc]), Fin.snoc_castSucc]
  funext i
  rw [key, Equiv.apply_symm_apply]

noncomputable def Bimorphism.unitLevel (X : SymmetricSpectrum C) (p q : ℕ) (j : SimplexCategoryᵒᵖ) :
    Option (SSet.OpenCube.{v} q j) → (X.X p ⟶[SSet.{v}] X.X (p + q)).obj j :=
  fun x => x.elim ((toLevel C j).map 0) fun v => iterStructureMap X.σ p j q v.1

omit [PointedSimplicialCategory C] in
private theorem unitLevel_none (X : SymmetricSpectrum C) (p q : ℕ) (j : SimplexCategoryᵒᵖ) :
    Bimorphism.unitLevel X p q j none = (toLevel C j).map 0 := rfl

omit [PointedSimplicialCategory C] in
private theorem unitLevel_some (X : SymmetricSpectrum C) (p q : ℕ) {j : SimplexCategoryᵒᵖ}
    (v : SSet.OpenCube.{v} q j) :
    Bimorphism.unitLevel X p q j (some v) = iterStructureMap X.σ p j q v.1 :=
  rfl

noncomputable def Bimorphism.unitMap (X : SymmetricSpectrum C) (p q : ℕ) :
    SSet.sphereLevel.{v} q ⟶ (X.X p ⟶[SSet.{v}] X.X (p + q)) where
  app j := TypeCat.ofHom (Bimorphism.unitLevel X p q j)
  naturality j j' θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    change Bimorphism.unitLevel X p q j'
        (SSet.OpenCube.lift (fun v i => (Δ[1] : SSet.{v}).map θ (v i)) x) =
      (X.X p ⟶[SSet.{v}] X.X (p + q)).map θ (Bimorphism.unitLevel X p q j x)
    cases x with
    | none => exact (toLevel_map_naturality _ θ).symm
    | some v =>
      change Bimorphism.unitLevel X p q j' (SSet.OpenCube.normalize _) = _
      rw [unitLevel_some, levelMap_iterStructureMap]
      by_cases h : ∀ i, SSet.CubeInterior j' ((Δ[1] : SSet.{v}).map θ (v.1 i))
      · rw [SSet.OpenCube.normalize, dif_pos h]
        rfl
      · rw [SSet.OpenCube.normalize, dif_neg h]
        obtain ⟨i, hi⟩ := not_forall.1 h
        exact (iterStructureMap_eq_zero X p q _ i hi).symm

noncomputable def Bimorphism.unitMapTo (X : SymmetricSpectrum C) (p q k : ℕ) (h : p + q = k) :
    SSet.sphereLevel.{v} q ⟶ (X.X p ⟶[SSet.{v}] X.X k) :=
  h ▸ Bimorphism.unitMap X p q

private theorem levelHom_unitMapTo (X : SymmetricSpectrum C) (p q k : ℕ) (h : p + q = k)
    {j : SimplexCategoryᵒᵖ} (a : Option (SSet.OpenCube.{v} q j)) :
    levelHom (C := C) ((Bimorphism.unitMapTo X p q k h).app j a) =
      levelHom (C := C) (Bimorphism.unitLevel X p q j a) ≫
        (toLevel C j).map (eqToHom (congrArg X.X h)) := by
  subst h
  exact (Category.comp_id (obj := EnrichedLevel C j) _).symm.trans
    (congrArg (_ ≫ ·) ((toLevel C j).map_id _).symm)

private theorem unitLevel_perm (X : SymmetricSpectrum C) (p q : ℕ) (γ : Equiv.Perm (Fin p))
    (τ : Equiv.Perm (Fin q)) {j : SimplexCategoryᵒᵖ} (a : Option (SSet.OpenCube.{v} q j)) :
    (toLevel C j).map (X.act p γ).hom ≫ levelHom (C := C)
        (Bimorphism.unitLevel X p q j (SSet.OpenCube.lift (fun v i => v (τ.symm i)) a)) =
      levelHom (C := C) (Bimorphism.unitLevel X p q j a) ≫
        (toLevel C j).map (X.act (p + q) (Equiv.Perm.blockSum p q (γ, τ))).hom := by
  cases a with
  | none =>
    rw [show SSet.OpenCube.lift (fun v i => v (τ.symm i)) (none : Option (SSet.OpenCube.{v} q j)) =
      none from rfl, unitLevel_none]
    exact (comp_toLevel_zero (C := C) _).trans (toLevel_zero_comp (C := C) _).symm
  | some v =>
    change _ ≫ levelHom (C := C) (Bimorphism.unitLevel X p q j (SSet.OpenCube.normalize _)) = _
    rw [SSet.OpenCube.normalize, dif_pos (fun i => v.2 (τ.symm i))]
    exact X.equivariant p q γ τ j v.1

private theorem unitLevel_snoc (X : SymmetricSpectrum C) (p q : ℕ) {j : SimplexCategoryᵒᵖ}
    (a : Option (SSet.OpenCube.{v} q j)) (t : (Δ[1] : SSet.{v}).obj j) :
    levelHom (C := C) (Bimorphism.unitLevel X p (q + 1) j
        (SSet.OpenCube.lift (fun v => Fin.snoc (α := fun _ => _) v t) a)) =
      levelHom (C := C) (Bimorphism.unitLevel X p q j a) ≫
        levelHom (C := C) ((X.σ (p + q)).app j t) := by
  cases a with
  | none =>
    rw [show SSet.OpenCube.lift (fun v => Fin.snoc (α := fun _ => _) v t)
      (none : Option (SSet.OpenCube.{v} q j)) = none from rfl, unitLevel_none, unitLevel_none]
    exact (toLevel_zero_comp (C := C) _).symm
  | some v =>
    change levelHom (C := C) (Bimorphism.unitLevel X p (q + 1) j (SSet.OpenCube.normalize _)) =
      iterStructureMap X.σ p j q v.1 ≫ _
    rw [← iterStructureMap_snoc]
    by_cases h : ∀ i, SSet.CubeInterior j (Fin.snoc (α := fun _ => _) v.1 t i)
    · rw [SSet.OpenCube.normalize, dif_pos h]
      rfl
    · rw [SSet.OpenCube.normalize, dif_neg h]
      obtain ⟨i, hi⟩ := not_forall.1 h
      exact (iterStructureMap_eq_zero X p (q + 1) _ i hi).symm

private theorem unitLevel_σ_left (X : SymmetricSpectrum C) (p q : ℕ) {j : SimplexCategoryᵒᵖ}
    (a : Option (SSet.OpenCube.{v} q j)) (t : (Δ[1] : SSet.{v}).obj j) :
    levelHom (C := C) (Bimorphism.unitLevel X p q j a) ≫ levelHom (C := C) ((X.σ (p + q)).app j t) =
      levelHom (C := C) ((X.σ p).app j t) ≫
        (levelHom (C := C) (Bimorphism.unitLevel X (p + 1) q j a) ≫
          (toLevel C j).map (eqToHom (congrArg X.X (Nat.add_right_comm p 1 q)))) ≫
          (toLevel C j).map (X.act (p + q + 1) (Equiv.Perm.blockSum p (q + 1)
            (1, Equiv.Perm.blockShuffleTo 1 q (q + 1) (Nat.add_comm 1 q)))).hom := by
  cases a with
  | none =>
    rw [unitLevel_none, unitLevel_none]
    exact (toLevel_zero_comp (C := C) _).trans
      ((congrArg (levelHom (C := C) ((X.σ p).app j t) ≫ ·)
        ((Category.assoc (obj := EnrichedLevel C j) _ _ _).trans
          (toLevel_zero_comp (C := C) _))).trans (comp_toLevel_zero (C := C) _)).symm
  | some v =>
    rw [unitLevel_some, unitLevel_some, ← iterStructureMap_snoc, ← cons_blockShuffleTo t v.1]
    have e := X.equivariant p (q + 1) 1
      (Equiv.Perm.blockShuffleTo 1 q (q + 1) (Nat.add_comm 1 q)) j (Fin.cons t v.1)
    rw [show (X.act p 1).hom = 𝟙 _ from congrArg Iso.hom (map_one (X.act p)),
      (toLevel C j).map_id] at e
    rw [(Category.id_comp (obj := EnrichedLevel C j) _).symm.trans e, iterStructureMap_cons]
    exact Category.assoc (obj := EnrichedLevel C j) _ _ _

noncomputable def Bimorphism.unit (X : SymmetricSpectrum C) :
    Bimorphism X SSet.SymmetricSpectrum.sphereSpectrum.{v} X where
  b p q k h := Bimorphism.unitMapTo X p q k h
  base p q k h := by
    subst h
    exact NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  equivariant p q k h γ τ j a := by
    subst h
    rw [show (finCongr (rfl : p + q = p + q)).permCongr (Equiv.Perm.blockSum p q (γ, τ)) =
      Equiv.Perm.blockSum p q (γ, τ) from Equiv.ext fun _ => rfl]
    exact unitLevel_perm X p q γ τ a
  σ_right p q j a t := unitLevel_snoc X p q a t
  σ_left p q j a t := (unitLevel_σ_left X p q a t).trans
    (congrArg (levelHom (C := C) ((X.σ p).app j t) ≫ ·)
      (congrArg (· ≫ (toLevel C j).map (X.act (p + q + 1) (Equiv.Perm.blockSum p (q + 1)
        (1, Equiv.Perm.blockShuffleTo 1 q (q + 1) (Nat.add_comm 1 q)))).hom)
        (levelHom_unitMapTo X (p + 1) q _ (Nat.add_right_comm p 1 q) a).symm))

noncomputable def barLatchingMap {X : SymmetricSpectrum C}
    (P : SmashProduct X SSet.SymmetricSpectrum.barSphere) (n : ℕ) :
    barLatchingObject P n ⟶ (ev C n).obj X :=
  (ev C n).map (P.universal X ((Bimorphism.unit X).precompRight
    SSet.SymmetricSpectrum.barSphereι)).exists.choose

variable (C) in
noncomputable def trivial : SymmetricSpectrum C where
  X _ := 0
  act _ := 1
  σ _ := toUnit _ ≫ eHomEquiv SSet.{v} 0
  σ_boundary _ := by rw [← Category.assoc, comp_toUnit]
  equivariant _ _ _ _ k _ :=
    @Subsingleton.elim _ (subsingleton_hom_obj_of_isZero (isZero_zero C) _ k) _ _

noncomputable def fromTrivial (X : SymmetricSpectrum C) : trivial C ⟶ X :=
  show Hom _ _ from ⟨fun _ => 0, fun _ _ => by rw [comp_zero, zero_comp], fun n =>
    NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun _ =>
      (subsingleton_hom_obj_of_isZero (isZero_zero C) (X.X (n + 1)) k).elim _ _)⟩

variable [HasPushouts (SymmetricSpectrum C)] [∀ k, (ev C k).IsRightAdjoint]

noncomputable def relativeSkeletonAux {A X : SymmetricSpectrum C} (f : A ⟶ X) (k : ℕ) :
    Σ F : SymmetricSpectrum C, F ⟶ X :=
  match k with
  | 0 => ⟨A, f⟩
  | k + 1 =>
    ⟨pushout ((semifree C k).map ((ev C k).map (relativeSkeletonAux f k).2))
        ((Adjunction.ofIsRightAdjoint (ev C k)).counit.app (relativeSkeletonAux f k).1),
      pushout.desc ((Adjunction.ofIsRightAdjoint (ev C k)).counit.app X) (relativeSkeletonAux f k).2
        ((Adjunction.ofIsRightAdjoint (ev C k)).counit.naturality (relativeSkeletonAux f k).2)⟩

noncomputable def relativeSkeleton {A X : SymmetricSpectrum C} (f : A ⟶ X) (m : ℕ) :
    SymmetricSpectrum C :=
  (relativeSkeletonAux f (m + 1)).1

noncomputable def relativeSkeletonι {A X : SymmetricSpectrum C} (f : A ⟶ X) (m : ℕ) :
    relativeSkeleton f m ⟶ X :=
  (relativeSkeletonAux f (m + 1)).2

noncomputable def relativeSkeletonMap {A X : SymmetricSpectrum C} (f : A ⟶ X) (m : ℕ) :
    (relativeSkeletonAux f m).1 ⟶ relativeSkeleton f m :=
  pushout.inr _ _

noncomputable def relativeLatchingObject {A X : SymmetricSpectrum C} (f : A ⟶ X) (m : ℕ) :
    Action C (Equiv.Perm (Fin m)) :=
  (ev C m).obj (relativeSkeletonAux f m).1

noncomputable def relativeLatchingMap {A X : SymmetricSpectrum C} (f : A ⟶ X) (m : ℕ) :
    relativeLatchingObject f m ⟶ (ev C m).obj X :=
  (ev C m).map (relativeSkeletonAux f m).2

noncomputable def skeletonAux (X : SymmetricSpectrum C) : ℕ → Σ F : SymmetricSpectrum C, F ⟶ X :=
  relativeSkeletonAux (fromTrivial X)

noncomputable def skeleton (X : SymmetricSpectrum C) (k : ℕ) : SymmetricSpectrum C :=
  (skeletonAux X (k + 1)).1

noncomputable def skeletonι (X : SymmetricSpectrum C) (k : ℕ) : skeleton X k ⟶ X :=
  (skeletonAux X (k + 1)).2

noncomputable def skeletonMap (X : SymmetricSpectrum C) (k : ℕ) :
    (skeletonAux X k).1 ⟶ skeleton X k :=
  pushout.inr _ _

noncomputable def latchingObject (X : SymmetricSpectrum C) (k : ℕ) :
    Action C (Equiv.Perm (Fin k)) :=
  (ev C k).obj (skeletonAux X k).1

noncomputable def latchingMap (X : SymmetricSpectrum C) (k : ℕ) :
    latchingObject X k ⟶ (ev C k).obj X :=
  (ev C k).map (skeletonAux X k).2

end CategoryTheory.SimplicialCategory.SymmetricSpectrum
