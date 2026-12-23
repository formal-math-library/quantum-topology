import Canon.AlgebraicTopology.Spectrum.Symmetric.SmashProduct
import Canon.AlgebraicTopology.Spectrum.Symmetric.StableModel
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
import Mathlib.CategoryTheory.Localization.Prod
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Basic


universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial

namespace HomotopicalAlgebra

structure DerivedSmashProduct {C D : Type*} [Category* C] [Category* D] (L : C ⥤ D)
    (W : MorphismProperty C) [W.ContainsIdentities] [L.IsLocalization W] (smash : C ⥤ C ⥤ C) where
  functor : D × D ⥤ D
  counit : L.prod L ⋙ functor ⟶ Functor.uncurry.obj smash ⋙ L
  isLeftDerivedFunctor : functor.IsLeftDerivedFunctor counit (W.prod W)

end HomotopicalAlgebra

namespace SSet.SymmetricSpectrum

/-- A *homotopy bimorphism* from `(X, Y)` to `Z`: equivariant based maps `b_{p,q} : X_p ∧ Y_q → Z_k`
for `p + q = k` that commute with the structure maps of `Y`, and based homotopies `H_{p,q}` in place
of the law for the structure maps of `X`. -/
structure HomotopyBimorphism (X Y Z : SymmetricSpectrum.{u}) where
  b : ∀ p q k, p + q = k → (X.X p ⊗ Y.X q ⟶ Z.X k)
  base_left : ∀ p q k h, (X.base p ▷ Y.X q) ≫ b p q k h = toUnit _ ≫ Z.base k
  base_right : ∀ p q k h, (X.X p ◁ Y.base q) ≫ b p q k h = toUnit _ ≫ Z.base k
  equivariant : ∀ p q k (h : p + q = k) γ τ, ((X.act p γ).hom ⊗ₘ (Y.act q τ).hom) ≫ b p q k h =
    b p q k h ≫ (Z.act k ((finCongr h).permCongr (Equiv.Perm.blockSum p q (γ, τ)))).hom
  σ_right : ∀ p q, (X.X p ◁ Y.σ q) ≫ b p (q + 1) (p + q + 1) rfl =
    (α_ _ _ _).inv ≫ (b p q (p + q) rfl ▷ Δ[1]) ≫ Z.σ (p + q)
  H : ∀ p q, ((X.X p ⊗ Y.X q) ⊗ Δ[1]) ⊗ Δ[1] ⟶ Z.X (p + q + 1)
  H_zero : ∀ p q, ι₀ ≫ H p q = (b p q (p + q) rfl ▷ Δ[1]) ≫ Z.σ (p + q)
  H_one : ∀ p q, ι₁ ≫ H p q = (α_ _ _ _).hom ≫ (X.X p ◁ lift (snd _ _) (fst _ _)) ≫
    (α_ _ _ _).inv ≫ (X.σ p ▷ Y.X q) ≫ b (p + 1) q (p + q + 1) (Nat.add_right_comm p 1 q) ≫
      (Z.act (p + q + 1) (Equiv.Perm.blockSum p (q + 1)
        (1, Equiv.Perm.blockShuffleTo 1 q (q + 1) (Nat.add_comm 1 q)))).hom
  H_base_left : ∀ p q, (((X.base p ▷ Y.X q) ▷ Δ[1]) ▷ Δ[1]) ≫ H p q = toUnit _ ≫ Z.base _
  H_base_right : ∀ p q, (((X.X p ◁ Y.base q) ▷ Δ[1]) ▷ Δ[1]) ≫ H p q = toUnit _ ≫ Z.base _
  H_boundary : ∀ p q, (((X.X p ⊗ Y.X q) ◁ (∂Δ[1]).ι) ▷ Δ[1]) ≫ H p q = toUnit _ ≫ Z.base _
  H_equivariant : ∀ p q γ τ, ((((X.act p γ).hom ⊗ₘ (Y.act q τ).hom) ▷ Δ[1]) ▷ Δ[1]) ≫ H p q =
    H p q ≫ (Z.act (p + q + 1) (Equiv.Perm.blockSum (p + q) 1
      (Equiv.Perm.blockSum p q (γ, τ), 1))).hom
  H_σ : ∀ p q, lift (lift (lift (fst _ _ ≫ fst _ _ ≫ fst _ _ ≫ fst _ _)
      (lift (fst _ _ ≫ fst _ _ ≫ fst _ _ ≫ snd _ _) (snd _ _) ≫ Y.σ q))
        (fst _ _ ≫ fst _ _ ≫ snd _ _)) (fst _ _ ≫ snd _ _) ≫ H p (q + 1) =
    (H p q ▷ Δ[1]) ≫ Z.σ (p + q + 1) ≫
      (Z.act (p + q + 1 + 1) (Equiv.swap ⟨p + q, by omega⟩ ⟨p + q + 1, by omega⟩)).hom

/-- The *homotopy smash product* `X ∧ʰ Y`: the symmetric spectrum with the universal homotopy
bimorphism from `(X, Y)`. So a homotopy coequalizer stands for the coequalizer of the two maps
`X_p ∧ S¹ ∧ Y_q → X ∧ Y` that defines the smash product.

It differs from the derived smash product, and the claim that `X ∧ʰ Y → X ∧ Y` is a stable
equivalence if `X` is flat and `Y` is level cofibrant, as we formalise it, fails for it. A homotopy moves one suspension
coordinate from `X` to `Y`, but nothing makes the different orders agree in which two of them can be
moved, so that `𝕊 ∧ʰ 𝕊` has a loop which does not bound. The derived smash product is
`HomotopicalAlgebra.DerivedSmashProduct`. -/
structure HomotopySmashProduct (X Y : SymmetricSpectrum.{u}) where
  obj : SymmetricSpectrum.{u}
  ι : HomotopyBimorphism X Y obj
  desc {Z : SymmetricSpectrum.{u}} : HomotopyBimorphism X Y Z → (obj ⟶ Z)
  fac_b {Z : SymmetricSpectrum.{u}} (c : HomotopyBimorphism X Y Z) (p q k : ℕ) (h : p + q = k) :
    ι.b p q k h ≫ Hom.app (desc c) k = c.b p q k h
  fac_H {Z : SymmetricSpectrum.{u}} (c : HomotopyBimorphism X Y Z) (p q : ℕ) :
    ι.H p q ≫ Hom.app (desc c) (p + q + 1) = c.H p q
  hom_ext {Z : SymmetricSpectrum.{u}} (f g : obj ⟶ Z)
    (hb : ∀ p q k h, ι.b p q k h ≫ Hom.app f k = ι.b p q k h ≫ Hom.app g k)
    (hH : ∀ p q, ι.H p q ≫ Hom.app f _ = ι.H p q ≫ Hom.app g _) : f = g

noncomputable def Bimorphism.toHomotopyBimorphism {X Y Z : SymmetricSpectrum.{u}}
    (c : Bimorphism X Y Z) : HomotopyBimorphism X Y Z where
  b := c.b
  base_left := c.base_left
  base_right := c.base_right
  equivariant := c.equivariant
  σ_right := c.σ_right
  H p q := fst _ _ ≫ (c.b p q (p + q) rfl ▷ Δ[1]) ≫ Z.σ (p + q)
  H_zero p q := by rw [← Category.assoc, ι₀_fst, Category.id_comp]
  H_one p q := by rw [← Category.assoc, ι₁_fst, Category.id_comp]; exact c.σ_left p q
  H_base_left p q := by
    rw [whiskerRight_fst_assoc, ← comp_whiskerRight_assoc, c.base_left, comp_whiskerRight_assoc,
      Z.σ_base]
    simp only [comp_toUnit_assoc]
  H_base_right p q := by
    rw [whiskerRight_fst_assoc, ← comp_whiskerRight_assoc, c.base_right, comp_whiskerRight_assoc,
      Z.σ_base]
    simp only [comp_toUnit_assoc]
  H_boundary p q := by
    rw [whiskerRight_fst_assoc, whisker_exchange_assoc, Z.σ_boundary]
    simp only [comp_toUnit_assoc]
  H_equivariant p q γ τ := by
    have hσ : ∀ n (γ : Equiv.Perm (Fin n)), ((Z.act n γ).hom ▷ Δ[1]) ≫ Z.σ n =
        Z.σ n ≫ (Z.act (n + 1) (Equiv.Perm.blockSum n 1 (γ, 1))).hom := fun n γ =>
      NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ =>
        Z.equivariant n 1 γ 1 k x fun _ => t)
    rw [whiskerRight_fst_assoc, ← comp_whiskerRight_assoc, c.equivariant, comp_whiskerRight_assoc,
      hσ]
    rfl
  H_σ p q := by
    have hsw : ∀ n, Equiv.Perm.blockSum n 2 (1, Equiv.swap 0 1) =
        Equiv.swap (⟨n, by omega⟩ : Fin (n + 2)) ⟨n + 1, by omega⟩ := fun n => by
      refine Equiv.ext fun i => Fin.addCases (fun a => ?_) (fun b => ?_) i
      · have ha := a.isLt
        simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, Fin.isValue,
          MonoidHom.coe_comp, MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
          Equiv.Perm.sumCongrHom_apply, Equiv.Perm.sumCongr_one_swap, Equiv.permCongr_apply,
          finSumFinEquiv_symm_apply_castAdd, Equiv.swap_apply_def, reduceCtorEq, ↓reduceIte,
          finSumFinEquiv_apply_left, Fin.ext_iff, Fin.val_castAdd, ha.ne,
          (ha.trans (Nat.lt_succ_self n)).ne]
      · fin_cases b
        · simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, Fin.isValue,
            MonoidHom.coe_comp, MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
            Equiv.Perm.sumCongrHom_apply, Equiv.Perm.sumCongr_one_swap, Fin.zero_eta,
            Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd, Equiv.swap_apply_left,
            finSumFinEquiv_apply_right, Equiv.swap_apply_def, Fin.ext_iff, Fin.val_natAdd,
            Fin.coe_ofNat_eq_mod, Nat.zero_mod, add_zero, ↓reduceIte, Nat.mod_succ]
        · simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, Fin.isValue,
            MonoidHom.coe_comp, MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
            Equiv.Perm.sumCongrHom_apply, Equiv.Perm.sumCongr_one_swap, Fin.mk_one,
            Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd, Equiv.swap_apply_right,
            finSumFinEquiv_apply_right, Equiv.swap_apply_def, Fin.ext_iff, Fin.val_natAdd,
            Fin.coe_ofNat_eq_mod, Nat.mod_succ, Nat.add_eq_left, one_ne_zero, ↓reduceIte,
            Nat.zero_mod, add_zero]
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _
      fun ⟨⟨⟨⟨x, y⟩, t⟩, _⟩, s⟩ => ?_)
    have hr : (c.b p (q + 1) (p + q + 1) rfl).app k (x, (Y.σ q).app k (y, s)) =
        (Z.σ (p + q)).app k ((c.b p q (p + q) rfl).app k (x, y), s) :=
      congrArg (fun f => f.app k (x, (y, s))) (c.σ_right p q)
    have he := Z.equivariant (p + q) 2 1 (Equiv.swap 0 1) k
      ((c.b p q (p + q) rfl).app k (x, y)) ![t, s]
    rw [hsw, map_one] at he
    change (Z.σ (p + q + 1)).app k ((Z.σ (p + q)).app k ((c.b p q (p + q) rfl).app k (x, y), s),
      t) = (Z.act (p + q + 1 + 1) (Equiv.swap _ _)).hom.app k ((Z.σ (p + q + 1)).app k
        ((Z.σ (p + q)).app k ((c.b p q (p + q) rfl).app k (x, y), t), s)) at he
    change (Z.σ (p + q + 1)).app k ((c.b p (q + 1) (p + q + 1) rfl).app k
      (x, (Y.σ q).app k (y, s)), t) = (Z.act (p + q + 1 + 1) (Equiv.swap _ _)).hom.app k
        ((Z.σ (p + q + 1)).app k ((Z.σ (p + q)).app k ((c.b p q (p + q) rfl).app k (x, y), t), s))
    rw [hr]
    exact he

noncomputable def HomotopySmashProduct.toSmash {X Y : SymmetricSpectrum.{u}}
    [(bimorphisms X Y).IsCorepresentable] (P : HomotopySmashProduct X Y) : P.obj ⟶ smash X Y :=
  P.desc (Bimorphism.toHomotopyBimorphism (smashBimorphism X Y))

variable [toSymmetricSequence.{u}.IsRightAdjoint]

noncomputable def freeShiftAdj (K : PointedSSet.{u}) (m n : ℕ) :
    PointedSSet.smash.obj (K, (ev n).obj sphereSpectrum.{u}) ⟶
      (toSymmetricSequence.{u} ⋙ SymmetricSequence.eval PointedSSet.{u} (m + n)).obj
        ((free m).obj K) :=
  let E := (free m).obj K
  let η : K.right ⟶ E.X m := ((freeAdjunction m).unit.app K).right
  Under.homMk (pushout.desc
    { app k := TypeCat.ofHom fun xs => Option.elim (xs.2 : Option (OpenCube.{u} n k))
        ((E.base (m + n)).app k ((toUnit K.right).app k xs.1))
        (fun v => iterStructureMap E.σ m k n (η.app k xs.1) v.1)
      naturality k k' θ := ConcreteCategory.hom_ext _ _ fun ⟨x, s⟩ => by
        cases s with
        | none =>
          exact NatTrans.naturality_apply (E.base (m + n)) θ _
        | some v =>
          have iter_map : ∀ (j : ℕ) (y : (E.X m).obj k) (w : Fin j → (Δ[1] : SSet.{u}).obj k),
              (E.X (m + j)).map θ (iterStructureMap E.σ m k j y w) =
                iterStructureMap E.σ m k' j ((E.X m).map θ y)
                  (fun i => (Δ[1] : SSet.{u}).map θ (w i)) := by
            intro j
            induction j with
            | zero => intro _ _; rfl
            | succ j ih =>
              intro y w
              exact (NatTrans.naturality_apply (E.σ (m + j)) θ _).symm.trans
                (congrArg (fun z => (E.σ (m + j)).app k' ⟨z, (Δ[1] : SSet.{u}).map θ
                  (w (Fin.last j))⟩) (ih y (Fin.init w)))
          have iter_boundary : ∀ (j : ℕ) (y : (E.X m).obj k') (w : Fin j → (Δ[1] : SSet.{u}).obj k')
              (i : Fin j), ¬CubeInterior k' (w i) →
                iterStructureMap E.σ m k' j y w = (E.base (m + j)).app k' PUnit.unit := by
            intro j
            induction j with
            | zero => intro _ _ i; exact i.elim0
            | succ j ih =>
              intro y w i hi
              induction i using Fin.lastCases with
              | last =>
                exact congrArg (fun f => f.app k' ⟨iterStructureMap E.σ m k' j y (Fin.init w),
                  ⟨w (Fin.last j), not_not.mp hi⟩⟩) (E.σ_boundary (m + j))
              | cast i =>
                exact (congrArg (fun z => (E.σ (m + j)).app k' ⟨z, w (Fin.last j)⟩)
                  (ih y (Fin.init w) i hi)).trans (congrArg (fun f => f.app k'
                    ⟨PUnit.unit, w (Fin.last j)⟩) (E.σ_base (m + j)))
          have hmap : (E.X (m + n)).map θ (iterStructureMap E.σ m k n (η.app k x) v.1) =
              iterStructureMap E.σ m k' n (η.app k' (K.right.map θ x))
                (fun i => (Δ[1] : SSet.{u}).map θ (v.1 i)) := by
            rw [iter_map, ← NatTrans.naturality_apply]
          change Option.elim (OpenCube.normalize fun i => (Δ[1] : SSet.{u}).map θ (v.1 i)) _ _ =
            (E.X (m + n)).map θ (iterStructureMap E.σ m k n (η.app k x) v.1)
          rw [hmap]
          by_cases hv : ∀ i, CubeInterior k' ((Δ[1] : SSet.{u}).map θ (v.1 i))
          · rw [OpenCube.normalize, dif_pos hv]
            rfl
          · rw [OpenCube.normalize, dif_neg hv]
            obtain ⟨i, hi⟩ := not_forall.mp hv
            exact (iter_boundary n _ _ i hi).symm }
    (E.base (m + n)) (by
      apply coprod.hom_ext
      · rw [PointedSSet.wedgeInclusion, coprod.inl_desc_assoc]
        exact NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => rfl)
      · rw [PointedSSet.wedgeInclusion, coprod.inr_desc_assoc]
        refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun s => ?_)
        cases s with
        | none => rfl
        | some v =>
          have iter_base : ∀ (j : ℕ) (w : Fin j → (Δ[1] : SSet.{u}).obj k),
              iterStructureMap E.σ m k j ((E.base m).app k PUnit.unit) w =
                (E.base (m + j)).app k PUnit.unit := by
            intro j
            induction j with
            | zero => intro _; rfl
            | succ j ih =>
              intro w
              exact (congrArg (fun z => (E.σ (m + j)).app k ⟨z, w (Fin.last j)⟩)
                (ih (Fin.init w))).trans (congrArg (fun f => f.app k
                  ⟨PUnit.unit, w (Fin.last j)⟩) (E.σ_base (m + j)))
          exact (congrArg (fun y => iterStructureMap E.σ m k n y v.1) (congrArg
            (fun f => f.app k PUnit.unit) (Under.w ((freeAdjunction m).unit.app K)))).trans
              (iter_base n v.1))) (pushout.inr_desc _ _ _)

structure FreeShiftMap (K : PointedSSet.{u}) (m n : ℕ) where
  adj : PointedSSet.smash.obj (K, (ev n).obj sphereSpectrum.{u}) ⟶
    (toSymmetricSequence.{u} ⋙ SymmetricSequence.eval PointedSSet.{u} (m + n)).obj ((free m).obj K)
  adj_apply (k : SimplexCategoryᵒᵖ) (x : K.right.obj k) (v : OpenCube.{u} n k) :
    adj.right.app k ((pushout.inl (PointedSSet.wedgeInclusion K ((ev n).obj sphereSpectrum.{u}))
      (toUnit _)).app k ⟨x, some v⟩) =
      iterStructureMap ((free m).obj K).σ m k n (((freeAdjunction m).unit.app K).right.app k x)
        v.1

noncomputable def FreeShiftMap.hom {K : PointedSSet.{u}} {m n : ℕ} (φ : FreeShiftMap K m n) :
    (free (m + n)).obj (PointedSSet.smash.obj (K, (ev n).obj sphereSpectrum.{u})) ⟶
      (free m).obj K :=
  ((freeAdjunction (m + n)).homEquiv _ _).symm φ.adj

noncomputable def freeShiftHom (K : PointedSSet.{u}) (m n : ℕ) :
    (free (m + n)).obj (PointedSSet.smash.obj (K, (ev n).obj sphereSpectrum.{u})) ⟶
      (free m).obj K :=
  ((freeAdjunction (m + n)).homEquiv _ _).symm (freeShiftAdj K m n)

end SSet.SymmetricSpectrum

namespace SymmetricSpectrum

variable (D : Type*) [Category* D] [MonoidalCategory D] [SymmetricCategory D] [MonoidalClosed D]

abbrev derivedFunctionSpectrum : Dᵒᵖ ⥤ D ⥤ D := MonoidalClosed.internalHom

variable {D}

noncomputable def derivedFunctionSpectrumAdjunction (Y : D) : tensorRight Y ⊣ ihom Y :=
  (ihom.adjunction Y).ofNatIsoLeft (BraidedCategory.tensorLeftIsoTensorRight Y)

noncomputable def derivedEvaluation (Y Z : D) : (ihom Y).obj Z ⊗ Y ⟶ Z :=
  (derivedFunctionSpectrumAdjunction Y).counit.app Z

noncomputable def derivedComposition (X Y Z : D) :
    (ihom Y).obj Z ⊗ (ihom X).obj Y ⟶ (ihom X).obj Z :=
  (derivedFunctionSpectrumAdjunction X).homEquiv _ _ ((α_ _ _ _).hom ≫
    (_ ◁ (derivedFunctionSpectrumAdjunction X).counit.app Y) ≫
      (derivedFunctionSpectrumAdjunction Y).counit.app Z)

variable {susp : D ⥤ D} {S : D} (e : susp ≅ tensorLeft S)

noncomputable def suspSmashIso (A Y : D) : susp.obj A ⊗ Y ≅ susp.obj (A ⊗ Y) :=
  whiskerRightIso (e.app A) Y ≪≫ α_ S A Y ≪≫ (e.app (A ⊗ Y)).symm

noncomputable def smashSuspIso (Y A : D) : Y ⊗ susp.obj A ≅ susp.obj (Y ⊗ A) :=
  β_ Y (susp.obj A) ≪≫ suspSmashIso e A Y ≪≫ susp.mapIso (β_ A Y)

noncomputable def suspFunctionSpectrumHom (A Y : D) :
    susp.obj ((ihom Y).obj A) ⟶ (ihom Y).obj (susp.obj A) :=
  (derivedFunctionSpectrumAdjunction Y).homEquiv _ _ ((suspSmashIso e _ Y).hom ≫
    susp.map ((derivedFunctionSpectrumAdjunction Y).counit.app A))

noncomputable def functionSpectrumSuspHom (A Y : D) :
    susp.obj ((ihom (susp.obj A)).obj Y) ⟶ (ihom A).obj Y :=
  (derivedFunctionSpectrumAdjunction A).homEquiv _ _ ((suspSmashIso e _ A).hom ≫
    susp.map (β_ _ A).hom ≫ (suspSmashIso e A _).inv ≫ (β_ _ _).hom ≫
      (derivedFunctionSpectrumAdjunction (susp.obj A)).counit.app Y)

end SymmetricSpectrum
