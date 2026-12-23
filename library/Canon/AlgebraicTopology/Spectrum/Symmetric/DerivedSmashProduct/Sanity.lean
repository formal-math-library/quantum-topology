import Canon.AlgebraicTopology.Spectrum.Symmetric.DerivedSmashProduct
import Canon.AlgebraicTopology.Spectrum.Symmetric.FunctionSpectrum.Sanity
import Canon.AlgebraicTopology.Spectrum.Symmetric.StableEquivalence
import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Canon.Models.DerivedSmashProductModels
import Canon.Models.HomotopyBimorphismModels
import Canon.Models.DerivedSumModels

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

namespace DerivedSmashProductSanity

open HomotopicalAlgebra

variable {C D : Type*} [Category* C] [Category* D] (L : C ⥤ D) (W : MorphismProperty C)
  [W.ContainsIdentities] [L.IsLocalization W] (smash : C ⥤ C ⥤ C)

/-- Two derived smash products of the same smash product are isomorphic (uniqueness of total
left derived functors). -/
theorem derivedSmashProduct_unique (P P' : DerivedSmashProduct L W smash) :
    Nonempty (P.functor ≅ P'.functor) := by
  have := (Functor.isLeftDerivedFunctor_iff_isRightKanExtension P.functor P.counit
    (W.prod W)).mp P.isLeftDerivedFunctor
  have := (Functor.isLeftDerivedFunctor_iff_isRightKanExtension P'.functor P'.counit
    (W.prod W)).mp P'.isLeftDerivedFunctor
  exact ⟨Functor.rightKanExtensionUnique P.functor P.counit P'.functor P'.counit⟩

/-- If the smash product already inverts `W × W` (it is homotopical), the functor it induces on the
localization, with the canonical isomorphism as counit, is a derived smash product. -/
theorem derivedSmashProduct_of_inverts
    (hW : (W.prod W).IsInvertedBy (Functor.uncurry.obj smash ⋙ L)) :
    ∃ P : DerivedSmashProduct L W smash,
      P.functor = Localization.lift (Functor.uncurry.obj smash ⋙ L) hW (L.prod L) :=
  ⟨⟨_, (Localization.fac (Functor.uncurry.obj smash ⋙ L) hW (L.prod L)).hom,
    Functor.isLeftDerivedFunctor_of_inverts (W.prod W) _ _⟩, rfl⟩

end DerivedSmashProductSanity

namespace SSet.SymmetricSpectrum

/-- Degenerate case: `X ∧^h ∗ = ∗`; the trivial spectrum with the constant homotopy bimorphism is
a homotopy smash product of `X` and `∗`. -/
theorem exists_homotopySmashProduct_trivial_right (X : SymmetricSpectrum.{u}) :
    ∃ P : HomotopySmashProduct X trivial.{u}, P.obj = trivial.{u} :=
  ⟨{ obj := trivial
     ι :=
      { b := fun _ _ _ _ => toUnit _
        base_left := fun _ _ _ _ => toUnit_unique _ _
        base_right := fun _ _ _ _ => toUnit_unique _ _
        equivariant := fun _ _ _ _ _ _ => toUnit_unique _ _
        σ_right := fun _ _ => toUnit_unique _ _
        H := fun _ _ => toUnit _
        H_zero := fun _ _ => toUnit_unique _ _
        H_one := fun _ _ => toUnit_unique _ _
        H_base_left := fun _ _ => toUnit_unique _ _
        H_base_right := fun _ _ => toUnit_unique _ _
        H_boundary := fun _ _ => toUnit_unique _ _
        H_equivariant := fun _ _ _ _ => toUnit_unique _ _
        H_σ := fun _ _ => toUnit_unique _ _ }
     desc := fun {Z} _ => fromTrivial Z
     fac_b := fun {Z} c p q k h => by
      have e := c.base_right p q k h
      simp only [trivial, MonoidalCategory.whiskerLeft_id, Category.id_comp] at e
      exact e.symm
     fac_H := fun {Z} c p q => by
      have e := c.H_base_right p q
      simp only [trivial, MonoidalCategory.whiskerLeft_id, id_whiskerRight,
        Category.id_comp] at e
      exact e.symm
     hom_ext := fun {Z} f g _ _ => Hom.ext (funext fun n =>
      (Category.id_comp _).symm.trans ((f.base n).trans ((g.base n).symm.trans
        (Category.id_comp _)))) }, rfl⟩

/-- Degenerate case: `∗ ∧^h Y = ∗`. -/
theorem exists_homotopySmashProduct_trivial_left (Y : SymmetricSpectrum.{u}) :
    ∃ P : HomotopySmashProduct trivial.{u} Y, P.obj = trivial.{u} :=
  ⟨{ obj := trivial
     ι :=
      { b := fun _ _ _ _ => toUnit _
        base_left := fun _ _ _ _ => toUnit_unique _ _
        base_right := fun _ _ _ _ => toUnit_unique _ _
        equivariant := fun _ _ _ _ _ _ => toUnit_unique _ _
        σ_right := fun _ _ => toUnit_unique _ _
        H := fun _ _ => toUnit _
        H_zero := fun _ _ => toUnit_unique _ _
        H_one := fun _ _ => toUnit_unique _ _
        H_base_left := fun _ _ => toUnit_unique _ _
        H_base_right := fun _ _ => toUnit_unique _ _
        H_boundary := fun _ _ => toUnit_unique _ _
        H_equivariant := fun _ _ _ _ => toUnit_unique _ _
        H_σ := fun _ _ => toUnit_unique _ _ }
     desc := fun {Z} _ => fromTrivial Z
     fac_b := fun {Z} c p q k h => by
      have e := c.base_left p q k h
      simp only [trivial, id_whiskerRight, Category.id_comp] at e
      exact e.symm
     fac_H := fun {Z} c p q => by
      have e := c.H_base_left p q
      simp only [trivial, id_whiskerRight, Category.id_comp] at e
      exact e.symm
     hom_ext := fun {Z} f g _ _ => Hom.ext (funext fun n =>
      (Category.id_comp _).symm.trans ((f.base n).trans ((g.base n).symm.trans
        (Category.id_comp _)))) }, rfl⟩

/-- Degenerate inhabitant: `X ∧^h ∗` exists for every `X`, the witness of
`exists_homotopySmashProduct_trivial_right` (so `S ∧^h ∗ = ∗`). -/
theorem nonempty_homotopySmashProduct_trivial_right (X : SymmetricSpectrum.{u}) :
    Nonempty (HomotopySmashProduct X trivial.{u}) :=
  (exists_homotopySmashProduct_trivial_right X).elim fun P _ => ⟨P⟩

/-- Any two homotopy smash products of `X` and `Y` are isomorphic. -/
theorem homotopySmashProduct_unique {X Y : SymmetricSpectrum.{u}}
    (P P' : HomotopySmashProduct X Y) : Nonempty (P.obj ≅ P'.obj) :=
  ⟨⟨P.desc P'.ι, P'.desc P.ι,
    P.hom_ext _ _ (fun p q k h => by
      change _ ≫ (Hom.app _ k ≫ Hom.app _ k) = _ ≫ 𝟙 _
      rw [reassoc_of% (P.fac_b P'.ι p q k h), P'.fac_b, Category.comp_id])
      (fun p q => by
      change _ ≫ (Hom.app _ _ ≫ Hom.app _ _) = _ ≫ 𝟙 _
      rw [reassoc_of% (P.fac_H P'.ι p q), P'.fac_H, Category.comp_id]),
    P'.hom_ext _ _ (fun p q k h => by
      change _ ≫ (Hom.app _ k ≫ Hom.app _ k) = _ ≫ 𝟙 _
      rw [reassoc_of% (P'.fac_b P.ι p q k h), P.fac_b, Category.comp_id])
      (fun p q => by
      change _ ≫ (Hom.app _ _ ≫ Hom.app _ _) = _ ≫ 𝟙 _
      rw [reassoc_of% (P'.fac_H P.ι p q), P.fac_H, Category.comp_id])⟩⟩

/-- The constant homotopy is constant in the homotopy coordinate: `H_{p,q}` factors through the
projection `((Xₚ ∧ Y_q) ∧ S¹) ∧ I₊ → (Xₚ ∧ Y_q) ∧ S¹` as its restriction to the end `0`. -/
theorem toHomotopyBimorphism_H_const {X Y Z : SymmetricSpectrum.{u}} (c : Bimorphism X Y Z)
    (p q : ℕ) : c.toHomotopyBimorphism.H p q = fst _ _ ≫ ι₀ ≫ c.toHomotopyBimorphism.H p q :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

/-- The comparison `X ∧^h Y → X ∧ Y` restricts along the universal homotopy bimorphism to the
universal strict bimorphism `(X, Y) → X ∧ Y`. -/
theorem toSmash_fac_b {X Y : SymmetricSpectrum.{u}} [(bimorphisms X Y).IsCorepresentable]
    (P : HomotopySmashProduct X Y) (p q k : ℕ) (h : p + q = k) :
    P.ι.b p q k h ≫ Hom.app P.toSmash k = (smashBimorphism X Y).b p q k h :=
  P.fac_b _ p q k h

variable [toSymmetricSequence.{u}.IsRightAdjoint]

/-- `[− ∧ 1 ∧ −]` sends `x ∧ t`, `t` a non-base simplex of `Sⁿ`, to `σⁿ(ηₓ, t)`. -/
theorem freeShiftAdj_apply (K : PointedSSet.{u}) (m n : ℕ) (k : SimplexCategoryᵒᵖ)
    (x : K.right.obj k) (v : OpenCube.{u} n k) :
    (freeShiftAdj K m n).right.app k ((pushout.inl (PointedSSet.wedgeInclusion K
      ((ev n).obj sphereSpectrum.{u})) (toUnit _)).app k ⟨x, some v⟩) =
      iterStructureMap ((free m).obj K).σ m k n (((freeAdjunction m).unit.app K).right.app k x)
        v.1 := by
  have h : pushout.inl _ _ ≫ (freeShiftAdj K m n).right = _ := pushout.inl_desc _ _ _
  exact congrArg (fun (f : K.right ⊗ ((ev n).obj sphereSpectrum.{u}).right ⟶ _) =>
    f.app k (x, some v)) h

/-- Uniqueness: the formula `x ∧ t ↦ σⁿ(ηₓ, t)` on non-base simplices determines the based map
`K ∧ Sⁿ → (FₘK)ₘ₊ₙ`, so any two `FreeShiftMap K m n` agree. -/
theorem freeShiftMap_adj_unique {K : PointedSSet.{u}} {m n : ℕ} (φ ψ : FreeShiftMap K m n) :
    φ.adj = ψ.adj := by
  have key : ∀ χ : PointedSSet.smash.obj (K, (ev n).obj sphereSpectrum.{u}) ⟶
      (toSymmetricSequence.{u} ⋙ SymmetricSequence.eval PointedSSet.{u} (m + n)).obj
        ((free m).obj K), lift (𝟙 K.right) (toUnit _ ≫ ((ev n).obj sphereSpectrum.{u}).hom) ≫
          pushout.inl _ _ ≫ χ.right = toUnit _ ≫ ((free m).obj K).base (m + n) := fun χ => by
    have hw : coprod.inl ≫ PointedSSet.wedgeInclusion K ((ev n).obj sphereSpectrum.{u}) =
        lift (𝟙 K.right) (toUnit _ ≫ ((ev n).obj sphereSpectrum.{u}).hom) := by
      rw [PointedSSet.wedgeInclusion, coprod.inl_desc]
    dsimp only
    rw [← hw, Category.assoc]
    erw [pushout.condition_assoc]
    have := Under.w χ
    simp only [PointedSSet.smash, Under.mk_hom] at this
    rw [this, ← Category.assoc, comp_toUnit]
    rfl
  refine Under.UnderMorphism.ext (pushout.hom_ext ?_ ((Under.w φ.adj).trans (Under.w ψ.adj).symm))
  refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨x, s⟩ => ?_)
  cases s with
  | some v => exact (φ.adj_apply k x v).trans (ψ.adj_apply k x v).symm
  | none =>
    exact (congrArg (fun h => h.app k x) (key φ.adj)).trans
      (congrArg (fun h => h.app k x) (key ψ.adj)).symm

/-- Existence and uniqueness: every `FreeShiftMap K m n` is `[− ∧ 1 ∧ −]`. -/
theorem freeShiftMap_adj_eq {K : PointedSSet.{u}} {m n : ℕ} (φ : FreeShiftMap K m n) :
    φ.adj = freeShiftAdj K m n :=
  freeShiftMap_adj_unique φ ⟨freeShiftAdj K m n, freeShiftAdj_apply K m n⟩

/-- `b` is the adjoint of `[− ∧ 1 ∧ −]`, whichever `FreeShiftMap` presents it. -/
theorem freeShiftMap_hom_eq {K : PointedSSet.{u}} {m n : ℕ} (φ : FreeShiftMap K m n) :
    φ.hom = freeShiftHom K m n := by
  rw [FreeShiftMap.hom, freeShiftHom, freeShiftMap_adj_eq]

end SSet.SymmetricSpectrum

namespace SSet.SymmetricSpectrum.DerivedSmashProductSanity

open SSet.OpenCube

/-- `Fin.append` read on values. -/
theorem append_val {α : Type*} {n m k : ℕ} (h : n + m = k) (a : Fin n → α) (b : Fin m → α)
    (i : Fin k) : Fin.append a b (Fin.cast h.symm i) =
      if hi : (i : ℕ) < n then a ⟨i, hi⟩ else b ⟨i - n, by omega⟩ := by
  subst h
  refine Fin.addCases (fun c => ?_) (fun c => ?_) i
  · rw [Fin.cast_eq_self, Fin.append_left, dif_pos (by simp only [Fin.val_castAdd, c.isLt])]
    rfl
  · rw [Fin.cast_eq_self, Fin.append_right, dif_neg (by simp only [Fin.val_natAdd]; omega)]
    congr 1
    ext
    simp only [Fin.val_natAdd, Nat.add_sub_cancel_left]

/-- `Fin.snoc` read on values. -/
theorem snoc_val {α : Type*} {n : ℕ} (a : Fin n → α) (t : α) (i : Fin (n + 1)) :
    Fin.snoc (α := fun _ => α) a t i = if hi : (i : ℕ) < n then a ⟨i, hi⟩ else t := by
  refine Fin.lastCases ?_ (fun c => ?_) i
  · rw [Fin.snoc_last, dif_neg (by simp only [Fin.val_last, lt_irrefl, not_false_eq_true])]
  · rw [Fin.snoc_castSucc, dif_pos (by simp only [Fin.val_castSucc, c.isLt])]
    rfl

/-- `χ_{m,n}` transported to `Σ_k`, read on values. -/
theorem blockShuffleTo_val (m n k : ℕ) (h : m + n = k) (i : Fin k) :
    (Equiv.Perm.blockShuffleTo m n k h i : ℕ) = if (i : ℕ) < m then i + n else i - m := by
  subst h
  simp only [Equiv.Perm.blockShuffleTo, Equiv.permCongr_apply, finCongr_symm, finCongr_apply,
    Fin.val_cast, FunctionSpectrumSanity.blockShuffle_val]

/-- Concatenation with the basepoint is the basepoint. -/
theorem mul_none {n m p : ℕ} (h : n + m = p) {k : SimplexCategoryᵒᵖ}
    (x : Option (OpenCube.{u} n k)) : mul h x (none : Option (OpenCube.{u} m k)) = none := by
  cases x <;> rfl

/-- `σ(v, t)` is the basepoint when the circle coordinate `t` lies on `∂Δ[1]`. -/
theorem sphere_σ_none {n : ℕ} {j : SimplexCategoryᵒᵖ} (v : OpenCube.{u} n j)
    (t : (Δ[1] : SSet.{u}).obj j) (ht : ¬ CubeInterior j t) :
    (sphereSpectrum.{u}.σ n).app j (some v, t) = none := by
  change normalize _ = none
  exact dif_neg fun h => ht (by simpa only [Fin.snoc_last] using h (Fin.last n))

/-- The multiplication bimorphism `μ : (S, S) → S` of the sphere spectrum,
`μ_{p,q} : Sᵖ ∧ S^q → S^{p+q}` the concatenation of cube coordinates, first factor first (HSS
Example 1.2.4; Schwede, Symmetric spectra, §5.1: `S ∧ S ≅ S`). -/
noncomputable def sphereMulBimorphism :
    Bimorphism sphereSpectrum.{u} sphereSpectrum.{u} sphereSpectrum.{u} where
  b p q k h := sphereLevelμ p q k h
  base_left p q k h := SSet.SymmetricRingSpectrum.sphereSpectrum.{u}.μ_base_left p q k h
  base_right p q k h := SSet.SymmetricRingSpectrum.sphereSpectrum.{u}.μ_base_right p q k h
  equivariant p q k h γ τ :=
    SSet.SymmetricRingSpectrum.sphereSpectrum.{u}.μ_equivariant p q k h γ τ
  σ_right p q := by
    refine NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨x, y, t⟩ => ?_)
    change mul rfl x ((sphereSpectrum.{u}.σ q).app j (y, t)) =
      (sphereSpectrum.{u}.σ (p + q)).app j (mul rfl x y, t)
    cases x with
    | none => rfl
    | some v =>
      cases y with
      | none => rfl
      | some w =>
        by_cases ht : CubeInterior j t
        · rw [FunctionSpectrumSanity.sphere_σ_some w t ht]
          change _ = (sphereSpectrum.{u}.σ (p + q)).app j (some (append rfl v w), t)
          rw [FunctionSpectrumSanity.sphere_σ_some _ t ht]
          refine congrArg some (Subtype.ext (funext fun i => ?_))
          change Fin.append v.1 (Fin.snoc (α := fun _ => _) w.1 t) (Fin.cast _ i) =
            Fin.snoc (α := fun _ => _) (fun i => Fin.append v.1 w.1 (Fin.cast _ i)) t i
          simp only [Nat.add_eq, append_val, snoc_val]
          split_ifs <;> first | omega | rfl
        · rw [sphere_σ_none w t ht, mul_none]
          exact (sphere_σ_none (append rfl v w) t ht).symm
  σ_left p q := by
    refine NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨⟨x, y⟩, t⟩ => ?_)
    change (sphereSpectrum.{u}.σ (p + q)).app j (mul rfl x y, t) =
      (sphereSpectrum.{u}.act (p + q + 1) (Equiv.Perm.blockSum p (q + 1)
        (1, Equiv.Perm.blockShuffleTo 1 q (q + 1) (Nat.add_comm 1 q)))).hom.app j
          (mul (Nat.add_right_comm p 1 q) ((sphereSpectrum.{u}.σ p).app j (x, t)) y)
    cases x with
    | none => rfl
    | some v =>
      cases y with
      | none =>
        generalize (sphereSpectrum.{u}.σ p).app j (some v, t) = z
        cases z <;> rfl
      | some w =>
        by_cases ht : CubeInterior j t
        · rw [FunctionSpectrumSanity.sphere_σ_some v t ht]
          change (sphereSpectrum.{u}.σ (p + q)).app j (some (append rfl v w), t) = _
          rw [FunctionSpectrumSanity.sphere_σ_some _ t ht]
          change _ = (sphereSpectrum.{u}.act (p + q + 1) _).hom.app j (some (append _ _ w))
          rw [FunctionSpectrumSanity.sphere_act_some]
          refine congrArg some (Subtype.ext (funext fun i => ?_))
          obtain ⟨i, rfl⟩ := (Equiv.Perm.blockSum p (q + 1)
            (1, Equiv.Perm.blockShuffleTo 1 q (q + 1) (Nat.add_comm 1 q))).surjective i
          simp only [append, Equiv.symm_apply_apply]
          have hv := FunctionSpectrumSanity.blockSum_val p (q + 1) 1
            (Equiv.Perm.blockShuffleTo 1 q (q + 1) (Nat.add_comm 1 q)) i
          simp only [Equiv.Perm.one_apply, blockShuffleTo_val] at hv
          generalize Equiv.Perm.blockSum p (q + 1)
            (1, Equiv.Perm.blockShuffleTo 1 q (q + 1) (Nat.add_comm 1 q)) i = c at hv ⊢
          rw [snoc_val, append_val (Nat.add_right_comm p 1 q)]
          simp only [append_val, snoc_val]
          split_ifs at hv ⊢ <;> first | omega | rfl |
            exact congrArg _ (Fin.ext (by simp only; omega))
        · rw [sphere_σ_none v t ht]
          change (sphereSpectrum.{u}.σ (p + q)).app j (some (append rfl v w), t) = _
          rw [sphere_σ_none _ t ht]
          rfl

end SSet.SymmetricSpectrum.DerivedSmashProductSanity

namespace SSet.SymmetricSpectrum

/-- Degenerate inhabitant of `HomotopyBimorphism`: the constant homotopy bimorphism on the
multiplication `μ : (S, S) → S` of the sphere spectrum, `b_{p,q} : Sᵖ ∧ S^q → S^{p+q}` by cube
concatenation, `H_{p,q} = σ ∘ (b_{p,q} ∧ S¹)` constant along `I₊`. Its spectra are all `S`, whose
structure maps are not zero and whose `Σₙ`-actions are not trivial, but its homotopy is the least
one: both ends agree strictly (`σ_left` of `μ`), so the homotopy clause collapses. -/
noncomputable def sphereMulHomotopyBimorphism :
    HomotopyBimorphism sphereSpectrum.{u} sphereSpectrum.{u} sphereSpectrum.{u} :=
  DerivedSmashProductSanity.sphereMulBimorphism.toHomotopyBimorphism

/-- On non-base simplices `v ∈ Sᵖ`, `w ∈ S^q` the model's `b_{p,q}` is concatenation `(v, w)`. -/
theorem sphereMulHomotopyBimorphism_b_some (p q : ℕ) (j : SimplexCategoryᵒᵖ)
    (v : OpenCube.{u} p j) (w : OpenCube.{u} q j) :
    (sphereMulHomotopyBimorphism.b p q (p + q) rfl).app j (some v, some w) =
      some (OpenCube.append rfl v w) := rfl

/-- The model's structure maps are not zero: `σ₀ : S⁰ ∧ S¹ → S¹` sends the non-base vertex and an
interior simplex `t` of `Δ[1]` to a non-base simplex. -/
theorem sphereSpectrum_σ_zero_ne_base {j : SimplexCategoryᵒᵖ} (v : OpenCube.{u} 0 j)
    (t : (Δ[1] : SSet.{u}).obj j) (ht : CubeInterior j t) :
    (sphereSpectrum.{u}.σ 0).app j (some v, t) ≠ (sphereSpectrum.{u}.base 1).app j PUnit.unit := by
  rw [FunctionSpectrumSanity.sphere_σ_some v t ht]
  exact Option.some_ne_none _

end SSet.SymmetricSpectrum

namespace SymmetricSpectrum

variable {S A X Y Z : Type u}

/-- `F(Y, −)` acts by postcomposition and `F(−, Z)` by precomposition (variance of the
bifunctor). -/
theorem derivedFunctionSpectrum_map_types (g : X ⟶ Y) (h : Z ⟶ A) (f : Y ⟶ Z) :
    ((derivedFunctionSpectrum (Type u)).obj (op X)).map h (((derivedFunctionSpectrum (Type u)).map
      g.op).app Z f) = g ≫ f ≫ h := rfl

/-- The adjunction `− ∧ Y ⊣ F(Y, −)` curries in the right-hand variable:
`f ↦ (a ↦ (y ↦ f(a, y)))`. -/
theorem derivedFunctionSpectrumAdjunction_homEquiv_types (f : A ⊗ Y ⟶ Z) (a : A) (y : Y) :
    (show Y ⟶ Z from (derivedFunctionSpectrumAdjunction Y).homEquiv A Z f a) y = f (a, y) := rfl

/-- `ε_{Y,Z}(f, y) = f(y)`. -/
theorem derivedEvaluation_types (f : Y ⟶ Z) (y : Y) :
    derivedEvaluation Y Z (f, y) = f y := rfl

/-- `g ∘ f` is the derived composite of `(g, f) ∈ F(Y, Z) ∧ F(X, Y)`, in this order. -/
theorem derivedComposition_types (g : Y ⟶ Z) (f : X ⟶ Y) :
    derivedComposition X Y Z (g, f) = f ≫ g := rfl

/-- `κ((s, a), y) = (s, (a, y))`: the circle stays in front. -/
theorem suspSmashIso_types (s : S) (a : A) (y : Y) :
    (suspSmashIso (Iso.refl (tensorLeft S)) A Y).hom ((s, a), y) = (s, (a, y)) := rfl

/-- `κ̄(y, (s, a)) = (s, (y, a))`: the circle is moved past `Y`. -/
theorem smashSuspIso_types (s : S) (a : A) (y : Y) :
    (smashSuspIso (Iso.refl (tensorLeft S)) Y A).hom (y, (s, a)) = (s, (y, a)) := rfl

/-- `ψ(s, f) = (y ↦ (s, f y))`. -/
theorem suspFunctionSpectrumHom_types (s : S) (f : Y ⟶ A) (y : Y) :
    (show Y ⟶ S ⊗ A from suspFunctionSpectrumHom (Iso.refl (tensorLeft S)) A Y (s, f)) y =
      (s, f y) := rfl

/-- `ψ̄(s, g) = (a ↦ g(s, a))`. -/
theorem functionSpectrumSuspHom_types (s : S) (g : S ⊗ A ⟶ Y) (a : A) :
    (show A ⟶ Y from functionSpectrumSuspHom (Iso.refl (tensorLeft S)) A Y (s, g)) a =
      g (s, a) := rfl

/-- Composition with the identity: `g ∘ Id = g`. -/
theorem derivedComposition_id_types (g : X ⟶ Y) : derivedComposition X X Y (g, 𝟙 X) = g := by
  rw [derivedComposition_types]
  exact Category.id_comp g

/-- `κ⁻¹(s, (a, y)) = ((s, a), y)`. -/
theorem suspSmashIso_inv_types (s : S) (a : A) (y : Y) :
    (suspSmashIso (Iso.refl (tensorLeft S)) A Y).inv (s, (a, y)) = ((s, a), y) := rfl

/-- `κ̄⁻¹(s, (y, a)) = (y, (s, a))`. -/
theorem smashSuspIso_inv_types (s : S) (a : A) (y : Y) :
    (smashSuspIso (Iso.refl (tensorLeft S)) Y A).inv (s, (y, a)) = (y, (s, a)) := rfl

/-- `ε_{Y,ΣA} ∘ (ψ ∧ Y) = Σε_{Y,A} ∘ κ`: `ε(ψ(s, f), y) = (s, f y)`. -/
theorem derivedEvaluation_suspFunctionSpectrumHom_types (s : S) (f : Y ⟶ A) (y : Y) :
    derivedEvaluation Y (S ⊗ A) (suspFunctionSpectrumHom (Iso.refl (tensorLeft S)) A Y (s, f), y) =
      (s, f y) := rfl

/-- `ε_{A,Y} ∘ (ψ̄ ∧ A) = ε_{ΣA,Y} ∘ κ̄⁻¹ ∘ κ`: `ε(ψ̄(s, g), a) = g(s, a)`. -/
theorem derivedEvaluation_functionSpectrumSuspHom_types (s : S) (g : S ⊗ A ⟶ Y) (a : A) :
    derivedEvaluation A Y (functionSpectrumSuspHom (Iso.refl (tensorLeft S)) A Y (s, g), a) =
      g (s, a) := rfl

end SymmetricSpectrum

namespace SymmetricSpectrum

variable {D : Type*} [Category* D] [MonoidalCategory D] [SymmetricCategory D] [MonoidalClosed D]

/-- Agreement: `ε_{Y,Z}` is Mathlib's evaluation `Y ⊗ F(Y, Z) → Z` after the twist. -/
theorem derivedEvaluation_eq (Y Z : D) :
    derivedEvaluation Y Z = (β_ Y _).inv ≫ (ihom.ev Y).app Z := rfl

/-- Agreement: `∘ : F(Y, Z) ⊗ F(X, Y) → F(X, Z)` is Mathlib's composition
`F(X, Y) ⊗ F(Y, Z) → F(X, Z)` after the twist. -/
theorem derivedComposition_eq_comp (X Y Z : D) :
    derivedComposition X Y Z = (β_ _ _).hom ≫ MonoidalClosed.comp X Y Z := by
  have h : ∀ (A B : D) (f : A ⊗ X ⟶ B), (derivedFunctionSpectrumAdjunction X).homEquiv A B f =
      MonoidalClosed.curry ((β_ X A).hom ≫ f) := fun A B f => by
    rw [Adjunction.homEquiv_unit, MonoidalClosed.curry_eq]
    simp only [Functor.comp_obj, Functor.flip_obj_obj, curriedTensor_obj_obj,
      derivedFunctionSpectrumAdjunction, BraidedCategory.tensorLeftIsoTensorRight,
      Adjunction.ofNatIsoLeft_unit, ihom.ihom_adjunction_unit, NatTrans.comp_app, Functor.id_obj,
      Functor.whiskerRight_app, Category.assoc, Functor.map_comp]
  rw [derivedComposition, h, MonoidalClosed.comp, ← MonoidalClosed.curry_natural_left]
  congr 1
  simp only [BraidedCategory.braiding_tensor_right_hom, Functor.flip_obj_obj,
    curriedTensor_obj_obj, Functor.id_obj, derivedFunctionSpectrumAdjunction,
    BraidedCategory.tensorLeftIsoTensorRight, Adjunction.ofNatIsoLeft_counit,
    ihom.ihom_adjunction_counit, NatTrans.comp_app, Functor.comp_obj, Functor.whiskerLeft_app,
    whiskerLeft_comp, Category.assoc, BraidedCategory.braiding_inv_naturality_right_assoc,
    BraidedCategory.braiding_tensor_left_inv, Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc,
    Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc, MonoidalClosed.compTranspose]
  rw [SymmetricCategory.braiding_swap_eq_inv_braiding]

end SymmetricSpectrum

namespace SymmetricSpectrum

variable {D : Type*} [Category* D] [MonoidalCategory D] {susp : D ⥤ D} {S : D}

/-- `κ_{A,Y}` in any monoidal category, as it is written: `e_A ∧ Y`, then the associator
`(S¹ ∧ A) ∧ Y ≅ S¹ ∧ (A ∧ Y)`, then `e_{A ∧ Y}⁻¹`. No braiding is assumed. This pins the
definition's form by `rfl`: a twist followed by its inverse gives the same morphism in every
braided category, so no statement separates the two. -/
theorem suspSmashIso_hom_eq (e : susp ≅ tensorLeft S) (A Y : D) :
    (suspSmashIso e A Y).hom = e.hom.app A ▷ Y ≫ (α_ S A Y).hom ≫ e.inv.app (A ⊗ Y) := rfl

/-- `κ_{A,Y}⁻¹` in any monoidal category, as it is written: `e_{A ∧ Y}`, then the inverse
associator, then `e_A⁻¹ ∧ Y`. -/
theorem suspSmashIso_inv_eq (e : susp ≅ tensorLeft S) (A Y : D) :
    (suspSmashIso e A Y).inv = (e.hom.app (A ⊗ Y) ≫ (α_ S A Y).inv) ≫ e.inv.app A ▷ Y := rfl

end SymmetricSpectrum

namespace DerivedSmashProductSanity

open HomotopicalAlgebra DerivedSmashProductModels

attribute [local instance] homotopyEquivalences_containsIdentities

/-- Degenerate inhabitant of `DerivedSmashProduct` (the product is already homotopical, so the
derived-functor clause holds by `isLeftDerivedFunctor_of_inverts` and the counit is invertible):
the cartesian product on the homotopy category of spaces: `TopCat` localized at the
homotopy equivalences, with the functor that the cartesian product induces on the localization
and the canonical isomorphism as counit; it is a total left derived functor of the product only
because the product already inverts the homotopy equivalences: nothing is resolved. Degenerate
inhabitant; the source's case (orthogonal spectra, F-equivalences) is in no module.
Against: Schwede, Global homotopy theory, equation (4.3.25), p. 403 (pdf p. 420), where the
derived smash product is defined. Here the point-set product is `×` of spaces and the weak
equivalences are the homotopy equivalences. -/
noncomputable def topDerivedProduct :
    letI := homotopyEquivalences_containsIdentities
    DerivedSmashProduct homotopyEquivalences.Q homotopyEquivalences (curriedTensor TopCat.{0}) :=
  ⟨_, (Localization.fac _ product_inverts
      (homotopyEquivalences.Q.prod homotopyEquivalences.Q)).hom,
    Functor.isLeftDerivedFunctor_of_inverts (homotopyEquivalences.prod homotopyEquivalences) _ _⟩

/-- The collapse at this term: `×` already inverts the homotopy equivalences, so no resolution is
needed (against Schwede, Global homotopy theory, p. 404 (pdf p. 421), where the derived smash
product is computed from cofibrant replacements), and the counit identifies `X ×^L Y` with the
product `X × Y` in the homotopy category. -/
theorem topDerivedProduct_counit_isIso (X Y : TopCat.{0}) :
    letI := homotopyEquivalences_containsIdentities
    IsIso (topDerivedProduct.counit.app (X, Y)) := by
  change IsIso ((Localization.fac _ product_inverts
    (homotopyEquivalences.Q.prod homotopyEquivalences.Q)).hom.app (X, Y))
  infer_instance

/-- Separation from a constant functor: `pt ×^L ∅` and `pt ×^L pt` are not isomorphic in the
homotopy category of spaces (one is represented by the empty space, the other by a point). -/
theorem topDerivedProduct_empty_not_iso_point :
    letI := homotopyEquivalences_containsIdentities
    IsEmpty (topDerivedProduct.functor.obj (homotopyEquivalences.Q.obj (TopCat.of PUnit),
        homotopyEquivalences.Q.obj (TopCat.of PEmpty)) ≅
      topDerivedProduct.functor.obj (homotopyEquivalences.Q.obj (TopCat.of PUnit),
        homotopyEquivalences.Q.obj (TopCat.of PUnit))) := by
  refine ⟨fun i => ?_⟩
  have := topDerivedProduct_counit_isIso (TopCat.of PUnit) (TopCat.of PEmpty)
  have := topDerivedProduct_counit_isIso (TopCat.of PUnit) (TopCat.of PUnit)
  have h := nonempty_iff_of_iso
    ((asIso (topDerivedProduct.counit.app (TopCat.of PUnit, TopCat.of PEmpty))).symm ≪≫ i ≪≫
      asIso (topDerivedProduct.counit.app (TopCat.of PUnit, TopCat.of PUnit)))
  obtain ⟨p⟩ := h.mpr ⟨(PUnit.unit, PUnit.unit)⟩
  exact (p.2 : PEmpty).elim

end DerivedSmashProductSanity

namespace DerivedSmashProductSanity

section EvenDerivedSum

open HomotopicalAlgebra DerivedSumModels

attribute [local instance] half_isLocalization

/-- Non-degenerate inhabitant of `DerivedSmashProduct`: the left derived functor of addition on
the poset `ℕ`, localized by `c ↦ c / 2` at the maps `c ≤ c'` with `c / 2 = c' / 2`. The even
numbers are the cofibrant objects (`n ↦ 2n` is a fully faithful left adjoint of `c ↦ c / 2`), the
derived functor is `(m, n) ↦ (2m + 2n) / 2`, and the counit at `(c, c')` is
`(2 (c / 2) + 2 (c' / 2)) / 2 ≤ (c + c') / 2`: addition does not invert the weak equivalences,
so the derived-functor clause is proved as a right Kan extension along the localization
(`DerivedSumModels.isRightKanExtension_of_adjunction`), not by `isLeftDerivedFunctor_of_inverts`.
Not the source's kind (spectra and the smash product). -/
noncomputable def evenDerivedSum : DerivedSmashProduct half halfW addFunctor where
  functor := double.prod double ⋙ Functor.uncurry.obj addFunctor ⋙ half
  counit := kanCounit doubleHalfAdjProd (Functor.uncurry.obj addFunctor ⋙ half)
  isLeftDerivedFunctor := (Functor.isLeftDerivedFunctor_iff_isRightKanExtension _ _
    (halfW.prod halfW)).mpr (isRightKanExtension_of_adjunction doubleHalfAdjProd _)

/-- Identification: on the homotopy category `ℕ` (classes `c / 2`), the derived sum is the sum
of classes, `(m, n) ↦ m + n`. -/
theorem evenDerivedSum_functor_obj (m n : ℕ) : evenDerivedSum.functor.obj (m, n) = m + n := by
  show (2 * m + 2 * n) / 2 = m + n
  omega

/-- The source's formula computing the derived smash product from cofibrant replacements
(Schwede, Global homotopy theory, p. 404, pdf p. 421) at this term: the derived sum of the
classes of `c` and `c'` is the class of the sum of their cofibrant replacements `2 (c / 2)` and
`2 (c' / 2)`. -/
theorem evenDerivedSum_functor_obj_half (c c' : ℕ) :
    evenDerivedSum.functor.obj (half.obj c, half.obj c') =
      half.obj ((addFunctor.obj (double.obj (half.obj c))).obj (double.obj (half.obj c'))) :=
  rfl

/-- Separation from the collapsed case: the counit at `(1, 1)` is not invertible (it is
`0 ≤ 1`), whereas the counit of `topDerivedProduct` is invertible at every pair
(`topDerivedProduct_counit_isIso`). -/
theorem evenDerivedSum_counit_not_isIso : ¬ IsIso (evenDerivedSum.counit.app (1, 1)) := by
  intro h
  have := leOfHom (inv (evenDerivedSum.counit.app (1, 1)))
  change (1 + 1) / 2 ≤ (2 * (1 / 2) + 2 * (1 / 2)) / 2 at this
  omega

/-- The derived-functor clause is not collapsed here: addition does not invert `halfW × halfW`
(`(0, 0) ≤ (1, 1)` is a weak equivalence, but `0 + 0` and `1 + 1` have different classes), so
`derivedSmashProduct_of_inverts` does not apply. -/
theorem addFunctor_not_inverts :
    ¬ (halfW.prod halfW).IsInvertedBy (Functor.uncurry.obj addFunctor ⋙ half) := by
  intro h
  have hw : halfW.prod halfW ((homOfLE (Nat.zero_le 1), homOfLE (Nat.zero_le 1)) :
      ((0 : ℕ), (0 : ℕ)) ⟶ ((1 : ℕ), (1 : ℕ))) :=
    ⟨⟨⟨homOfLE le_rfl, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩,
      ⟨⟨homOfLE le_rfl, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩⟩
  have := h _ hw
  have := leOfHom (inv ((Functor.uncurry.obj addFunctor ⋙ half).map
    ((homOfLE (Nat.zero_le 1), homOfLE (Nat.zero_le 1)) :
      ((0 : ℕ), (0 : ℕ)) ⟶ ((1 : ℕ), (1 : ℕ)))))
  change (1 + 1) / 2 ≤ (0 + 0) / 2 at this
  omega

end EvenDerivedSum

end DerivedSmashProductSanity

namespace SSet.SymmetricSpectrum.DerivedSmashProductSanity

open DerivedSmashProductModels

namespace HSmash

noncomputable section

variable (X Y : SSet.SymmetricSpectrum.{u})

/-- A generating simplex of level `n` of `X ∧^h Y`: `γ · σʳ(b_{p,q}(x, y), v)` or
`γ · σʳ(H_{p,q}(x, y, t, s), v)`. -/
inductive Raw (n : ℕ) (k : SimplexCategoryᵒᵖ) : Type u where
  | b (p q r : ℕ) (h : p + q + r = n) (γ : Equiv.Perm (Fin n)) (x : (X.X p).obj k)
      (y : (Y.X q).obj k) (v : Fin r → (Δ[1] : SSet.{u}).obj k)
  | H (p q r : ℕ) (h : p + q + 1 + r = n) (γ : Equiv.Perm (Fin n)) (x : (X.X p).obj k)
      (y : (Y.X q).obj k) (t s : (Δ[1] : SSet.{u}).obj k) (v : Fin r → (Δ[1] : SSet.{u}).obj k)

variable {X Y}

/-- The value of a generating simplex under a homotopy bimorphism `c`. -/
def evr {Z : SSet.SymmetricSpectrum.{u}} (c : HomotopyBimorphism X Y Z) {n : ℕ}
    {k : SimplexCategoryᵒᵖ} (t : Raw X Y n k) : (Z.X n).obj k := match t with
  | .b p q r h γ x y v => (Z.act n γ).hom.app k (FreeSpectrum.castX Z h
      (iterStructureMap Z.σ (p + q) k r ((c.b p q (p + q) rfl).app k ⟨x, y⟩) v))
  | .H p q r h γ x y t s v => (Z.act n γ).hom.app k (FreeSpectrum.castX Z h
      (iterStructureMap Z.σ (p + q + 1) k r ((c.H p q).app k ⟨⟨⟨x, y⟩, t⟩, s⟩) v))

variable (X Y) in
/-- Two generating simplices are identified when every homotopy bimorphism agrees on
them. -/
def Rel (n : ℕ) (k : SimplexCategoryᵒᵖ) (s t : Raw X Y n k) : Prop :=
  ∀ (Z : SSet.SymmetricSpectrum.{u}) (c : HomotopyBimorphism X Y Z), evr c s = evr c t

/-- The simplicial operators on generating simplices. -/
def Raw.map {n : ℕ} {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (t : Raw X Y n k) :
    Raw X Y n k' := match t with
  | .b p q r h γ x y v => .b p q r h γ ((X.X p).map θ x) ((Y.X q).map θ y)
      fun i => (Δ[1] : SSet.{u}).map θ (v i)
  | .H p q r h γ x y t s v => .H p q r h γ ((X.X p).map θ x) ((Y.X q).map θ y)
      ((Δ[1] : SSet.{u}).map θ t) ((Δ[1] : SSet.{u}).map θ s)
      fun i => (Δ[1] : SSet.{u}).map θ (v i)

/-- `evr c` commutes with the simplicial operators. -/
theorem evr_map {Z : SSet.SymmetricSpectrum.{u}} (c : HomotopyBimorphism X Y Z) {n : ℕ}
    {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (t : Raw X Y n k) :
    evr c (t.map θ) = (Z.X n).map θ (evr c t) := by
  rcases t with ⟨p, q, r, rfl, γ, x, y, v⟩ | ⟨p, q, r, rfl, γ, x, y, t, s, v⟩
  · refine Eq.trans ?_ (FreeSpectrum.nat_el (Z.act _ γ).hom θ _).symm
    refine congrArg (fun z => (Z.act _ γ).hom.app k' z) ?_
    refine Eq.trans ?_ (FreeSpectrum.iter_map Z θ (p + q) r _ v).symm
    exact congrArg (fun z => iterStructureMap Z.σ (p + q) k' r z _)
      (FreeSpectrum.nat_el (c.b p q (p + q) rfl) θ ⟨x, y⟩).symm
  · refine Eq.trans ?_ (FreeSpectrum.nat_el (Z.act _ γ).hom θ _).symm
    refine congrArg (fun z => (Z.act _ γ).hom.app k' z) ?_
    refine Eq.trans ?_ (FreeSpectrum.iter_map Z θ (p + q + 1) r _ v).symm
    exact congrArg (fun z => iterStructureMap Z.σ (p + q + 1) k' r z _)
      (FreeSpectrum.nat_el (c.H p q) θ ⟨⟨⟨x, y⟩, t⟩, s⟩).symm

variable (X Y) in
/-- Level `n` of `X ∧^h Y`. -/
def level (n : ℕ) : SSet.{u} where
  obj k := Quot (Rel X Y n k)
  map θ := TypeCat.ofHom (Quot.lift (fun t => Quot.mk _ (t.map θ)) fun s t hst =>
    Quot.sound fun Z c => by rw [evr_map, evr_map, hst Z c])
  map_id k := ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quot.ind with | mk t =>
    exact (Quot.sound (r := Rel X Y n k) (a := t.map (𝟙 k)) (b := t) fun Z c => by
      rw [evr_map, FreeSpectrum.map_id_el])
  map_comp {k k' k''} θ θ' := ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quot.ind with | mk t =>
    exact (Quot.sound (r := Rel X Y n k'') (a := t.map (θ ≫ θ')) (b := (t.map θ).map θ')
      fun Z c => by rw [evr_map, evr_map, evr_map, FreeSpectrum.map_comp_el])

/-- Maps out of a level of `X ∧^h Y` are determined on generators. -/
theorem level_hom_ext {n : ℕ} {W : SSet.{u}} {f g : level X Y n ⟶ W}
    (h : ∀ k (t : Raw X Y n k), f.app k (Quot.mk _ t) = g.app k (Quot.mk _ t)) : f = g :=
  NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quot.ind with | mk t => exact h k t)

/-- The map `X ∧^h Y → Z` induced by `c`, on simplices. -/
def evQ {Z : SSet.SymmetricSpectrum.{u}} (c : HomotopyBimorphism X Y Z) {n : ℕ}
    {k : SimplexCategoryᵒᵖ} (x : (level X Y n).obj k) : (Z.X n).obj k :=
  Quot.lift (evr c) (fun _ _ h => h Z c) x

/-- Two simplices of `X ∧^h Y` agreeing under every homotopy bimorphism are equal. -/
theorem level_ext {n : ℕ} {k : SimplexCategoryᵒᵖ} (x y : (level X Y n).obj k)
    (h : ∀ (Z : SSet.SymmetricSpectrum.{u}) (c : HomotopyBimorphism X Y Z),
      evQ c x = evQ c y) : x = y := by
  induction x using Quot.ind
  induction y using Quot.ind
  exact Quot.sound h

/-- `evQ c` commutes with the simplicial operators. -/
theorem evQ_map {Z : SSet.SymmetricSpectrum.{u}} (c : HomotopyBimorphism X Y Z) {n : ℕ}
    {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (x : (level X Y n).obj k) :
    evQ c ((level X Y n).map θ x) = (Z.X n).map θ (evQ c x) := by
  induction x using Quot.ind with | mk t => exact evr_map c θ t

/-- The basepoint `b_{n,0}(∗, ∗)` of level `n`. -/
def baseRaw (n : ℕ) {k : SimplexCategoryᵒᵖ} (s : (𝟙_ SSet.{u}).obj k) : Raw X Y n k :=
  .b n 0 0 rfl 1 ((X.base n).app k s) ((Y.base 0).app k s) Fin.elim0

/-- `evr c` sends the basepoint to the basepoint. -/
theorem evr_base {Z : SSet.SymmetricSpectrum.{u}} (c : HomotopyBimorphism X Y Z) (n : ℕ)
    {k : SimplexCategoryᵒᵖ} (s : (𝟙_ SSet.{u}).obj k) :
    evr c (baseRaw (X := X) (Y := Y) n s) = (Z.base n).app k s := by
  refine (FreeSpectrum.act_one_apply Z n k _).trans ?_
  refine (FreeSpectrum.el (c.base_left n 0 n rfl) k ⟨s, (Y.base 0).app k s⟩).trans ?_
  exact congrArg ((Z.base n).app k)
    ((show ∀ a b : (𝟙_ SSet.{u}).obj k, a = b from fun _ _ => rfl) _ _)

/-- The basepoint of level `n`, as a map. -/
def baseF (n : ℕ) : 𝟙_ SSet.{u} ⟶ level X Y n where
  app k := TypeCat.ofHom fun s => Quot.mk _ (baseRaw n s)
  naturality k k' θ := ConcreteCategory.hom_ext _ _ fun s => Quot.sound fun Z c => by
    rw [evr_map, evr_base, evr_base]
    exact (FreeSpectrum.nat_el (Z.base n) θ s).symm

/-- `γ` acting on a generating simplex. -/
def Raw.act {n : ℕ} {k : SimplexCategoryᵒᵖ} (γ' : Equiv.Perm (Fin n)) (t : Raw X Y n k) :
    Raw X Y n k := match t with
  | .b p q r h γ x y v => .b p q r h (γ' * γ) x y v
  | .H p q r h γ x y t s v => .H p q r h (γ' * γ) x y t s v

/-- `evr c` is equivariant. -/
theorem evr_act {Z : SSet.SymmetricSpectrum.{u}} (c : HomotopyBimorphism X Y Z) {n : ℕ}
    {k : SimplexCategoryᵒᵖ} (γ : Equiv.Perm (Fin n)) (t : Raw X Y n k) :
    evr c (t.act γ) = (Z.act n γ).hom.app k (evr c t) := by
  cases t <;> exact FreeSpectrum.act_mul_apply _ _ _ _ _ _

/-- `γ` acting on level `n`. -/
def actMap (n : ℕ) (γ : Equiv.Perm (Fin n)) : level X Y n ⟶ level X Y n where
  app k := TypeCat.ofHom (Quot.lift (fun t => Quot.mk _ (t.act γ)) fun s t h =>
    Quot.sound fun Z c => by rw [evr_act, evr_act, h Z c])
  naturality k k' θ := ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quot.ind with | mk t => cases t <;> rfl

/-- `actMap` is multiplicative. -/
theorem actMap_mul (n : ℕ) (γ δ : Equiv.Perm (Fin n)) :
    actMap (X := X) (Y := Y) n δ ≫ actMap n γ = actMap n (γ * δ) :=
  level_hom_ext fun k t => by
    cases t with
    | b p q r h ε x y v =>
      change Quot.mk _ (Raw.b p q r h (γ * (δ * ε)) x y v : Raw X Y n k) =
        Quot.mk _ (Raw.b p q r h (γ * δ * ε) x y v)
      rw [mul_assoc]
    | H p q r h ε x y t s v =>
      change Quot.mk _ (Raw.H p q r h (γ * (δ * ε)) x y t s v : Raw X Y n k) =
        Quot.mk _ (Raw.H p q r h (γ * δ * ε) x y t s v)
      rw [mul_assoc]

/-- `actMap` is unital. -/
theorem actMap_one (n : ℕ) : actMap (X := X) (Y := Y) n 1 = 𝟙 _ :=
  level_hom_ext fun k t => by
    cases t with
    | b p q r h ε x y v =>
      change Quot.mk _ (Raw.b p q r h (1 * ε) x y v : Raw X Y n k) =
        Quot.mk _ (Raw.b p q r h ε x y v)
      rw [one_mul]
    | H p q r h ε x y t s v =>
      change Quot.mk _ (Raw.H p q r h (1 * ε) x y t s v : Raw X Y n k) =
        Quot.mk _ (Raw.H p q r h ε x y t s v)
      rw [one_mul]

/-- The `Σₙ`-action on level `n`. -/
def actHom (n : ℕ) : Equiv.Perm (Fin n) →* Aut (level X Y n) where
  toFun γ := ⟨actMap n γ, actMap n γ⁻¹, by rw [actMap_mul, inv_mul_cancel, actMap_one],
    by rw [actMap_mul, mul_inv_cancel, actMap_one]⟩
  map_one' := Iso.ext (actMap_one n)
  map_mul' γ δ := Iso.ext (actMap_mul n γ δ).symm

/-- `evQ c` is equivariant. -/
theorem evQ_act {Z : SSet.SymmetricSpectrum.{u}} (c : HomotopyBimorphism X Y Z) {n : ℕ}
    {k : SimplexCategoryᵒᵖ} (γ : Equiv.Perm (Fin n)) (x : (level X Y n).obj k) :
    evQ c ((actHom n γ).hom.app k x) = (Z.act n γ).hom.app k (evQ c x) := by
  induction x using Quot.ind with | mk t => exact evr_act c γ t

/-- One more structure map after `γ · σʳ`: `(γ + 1) · σʳ⁺¹(z, v, s) = σ(γ · σʳ(z, v), s)`
in any symmetric spectrum. -/
theorem iter_snoc_act (Z : SSet.SymmetricSpectrum.{u}) (m r : ℕ) (k : SimplexCategoryᵒᵖ)
    (γ : Equiv.Perm (Fin (m + r))) (z : (Z.X m).obj k) (v : Fin r → (Δ[1] : SSet.{u}).obj k)
    (s : (Δ[1] : SSet.{u}).obj k) :
    (Z.act (m + r + 1) (Equiv.Perm.blockSum (m + r) 1 (γ, 1))).hom.app k
      (iterStructureMap Z.σ m k (r + 1) z (Fin.snoc (α := fun _ => _) v s)) =
    (Z.σ (m + r)).app k ⟨(Z.act (m + r) γ).hom.app k (iterStructureMap Z.σ m k r z v), s⟩ := by
  have e := Z.equivariant (m + r) 1 γ 1 k (iterStructureMap Z.σ m k r z v) fun _ => s
  refine Eq.trans ?_ e.symm
  change (Z.act _ _).hom.app k ((Z.σ (m + r)).app k ⟨iterStructureMap Z.σ m k r z
    (Fin.init (Fin.snoc (α := fun _ => _) v s)), Fin.snoc (α := fun _ => _) v s (Fin.last r)⟩) =
      (Z.act _ _).hom.app k ((Z.σ (m + r)).app k ⟨iterStructureMap Z.σ m k r z v, s⟩)
  rw [Fin.init_snoc, Fin.snoc_last]

/-- The structure map on a generating simplex, `σ(γ · σʳ(g, v), s) =
(γ + 1) · σʳ⁺¹(g, v, s)`. -/
def Raw.shift {n : ℕ} {k : SimplexCategoryᵒᵖ} (s' : (Δ[1] : SSet.{u}).obj k)
    (t : Raw X Y n k) : Raw X Y (n + 1) k := match t with
  | .b p q r h γ x y v => .b p q (r + 1) (by omega) (Equiv.Perm.blockSum n 1 (γ, 1)) x y
      (Fin.snoc (α := fun _ => _) v s')
  | .H p q r h γ x y t s v => .H p q (r + 1) (by omega) (Equiv.Perm.blockSum n 1 (γ, 1)) x y t s
      (Fin.snoc (α := fun _ => _) v s')

/-- `evr c` commutes with the structure maps. -/
theorem evr_shift {Z : SSet.SymmetricSpectrum.{u}} (c : HomotopyBimorphism X Y Z) {n : ℕ}
    {k : SimplexCategoryᵒᵖ} (t : Raw X Y n k) (s' : (Δ[1] : SSet.{u}).obj k) :
    evr c (t.shift s') = (Z.σ n).app k ⟨evr c t, s'⟩ := by
  rcases t with ⟨p, q, r, rfl, γ, x, y, v⟩ | ⟨p, q, r, rfl, γ, x, y, t, s, v⟩
  · exact iter_snoc_act Z (p + q) r k γ _ v s'
  · exact iter_snoc_act Z (p + q + 1) r k γ _ v s'

/-- The structure maps of `X ∧^h Y`. -/
def σF (n : ℕ) : level X Y n ⊗ Δ[1] ⟶ level X Y (n + 1) where
  app k := TypeCat.ofHom fun xs => Quot.lift (fun t => Quot.mk _ (t.shift xs.2))
    (fun s t h => Quot.sound fun Z c => by rw [evr_shift, evr_shift, h Z c]) xs.1
  naturality k k' θ := ConcreteCategory.hom_ext _ _ fun ⟨x, s⟩ => by
    induction x using Quot.ind with | mk t =>
    refine Quot.sound fun Z c => ?_
    change evr c ((t.map θ).shift _) = evr c ((t.shift s).map θ)
    rw [evr_shift, evr_map, evr_map, evr_shift]
    exact (FreeSpectrum.nat_el (Z.σ n) θ (evr c t, s)).symm

/-- `evQ c` commutes with the structure maps. -/
theorem evQ_σ {Z : SSet.SymmetricSpectrum.{u}} (c : HomotopyBimorphism X Y Z) {n : ℕ}
    {k : SimplexCategoryᵒᵖ} (x : (level X Y n).obj k) (s : (Δ[1] : SSet.{u}).obj k) :
    evQ c ((σF n).app k ⟨x, s⟩) = (Z.σ n).app k ⟨evQ c x, s⟩ := by
  induction x using Quot.ind with | mk t => exact evr_shift c t s

/-- `evQ c` commutes with the iterated structure maps. -/
theorem evQ_iter {Z : SSet.SymmetricSpectrum.{u}} (c : HomotopyBimorphism X Y Z) (n : ℕ)
    (k : SimplexCategoryᵒᵖ) : ∀ (m : ℕ) (x : (level X Y n).obj k)
    (v : Fin m → (Δ[1] : SSet.{u}).obj k),
    evQ c (iterStructureMap σF n k m x v) = iterStructureMap Z.σ n k m (evQ c x) v := by
  intro m
  induction m with
  | zero => intro _ _; rfl
  | succ m ih =>
    intro x v
    refine (evQ_σ c _ _).trans ?_
    exact congrArg (fun y => (Z.σ (n + m)).app k ⟨y, v (Fin.last m)⟩) (ih x (Fin.init v))

variable (X Y) in
/-- The spectrum `X ∧^h Y`: level `n` is generated by the simplices `γ · σʳ(b_{p,q}(x, y), v)`
and `γ · σʳ(H_{p,q}(x, y, t, s), v)`, two generators being identified when every homotopy
bimorphism `(X, Y) → Z` sends them to the same simplex. -/
def hsp : SSet.SymmetricSpectrum.{u} where
  X := level X Y
  base := baseF
  act := actHom
  act_base n γ := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun s =>
    level_ext _ _ fun Z c => by
      change evr c ((baseRaw n s).act γ) = evr c (baseRaw n s)
      rw [evr_act, evr_base]
      exact FreeSpectrum.el (Z.act_base n γ) k s)
  σ := σF
  σ_base n := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨s, t⟩ =>
    level_ext _ _ fun Z c => by
      change evr c ((baseRaw n s).shift t) = evr c (baseRaw (n + 1) _)
      rw [evr_shift, evr_base, evr_base]
      exact FreeSpectrum.el (Z.σ_base n) k ⟨s, t⟩)
  σ_boundary n := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨x, b⟩ =>
    level_ext _ _ fun Z c => by
      refine (evQ_σ c x _).trans ?_
      refine (FreeSpectrum.el (Z.σ_boundary n) k ⟨evQ c x, b⟩).trans ?_
      exact (evr_base c (n + 1) _).symm)
  equivariant n m γ τ k x w := level_ext _ _ fun Z c => by
    rw [evQ_iter, evQ_act, evQ_act, evQ_iter]
    exact Z.equivariant n m γ τ k (evQ c x) w

/-- The map `X ∧^h Y → Z` induced by a homotopy bimorphism `c : (X, Y) → Z`. -/
def desc {Z : SSet.SymmetricSpectrum.{u}} (c : HomotopyBimorphism X Y Z) : hsp X Y ⟶ Z where
  app _ :=
    { app _ := TypeCat.ofHom (evQ c)
      naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun x => evQ_map c θ x }
  base n := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun s => evr_base c n s)
  act _ γ := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun x => evQ_act c γ x)
  σ _ := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun ⟨x, s⟩ => evQ_σ c x s)

/-- The components `b_{p,q} : Xₚ × Y_q → (X ∧^h Y)ₙ` of the universal homotopy
bimorphism, `(x, y) ↦ b_{p,q}(x, y)`. -/
def ιb (p q n : ℕ) (h : p + q = n) : X.X p ⊗ Y.X q ⟶ (hsp X Y).X n where
  app k := TypeCat.ofHom fun xy => Quot.mk _ (.b p q 0 h 1 xy.1 xy.2 Fin.elim0)
  naturality k k' θ := ConcreteCategory.hom_ext _ _ fun ⟨x, y⟩ => by
    change Quot.mk _ (Raw.b p q 0 h 1 _ _ _ : Raw X Y n k') = Quot.mk _ (Raw.b p q 0 h 1 _ _ _)
    congr 2
    exact funext fun i => i.elim0

/-- The homotopies `H_{p,q}` of the universal homotopy bimorphism,
`((x, y), t), s) ↦ H_{p,q}(x, y, t, s)`. -/
def ιH (p q : ℕ) : ((X.X p ⊗ Y.X q) ⊗ Δ[1]) ⊗ Δ[1] ⟶ (hsp X Y).X (p + q + 1) where
  app k := TypeCat.ofHom fun xyts => Quot.mk _
    (.H p q 0 rfl 1 xyts.1.1.1 xyts.1.1.2 xyts.1.2 xyts.2 Fin.elim0)
  naturality k k' θ := ConcreteCategory.hom_ext _ _ fun ⟨⟨⟨x, y⟩, t⟩, s⟩ => by
    change Quot.mk _ (Raw.H p q 0 rfl 1 _ _ _ _ _ : Raw X Y (p + q + 1) k') =
      Quot.mk _ (Raw.H p q 0 rfl 1 _ _ _ _ _)
    congr 2
    exact funext fun i => i.elim0

/-- `b_{p,q}` followed by the induced map is `c.b_{p,q}`. -/
theorem ιb_desc {Z : SSet.SymmetricSpectrum.{u}} (c : HomotopyBimorphism X Y Z) (p q n : ℕ)
    (h : p + q = n) : ιb p q n h ≫ Hom.app (desc c) n = c.b p q n h := by
  subst h
  exact NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨x, y⟩ =>
    FreeSpectrum.act_one_apply Z _ k _)

/-- `H_{p,q}` followed by the induced map is `c.H_{p,q}`. -/
theorem ιH_desc {Z : SSet.SymmetricSpectrum.{u}} (c : HomotopyBimorphism X Y Z) (p q : ℕ) :
    ιH p q ≫ Hom.app (desc c) (p + q + 1) = c.H p q :=
  NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun _ =>
    FreeSpectrum.act_one_apply Z _ k _)

/-- Maps into a level of `X ∧^h Y` agreeing after every induced map are equal. -/
theorem hom_ext_desc {W : SSet.{u}} {n : ℕ} {f g : W ⟶ (hsp X Y).X n}
    (h : ∀ (Z : SSet.SymmetricSpectrum.{u}) (c : HomotopyBimorphism X Y Z),
      f ≫ Hom.app (desc c) n = g ≫ Hom.app (desc c) n) : f = g :=
  NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun w =>
    level_ext _ _ fun Z c => FreeSpectrum.el (h Z c) k w)

variable (X Y) in
/-- The universal homotopy bimorphism `ι : (X, Y) → X ∧^h Y`. -/
def ιHB : HomotopyBimorphism X Y (hsp X Y) where
  b := ιb
  base_left p q n h := hom_ext_desc fun Z c => by
    rw [Category.assoc, ιb_desc, Category.assoc, Hom.base]
    exact c.base_left p q n h
  base_right p q n h := hom_ext_desc fun Z c => by
    rw [Category.assoc, ιb_desc, Category.assoc, Hom.base]
    exact c.base_right p q n h
  equivariant p q n h γ τ := hom_ext_desc fun Z c => by
    rw [Category.assoc, ιb_desc, Category.assoc, Hom.act, ← Category.assoc, ιb_desc]
    exact c.equivariant p q n h γ τ
  σ_right p q := hom_ext_desc fun Z c => by
    rw [Category.assoc, ιb_desc, Category.assoc, Category.assoc, Hom.σ,
      ← comp_whiskerRight_assoc, ιb_desc]
    exact c.σ_right p q
  H := ιH
  H_zero p q := hom_ext_desc fun Z c => by
    rw [Category.assoc, ιH_desc, Category.assoc, Hom.σ, ← comp_whiskerRight_assoc, ιb_desc]
    exact c.H_zero p q
  H_one p q := hom_ext_desc fun Z c => by
    rw [Category.assoc, ιH_desc]
    simp only [Category.assoc]
    rw [Hom.act, reassoc_of% (ιb_desc c)]
    exact c.H_one p q
  H_base_left p q := hom_ext_desc fun Z c => by
    rw [Category.assoc, ιH_desc, Category.assoc, Hom.base]
    exact c.H_base_left p q
  H_base_right p q := hom_ext_desc fun Z c => by
    rw [Category.assoc, ιH_desc, Category.assoc, Hom.base]
    exact c.H_base_right p q
  H_boundary p q := hom_ext_desc fun Z c => by
    rw [Category.assoc, ιH_desc, Category.assoc, Hom.base]
    exact c.H_boundary p q
  H_equivariant p q γ τ := hom_ext_desc fun Z c => by
    rw [Category.assoc, ιH_desc, Category.assoc, Hom.act, ← Category.assoc, ιH_desc]
    exact c.H_equivariant p q γ τ
  H_σ p q := hom_ext_desc (n := p + (q + 1) + 1) fun Z c => by
    rw [Category.assoc, ιH_desc]
    simp only [Category.assoc]
    erw [Hom.act]
    rw [reassoc_of% (Hom.σ (desc c) (p + q + 1)), ← comp_whiskerRight_assoc, ιH_desc]
    exact c.H_σ p q

/-- Every `b`-generator is `γ · σʳ(ι.b(x, y), v)`. -/
theorem decomp_b {p q r : ℕ} {k : SimplexCategoryᵒᵖ} (γ : Equiv.Perm (Fin (p + q + r)))
    (x : (X.X p).obj k) (y : (Y.X q).obj k) (v : Fin r → (Δ[1] : SSet.{u}).obj k) :
    (Quot.mk _ (Raw.b p q r rfl γ x y v) : (level X Y (p + q + r)).obj k) =
      ((hsp X Y).act (p + q + r) γ).hom.app k
        (iterStructureMap (hsp X Y).σ (p + q) k r ((ιb p q (p + q) rfl).app k ⟨x, y⟩) v) :=
  level_ext _ _ fun Z c => by
    refine Eq.trans ?_ (evQ_act c γ _).symm
    refine congrArg (fun z => (Z.act (p + q + r) γ).hom.app k z) ?_
    refine Eq.trans ?_ (evQ_iter c (p + q) k r _ v).symm
    exact congrArg (fun z => iterStructureMap Z.σ (p + q) k r z v)
      (FreeSpectrum.act_one_apply Z _ k _).symm

/-- Every `H`-generator is `γ · σʳ(ι.H(x, y, t, s), v)`. -/
theorem decomp_H {p q r : ℕ} {k : SimplexCategoryᵒᵖ} (γ : Equiv.Perm (Fin (p + q + 1 + r)))
    (x : (X.X p).obj k) (y : (Y.X q).obj k) (t s : (Δ[1] : SSet.{u}).obj k)
    (v : Fin r → (Δ[1] : SSet.{u}).obj k) :
    (Quot.mk _ (Raw.H p q r rfl γ x y t s v) : (level X Y (p + q + 1 + r)).obj k) =
      ((hsp X Y).act (p + q + 1 + r) γ).hom.app k
        (iterStructureMap (hsp X Y).σ (p + q + 1) k r
          ((ιH p q).app k ⟨⟨⟨x, y⟩, t⟩, s⟩) v) :=
  level_ext _ _ fun Z c => by
    refine Eq.trans ?_ (evQ_act c γ _).symm
    refine congrArg (fun z => (Z.act (p + q + 1 + r) γ).hom.app k z) ?_
    refine Eq.trans ?_ (evQ_iter c (p + q + 1) k r _ v).symm
    exact congrArg (fun z => iterStructureMap Z.σ (p + q + 1) k r z v)
      (FreeSpectrum.act_one_apply Z _ k _).symm

end

end HSmash

/-- The homotopy smash product `X ∧^h Y` of any two symmetric spectra of simplicial sets: the
spectrum `HSmash.hsp X Y` with its universal homotopy bimorphism; a homotopy bimorphism `c`
factors through `HSmash.desc c`. -/
noncomputable def homotopySmashProductOf (X Y : SSet.SymmetricSpectrum.{u}) :
    HomotopySmashProduct X Y where
  obj := HSmash.hsp X Y
  ι := HSmash.ιHB X Y
  desc c := HSmash.desc c
  fac_b c p q n h := HSmash.ιb_desc c p q n h
  fac_H c p q := HSmash.ιH_desc c p q
  hom_ext {Z} f g hb hH := by
    refine Hom.ext (funext fun n => HSmash.level_hom_ext fun k t => ?_)
    rcases t with ⟨p, q, r, rfl, γ, x, y, v⟩ | ⟨p, q, r, rfl, γ, x, y, t, s, v⟩
    · rw [HSmash.decomp_b]
      refine (FreeSpectrum.el (Hom.act f _ γ) k _).trans
        (Eq.trans ?_ (FreeSpectrum.el (Hom.act g _ γ) k _).symm)
      refine congrArg (fun z => (Z.act _ γ).hom.app k z) ?_
      refine (FreeSpectrum.hom_iter f (p + q) k r _ v).trans
        (Eq.trans ?_ (FreeSpectrum.hom_iter g (p + q) k r _ v).symm)
      exact congrArg (fun z => iterStructureMap Z.σ (p + q) k r z v)
        (FreeSpectrum.el (hb p q (p + q) rfl) k ⟨x, y⟩)
    · rw [HSmash.decomp_H]
      refine (FreeSpectrum.el (Hom.act f _ γ) k _).trans
        (Eq.trans ?_ (FreeSpectrum.el (Hom.act g _ γ) k _).symm)
      refine congrArg (fun z => (Z.act _ γ).hom.app k z) ?_
      refine (FreeSpectrum.hom_iter f (p + q + 1) k r _ v).trans
        (Eq.trans ?_ (FreeSpectrum.hom_iter g (p + q + 1) k r _ v).symm)
      exact congrArg (fun z => iterStructureMap Z.σ (p + q + 1) k r z v)
        (FreeSpectrum.el (hH p q) k ⟨⟨⟨x, y⟩, t⟩, s⟩)

/-- The homotopy smash product `S ∧^h S` of the sphere spectrum with itself. Level `n` is
generated by the simplices `γ · σʳ(b_{p,q}(x, y), v)` and `γ · σʳ(H_{p,q}(x, y, t, s), v)` with
`x ∈ Sᵖ`, `y ∈ S^q`; the universal homotopy bimorphism is `ι : (S, S) → S ∧^h S`.
See more: Schwede, Symmetric spectra, Exercise E.I.27, p. 202 (pdf p. 203), which defines the
homotopy smash product `X ∧^h Y`; here it is taken for `X = Y = S`, the monoidal unit (the
source prints no example). -/
noncomputable def sphereHomotopySmash :
    HomotopySmashProduct sphereSpectrum.{0} sphereSpectrum.{0} :=
  homotopySmashProductOf _ _

/-- Separation from the degenerate term on record (`∗` as `X ∧^h ∗`, every simplex the
basepoint): in every homotopy smash product of `S` with `S`, the universal `b_{p,q}` sends a pair
of non-base simplices of `Sᵖ` and `S^q` to a non-base simplex, for every `p`, `q`, because the
multiplication of `S` does. -/
theorem homotopySmashProduct_sphere_b_ne_base
    (P : HomotopySmashProduct sphereSpectrum.{0} sphereSpectrum.{0}) {j : SimplexCategoryᵒᵖ}
    {p q : ℕ} (v : OpenCube.{0} p j) (w : OpenCube.{0} q j) :
    (P.ι.b p q (p + q) rfl).app j (some v, some w) ≠ (P.obj.base (p + q)).app j PUnit.unit := by
  intro h
  have h1 := congrArg ((Hom.app (P.desc sphereMulHomotopyBimorphism) (p + q)).app j) h
  have h2 : (Hom.app (P.desc sphereMulHomotopyBimorphism) (p + q)).app j
      ((P.ι.b p q (p + q) rfl).app j (some v, some w)) =
        (sphereMulHomotopyBimorphism.b p q (p + q) rfl).app j (some v, some w) :=
    FreeSpectrum.el (P.fac_b sphereMulHomotopyBimorphism p q (p + q) rfl) j (some v, some w)
  have h3 : (Hom.app (P.desc sphereMulHomotopyBimorphism) (p + q)).app j
      ((P.obj.base (p + q)).app j PUnit.unit) =
        (sphereSpectrum.{0}.base (p + q)).app j PUnit.unit :=
    FreeSpectrum.el (Hom.base (P.desc sphereMulHomotopyBimorphism) (p + q)) j PUnit.unit
  have h4 := sphereMulHomotopyBimorphism_b_some p q j v w
  exact Option.some_ne_none _ (h4.symm.trans (h2.symm.trans (h1.trans h3)))

/-- The separation at the term `sphereHomotopySmash`. -/
theorem sphereHomotopySmash_b_ne_base {j : SimplexCategoryᵒᵖ} (v w : OpenCube.{0} 0 j) :
    (sphereHomotopySmash.ι.b 0 0 0 rfl).app j (some v, some w) ≠
      (sphereHomotopySmash.obj.base 0).app j PUnit.unit :=
  homotopySmashProduct_sphere_b_ne_base _ v w

section FreeShift

attribute [local instance] FreeSpectrum.isRightAdjoint_toSymmetricSequence

/-- `[− ∧ 1 ∧ −] : K ∧ Sⁿ → (FₘK)ₘ₊ₙ`, `x ∧ t ↦ σⁿ(ηₓ, t)`, for every `K`, `m`, `n`, with `Fₘ`
the free functor of the free-spectrum left adjoint `S ⊗ −`. -/
noncomputable def freeShiftMapOf (K : PointedSSet.{u}) (m n : ℕ) :
    letI := FreeSpectrum.isRightAdjoint_toSymmetricSequence.{u}
    FreeShiftMap K m n :=
  ⟨freeShiftAdj K m n, freeShiftAdj_apply K m n⟩

/-- `[− ∧ 1 ∧ −] : S¹ ∧ S¹ → (F₁S¹)₂`, `x ∧ t ↦ σ(ηₓ, t)`: `K = S¹ = Ev₁ S`, `m = 1`, `n = 1`.
See more: Schwede, Symmetric spectra, Exercise E.I.40, p. 205 (pdf p. 206), which relates a map
`b` to `[− ∧ 1 ∧ −]` by adjunction; here `F₂(S¹ ∧ S¹) → F₁S¹` is adjoint to this term: the
source's own case (iii) (same page), at `p = m = n = 1`. `FreeShiftMap K m n` has exactly one
term (`freeShiftMap_adj_eq`). -/
noncomputable def sphereFreeShiftMap :
    letI := FreeSpectrum.isRightAdjoint_toSymmetricSequence.{0}
    FreeShiftMap ((ev 1).obj sphereSpectrum.{0}) 1 1 :=
  freeShiftMapOf _ 1 1

/-- Separation from the basepoint map: `[− ∧ 1 ∧ −]` sends `x ∧ t`, `x` a non-base simplex of
`S¹` and `t` a non-base simplex of `S¹`, to a non-base simplex of `(F₁S¹)₂`; its image under the
map `F₁S¹ → S` adjoint to the identity of `S¹` is `σ(x, t) ≠ ∗` in `S²`. -/
theorem sphereFreeShiftMap_adj_ne_base {k : SimplexCategoryᵒᵖ} (x v : OpenCube.{0} 1 k) :
    letI := FreeSpectrum.isRightAdjoint_toSymmetricSequence.{0}
    sphereFreeShiftMap.adj.right.app k ((pushout.inl (PointedSSet.wedgeInclusion
      ((ev 1).obj sphereSpectrum.{0}) ((ev 1).obj sphereSpectrum.{0})) (toUnit _)).app k
        ⟨some x, some v⟩) ≠
      (((free 1).obj ((ev 1).obj sphereSpectrum.{0})).base (1 + 1)).app k PUnit.unit := by
  rw [sphereFreeShiftMap.adj_apply k (some x) v]
  intro h
  let K := (ev 1).obj sphereSpectrum.{0}
  let φ : (free 1).obj K ⟶ sphereSpectrum.{0} := ((freeAdjunction 1).homEquiv K _).symm (𝟙 K)
  have hφ := Equiv.apply_symm_apply ((freeAdjunction 1).homEquiv K sphereSpectrum.{0}) (𝟙 K)
  rw [Adjunction.homEquiv_unit] at hφ
  have hx : (Hom.app φ 1).app k (((freeAdjunction 1).unit.app K).right.app k (some x)) =
      some x :=
    congrArg (fun f => f.right.app k (some x)) hφ
  have h1 := congrArg ((Hom.app φ (1 + 1)).app k) h
  have h2 : (Hom.app φ (1 + 1)).app k ((((free 1).obj K).base (1 + 1)).app k PUnit.unit) =
      (sphereSpectrum.{0}.base (1 + 1)).app k PUnit.unit :=
    FreeSpectrum.el (Hom.base φ (1 + 1)) k PUnit.unit
  have h3 := FreeSpectrum.hom_iter φ 1 k 1
    (((freeAdjunction 1).unit.app K).right.app k (some x)) v.1
  rw [hx] at h3
  have h4 : iterStructureMap sphereSpectrum.{0}.σ 1 k 1 (some x) v.1 =
      (sphereSpectrum.{0}.σ 1).app k (some x, v.1 (Fin.last 0)) := rfl
  rw [h4, FunctionSpectrumSanity.sphere_σ_some x _ (v.2 _)] at h3
  exact Option.some_ne_none _ (h3.symm.trans (h1.trans h2))

/-- Interim statement about the term (not the source's assertion that `b` is a stable
equivalence): followed by the map `F₁S¹ → S` adjoint to the identity of `S¹`, `[− ∧ 1 ∧ −]` is the
structure map of `S`: `x ∧ t ↦ σ(x, t)` in `S²`, for non-base simplices `x`, `t` of `S¹`. -/
theorem sphereFreeShiftMap_adj_counit {k : SimplexCategoryᵒᵖ} (x v : OpenCube.{0} 1 k) :
    letI := FreeSpectrum.isRightAdjoint_toSymmetricSequence.{0}
    (Hom.app (((freeAdjunction 1).homEquiv ((ev 1).obj sphereSpectrum.{0}) sphereSpectrum.{0}).symm
      (𝟙 _)) (1 + 1)).app k (sphereFreeShiftMap.adj.right.app k ((pushout.inl
        (PointedSSet.wedgeInclusion ((ev 1).obj sphereSpectrum.{0})
          ((ev 1).obj sphereSpectrum.{0})) (toUnit _)).app k ⟨some x, some v⟩)) =
      (sphereSpectrum.{0}.σ 1).app k (some x, v.1 (Fin.last 0)) := by
  rw [sphereFreeShiftMap.adj_apply k (some x) v]
  let K := (ev 1).obj sphereSpectrum.{0}
  let φ : (free 1).obj K ⟶ sphereSpectrum.{0} := ((freeAdjunction 1).homEquiv K _).symm (𝟙 K)
  have hφ := Equiv.apply_symm_apply ((freeAdjunction 1).homEquiv K sphereSpectrum.{0}) (𝟙 K)
  rw [Adjunction.homEquiv_unit] at hφ
  have hx : (Hom.app φ 1).app k (((freeAdjunction 1).unit.app K).right.app k (some x)) =
      some x :=
    congrArg (fun f => f.right.app k (some x)) hφ
  have h3 := FreeSpectrum.hom_iter φ 1 k 1
    (((freeAdjunction 1).unit.app K).right.app k (some x)) v.1
  rw [hx] at h3
  exact h3

end FreeShift

end SSet.SymmetricSpectrum.DerivedSmashProductSanity

namespace SSet.SymmetricSpectrum.DerivedSmashProductSanity

open HomotopyBimorphismModels

/-- A competitor that is not a strict bimorphism in disguise: the homotopy bimorphism
`(S, S) → Z`, `Z = (∗, S², ∗, ∗, …)`, with every `b_{p,q}` the basepoint and
`H₀,₀ : ((S⁰ ∧ S⁰) ∧ S¹) ∧ I₊ → S²`, `((x, y), t), s) ↦ σ²(μ(x, y), t, s)`, the quotient map
onto the `2`-sphere; every other `H_{p,q}` is the basepoint. -/
noncomputable def sphereLoopHomotopyBimorphism :
    HomotopyBimorphism sphereSpectrum.{0} sphereSpectrum.{0} zSp.{0} where
  b _ _ k _ := toUnit _ ≫ zSp.base k
  base_left _ _ _ _ := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  base_right _ _ _ _ := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  equivariant _ _ _ _ _ _ :=
    NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  σ_right _ _ := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  H p q := match p, q with
    | 0, 0 => loopH
    | _, _ => toUnit _ ≫ zSp.base _
  H_zero p q := by
    rcases p with _ | p <;> rcases q with _ | q
    · exact loopH_ι₀.trans
        (NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl))
    all_goals exact NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  H_one p q := by
    rcases p with _ | p <;> rcases q with _ | q
    · exact loopH_ι₁.trans
        (NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl))
    all_goals exact NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  H_base_left p q := by
    rcases p with _ | p <;> rcases q with _ | q
    · exact loopH_base_left
    all_goals exact NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  H_base_right p q := by
    rcases p with _ | p <;> rcases q with _ | q
    · exact loopH_base_right
    all_goals exact NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  H_boundary p q := by
    rcases p with _ | p <;> rcases q with _ | q
    · exact loopH_boundary
    all_goals exact NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  H_equivariant p q γ τ := by
    rcases p with _ | p <;> rcases q with _ | q
    · obtain rfl : γ = 1 := Subsingleton.elim _ _
      obtain rfl : τ = 1 := Subsingleton.elim _ _
      rw [map_one]
      exact NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
    all_goals exact NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  H_σ p q := by
    rcases p with _ | p
    all_goals exact NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

/-- The universal homotopy bimorphism `ι : (S, S) → S ∧^h S` of the sphere spectrum with itself:
`b_{p,q}(x, y)` and `H_{p,q}(x, y, t, s)` are the generating simplices of `S ∧^h S`, two of
them identified only when every homotopy bimorphism out of `(S, S)` agrees on them.
See more: Schwede, Symmetric spectra, Exercise E.I.27, p. 202 (pdf p. 203), which defines the
homotopy smash product `X ∧^h Y` as a homotopy colimit; here `X = Y = S`, the monoidal unit
(the source prints no example), the homotopy bimorphisms are this library's reading, and `ι` is
the universal homotopy bimorphism, this library's reading of that homotopy colimit. -/
noncomputable def sphereUniversalHomotopyBimorphism :
    HomotopyBimorphism sphereSpectrum.{0} sphereSpectrum.{0} sphereHomotopySmash.obj :=
  sphereHomotopySmash.ι

/-- The universal property by which this library reads the source's definition (the source names
no diagram and no homotopy bimorphism, and states no theorem about it), at this term; it
repackages `desc`, `fac_b`, `fac_H`, `hom_ext` of `sphereHomotopySmash`: every
homotopy bimorphism `c : (S, S) → Z` factors through `ι` by exactly one map `S ∧^h S → Z`. -/
theorem sphereUniversalHomotopyBimorphism_universal {Z : SSet.SymmetricSpectrum.{0}}
    (c : HomotopyBimorphism sphereSpectrum.{0} sphereSpectrum.{0} Z) :
    ∃! f : sphereHomotopySmash.obj ⟶ Z,
      (∀ p q k h, sphereUniversalHomotopyBimorphism.b p q k h ≫ Hom.app f k = c.b p q k h) ∧
        ∀ p q, sphereUniversalHomotopyBimorphism.H p q ≫ Hom.app f _ = c.H p q :=
  ⟨sphereHomotopySmash.desc c, ⟨sphereHomotopySmash.fac_b c, sphereHomotopySmash.fac_H c⟩,
    fun _ ⟨hb, hH⟩ => sphereHomotopySmash.hom_ext _ _
      (fun p q k h => (hb p q k h).trans (sphereHomotopySmash.fac_b c p q k h).symm)
      (fun p q => (hH p q).trans (sphereHomotopySmash.fac_H c p q).symm)⟩

/-- The characteristic clause is in earnest at `(p, q) = (0, 0)`: the homotopy `H₀,₀` of `ι` is
not constant along `I₊`, because the competitor `sphereLoopHomotopyBimorphism`, which factors
through `ι`, has the quotient map onto the `2`-sphere there. -/
theorem sphereUniversalHomotopyBimorphism_H_ne_const :
    sphereUniversalHomotopyBimorphism.H 0 0 ≠
      fst _ _ ≫ ι₀ ≫ sphereUniversalHomotopyBimorphism.H 0 0 := by
  intro h
  refine loopH_ne_const.{0} ?_
  have e := congrArg (· ≫ Hom.app (sphereHomotopySmash.desc sphereLoopHomotopyBimorphism)
    (0 + 0 + 1)) h
  simp only [Category.assoc] at e
  rw [show sphereUniversalHomotopyBimorphism = sphereHomotopySmash.ι from rfl,
    sphereHomotopySmash.fac_H] at e
  exact e

/-- The bimorphism part is not trivial: `b₀,₀` of `ι` sends a pair of non-base simplices of `S⁰`
to a non-base simplex. -/
theorem sphereUniversalHomotopyBimorphism_b_ne_base {j : SimplexCategoryᵒᵖ}
    (v w : OpenCube.{0} 0 j) :
    (sphereUniversalHomotopyBimorphism.b 0 0 0 rfl).app j (some v, some w) ≠
      (sphereHomotopySmash.obj.base 0).app j PUnit.unit :=
  sphereHomotopySmash_b_ne_base v w

/-- Separation from the degenerate term on record (`sphereMulHomotopyBimorphism`, a constant
homotopy on a strict bimorphism): `ι` is the constant homotopy bimorphism of no strict
bimorphism `(S, S) → S ∧^h S`. -/
theorem sphereUniversalHomotopyBimorphism_ne_toHomotopyBimorphism
    (c : Bimorphism sphereSpectrum.{0} sphereSpectrum.{0} sphereHomotopySmash.obj) :
    sphereUniversalHomotopyBimorphism ≠ c.toHomotopyBimorphism := by
  intro h
  refine sphereUniversalHomotopyBimorphism_H_ne_const ?_
  rw [h]
  exact toHomotopyBimorphism_H_const c 0 0

end SSet.SymmetricSpectrum.DerivedSmashProductSanity

