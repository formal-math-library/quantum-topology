import Canon.AlgebraicTopology.Spectrum.Symmetric.Operad.Postnikov
import Canon.AlgebraicTopology.Spectrum.Symmetric.Operad.Postnikov.Sanity
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Groupoid
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Homology.ShortComplex.Ab

open CategoryTheory MonoidalCategory Limits

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.Operad.Postnikov

variable (R : Type) [CommRing R]

/-- ℤ-graded `R`-modules. -/
abbrev Gr : Type 1 := Discrete ℤ ⥤ ModuleCat.{0} R

/-- `Discrete ℤ` as a groupoid. -/
abbrev discreteGroupoid : Groupoid (Discrete ℤ) := Groupoid.ofIsGroupoid

instance (X : Gr R) : PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
  letI := discreteGroupoid
  (ihom.adjunction X).leftAdjoint_preservesColimits

section Pow

variable {R} (X : Gr R) (k : Discrete ℤ)

/-- The pure tensor `x₀ ⊗ (x₁ ⊗ ⋯)` in degree `k` of `X^(n)`. -/
def pure : ∀ n, (Fin n → X.obj k) → (rightTensorPow X n).obj k
  | 0, _ => (1 : R)
  | 1, f => f 0
  | n + 2, f => (f 0 ⊗ₜ[R] pure (n + 1) (Fin.tail f) :
      TensorProduct R (X.obj k) ((rightTensorPow X (n + 1)).obj k))

/-- `X^(n)` in degree `k` is the `n`-fold tensor power `⨂_{Fin n} X_k`. -/
def powLin : ∀ n, (rightTensorPow X n).obj k ≃ₗ[R] PiTensorProduct R (fun _ : Fin n => X.obj k)
  | 0 => (PiTensorProduct.isEmptyEquiv (Fin 0)).symm
  | 1 => (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => X.obj k) 0).symm
  | n + 2 => (TensorProduct.congr
        (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => X.obj k) 0).symm
        (powLin (n + 1))).trans
      ((PiTensorProduct.tmulEquiv (R := R) (M := X.obj k)).trans
        (PiTensorProduct.reindex R (fun _ => X.obj k)
          (finSumFinEquiv.trans (finCongr (by omega)))))

theorem powLin_pure : ∀ n (f : Fin n → X.obj k),
    powLin X k n (pure X k n f) = PiTensorProduct.tprod R f
  | 0, f => by
    simp only [powLin, pure]
    apply (PiTensorProduct.isEmptyEquiv (Fin 0)).injective
    rw [PiTensorProduct.isEmptyEquiv_apply_tprod]
    exact LinearEquiv.apply_symm_apply _ _
  | 1, f => (PiTensorProduct.subsingletonEquiv_symm_apply' (R := R) (M := X.obj k) (0 : Fin 1)
      (f 0)).trans (congrArg _ (funext fun i => by rw [Fin.fin_one_eq_zero i]))
  | n + 2, f => by
    have h := powLin_pure (n + 1) (Fin.tail f)
    change PiTensorProduct.reindex R (fun _ => X.obj k) (finSumFinEquiv.trans (finCongr (by omega)))
      (PiTensorProduct.tmulEquiv R (X.obj k)
        ((PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => X.obj k) 0).symm (f 0) ⊗ₜ[R]
          powLin X k (n + 1) (pure X k (n + 1) (Fin.tail f)))) = _
    rw [h, PiTensorProduct.subsingletonEquiv_symm_apply', PiTensorProduct.tmulEquiv_apply,
      PiTensorProduct.reindex_tprod]
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · have hj : (finSumFinEquiv.trans (finCongr (show 1 + (n + 1) = n + 2 by omega))).symm j.succ =
          Sum.inr j := by
        rw [Equiv.symm_trans_apply, finCongr_symm, finCongr_apply,
          show Fin.cast (by omega) j.succ = Fin.natAdd 1 j from Fin.ext (by simp; omega),
          finSumFinEquiv_symm_apply_natAdd]
      rw [hj]
      rfl

theorem swap_pure : ∀ (n i : ℕ) (h : i + 1 < n) (f : Fin n → X.obj k),
    (rightTensorPowSwap X n i h).app k (pure X k n f) =
      pure X k n (f ∘ Equiv.swap ⟨i, by omega⟩ ⟨i + 1, h⟩)
  | 0, _, h, _ => absurd h (by omega)
  | 1, _, h, _ => absurd h (by omega)
  | 2, 0, _, f => by
    change (f 1 ⊗ₜ[R] f 0 : TensorProduct R _ _) =
      ((f (Equiv.swap 0 1 0)) ⊗ₜ[R] f (Equiv.swap 0 1 1) : TensorProduct R _ _)
    simp
  | n + 3, 0, _, f => by
    change (f 1 ⊗ₜ[R] (f 0 ⊗ₜ[R] pure X k (n + 1) (Fin.tail (Fin.tail f))) :
        TensorProduct R _ (TensorProduct R _ _)) =
      (f (Equiv.swap 0 1 0) ⊗ₜ[R] (f (Equiv.swap 0 1 1) ⊗ₜ[R]
        pure X k (n + 1) (Fin.tail (Fin.tail (f ∘ Equiv.swap 0 1)))) :
        TensorProduct R _ (TensorProduct R _ _))
    congr 3
  | 2, _ + 1, h, _ => absurd h (by omega)
  | n + 3, i + 1, h, f => by
    change (f 0 ⊗ₜ[R] (rightTensorPowSwap X (n + 2) i (by omega)).app k
        (pure X k (n + 2) (Fin.tail f)) : TensorProduct R _ _) =
      ((f ∘ Equiv.swap ⟨i + 1, by omega⟩ ⟨i + 1 + 1, h⟩) 0 ⊗ₜ[R]
        pure X k (n + 2) (Fin.tail (f ∘ Equiv.swap ⟨i + 1, by omega⟩ ⟨i + 1 + 1, h⟩)) :
        TensorProduct R _ _)
    rw [swap_pure]
    congr 2
    funext j
    simp only [Fin.tail, Function.comp_apply]
    congr 1
    rw [show (⟨i + 1, by omega⟩ : Fin (n + 3)) = Fin.succ ⟨i, by omega⟩ from rfl,
      show (⟨i + 1 + 1, h⟩ : Fin (n + 3)) = Fin.succ ⟨i + 1, by omega⟩ from rfl,
      (Fin.succ_injective _).swap_apply]

theorem powLin_symm_tprod (n : ℕ) (f : Fin n → X.obj k) :
    (powLin X k n).symm (PiTensorProduct.tprod R f) = pure X k n f := by
  rw [LinearEquiv.symm_apply_eq, powLin_pure]

/-- `σ ∈ Σₙ` permuting the tensor factors of `X^(n)` in degree `k`. -/
def actLin (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (rightTensorPow X n).obj k ≃ₗ[R] (rightTensorPow X n).obj k :=
  (powLin X k n).trans ((PiTensorProduct.reindex R (fun _ => X.obj k) σ).trans (powLin X k n).symm)

theorem actLin_pure (n : ℕ) (σ : Equiv.Perm (Fin n)) (f : Fin n → X.obj k) :
    actLin X k n σ (pure X k n f) = pure X k n (f ∘ σ.symm) := by
  simp only [actLin, LinearEquiv.trans_apply, powLin_pure, PiTensorProduct.reindex_tprod]
  exact powLin_symm_tprod X k n _

/-- Two linear maps out of `X^(n)` in degree `k` agreeing on pure tensors agree. -/
theorem hom_ext_pure {n : ℕ} {M : ModuleCat.{0} R} {g g' : (rightTensorPow X n).obj k ⟶ M}
    (h : ∀ f, g (pure X k n f) = g' (pure X k n f)) : g = g' := by
  ext x
  obtain ⟨y, rfl⟩ := (powLin X k n).symm.surjective x
  have : g.hom ∘ₗ (powLin X k n).symm.toLinearMap = g'.hom ∘ₗ (powLin X k n).symm.toLinearMap :=
    PiTensorProduct.ext (MultilinearMap.ext fun f => by
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
        LinearEquiv.coe_coe, powLin_symm_tprod]
      exact h f)
  exact LinearMap.congr_fun this y

end Pow

section Act

variable {R} (X : Gr R)

/-- `Σₙ` permuting the tensor factors of `X^(n)`: `σ` moves the factor at `j` to `σ j`. -/
def powAct (n : ℕ) : Equiv.Perm (Fin n) →* Aut (rightTensorPow X n) where
  toFun σ := Discrete.natIso fun k => (actLin X k n σ).toModuleIso
  map_one' := Iso.ext (by
    ext k : 2
    refine hom_ext_pure X k fun f => ?_
    exact (actLin_pure X k n 1 f).trans rfl)
  map_mul' σ τ := Iso.ext (by
    ext k : 2
    refine hom_ext_pure X k fun f => ?_
    change actLin X k n (σ * τ) (pure X k n f) = actLin X k n σ (actLin X k n τ (pure X k n f))
    rw [actLin_pure, actLin_pure, actLin_pure]
    rfl)

/-- The permutation action of `Σₙ` on `X^(n)` in graded modules. -/
def powAction (n : ℕ) : TensorPowPermAction X n where
  act := powAct X n
  act_swap i h := by
    ext k : 2
    refine hom_ext_pure X k fun f => ?_
    change actLin X k n _ (pure X k n f) = _
    rw [actLin_pure, swap_pure, Equiv.symm_swap]

end Act

section Setting

variable {R}

/-- `k ↦ 1 + k` on `Discrete ℤ`, inverse `k ↦ k - 1`. -/
def succEquiv : Discrete ℤ ≌ Discrete ℤ :=
  Discrete.equivalence ⟨fun k => 1 + k, fun k => k - 1, fun k => by simp, fun k => by simp⟩

variable (R) in
/-- The shift equivalence of graded modules: `(S¹ ∧ X)_k = X_{k-1}`, inverse `(ΩX)_k = X_{1+k}`. -/
def shiftEquiv : Gr R ≌ Gr R := succEquiv.congrLeft

theorem map_eq_map (X : Gr R) {a b : Discrete ℤ} (g g' : a ⟶ b) : X.map g = X.map g' :=
  congrArg X.map (Subsingleton.elim _ _)

/-- `ker a × coker b`. -/
def kc {A B C D : ModuleCat.{0} R} (a : A ⟶ B) (b : C ⟶ D) : ModuleCat.{0} R :=
  ModuleCat.of R (LinearMap.ker a.hom × (D ⧸ LinearMap.range b.hom))

/-- The map `ker a × coker b → ker a' × coker b'` of compatible squares. -/
def kcMap {A B C D A' B' C' D' : ModuleCat.{0} R} {a : A ⟶ B} {b : C ⟶ D} {a' : A' ⟶ B'}
    {b' : C' ⟶ D'} (p : A ⟶ A') (q : B ⟶ B') (r : C ⟶ C') (s : D ⟶ D') (hp : a ≫ q = p ≫ a')
    (hr : b ≫ s = r ≫ b') : kc a b ⟶ kc a' b' :=
  ModuleCat.ofHom (LinearMap.prodMap
    ((p.hom.comp (LinearMap.ker a.hom).subtype).codRestrict (LinearMap.ker a'.hom) fun x => by
      change a' (p x.1) = 0
      rw [← ConcreteCategory.comp_apply, ← hp, ConcreteCategory.comp_apply,
        show (ConcreteCategory.hom a) x.1 = 0 from x.2, map_zero])
    (Submodule.mapQ _ _ s.hom fun _ ⟨x, hx⟩ =>
      ⟨r x, by
        change b' (r x) = s _
        rw [← hx, ← ConcreteCategory.comp_apply, ← hr, ConcreteCategory.comp_apply]⟩))

/-- The homotopy fibre `F(f)_k = ker f_k × coker f_{1+k}`. -/
def fib (f : Arrow (Gr R)) : Gr R :=
  Discrete.functor fun k => kc (f.hom.app ⟨k⟩) (f.hom.app ⟨1 + k⟩)

/-- The homotopy fibre on arrows. -/
def fibFunctor : Arrow (Gr R) ⥤ Gr R where
  obj := fib
  map φ := Discrete.natTrans fun k => kcMap (φ.left.app k) (φ.right.app k)
    (φ.left.app ⟨1 + k.as⟩) (φ.right.app ⟨1 + k.as⟩)
    (NatTrans.congr_app (Arrow.w φ) k).symm (NatTrans.congr_app (Arrow.w φ) _).symm
  map_id _ := by
    ext k ⟨_, y⟩
    induction y using Submodule.Quotient.induction_on
    rfl
  map_comp _ _ := by
    ext k ⟨_, y⟩
    induction y using Submodule.Quotient.induction_on
    rfl

/-- `coker a × ker b`. -/
def ck {A B C D : ModuleCat.{0} R} (a : A ⟶ B) (b : C ⟶ D) : ModuleCat.{0} R :=
  ModuleCat.of R ((B ⧸ LinearMap.range a.hom) × LinearMap.ker b.hom)

/-- The map `coker a × ker b → coker a' × ker b'` of compatible squares. -/
def ckMap {A B C D A' B' C' D' : ModuleCat.{0} R} {a : A ⟶ B} {b : C ⟶ D} {a' : A' ⟶ B'}
    {b' : C' ⟶ D'} (p : A ⟶ A') (q : B ⟶ B') (r : C ⟶ C') (s : D ⟶ D') (hp : a ≫ q = p ≫ a')
    (hr : b ≫ s = r ≫ b') : ck a b ⟶ ck a' b' :=
  ModuleCat.ofHom (LinearMap.prodMap
    (Submodule.mapQ _ _ q.hom fun _ ⟨x, hx⟩ =>
      ⟨p x, by
        change a' (p x) = q _
        rw [← hx, ← ConcreteCategory.comp_apply, ← hp, ConcreteCategory.comp_apply]⟩)
    ((r.hom.comp (LinearMap.ker b.hom).subtype).codRestrict (LinearMap.ker b'.hom) fun x => by
      change b' (r x.1) = 0
      rw [← ConcreteCategory.comp_apply, ← hr, ConcreteCategory.comp_apply,
        show (ConcreteCategory.hom b) x.1 = 0 from x.2, map_zero]))

/-- The mapping cone `C(f)_k = coker f_k × ker f_{k-1}`. -/
def cone (f : Arrow (Gr R)) : Gr R :=
  Discrete.functor fun k => ck (f.hom.app ⟨k⟩) (f.hom.app ⟨k - 1⟩)

/-- The mapping cone on arrows. -/
def coneFunctor : Arrow (Gr R) ⥤ Gr R where
  obj := cone
  map φ := Discrete.natTrans fun k => ckMap (φ.left.app k) (φ.right.app k)
    (φ.left.app ⟨k.as - 1⟩) (φ.right.app ⟨k.as - 1⟩)
    (NatTrans.congr_app (Arrow.w φ) k).symm (NatTrans.congr_app (Arrow.w φ) _).symm
  map_id _ := by
    ext k ⟨y, _⟩
    induction y using Submodule.Quotient.induction_on
    rfl
  map_comp _ _ := by
    ext k ⟨y, _⟩
    induction y using Submodule.Quotient.induction_on
    rfl

variable (R) in
/-- `S¹ ∧ −`: `(S¹ ∧ X)_k = X_{k-1}`. -/
abbrev susp : Gr R ⥤ Gr R := (shiftEquiv R).functor

variable (R) in
/-- `Ω`: `(ΩX)_k = X_{1+k}`. -/
abbrev loop : Gr R ⥤ Gr R := (shiftEquiv R).inverse

variable (R) in
/-- `π_k X = X_k`, as an abelian group. -/
abbrev naive (k : ℤ) : Gr R ⥤ AddCommGrpCat.{0} :=
  (evaluation _ _).obj ⟨k⟩ ⋙ forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0}

/-- The morphism `a ⟶ b` of `Discrete ℤ` for `a = b`. -/
def dh {a b : Discrete ℤ} (h : a.as = b.as) : a ⟶ b := eqToHom (Discrete.ext h)

/-- The inclusion `D → coker b → ker a × coker b`. -/
def kcIncl {A B C D : ModuleCat.{0} R} (a : A ⟶ B) (b : C ⟶ D) : D ⟶ kc a b :=
  ModuleCat.ofHom ((LinearMap.inr R _ _).comp (LinearMap.range b.hom).mkQ)

/-- The projection `ker a × coker b → A`. -/
def kcProj {A B C D : ModuleCat.{0} R} (a : A ⟶ B) (b : C ⟶ D) : kc a b ⟶ A :=
  ModuleCat.ofHom ((LinearMap.ker a.hom).subtype.comp (LinearMap.fst R _ _))

/-- The inclusion `B → coker a → coker a × ker b`. -/
def ckIncl {A B C D : ModuleCat.{0} R} (a : A ⟶ B) (b : C ⟶ D) : B ⟶ ck a b :=
  ModuleCat.ofHom ((LinearMap.inl R _ _).comp (LinearMap.range a.hom).mkQ)

/-- The projection `coker a × ker b → C`. -/
def ckProj {A B C D : ModuleCat.{0} R} (a : A ⟶ B) (b : C ⟶ D) : ck a b ⟶ C :=
  ModuleCat.ofHom ((LinearMap.ker b.hom).subtype.comp (LinearMap.snd R _ _))

/-- The inclusion `i : ΩY → F(f)`, `y ↦ (0, [y])`. -/
def fiberIncl : Arrow.rightFunc ⋙ loop R ⟶ fibFunctor where
  app f := Discrete.natTrans fun k => kcIncl (f.hom.app k) (f.hom.app ⟨1 + k.as⟩)
  naturality _ _ _ := by
    ext k y
    exact Prod.ext (Subtype.ext (map_zero _).symm) rfl

/-- The projection `p : F(f) → X`, `(x, c) ↦ x`. -/
def fiberProj : (fibFunctor : Arrow (Gr R) ⥤ Gr R) ⟶ Arrow.leftFunc where
  app f := Discrete.natTrans fun k => kcProj (f.hom.app k) (f.hom.app ⟨1 + k.as⟩)
  naturality _ _ _ := by
    ext k y
    rfl

/-- The inclusion `Y → C(f)`, `y ↦ ([y], 0)`. -/
def coneIncl : Arrow.rightFunc ⟶ (coneFunctor : Arrow (Gr R) ⥤ Gr R) where
  app f := Discrete.natTrans fun k => ckIncl (f.hom.app k) (f.hom.app ⟨k.as - 1⟩)
  naturality _ _ _ := by
    ext k y
    exact Prod.ext rfl (Subtype.ext (map_zero _).symm)

/-- The projection `C(f) → S¹ ∧ X`, `(c, x) ↦ x`. -/
def coneProj : coneFunctor ⟶ Arrow.leftFunc ⋙ susp R where
  app f := Discrete.natTrans fun k => ckProj (f.hom.app k) (f.hom.app ⟨k.as - 1⟩)
  naturality _ _ _ := by
    ext k y
    rfl

/-- Transport of kernels along a morphism of degrees. -/
def kerTr {X Y : Gr R} (f : X ⟶ Y) {a b : Discrete ℤ} (g : a ⟶ b) :
    LinearMap.ker (f.app a).hom →ₗ[R] LinearMap.ker (f.app b).hom :=
  ((X.map g).hom.comp (LinearMap.ker (f.app a).hom).subtype).codRestrict _ fun x => by
    change f.app b (X.map g x.1) = 0
    rw [← ConcreteCategory.comp_apply, f.naturality, ConcreteCategory.comp_apply,
      show (ConcreteCategory.hom (f.app a)) x.1 = 0 from x.2, map_zero]

theorem kerTr_kerTr {X Y : Gr R} (f : X ⟶ Y) {a b : Discrete ℤ} (g : a ⟶ b) (g' : b ⟶ a)
    (x : LinearMap.ker (f.app a).hom) : kerTr f g' (kerTr f g x) = x := by
  refine Subtype.ext ?_
  change X.map g' (X.map g x.1) = x.1
  rw [← ConcreteCategory.comp_apply, ← X.map_comp, map_eq_map X _ (𝟙 _), X.map_id]
  rfl

/-- `F(f)_k → (Ω C(f))_k`, `(x, c) ↦ (-c, x)`. -/
def fiberToLoopConeApp (f : Arrow (Gr R)) (k : Discrete ℤ) :
    kc (f.hom.app k) (f.hom.app ⟨1 + k.as⟩) ⟶
      ck (f.hom.app ⟨1 + k.as⟩) (f.hom.app ⟨1 + k.as - 1⟩) :=
  ModuleCat.ofHom (LinearMap.prod ((-LinearMap.id).comp (LinearMap.snd R _ _))
    ((kerTr f.hom (dh (by simp))).comp (LinearMap.fst R _ _)))

/-- The inverse of `fiberToLoopConeApp`, `(c, x) ↦ (x, -c)`. -/
def fiberToLoopConeInv (f : Arrow (Gr R)) (k : Discrete ℤ) :
    ck (f.hom.app ⟨1 + k.as⟩) (f.hom.app ⟨1 + k.as - 1⟩) ⟶
      kc (f.hom.app k) (f.hom.app ⟨1 + k.as⟩) :=
  ModuleCat.ofHom (LinearMap.prod ((kerTr f.hom (dh (by simp))).comp (LinearMap.snd R _ _))
    ((-LinearMap.id).comp (LinearMap.fst R _ _)))

/-- The comparison `F(f) → Ω C(f)`. -/
def fiberToLoopCone : fibFunctor ⟶ coneFunctor ⋙ loop R where
  app f := Discrete.natTrans fun k => fiberToLoopConeApp f k
  naturality f g φ := by
    ext k ⟨x, c⟩
    induction c using Submodule.Quotient.induction_on
    refine Prod.ext ?_ (Subtype.ext ?_)
    · change Submodule.Quotient.mk (-_) = Submodule.Quotient.mk (φ.right.app _ (-_))
      rw [map_neg]
    · exact (NatTrans.naturality_apply φ.left _ x.1).symm

/-- Elementwise criterion for exactness of `A → B → D` in `AddCommGrpCat`. -/
theorem exact_mk₂ {A B D : AddCommGrpCat.{0}} (a : A ⟶ B) (b : B ⟶ D) (w : ∀ x, b (a x) = 0)
    (h : ∀ y, b y = 0 → ∃ x, a x = y) : (ComposableArrows.mk₂ a b).Exact :=
  ComposableArrows.exact₂_mk _ (AddCommGrpCat.ext w) ((ShortComplex.ab_exact_iff _).2 h)

/-- Four arrows are exact when each consecutive pair is. -/
theorem exact_mk₄ {A₀ A₁ A₂ A₃ A₄ : AddCommGrpCat.{0}} (a : A₀ ⟶ A₁) (b : A₁ ⟶ A₂) (c : A₂ ⟶ A₃)
    (d : A₃ ⟶ A₄) (h₁ : (ComposableArrows.mk₂ a b).Exact) (h₂ : (ComposableArrows.mk₂ b c).Exact)
    (h₃ : (ComposableArrows.mk₂ c d).Exact) : (ComposableArrows.mk₄ a b c d).Exact :=
  ComposableArrows.exact_of_δ₀ h₁ (ComposableArrows.exact_of_δ₀ h₂ h₃)

variable (R) in
/-- The part of `R` in degree `j` of `F_m Sⁿ`: all of `R` if `j = n - m`, else `0`. -/
def freeSub (m n : ℕ) (j : ℤ) : Submodule R R where
  carrier := {z | j ≠ (n : ℤ) - m → z = 0}
  zero_mem' _ := rfl
  add_mem' ha hb h := by rw [ha h, hb h, add_zero]
  smul_mem' c _ ha h := by rw [ha h, smul_zero]

variable (R) in
/-- The free spectrum `F_m Sⁿ`: `R` in degree `n - m`, `0` elsewhere. -/
def free (m n : ℕ) : Gr R := Discrete.functor fun j => ModuleCat.of R (freeSub R m n j)

variable (R) in
/-- The generator of `(F_m Sⁿ)_{n-m} = R`. -/
def freeGen (m n : ℕ) : freeSub R m n ((n : ℤ) - m) := ⟨1, fun h => absurd rfl h⟩

/-- The map `F_m Sⁿ → X` classifying `x ∈ X_{n-m}`. -/
def freeMap (m n : ℕ) (X : Gr R) (x : X.obj ⟨(n : ℤ) - m⟩) : free R m n ⟶ X :=
  Discrete.natTrans fun j => ModuleCat.ofHom
    { toFun := fun g => if h : j.as = (n : ℤ) - m then (g : R) • X.map (dh h.symm) x else 0
      map_add' := fun g g' => by split_ifs <;> simp [add_smul]
      map_smul' := fun c g => by split_ifs <;> simp [mul_smul] }

variable (R) in
/-- The graded model of the homotopy setting: `π_k X = X_k`, the stable equivalences the
isomorphisms, `S¹ ∧ −` and `Ω` the shifts, `F_m Sⁿ = R` in degree `n - m`, homotopy fibre
`F(f)_k = ker f_k × coker f_{1+k}` and mapping cone `C(f)_k = coker f_k × ker f_{k-1}`. -/
def gradedSetting : SymmetricSpectrum.HomotopySetting.{0} (Gr R) where
  naive := naive R
  stableEquivalence := MorphismProperty.isomorphisms _
  IsOmegaSpectrum _ := True
  hasTwoOutOfThreeProperty := inferInstance
  stableEquivalence_of_isIso_naive f h := by
    have : ∀ k, IsIso (f.app k) := fun k => by
      have := h k.as
      rw [ConcreteCategory.isIso_iff_bijective] at this ⊢
      exact this
    exact (NatIso.isIso_of_isIso_app f : IsIso f)
  Q := 𝟭 _
  η := 𝟙 _
  isOmegaSpectrum_Q _ := trivial
  stableEquivalence_η X := (inferInstance : IsIso (𝟙 X))
  stableEquivalence_Q _ hf := hf
  isIso_naive k _ _ f hf _ _ := by
    have : IsIso f := hf
    exact (inferInstance : IsIso ((naive R k).map f))
  susp := susp R
  loop := loop R
  adj := (shiftEquiv R).toAdjunction
  stableEquivalence_susp f hf := by
    have : IsIso f := hf
    exact (inferInstance : IsIso ((susp R).map f))
  stableEquivalence_loop f hf := by
    have : IsIso f := hf
    exact (inferInstance : IsIso ((loop R).map f))
  stableEquivalence_unit X := (inferInstance : IsIso ((shiftEquiv R).unit.app X))
  isOmegaSpectrum_loop _ := trivial
  naiveSusp k :=
    { app := fun X => (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0}).map
        (X.map (dh (show k = 1 + k - 1 by omega)))
      naturality := fun _ _ f => by
        exact (((forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0}).map_comp _ _).symm.trans
          (congrArg (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0}).map (f.naturality _).symm)).trans
          ((forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0}).map_comp _ _) }
  naiveLoop _ := Iso.refl _
  naiveSusp_comp_naiveLoop_inv_app k X := by
    refine (Category.comp_id _).trans
      (congrArg (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0}).map ?_)
    simp [shiftEquiv]
    exact map_eq_map X _ _
  free := free R
  freeClass m n X f := f.app ⟨(n : ℤ) - m⟩ (freeGen R m n)
  freeClass_comp _ _ _ _ _ _ := rfl
  freeClass_surjective m n X _ x := ⟨freeMap m n X x, by
    change (if h : (n : ℤ) - m = (n : ℤ) - m then ((1 : R)) • X.map (dh h.symm) x else 0) = x
    rw [dif_pos rfl, one_smul, dh, eqToHom_refl, X.map_id]
    rfl⟩
  sphere := free R 0 0
  sphereIso := Iso.refl _
  fiber := fibFunctor
  fiberIncl := fiberIncl
  fiberProj := fiberProj
  exact_naive_fiber k X Y f := by
    refine exact_mk₄ _ _ _ _ ?_ ?_ ?_
    · exact exact_mk₂ _ _ (fun x => x.1.2) (fun y hy => ⟨(⟨y, hy⟩, 0), rfl⟩)
    · exact exact_mk₂ _ _
        (fun x => Prod.ext rfl ((Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩))
        (fun _ hy => (Submodule.Quotient.mk_eq_zero _).1 (congrArg Prod.snd hy))
    · exact exact_mk₂ _ _ (fun _ => rfl) (fun z hz => by
        obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ z.2
        exact ⟨y, Prod.ext (Subtype.ext hz.symm) hy⟩)
  stableEquivalence_fiber_map φ hl hr := by
    have : IsIso φ.left := hl
    have : IsIso φ.right := hr
    have := Arrow.isIso_of_isIso_left_of_isIso_right φ
    exact (inferInstance : IsIso (fibFunctor.map φ))
  isOmegaSpectrum_fiber _ _ := trivial
  cone := coneFunctor
  coneIncl := coneIncl
  coneProj := coneProj
  exact_naive_cone k X Y f := by
    refine exact_mk₄ _ _ _ _ ?_ ?_ ?_
    · exact exact_mk₂ _ _
        (fun x => Prod.ext ((Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩) rfl)
        (fun _ hy => (Submodule.Quotient.mk_eq_zero _).1 (congrArg Prod.fst hy))
    · exact exact_mk₂ _ _ (fun _ => rfl) (fun z hz => by
        obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ z.1
        exact ⟨y, Prod.ext hy (Subtype.ext hz.symm)⟩)
    · exact exact_mk₂ _ _ (fun x => x.2.2) (fun y hy => ⟨(0, ⟨y, hy⟩), rfl⟩)
  stableEquivalence_cone_map φ hl hr := by
    have : IsIso φ.left := hl
    have : IsIso φ.right := hr
    have := Arrow.isIso_of_isIso_left_of_isIso_right φ
    exact (inferInstance : IsIso (coneFunctor.map φ))
  fiberToLoopCone := fiberToLoopCone
  stableEquivalence_fiberToLoopCone f := by
    have : ∀ k, IsIso ((fiberToLoopCone.app f).app k) := fun k =>
      ⟨fiberToLoopConeInv f k, by
        ext ⟨x, c⟩
        exact Prod.ext (kerTr_kerTr _ _ _ x) (neg_neg c), by
        ext ⟨c, x⟩
        exact Prod.ext (neg_neg c) (kerTr_kerTr _ _ _ x)⟩
    exact (NatIso.isIso_of_isIso_app (fiberToLoopCone.app f) : IsIso _)
  map_fiberIncl_comp_fiberToLoopCone k f := by
    ext y
    exact Prod.ext rfl (Subtype.ext ((map_zero _).trans neg_zero.symm))
  map_fiberToLoopCone_comp_loop_map_coneProj k f := by
    ext x
    change (f.left.map (dh (show k = 1 + k - 1 by omega))) x.1.1 =
      ((shiftEquiv R).unit.app f.left).app ⟨k⟩ x.1.1
    simp [shiftEquiv]
    rw [map_eq_map f.left (succEquiv.unit.app _) (dh (show k = 1 + k - 1 by omega))]
    rfl

end Setting

section InitialOperad

open MonoidalOperad

variable {R}

variable (R) in
/-- The initial operad `oS` in graded modules: `oS(1) = 𝟙`, `oS(n) = 0` for `n ≠ 1`; its algebras
are just the objects (Schwede, Remark 7.10). -/
abbrev oS : MonoidalOperad (Gr R) := MonoidalOperad.initial (Gr R)

/-- `0 ⊗ Z` is initial. -/
def isInitialZeroTensor (Z : Gr R) : IsInitial ((⊥_ (Gr R)) ⊗ Z) :=
  isInitialTensorRight Z initialIsInitial

/-- The summand inclusions `ιₖ : oS(k) ⊗ X^(k) → X`: the unitor for `k = 1`, out of `0` else. -/
def initι : ∀ (k : ℕ) (X : Gr R), (oS R).ops k ⊗ rightTensorPow X k ⟶ (Monad.id (Gr R)).obj X
  | 0, X => (isInitialZeroTensor (rightTensorPow X 0)).to X
  | 1, X => (λ_ X).hom
  | k + 2, X => (isInitialZeroTensor (rightTensorPow X (k + 2))).to X

variable (R) in
/-- `O[-]` of the initial operad in graded modules: `oS[X] = ⋁ₖ oS(k) ⊗_{Σₖ} X^(k) = 𝟙 ⊗ X = X`,
the identity monad, with `ι₁` the unitor. -/
def initMonadStructure : (oS R).MonadStructure where
  toMonad := Monad.id (Gr R)
  powAction := powAction
  ι := initι
  ι_naturality k X Y f := by
    rcases k with _ | _ | k
    · exact (isInitialZeroTensor _).hom_ext _ _
    · exact leftUnitor_naturality f
    · exact (isInitialZeroTensor _).hom_ext _ _
  ι_invariant k X σ := by
    rcases k with _ | _ | k
    · exact (isInitialZeroTensor _).hom_ext _ _
    · have hσ : σ = 1 := Equiv.ext fun i => Fin.ext (by have := (σ i).2; have := i.2; omega)
      rw [hσ, map_one, map_one]
      change (𝟙 _ ⊗ₘ 𝟙 _) ≫ _ = _
      simp
    · exact (isInitialZeroTensor _).hom_ext _ _
  existsUnique_desc X Y f _ := by
    refine ⟨(λ_ X).inv ≫ f 1, fun k => ?_, fun g hg => ?_⟩
    · rcases k with _ | _ | k
      · exact (isInitialZeroTensor _).hom_ext _ _
      · exact (λ_ X).hom_inv_id_assoc (f 1)
      · exact (isInitialZeroTensor _).hom_ext _ _
    · rw [← hg 1]
      exact ((λ_ X).inv_hom_id_assoc g).symm
  η_app X := by
    change 𝟙 X = (λ_ X).inv ≫ (𝟙 (𝟙_ (Gr R)) ▷ X) ≫ (λ_ X).hom
    simp
  μ_slot X m n := by
    rcases m with _ | m
    · rcases n with _ | _ | n
      · exact (isInitialTensorLeft _ (isInitialTensorRight _ (isInitialZeroTensor _))).hom_ext _ _
      · change 𝟙_ (Gr R) ◁ ((λ_ X).hom ▷ 𝟙_ (Gr R) ≫ (ρ_ X).hom) ≫ (λ_ X).hom ≫ 𝟙 X =
          𝟙_ (Gr R) ◁ (α_ (𝟙_ (Gr R)) X (𝟙_ (Gr R))).hom ≫
            (α_ (𝟙_ (Gr R)) (𝟙_ (Gr R)) (X ⊗ 𝟙_ (Gr R))).inv ≫
            ((λ_ (𝟙_ (Gr R))).hom ▷ (X ⊗ 𝟙_ (Gr R))) ≫ (𝟙 (𝟙_ (Gr R)) ▷ (X ⊗ 𝟙_ (Gr R))) ≫
            (𝟙_ (Gr R) ◁ ((𝟙 X ▷ 𝟙_ (Gr R)) ≫ (ρ_ X).hom ≫ 𝟙 X)) ≫ (λ_ X).hom ≫ 𝟙 X
        monoidal
      · exact (isInitialTensorLeft _ (isInitialTensorRight _ (isInitialZeroTensor _))).hom_ext _ _
    · exact (isInitialZeroTensor _).hom_ext _ _

end InitialOperad

section Truncation

variable {R} (n : ℕ)

/-- The part of `X_k` killed by `τ≤n`: all of `X_k` for `k > n`, `0` for `k ≤ n`. -/
def killSub (X : Gr R) (k : Discrete ℤ) : Submodule R (X.obj k) where
  carrier := {x | k.as ≤ n → x = 0}
  zero_mem' _ := rfl
  add_mem' ha hb h := by rw [ha h, hb h, add_zero]
  smul_mem' c _ ha h := by rw [ha h, smul_zero]

/-- The Postnikov section `τ≤n X` of a graded module: `X_k` for `k ≤ n`, `0` for `k > n`. -/
def truncObj (X : Gr R) : Gr R :=
  Discrete.functor fun k => ModuleCat.of R (X.obj ⟨k⟩ ⧸ killSub n X ⟨k⟩)

/-- `τ≤n` on morphisms. -/
def truncMap {X Y : Gr R} (f : X ⟶ Y) : truncObj n X ⟶ truncObj n Y :=
  Discrete.natTrans fun k => ModuleCat.ofHom (Submodule.mapQ _ _ (f.app k).hom fun x hx h => by
    change f.app k x = 0
    rw [hx h, map_zero])

/-- The functor `τ≤n` on graded modules. -/
def trunc : Gr R ⥤ Gr R where
  obj := truncObj n
  map := truncMap n
  map_id _ := by
    ext k y
    induction y using Submodule.Quotient.induction_on
    rfl
  map_comp _ _ := by
    ext k y
    induction y using Submodule.Quotient.induction_on
    rfl

/-- The projection `X → τ≤n X`. -/
def toTrunc : 𝟭 (Gr R) ⟶ trunc n where
  app X := Discrete.natTrans fun k => ModuleCat.ofHom (killSub n X k).mkQ
  naturality _ _ _ := by
    ext k y
    rfl

/-- The structure map of an algebra over the identity monad is the identity, so `τ≤n` of it is. -/
theorem truncAlg_a_eq (A : (initMonadStructure R).Algebra) : (trunc n).map A.a = 𝟙 _ :=
  (congrArg (trunc n).map ((Category.id_comp _).symm.trans A.unit)).trans ((trunc n).map_id _)

variable (R) in
/-- `τ≤n` on algebras over the identity monad `oS[-]`: `(A, a) ↦ (τ≤n A, τ≤n a)`. -/
def truncAlg : (initMonadStructure R).Algebra ⥤ (initMonadStructure R).Algebra where
  obj A :=
    { A := (trunc n).obj A.A
      a := (trunc n).map A.a
      unit := (Category.id_comp _).trans (truncAlg_a_eq n A)
      assoc := (Category.id_comp _).trans ((Category.comp_id _).symm.trans
        (congrArg (fun g => (trunc n).map A.a ≫ g) (truncAlg_a_eq n A).symm)) }
  map f :=
    { f := (trunc n).map f.f
      h := ((trunc n).map_comp f.f _).symm.trans ((congrArg (trunc n).map f.h).trans
        ((trunc n).map_comp _ f.f)) }

variable (R) in
/-- The natural map `A → τ≤n A` of `oS`-algebras. -/
def toTruncAlg : 𝟭 (initMonadStructure R).Algebra ⟶ truncAlg R n where
  app A :=
    { f := (toTrunc n).app A.A
      h := ((toTrunc n).naturality A.a).symm }
  naturality _ _ f := Monad.Algebra.Hom.ext ((toTrunc n).naturality f.f)

end Truncation

section Algebras

open HomotopicalAlgebra

/-- The initial `oS`-algebra: `0` with its identity structure map. -/
def initialAlg : (initMonadStructure R).Algebra where
  A := ⊥_ (Gr R)
  a := 𝟙 _
  unit := Category.id_comp _
  assoc := rfl

/-- `0` is the initial `oS`-algebra. -/
def initialAlgIsInitial : IsInitial (initialAlg R) :=
  IsInitial.ofUniqueHom (fun B => ⟨initial.to B.A, initialIsInitial.hom_ext _ _⟩)
    (fun _ _ => Monad.Algebra.Hom.ext (initialIsInitial.hom_ext _ _))

instance : HasInitial (initMonadStructure R).Algebra := (initialAlgIsInitial R).hasInitial

/-- Every morphism of `oS`-algebras is a cofibration: every algebra is cofibrant. -/
instance : CategoryWithCofibrations (initMonadStructure R).Algebra := ⟨⊤⟩

end Algebras

section Model

open MonoidalOperad.MonadStructure

/-- The `n`-th Postnikov section of `oS`-algebras in graded `R`-modules: `τ≤n`, with the
projection `A → τ≤n A`. -/
def postnikovSection (n : ℕ) :
    PostnikovSection (gradedSetting R) (initMonadStructure R) n where
  functor := truncAlg R n
  toSection := toTruncAlg R n
  isZero_trueHomotopy A _ _ k hk := by
    have : Subsingleton (A.A.obj ⟨k⟩ ⧸ killSub n A.A ⟨k⟩) := ⟨fun a b => by
      induction a using Submodule.Quotient.induction_on
      induction b using Submodule.Quotient.induction_on
      rw [Submodule.Quotient.eq]
      exact fun h => absurd h (by simp only; omega)⟩
    exact @AddCommGrpCat.isZero_of_subsingleton _ this
  isIso_trueHomotopy_map A _ _ k hk := by
    rw [ConcreteCategory.isIso_iff_bijective]
    refine ⟨fun x y hxy => ?_, fun y => Submodule.Quotient.mk_surjective _ y⟩
    exact sub_eq_zero.1 ((Submodule.Quotient.eq _).1 hxy hk)

/-- The `oS`-algebra on a graded module `X`: `X` with the identity structure map. -/
def algOf (X : Gr R) : (initMonadStructure R).Algebra where
  A := X
  a := 𝟙 X
  unit := Category.id_comp _
  assoc := rfl

/-- The first Postnikov section `τ≤1` of `oS`-algebras in graded abelian groups: `P₁ A = τ≤1 A`
(`A_k` for `k ≤ 1`, `0` for `k ≥ 2`) with the projection `A → τ≤1 A`. Not the source's
`O`-algebras in `Sp^Σ`. -/
def gradedPostnikovSection : PostnikovSection (gradedSetting ℤ) (initMonadStructure ℤ) 1 :=
  postnikovSection ℤ 1

/-- `τ≤1` really kills `π₂`: on the algebra `F₀S²` (`ℤ` in degree `2`), connective and
cofibrant with `π₂ = ℤ ≠ 0`, the map `A → τ≤1 A` is not an isomorphism. -/
theorem not_isIso_gradedPostnikovSection_toSection :
    ¬ IsIso (gradedPostnikovSection.toSection.app (algOf ℤ (free ℤ 0 2))) := by
  refine PostnikovSection.not_isIso_toSection_app _ _ (fun k hk => ?_) ⟨trivial⟩ fun h => ?_
  · have : Subsingleton (freeSub ℤ 0 2 k) :=
      ⟨fun a b => Subtype.ext ((a.2 (by omega)).trans (b.2 (by omega)).symm)⟩
    exact @AddCommGrpCat.isZero_of_subsingleton _ this
  · let g : freeSub ℤ 0 2 (((1 : ℕ) : ℤ) + 1) := ⟨1, fun h => absurd (by norm_num) h⟩
    have := congrArg Subtype.val (ConcreteCategory.congr_hom (h.eq_of_src (𝟙 _) 0) g)
    exact one_ne_zero this

end Model

end HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.Operad.Postnikov
