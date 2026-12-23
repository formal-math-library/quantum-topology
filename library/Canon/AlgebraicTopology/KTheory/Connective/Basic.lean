import Canon.AlgebraicTopology.Spectrum.Symmetric.Permutative
import Canon.AlgebraicTopology.SimplicialSpace.Realization
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.Analysis.Quaternion
import Mathlib.Data.Matrix.Block
import Mathlib.Topology.Instances.Matrix


open CategoryTheory MonoidalCategory Opposite FinBasedSet Simplicial

noncomputable section

namespace CategoryTheory.PermutativeCategory

variable (C : Type) [SmallCategory C] [MonoidalCategory C] [SymmetricCategory C]

variable [∀ a b : C, TopologicalSpace (a ⟶ b)]

class IsTopological : Prop where
  continuous_comp (a b c : C) : Continuous fun p : (a ⟶ b) × (b ⟶ c) => p.1 ≫ p.2
  continuous_tensorHom (a b c d : C) : Continuous fun p : (a ⟶ b) × (c ⟶ d) => p.1 ⊗ₘ p.2

variable {C}

def nerveCoord {A : FinBasedSet} {k : ℕ} (F : ComposableArrows (SumDiagram C A) k) :
    ({p : Fin (k + 1) × Fin (k + 1) // p.1 ≤ p.2} → Index A → Σ a b : C, a ⟶ b) ×
      (Fin (k + 1) → {q : Index A × Index A // Disjoint q.1.1 q.2.1} → Σ a b : C, a ⟶ b) :=
  (fun p S => ⟨_, _, (F.map (homOfLE p.2)).f S⟩,
    fun i q => ⟨_, _, ((F.obj i).ρ q.1.1 q.1.2 q.2).hom⟩)

instance nerveTopology (A : FinBasedSet) (k : ℕ) :
    TopologicalSpace (ComposableArrows (SumDiagram C A) k) :=
  .induced nerveCoord inferInstance

variable (C)

def nerveSpace : FinBasedSet ⥤ SimplicialObject TopCat.{0} where
  obj A :=
    { obj k := TopCat.of (ComposableArrows (SumDiagram C A) k.unop.len)
      map {k l} θ := TopCat.ofHom ⟨(nerve (SumDiagram C A)).map θ, by
        let f := θ.unop.toOrderHom
        have hc : Continuous (nerveCoord (C := C) (A := A) (k := k.unop.len)) :=
          continuous_induced_dom
        refine continuous_induced_rng.2 (Continuous.prodMk (continuous_pi fun p =>
          continuous_pi fun S => ?_) (continuous_pi fun i => continuous_pi fun q => ?_))
        · exact ((continuous_apply_apply _ S).comp (continuous_fst.comp hc) :
            Continuous fun F => (nerveCoord F).1 ⟨(f p.1.1, f p.1.2), f.monotone p.2⟩ S)
        · exact ((continuous_apply_apply _ q).comp (continuous_snd.comp hc) :
            Continuous fun F => (nerveCoord F).2 (f i) q)⟩
      map_id _ := rfl
      map_comp _ _ := rfl }
  map {A B} α :=
    { app k := TopCat.ofHom ⟨(nerveMap (SumDiagram.map C α)).app k, by
        have hc : Continuous (nerveCoord (C := C) (A := A) (k := k.unop.len)) :=
          continuous_induced_dom
        refine continuous_induced_rng.2 (Continuous.prodMk (continuous_pi fun p =>
          continuous_pi fun S => ?_) (continuous_pi fun i => continuous_pi fun q => ?_))
        · exact ((continuous_apply_apply p _).comp (continuous_fst.comp hc) :
            Continuous fun F => (nerveCoord F).1 p (S.pre α))
        · exact ((continuous_apply_apply i _).comp (continuous_snd.comp hc) :
            Continuous fun F => (nerveCoord F).2 i ⟨(q.1.1.pre α, q.1.2.pre α), q.2.preimage _⟩)⟩
      naturality _ _ _ := rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

def diagSpace (n : ℕ) : SimplicialObject TopCat.{0} :=
  (𝟭 SimplexCategoryᵒᵖ).prod' (𝟭 SimplexCategoryᵒᵖ) ⋙
    Functor.uncurry.obj (SSet.SymmetricSpectrum.sphereFinBased n ⋙ nerveSpace C)

def levelSpace (n : ℕ) : TopCat.{0} := SimplicialObject.geometricRealization.obj (diagSpace C n)
def gammaSpectrum (F : FinBasedSet ⥤ SSet.{0}) (hF : ∀ k, Unique ((F.obj (plus 0)).obj k)) :
    SSet.SymmetricSpectrum.{0} :=
  let Xl (n : ℕ) : SSet.{0} :=
    (SSet.SymmetricSpectrum.diagonal F).obj (SSet.SymmetricSpectrum.sphereFinBased n)
  have Fcomp {A B D : FinBasedSet} (α : A ⟶ B) (β : B ⟶ D) k x :
      (F.map (α ≫ β)).app k x = (F.map β).app k ((F.map α).app k x) := by
    rw [F.map_comp]; rfl
  have Fid {A : FinBasedSet} k x : (F.map (𝟙 A)).app k x = x := by
    rw [F.map_id]; rfl
  have Fext {A B : FinBasedSet} {α β : A ⟶ B} (h : ∀ x, α.hom.toFun x = β.hom.toFun x) :
      α = β := InducedCategory.hom_ext (Pointed.Hom.ext (funext h))
  let zeroAt (A : FinBasedSet) : plus 0 ⟶ A := ObjectProperty.homMk ⟨fun _ => A.obj.point, rfl⟩
  have zeroAt_uniq {A : FinBasedSet} (α : plus 0 ⟶ A) : α = zeroAt A := Fext fun x => by
    obtain none | ⟨⟨_, h⟩⟩ := x
    · exact α.hom.map_point
    · exact absurd h (Nat.not_lt_zero _)
  let toZero (A : FinBasedSet) : A ⟶ plus 0 := ObjectProperty.homMk ⟨fun _ => none, rfl⟩
  have zero_subsingleton k (x y : (F.obj (plus 0)).obj k) : x = y :=
    @Subsingleton.elim _ (@Unique.instSubsingleton _ (hF k)) x y
  let pt (A : FinBasedSet) k : (F.obj A).obj k := (F.map (zeroAt A)).app k (hF k).default
  have pt_map {A B : FinBasedSet} (α : A ⟶ B) k : (F.map α).app k (pt A k) = pt B k :=
    (Fcomp (zeroAt A) α k _).symm.trans (by rw [zeroAt_uniq (zeroAt A ≫ α)])
  have pt_simp (A : FinBasedSet) {k k'} (θ : k ⟶ k') : (F.obj A).map θ (pt A k) = pt A k' :=
    (NatTrans.naturality_apply (F.map (zeroAt A)) θ _).symm.trans
      (congrArg (fun w => (F.map (zeroAt A)).app k' w) (zero_subsingleton _ _ _))
  have pt_factor {A B : FinBasedSet} (α : A ⟶ B) (hα : ∀ x, α.hom.toFun x = B.obj.point) k x :
      (F.map α).app k x = pt B k := by
    rw [Fext (β := toZero A ≫ zeroAt B) hα, Fcomp]
    exact congrArg (fun w => (F.map (zeroAt B)).app k w) (zero_subsingleton _ _ _)
  let σAt (n : ℕ) {k} (t : (Δ[1] : SSet.{0}).obj k) :
      (SSet.SymmetricSpectrum.sphereFinBased n).obj k ⟶
        (SSet.SymmetricSpectrum.sphereFinBased (n + 1)).obj k :=
    ObjectProperty.homMk ⟨fun x => (SSet.sphereLevelσ.{0} n).app k ⟨x, t⟩, rfl⟩
  have dmap (n : ℕ) {k k'} (θ : k ⟶ k') (x : (Xl n).obj k) :
      (Xl n).map θ x = (F.map ((SSet.SymmetricSpectrum.sphereFinBased n).map θ)).app k'
        ((F.obj ((SSet.SymmetricSpectrum.sphereFinBased n).obj k)).map θ x) :=
    (NatTrans.naturality_apply (F.map ((SSet.SymmetricSpectrum.sphereFinBased n).map θ)) θ x).symm
  let σK (n : ℕ) : Xl n ⊗ Δ[1] ⟶ Xl (n + 1) :=
    { app k := TypeCat.ofHom fun xt => (F.map (σAt n xt.2)).app k xt.1
      naturality k k' θ := ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ => by
        change (F.map (σAt n ((Δ[1] : SSet.{0}).map θ t))).app k' ((Xl n).map θ x) =
          (Xl (n + 1)).map θ ((F.map (σAt n t)).app k x)
        have e : (SSet.SymmetricSpectrum.sphereFinBased n).map θ ≫
            σAt n ((Δ[1] : SSet.{0}).map θ t) =
            σAt n t ≫ (SSet.SymmetricSpectrum.sphereFinBased (n + 1)).map θ :=
          Fext fun y => NatTrans.naturality_apply (SSet.sphereLevelσ.{0} n) θ ⟨y, t⟩
        exact (congrArg (fun y => (F.map (σAt n ((Δ[1] : SSet.{0}).map θ t))).app k' y)
          (dmap n θ x)).trans ((Fcomp _ _ k' _).symm.trans
            ((congrArg (fun α => (F.map α).app k' _) e).trans ((Fcomp _ _ k' _).trans
              ((congrArg (fun y => (F.map _).app k' y)
                (NatTrans.naturality_apply (F.map (σAt n t)) θ x)).trans
                  (dmap (n + 1) θ _).symm)))) }
  { X := Xl
    base n :=
      { app k := TypeCat.ofHom fun _ => pt ((SSet.SymmetricSpectrum.sphereFinBased n).obj k) k
        naturality k k' θ := ConcreteCategory.hom_ext _ _ fun _ => by
          change pt _ k' = (Xl n).map θ (pt _ k)
          exact ((dmap n θ _).trans ((congrArg _ (pt_simp _ θ)).trans (pt_map _ k'))).symm }
    act n := ((SSet.SymmetricSpectrum.diagonal F).mapAut _).comp
      (SSet.SymmetricSpectrum.sphereFinBasedAction n)
    act_base n γ := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun _ =>
      pt_map _ k)
    σ := σK
    σ_base n := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨_, _⟩ =>
      pt_map _ k)
    σ_boundary n := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ => by
      have hb {f g : SSet.sphereLevel.{0} n ⊗ (∂Δ[1] : SSet.{0}) ⟶ SSet.sphereLevel.{0} (n + 1)}
          (h : f = g) y : f.app k y = g.app k y := by rw [h]
      exact pt_factor _ (fun y => hb (SSet.SymmetricSpectrum.sphereSpectrum.{0}.σ_boundary n)
        ⟨y, t⟩) k x)
    equivariant n m γ τ k x v := by
      have iter_none : ∀ (m : ℕ) (v : Fin m → (Δ[1] : SSet.{0}).obj k),
          SSet.SymmetricSpectrum.iterStructureMap SSet.sphereLevelσ.{0} n k m none v = none := by
        intro m
        induction m with
        | zero => intro v; rfl
        | succ m ih =>
          intro v
          change (SSet.sphereLevelσ.{0} (n + m)).app k
            ⟨SSet.SymmetricSpectrum.iterStructureMap SSet.sphereLevelσ.{0} n k m none
              (Fin.init v), _⟩ = none
          rw [ih]
          rfl
      let iterAt {m : ℕ} (v : Fin m → (Δ[1] : SSet.{0}).obj k) :
          (SSet.SymmetricSpectrum.sphereFinBased n).obj k ⟶
            (SSet.SymmetricSpectrum.sphereFinBased (n + m)).obj k :=
        ObjectProperty.homMk ⟨fun u =>
          SSet.SymmetricSpectrum.iterStructureMap SSet.sphereLevelσ.{0} n k m u v, iter_none m v⟩
      have iter_eq : ∀ (m : ℕ) (v : Fin m → (Δ[1] : SSet.{0}).obj k) (x : (Xl n).obj k),
          SSet.SymmetricSpectrum.iterStructureMap σK n k m x v = (F.map (iterAt v)).app k x := by
        intro m
        induction m with
        | zero =>
          intro v x
          rw [show iterAt v = 𝟙 _ from Fext fun _ => rfl]
          exact (Fid k x).symm
        | succ m ih =>
          intro v x
          change (F.map (σAt (n + m) (v (Fin.last m)))).app k
            (SSet.SymmetricSpectrum.iterStructureMap σK n k m x (Fin.init v)) = _
          rw [ih]
          exact (Fcomp _ _ k x).symm.trans
            (congrArg (fun α => (F.map α).app k x) (Fext fun _ => rfl))
      rw [iter_eq, iter_eq]
      exact (Fcomp _ _ k x).symm.trans ((congrArg (fun α => (F.map α).app k x)
        (Fext fun u => SSet.SymmetricSpectrum.sphereSpectrum.{0}.equivariant n m γ τ k u v)).trans
          (Fcomp _ _ k x)) }

def gammaSpectrumMap {F G : FinBasedSet ⥤ SSet.{0}} (hF : ∀ k, Unique ((F.obj (plus 0)).obj k))
    (hG : ∀ k, Unique ((G.obj (plus 0)).obj k)) (η : F ⟶ G) :
    gammaSpectrum F hF ⟶ gammaSpectrum G hG :=
  have nat {A B : FinBasedSet} (f : A ⟶ B) k x :
      (η.app B).app k ((F.map f).app k x) = (G.map f).app k ((η.app A).app k x) :=
    congrArg (fun φ : F.obj A ⟶ G.obj B => φ.app k x) (η.naturality f)
  have zero_eq k (x y : (G.obj (plus 0)).obj k) : x = y :=
    @Subsingleton.elim _ (@Unique.instSubsingleton _ (hG k)) x y
  { app n := ((Functor.whiskeringLeft _ _ _).obj ((𝟭 SimplexCategoryᵒᵖ).prod'
      (𝟭 SimplexCategoryᵒᵖ))).map (Functor.uncurry.map
        (((Functor.whiskeringRight _ _ _).map η).app (SSet.SymmetricSpectrum.sphereFinBased n)))
    base n := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun _ => by
      change (η.app _).app k ((F.map _).app k _) = (G.map _).app k _
      rw [nat]
      exact congrArg _ (zero_eq _ _ _))
    act n γ := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => nat _ k x)
    σ n := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨x, _⟩ =>
      nat _ k x) }

def diagSing : SimplicialObject TopCat.{0} ⥤ SSet.{0} :=
  (Functor.whiskeringRight _ _ _).obj TopCat.toSSet ⋙ Functor.uncurry ⋙
    (Functor.whiskeringLeft _ _ _).obj ((𝟭 SimplexCategoryᵒᵖ).prod' (𝟭 SimplexCategoryᵒᵖ))

def singNerve : FinBasedSet ⥤ SSet.{0} := nerveSpace C ⋙ diagSing

variable [PermutativeCategory C]

@[reducible] def singNerveUnique (k : SimplexCategoryᵒᵖ) :
    Unique (((singNerve C).obj (plus 0)).obj k) :=
  letI : Unique ((nerve (SumDiagram C (plus 0))).obj k) := Unique.mk' _
  letI : Unique (((nerveSpace C).obj (plus 0)).obj k) := inferInstanceAs
    (Unique ((nerve (SumDiagram C (plus 0))).obj k))
  letI : Unique C(stdSimplex ℝ (Fin (k.unop.len + 1)), ((nerveSpace C).obj (plus 0)).obj k) :=
    { default := ContinuousMap.const _ default
      uniq := fun _ => ContinuousMap.ext fun _ => Subsingleton.elim _ _ }
  (TopCat.toSSetObjEquiv (((nerveSpace C).obj (plus 0)).obj k) k).unique

def segalMayKTheory : SSet.SymmetricSpectrum.{0} :=
  gammaSpectrum (singNerve C) (singNerveUnique C)

def constSimplices : gammaCategory C ⋙ nerveFunctor ⟶ singNerve C where
  app A :=
    { app k := TypeCat.ofHom fun x =>
        (TopCat.toSSetObjEquiv (((nerveSpace C).obj A).obj k) k).symm (ContinuousMap.const _ x)
      naturality _ k' _ := ConcreteCategory.hom_ext _ _ fun _ =>
        (TopCat.toSSetObjEquiv _ k').injective (ContinuousMap.ext fun _ => rfl) }
  naturality _ _ _ := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun _ =>
    (TopCat.toSSetObjEquiv _ k).injective (ContinuousMap.ext fun _ => rfl))

def fromDiscrete : kTheory C ⟶ segalMayKTheory C :=
  gammaSpectrumMap (F := gammaCategory C ⋙ nerveFunctor) (fun k =>
    @Unique.mk' ((nerve (SumDiagram C (plus 0))).obj k) _ _)
    (singNerveUnique C) (constSimplices C)

end CategoryTheory.PermutativeCategory

namespace Matrix

abbrev InvertibleMatrices (𝕜 : Type) [Ring 𝕜] (n m : ℕ) : Type :=
  {A : Matrix (Fin m) (Fin n) 𝕜 // ∃ B : Matrix (Fin n) (Fin m) 𝕜, A * B = 1 ∧ B * A = 1}

end Matrix

namespace CategoryTheory.PermutativeCategory

structure GeneralLinearCategory (𝕜 : Type) [Ring 𝕜] [TopologicalSpace 𝕜] where
  Obj : Type
  [cat : SmallCategory Obj]
  [monoidal : MonoidalCategory Obj]
  [symmetric : SymmetricCategory Obj]
  [permutative : PermutativeCategory Obj]
  [homTop : ∀ a b : Obj, TopologicalSpace (a ⟶ b)]
  [isTopological : IsTopological Obj]
  dim : Obj ≃ ℕ
  homEquiv : ∀ a b : Obj, (a ⟶ b) ≃ₜ Matrix.InvertibleMatrices 𝕜 (dim a) (dim b)
  comp_apply : ∀ (a b c : Obj) (f : a ⟶ b) (g : b ⟶ c),
    (homEquiv a c (f ≫ g)).1 = (homEquiv b c g).1 * (homEquiv a b f).1
  dim_tensor : ∀ a b : Obj, dim (a ⊗ b) = dim a + dim b
  tensor_apply : ∀ (a b c d : Obj) (f : a ⟶ b) (g : c ⟶ d), (homEquiv _ _ (f ⊗ₘ g)).1 =
    Matrix.reindex (finSumFinEquiv.trans (finCongr (dim_tensor b d).symm))
      (finSumFinEquiv.trans (finCongr (dim_tensor a c).symm))
      (Matrix.fromBlocks (homEquiv a b f).1 0 0 (homEquiv c d g).1)
  braiding_apply : ∀ a b : Obj, (homEquiv _ _ (β_ a b).hom).1 =
    Matrix.reindex (finSumFinEquiv.trans (finCongr (dim_tensor b a).symm))
      (finSumFinEquiv.trans (finCongr (dim_tensor a b).symm)) (Matrix.fromBlocks 0 1 1 0)

attribute [instance] GeneralLinearCategory.cat GeneralLinearCategory.monoidal
  GeneralLinearCategory.symmetric GeneralLinearCategory.permutative GeneralLinearCategory.homTop
  GeneralLinearCategory.isTopological

namespace GeneralLinearCategory


section Matrices

variable {𝕜 : Type} [Ring 𝕜]

abbrev sumEquiv {m n p : ℕ} (h : m + n = p) : Fin m ⊕ Fin n ≃ Fin p :=
  finSumFinEquiv.trans (finCongr h)

omit [Ring 𝕜] in
theorem blocks_apply {m n m' n' p q : ℕ} (hp : m + m' = p) (hq : n + n' = q)
    (A : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin m) (Fin n') 𝕜)
    (C : Matrix (Fin m') (Fin n) 𝕜) (D : Matrix (Fin m') (Fin n') 𝕜) (i : Fin p) (j : Fin q) :
    Matrix.reindex (sumEquiv hp) (sumEquiv hq) (Matrix.fromBlocks A B C D) i j =
      if hi : (i : ℕ) < m then
        (if hj : (j : ℕ) < n then A ⟨i, hi⟩ ⟨j, hj⟩
          else B ⟨i, hi⟩ ⟨j - n, by have := j.isLt; omega⟩)
      else
        (if hj : (j : ℕ) < n then C ⟨i - m, by have := i.isLt; omega⟩ ⟨j, hj⟩
          else D ⟨i - m, by have := i.isLt; omega⟩ ⟨j - n, by have := j.isLt; omega⟩) := by
  subst hp hq
  obtain ⟨i, rfl⟩ := (sumEquiv (rfl : m + m' = m + m')).surjective i
  obtain ⟨j, rfl⟩ := (sumEquiv (rfl : n + n' = n + n')).surjective j
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [sumEquiv, finCongr_refl, Equiv.trans_refl, finSumFinEquiv_apply_left,
      finSumFinEquiv_apply_right, Matrix.reindex_apply, Matrix.submatrix_apply,
      finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Fin.val_castAdd, Fin.val_natAdd, Fin.is_lt, ↓reduceDIte,
      add_lt_iff_neg_left, not_lt_zero, Fin.eta, add_tsub_cancel_left]

theorem reindex_mul_reindex {l m n l' m' n' p q r : ℕ} (hp : l + l' = p) (hq : m + m' = q)
    (hr : n + n' = r) (A : Matrix (Fin l ⊕ Fin l') (Fin m ⊕ Fin m') 𝕜)
    (B : Matrix (Fin m ⊕ Fin m') (Fin n ⊕ Fin n') 𝕜) :
    Matrix.reindex (sumEquiv hp) (sumEquiv hq) A * Matrix.reindex (sumEquiv hq) (sumEquiv hr) B =
      Matrix.reindex (sumEquiv hp) (sumEquiv hr) (A * B) := by
  simp only [Matrix.reindex_apply]
  exact Matrix.submatrix_mul_equiv _ _ _ _ _

def bsum {m n m' n' p q : ℕ} (hp : m + m' = p) (hq : n + n' = q)
    (M : Matrix (Fin m) (Fin n) 𝕜) (N : Matrix (Fin m') (Fin n') 𝕜) : Matrix (Fin p) (Fin q) 𝕜 :=
  Matrix.reindex (sumEquiv hp) (sumEquiv hq) (Matrix.fromBlocks M 0 0 N)

def swapM (m n p q : ℕ) (hp : n + m = p) (hq : m + n = q) : Matrix (Fin p) (Fin q) 𝕜 :=
  Matrix.reindex (sumEquiv hp) (sumEquiv hq)
    (Matrix.fromBlocks (0 : Matrix (Fin n) (Fin m) 𝕜) 1 1 0)

theorem bsum_mul {m n m' n' l l' p q r : ℕ} (hp : m + m' = p) (hq : n + n' = q)
    (hr : l + l' = r) (M : Matrix (Fin m) (Fin n) 𝕜) (N : Matrix (Fin m') (Fin n') 𝕜)
    (M' : Matrix (Fin n) (Fin l) 𝕜) (N' : Matrix (Fin n') (Fin l') 𝕜) :
    bsum hp hq M N * bsum hq hr M' N' = bsum hp hr (M * M') (N * N') := by
  simp only [bsum]
  rw [reindex_mul_reindex, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add]

theorem bsum_one {m m' p : ℕ} (hp : m + m' = p) :
    bsum hp hp (1 : Matrix (Fin m) (Fin m) 𝕜) 1 = 1 := by
  simp only [bsum, Matrix.fromBlocks_one, Matrix.reindex_apply, Matrix.submatrix_one_equiv]

theorem bsum_assoc {m₁ m₂ m₃ n₁ n₂ n₃ p₁ q₁ p₂ q₂ p q : ℕ} (hp₁ : m₁ + m₂ = p₁)
    (hq₁ : n₁ + n₂ = q₁) (hp : p₁ + m₃ = p) (hq : q₁ + n₃ = q) (hp₂ : m₂ + m₃ = p₂)
    (hq₂ : n₂ + n₃ = q₂) (hp' : m₁ + p₂ = p) (hq' : n₁ + q₂ = q)
    (A : Matrix (Fin m₁) (Fin n₁) 𝕜) (B : Matrix (Fin m₂) (Fin n₂) 𝕜)
    (C : Matrix (Fin m₃) (Fin n₃) 𝕜) :
    bsum hp hq (bsum hp₁ hq₁ A B) C = bsum hp' hq' A (bsum hp₂ hq₂ B C) := by
  ext i j
  simp only [bsum, blocks_apply, Matrix.zero_apply]
  have hi := i.isLt
  have hj := j.isLt
  split_ifs <;> first | rfl | (exfalso; omega) | (congr 1 <;> ext <;> simp only <;> omega)

theorem bsum_zero_left {m n : ℕ} (hp : 0 + m = m) (hq : 0 + n = n)
    (A : Matrix (Fin 0) (Fin 0) 𝕜) (N : Matrix (Fin m) (Fin n) 𝕜) : bsum hp hq A N = N := by
  ext i j
  simp only [bsum, blocks_apply, not_lt_zero, ↓reduceDIte, tsub_zero, Fin.eta]

theorem bsum_zero_right {m n : ℕ} (hp : m + 0 = m) (hq : n + 0 = n)
    (M : Matrix (Fin m) (Fin n) 𝕜) (A : Matrix (Fin 0) (Fin 0) 𝕜) : bsum hp hq M A = M := by
  ext i j
  simp only [bsum, blocks_apply, i.isLt, ↓reduceDIte, j.isLt, Fin.eta]

def permM {p q : ℕ} (π : Fin q → Fin p) : Matrix (Fin p) (Fin q) 𝕜 :=
  fun i j => if i = π j then 1 else 0

theorem permM_mul_permM {p q r : ℕ} (π : Fin q → Fin p) (π' : Fin r → Fin q) :
    (permM π : Matrix (Fin p) (Fin q) 𝕜) * permM π' = permM (π ∘ π') := by
  ext i j
  simp only [Matrix.mul_apply, permM, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Function.comp_apply]

theorem permM_id {p : ℕ} : (permM id : Matrix (Fin p) (Fin p) 𝕜) = 1 := by
  ext i j
  simp only [permM, id_eq, Matrix.one_apply]

def swapFun (m n p q : ℕ) (hp : n + m = p) (hq : m + n = q) (j : Fin q) : Fin p :=
  ⟨if (j : ℕ) < m then j + n else j - m, by have := j.isLt; split_ifs <;> omega⟩

theorem swapM_eq (m n p q : ℕ) (hp : n + m = p) (hq : m + n = q) :
    (swapM m n p q hp hq : Matrix (Fin p) (Fin q) 𝕜) = permM (swapFun m n p q hp hq) := by
  ext i j
  rw [swapM, blocks_apply]
  simp only [permM, swapFun, Fin.ext_iff, Matrix.one_apply, Matrix.zero_apply]
  have := i.isLt
  have := j.isLt
  split_ifs <;> simp_all only [Fin.is_lt, add_lt_iff_neg_right, not_lt_zero, not_lt,
    not_false_eq_true, add_tsub_cancel_right, not_true_eq_false] <;> omega

def bsumFun {m n m' n' p q : ℕ} (hp : m + m' = p) (hq : n + n' = q) (π : Fin n → Fin m)
    (π' : Fin n' → Fin m') (j : Fin q) : Fin p :=
  if hj : (j : ℕ) < n then ⟨π ⟨j, hj⟩, by have := (π ⟨j, hj⟩).isLt; omega⟩
  else ⟨π' ⟨j - n, by have := j.isLt; omega⟩ + m,
    by have := (π' ⟨j - n, by have := j.isLt; omega⟩).isLt; omega⟩

theorem swapFun_val (m n p q : ℕ) (hp : n + m = p) (hq : m + n = q) (j : Fin q) :
    (swapFun m n p q hp hq j : ℕ) = if (j : ℕ) < m then j + n else j - m := rfl

theorem bsumFun_val {m n m' n' p q : ℕ} (hp : m + m' = p) (hq : n + n' = q) (π : Fin n → Fin m)
    (π' : Fin n' → Fin m') (j : Fin q) :
    (bsumFun hp hq π π' j : ℕ) =
      if hj : (j : ℕ) < n then (π ⟨j, hj⟩ : ℕ)
      else (π' ⟨j - n, by have := j.isLt; omega⟩ : ℕ) + m := by
  unfold bsumFun
  split_ifs <;> rfl

theorem bsum_permM {m n m' n' p q : ℕ} (hp : m + m' = p) (hq : n + n' = q) (π : Fin n → Fin m)
    (π' : Fin n' → Fin m') :
    bsum hp hq (permM π : Matrix _ _ 𝕜) (permM π') = permM (bsumFun hp hq π π') := by
  ext i j
  rw [bsum, blocks_apply]
  simp only [permM, bsumFun, Matrix.zero_apply]
  have := i.isLt
  have := j.isLt
  split_ifs <;> simp_all only [Fin.is_lt, Fin.eta, Fin.ext_iff, not_true_eq_false,
    not_false_eq_true, add_lt_iff_neg_right, not_lt_zero, not_lt, add_tsub_cancel_right]; omega

theorem swapM_mul_swapM (m n p q : ℕ) (hp : n + m = p) (hq : m + n = q) :
    (swapM n m q p hq hp : Matrix (Fin q) (Fin p) 𝕜) * (swapM m n p q hp hq : Matrix _ _ 𝕜) =
      1 := by
  rw [swapM_eq, swapM_eq, permM_mul_permM]
  refine Eq.trans ?_ permM_id
  congr 1
  funext j
  have := j.isLt
  simp only [Function.comp_apply, swapFun, Fin.ext_iff, id]
  split_ifs <;> omega

theorem swapM_mul_bsum {m n m' n' p q p' q' : ℕ} (hp : n + m = p) (hq : m + n = q)
    (hp' : n' + m' = p') (hq' : m' + n' = q') (M : Matrix (Fin m') (Fin m) 𝕜)
    (N : Matrix (Fin n') (Fin n) 𝕜) :
    swapM m' n' p' q' hp' hq' * bsum hq' hq M N = bsum hp' hp N M * swapM m n p q hp hq := by
  simp only [swapM, bsum]
  rw [reindex_mul_reindex, reindex_mul_reindex, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, Matrix.one_mul, zero_add, Matrix.mul_one]

theorem hex_fwd {a b c bc ab ba xz zx p q r : ℕ} (hbc : b + c = bc) (hp : bc + a = p)
    (hq : a + bc = q) (hba : b + a = ba) (hab : a + b = ab) (hr : ba + c = r)
    (hq' : ab + c = q) (hzx : c + a = zx) (hxz : a + c = xz) (hp' : b + zx = p)
    (hr' : b + xz = r) :
    (swapM a bc p q hp hq : Matrix (Fin p) (Fin q) 𝕜) =
      bsum hp' hr' (1 : Matrix (Fin b) (Fin b) 𝕜) (swapM a c zx xz hzx hxz) *
        bsum hr hq' (swapM a b ba ab hba hab) (1 : Matrix (Fin c) (Fin c) 𝕜) := by
  rw [swapM_eq, swapM_eq, swapM_eq, ← permM_id, ← permM_id, bsum_permM, bsum_permM,
    permM_mul_permM]
  congr 1
  funext j
  have := j.isLt
  apply Fin.ext
  simp only [Function.comp_apply, bsumFun_val, swapFun_val, id_eq, Fin.val_mk, dite_eq_ite]
  split_ifs <;> omega

theorem hex_rev {a b c ab zx xz zy yz p q r : ℕ} (hab : a + b = ab) (hp : c + ab = p)
    (hq : ab + c = q) (hzx : c + a = zx) (hxz : a + c = xz) (hp' : zx + b = p)
    (hr : xz + b = r) (hzy : c + b = zy) (hyz : b + c = yz) (hr' : a + zy = r)
    (hq' : a + yz = q) :
    (swapM ab c p q hp hq : Matrix (Fin p) (Fin q) 𝕜) =
      bsum hp' hr (swapM a c zx xz hzx hxz) (1 : Matrix (Fin b) (Fin b) 𝕜) *
        bsum hr' hq' (1 : Matrix (Fin a) (Fin a) 𝕜) (swapM b c zy yz hzy hyz) := by
  rw [swapM_eq, swapM_eq, swapM_eq, ← permM_id, ← permM_id, bsum_permM, bsum_permM,
    permM_mul_permM]
  congr 1
  funext j
  have := j.isLt
  apply Fin.ext
  simp only [Function.comp_apply, bsumFun_val, swapFun_val, id_eq, Fin.val_mk, dite_eq_ite]
  split_ifs <;> omega

theorem hex_shape {p q r : ℕ} (I₁ : Matrix (Fin p) (Fin p) 𝕜) (S : Matrix (Fin p) (Fin q) 𝕜)
    (I₂ : Matrix (Fin q) (Fin q) 𝕜) (A : Matrix (Fin p) (Fin r) 𝕜)
    (I₃ : Matrix (Fin r) (Fin r) 𝕜) (B : Matrix (Fin r) (Fin q) 𝕜) (h₁ : I₁ = 1) (h₂ : I₂ = 1)
    (h₃ : I₃ = 1) (h : S = A * B) : I₁ * S * I₂ = A * I₃ * B := by
  subst h₁ h₂ h₃ h
  simp only [Matrix.one_mul, Matrix.mul_one]

end Matrices


def GLObj (_𝕜 : Type) : Type := {f : ℕ → ℕ // ∃ n, f = fun k => k + n}

namespace GLObj

variable {𝕜 : Type}

def dim (a : GLObj 𝕜) : ℕ := a.1 0


private theorem apply_eq (a : GLObj 𝕜) (k : ℕ) : a.1 k = k + a.dim := by
  obtain ⟨f, n, rfl⟩ := a
  simp only [dim, zero_add]


def ofDim (n : ℕ) : GLObj 𝕜 := ⟨fun k => k + n, n, rfl⟩

def dimEquiv : GLObj 𝕜 ≃ ℕ where
  toFun := dim
  invFun := ofDim
  left_inv a := Subtype.ext (funext fun k => (apply_eq a k).symm)
  right_inv n := by simp only [dim, ofDim, zero_add]

def sum (a b : GLObj 𝕜) : GLObj 𝕜 :=
  ⟨fun k => b.1 (a.1 k), a.dim + b.dim, funext fun k => by
    rw [apply_eq b, apply_eq a, Nat.add_assoc]⟩

def zero : GLObj 𝕜 := ⟨fun k => k, 0, rfl⟩

variable [Ring 𝕜]

instance : SmallCategory (GLObj 𝕜) where
  Hom a b := Matrix.InvertibleMatrices 𝕜 a.dim b.dim
  id a := ⟨1, 1, Matrix.one_mul 1, Matrix.one_mul 1⟩
  comp f g := ⟨g.1 * f.1, by
    obtain ⟨F, hF, hF'⟩ := f.2
    obtain ⟨G, hG, hG'⟩ := g.2
    refine ⟨F * G, ?_, ?_⟩
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc f.1, hF, Matrix.one_mul, hG]
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc G, hG', Matrix.one_mul, hF']⟩
  id_comp f := Subtype.ext (Matrix.mul_one f.1)
  comp_id f := Subtype.ext (Matrix.one_mul f.1)
  assoc f g h := Subtype.ext (Matrix.mul_assoc h.1 g.1 f.1).symm


omit [Ring 𝕜] in
theorem dim_sum (a b : GLObj 𝕜) : (sum a b).dim = a.dim + b.dim := by
  change b.1 (a.1 0) = _
  rw [apply_eq b]
  rfl

theorem hom_ext {a b : GLObj 𝕜} {f g : a ⟶ b} (h : f.1 = g.1) : f = g := Subtype.ext h


def tensorHom {a b c d : GLObj 𝕜} (f : a ⟶ b) (g : c ⟶ d) : sum a c ⟶ sum b d :=
  ⟨bsum (dim_sum b d).symm (dim_sum a c).symm f.1 g.1, by
    obtain ⟨F, hF, hF'⟩ := f.2
    obtain ⟨G, hG, hG'⟩ := g.2
    exact ⟨bsum (dim_sum a c).symm (dim_sum b d).symm F G,
      by rw [bsum_mul, hF, hG, bsum_one], by rw [bsum_mul, hF', hG', bsum_one]⟩⟩

def swapHom (a b : GLObj 𝕜) : sum a b ⟶ sum b a :=
  ⟨swapM a.dim b.dim _ _ (dim_sum b a).symm (dim_sum a b).symm,
    swapM b.dim a.dim _ _ (dim_sum a b).symm (dim_sum b a).symm,
    swapM_mul_swapM _ _ _ _ _ _, swapM_mul_swapM _ _ _ _ _ _⟩

instance : MonoidalCategoryStruct (GLObj 𝕜) where
  tensorObj := sum
  whiskerLeft a _ _ g := tensorHom (𝟙 a) g
  whiskerRight f c := tensorHom f (𝟙 c)
  tensorHom := tensorHom
  tensorUnit := zero
  associator a b c := Iso.refl (sum (sum a b) c)
  leftUnitor a := Iso.refl a
  rightUnitor a := Iso.refl a


private theorem pentagon_aux {p : ℕ} (A B C D E : Matrix (Fin p) (Fin p) 𝕜) (hA : A = 1)
    (hB : B = 1) (hC : C = 1) (hD : D = 1) (hE : E = 1) : A * B * C = D * E := by
  subst hA hB hC hD hE
  simp only [mul_one]


instance monoidal : MonoidalCategory (GLObj 𝕜) :=
  .ofTensorHom
    (id_tensorHom_id := fun _ _ => hom_ext (bsum_one _))
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun _ _ _ _ => hom_ext (bsum_mul _ _ _ _ _ _ _))
    (associator_naturality := fun _ _ _ => hom_ext ((Matrix.one_mul _).trans
      ((bsum_assoc _ _ _ _ _ _ _ _ _ _ _).trans (Matrix.mul_one _).symm)))
    (leftUnitor_naturality := fun _ => hom_ext ((Matrix.one_mul _).trans
      ((bsum_zero_left _ _ _ _).trans (Matrix.mul_one _).symm)))
    (rightUnitor_naturality := fun _ => hom_ext ((Matrix.one_mul _).trans
      ((bsum_zero_right _ _ _ _).trans (Matrix.mul_one _).symm)))
    (pentagon := fun _ _ _ _ => hom_ext (pentagon_aux _ _ _ _ _ (bsum_one _) rfl (bsum_one _)
      rfl rfl))
    (triangle := fun _ _ => hom_ext (Matrix.mul_one _))

def braidingIso (a b : GLObj 𝕜) : a ⊗ b ≅ b ⊗ a where
  hom := swapHom a b
  inv := swapHom b a
  hom_inv_id := hom_ext (swapM_mul_swapM _ _ _ _ _ _)
  inv_hom_id := hom_ext (swapM_mul_swapM _ _ _ _ _ _)

instance symmetric : SymmetricCategory (GLObj 𝕜) where
  braiding := braidingIso
  braiding_naturality_right _ _ _ _ := hom_ext (swapM_mul_bsum _ _ _ _ _ _)
  braiding_naturality_left _ _ := hom_ext (swapM_mul_bsum _ _ _ _ _ _)
  hexagon_forward _ _ _ := hom_ext (hex_shape _ _ _ _ _ _ rfl rfl rfl
    (hex_fwd (dim_sum _ _).symm _ _ _ _ _ _ _ _ _ _))
  hexagon_reverse _ _ _ := hom_ext (hex_shape _ _ _ _ _ _ rfl rfl rfl
    (hex_rev (dim_sum _ _).symm _ _ _ _ _ _ _ _ _ _))
  symmetry a b := (braidingIso a b).hom_inv_id

instance permutative : PermutativeCategory (GLObj 𝕜) where
  tensor_assoc _ _ _ := rfl
  associator_hom _ _ _ := rfl
  unit_tensor _ := rfl
  leftUnitor_hom _ := rfl
  tensor_unit _ := rfl
  rightUnitor_hom _ := rfl

variable [TopologicalSpace 𝕜]

instance homTop (a b : GLObj 𝕜) : TopologicalSpace (a ⟶ b) :=
  inferInstanceAs (TopologicalSpace (Matrix.InvertibleMatrices 𝕜 a.dim b.dim))

variable [IsTopologicalRing 𝕜]

instance isTopological : IsTopological (GLObj 𝕜) where
  continuous_comp _ _ _ := continuous_induced_rng.2
    ((continuous_subtype_val.comp continuous_snd).matrix_mul
      (continuous_subtype_val.comp continuous_fst))
  continuous_tensorHom _ _ _ _ := continuous_induced_rng.2
    ((Continuous.matrix_fromBlocks (continuous_subtype_val.comp continuous_fst) continuous_const
      continuous_const (continuous_subtype_val.comp continuous_snd)).matrix_reindex _ _)

end GLObj

open GLObj in
def gl (𝕜 : Type) [Ring 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] :
    GeneralLinearCategory 𝕜 where
  Obj := GLObj 𝕜
  dim := dimEquiv
  homEquiv _ _ := Homeomorph.refl _
  comp_apply _ _ _ _ _ := rfl
  dim_tensor := dim_sum
  tensor_apply _ _ _ _ _ _ := rfl
  braiding_apply _ _ := rfl

end GeneralLinearCategory

end CategoryTheory.PermutativeCategory

namespace SSet.SymmetricSpectrum

open CategoryTheory.PermutativeCategory CategoryTheory.PermutativeCategory.GeneralLinearCategory

def connectiveComplexKTheory : SSet.SymmetricSpectrum.{0} := segalMayKTheory (GLObj ℂ)

def connectiveRealKTheory : SSet.SymmetricSpectrum.{0} := segalMayKTheory (GLObj ℝ)

def connectiveQuaternionicKTheory : SSet.SymmetricSpectrum.{0} :=
  segalMayKTheory (GLObj (Quaternion ℝ))

end SSet.SymmetricSpectrum
