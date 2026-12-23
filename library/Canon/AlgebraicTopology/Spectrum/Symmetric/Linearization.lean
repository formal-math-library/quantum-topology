import Canon.AlgebraicTopology.Spectrum.Symmetric.Ring
import Canon.AlgebraicTopology.Spectrum.Symmetric.InjectionMonoidHomology
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Homology.Embedding.Extend
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.HomotopyCategory.KProjective
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.AlgebraicTopology.DoldKan.Normalized
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
import Mathlib.CategoryTheory.Monoidal.Action.Basic

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open MonoidalRightAction AlgebraicTopology

/-- The cube `Δ[1]ᵐ`, `k`-simplices the `m`-tuples of `k`-simplices of `Δ[1]`.
See more: Hovey–Shipley–Smith, Symmetric spectra, §1.2, unnumbered (following Remark 1.2.6).
Catalogue: ht-def-symmetric-spectrum-with-values-in-a-simplicial-category-topo. -/
def SSet.intervalCube (m : ℕ) : SSet.{u} where
  obj k := Fin m → (Δ[1] : SSet.{u}).obj k
  map θ := TypeCat.ofHom fun v i => (Δ[1] : SSet.{u}).map θ (v i)
  map_id k := by ext v i; exact ConcreteCategory.congr_hom ((Δ[1] : SSet.{u}).map_id k) (v i)
  map_comp θ θ' := by
    ext v i; exact ConcreteCategory.congr_hom ((Δ[1] : SSet.{u}).map_comp θ θ') (v i)

/-- `Σₘ` permuting the coordinates of `Δ[1]ᵐ`, `(τ · v)ᵢ = v_{τ⁻¹(i)}`.
See more: Hovey–Shipley–Smith, Symmetric spectra, §1.2, unnumbered (following Remark 1.2.6).
Catalogue: ht-def-symmetric-spectrum-with-values-in-a-simplicial-category-topo. -/
def SSet.cubeAct (m : ℕ) : Equiv.Perm (Fin m) →* Aut (SSet.intervalCube.{u} m) where
  toFun τ := NatIso.ofComponents (fun _ => (Equiv.arrowCongr τ (Equiv.refl _)).toIso) fun _ => rfl
  map_one' := Iso.ext (NatTrans.ext (funext fun _ => rfl))
  map_mul' _ _ := Iso.ext (NatTrans.ext (funext fun _ => rfl))

/-- `Δ[1]ᵐ⁺¹ → Δ[1]ᵐ × Δ[1]`, `v ↦ ((v₁, …, vₘ), vₘ₊₁)`.
See more: Hovey–Shipley–Smith, Symmetric spectra, §1.2, unnumbered (following Remark 1.2.6).
Catalogue: ht-def-symmetric-spectrum-with-values-in-a-simplicial-category-topo. -/
def SSet.cubeSplit (m : ℕ) : SSet.intervalCube.{u} (m + 1) ⟶ SSet.intervalCube.{u} m ⊗ Δ[1] :=
  lift { app _ := TypeCat.ofHom fun v => Fin.init v, naturality _ _ _ := rfl }
    { app _ := TypeCat.ofHom fun v => v (Fin.last m), naturality _ _ _ := rfl }

namespace CategoryTheory

/-- The iterated `σᵐ : Xₙ ⊙ Δ[1]ᵐ → Xₙ₊ₘ`, `σ⁰ = ρ`, `σᵐ⁺¹ = σ ∘ (σᵐ ⊙ Δ[1])`.
See more: Hovey–Shipley–Smith, Symmetric spectra, §1.2, unnumbered (following Remark 1.2.6).
Catalogue: ht-def-symmetric-spectrum-with-values-in-a-simplicial-category-topo. -/
noncomputable def SymmetricSpectrumIn.iterStructureMap {C : Type*} [Category C]
    [MonoidalRightAction SSet.{u} C]
    {X : ℕ → C} (σ : ∀ n, X n ⊙ᵣ (Δ[1] : SSet.{u}) ⟶ X (n + 1)) (n : ℕ) :
    ∀ m, X n ⊙ᵣ SSet.intervalCube.{u} m ⟶ X (n + m) :=
  fun m => Nat.rec (motive := fun m => X n ⊙ᵣ SSet.intervalCube.{u} m ⟶ X (n + m))
    ((X n ⊴ᵣ toUnit _) ≫ (ρᵣ (X n)).hom) (fun m f => (X n ⊴ᵣ SSet.cubeSplit m) ≫
      (αᵣ (X n) _ _).hom ≫ (f ⊵ᵣ (Δ[1] : SSet.{u})) ≫ σ (n + m)) m

/-- A symmetric spectrum with values in `C`, a category with a right action of simplicial sets
(topological case: `C = Top`): pointed `Xₙ` with based `Σₙ`-actions, `σₙ : Xₙ ∧ S¹ → Xₙ₊₁`,
each `σᵐ` `Σₙ × Σₘ`-equivariant.
See more: Hovey–Shipley–Smith, Symmetric spectra, §1.2, unnumbered (following Remark 1.2.6).
Catalogue: ht-def-symmetric-spectrum-with-values-in-a-simplicial-category-topo. -/
structure SymmetricSpectrumIn (C : Type*) [Category C] [HasTerminal C]
    [MonoidalRightAction SSet.{u} C] where
  X : ℕ → C
  base : ∀ n, ⊤_ C ⟶ X n
  act : ∀ n, Equiv.Perm (Fin n) →* Aut (X n)
  act_base : ∀ n γ, base n ≫ (act n γ).hom = base n
  σ : ∀ n, X n ⊙ᵣ (Δ[1] : SSet.{u}) ⟶ X (n + 1)
  σ_base : ∀ n, (base n ⊵ᵣ (Δ[1] : SSet.{u})) ≫ σ n = terminal.from _ ≫ base (n + 1)
  σ_boundary : ∀ n, (X n ⊴ᵣ (SSet.boundary.{u} 1).ι) ≫ σ n = terminal.from _ ≫ base (n + 1)
  equivariant : ∀ n m (γ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)),
    ((act n γ).hom ⊵ᵣ SSet.intervalCube.{u} m) ≫ (X n ⊴ᵣ (SSet.cubeAct m τ).hom) ≫
      SymmetricSpectrumIn.iterStructureMap σ n m =
        SymmetricSpectrumIn.iterStructureMap σ n m ≫ (act (n + m) (.blockSum n m (γ, τ))).hom

namespace SymmetricSpectrumIn

variable {C : Type*} [Category C] [HasTerminal C] [MonoidalRightAction SSet.{u} C]

/-- A map of symmetric spectra in `C`: levelwise based `Σₙ`-equivariant maps commuting with `σ`.
See more: Hovey–Shipley–Smith, Symmetric spectra, §1.2, unnumbered (following Remark 1.2.6).
Catalogue: ht-def-symmetric-spectrum-with-values-in-a-simplicial-category-topo. -/
@[ext]
structure Hom (E F : SymmetricSpectrumIn.{u} C) where
  app : ∀ n, E.X n ⟶ F.X n
  base : ∀ n, E.base n ≫ app n = F.base n
  act : ∀ n γ, (E.act n γ).hom ≫ app n = app n ≫ (F.act n γ).hom
  σ : ∀ n, E.σ n ≫ app (n + 1) = (app n ⊵ᵣ (Δ[1] : SSet.{u})) ≫ F.σ n

/-- The category `Sp^Σ(C)`, with levelwise identities and composition (notation plumbing: only
the `Hom` structure above carries content).
See more: Hovey–Shipley–Smith, Symmetric spectra, §1.2, unnumbered (following Remark 1.2.6).
Catalogue: ht-def-symmetric-spectrum-with-values-in-a-simplicial-category-topo. -/
instance instCategory : Category (SymmetricSpectrumIn.{u} C) where
  Hom := Hom
  id E :=
    { app := fun _ => 𝟙 _
      base := fun _ => Category.comp_id _
      act := fun _ _ => by rw [Category.comp_id, Category.id_comp]
      σ := fun _ => by rw [Category.comp_id, id_actionHomLeft, Category.id_comp] }
  comp f g :=
    { app := fun n => f.app n ≫ g.app n
      base := fun n => by rw [← Category.assoc, f.base, g.base]
      act := fun n γ => by rw [← Category.assoc, f.act, Category.assoc, g.act, Category.assoc]
      σ := fun n => by
        rw [← Category.assoc, f.σ, Category.assoc, g.σ, ← Category.assoc, comp_actionHomLeft] }

end SymmetricSpectrumIn

end CategoryTheory

namespace PointedSSet

/-- The smash product `K ∧ L`, levelwise `Kₖ × Lₖ` with `Kₖ ∨ Lₖ` collapsed to the base.
See more: Schwede, Symmetric spectra, p. 280, prose (before Definition 6.24).
Catalogue: ht-con-assembly-map-for-simplicial-a-linearization. -/
def smashQuot (K L : PointedSSet.{u}) : PointedSSet.{u} :=
  have hK {k k'} (θ : k ⟶ k') : K.right.map θ (K.hom.app k PUnit.unit) = K.hom.app k' PUnit.unit :=
    (NatTrans.naturality_apply K.hom θ PUnit.unit).symm
  have hL {k k'} (θ : k ⟶ k') : L.right.map θ (L.hom.app k PUnit.unit) = L.hom.app k' PUnit.unit :=
    (NatTrans.naturality_apply L.hom θ PUnit.unit).symm
  let S k : Set (K.right.obj k × L.right.obj k) := fun p =>
    p.1 = K.hom.app k PUnit.unit ∨ p.2 = L.hom.app k PUnit.unit
  Under.mk (Y := {
    obj k := Quot (Setoid.collapse (S k)).r
    map {k k'} θ := TypeCat.ofHom (Quot.lift
      (fun p => Quot.mk _ (K.right.map θ p.1, L.right.map θ p.2))
      fun _ _ h => Quot.sound (Or.imp
        (congrArg fun p : K.right.obj k × L.right.obj k => (K.right.map θ p.1, L.right.map θ p.2))
        (fun ⟨hp, hq⟩ =>
        have hb (p : K.right.obj k × L.right.obj k) (hp : p ∈ S k) :
            (K.right.map θ p.1, L.right.map θ p.2) ∈ S k' :=
          Or.imp (fun e => by have := hK θ; have := hL θ; rw [e]; assumption)
            (fun e => by have := hK θ; have := hL θ; rw [e]; assumption) hp
        ⟨hb _ hp, hb _ hq⟩) h))
    map_id k := by
      ext x; obtain ⟨p⟩ := x; exact congrArg _ (Prod.ext
        (ConcreteCategory.congr_hom (K.right.map_id k) p.1)
        (ConcreteCategory.congr_hom (L.right.map_id k) p.2))
    map_comp θ θ' := by
      ext x; obtain ⟨p⟩ := x; exact congrArg _ (Prod.ext
        (ConcreteCategory.congr_hom (K.right.map_comp θ θ') p.1)
        (ConcreteCategory.congr_hom (L.right.map_comp θ θ') p.2)) })
    { app k := TypeCat.ofHom fun _ => Quot.mk _ (K.hom.app k PUnit.unit, L.hom.app k PUnit.unit)
      naturality k k' θ := by ext; exact congrArg _ (Prod.ext (hK θ) (hL θ)).symm }

/-- The assembly map `A[K] ∧ L → A[K ∧ L]`, `(Σ aᵢ kᵢ) ∧ l ↦ Σ aᵢ (kᵢ ∧ l)` (on `A[K] × L`).
See more: Schwede, Symmetric spectra, p. 280, prose (before Definition 6.24).
Catalogue: ht-con-assembly-map-for-simplicial-a-linearization. -/
noncomputable def assembly (A : Type u) [AddCommGroup A] (K L : PointedSSet.{u}) :
    (reducedLinearization A).obj K ⊗ L.right ⟶ (reducedLinearization A).obj (smashQuot K L) where
  app k := TypeCat.ofHom fun yl => ReducedLinearization.mapOf A
    (fun x => (Quot.mk _ (x, yl.2) : (smashQuot K L).right.obj k))
    (Quot.sound (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩)) yl.1
  naturality k k' θ := ConcreteCategory.hom_ext _ _ fun ⟨y, l⟩ => by
    obtain ⟨F, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact congrArg QuotientAddGroup.mk ((Finsupp.mapDomain_comp (f := fun x => K.right.map θ x)
      (g := fun x => (Quot.mk _ (x, L.right.map θ l) : (smashQuot K L).right.obj k'))).symm.trans
      (Finsupp.mapDomain_comp (f := fun x => (Quot.mk _ (x, l) : (smashQuot K L).right.obj k))
        (g := fun z => (smashQuot K L).right.map θ z)))

/-- The reduced integral chain complex `C̃(K) = C(K)/C(∗)` of a pointed simplicial set.
See more: Schwede, Symmetric spectra, Exercise E.II.2.
Catalogue: ht-def-degree-of-a-map. -/
noncomputable def reducedChainComplex (K : PointedSSet.{u}) : ChainComplex AddCommGrpCat.{u} ℕ :=
  cokernel (((SSet.chainComplexFunctor AddCommGrpCat.{u}).obj
    (AddCommGrpCat.of (ULift.{u} ℤ))).map K.hom)

/-- The chain map `C̃(f) : C̃(K) → C̃(L)` of a pointed map.
See more: Schwede, Symmetric spectra, Exercise E.II.2.
Catalogue: ht-def-degree-of-a-map. -/
noncomputable def reducedChainMap {K L : PointedSSet.{u}} (f : K ⟶ L) :
    reducedChainComplex K ⟶ reducedChainComplex L :=
  cokernel.map _ _ (𝟙 _) (((SSet.chainComplexFunctor AddCommGrpCat.{u}).obj
    (AddCommGrpCat.of (ULift.{u} ℤ))).map f.right)
    (by rw [Category.id_comp, ← Functor.map_comp, Under.w f])

/-- `K` has reduced integral homology free of rank one concentrated in the dimension `dim`.
See more: Schwede, Symmetric spectra, Exercise E.II.2.
Catalogue: ht-def-degree-of-a-map. -/
structure ReducedHomologyRankOne (K : PointedSSet.{u}) where
  dim : ℕ
  gen : (reducedChainComplex K).homology dim ≃+ ℤ
  vanish : ∀ n, n ≠ dim → Subsingleton ((reducedChainComplex K).homology n)

/-- The degree of `τ : K → K`: the integer by which `τ` multiplies `H̃_dim(K; ℤ) ≅ ℤ`.
See more: Schwede, Symmetric spectra, Exercise E.II.2.
Catalogue: ht-def-degree-of-a-map. -/
noncomputable def degree {K : PointedSSet.{u}} (h : ReducedHomologyRankOne K) (τ : K ⟶ K) : ℤ :=
  h.gen ((HomologicalComplex.homologyMap (reducedChainMap τ) h.dim).hom (h.gen.symm 1))

end PointedSSet

namespace SSet

/-- A symmetric spectrum of abelian groups: simplices abelian groups, `0` the base, faces,
degeneracies, `Σₙ` and `σₙ(-, t)` additive.
See more: Schwede, Symmetric spectra, Exercise E.II.13.
Catalogue: ht-con-the-chain-complex-ca-of-a-symmetric-spectrum-of-abelian-grou. -/
structure SymmetricSpectrumAb extends SSet.SymmetricSpectrum.{0} where
  [grp : ∀ n k, AddCommGroup ((X n).obj k)]
  map_add : ∀ n {k k'} (θ : k ⟶ k') (x y : (X n).obj k),
    (X n).map θ (x + y) = (X n).map θ x + (X n).map θ y
  base_zero : ∀ n k, (base n).app k PUnit.unit = 0
  act_add : ∀ n γ k (x y : (X n).obj k),
    (act n γ).hom.app k (x + y) = (act n γ).hom.app k x + (act n γ).hom.app k y
  σ_add : ∀ n k (x y : (X n).obj k) t,
    (σ n).app k ⟨x + y, t⟩ = (σ n).app k ⟨x, t⟩ + (σ n).app k ⟨y, t⟩

attribute [instance] SymmetricSpectrumAb.grp

namespace SymmetricSpectrumAb

variable (A : SymmetricSpectrumAb)

/-- The level `Aₙ` as a simplicial `ℤ`-module.
See more: Schwede, Symmetric spectra, Exercise E.II.13.
Catalogue: ht-con-the-chain-complex-ca-of-a-symmetric-spectrum-of-abelian-grou. -/
def levelModule (n : ℕ) : SimplicialObject (ModuleCat.{0} ℤ) where
  obj k := ModuleCat.of ℤ ((A.X n).obj k)
  map θ := ModuleCat.ofHom
    (AddMonoidHom.mk' (fun x => (A.X n).map θ x) (A.map_add n θ)).toIntLinearMap
  map_id k := by ext x; exact ConcreteCategory.congr_hom ((A.X n).map_id k) x
  map_comp θ θ' := by ext x; exact ConcreteCategory.congr_hom ((A.X n).map_comp θ θ') x

/-- `γ ∈ Σₙ` acting on the simplicial module `Aₙ`.
See more: Schwede, Symmetric spectra, Exercise E.II.13.
Catalogue: ht-con-the-chain-complex-ca-of-a-symmetric-spectrum-of-abelian-grou. -/
def levelAct (n : ℕ) (γ : Equiv.Perm (Fin n)) : A.levelModule n ⟶ A.levelModule n where
  app k := ModuleCat.ofHom
    (AddMonoidHom.mk' (fun x => (A.act n γ).hom.app k x) (A.act_add n γ k)).toIntLinearMap
  naturality k k' θ := by ext x; exact NatTrans.naturality_apply (A.act n γ).hom θ x

/-- `t_ν ∈ Δ[1]_{k+1}` (`i ↦ 0` iff `i ≤ ν`), the `1`-simplex degenerated away from `ν`.
See more: Schwede, Symmetric spectra, Exercise E.II.13.
Catalogue: ht-con-the-chain-complex-ca-of-a-symmetric-spectrum-of-abelian-grou. -/
def shuffleSimplex {k : ℕ} (ν : Fin (k + 1)) : (Δ[1] : SSet.{0}).obj (op ⦋k + 1⦌) :=
  stdSimplex.objMk ⟨fun i => if i.val ≤ ν.val then 0 else 1, fun i j (h : i.val ≤ j.val) => by
    by_cases hi : i.val ≤ ν.val <;> by_cases hj : j.val ≤ ν.val <;>
      simp only [hi, hj, if_true, if_false] <;> first | decide | (exfalso; omega)⟩

/-- `x ↦ σₙ(∇(ι ⊗ x)) = Σ_ν (-1)^ν σₙ(s_ν x, t_ν)`, `ι ∈ N₁ ℤ̃[S¹]` the fundamental class
(the sign `(-1)ᵏ` times that of `∇(x ⊗ ι)`, so that it anticommutes with the differentials, as the
shift signs `(-1)ⁿ` of `(N Aₙ)[-n]` require).
See more: Schwede, Symmetric spectra, Exercise E.II.13.
Catalogue: ht-con-the-chain-complex-ca-of-a-symmetric-spectrum-of-abelian-grou. -/
def shuffle (n k : ℕ) : (A.X n).obj (op ⦋k⦌) →+ (A.X (n + 1)).obj (op ⦋k + 1⦌) :=
  ∑ ν : Fin (k + 1), ((-1 : ℤ) ^ ν.val) •
    (AddMonoidHom.mk' (fun x => (A.σ n).app _ ⟨x, shuffleSimplex ν⟩)
      fun x y => A.σ_add n _ x y _).comp
      (AddMonoidHom.mk' (fun x => (A.X n).map (SimplexCategory.σ ν).op x) (A.map_add n _))

/-- The normalized shuffle transition `N_k Aₙ → N_{k+1} Aₙ₊₁`.
See more: Schwede, Symmetric spectra, Exercise E.II.13.
Catalogue: ht-con-the-chain-complex-ca-of-a-symmetric-spectrum-of-abelian-grou. -/
noncomputable def transition (n k : ℕ) : ((normalizedMooreComplex _).obj (A.levelModule n)).X k ⟶
    ((normalizedMooreComplex _).obj (A.levelModule (n + 1))).X (k + 1) :=
  (inclusionOfMooreComplexMap (A.levelModule n)).f k ≫
    ModuleCat.ofHom (A.shuffle n k).toIntLinearMap ≫
      (DoldKan.PInftyToNormalizedMooreComplex (A.levelModule (n + 1))).f (k + 1)

/-- `(N Aₙ)[-n]`, `(N Aₙ)[-n]ⁱ = N_{n-i} Aₙ`, differential times `(-1)ⁿ`.
See more: Schwede, Symmetric spectra, Exercise E.II.13.
Catalogue: ht-con-the-chain-complex-ca-of-a-symmetric-spectrum-of-abelian-grou. -/
noncomputable def shiftedNormalized (n : ℕ) : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  (shiftFunctor _ (-(n : ℤ))).obj
    (((normalizedMooreComplex _).obj (A.levelModule n)).extend ComplexShape.embeddingDownNat)

/-- `(N Aₙ)[-n]ⁱ ≅ N_k Aₙ` for `i = n - k`.
See more: Schwede, Symmetric spectra, Exercise E.II.13.
Catalogue: ht-con-the-chain-complex-ca-of-a-symmetric-spectrum-of-abelian-grou. -/
noncomputable def shiftedNormalizedXIso (n k : ℕ) (i : ℤ) (h : i = n - k) :
    (A.shiftedNormalized n).X i ≅ ((normalizedMooreComplex _).obj (A.levelModule n)).X k :=
  CochainComplex.shiftFunctorObjXIso _ _ _ (-(k : ℤ)) (by change -(k : ℤ) = i + -(n : ℤ); omega) ≪≫
    HomologicalComplex.extendXIso _ _ rfl

/-- The `I`-functor `n ↦ (N Aₙ)[-n]`: inclusions act by the shuffle transition, `γ ∈ Σₙ` by
`sgn(γ)·N(γ)[-n]` (the desuspension `[-n]` carries the sign representation, as `sgn(γ)·γ_*` in
`NaiveToTrue.iFunctor`).
See more: Schwede, Symmetric spectra, Exercise E.II.13.
Catalogue: ht-con-the-chain-complex-ca-of-a-symmetric-spectrum-of-abelian-grou. -/
structure ChainIFunctor where
  map : ∀ {m n : FinInjOmega.FinitePart}, (m ⟶ n) → (A.shiftedNormalized m ⟶ A.shiftedNormalized n)
  map_id : ∀ n, map (𝟙 n) = 𝟙 _
  map_comp : ∀ {l m n : FinInjOmega.FinitePart} (f : l ⟶ m) (g : m ⟶ n), map (f ≫ g) = map f ≫ map g
  map_succ : ∀ (n k : ℕ) (i : ℤ) (h : i = n - k), (A.shiftedNormalizedXIso n k i h).inv ≫
    (map (FinInjOmega.inclusions.map (homOfLE (Nat.le_succ n)))).f i ≫
      (A.shiftedNormalizedXIso (n + 1) (k + 1) i (by omega)).hom = A.transition n k
  map_perm : ∀ n (γ : Equiv.Perm (Fin n)),
    @map (show FinInjOmega.FinitePart from n) (show FinInjOmega.FinitePart from n)
      ⟨show Fin n ↪ Fin n from γ.toEmbedding⟩ =
      ((Equiv.Perm.sign γ : ℤˣ) : ℤ) • (shiftFunctor _ (-(n : ℤ))).map (HomologicalComplex.extendMap
        ((normalizedMooreComplex _).map (A.levelAct n γ)) ComplexShape.embeddingDownNat)

/-- The complex `CA = colim_n (N Aₙ)[-n]` with its tame `M`-action (colimit of the `I`-functor).
See more: Schwede, Symmetric spectra, Exercise E.II.13.
Catalogue: ht-con-the-chain-complex-ca-of-a-symmetric-spectrum-of-abelian-grou. -/
noncomputable def chainComplex (F : A.ChainIFunctor) :
    Action (CochainComplex (ModuleCat.{0} ℤ) ℤ) InjectionMonoid :=
  InjectionMonoid.colimitAction
    { obj := A.shiftedNormalized, map := F.map, map_id := F.map_id, map_comp := F.map_comp }

end SymmetricSpectrumAb

/-- The abelian group of `k`-simplices of `ℤ[X]ₙ`.
See more: Schwede, Symmetric spectra, Exercise E.II.13(iii).
Catalogue: ht-con-the-chain-complex-cx-of-a-symmetric-spectrum-of-simplicial-s. -/
noncomputable instance SymmetricSpectrum.instAddCommGroupLinearization
    (X : SSet.SymmetricSpectrum.{0}) (n : ℕ) (k : SimplexCategoryᵒᵖ) :
    AddCommGroup (((SymmetricSpectrum.linearization ℤ X).X n).obj k) :=
  inferInstanceAs (AddCommGroup (ReducedLinearization ℤ _ _))

/-- `ℤ[X]` as a symmetric spectrum of abelian groups.
See more: Schwede, Symmetric spectra, Exercise E.II.13(iii).
Catalogue: ht-con-the-chain-complex-cx-of-a-symmetric-spectrum-of-simplicial-s. -/
noncomputable def SymmetricSpectrum.linearizationAb (X : SSet.SymmetricSpectrum.{0}) :
    SymmetricSpectrumAb where
  toSymmetricSpectrum := SymmetricSpectrum.linearization ℤ X
  grp _ _ := inferInstance
  map_add n _ _ θ x y := map_add (ReducedLinearization.mapOf ℤ (fun z => (X.X n).map θ z)
    (NatTrans.naturality_apply (X.base n) θ PUnit.unit).symm) x y
  base_zero _ _ := rfl
  act_add n γ k x y := map_add (ReducedLinearization.mapOf ℤ (fun z => (X.act n γ).hom.app k z)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (X.act_base n γ) k) PUnit.unit)) x y
  σ_add n k x y t := map_add (ReducedLinearization.mapOf ℤ (fun z => (X.σ n).app k ⟨z, t⟩)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (X.σ_base n) k) ⟨PUnit.unit, t⟩)) x y

end SSet

attribute [local instance high] Rep.hV2 in
/-- `ℤ ⊗^L_{ℤM} C` from a K-projective complex `P` of `ℤM`-modules, `M`-quasi-isomorphic to `C`.
See more: Schwede, Symmetric spectra, Exercise E.II.13(iii).
Catalogue: ht-con-the-chain-complex-cx-of-a-symmetric-spectrum-of-simplicial-s. -/
structure InjectionMonoid.DerivedCoinvariants
    (V : Action (CochainComplex (ModuleCat.{0} ℤ) ℤ) InjectionMonoid) where
  P : CochainComplex (Rep.{0} ℤ InjectionMonoid) ℤ
  [kProjective : P.IsKProjective]
  π : ((forget₂ (Rep.{0} ℤ InjectionMonoid) (ModuleCat.{0} ℤ)).mapHomologicalComplex _).obj P ⟶ V.V
  equivariant : ∀ (g : InjectionMonoid) (i : ℤ),
    ModuleCat.ofHom ((P.X i).ρ g) ≫ π.f i = π.f i ≫ (V.ρ g).f i
  [quasiIso : QuasiIso π]

namespace SSet

/-- The complex `CX = ℤ ⊗^L_{ℤM} C(ℤ[X])` of a symmetric spectrum of simplicial sets.
See more: Schwede, Symmetric spectra, Exercise E.II.13(iii).
Catalogue: ht-con-the-chain-complex-cx-of-a-symmetric-spectrum-of-simplicial-s. -/
noncomputable def SymmetricSpectrum.chainComplex (X : SSet.SymmetricSpectrum.{0})
    (F : (SymmetricSpectrum.linearizationAb X).ChainIFunctor)
    (D : InjectionMonoid.DerivedCoinvariants
      ((SymmetricSpectrum.linearizationAb X).chainComplex F)) :
    CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  ((Rep.coinvariantsFunctor ℤ InjectionMonoid).mapHomologicalComplex _).obj D.P

end SSet
