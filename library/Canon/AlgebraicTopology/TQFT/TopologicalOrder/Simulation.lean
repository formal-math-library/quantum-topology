import Canon.AlgebraicTopology.TQFT.ModularFunctor.Unitary
import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Anyon


universe v u

noncomputable section

open CategoryTheory MonoidalCategory Module
open scoped InnerProductSpace

namespace CategoryTheory.MonoidalCategory

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]

abbrev naturalQudit : Type (max u v) :=
  DirectSum (SimpleClass C × SimpleClass C × SimpleClass C)
    fun abc => abc.1.1.out ⊗ abc.2.1.1.out ⟶ abc.2.2.1.out

abbrev naturalQuditDim : ℕ := finrank ℂ (naturalQudit C)

variable {C}

def tensorPowAdd (X : C) (a : ℕ) : (b : ℕ) → (tensorPow X a ⊗ tensorPow X b ≅ tensorPow X (a + b))
  | 0 => ρ_ _
  | b + 1 => (α_ _ _ _).symm ≪≫ whiskerRightIso (tensorPowAdd X a b) X

def tensorPowMul (X : C) (k : ℕ) : (N : ℕ) → (tensorPow (tensorPow X k) N ≅ tensorPow X (k * N))
  | 0 => Iso.refl _
  | N + 1 => whiskerRightIso (tensorPowMul X k N) _ ≪≫ tensorPowAdd X (k * N) k

def tensorPowMap {A B : C} : (N : ℕ) → (Fin N → (A ⟶ B)) → (tensorPow A N ⟶ tensorPow B N)
  | 0, _ => 𝟙 _
  | N + 1, f => tensorPowMap N (fun j => f j.castSucc) ⊗ₘ f (Fin.last N)

structure DenseEncoding (X t : C) (n N d : ℕ) where
  encode : ((Fin N → Fin d) → ℂ) →ₗ[ℂ] anyonSpace X t n
  injective : Function.Injective encode

structure SparseEncoding (X t : C) (N k d : ℕ) where
  charge : C
  simple_charge : Simple charge
  fusionTree : Fin d → anyonSpace X charge k
  linearIndependent : LinearIndependent ℂ fusionTree
  outer : t ⟶ tensorPow charge N
  outer_ne_zero : outer ≠ 0

def SparseEncoding.encode {X t : C} {N k d : ℕ} (E : SparseEncoding X t N k d) :
    ((Fin N → Fin d) → ℂ) →ₗ[ℂ] anyonSpace X t (k * N) :=
  Fintype.linearCombination ℂ fun c =>
    E.outer ≫ tensorPowMap N (fun j => E.fusionTree (c j)) ≫ (tensorPowMul X k N).hom

end CategoryTheory.MonoidalCategory

namespace Matrix

def ofCircuit {d : ℕ} (m : ℕ) (c : List (Fin (m - 1) × Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ)) :
    Matrix (Fin m → Fin d) (Fin m → Fin d) ℂ :=
  c.foldl (fun M g => g.2.twoSiteAt m g.1 * M) 1

def Simulates {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (M : Matrix ι ι ℂ) (e : E →ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    (U : E →ₗ[ℂ] E) : Prop :=
  ∃ ξ : Circle, ∀ x, M.toEuclideanLin (e x) = (ξ : ℂ) • e (U x)

end Matrix

namespace ColoredSurface.UnitaryModularFunctor

variable {C : Type*} [Category C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [IsFusionCategory ℂ C]
  [Simple (𝟙_ C)]

def EfficientlySimulates (V : UnitaryModularFunctor C) {ι : Type*} (Y : ι → ColoredSurface C)
    (S : ∀ i, Set (End (Y i))) (m : ι → ℕ)
    (e : ∀ i, V.obj (Y i) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (m i) → Fin (naturalQuditDim C)))
    (G : Finset (Matrix (Fin 2 → Fin (naturalQuditDim C)) (Fin 2 → Fin (naturalQuditDim C)) ℂ)) :
    Prop :=
  (∀ g ∈ G, g ∈ Matrix.unitaryGroup _ ℂ) ∧ (∀ i, (S i).Finite ∧ Submonoid.closure (S i) = ⊤) ∧
    ∃ K : ℕ, ∀ i (w : List (End (Y i))), (∀ s ∈ w, s ∈ S i) →
      ∃ c : List (Fin (m i - 1) × Matrix (Fin 2 → Fin (naturalQuditDim C))
          (Fin 2 → Fin (naturalQuditDim C)) ℂ),
        (∀ g ∈ c, g.2 ∈ G) ∧ c.length ≤ K * (m i + w.length + 1) ^ K ∧
          (Matrix.ofCircuit (m i) c).Simulates (e i) (V.map w.prod)

end ColoredSurface.UnitaryModularFunctor
