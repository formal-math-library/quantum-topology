import Canon.Computability.Quantum.Circuit
import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Hamiltonian
import Canon.AlgebraicTopology.TQFT.TopologicalOrder.ToricCode
import Mathlib.Topology.MetricSpace.BundledFun

open Matrix

noncomputable section

namespace QuantumComputing
local notation "Op[" n "]" => Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ










structure QubitGeometry (n : ℕ) extends PseudoMetric (Fin n) ℕ where
  eq_of_dist_eq_zero : ∀ x y, toPseudoMetric x y = 0 → x = y

structure LocalLayer (n k : ℕ) (G : QubitGeometry n) where
  size : ℕ
  support : Fin size → Finset (Fin n)
  gate : Fin size → Op[n]
  unitary : ∀ j, gate j ∈ unitaryGroup (Fin n → Fin 2) ℂ
  supportedOn : ∀ j, IsSupportedOn (support j) (gate j)
  diam_le : ∀ j, ∀ x ∈ support j, ∀ y ∈ support j, G.toPseudoMetric x y ≤ k
  disjoint : Pairwise fun i j => Disjoint (support i) (support j)

def LocalLayer.toMatrix {n k : ℕ} {G : QubitGeometry n} (L : LocalLayer n k G) : Op[n] :=
  (List.ofFn L.gate).prod

def IsLocalCircuitImage {n : ℕ} (G : QubitGeometry n) (k D : ℕ)
    (ψ φ : (Fin n → Fin 2) → ℂ) : Prop :=
  ∃ c : List (LocalLayer n k G), c.length ≤ D ∧ (c.map LocalLayer.toMatrix).prod *ᵥ ψ = φ

def IsProductState {n : ℕ} (φ : (Fin n → Fin 2) → ℂ) : Prop :=
  ∃ f : Fin n → Fin 2 → ℂ, (∀ i, ∑ b, Complex.normSq (f i b) = 1) ∧ ∀ x, φ x = ∏ i, f i (x i)

def IsTrivialFamily {A : Type*} (m : A → ℕ) (G : ∀ a, QubitGeometry (m a))
    (ψ : ∀ a, (Fin (m a) → Fin 2) → ℂ) : Prop :=
  ∃ k D : ℕ, ∀ a, ∃ φ, IsProductState φ ∧ IsLocalCircuitImage (G a) k D (ψ a) φ

def IsTopologicallyOrdered {A : Type*} (m : A → ℕ) (G : ∀ a, QubitGeometry (m a))
    (ψ : ∀ a, (Fin (m a) → Fin 2) → ℂ) : Prop :=
  (∀ a, ∑ x, Complex.normSq (ψ a x) = 1) ∧ ¬ IsTrivialFamily m G ψ

def Phase {A : Type*} (m : A → ℕ) (G : ∀ a, QubitGeometry (m a)) : Type _ :=
  Quot fun ψ ψ' : {ψ : ∀ a, (Fin (m a) → Fin 2) → ℂ // ∀ a, ∑ x, Complex.normSq (ψ a x) = 1} =>
    ∃ k D : ℕ, ∀ a, IsLocalCircuitImage (G a) k D (ψ.1 a) (ψ'.1 a)

def Phase.mk {A : Type*} {m : A → ℕ} (G : ∀ a, QubitGeometry (m a))
    (ψ : {ψ : ∀ a, (Fin (m a) → Fin 2) → ℂ // ∀ a, ∑ x, Complex.normSq (ψ a x) = 1}) :
    Phase m G :=
  Quot.mk _ ψ

def Phase.IsTopological {A : Type*} {m : A → ℕ} {G : ∀ a, QubitGeometry (m a)}
    (P : Phase m G) : Prop :=
  ∀ ψ, Phase.mk G ψ = P → IsTopologicallyOrdered m G ψ.1

end QuantumComputing

namespace SquareLattice
variable {L M : ℕ} [NeZero L] [NeZero M]

def electricCharges (ψ : Z2GaugeField (Edge L M) → ℂ) : Set (ZMod L × ZMod M) :=
  {s | ψ ≠ 0 ∧ starOperator s *ᵥ ψ = -ψ}

def magneticVortices (ψ : Z2GaugeField (Edge L M) → ℂ) : Set (ZMod L × ZMod M) :=
  {p | ψ ≠ 0 ∧ plaquetteOperator p *ᵥ ψ = -ψ}

end SquareLattice

abbrev ToricCodeAnyon : Type := ZMod 2 × ZMod 2

namespace ToricCodeAnyon

def vacuum : ToricCodeAnyon := 0

def e : ToricCodeAnyon := (1, 0)

def m : ToricCodeAnyon := (0, 1)

def epsilon : ToricCodeAnyon := e + m

open scoped Classical in
def ofRegion {L M : ℕ} [NeZero L] [NeZero M] (ψ : Z2GaugeField (SquareLattice.Edge L M) → ℂ)
    (Rv Rp : Finset (ZMod L × ZMod M)) : ToricCodeAnyon :=
  (((Rv.filter (· ∈ SquareLattice.electricCharges ψ)).card : ZMod 2),
    ((Rp.filter (· ∈ SquareLattice.magneticVortices ψ)).card : ZMod 2))

end ToricCodeAnyon

structure ParticleTransport (R T : Type*) [Ring R] where
  vacuum : T
  proj : T → Fin 3 → R
  proj_idem : ∀ x s, IsIdempotentElem (proj x s)
  proj_orth : ∀ x y s, x ≠ y → proj x s * proj y s = 0
  proj_comm : ∀ x y s t, s ≠ t → Commute (proj x s) (proj y t)
  size : ℕ
  left : Fin size → R
  right : Fin size → R
  left_comm_right : ∀ j k, Commute (left j) (right k)
  left_comm_proj : ∀ x k, Commute (left k) (proj x 2)
  right_comm_proj : ∀ x k, Commute (right k) (proj x 0)

namespace ParticleTransport
variable {R T : Type*} [Ring R] (P : ParticleTransport R T)

def operator : R := ∑ k, P.left k * P.right k

def localized (a : T) : R :=
  P.proj a 0 * P.proj P.vacuum 1 * P.proj P.vacuum 2 * P.operator * P.proj P.vacuum 0 *
    P.proj P.vacuum 1 * P.proj a 2

def localizedLeft (a : T) (k : Fin P.size) : R :=
  P.proj a 0 * P.left k * P.proj P.vacuum 0 * P.proj P.vacuum 1

def localizedRight (a : T) (k : Fin P.size) : R :=
  P.proj P.vacuum 1 * P.proj P.vacuum 2 * P.right k * P.proj a 2

def Moves (a : T) : Prop :=
  P.localized a ≠ 0

end ParticleTransport

end
