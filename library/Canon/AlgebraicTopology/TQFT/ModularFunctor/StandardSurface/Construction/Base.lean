import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Core
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Order.CompletePartialOrder
import Mathlib.Topology.Homotopy.Path

/-!
# Building the standard punctured spheres: the definitions behind existence

This file sets up the triangulations `Kn n`, the notion `Rz` of an extended surface realising a
triangulation, and the planar region `Raw.modelSurface n` that serves as the target of the charts.
The structure `ModularFunctor.StandardSurface` is deliberately not mentioned: one first proves from
the definitions below that the charted surfaces exist, and only then assembles the structure.
-/

noncomputable section
open Set Topology Complex
open ComplexConjugate ExtendedSurface
open ModularFunctor ModularFunctor.LabelSet
open scoped Real unitInterval
open scoped Classical

namespace StandardSurfaceConstruction

def IsoStep {X : Type} [TopologicalSpace X] (U : Set X) (a b : C(stdPLTriangle, X)) : Prop :=
  ∃ H : C(unitInterval × stdPLTriangle, X),
    (∀ s, IsEmbedding fun p => H (s, p)) ∧
    (∀ p, H (0, p) = a p) ∧
    (∀ p, H (1, p) = b p) ∧
    ∀ s p, H (s, p) ∈ U

def IsoIn {X : Type} [TopologicalSpace X] (U : Set X) (a b : C(stdPLTriangle, X)) : Prop :=
  Relation.ReflTransGen (IsoStep U) a b

abbrev Iso {X : Type} [TopologicalSpace X] (a b : C(stdPLTriangle, X)) : Prop :=
  Relation.ReflTransGen IsotopicThroughEmbeddings a b

def intr (Y : ExtendedSurface) : Set Y.carrier :=
  (⋃ k, range (Y.param k))ᶜ

def IntConn (Y : ExtendedSurface) : Prop :=
  ∀ a b, Y.IsPositiveSubchart a → Y.IsPositiveSubchart b →
    range a ⊆ intr Y → range b ⊆ intr Y → IsoIn (intr Y) a b

def ChartsDense (Y : ExtendedSurface) : Prop :=
  ∀ O : Set Y.carrier, IsOpen O → O.Nonempty →
    ∃ a, Y.IsPositiveSubchart a ∧ range a ⊆ O ∩ intr Y

def ChartClause (S T : ExtendedSurface)
    (φ : C(S.carrier, T.carrier)) : Prop :=
  ∀ a, S.IsPositiveSubchart a → Function.Injective (fun p => φ (a p)) →
    ∃ b, T.IsPositiveChart b ∧ Iso (φ.comp a) b

def IsoLaws : Prop :=
  (∀ (X : Type) [TopologicalSpace X] (O : Set X) (a b : C(stdPLTriangle, X)),
    IsoIn O a b → IsoIn O b a ∧ Iso a b) ∧
  (∀ (X : Type) [TopologicalSpace X] (a b : C(stdPLTriangle, X)), Iso a b → Iso b a) ∧
  (∀ (X Z : Type) [TopologicalSpace X] [TopologicalSpace Z] [T2Space Z] (O : Set X)
    (h : C(X, Z)) (a b : C(stdPLTriangle, X)),
    InjOn h O → IsoIn O a b → Iso (h.comp a) (h.comp b)) ∧
  ∀ (S : ExtendedSurface), CompactSpace S.carrier ∧ T2Space S.carrier

def Shrink : Prop :=
  ∀ (S : ExtendedSurface),
    (∀ a, S.IsPositiveChart a → S.IsPositiveSubchart a) ∧
    (∀ a, S.IsPositiveSubchart a →
      ∃ b, S.IsPositiveSubchart b ∧ range b ⊆ intr S ∧ IsoIn (range a) a b) ∧
    ∀ a, S.IsPositiveSubchart a → ∃ b, S.IsPositiveChart b ∧ Iso a b

def MapCrit : Prop :=
  ∀ (S T : ExtendedSurface) (h : C(S.carrier, T.carrier)),
    IntConn S → InjOn h (intr S) →
    (∃ a b, S.IsPositiveSubchart a ∧ range a ⊆ intr S ∧
      T.IsPositiveChart b ∧ Iso (h.comp a) b) →
    ChartClause S T h

def ClauseOP : Prop :=
  ∀ (S T : ExtendedSurface) (h : C(S.carrier, T.carrier)),
    Function.Injective h → ChartClause S T h → IsOrientationPreserving S T h

def IdIso : Prop :=
  ∀ (S : ExtendedSurface) (H : C(unitInterval × S.carrier, S.carrier)),
    (∀ s, Function.Injective fun p => H (s, p)) → (∀ p, H (0, p) = p) →
    IsOrientationPreserving S S ⟨fun p => H (1, p), by fun_prop⟩

def IsotopyLaws : Prop :=
  (∀ S₁ S₂ : ExtendedSurface, Equivalence (Isotopic (Y₁ := S₁) (Y₂ := S₂))) ∧
  (∀ (S₁ S₂ : ExtendedSurface) (h k : Homeo S₁ S₂),
    (∀ p, h.toHomeomorph p = k.toHomeomorph p) → Isotopic h k) ∧
  (∀ (S₁ S₂ S₃ : ExtendedSurface) (h h' : Homeo S₁ S₂) (k k' : Homeo S₂ S₃),
    Isotopic h h' → Isotopic k k' → Isotopic (h.trans k) (h'.trans k')) ∧
  ∀ (S₁ S₂ S₃ : ExtendedSurface) (h : Homeo S₁ S₂) (k : Homeo S₂ S₃),
    MappingClass.trans (Quot.mk _ h : MappingClass S₁ S₂) (Quot.mk _ k) = Quot.mk _ (h.trans k)

def GlueOfMap : Prop :=
  ∀ (S T : ExtendedSurface) (τ : Equiv.Perm S.boundaryIndex) (h : C(S.carrier, T.carrier)),
    Function.Surjective h →
    (∀ p q, h p = h q ↔ Relation.EqvGen (S.GluingRel τ) p q) →
    ∃ e : T.carrier ≃ₜ S.GluedSpace τ, ∀ p, e (h p) = S.gluingMap τ p

def ang (x : stdPLCircle) : ℝ :=
  if (x : Fin (2 + 1) →₀ ℝ) 2 = 0 then
    (x : Fin (2 + 1) →₀ ℝ) 1
  else if (x : Fin (2 + 1) →₀ ℝ) 0 = 0 then
    1 + (x : Fin (2 + 1) →₀ ℝ) 2
  else
    2 + (x : Fin (2 + 1) →₀ ℝ) 0

def circ (x : stdPLCircle) : Circle :=
  Circle.exp (2 * π * ang x / 3)

def CircLaws : Prop :=
  (∃ e : stdPLCircle ≃ Circle, ∀ t, e t = circ t) ∧
  (∀ t, ang t ∈ Ico (0 : ℝ) 3) ∧
  (∀ (t : stdPLCircle) (j : Fin (2 + 1)),
    (t : Fin (2 + 1) →₀ ℝ) = Finsupp.single j 1 → ang t = (j : ℕ)) ∧
  ∀ t, circ (stdPLCircle.reflect t) = (circ t)⁻¹

structure Tri (V ι : Type) where
  pos : (Fin 3 → V) → Prop
  bd : ι → Fin 4 → V

structure Tri.Good {V ι : Type}
    (K : Tri V ι) : Prop where
  inj : ∀ t, K.pos t → Function.Injective t
  cyc : ∀ t, K.pos t → K.pos (t ∘ finRotate 3)
  asym : ∀ t, K.pos t → ¬ K.pos (t ∘ Equiv.swap 0 1)
  opp : ∀ u v x y, K.pos ![u, x, y] → K.pos ![v, x, y] → u = v
  cover : ∀ u, ∃ x y, K.pos ![u, x, y]
  link : ∀ u x y,
    (∃ z, K.pos ![u, x, z] ∨ K.pos ![u, z, x]) →
    (∃ z, K.pos ![u, y, z] ∨ K.pos ![u, z, y]) →
    Relation.EqvGen (fun x y => K.pos ![u, x, y]) x y
  bd_edge : ∀ j k,
    (∃ u, K.pos ![u, K.bd j k, K.bd j (k + 1)]) ∧
    ∀ v, ¬ K.pos ![v, K.bd j (k + 1), K.bd j k]
  bd_all : ∀ u x y, K.pos ![u, x, y] → (∀ v, ¬ K.pos ![v, y, x]) →
    ∃ j k, x = K.bd j k ∧ y = K.bd j (k + 1)
  bd_inj : Function.Injective fun z : ι × Fin 4 => K.bd z.1 z.2

def Tri.Conn {V ι : Type} (L : Tri V ι) : Prop :=
  ∀ x y : V, Relation.EqvGen (fun x y => ∃ z, L.pos ![x, y, z]) x y

def Tri.sum {V ι V' ι' : Type} (L : Tri V ι) (L' : Tri V' ι') :
    Tri (V ⊕ V') (ι ⊕ ι') where
  pos t :=
    (∃ s, L.pos s ∧ t = Sum.inl ∘ s) ∨
    ∃ s, L'.pos s ∧ t = Sum.inr ∘ s
  bd :=
    Sum.elim (fun j k => Sum.inl (L.bd j k)) fun j k => Sum.inr (L'.bd j k)

/-- The condition that makes all crossing numbers of cycles vanish: whenever an antisymmetric
function on the edges of `L` sums to zero around each triangle and is zero on every boundary edge,
it is the difference of the values of some function on the vertices. -/
def Tri.CrossFree {V ι : Type} (L : Tri V ι) : Prop :=
  ∀ A : V → V → ℝ,
    (∀ x y, A y x = -A x y) →
    (∀ x y z, L.pos ![x, y, z] → A x y + A y z + A z x = 0) →
    (∀ j k, A (L.bd j k) (L.bd j (k + 1)) = 0) →
    ∃ h : V → ℝ, ∀ u x y, L.pos ![u, x, y] → A x y = h y - h x

structure Rz {V ι : Type}
    (K : Tri V ι) (Y : ExtendedSurface) where
  vtx (u : V) : EuclideanSpace ℝ (Fin Y.pl.N)
  indep : AffineIndependent ℝ vtx
  faces : ∀ A : Finset (EuclideanSpace ℝ (Fin Y.pl.N)),
    A ∈ Y.pl.complex.faces ↔
      A.Nonempty ∧ ∃ t, K.pos t ∧ A ⊆ Finset.univ.image (vtx ∘ t)
  orient : ∀ t, K.pos t → Y.orientation.toFun (vtx ∘ t) = 1
  idx : ι ≃ Y.boundaryIndex
  param : ∀ (j : ι) (t : stdPLCircle) (k : Fin 4),
    ((k : ℕ) : ℝ) ≤ 4 * ang t / 3 → 4 * ang t / 3 ≤ (k : ℕ) + 1 →
    (Y.pl.homeo.symm (Y.param (idx j) t) : EuclideanSpace ℝ (Fin Y.pl.N)) =
      ((k : ℕ) + 1 - 4 * ang t / 3) • vtx (K.bd j k) +
        (4 * ang t / 3 - (k : ℕ)) • vtx (K.bd j (k + 1))

def Rz.IsPt {V ι : Type} [Fintype V] {K : Tri V ι} {Y : ExtendedSurface}
    (ρ : Rz K Y) (p : Y.carrier) (c : V → ℝ) : Prop :=
  (∀ u, 0 ≤ c u) ∧
  ∑ u, c u = 1 ∧
  (Y.pl.homeo.symm p : EuclideanSpace ℝ (Fin Y.pl.N)) = ∑ u, c u • ρ.vtx u

def bv {V : Type} [Fintype V] (u : V) :
    EuclideanSpace ℝ (Fin (Fintype.card V)) :=
  EuclideanSpace.single (Fintype.equivFin V u) 1

def IsCx {V ι : Type} [Fintype V] (L : Tri V ι)
    (C : Geometry.SimplicialComplex ℝ
      (EuclideanSpace ℝ (Fin (Fintype.card V)))) : Prop :=
  ∀ A, A ∈ C.faces ↔
    A.Nonempty ∧ ∃ t, L.pos t ∧ A ⊆ Finset.univ.image (bv ∘ t)

def CxEx : Prop :=
  ∀ (V ι : Type) [Fintype V] (K : Tri V ι), K.Good →
    AffineIndependent ℝ (bv (V := V)) ∧
    ∃ C, IsCx K C ∧
      ∃ o : C.Orientation 2, ∀ t, K.pos t → o.toFun (bv ∘ t) = 1

def CxMfd : Prop :=
  ∀ (V ι : Type) [Fintype V] (K : Tri V ι) C, K.Good → IsCx K C →
    C.IsCombinatorialManifoldWithBoundary 2

def LinkEnum : Prop :=
  ∀ (A : Type) [Finite A] [Nonempty A] (r : A → A → Prop),
    (∀ x y z, r x y → r x z → y = z) →
    (∀ x y z, r x z → r y z → x = y) →
    (∀ x y, Relation.EqvGen r x y) →
    ∃ (n : ℕ) (e : Fin (n + 1) ≃ A),
      (∀ x y, r x y ↔ ∃ j : Fin (n + 1), (j : ℕ) + 1 < n + 1 ∧ x = e j ∧ y = e (j + 1)) ∨
      ∀ x y, r x y ↔ ∃ j, x = e j ∧ y = e (j + 1)

def RealEx : Prop :=
  ∀ (V ι : Type) [Fintype V] (K : Tri V ι), K.Good → K.CrossFree →
    ∃ S : ExtendedSurface, Nonempty (Rz K S) ∧ S.form = 0 ∧ S.lagrangian = ⊤

def LinkPL : Prop :=
  ∀ (N n : ℕ) (v : Fin (n + 2) → EuclideanSpace ℝ (Fin N))
    (C : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))), AffineIndependent ℝ v →
    ((∀ A, A ∈ C.faces ↔
        (∃ j, A = {v j}) ∨
        ∃ j : Fin (n + 2), (j : ℕ) + 1 < n + 2 ∧ A = {v j, v (j + 1)}) →
      C.IsCombinatorialBall 1) ∧
    (1 ≤ n →
      (∀ A, A ∈ C.faces ↔ (∃ j, A = {v j}) ∨ ∃ j, A = {v j, v (j + 1)}) →
      C.IsCombinatorialSphere 1)

def TameEx : Prop :=
  ∀ (V ι : Type) [Fintype V] (K : Tri V ι) (S : ExtendedSurface),
    Rz K S → K.Good → (K.Conn → IntConn S) ∧ ChartsDense S

def RealFacts : Prop :=
  ∀ (V ι : Type) [Fintype V] (K : Tri V ι) (S : ExtendedSurface) (R : Rz K S), K.Good →
    (∀ p, ∃ w t, R.IsPt p w ∧ K.pos t ∧ ∀ u, u ∉ range t → w u = 0) ∧
    (∀ w t, (∀ u, 0 ≤ w u) → ∑ u, w u = 1 → K.pos t → (∀ u, u ∉ range t → w u = 0) →
      ∃ p, R.IsPt p w) ∧
    (∀ p q w, R.IsPt p w → R.IsPt q w → p = q) ∧
    (∀ p w w', R.IsPt p w → R.IsPt p w' → w = w') ∧
    (∀ a, S.IsPositiveChart a ↔ ∃ t, K.pos t ∧ ∀ p : stdPLTriangle,
      (S.pl.homeo.symm (a p) : EuclideanSpace ℝ (Fin S.pl.N)) =
        ∑ j, (p : Fin (2 + 1) → ℝ) j • R.vtx (t j)) ∧
    ∀ (X : Type) [TopologicalSpace X] (F : S.carrier → X),
      (∀ t, K.pos t → ∀ a : C(stdPLTriangle, S.carrier),
        (∀ p : stdPLTriangle,
          (S.pl.homeo.symm (a p) : EuclideanSpace ℝ (Fin S.pl.N)) =
            ∑ j, (p : Fin (2 + 1) → ℝ) j • R.vtx (t j)) →
        Continuous (F ∘ a)) →
      Continuous F

def SimpPos : Prop :=
  ∀ (V ι V' ι' : Type) [Fintype V] [Fintype V'] (K : Tri V ι) (K' : Tri V' ι')
    (S S' : ExtendedSurface) (R : Rz K S) (R' : Rz K' S') (e : V ≃ V') (b : ι → ι'),
    K.Good → K'.Good →
    (∀ t, K.pos t ↔ K'.pos (e ∘ t)) →
    (∀ j k, e (K.bd j k) = K'.bd (b j) k) →
    S.form = 0 → S'.form = 0 →
    ∃ H : Homeo S S',
      (∀ p w, R.IsPt p w → R'.IsPt (H.toHomeomorph p) (w ∘ e.symm)) ∧
      ∀ j s, H.toHomeomorph (S.param (R.idx j) s) = S'.param (R'.idx (b j)) s

def SumGood : Prop :=
  ∀ (V ι V' ι' : Type) (K : Tri V ι) (K' : Tri V' ι'),
    K.Good → K'.Good → (K.sum K').Good

def SumEx : Prop :=
  ∀ (V ι V' ι' : Type) [Fintype V] [Fintype V'] (K : Tri V ι) (K' : Tri V' ι')
    (S S' W : ExtendedSurface) (R : Rz K S) (R' : Rz K' S') (RW : Rz (K.sum K') W),
    K.Good → K'.Good →
    ∃ h : W.carrier ≃ₜ S.carrier ⊕ S'.carrier,
      (∀ p w, R.IsPt p w → RW.IsPt (h.symm (Sum.inl p)) (Sum.elim w 0)) ∧
      (∀ p w, R'.IsPt p w → RW.IsPt (h.symm (Sum.inr p)) (Sum.elim 0 w)) ∧
      (∀ j s, h (W.param (RW.idx (Sum.inl j)) s) = Sum.inl (S.param (R.idx j) s)) ∧
      (∀ j s, h (W.param (RW.idx (Sum.inr j)) s) = Sum.inr (S'.param (R'.idx j) s)) ∧
      (∀ a, W.IsPositiveSubchart a →
        (∃ b, S.IsPositiveSubchart b ∧ ∀ p, h (a p) = Sum.inl (b p)) ∨
        ∃ b, S'.IsPositiveSubchart b ∧ ∀ p, h (a p) = Sum.inr (b p)) ∧
      IsOrientationPreserving S W
        ⟨h.symm ∘ Sum.inl, h.symm.continuous.comp continuous_inl⟩ ∧
      IsOrientationPreserving S' W
        ⟨h.symm ∘ Sum.inr, h.symm.continuous.comp continuous_inr⟩

abbrev Vx (n : ℕ) : Type :=
  (Fin n × Fin 4) ⊕ (Fin n × Fin 4) ⊕ Fin n ⊕ Bool

def vB {n : ℕ} (j : Fin n) (m : Fin 4) : Vx n :=
  Sum.inl (j, m)

def vI {n : ℕ} (j : Fin n) (m : Fin 4) : Vx n :=
  Sum.inr (Sum.inl (j, m))

def vS {n : ℕ} (j : Fin n) : Vx n :=
  Sum.inr (Sum.inr (Sum.inl j))

def vF {n : ℕ} : Vx n :=
  Sum.inr (Sum.inr (Sum.inr true))

def vK {n : ℕ} : Vx n :=
  Sum.inr (Sum.inr (Sum.inr false))

inductive Gen (n : ℕ) :
    Vx n → Vx n → Vx n → Prop
  | c1 (i : Fin n) (m : Fin 4) :
      (m : ℕ) < 2 → Gen n (vB i m) (vB i (m + 1)) (vI i (m + 1))
  | c2 (i : Fin n) (m : Fin 4) :
      (m : ℕ) < 2 → Gen n (vB i m) (vI i (m + 1)) (vI i m)
  | c3 (i : Fin n) (m : Fin 4) :
      2 ≤ (m : ℕ) → Gen n (vB i m) (vB i (m + 1)) (vI i m)
  | c4 (i : Fin n) (m : Fin 4) :
      2 ≤ (m : ℕ) → Gen n (vB i (m + 1)) (vI i (m + 1)) (vI i m)
  | f1 (i : Fin n) : Gen n (vI i 3) (vI i 0) vF
  | f2 (i : Fin n) : Gen n (vI i 0) (vI i 1) vF
  | k1 (i : Fin n) : Gen n (vI i 1) (vI i 2) vK
  | k2 (i : Fin n) : Gen n (vI i 2) (vI i 3) vK
  | s1 (i : Fin n) : Gen n (vI i 1) vK (vS i)
  | s2 (i : Fin n) : Gen n (vI i 1) (vS i) vF
  | s3 (i : Fin n) : Gen n (vI (finRotate n i) 3) vF (vS i)
  | s4 (i : Fin n) : Gen n (vI (finRotate n i) 3) (vS i) vK

def Kn (m : ℕ) : Tri (Vx m) (Fin m) where
  pos t :=
    Gen m (t 0) (t 1) (t 2) ∨
    Gen m (t 1) (t 2) (t 0) ∨
    Gen m (t 2) (t 0) (t 1)
  bd i k := vB i k

def rotV (m : ℕ) : Vx m ≃ Vx m :=
  Equiv.sumCongr
    (Equiv.prodCongr (finRotate m) (Equiv.refl _))
    (Equiv.sumCongr
      (Equiv.prodCongr (finRotate m) (Equiv.refl _))
      (Equiv.sumCongr (finRotate m) (Equiv.refl _)))

def KnGood : Prop :=
  ∀ n, 0 < n →
    (Kn n).Good ∧ (Kn n).Conn ∧ ∀ t, (Kn n).pos t ↔ (Kn n).pos (rotV n ∘ t)

namespace Raw

/-- In the plane model with `n` boundary circles, the disc with index `j` is centred at the real
point `(2 j - n) / n`. This repeats the value of `ModularFunctor.modelCentre n j` without
depending on that definition. -/
def modelCentre (n : ℕ) (j : Fin n) : ℂ :=
  ((2 * ((j : ℕ) : ℝ) - n) / n : ℝ)

/-- The common radius `1 / (2 n)` of the discs cut out of the plane model. This repeats the value
of `ModularFunctor.modelRadius n` without depending on that definition. -/
def modelRadius (n : ℕ) : ℝ :=
  1 / (2 * n)

/-- The plane model itself: from the closed unit disc one removes, for each `k ≠ 0`, the open disc
with centre `modelCentre m k` and radius `modelRadius m`. As a set it agrees with
`ModularFunctor.modelSurface m`, on which this definition does not depend. -/
def modelSurface (m : ℕ) : Set ℂ :=
  {w | ‖w‖ ≤ 1 ∧
    ∀ k : Fin m, (k : ℕ) ≠ 0 → modelRadius m ≤ ‖w - modelCentre m k‖}

/-- The map from the unit circle to the `k`-th boundary circle of the plane model. On the outer
circle it is the identity, on an inner circle it is `z ↦ c + r * conj z`. It agrees with
`ModularFunctor.modelParam m k`, but is stated without using that definition. -/
def modelParam (m : ℕ) (k : Fin m) (z : ℂ) : ℂ :=
  if (k : ℕ) = 0 then z
  else modelCentre m k + (modelRadius m : ℂ) * conj z

def dlt (m : ℕ) : ℝ :=
  modelRadius m / 2

def Pol (m : ℕ) (k : Fin m) (α r : ℝ) : ℂ :=
  if (k : ℕ) = 0 then
    ((1 - r * dlt m : ℝ) : ℂ) * (Circle.exp (π / 2 * (α + r)) : ℂ)
  else
    modelCentre m k +
      ((modelRadius m + r * dlt m : ℝ) : ℂ) * conj (Circle.exp (π / 2 * (α - r)) : ℂ)

def halfCore (n : ℕ) (sg : ℝ) : Set ℂ :=
  {w | 0 ≤ sg * w.im ∧ ‖w‖ ≤ 1 - dlt n ∧
    ∀ k : Fin n, (k : ℕ) ≠ 0 → modelRadius n + dlt n ≤ ‖w - modelCentre n k‖}

def Flatten : Prop :=
  ∀ n, 0 < n → ∀ ε : ℝ, ε = 1 ∨ ε = -1 →
    ∃ F : {w : ℂ | 0 ≤ ε * w.im ∧ ‖w‖ ≤ 1 - dlt n} ≃ₜ halfCore n ε,
      (∀ w, ((F w : ℂ)).re = (w : ℂ).re) ∧
      (∀ w : {w : ℂ | 0 ≤ ε * w.im ∧ ‖w‖ ≤ 1 - dlt n},
        ‖(w : ℂ)‖ = 1 - dlt n → (F w : ℂ) = w) ∧
      (∀ w : {w : ℂ | 0 ≤ ε * w.im ∧ ‖w‖ ≤ 1 - dlt n}, (w : ℂ).im = 0 →
        (∀ k : Fin n, (k : ℕ) ≠ 0 →
          modelRadius n + dlt n ≤ ‖(w : ℂ) - modelCentre n k‖) →
        (F w : ℂ) = w) ∧
      ∀ (w : {w : ℂ | 0 ≤ ε * w.im ∧ ‖w‖ ≤ 1 - dlt n}) (k : Fin n),
        (w : ℂ).im = 0 → (k : ℕ) ≠ 0 →
        ‖(w : ℂ) - modelCentre n k‖ ≤ modelRadius n + dlt n →
        ‖(F w : ℂ) - modelCentre n k‖ = modelRadius n + dlt n

def HalfCell : Prop :=
  ∀ n, 0 < n → ∀ ε : ℝ, ε = 1 ∨ ε = -1 →
    ∃ h : Metric.closedBall (0 : ℂ) 1 ≃ₜ halfCore n ε,
      ∀ (k : Fin n) (u : ℝ) (w : Metric.closedBall (0 : ℂ) 1), u ∈ Icc (0 : ℝ) 2 →
        ((w : ℂ) = Circle.exp (2 * π * (4 * (k : ℕ) + u) / (4 * n)) →
          (h w : ℂ) = Pol n k (3 + ε * u) 1) ∧
        ((w : ℂ) = Circle.exp (2 * π * (4 * (k : ℕ) + 2 + u) / (4 * n)) →
          (h w : ℂ) = ((1 - u / 2 : ℝ) : ℂ) * Pol n k 1 1 +
            ((u / 2 : ℝ) : ℂ) * Pol n (finRotate n k) 3 1)

def ModelCover : Prop :=
  ∀ n, 0 < n →
    (∀ w, w ∈ modelSurface n ↔ w ∈ halfCore n 1 ∨ w ∈ halfCore n (-1) ∨
      ∃ (k : Fin n) (α r : ℝ), r ∈ Icc (0 : ℝ) 1 ∧ w = Pol n k α r) ∧
    (∀ (k l : Fin n) (α r β r' : ℝ), r ∈ Icc (0 : ℝ) 1 → r' ∈ Icc (0 : ℝ) 1 →
      Pol n k α r = Pol n l β r' → k = l ∧ r = r' ∧ ∃ a : ℤ, β = α + 4 * a) ∧
    (∀ (k : Fin n) (α r ε : ℝ), r ∈ Icc (0 : ℝ) 1 → (ε = 1 ∨ ε = -1) →
      Pol n k α r ∈ halfCore n ε → r = 1) ∧
    ∀ w, w ∈ halfCore n 1 → w ∈ halfCore n (-1) → w.im = 0

def ctr (n : ℕ) (j : Fin n) : ℂ :=
  if (j : ℕ) = 0 then 0 else modelCentre n j

def PortFacts : Prop :=
  ∀ n, 0 < n →
    (∀ (k : Fin n) (α ε : ℝ), ε = 1 ∨ ε = -1 →
      (Pol n k α 1 ∈ halfCore n ε ↔
        ∃ u ∈ Icc (0 : ℝ) 2, ∃ a : ℤ, α = 3 + ε * u + 4 * a)) ∧
    (∀ w, w ∈ halfCore n 1 → w ∈ halfCore n (-1) →
      ∃ (k : Fin n), ∃ r ∈ Icc (0 : ℝ) 1,
        w = ((1 - r : ℝ) : ℂ) * Pol n k 1 1 + (r : ℂ) * Pol n (finRotate n k) 3 1) ∧
    ∀ (k : Fin n) (r ε : ℝ), r ∈ Icc (0 : ℝ) 1 → ε = 1 ∨ ε = -1 →
      ((1 - r : ℝ) : ℂ) * Pol n k 1 1 + (r : ℂ) * Pol n (finRotate n k) 3 1 ∈ halfCore n ε

/-- What the construction has to produce. For every `0 < n` there is an extended surface, with
form zero and the whole space as Lagrangian, which realises the triangulation `Kn n`, and a
homeomorphism from it to the plane model. Under this homeomorphism the boundary parametrisations
become `modelParam n k ∘ circ`; on the collar squares and on the axis triangles it is expressed
through the polar coordinates `Pol`. -/
def ChartEx : Prop :=
  ∀ n, 0 < n → ∃ (Y : ExtendedSurface) (R : Rz (Kn n) Y) (h : Y.carrier ≃ₜ modelSurface n),
    Y.form = 0 ∧ Y.lagrangian = ⊤ ∧
    (∀ (k : Fin n) (x : stdPLCircle),
      (h (Y.param (R.idx k) x) : ℂ) = modelParam n k (circ x)) ∧
    (∀ (k : Fin n) (i : Fin 4) (a b c d : ℝ) (y : Y.carrier),
      0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → a + b + c + d = 1 →
      (Y.pl.homeo.symm y : EuclideanSpace ℝ (Fin Y.pl.N)) = a • R.vtx (vB k i) +
        b • R.vtx (vB k (i + 1)) + c • R.vtx (vI k i) + d • R.vtx (vI k (i + 1)) →
      (h y : ℂ) = Pol n k ((i : ℕ) + b + d) (c + d)) ∧
    ∀ (k : Fin n) (a b c : ℝ) (y : Y.carrier),
      0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c = 1 →
      (Y.pl.homeo.symm y : EuclideanSpace ℝ (Fin Y.pl.N)) = a • R.vtx (vI k 1) +
        b • R.vtx (vS k) + c • R.vtx (vI (finRotate n k) 3) →
      (h y : ℂ) = ((a + b / 2 : ℝ) : ℂ) * Pol n k 1 1 +
        ((c + b / 2 : ℝ) : ℂ) * Pol n (finRotate n k) 3 1

end Raw

def ConeFacts : Prop :=
  ∀ (C : Set ℂ) (o : ℂ), Convex ℝ C → IsCompact C → o ∈ interior C →
    (∀ w ∈ C, ∃ r ∈ Icc (0 : ℝ) 1, ∃ b ∈ frontier C,
      w = ((1 - r : ℝ) : ℂ) * o + (r : ℂ) * b) ∧
    ∀ (r r' : ℝ) (b b' : ℂ), 0 < r → 0 < r' → b ∈ frontier C → b' ∈ frontier C →
      ((1 - r : ℝ) : ℂ) * o + (r : ℂ) * b = ((1 - r' : ℝ) : ℂ) * o + (r' : ℂ) * b' →
      r = r' ∧ b = b'

def HexEx : Prop :=
  ∃ S : Geometry.SimplicialComplex ℝ (Fin (2 + 1) →₀ ℝ), S.faces.Finite ∧
    S.space = (Geometry.SimplicialComplex.stdSimplexBoundary 2).space ∧
    ∀ t ∈ S.faces, ∃ (i : Fin 4) (L : (Fin (2 + 1) →₀ ℝ) →ᵃ[ℝ] ℝ), ∀ y : stdPLCircle,
      (y : Fin (2 + 1) →₀ ℝ) ∈ convexHull ℝ (t : Set (Fin (2 + 1) →₀ ℝ)) →
        L y ∈ Icc ((i : ℕ) : ℝ) ((i : ℕ) + 1) ∧
          (4 * ang y / 3 = L y ∨ (ang y = 0 ∧ L y = 4))

def StarDisc : Prop :=
  ∀ (V ι : Type) [Fintype V] (K : Tri V ι) (Y : ExtendedSurface) (R : Rz K Y)
    (v : V) (N : ℕ) [NeZero N] (q : Fin N → V),
    K.Good → 3 ≤ N → Function.Injective q → (∀ k, q k ≠ v) →
    (∀ x y, (K.pos ![v, x, y] ∨ K.pos ![v, y, x]) ↔
      ∃ k, (x = q k ∧ y = q (k + 1)) ∨ (y = q k ∧ x = q (k + 1))) →
    ∃ G : C(Metric.closedBall (0 : ℂ) 1, Y.carrier), Function.Injective G ∧
      (∀ x w, R.IsPt x w → (x ∈ range G ↔
        ∃ k, ∀ u, u ≠ v → u ≠ q k → u ≠ q (k + 1) → w u = 0)) ∧
      ∀ (k : Fin N) (r s : ℝ) (z : Metric.closedBall (0 : ℂ) 1),
        r ∈ Icc (0 : ℝ) 1 → s ∈ Icc (0 : ℝ) 1 →
        (z : ℂ) = ((1 - r : ℝ) : ℂ) * (Circle.exp (2 * π * ((k : ℕ) + s) / N) : ℂ) →
        R.IsPt (G z) fun u =>
          if u = v then r
          else if u = q k then (1 - r) * (1 - s)
          else if u = q (k + 1) then (1 - r) * s
          else 0

def InSq {n : ℕ} {Y : ExtendedSurface} (R : Rz (Kn n) Y) (k : Fin n) (i : Fin 4)
    (a b c d : ℝ) (y : Y.carrier) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ a + b + c + d = 1 ∧
    (Y.pl.homeo.symm y : EuclideanSpace ℝ (Fin Y.pl.N)) =
      a • R.vtx (vB k i) + b • R.vtx (vB k (i + 1)) +
        c • R.vtx (vI k i) + d • R.vtx (vI k (i + 1))

def CollarEx : Prop :=
  ∀ (n : ℕ) (Y : ExtendedSurface) (R : Rz (Kn n) Y), 0 < n →
    ∃ col : Fin n → ℝ → ℝ → Y.carrier,
      (∀ k, ContinuousOn (fun p : ℝ × ℝ => col k p.1 p.2) (univ ×ˢ Icc (0 : ℝ) 1)) ∧
      (∀ k i a b c d y, InSq R k i a b c d y → y = col k ((i : ℕ) + b + d) (c + d)) ∧
      (∀ k α r, col k (α + 4) r = col k α r) ∧
      ∀ k (i : Fin 4) (t r : ℝ), t ∈ Icc (0 : ℝ) 1 → r ∈ Icc (0 : ℝ) 1 →
        ∃ a b c d, InSq R k i a b c d (col k ((i : ℕ) + t) r) ∧ b + d = t ∧ c + d = r

def AffIso : Prop :=
  ∀ (Y : ExtendedSurface) (f g g' : C(stdPLTriangle, Y.carrier))
    (Q Q' : Fin (2 + 1) → stdPLTriangle), Y.IsPositiveChart f →
    (∀ k l, 0 < (Q k : Fin (2 + 1) → ℝ) l) →
    (∀ k l, 0 < (Q' k : Fin (2 + 1) → ℝ) l) →
    0 < Matrix.det (fun k l => (Q k : Fin (2 + 1) → ℝ) l) →
    0 < Matrix.det (fun k l => (Q' k : Fin (2 + 1) → ℝ) l) →
    (∀ p p' : stdPLTriangle, (p' : Fin (2 + 1) → ℝ) =
      ∑ k, (p : Fin (2 + 1) → ℝ) k • (Q k : Fin (2 + 1) → ℝ) → g p = f p') →
    (∀ p p' : stdPLTriangle, (p' : Fin (2 + 1) → ℝ) =
      ∑ k, (p : Fin (2 + 1) → ℝ) k • (Q' k : Fin (2 + 1) → ℝ) → g' p = f p') →
    IsoIn (intr Y) g g'

end StandardSurfaceConstruction

end
