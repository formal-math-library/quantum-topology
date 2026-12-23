import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal.Looping

universe u u₁ v₁

open CategoryTheory Limits Opposite Simplicial SimplexCategory

namespace CategoryTheory.NFoldSimplicialObject

variable {n : ℕ}

/-- A monoidal complete n-fold Segal space, recorded on its delooping: `Y = X^(1)` is a 1-hybrid
(n+1)-fold Segal space, connected at `y ∈ Y_{0,…,0}`. Being 1-hybrid, `Y_{0,•,…,•}` is constant and
discrete, so connectedness makes it the point `*`; `Y` endows the complete n-fold Segal space
`X = Ω_* Y = looping Y y` with a monoidal structure, and `Y` is a delooping of `X`.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Definition 3.14.
Catalogue: qt-def-monoidal-category. -/
def IsMonoidalCompleteDelooping (Y : NFoldSimplicialObject (n + 1) DeltaGenerated.{u})
    (y : Y.obj fun _ => op ⦋0⦌) : Prop :=
  IsHybrid 1 Y ∧ IsConnectedSegalSpace Y y

/-- A monoidal n-fold Segal space without completeness, recorded on its delooping: `Y = X^(1)` is
an (n+1)-fold Segal space connected at `y ∈ Y_{0,…,0}` (no hybridness, so `Y_{0,…,0}` is only
weakly contractible); `Y` endows the n-fold Segal space `X = Ω_y Y = looping Y y` with a monoidal
structure.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Remark 3.15.
Catalogue: qt-def-monoidal-n-fold-segal-space-without-completeness. -/
def IsMonoidalDelooping (Y : NFoldSimplicialObject (n + 1) DeltaGenerated.{u})
    (y : Y.obj fun _ => op ⦋0⦌) : Prop :=
  IsConnectedSegalSpace Y y

/-- A monoidal m-hybrid n-fold Segal space, recorded on its delooping: `Y = X^(1)` is an
(m+1)-hybrid (n+1)-fold Segal space connected at `y ∈ Y_{0,…,0}`; `Y` endows the m-hybrid n-fold
Segal space `X = Ω_y Y = looping Y y` with a monoidal structure, and `Y` is a delooping of `X`.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Definition 3.17.
Catalogue: qt-def-monoidal-m-hybrid-n-fold-segal-space. -/
def IsMonoidalHybridDelooping (m : ℕ) (Y : NFoldSimplicialObject (n + 1) DeltaGenerated.{u})
    (y : Y.obj fun _ => op ⦋0⦌) : Prop :=
  IsHybrid (m + 1) Y ∧ IsConnectedSegalSpace Y y

/-- A k-monoidal m-hybrid n-fold Segal space: an (m+k)-hybrid (n+k)-fold Segal space `Y = X^(k)`
which is (k-1)-connected, i.e. `Y_{1,…,1,0,•,…,•}` (`k - 1` ones) is weakly equivalent to the
point. For `k = 0` there is no connectedness condition.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Definition 3.22.
Catalogue: qt-def-k-monoidal-m-hybrid-n-fold-segal-space. -/
def IsKMonoidalHybridDelooping (k m : ℕ) (Y : NFoldSimplicialObject (n + k) DeltaGenerated.{u}) :
    Prop :=
  match k, Y with
  | 0, Y => IsHybrid m Y
  | k + 1, Y => IsHybrid (m + (k + 1)) Y ∧ IsJConnectedSegalSpace (m := n + k) ⟨k, by omega⟩ Y

/-- A k-monoidal structure on an n-fold Segal space `X`, as a tower of deloopings: for each
`i < k` a pointed (n+i+1)-fold simplicial space `(X^(i+1), *)` which is a monoidal i-hybrid
(n+i)-fold Segal space, with weak equivalences `X ≃ Ω_* X^(1)` and `X^(i+1) ≃ Ω_* X^(i+2)` for
`i + 1 < k`, isomorphisms in `Ho`. For `k = 0` it is no data.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Definition 3.25.
Catalogue: qt-def-k-monoidal-structure-and-i-fold-delooping. -/
structure KMonoidalStructure (k : ℕ) (X : NFoldSimplicialObject n DeltaGenerated.{u}) where
  /-- The delooping `X^(i+1)`, an (n+i+1)-fold simplicial space (the source calls it an i-fold
  delooping of `X`). -/
  delooping : (i : Fin k) → NFoldSimplicialObject (n + i.val + 1) DeltaGenerated.{u}
  /-- The object `* ∈ X^(i+1)_{0,…,0}`. -/
  basepoint : (i : Fin k) → (delooping i).obj fun _ => op ⦋0⦌
  /-- `X^(i+1)` is a monoidal i-hybrid (n+i)-fold Segal space. -/
  isMonoidal : ∀ i, IsMonoidalHybridDelooping i.val (delooping i) (basepoint i)
  /-- `X ≃ Ω_* X^(1)` in `Ho`. -/
  loopingIso : ∀ h : 0 < k, (levelwiseWeakEquivalences n).Q.obj X ≅
    (levelwiseWeakEquivalences n).Q.obj (looping (delooping ⟨0, h⟩) (basepoint ⟨0, h⟩))
  /-- `X^(i+1) ≃ Ω_* X^(i+2)` in `Ho`. -/
  loopingIsoSucc : ∀ (i : ℕ) (h : i + 1 < k),
    (levelwiseWeakEquivalences (n + i + 1)).Q.obj (delooping ⟨i, by omega⟩) ≅
      (levelwiseWeakEquivalences (n + i + 1)).Q.obj
        (looping (delooping ⟨i + 1, h⟩) (basepoint ⟨i + 1, h⟩))

end CategoryTheory.NFoldSimplicialObject

namespace CategoryTheory.SimplicialObject

variable {C : Type u₁} [Category.{v₁} C] [HasFiniteProducts C]

/-- A weak monoid in `C` with weak equivalences `W`: a simplicial object `X` whose Segal maps
`X_n → X₁ⁿ`, with components `X(ρ_i)` along the spine edges `ρ_i : [1] → [n]`, are weak
equivalences for every `n ≥ 0` (for `n = 0`, `X₀ → *`).
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Remark 3.18.
Catalogue: qt-def-segal-monoid. -/
def IsWeakMonoid (W : MorphismProperty C) (X : SimplicialObject C) : Prop :=
  ∀ n : ℕ, W (Pi.lift fun i : Fin n => X.map (mkOfSucc i).op)

end CategoryTheory.SimplicialObject
