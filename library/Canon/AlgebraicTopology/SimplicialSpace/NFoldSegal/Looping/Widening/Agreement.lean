import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal.Looping

universe u

open CategoryTheory Opposite Simplicial SimplexCategory

namespace CategoryTheory.NFoldSimplicialObject

/-- A pointed n-fold simplicial space: an n-fold simplicial space `X` with an object
`x ∈ X_{0,…,0}`.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Definition 2.21.
Catalogue: qt-def-iterated-looping. -/
abbrev Pointed (n : ℕ) : Type (u + 1) :=
  Σ X : NFoldSimplicialObject n DeltaGenerated.{u}, X.obj fun _ => op ⦋0⦌

/-- A pointed n-fold simplicial space carried along an equality `n = n'` of dimensions.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Definition 2.21.
Catalogue: qt-def-iterated-looping. -/
def Pointed.castDim {n n' : ℕ} (e : n = n') (P : Pointed.{u} n) : Pointed.{u} n' :=
  e ▸ P

/-- The iterated identity point `1^k_x ∈ (Ω^k_x X)_{0,…,0}`: `1^0_x = x`, and `1^{k+1}_x` is
`1^k` of the identity loop `1_x` in `Ω_x X` (the iteration of `idLoop`).
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Definition 2.21.
Catalogue: qt-def-iterated-looping. -/
def iteratedIdentityLoop {m : ℕ} (k : ℕ) (X : NFoldSimplicialObject (m + k) DeltaGenerated.{u})
    (x : X.obj fun _ => op ⦋0⦌) : (iteratedLooping k X x).obj fun _ => op ⦋0⦌ :=
  match k, X, x with
  | 0, _, x => x
  | k + 1, X, x => iteratedIdentityLoop k (homObject X x x) (idLoop X x)

/-- The iterated identity point at `k = 0` is the point itself: `1^0_x = x`.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Definition 2.21.
Catalogue: qt-def-iterated-looping. -/
theorem iteratedIdentityLoop_zero {m : ℕ} (X : NFoldSimplicialObject m DeltaGenerated.{u})
    (x : X.obj fun _ => op ⦋0⦌) : iteratedIdentityLoop 0 X x = x :=
  rfl

/-- The iterated identity point at `k = 1` is the identity loop: `1^1_x = 1_x`.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Definition 2.21.
Catalogue: qt-def-iterated-looping. -/
theorem iteratedIdentityLoop_one {m : ℕ} (X : NFoldSimplicialObject (m + 1) DeltaGenerated.{u})
    (x : X.obj fun _ => op ⦋0⦌) : iteratedIdentityLoop 1 X x = idLoop X x :=
  rfl

/-- Looping at the point commutes with carrying a pointed space along an equality of
dimensions.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Definition 2.21.
Catalogue: qt-def-iterated-looping. -/
theorem castDim_looping {p q : ℕ} (e : p = q) (e' : p + 1 = q + 1) (P : Pointed.{u} (p + 1)) :
    Pointed.castDim e (⟨homObject P.1 P.2 P.2, idLoop P.1 P.2⟩ : Pointed.{u} p) =
      ⟨homObject (Pointed.castDim e' P).1 (Pointed.castDim e' P).2 (Pointed.castDim e' P).2,
        idLoop (Pointed.castDim e' P).1 (Pointed.castDim e' P).2⟩ := by
  subst e
  rfl

/-- The printed recursion of iterated looping: `Ω^{k+1}_x X = Ω_{1^k_x}(Ω^k_x X)`, where on the
right `X` and `x` are carried along the equality of dimensions `m + (k + 1) = (m + 1) + k` and
`1^k_x` is the iterated identity point.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Definition 2.21.
Catalogue: qt-def-iterated-looping. -/
theorem iteratedLooping_succ_eq_looping {m : ℕ} (k : ℕ)
    (X : NFoldSimplicialObject (m + (k + 1)) DeltaGenerated.{u}) (x : X.obj fun _ => op ⦋0⦌)
    (e : m + (k + 1) = m + 1 + k) :
    iteratedLooping (k + 1) X x =
      looping (iteratedLooping k (Pointed.castDim e ⟨X, x⟩).1 (Pointed.castDim e ⟨X, x⟩).2)
        (iteratedIdentityLoop k (Pointed.castDim e ⟨X, x⟩).1 (Pointed.castDim e ⟨X, x⟩).2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h := ih (homObject X x x) (idLoop X x) (by omega)
    have hc := castDim_looping (P := (⟨X, x⟩ : Pointed.{u} (m + (k + 1) + 1)))
      (by omega : m + (k + 1) = m + 1 + k) e
    rw [hc] at h
    exact h

/-- The printed recursion as an isomorphism: `Ω^{k+1}_x X ≅ Ω_{1^k_x}(Ω^k_x X)`, up to the
equality of dimensions `m + (k + 1) = (m + 1) + k`.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Definition 2.21.
Catalogue: qt-def-iterated-looping. -/
def iteratedLoopingSuccIso {m : ℕ} (k : ℕ)
    (X : NFoldSimplicialObject (m + (k + 1)) DeltaGenerated.{u}) (x : X.obj fun _ => op ⦋0⦌)
    (e : m + (k + 1) = m + 1 + k) :
    iteratedLooping (k + 1) X x ≅
      looping (iteratedLooping k (Pointed.castDim e ⟨X, x⟩).1 (Pointed.castDim e ⟨X, x⟩).2)
        (iteratedIdentityLoop k (Pointed.castDim e ⟨X, x⟩).1 (Pointed.castDim e ⟨X, x⟩).2) :=
  eqToIso (iteratedLooping_succ_eq_looping k X x e)

end CategoryTheory.NFoldSimplicialObject
