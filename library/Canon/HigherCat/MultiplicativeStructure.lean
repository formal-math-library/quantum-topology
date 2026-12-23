import Canon.HigherCat.HoMonoidal
import Canon.HigherCat.LocalSystem
import Canon.HigherCat.SymmMonoidalStructure

/-!
# Multiplicative local systems

A local system `A` on a symmetric monoidal (∞,n)-category `C` is multiplicative when it carries
a map from the sum of its two pullbacks along the projections of `C × C` to its pullback along
the product, subject to the laws of a commutative monoid. In Segal's form the category `C × C`
is the value at `⟨2⟩` of the structure of `C`, and the laws are equations between pullbacks to
the values at `⟨1⟩`, `⟨2⟩` and `⟨3⟩`.

## Main definitions

* `HigherCat.MultiplicativeStructure S A`: a multiplicative structure on `A`.
-/

universe u

open CategoryTheory Opposite

namespace HigherCat

theorem SegalGamma.ofFun_comp {m k l : ℕ} (f : Fin m → Fin (k + 1)) (g : Fin k → Fin (l + 1)) :
    SegalGamma.ofFun f ≫ SegalGamma.ofFun g =
      SegalGamma.ofFun fun β => (Fin.cons 0 g : Fin (k + 1) → Fin (l + 1)) (f β) := by
  apply InducedCategory.hom_ext
  apply Pointed.Hom.ext
  funext j
  refine Fin.cases rfl (fun β => ?_) j
  rfl

theorem SegalGamma.ofFun_id (m : ℕ) :
    SegalGamma.ofFun (m := m) Fin.succ = @CategoryStruct.id SegalGamma _ m := by
  apply InducedCategory.hom_ext
  apply Pointed.Hom.ext
  funext j
  refine Fin.cases rfl (fun β => ?_) j
  rfl

variable {n : ℕ} {C : NUpleSimplicialSpace.{u} n}

/-- The map from the value at `⟨m⟩` of a symmetric monoidal structure to `C` induced by the map
`⟨m⟩ ⟶ ⟨1⟩` that sends the elements of `f` to `1`: the product of the chosen factors. -/
def SymmMonoidalStructure.toUnderlying (S : SymmMonoidalStructure C) {m : ℕ}
    (f : Fin m → Fin 2) : S.gamma.obj m ⟶ C :=
  S.gamma.map (SegalGamma.ofFun f) ≫ S.underlyingIso.hom

theorem SymmMonoidalStructure.map_toUnderlying (S : SymmMonoidalStructure C) {m k : ℕ}
    (f : Fin m → Fin (k + 1)) (g : Fin k → Fin 2) :
    S.gamma.map (SegalGamma.ofFun f) ≫ S.toUnderlying g =
      S.toUnderlying fun β => (Fin.cons 0 g : Fin (k + 1) → Fin 2) (f β) := by
  rw [toUnderlying, ← S.gamma.map_comp_assoc, SegalGamma.ofFun_comp]
  rfl

/-- The pullback of a map between two pullbacks to the value at `⟨k⟩` along the map to it from
the value at `⟨m⟩` induced by `f`. -/
noncomputable def SymmMonoidalStructure.pullAlong (S : SymmMonoidalStructure C)
    {A : LocalSystem C} {m k : ℕ} (f : Fin m → Fin (k + 1)) {p q : Fin k → Fin 2}
    {p' q' : Fin m → Fin 2}
    (φ : (LocalSystem.pullback (S.toUnderlying p)).obj A ⟶
      (LocalSystem.pullback (S.toUnderlying q)).obj A)
    (hp : (fun β => (Fin.cons 0 p : Fin (k + 1) → Fin 2) (f β)) = p' := by decide)
    (hq : (fun β => (Fin.cons 0 q : Fin (k + 1) → Fin 2) (f β)) = q' := by decide) :
    (LocalSystem.pullback (S.toUnderlying p')).obj A ⟶
      (LocalSystem.pullback (S.toUnderlying q')).obj A :=
  (localSystemFunctor n).pullHom (S.gamma.map (SegalGamma.ofFun f)) φ
    ((localSystemFunctor n).pullObj_congr (by rw [S.map_toUnderlying, hp]) A)
    ((localSystemFunctor n).pullObj_congr (by rw [S.map_toUnderlying, hq]) A)

/-- A multiplicative structure on a local system `A` of abelian groups on a symmetric monoidal
(∞,n)-category `C`: a map `p₀* A ⊕ p₁* A ⟶ T* A` of local systems on the value at `⟨2⟩`, given
by its two components, where `p₀` and `p₁` keep the first and the second factor and `T` is the
product. Exchanging the factors exchanges the two components. On three factors the two ways of
multiplying agree on the summand of the first, and so by commutativity on each. With the unit as
second factor the first component is the identity.

See more: lurie-classification-tft-cobordism-hypothesis p.83
See more: lurie-classification-tft-cobordism-hypothesis p.83
Convention: C × C and C × C × C are read on the equivalent values at ⟨2⟩ and ⟨3⟩; a map out of a sum is given by its components; the commutativity and associativity conditions are those of an algebra over C's structure, with the unit law that makes K(A, m) symmetric monoidal. -/
structure MultiplicativeStructure (S : SymmMonoidalStructure C) (A : LocalSystem C) where
  /-- The multiplication on the summand of the first factor. -/
  mulFirst : (LocalSystem.pullback (S.toUnderlying ![1, 0])).obj A ⟶
    (LocalSystem.pullback (S.toUnderlying ![1, 1])).obj A
  /-- The multiplication on the summand of the second factor. -/
  mulSecond : (LocalSystem.pullback (S.toUnderlying ![0, 1])).obj A ⟶
    (LocalSystem.pullback (S.toUnderlying ![1, 1])).obj A
  /-- Commutativity: exchanging the factors exchanges the two components. -/
  comm : S.pullAlong ![2, 1] mulFirst = mulSecond
  /-- Associativity on the summand of the first of three factors. -/
  assoc_first :
    S.pullAlong (p' := ![1, 0, 0]) (q' := ![1, 1, 0]) ![1, 2, 0] mulFirst ≫
        S.pullAlong (q' := ![1, 1, 1]) ![1, 1, 2] mulFirst =
      S.pullAlong ![1, 2, 2] mulFirst
  /-- With the unit as second factor the first component is the identity. -/
  unit : S.pullAlong (p' := ![1]) (q' := ![1]) ![1] mulFirst = 𝟙 _

end HigherCat
