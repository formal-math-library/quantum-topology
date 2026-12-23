import Canon.Algebra.Homology.DerivedCategory.SemiSimplicialTot

universe v u

open CategoryTheory Limits Simplicial

namespace SimplicialFiberedSystem

variable {B : Type u} [Category.{v} B] [Preadditive B] [HasFiniteBiproducts B]
  {S : SimplicialFiberedSystem B} [S.IsCoherent]

open scoped Classical in
/-- The part of BBD's `b_∞(α)` (3.2.13.1) on one summand `p(e_j)_# L^{j, q - j}` of `e_#L`, for
`α : Δ_n → Δ_m`, read through `p(α)^* p(e_n)^* ≅ p(e_m)^*`: the sum over chains
`Δ_j = Δ_{c_k} → ⋯ → Δ_{c_0} = Δ_m` of `β_k, …, β_1` whose vertex list
`(0, β_1(0), …, β_1 ⋯ β_k(0))` is `α` (so `k = n`), of the counit
`p(e_m)^* p(e_j)_# ≅ p(β_1 ⋯ β_k)^* p(e_j)^* p(e_j)_# → p(β_1 ⋯ β_k)^*` followed by
`d(β_k), …, d(β_1)`. By recursion on `n`: the empty chain (`n = 0`) is the counit, present
when `j = m` and `α(0) = 0`, and a chain with last map `β_1 : Δ_c → Δ_m` extends a chain with
vertex list `γ : Δ_{n-1} → Δ_c`, `β_1 ∘ γ = (α(1), …, α(n))`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 3.2.13.
Catalogue: rt-con-explicit-chain-level-counit-b-∞-e-e-l-l. -/
noncomputable def bInftyTerm (L : CochainComplex S.Tot ℤ) (j : ℕ) (q : ℤ) :
    ∀ {n m : ℕ} (_ : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ),
      (S.pullBase m).obj ((S.pushBase j).obj ((L.X q).obj j)) ⟶ (L.X (q + n)).obj m
  | 0, m, α =>
    if h : j = m ∧ SemiSimplexCategory.homEquiv α 0 = 0 then by
      obtain ⟨rfl, -⟩ := h
      exact (S.adj j).counit.app _ ≫ eqToHom (by rw [Nat.cast_zero, add_zero]; rfl)
    else 0
  | n + 1, m, α =>
    letI := fun c : ℕ ↦ Fintype.ofFinite (⦋c⦌ₛ ⟶ ⦋m⦌ₛ)
    letI := fun c : ℕ ↦ Fintype.ofFinite (⦋n⦌ₛ ⟶ ⦋c⦌ₛ)
    if SemiSimplexCategory.homEquiv α 0 = 0 then
      ∑ c : Fin (m + 1), ∑ β : ⦋(c : ℕ)⦌ₛ ⟶ ⦋m⦌ₛ, ∑ γ : ⦋n⦌ₛ ⟶ ⦋(c : ℕ)⦌ₛ,
        if ∀ i : Fin (n + 1), SemiSimplexCategory.homEquiv β (SemiSimplexCategory.homEquiv γ i) =
            SemiSimplexCategory.homEquiv α i.succ then
          (S.pullBaseComp β).inv.app _ ≫ (S.pull β).map (bInftyTerm L j q γ) ≫
            (show S.TotHom _ _ from L.d (q + n) (q + (n + 1 : ℕ))) _ _ β
        else 0
    else 0

/-- BBD's explicit system `b_∞` (3.2.13.1) in degree `p`, as a morphism
`(e^*e_#L)^p ⟶ L^p` of `tot(A₊)`: at `α : Δ_n → Δ_m`, the sum over the summands
`p(e_j)_# L^{j, p - n - j}` of `(e_#L)^{p-n}` of `bInftyTerm`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 3.2.13.
Catalogue: rt-con-explicit-chain-level-counit-b-∞-e-e-l-l. -/
noncomputable def bInftyF (L : S.totPlus.FullSubcategory)
    (hL : ∀ p, eSharpD L p ≫ eSharpD L (p + 1) = 0) (p : ℤ) :
    (S.eStar (eSharp L hL)).X p ⟶ L.obj.X p :=
  show S.TotHom _ _ from fun n m α ↦
    (S.pullBaseComp α).hom.app _ ≫
      ∑ j : Fin ((p - n - totPlusBound L).toNat + 1),
        (S.pullBase m).map (biproduct.π (fun i : Fin ((p - n - totPlusBound L).toNat + 1) ↦
          (S.pushBase i).obj ((L.obj.X (p - n)).obj i)) j) ≫
          bInftyTerm L.obj j (p - n) α ≫ eqToHom (by rw [sub_add_cancel])

/-- Its specification is `ChainLevelCounit`: 3.2.14 asserts that `b_∞` satisfies
the triangle identity.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 3.2.13–3.2.14.
Catalogue: rt-con-explicit-chain-level-counit-b-∞-e-e-l-l. -/
noncomputable def bInfty (L : S.totPlus.FullSubcategory)
    (hL : ∀ p, eSharpD L p ≫ eSharpD L (p + 1) = 0)
    (hcomm : ∀ p, bInftyF L hL p ≫ L.obj.d p (p + 1) =
      (S.eStar (eSharp L hL)).d p (p + 1) ≫ bInftyF L hL (p + 1)) :
    S.eStar (eSharp L hL) ⟶ L.obj where
  f := bInftyF L hL
  comm' i j h := by
    subst h
    exact hcomm i

/-- A chain-level counit of the adjunction `e^* ⊣ e_#` at `L ∈ C(tot A₊)⁺` (BBD 3.2.12–3.2.14).
It is a morphism of complexes `b : e^*e_#L ⟶ L` of `C(tot A₊)` that represents `𝟙_{e_#L}`
under the adjunction of 3.2.12: in every degree `p` the composite of
`a_{e_#L} : (e_#L)^p → (e_#e^*e_#L)^p` and `e_#(b)` is the identity of `(e_#L)^p`. This makes
`b` a counit; since the adjunction of 3.2.12 is one of homotopy categories, such counits are
unique only up to homotopy. BBD's explicit `b_∞` (`bInfty`) is one of them (3.2.14). The unit
`a` is computed at a strict lower bound `M` of `e_#L`, given with its instance.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 3.2.13–3.2.14.
Catalogue: rt-con-explicit-chain-level-counit-b-∞-e-e-l-l. -/
structure ChainLevelCounit (L : S.totPlus.FullSubcategory)
    (hL : ∀ p, eSharpD L p ≫ eSharpD L (p + 1) = 0) (M : ℤ) [(eSharp L hL).IsStrictlyGE M] where
  /-- The morphism of complexes `b : e^*e_#L ⟶ L` of `C(tot A₊)`. -/
  hom : S.eStar (eSharp L hL) ⟶ L.obj
  /-- The triangle identity in degree `p`: `e_#(b) ∘ a_{e_#L} = 𝟙_{(e_#L)^p}`. -/
  unitApp_comp_eSharpMap (p : ℤ) :
    unitApp S (eSharp L hL) M p ≫
      eSharpMap (ObjectProperty.homMk hom : S.eStarPlus (eSharp L hL) M ⟶ L) p = 𝟙 _

namespace ChainLevelCounit

variable {L : S.totPlus.FullSubcategory} {hL : ∀ p, eSharpD L p ≫ eSharpD L (p + 1) = 0}
  {M : ℤ} [(eSharp L hL).IsStrictlyGE M]

/-- The counit `b` as a morphism `e^*e_#L ⟶ L` of `C(tot A₊)⁺`. Here `e^*e_#L` lies in
`C(tot A₊)⁺` with the strict lower bound `M` of `e_#L`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 3.2.13–3.2.14.
Catalogue: rt-con-explicit-chain-level-counit-b-∞-e-e-l-l. -/
noncomputable def homPlus (c : ChainLevelCounit L hL M) : S.eStarPlus (eSharp L hL) M ⟶ L :=
  ObjectProperty.homMk c.hom

/-- The underlying chain map of `homPlus` is `hom`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 3.2.13–3.2.14.
Catalogue: rt-con-explicit-chain-level-counit-b-∞-e-e-l-l. -/
@[simp]
lemma homPlus_hom (c : ChainLevelCounit L hL M) : c.homPlus.hom = c.hom :=
  rfl

end ChainLevelCounit

end SimplicialFiberedSystem
