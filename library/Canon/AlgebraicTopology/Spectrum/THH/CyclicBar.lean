import Canon.AlgebraicTopology.Spectrum.Cyclotomic.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.RingTheory.Flat.Basic

universe u v w

open CategoryTheory MonoidalCategory Opposite Simplicial

noncomputable section

namespace Monoid

variable (M : Type u) [Monoid M]

/-- The simplices `(m₀; m₁, …, mₙ)` of `B^cyc_n M`, a chain of `SingleObj Mᵐᵒᵖ` and `m₀`.
Only the underlying set of level `n`, with no topology: `cyclicBar` re-spells it as
`BarSimplex M n × Mᵐᵒᵖ` to obtain the topology.
See more: Nikolaus–Scholze, On topological cyclic homology, p. 116, prose.
Catalogue: ht-def-cyclic-bar-construction. -/
def CyclicBarSimplex (n : ℕ) : Type u := ComposableArrows (SingleObj Mᵐᵒᵖ) n × Mᵐᵒᵖ

variable {M} in
/-- `θ^*(F, m₀) = (F ∘ θ, m_{(θ(k), n]} · m₀ · m_{(0, θ(0)]})` for `θ : [k] → [n]`.
The page prints no operator formula; `θ^*` closes the restricted chain through
`θ(k) → n → 0 → θ(0)`.
See more: Nikolaus–Scholze, On topological cyclic homology, p. 116, prose.
Catalogue: ht-def-cyclic-bar-construction. -/
def CyclicBarSimplex.map {k n : ℕ} (θ : Fin (k + 1) →o Fin (n + 1)) (x : CyclicBarSimplex M n) :
    CyclicBarSimplex M k :=
  (ComposableArrows.whiskerLeft (C := SingleObj Mᵐᵒᵖ) x.1 θ.monotone.functor,
    x.1.map (homOfLE (Fin.le_last (θ (Fin.last k)))) ≫
      (x.2 : x.1.obj (Fin.last n) ⟶ x.1.obj 0) ≫ x.1.map (homOfLE (Fin.zero_le (θ 0))))

/-- The cyclic operator `t_n(m₀; m₁, …, mₙ) = (mₙ; m₀, m₁, …, mₙ₋₁)` (`t₀ = id`).
See more: Nikolaus–Scholze, On topological cyclic homology, p. 116, prose.
Catalogue: ht-def-cyclic-bar-construction. -/
def cyclicOperator {n : ℕ} (x : CyclicBarSimplex M n) : CyclicBarSimplex M n :=
  match n, x with
  | 0, x => x
  | n + 1, x => ((ComposableArrows.δlast (C := SingleObj Mᵐᵒᵖ) x.1).precomp
      (X := SingleObj.star _) x.2, ComposableArrows.map' x.1 n (n + 1))

variable [TopologicalSpace M] [ContinuousMul M]

/-- The composites `m_{i+1} ⋯ m_j ∈ M`, `i ≤ j`, of a chain of `SingleObj Mᵐᵒᵖ`.
See more: Nikolaus–Scholze, On topological cyclic homology, p. 118, prose
(proof of Proposition IV.3.2).
Catalogue: ht-def-classifying-space-of-a-topological-monoid-bar-construction. -/
def chainComposites {n : ℕ} (F : ComposableArrows (SingleObj Mᵐᵒᵖ) n)
    (p : {p : Fin (n + 1) × Fin (n + 1) // p.1 ≤ p.2}) : Mᵐᵒᵖ :=
  F.map (homOfLE p.2)

/-- `B_n M = Nₙ(SingleObj Mᵐᵒᵖ)`, topologised by all composites (≅ `Mⁿ`).
See more: Nikolaus–Scholze, On topological cyclic homology, p. 118, prose
(proof of Proposition IV.3.2).
Catalogue: ht-def-classifying-space-of-a-topological-monoid-bar-construction. -/
def BarSimplex (n : ℕ) : Type u := ComposableArrows (SingleObj Mᵐᵒᵖ) n

/-- The topology of `B_n M` induced by `chainComposites`.
See more: Nikolaus–Scholze, On topological cyclic homology, p. 118, prose
(proof of Proposition IV.3.2).
Catalogue: ht-def-classifying-space-of-a-topological-monoid-bar-construction. -/
instance (n : ℕ) : TopologicalSpace (BarSimplex M n) :=
  .induced (fun F : BarSimplex M n => chainComposites M F) inferInstance

/-- The bar construction `B_• M`: `Mⁿ` in degree `n`, `dᵢ` multiplying `mᵢ mᵢ₊₁`, `d₀`, `dₙ`
dropping `m₁`, `mₙ`, `sᵢ` inserting `1`. The source's E₁-monoids in `S` are modelled here by
strict topological monoids. Not claimed: that every E₁-monoid in `S` has such a model.
See more: Nikolaus–Scholze, On topological cyclic homology, p. 118, prose
(proof of Proposition IV.3.2).
Catalogue: ht-def-classifying-space-of-a-topological-monoid-bar-construction. -/
def bar : SimplicialObject TopCat.{u} where
  obj n := TopCat.of (BarSimplex M n.unop.len)
  map f := TopCat.ofHom
    ⟨fun F =>
        ComposableArrows.whiskerLeft (C := SingleObj Mᵐᵒᵖ) F f.unop.toOrderHom.monotone.functor,
      continuous_induced_rng.2 (continuous_pi fun p => (continuous_apply
        (⟨(f.unop.toOrderHom p.1.1, f.unop.toOrderHom p.1.2), f.unop.toOrderHom.monotone p.2⟩ :
          {p : Fin _ × Fin _ // p.1 ≤ p.2})).comp
        (continuous_induced_dom (f := fun F : BarSimplex M _ => chainComposites M F)))⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The classifying space `BM = |B_• M|` of a topological monoid. This is the thin (coend)
realisation: it models the source's `BM` only for well-pointed `M` (`1 → M` a closed
cofibration), e.g. for every discrete `M`; no such hypothesis is imposed here.
See more: Nikolaus–Scholze, On topological cyclic homology, p. 118, prose
(proof of Proposition IV.3.2).
Catalogue: ht-def-classifying-space-of-a-topological-monoid-bar-construction. -/
def classifyingSpace : TopCat.{u} := SimplicialObject.geometricRealization.obj (bar M)

/-- The cyclic bar construction `B^cyc_• M` of a topological monoid, `B^cyc_n M = B_n M × M`.
See more: Nikolaus–Scholze, On topological cyclic homology, p. 116, prose.
Catalogue: ht-def-cyclic-bar-construction. -/
def cyclicBar : SimplicialObject TopCat.{u} where
  obj n := TopCat.of (BarSimplex M n.unop.len × Mᵐᵒᵖ)
  map {n _} f := TopCat.ofHom ⟨CyclicBarSimplex.map (M := M) f.unop.toOrderHom,
    have hc (q : {p : Fin (n.unop.len + 1) × Fin (n.unop.len + 1) // p.1 ≤ p.2}) :
        Continuous fun x : BarSimplex M n.unop.len × Mᵐᵒᵖ => chainComposites M x.1 q :=
      (continuous_apply q).comp ((continuous_induced_dom
        (f := fun F : BarSimplex M n.unop.len => chainComposites M F)).comp continuous_fst)
    (((bar M).map f).hom.continuous.comp continuous_fst).prodMk
      (((hc ⟨(0, f.unop.toOrderHom 0), Fin.zero_le _⟩).mul continuous_snd).mul
        (hc ⟨(f.unop.toOrderHom (Fin.last _), Fin.last _), Fin.le_last _⟩))⟩
  map_id n := TopCat.ext fun x => Prod.ext rfl (by
    have key (F : ComposableArrows (SingleObj Mᵐᵒᵖ) n.unop.len) (m₀ : Mᵐᵒᵖ) :
        (CyclicBarSimplex.map (M := M) (𝟙 n).unop.toOrderHom (F, m₀)).2 = m₀ := by
      simp only [CyclicBarSimplex.map]
      erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
        Category.comp_id]
    exact key x.1 x.2)
  map_comp {a _ _} f g := TopCat.ext fun x => Prod.ext rfl (by
    have key (F : ComposableArrows (SingleObj Mᵐᵒᵖ) a.unop.len) (m₀ : Mᵐᵒᵖ) :
        (CyclicBarSimplex.map (M := M) (f ≫ g).unop.toOrderHom (F, m₀)).2 =
          (CyclicBarSimplex.map (M := M) g.unop.toOrderHom
            (CyclicBarSimplex.map (M := M) f.unop.toOrderHom (F, m₀))).2 := by
      simp only [CyclicBarSimplex.map, ComposableArrows.whiskerLeft, Functor.comp_map,
        Category.assoc]
      erw [← CategoryTheory.Functor.map_comp_assoc, ← CategoryTheory.Functor.map_comp]
      rfl
    exact key x.1 x.2)

/-- The cyclic bar construction `B^cyc M = |B^cyc_• M|`, the space-level `THH`. This is the thin
(coend) realisation: it models the source's `B^cyc M` only for well-pointed `M` (`1 → M` a closed
cofibration), e.g. for every discrete `M`; no such hypothesis is imposed here. `M` is a strict
topological monoid; the source's `ΩY` enters only through a strict model, none supplied here.
Not claimed: the `T`-action.
See more: Nikolaus–Scholze, On topological cyclic homology, p. 116, prose.
Catalogue: ht-def-cyclic-bar-construction. -/
def cyclicBarSpace : TopCat.{u} := SimplicialObject.geometricRealization.obj (cyclicBar M)

end Monoid

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- The spherical group ring `S[ΩY] = Σ^∞_+ ΩY` of a path-connected based space `(Y, y₀)`.
See more: Nikolaus–Scholze, On topological cyclic homology, p. 116, prose.
Catalogue: ht-def-spherical-group-ring. -/
abbrev SphericalGroupRing (A : IndexingSet U) {Y : Type v} [TopologicalSpace Y]
    [PathConnectedSpace Y] (y₀ : Y) : Type _ :=
  SuspensionSpectrum.{u, v, w} A (Sum.inr () : Path y₀ y₀ ⊕ Unit)

end CoordinateFree

namespace SimplexCategory

/-- `sd_p` on maps, `(q, r) ↦ (q, θ r)` on `p` ordered copies of `[k]`.
See more: Nikolaus–Scholze, On topological cyclic homology, p. 75, prose.
Catalogue: ht-con-edgewise-subdivision. -/
def edgewiseSubdivisionHom (p : ℕ) [NeZero p] {k l : ℕ} (θ : Fin (k + 1) →o Fin (l + 1)) :
    Fin ((k + 1) * p - 1 + 1) →o Fin ((l + 1) * p - 1 + 1) where
  toFun i := ⟨(θ (Fin.ofNat (k + 1) i) : ℕ) + (i : ℕ) / (k + 1) * (l + 1), by
    have hk : 0 < (k + 1) * p := Nat.mul_pos k.succ_pos (NeZero.pos p)
    have hi : (i : ℕ) < (k + 1) * p := by have := i.2; omega
    have hq := Nat.mul_le_mul_right (l + 1) (Nat.div_lt_of_lt_mul hi)
    have hθ := (θ (Fin.ofNat (k + 1) i)).2
    have : (θ (Fin.ofNat (k + 1) i) : ℕ) + (i : ℕ) / (k + 1) * (l + 1) < (l + 1) * p := by
      nlinarith
    omega⟩
  monotone' i j hij := by
    have h3 : (i : ℕ) ≤ j := hij
    have hq : (i : ℕ) / (k + 1) ≤ (j : ℕ) / (k + 1) := Nat.div_le_div_right h3
    have hθ := (θ (Fin.ofNat (k + 1) i)).2
    change (θ (Fin.ofNat (k + 1) i) : ℕ) + (i : ℕ) / (k + 1) * (l + 1) ≤
      (θ (Fin.ofNat (k + 1) j) : ℕ) + (j : ℕ) / (k + 1) * (l + 1)
    rcases hq.lt_or_eq with hq | hq
    · have := Nat.mul_le_mul_right (l + 1) hq
      nlinarith
    · have h1 := Nat.div_add_mod (i : ℕ) (k + 1)
      have h2 := Nat.div_add_mod (j : ℕ) (k + 1)
      rw [hq] at h1
      have h4 : (i : ℕ) % (k + 1) ≤ (j : ℕ) % (k + 1) := by omega
      rw [hq]
      exact Nat.add_le_add_right
        (θ.monotone (show Fin.ofNat (k + 1) i ≤ Fin.ofNat (k + 1) j from h4)) _

/-- The `p`-fold edgewise subdivision `sd_p : Δ → Δ`, `[n] ↦ [n] ⊔ ⋯ ⊔ [n] = [p(n+1) − 1]`.
p. 75 prints `sd_p : Λ_p^op → Λ^op`, `[n]_{Λ_p} ↦ [np]_Λ`; this is only its restriction to `Δ`
(printed `[m]_Λ`, `m ≥ 1`, is `Δ`'s `[m−1]`); `[p(n+1)−1]` is not printed there; `Λ`, `Λ_p` are
not in the library.
See more: Nikolaus–Scholze, On topological cyclic homology, p. 75, prose.
Catalogue: ht-con-edgewise-subdivision. -/
def edgewiseSubdivision (p : ℕ) [NeZero p] : SimplexCategory ⥤ SimplexCategory where
  obj n := ⦋(n.len + 1) * p - 1⦌
  map θ := mkHom (edgewiseSubdivisionHom p θ.toOrderHom)
  map_id n := Hom.ext _ _ <| OrderHom.ext _ _ <| funext fun i => Fin.ext <| by
    simp only [mkHom, edgewiseSubdivisionHom, id_toOrderHom, Fin.ofNat_eq_cast, OrderHom.id_coe,
      id_eq, Fin.val_natCast, Nat.mod_add_div', Fin.eta, Hom.toOrderHom_mk, OrderHom.coe_mk]
  map_comp {a b c} θ θ' := Hom.ext _ _ <| OrderHom.ext _ _ <| funext fun i => Fin.ext <| by
    have e : Fin.ofNat (b.len + 1)
        ((θ.toOrderHom (Fin.ofNat (a.len + 1) (i : ℕ)) : ℕ) + i / (a.len + 1) * (b.len + 1)) =
          θ.toOrderHom (Fin.ofNat (a.len + 1) (i : ℕ)) :=
      Fin.ext (by simp only [Fin.ofNat_eq_cast, Fin.val_natCast, Nat.add_mul_mod_self_right,
        Order.lt_add_one_iff, Fin.is_le, Nat.mod_eq_of_lt])
    have e' : ((θ.toOrderHom (Fin.ofNat (a.len + 1) (i : ℕ)) : ℕ) + i / (a.len + 1) * (b.len + 1)) /
        (b.len + 1) = i / (a.len + 1) := by
      rw [Nat.add_mul_div_right _ _ b.len.succ_pos, Nat.div_eq_of_lt (Fin.is_lt _), zero_add]
    simp only [mkHom, Hom.toOrderHom_mk, comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
    change _ = ((θ'.toOrderHom (Fin.ofNat (b.len + 1)
      ((θ.toOrderHom (Fin.ofNat (a.len + 1) (i : ℕ)) : ℕ) + i / (a.len + 1) * (b.len + 1))) : ℕ) +
      ((θ.toOrderHom (Fin.ofNat (a.len + 1) (i : ℕ)) : ℕ) + i / (a.len + 1) * (b.len + 1)) /
        (b.len + 1) * (c.len + 1))
    rw [e, e']
    rfl

end SimplexCategory

namespace CategoryTheory.MonObj

variable {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]

/-- `A^{⊗ k} = A ⊗ (A ⊗ ⋯ ⊗ (A ⊗ 𝟙))`.
See more: Nikolaus–Scholze, On topological cyclic homology, Definition III.2.3.
Catalogue: ht-def-topological-hochschild-homology-4. -/
def tensorPow (A : C) (k : ℕ) : C :=
  match k with
  | 0 => 𝟙_ C
  | k + 1 => A ⊗ tensorPow A k

/-- The reassociation `A^{⊗ k} ⊗ A ≅ A^{⊗ (k+1)}`.
See more: Nikolaus–Scholze, On topological cyclic homology, Definition III.2.3.
Catalogue: ht-def-topological-hochschild-homology-4. -/
def tensorPowAppend (A : C) (k : ℕ) : tensorPow A k ⊗ A ≅ tensorPow A (k + 1) :=
  match k with
  | 0 => λ_ A ≪≫ (ρ_ A).symm
  | k + 1 => α_ A (tensorPow A k) A ≪≫ whiskerLeftIso A (tensorPowAppend A k)

/-- The rotation `a₀ ⊗ a₁ ⊗ ⋯ ⊗ aₖ ↦ a₁ ⊗ ⋯ ⊗ aₖ ⊗ a₀` (braiding, then reassociation).
See more: Nikolaus–Scholze, On topological cyclic homology, Definition III.2.3.
Catalogue: ht-def-topological-hochschild-homology-4. -/
def tensorPowRotate (A : C) (k : ℕ) : tensorPow A (k + 1) ⟶ tensorPow A (k + 1) :=
  (β_ A (tensorPow A k)).hom ≫ (tensorPowAppend A k).hom

/-- The cyclic bar construction of a monoid `A`: `[n] ↦ A^{⊗(n+1)}` with `d₀(a₀ ⊗ a₁ ⊗ ⋯) =
a₀a₁ ⊗ ⋯`, `s₀(a₀ ⊗ ⋯) = a₀ ⊗ 1 ⊗ ⋯`, `t(a₀ ⊗ ⋯ ⊗ aₙ) = aₙ ⊗ a₀ ⊗ ⋯`, `dᵢt = tdᵢ₋₁`, `sᵢt = tsᵢ₋₁`.
Definition III.2.3 prints `THH(A) ∈ Sp^{BT}`, the realisation of a functor on `N(Λ^op)`, for an
E₁-ring spectrum; this is only the strict 1-categorical diagram it makes precise (cf. p. 88): no
`Λ`, realisation or `T`-action; the operator formulas are not printed; for Connes' relations
cf. NS Appendix B, Loday §6.1.
See more: Nikolaus–Scholze, On topological cyclic homology, Definition III.2.3.
Catalogue: ht-def-topological-hochschild-homology-4. -/
structure CyclicBar (A : C) [MonObj A] where
  /-- The underlying simplicial object `[n] ↦ A^{⊗(n+1)}`. -/
  obj : SimplicialObject C
  /-- The cyclic operator `t_n : A^{⊗(n+1)} → A^{⊗(n+1)}`. -/
  t (n : ℕ) : obj _⦋n⦌ ⟶ obj _⦋n⦌
  /-- The identification of the `n`-simplices with `A ⊗ (A ⊗ ⋯ ⊗ 𝟙)` (`n + 1` factors). -/
  iso (n : ℕ) : obj _⦋n⦌ ≅ tensorPow A (n + 1)
  /-- `d₀` multiplies the first two factors: `d₀(a₀ ⊗ a₁ ⊗ ⋯) = a₀a₁ ⊗ ⋯`. -/
  δ_zero (n : ℕ) : obj.δ (n := n) 0 =
    (iso (n + 1)).hom ≫ (α_ A A (tensorPow A n)).inv ≫ μ ▷ _ ≫ (iso n).inv
  /-- `s₀` inserts the unit after the first factor: `s₀(a₀ ⊗ ⋯) = a₀ ⊗ 1 ⊗ ⋯`. -/
  σ_zero (n : ℕ) : obj.σ (n := n) 0 =
    (iso n).hom ≫ A ◁ ((λ_ (tensorPow A n)).inv ≫ η ▷ _) ≫ (iso (n + 1)).inv
  /-- `t_n` is inverse to the rotation: `t(a₀ ⊗ ⋯ ⊗ aₙ) = aₙ ⊗ a₀ ⊗ ⋯ ⊗ aₙ₋₁`. -/
  t_rotate (n : ℕ) : t n ≫ (iso n).hom ≫ tensorPowRotate A n = (iso n).hom
  /-- Connes' relation for faces: `d_{i+1} t_{n+1} = t_n d_i`. -/
  t_δ (n : ℕ) (i : Fin (n + 1)) : t (n + 1) ≫ obj.δ i.succ = obj.δ i.castSucc ≫ t n
  /-- Connes' relation for degeneracies: `s_{i+1} t_n = t_{n+1} s_i`. -/
  t_σ (n : ℕ) (i : Fin n) : t n ≫ obj.σ i.succ = obj.σ i.castSucc ≫ t (n + 1)

/-- A flat simplicial resolution of a ring `A` (a monoid in `ModuleCat ℤ`): a simplicial ring `P`
(a monoid in simplicial abelian groups), levelwise flat, with a ring map `P → A` that is a
weak equivalence (quasi-isomorphism of Moore complexes).
See more: Nikolaus–Scholze, On topological cyclic homology, p. 124, prose.
Catalogue: ht-def-hochschild-homology-3. -/
structure FlatSimplicialResolution (A : ModuleCat.{0} ℤ) [MonObj A]
    (P : SimplexCategoryᵒᵖ ⥤ ModuleCat.{0} ℤ) [MonObj P] where
  /-- The augmentation `ε : P → A` to the constant simplicial ring. -/
  ε : P ⟶ (Functor.const SimplexCategoryᵒᵖ).obj A
  /-- `ε` is unital in every degree: `ε(1) = 1`. -/
  ε_one (n : SimplexCategoryᵒᵖ) : η[P].app n ≫ ε.app n = η[A]
  /-- `ε` is multiplicative in every degree: `ε(xy) = ε(x) ε(y)`. -/
  ε_mul (n : SimplexCategoryᵒᵖ) : μ[P].app n ≫ ε.app n = (ε.app n ⊗ₘ ε.app n) ≫ μ[A]
  /-- Each `P_n` is flat over `ℤ`. -/
  flat (n : SimplexCategoryᵒᵖ) : Module.Flat ℤ (P.obj n)
  /-- `ε` is a weak equivalence: a quasi-isomorphism of Moore complexes. -/
  quasiIso : QuasiIso ((AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{0} ℤ)).map ε)

/-- Hochschild homology `HH(A) = |HH(P_•)|` of a ring, for a flat resolution `P_• ≃ A`: the Moore
complex of the diagonal of the cyclic bar `[n] ↦ P_•^{⊗(n+1)}`.
See more: Nikolaus–Scholze, On topological cyclic homology, p. 124, prose.
Catalogue: ht-def-hochschild-homology-3. -/
def hochschildHomology {A : ModuleCat.{0} ℤ} [MonObj A] {P : SimplexCategoryᵒᵖ ⥤ ModuleCat.{0} ℤ}
    [MonObj P] (_r : FlatSimplicialResolution A P) (B : CyclicBar P) :
    ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  (AlgebraicTopology.alternatingFaceMapComplex _).obj
    (Functor.diag SimplexCategoryᵒᵖ ⋙ Functor.uncurry.obj B.obj)

end CategoryTheory.MonObj
