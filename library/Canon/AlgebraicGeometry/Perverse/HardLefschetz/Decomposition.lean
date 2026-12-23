import Canon.Algebra.Homology.DerivedCategory.Filtered
import Canon.AlgebraicGeometry.Perverse.Perversity
import Canon.AlgebraicGeometry.Variety.Smooth
import Canon.RepresentationTheory.Soergel.Hodge
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
import Mathlib.GroupTheory.Coset.Defs

universe w' w v u

open CategoryTheory Limits Opposite MonoidalCategory ZeroObject

local notation "ℤ∞" => WithBot (WithTop ℤ)

namespace CategoryTheory.ObjectProperty

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C] [HasShift C ℤ]

/-- `X` is p-split with shifts in `S`: a decomposition (6.2) `X ≅ ⨁ₐ Bₐ(kₐ)` into indecomposable
perverse `Bₐ` (a `PerverseDecomposition`) with every `kₐ ∈ S`.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §6.3, unnumbered.
Catalogue: rt-def-perverse-t-structure-2. -/
def pSplit (IsPerverse : ObjectProperty C) (S : Set ℤ) : ObjectProperty C := fun X ↦
  ∃ D : PerverseDecomposition IsPerverse X, ∀ a, D.shift a ∈ S

end CategoryTheory.ObjectProperty

namespace HomotopyCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C] [HasZeroObject C]
  [HasShift C ℤ] (IsPerverse : ObjectProperty C)

/-- `ᵖK^b(B)_{≤0}`: complexes isomorphic in `K(B)` to a bounded complex `F` whose term `Fⁱ` is
p-split with summands `B_x(k)`, `k ≥ i` (i.e. `Hⁱ F = τ_{≤-i} Hⁱ F`).
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §6.3, unnumbered.
Catalogue: rt-def-perverse-t-structure-2. -/
def perverseLE : ObjectProperty (HomotopyCategory C (ComplexShape.up ℤ)) := fun X ↦
  ∃ F : CochainComplex C ℤ, (∃ a b : ℤ, F.IsStrictlyGE a ∧ F.IsStrictlyLE b) ∧
    (∀ i, IsPerverse.pSplit (Set.Ici i) (F.X i)) ∧ Nonempty (X ≅ (quotient _ _).obj F)

/-- `ᵖK^b(B)_{≥0}`: as `perverseLE`, with summands `B_x(k)`, `k ≤ i`, in degree `i`
(i.e. `τ_{<-i} Hⁱ F = 0`).
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §6.3, unnumbered.
Catalogue: rt-def-perverse-t-structure-2. -/
def perverseGE : ObjectProperty (HomotopyCategory C (ComplexShape.up ℤ)) := fun X ↦
  ∃ F : CochainComplex C ℤ, (∃ a b : ℤ, F.IsStrictlyGE a ∧ F.IsStrictlyLE b) ∧
    (∀ i, IsPerverse.pSplit (Set.Iic i) (F.X i)) ∧ Nonempty (X ≅ (quotient _ _).obj F)

end HomotopyCategory

namespace CategoryTheory.Triangulated.TStructure

variable {X : TopCat.{u}} {𝒮 : X.Stratification} {R : Type u} [Ring R]
  [HasDerivedCategory.{w} (X.Sheaf (ModuleCat.{u} R))]
  [∀ S, HasDerivedCategory.{w} ((TopCat.of (𝒮.stratum S)).Sheaf (ModuleCat.{u} R))]

/-- The perverse t-structures on the derived category `D(X, R)` of a stratified space `X`, one for
each perversity `p` (a function from the strata to `ℤ`): `ᵖD^{≤0}` are the complexes `K` with
`Hⁿ(i_S^*K) = 0` for `n > p(S)` and `ᵖD^{≥0}` the `K` in `D⁺` with `Hⁿ(i_S^!K) = 0` for `n < p(S)`,
for every stratum `S` (`StrataFunctors.perverseLE`, `perverseGE`). So `t` is unique; that these
classes form a t-structure is BBD, Corollaire 2.1.4. Ours: constant coefficients `R`, where the
source takes any sheaf of rings.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §2.1.7, Notation.
Catalogue: rt-not-notation-perversity-graded-truncation-cohomology-recollement. -/
structure PerversityFamily (F : 𝒮.StrataFunctors R) where
  /-- The t-structure of perversity `p`. -/
  t : (𝒮.ι → ℤ) → TStructure (DerivedCategory (X.Sheaf (ModuleCat.{u} R)))
  le_zero (p : 𝒮.ι → ℤ) : (t p).le 0 = F.perverseLE p
  ge_zero (p : 𝒮.ι → ℤ) : (t p).ge 0 = F.perverseGE p

namespace PerversityFamily

variable {F : 𝒮.StrataFunctors R} (T : PerversityFamily F)

/-- `D_p^≤ := ᵖD^{≤0}`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §2.1.7, Notation.
Catalogue: rt-not-notation-perversity-graded-truncation-cohomology-recollement. -/
abbrev perverseLE (p : 𝒮.ι → ℤ) : ObjectProperty (DerivedCategory (X.Sheaf (ModuleCat.{u} R))) :=
  (T.t p).le 0

/-- `D_p^≥ := ᵖD^{≥0}`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §2.1.7, Notation.
Catalogue: rt-not-notation-perversity-graded-truncation-cohomology-recollement. -/
abbrev perverseGE (p : 𝒮.ι → ℤ) : ObjectProperty (DerivedCategory (X.Sheaf (ModuleCat.{u} R))) :=
  (T.t p).ge 0

/-- `H^p_0 = ᵖτ_{≤0} ᵖτ_{≥0}`, the degree-`0` cohomology for perversity `p`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §2.1.7, Notation.
Catalogue: rt-not-notation-perversity-graded-truncation-cohomology-recollement. -/
noncomputable abbrev perverseH0 (p : 𝒮.ι → ℤ) : DerivedCategory (X.Sheaf (ModuleCat.{u} R)) ⥤
    DerivedCategory (X.Sheaf (ModuleCat.{u} R)) :=
  (T.t p).truncLEGE 0 0

end PerversityFamily

end CategoryTheory.Triangulated.TStructure

namespace CategoryTheory.MonoidalCategory

variable {𝒞 : Type u} [Category.{v} 𝒞] {D : 𝒞 → Type w} [∀ X, Category.{w'} (D X)]
  [∀ X, MonoidalCategory (D X)]

/-- `K ⊠ L := pr₁^*K ⊗ pr₂^*L` on the product `c` of `X₁` and `X₂`, for pullbacks `pb`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §4.2.7.
Catalogue: rt-con-external-tensor-product. -/
def externalTensor (pb : ∀ {X Y : 𝒞}, (X ⟶ Y) → D Y ⥤ D X) {X₁ X₂ : 𝒞} (c : BinaryFan X₁ X₂) :
    D X₁ ⥤ D X₂ ⥤ D c.pt :=
  pb c.fst ⋙ curriedTensor (D c.pt) ⋙ (Functor.whiskeringLeft _ _ _).obj (pb c.snd)

end CategoryTheory.MonoidalCategory

namespace CochainComplex

variable (C : Type u) [Category.{v} C] [Abelian C]

/-- The trivial filtration `K ↦ (K, Tr)`: `F^i K = K` for `i ≤ 0`, `0` for `i > 0`, so `Gr⁰ = K`,
`Grⁱ = 0` (`i ≠ 0`); on complexes.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, Formula (3.1.2.4).
Catalogue: rt-con-trivial-filtration-functor-da-dfa. -/
noncomputable def trivialFiltration : CochainComplex C ℤ ⥤ Filtered C :=
  (IsFiniteFiltration C).lift
  ({ obj := fun K ↦ ComposableArrows.mk₁ (0 : (0 : CochainComplex C ℤ) ⟶ K)
     map := fun f ↦ ComposableArrows.homMk₁ (𝟙 _) f (zero_comp.trans (Category.id_comp _).symm)
     map_id := fun _ ↦ ComposableArrows.hom_ext₁ rfl rfl
     map_comp := fun _ _ ↦ ComposableArrows.hom_ext₁ (Category.comp_id _).symm rfl } ⋙
    (Functor.whiskeringLeft _ _ _).obj
      { obj := fun i ↦ if i.unop ≤ (((0 : ℤ) : WithTop ℤ) : ℤ∞) then (1 : Fin 2) else 0
        map := fun {i j} g ↦ homOfLE (by
          have h : j.unop ≤ i.unop := leOfHom g.unop
          split_ifs with h₁ h₂ <;> first | exact le_rfl | exact absurd (h.trans h₁) h₂ | decide)
        map_id := fun _ ↦ rfl, map_comp := fun _ _ ↦ rfl }) fun K ↦ by
    have hφ : Mono (0 : (0 : CochainComplex C ℤ) ⟶ K) :=
      ⟨fun g h _ ↦ (isZero_zero _).eq_of_tgt g h⟩
    have key : ∀ (a b : Fin 2) (g : a ⟶ b),
        Mono ((ComposableArrows.mk₁ (0 : (0 : CochainComplex C ℤ) ⟶ K)).map g) := by
      intro a b g
      fin_cases a <;> fin_cases b <;> first | exact hφ | exact absurd (leOfHom g) (by decide) |
        (rw [Subsingleton.elim g (𝟙 _), CategoryTheory.Functor.map_id]; infer_instance)
    refine ⟨fun i j h ↦ key _ _ (homOfLE (by
      dsimp only
      split_ifs with h₁ h₂ <;> first | exact le_rfl | exact absurd (h.trans h₁) h₂ | decide)),
      0, 1, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · have e : (if (⊥ : ℤ∞) ≤ (((0 : ℤ) : WithTop ℤ) : ℤ∞) then (1 : Fin 2) else 0) ≤
          (if i ≤ (((0 : ℤ) : WithTop ℤ) : ℤ∞) then (1 : Fin 2) else 0) :=
        le_of_eq ((if_pos (bot_le : (⊥ : ℤ∞) ≤ _)).trans (if_pos hi).symm)
      exact (Functor.mapIso (ComposableArrows.mk₁ (0 : (0 : CochainComplex C ℤ) ⟶ K))
        ⟨_, homOfLE e, Subsingleton.elim _ _, Subsingleton.elim _ _⟩).isIso_hom
    · have h₁ : (if i ≤ (((0 : ℤ) : WithTop ℤ) : ℤ∞) then (1 : Fin 2) else 0) = 0 :=
        if_neg fun h ↦ absurd (hi.trans h) (by decide)
      change IsZero ((ComposableArrows.mk₁ (0 : (0 : CochainComplex C ℤ) ⟶ K)).obj
        (if i ≤ (((0 : ℤ) : WithTop ℤ) : ℤ∞) then (1 : Fin 2) else 0))
      rw [h₁]
      exact isZero_zero _

end CochainComplex

namespace DerivedCategory

variable (C : Type u) [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

open CochainComplex in
/-- The trivial-filtration functor `DA ⥤ DFA`, `K ↦ (K, Tr)`: `Tr` sends quasi-isomorphisms to
filtered quasi-isomorphisms (`Gr⁰ Tr f ≅ f`, `Grⁱ Tr f` a map of zero complexes for `i ≠ 0`).
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, Formula (3.1.2.4).
Catalogue: rt-con-trivial-filtration-functor-da-dfa. -/
noncomputable def trivialFiltration : DerivedCategory C ⥤ FilteredDerivedCategory C :=
  Localization.lift (W := HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
    (CochainComplex.trivialFiltration C ⋙ (Filtered.quasiIso C).Q) (fun K L f hf ↦ by
      refine Localization.inverts (Filtered.quasiIso C).Q (Filtered.quasiIso C) _ fun p ↦ ?_
      rcases lt_trichotomy p 0 with hp | rfl | hp
      · have hz : ∀ M : CochainComplex C ℤ,
            IsZero ((gr p).obj ((CochainComplex.trivialFiltration C).obj M).obj) := by
          intro M
          have h₁ : (((p + 1 : ℤ) : WithTop ℤ) : ℤ∞) ≤ (((0 : ℤ) : WithTop ℤ) : ℤ∞) :=
            WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 (by omega))
          have h₂ : (((p : ℤ) : WithTop ℤ) : ℤ∞) ≤ (((0 : ℤ) : WithTop ℤ) : ℤ∞) :=
            WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 (by omega))
          have : IsIso (((CochainComplex.trivialFiltration C).obj M).obj.map (homOfLE
              (WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 (by omega : p ≤ p + 1)))).op) := by
            have e : (if (((p : ℤ) : WithTop ℤ) : ℤ∞) ≤ (((0 : ℤ) : WithTop ℤ) : ℤ∞)
                then (1 : Fin 2) else 0) ≤ (if (((p + 1 : ℤ) : WithTop ℤ) : ℤ∞) ≤
                  (((0 : ℤ) : WithTop ℤ) : ℤ∞) then (1 : Fin 2) else 0) :=
              le_of_eq ((if_pos h₂).trans (if_pos h₁).symm)
            exact (Functor.mapIso (ComposableArrows.mk₁ (0 : (0 : CochainComplex C ℤ) ⟶ M))
              ⟨_, homOfLE e, Subsingleton.elim _ _, Subsingleton.elim _ _⟩).isIso_hom
          exact isZero_cokernel_of_epi (((CochainComplex.trivialFiltration C).obj M).obj.map
            (homOfLE (WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 (by omega : p ≤ p + 1)))).op)
        have := isIso_of_source_target_iso_zero
          ((gr p).map ((CochainComplex.trivialFiltration C).map f).hom)
          (hz K).isoZero (hz L).isoZero
        infer_instance
      · have hf' : QuasiIso (((CochainComplex.trivialFiltration C).map f).hom.app
            (op (((0 : ℤ) : WithTop ℤ) : ℤ∞))) := hf
        have H : (((0 : ℤ) : WithTop ℤ) : ℤ∞) ≤ (((0 + 1 : ℤ) : WithTop ℤ) : ℤ∞) :=
          WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 (by omega))
        let π : ∀ M : CochainComplex C ℤ, ((CochainComplex.trivialFiltration C).obj M).obj.obj
            (op (((0 : ℤ) : WithTop ℤ) : ℤ∞)) ⟶
              (gr 0).obj ((CochainComplex.trivialFiltration C).obj M).obj :=
          fun M ↦ cokernel.π (((CochainComplex.trivialFiltration C).obj M).obj.map (homOfLE H).op)
        have hπ : IsIso (π K) := cokernel.π_of_zero ((isZero_zero _).eq_of_src _ _)
        have hπ' : IsIso (π L) := cokernel.π_of_zero ((isZero_zero _).eq_of_src _ _)
        have w : π K ≫ (gr 0).map ((CochainComplex.trivialFiltration C).map f).hom =
            ((CochainComplex.trivialFiltration C).map f).hom.app _ ≫ π L :=
          cokernel.π_desc _ _ _
        rw [← quasiIso_iff_comp_left (π K), w]
        infer_instance
      · have hz : ∀ M : CochainComplex C ℤ,
            IsZero ((gr p).obj ((CochainComplex.trivialFiltration C).obj M).obj) := by
          intro M
          have hM : IsZero (((CochainComplex.trivialFiltration C).obj M).obj.obj
              (op (((p : ℤ) : WithTop ℤ) : ℤ∞))) := by
            change IsZero ((ComposableArrows.mk₁ (0 : (0 : CochainComplex C ℤ) ⟶ M)).obj
              (if (((p : ℤ) : WithTop ℤ) : ℤ∞) ≤ (((0 : ℤ) : WithTop ℤ) : ℤ∞) then (1 : Fin 2)
                else 0))
            rw [if_neg (fun h ↦ absurd (WithTop.coe_le_coe.1 (WithBot.coe_le_coe.1 h))
              (by omega))]
            exact isZero_zero _
          have : Epi (((CochainComplex.trivialFiltration C).obj M).obj.map
              (homOfLE (WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 (by omega : p ≤ p + 1)))).op) :=
            ⟨fun a b _ ↦ hM.eq_of_src a b⟩
          exact isZero_cokernel_of_epi (((CochainComplex.trivialFiltration C).obj M).obj.map
            (homOfLE (WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 (by omega : p ≤ p + 1)))).op)
        have := isIso_of_source_target_iso_zero
          ((gr p).map ((CochainComplex.trivialFiltration C).map f).hom)
          (hz K).isoZero (hz L).isoZero
        infer_instance) Q

end DerivedCategory

namespace AlgebraicGeometry.Scheme.Hom

/-- A resolution `(π⁺, Y⁺, i)` of `π : Y ⟶ X`: `π = π⁺ ∘ i` with `i : Y ⟶ Y⁺` a regular extension
(`IsRegularExtension`: an open immersion into a smooth `k`-variety `Y⁺ ⟶ Spec k` whose boundary is a
divisor with normal crossings) and `π⁺` proper.
See more: Bernstein, *Algebraic theory of D-modules*, §4.5, unnumbered.
Catalogue: rt-con-resolution-morphism. -/
structure Resolution (k : Type u) [Field k] {X Y : Scheme.{u}} (π : Y ⟶ X) where
  /-- The variety `Y⁺`. -/
  space : Scheme.{u}
  /-- The regular extension `i : Y ⟶ Y⁺`. -/
  ι : Y ⟶ space
  /-- The structure morphism `Y⁺ ⟶ Spec k` of the smooth variety `Y⁺`. -/
  structureMorphism : space ⟶ Spec (.of k)
  /-- The proper morphism `π⁺ : Y⁺ ⟶ X`. -/
  proj : space ⟶ X
  fac : ι ≫ proj = π
  isRegularExtension : IsRegularExtension ι structureMorphism
  isProper : IsProper proj

end AlgebraicGeometry.Scheme.Hom

namespace QuotientGroup

variable {G : Type u} [Group G] (B : Subgroup G) {n : ℕ} (P : Fin n → Subgroup G)

/-- The Bott–Samelson variety `P₁ ×^B ⋯ ×^B Pₙ / B`, as the chains `(x₀, …, xₙ)` in `G/B` with
`x₀ = B` and `x_{k-1} = gB`, `x_k = hB`, `g⁻¹h ∈ P_k`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §4.4, unnumbered (p. 70, prose).
See more: Elias–Williamson, *Soergel calculus*, §1.3, unnumbered.
Catalogue: rt-con-bott-samelson-resolution. -/
def bottSamelson : Set (Fin (n + 1) → G ⧸ B) :=
  {x | x 0 = ((1 : G) : G ⧸ B) ∧ ∀ k : Fin n, ∃ g h : G, (g : G ⧸ B) = x k.castSucc ∧
    (h : G ⧸ B) = x k.succ ∧ g⁻¹ * h ∈ P k}

/-- The Bott–Samelson resolution `(x₀, …, xₙ) ↦ xₙ`, `[p₁, …, pₙ] ↦ p₁ ⋯ pₙ B`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §4.4, unnumbered (p. 70, prose).
See more: Elias–Williamson, *Soergel calculus*, §1.3, unnumbered.
Catalogue: rt-con-bott-samelson-resolution. -/
def bottSamelsonResolution : bottSamelson B P → G ⧸ B := fun x ↦ x.1 (Fin.last n)

end QuotientGroup
