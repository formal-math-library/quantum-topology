import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.Comparison
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

universe u

open CategoryTheory Bicategory Limits Simplicial

namespace SSet

variable {C X : SSet.{u}}

/-- 2-morphisms between 1-morphisms of `QCat` form the hom-category of its homotopy
2-category (the quiver of `QCat` as a category is not reducibly that of the bicategory).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 4.1.8.
Catalogue: ht-con-the-ambidexterity-natural-transformations-f-n-and-f-n-1. -/
local instance homCategoryQCat (a b : QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

/-- A *kernel pair with diagonal* of `f : x ⟶ y`: a pullback square `τ₁ : f ∘ π₁ = h`,
`τ₂ : f ∘ π₂ = h` of `f` along itself, and the diagonal `diag`, an edge from `x` to its apex with
2-simplices `diag₁` and `diag₂` that compose it with the projections to `id_x`. These form a
morphism of cones from `x` (with legs `id_x` and degenerate 2-simplices on `f`) to the pullback:
they are faces of two 3-simplices, next to `τ₁` and `τ₂`, with a common face on `diag`, `h` and `f`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 4.1.8.
Catalogue: ht-def-weakly-n-ambidextrous-morphism. -/
structure KernelPair {x y : X _⦋0⦌} (f : Edge x y) where
  /-- The vertex `x ×_y x`. -/
  pt : X _⦋0⦌
  π₁ : Edge pt x
  π₂ : Edge pt x
  h : Edge pt y
  τ₁ : Edge.CompStruct π₁ f h
  τ₂ : Edge.CompStruct π₂ f h
  isPullback : IsPullbackSquare τ₁ τ₂
  /-- The diagonal `δ : x ⟶ x ×_y x`. -/
  diag : Edge x pt
  diag₁ : Edge.CompStruct diag π₁ (.id x)
  diag₂ : Edge.CompStruct diag π₂ (.id x)
  isDiagonal : ∃ k : Edge.CompStruct diag h f,
    (∃ t : X _⦋3⦌, X.δ 0 t = τ₁.simplex ∧ X.δ 1 t = X.σ 0 f.edge ∧ X.δ 2 t = k.simplex ∧
      X.δ 3 t = diag₁.simplex) ∧
    ∃ t : X _⦋3⦌, X.δ 0 t = τ₂.simplex ∧ X.δ 1 t = X.σ 0 f.edge ∧ X.δ 2 t = k.simplex ∧
      X.δ 3 t = diag₂.simplex

/-- The *data* of base change along a Beck–Chevalley fibration `q` in the homotopy
2-category: `f_! ⊣ f^*` and a kernel pair with diagonal for every edge, the comparison
`h^* ≅ f^* g^*` of every 2-simplex `h = g ∘ f` and the comparison `id^* ≅ id`.  The comparisons are
not free: each is the one 2-morphism for which the homotopies that define the functors correspond.
`BC[σ]` is invertible on pullback squares and the counit `φ_f` when `f` is an equivalence.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 4.1.8.
Catalogue: ht-def-n-ambidextrous-morphism. -/
structure BaseChangeData (q : C ⟶ X) [InnerFibration q] where
  isBeckChevalley : IsBeckChevalleyFibration q
  adj ⦃x y : X _⦋0⦌⦄ (f : Edge x y) : FiberAdjunction q f
  comp ⦃x y z : X _⦋0⦌⦄ ⦃f : Edge x y⦄ ⦃g : Edge y z⦄ ⦃h : Edge x z⦄ :
    Edge.CompStruct f g h → ((adj h).pull ≅ (adj g).pull ≫ (adj f).pull)
  isPullbackComparison_comp ⦃x y z : X _⦋0⦌⦄ ⦃f : Edge x y⦄ ⦃g : Edge y z⦄ ⦃h : Edge x z⦄
    (τ : Edge.CompStruct f g h) :
      ComplementaryLemmas.IsPullbackComparison τ (adj f) (adj g) (adj h) (comp τ).hom
  pullId (x : X _⦋0⦌) : (adj (.id x)).pull ≅ 𝟙 _
  isPullbackUnit_pullId (x : X _⦋0⦌) : ComplementaryLemmas.IsPullbackUnit (adj (.id x)) (pullId x).hom
  kernelPair ⦃x y : X _⦋0⦌⦄ (f : Edge x y) : KernelPair f
  isIso_beckChevalley ⦃x'' x y'' y : X _⦋0⦌⦄ ⦃f'' : Edge x'' y''⦄ ⦃g : Edge y'' y⦄
    ⦃g'' : Edge x'' x⦄ ⦃f : Edge x y⦄ ⦃h : Edge x'' y⦄ (τ₁ : Edge.CompStruct f'' g h)
    (τ₂ : Edge.CompStruct g'' f h) : IsPullbackSquare τ₁ τ₂ →
      IsIso ((mateEquiv (adj f).adj (adj f'').adj).symm ((comp τ₂).inv ≫ (comp τ₁).hom))
  isIso_counit ⦃x y : X _⦋0⦌⦄ (f : Edge x y) :
    Nonempty (Edge.InvStruct f) → IsIso (adj f).adj.counit

/-- *Integration against `μ : id → f_! f^*`*: for `c, d` in `C_y` (generalized objects) and
`u : f^* c ⟶ f^* d`, `∫_f u dμ : c ⟶ f_! f^* c ⟶ f_! f^* d ⟶ d` (by `μ`, `f_! u`, `φ_f`).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 4.1.6.
Catalogue: ht-not-integration-map-against-a-natural-transformation-id-f-f. -/
noncomputable def FiberAdjunction.integral {q : C ⟶ X} [InnerFibration q] {x y : X _⦋0⦌}
    {f : Edge x y} (A : FiberAdjunction q f) (μ : 𝟙 _ ⟶ A.pull ≫ A.push) {T : QCat.{u}}
    {c d : T ⟶ fiberQCat q y} (u : c ≫ A.pull ⟶ d ≫ A.pull) : c ⟶ d :=
  (ρ_ c).inv ≫ c ◁ μ ≫ (α_ _ _ _).inv ≫ u ▷ A.push ≫ (α_ _ _ _).hom ≫ d ◁ A.adj.counit ≫
    (ρ_ d).hom

namespace BaseChangeData

variable {q : C ⟶ X} [InnerFibration q] (D : BaseChangeData q)

/-- The comparison `f_! g_! ≅ h_!` for `h = g ∘ f`, conjugate to `D.comp`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 4.1.8.
Catalogue: ht-con-the-ambidexterity-natural-transformations-f-n-and-f-n-1. -/
noncomputable def pushComp {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (τ : Edge.CompStruct f g h) : (D.adj f).push ≫ (D.adj g).push ≅ (D.adj h).push :=
  (conjugateIsoEquiv (D.adj h).adj ((D.adj f).adj.comp (D.adj g).adj)).symm (D.comp τ)

/-- `ν_f` from a unit `μ_δ` of the diagonal: the composite `f^* f_! ⟶ π₁! π₂^*` (inverse of
`BC[σ]`) `⟶ π₁! δ_! δ^* π₂^*` (by `μ_δ`) `≅ id`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 4.1.8.
Catalogue: ht-con-the-ambidexterity-natural-transformations-f-n-and-f-n-1. -/
noncomputable def counitOfDiag {x y : X _⦋0⦌} (f : Edge x y)
    (μ : 𝟙 _ ⟶ (D.adj (D.kernelPair f).diag).pull ≫ (D.adj (D.kernelPair f).diag).push) :
    (D.adj f).push ≫ (D.adj f).pull ⟶ 𝟙 _ :=
  haveI := D.isIso_beckChevalley _ _ (D.kernelPair f).isPullback
  inv ((mateEquiv (D.adj f).adj (D.adj (D.kernelPair f).π₁).adj).symm
      ((D.comp (D.kernelPair f).τ₂).inv ≫ (D.comp (D.kernelPair f).τ₁).hom)) ≫
    _ ◁ ((λ_ _).inv ≫ μ ▷ _ ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫
    ((D.comp (D.kernelPair f).diag₂).inv ≫ (D.pullId x).hom) ▷ _ ≫ (λ_ _).hom ≫
    (D.pushComp (D.kernelPair f).diag₁).hom ≫
    ((conjugateIsoEquiv (Adjunction.id _) (D.adj (.id x)).adj).symm (D.pullId x).symm).hom

/-- Families of candidate units `μ_f : id ⟶ f_! f^*` (`none` off the class).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 4.1.8.
Catalogue: ht-con-the-ambidexterity-natural-transformations-f-n-and-f-n-1. -/
abbrev UnitFamily : Type u :=
  ∀ ⦃x y : X _⦋0⦌⦄ (f : Edge x y), Option (𝟙 _ ⟶ (D.adj f).pull ≫ (D.adj f).push)

/-- Relative to the units `μ` of stage `n`, `ν_f^{(n+1)}` is defined and is the counit
of an adjunction `f^* ⊣ f_!`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 4.1.8.
Catalogue: ht-def-n-ambidextrous-morphism. -/
def HasCounit (μ : D.UnitFamily) {x y : X _⦋0⦌} (f : Edge x y) : Prop :=
  ∃ m, μ (D.kernelPair f).diag = some m ∧
    ∃ A : Bicategory.Adjunction (D.adj f).pull (D.adj f).push, A.counit = D.counitOfDiag f m

/-- Condition (∗) of stage `n + 1`, for `f` and every pullback `f''` of `f`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 4.1.8.
Catalogue: ht-def-n-ambidextrous-morphism. -/
def IsAmbiStep (μ : D.UnitFamily) {x y : X _⦋0⦌} (f : Edge x y) : Prop :=
  D.HasCounit μ f ∧ ∀ ⦃x'' y'' : X _⦋0⦌⦄ ⦃f'' : Edge x'' y''⦄ ⦃g : Edge y'' y⦄
    ⦃g'' : Edge x'' x⦄ ⦃h : Edge x'' y⦄ (τ₁ : Edge.CompStruct f'' g h)
    (τ₂ : Edge.CompStruct g'' f h), IsPullbackSquare τ₁ τ₂ → D.HasCounit μ f''

open scoped Classical in
/-- `μ_f^{(k-2)}`, by induction on `k`: at `k = 0` defined iff `f` is an equivalence, as the
inverse of `φ_f`; at `k + 1` defined iff (∗) holds, as the unit with counit `ν_f^{(k-1)}`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 4.1.8.
Catalogue: ht-con-the-ambidexterity-natural-transformations-f-n-and-f-n-1. -/
noncomputable def unitAux : ℕ → D.UnitFamily
  | 0 => fun _ _ f => if h : Nonempty (Edge.InvStruct f) then
      haveI := D.isIso_counit f h; some (inv (D.adj f).adj.counit) else none
  | k + 1 => fun _ _ f => if h : D.IsAmbiStep (unitAux k) f then
      some (Classical.choose (Classical.choose_spec h.1).2).unit else none

/-- `ν_f^{(k-1)}`, defined iff the diagonal of `f` is `(k-2)`-ambidextrous.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 4.1.8.
Catalogue: ht-con-the-ambidexterity-natural-transformations-f-n-and-f-n-1. -/
noncomputable def counitAux (k : ℕ) {x y : X _⦋0⦌} (f : Edge x y) :
    Option ((D.adj f).push ≫ (D.adj f).pull ⟶ 𝟙 _) :=
  (D.unitAux k (D.kernelPair f).diag).map (D.counitOfDiag f)

/-- `f` is *weakly `n`-ambidextrous* (`n ≥ -1`): its diagonal is `(n-1)`-ambidextrous.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 4.1.8.
Catalogue: ht-def-weakly-n-ambidextrous-morphism. -/
def IsWeaklyNAmbidextrous (n : ℤ) {x y : X _⦋0⦌} (f : Edge x y) : Prop :=
  -1 ≤ n ∧ (D.counitAux (n + 1).toNat f).isSome

/-- `f` is *weakly ambidextrous*: weakly `n`-ambidextrous for some `n ≥ -1`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Definition 4.1.11.
Catalogue: ht-def-weakly-ambidextrous-morphism. -/
def IsWeaklyAmbidextrous {x y : X _⦋0⦌} (f : Edge x y) : Prop :=
  ∃ n, D.IsWeaklyNAmbidextrous n f

/-- `ν_f : f^* f_! ⟶ id` of a weakly ambidextrous `f`, at the least admissible `n`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Definition 4.1.11.
Catalogue: ht-def-weakly-ambidextrous-morphism. -/
noncomputable def nu {x y : X _⦋0⦌} (f : Edge x y) (hf : D.IsWeaklyAmbidextrous f) :
    (D.adj f).push ≫ (D.adj f).pull ⟶ 𝟙 _ :=
  have h : ∃ k, (D.counitAux k f).isSome := ⟨_, hf.choose_spec.2⟩
  (D.counitAux (Nat.find h) f).get (Nat.find_spec h)

end BaseChangeData

/-- *Base-change data* of a Beck–Chevalley fibration `q : C ⟶ X` over an ∞-category `X` that admits
pullbacks: a choice of `f_! ⊣ f^*` and of a kernel pair for every edge `f` of `X`, with the comparisons
`h^* ≅ f^* g^*` and `id^* ≅ id` that these functors determine (`SSet.BaseChangeData q`).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 4.1.8.
Catalogue: ht-def-n-ambidextrous-morphism. -/
structure BaseChange (q : C ⟶ X) [InnerFibration q] extends BaseChangeData q where
  quasicategory : Quasicategory X
  /-- `X` admits pullbacks. -/
  exists_isPullbackSquare ⦃x y'' y : X _⦋0⦌⦄ (f : Edge x y) (g : Edge y'' y) :
    ∃ (x'' : X _⦋0⦌) (f'' : Edge x'' y'') (g'' : Edge x'' x) (h : Edge x'' y)
      (τ₁ : Edge.CompStruct f'' g h) (τ₂ : Edge.CompStruct g'' f h), IsPullbackSquare τ₁ τ₂

namespace BaseChange

variable {q : C ⟶ X} [InnerFibration q] (D : BaseChange q)

/-- `f` is *`n`-ambidextrous* (`n ≥ -2`).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 4.1.8.
Catalogue: ht-def-n-ambidextrous-morphism. -/
def IsNAmbidextrous (n : ℤ) {x y : X _⦋0⦌} (f : Edge x y) : Prop :=
  -2 ≤ n ∧ (D.unitAux (n + 2).toNat f).isSome

/-- `f` is *ambidextrous*: `n`-ambidextrous for some `n ≥ -2`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Definition 4.1.11.
Catalogue: ht-def-ambidextrous-morphism. -/
def IsAmbidextrous {x y : X _⦋0⦌} (f : Edge x y) : Prop :=
  ∃ n, D.IsNAmbidextrous n f

/-- `μ_f : id ⟶ f_! f^*` of an ambidextrous `f`, at the least admissible `n`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Definition 4.1.11.
Catalogue: ht-def-ambidextrous-morphism. -/
noncomputable def mu {x y : X _⦋0⦌} (f : Edge x y) (hf : D.IsAmbidextrous f) :
    𝟙 _ ⟶ (D.adj f).pull ≫ (D.adj f).push :=
  have h : ∃ k, (D.unitAux k f).isSome := ⟨_, hf.choose_spec.2⟩
  (D.unitAux (Nat.find h) f).get (Nat.find_spec h)

/-- The *norm map* `Nm_f : f_! ⟶ f_*` of a weakly ambidextrous `f` with `f^* ⊣ f_*`: the image
of `ν_f` under `Map(f^* f_!, id) ≃ Map(f_!, f_*)`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 4.1.12.
Catalogue: ht-def-norm-map. -/
noncomputable def normMap {x y : X _⦋0⦌} (f : Edge x y) (hf : D.IsWeaklyAmbidextrous f)
    {fStar : fiberQCat q x ⟶ fiberQCat q y} (A : Bicategory.Adjunction (D.adj f).pull fStar) :
    (D.adj f).push ⟶ fStar :=
  A.homEquiv₂ (D.nu f hf) ≫ (λ_ fStar).hom

end BaseChange

/-- A 1-morphism `x ⟶ y` of the correspondence 2-category `Z`: a span `x ← m → y`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 4.2.5.
Catalogue: ht-con-the-correspondence-2-category-z-of-a-beck-chevalley-fibratio. -/
structure Correspondence (X : SSet.{u}) (x y : X _⦋0⦌) where
  apex : X _⦋0⦌
  left : Edge apex x
  right : Edge apex y

variable {q : C ⟶ X} [InnerFibration q]

/-- A 2-morphism `M ⟹ N` of `Z`: `u : p ⟶ m` ambidextrous, `v : p ⟶ n`, and 2-simplices making
`x ← p → y` factor through both spans.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 4.2.5.
Catalogue: ht-con-the-correspondence-2-category-z-of-a-beck-chevalley-fibratio. -/
structure Correspondence.Hom (D : BaseChange q) {x y : X _⦋0⦌} (M N : Correspondence X x y) :
    Type u where
  apex : X _⦋0⦌
  u : Edge apex M.apex
  v : Edge apex N.apex
  l : Edge apex x
  r : Edge apex y
  ul : Edge.CompStruct u M.left l
  vl : Edge.CompStruct v N.left l
  ur : Edge.CompStruct u M.right r
  vr : Edge.CompStruct v N.right r
  isAmbidextrous : D.IsAmbidextrous u

/-- `Θ` on 1-morphisms: the span `x ←f m →g y` goes to `g_! f^* : C_x ⟶ C_y`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 4.2.5.
Catalogue: ht-con-the-correspondence-2-category-z-of-a-beck-chevalley-fibratio. -/
noncomputable def Correspondence.theta (D : BaseChange q) {x y : X _⦋0⦌}
    (M : Correspondence X x y) : fiberQCat q x ⟶ fiberQCat q y :=
  (D.adj M.left).pull ≫ (D.adj M.right).push

/-- `Θ` on 2-morphisms: `g_! f^* ⟶ g_! u_! u^* f^*` (by `μ_u`) `≅ g''_! v_! v^* f''^*`
`⟶ g''_! f''^*` (by `φ_v`).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 4.2.5.
Catalogue: ht-con-the-correspondence-2-category-z-of-a-beck-chevalley-fibratio. -/
noncomputable def Correspondence.Hom.theta {D : BaseChange q} {x y : X _⦋0⦌}
    {M N : Correspondence X x y} (F : M.Hom D N) : M.theta D ⟶ N.theta D :=
  _ ◁ ((λ_ _).inv ≫ D.mu F.u F.isAmbidextrous ▷ _ ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫
    (D.comp F.ul).inv ▷ _ ≫ _ ◁ (D.pushComp F.ur).hom ≫ (D.comp F.vl).hom ▷ _ ≫
    _ ◁ (D.pushComp F.vr).inv ≫ (α_ _ _ _).hom ≫
    _ ◁ ((α_ _ _ _).inv ≫ (D.adj F.v).adj.counit ▷ _ ≫ (λ_ _).hom)

/-- *Composition data* for spans `x ← m → y` and `y ← n → z`: a pullback square
`τ₁ : N.left ∘ b = h`, `τ₂ : M.right ∘ a = h` with apex `p = m ×_y n`, and composite legs
`l = M.left ∘ a : p ⟶ x`, `r = N.right ∘ b : p ⟶ z`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 4.2.5.
Catalogue: ht-con-the-correspondence-2-category-z-of-a-beck-chevalley-fibratio. -/
structure Correspondence.CompData {x y z : X _⦋0⦌} (M : Correspondence X x y)
    (N : Correspondence X y z) where
  /-- The vertex `m ×_y n`. -/
  apex : X _⦋0⦌
  a : Edge apex M.apex
  b : Edge apex N.apex
  h : Edge apex y
  τ₁ : Edge.CompStruct b N.left h
  τ₂ : Edge.CompStruct a M.right h
  isPullback : IsPullbackSquare τ₁ τ₂
  l : Edge apex x
  r : Edge apex z
  al : Edge.CompStruct a M.left l
  br : Edge.CompStruct b N.right r

/-- Composition of 1-morphisms of `Z`: `x ← m → y` and `y ← n → z` compose to
`x ← m ×_y n → z`, along the chosen pullback square and composite legs of `σ`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 4.2.5.
Catalogue: ht-con-the-correspondence-2-category-z-of-a-beck-chevalley-fibratio. -/
def Correspondence.comp {x y z : X _⦋0⦌} (M : Correspondence X x y) (N : Correspondence X y z)
    (σ : M.CompData N) : Correspondence X x z :=
  ⟨σ.apex, σ.l, σ.r⟩

/-- `Θ` on a composite (item (c'')): `g_! f^* ≫ g'_! f'^* ≅ r_! l^*` for `M = (f, g)`,
`N = (f', g')`, through `BC[σ]⁻¹ : g_! ≫ f'^* ⟶ a^* ≫ b_!` (invertible since `σ` is a pullback
square), `f^* ≫ a^* ≅ l^*` and `b_! ≫ g'_! ≅ r_!`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 4.2.5.
Catalogue: ht-con-the-correspondence-2-category-z-of-a-beck-chevalley-fibratio. -/
noncomputable def Correspondence.thetaCompIso (D : BaseChange q) {x y z : X _⦋0⦌}
    (M : Correspondence X x y) (N : Correspondence X y z) (σ : M.CompData N) :
    M.theta D ≫ N.theta D ≅ (M.comp N σ).theta D :=
  haveI := D.isIso_beckChevalley σ.τ₁ σ.τ₂ σ.isPullback
  α_ _ _ _ ≪≫ whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
      whiskerRightIso (asIso ((mateEquiv (D.adj M.right).adj (D.adj σ.b).adj).symm
        ((D.comp σ.τ₂).inv ≫ (D.comp σ.τ₁).hom))).symm _ ≪≫ α_ _ _ _) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (D.comp σ.al).symm _ ≪≫ whiskerLeftIso _ (D.pushComp σ.br)

end SSet
