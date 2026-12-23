import Canon.AlgebraicTopology.Operad.Basic
import Canon.AlgebraicTopology.Operad.Augmentation
import Canon.AlgebraicTopology.ModelCategory.Equivariant.Family
import Canon.GroupTheory.Perfect
import Mathlib.CategoryTheory.Action

universe u v w

open scoped BigOperators
open CategoryTheory

/-- A *non-Σ `G`-operad*: `G`-spaces `C(j)` (`C(0)` a point), a `G`-fixed unit `1 ∈ C(1)` and
continuous `G`-maps `γ : C(k) × C(j₁) × ⋯ × C(jₖ) → C(j₁ + ⋯ + jₖ)`, unital and associative, with no
`Σⱼ`-actions and no equivariance law (the arities are matched through `cast`).
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, p. 367-368, prose.
Catalogue: ht-def-non-symmetric-operad-2. -/
structure NonSigmaGOperad (G : Type v) [Group G] [TopologicalSpace G] extends NonSigmaOperad.{u}
    where
  /-- `C(0)` is a single point. -/
  [uniqueZero : Unique (ops 0)]
  /-- The action of `G` on `C(j)`. -/
  [action : ∀ n, MulAction G (ops n)]
  continuous_smul : ∀ n, Continuous fun p : G × ops n ↦ p.1 • p.2
  smul_one : ∀ g : G, g • one = one
  smul_comp : ∀ (g : G) {k : ℕ} (js : Fin k → ℕ) (c : ops k) (d : ∀ i, ops (js i)),
    g • comp js c d = comp js (g • c) fun i ↦ g • d i

attribute [instance] NonSigmaGOperad.uniqueZero NonSigmaGOperad.action

namespace GOperad

variable {G : Type v} [Group G] [TopologicalSpace G] {H : Subgroup G}

/-- The space `F_H(G, O(n))` of `H`-maps `G → O(n)`, `H` acting on `G` by left multiplication;
for `G` discrete every such map is continuous, and the subspace topology of the product is the
compact-open topology.
See more: Blumberg–Hill, Operadic multiplications in equivariant spectra, norms, and transfers,
Definition 6.14.
Catalogue: ht-def-coinduction-of-an-operad. -/
abbrev CoindOps (O : GOperad.{u} H) (n : ℕ) : Type (max u v) :=
  {f : G → O.ops n // ∀ (h : H) (x : G), f (h * x) = h • f x}

variable (O : GOperad.{u} H)

/-- `G` acts on `F_H(G, O(n))` by right translation of the argument, `(g • f)(x) = f(x g)`.
See more: Blumberg–Hill, Operadic multiplications in equivariant spectra, norms, and transfers,
Definition 6.14.
Catalogue: ht-def-coinduction-of-an-operad. -/
instance CoindOps.instMulAction (n : ℕ) : MulAction G (O.CoindOps n) where
  smul g f := ⟨fun x ↦ f.1 (x * g), fun h x ↦ by
    show f.1 (h * x * g) = h • f.1 (x * g); rw [mul_assoc, f.2]⟩
  one_smul f := Subtype.ext <| funext fun x ↦ congrArg f.1 (mul_one x)
  mul_smul g₁ g₂ f := Subtype.ext <| funext fun x ↦ congrArg f.1 (mul_assoc x g₁ g₂).symm

/-- The *coinduced operad* `N_H^G O = F_H(G, O)` of an `H`-operad `O`, `H ≤ G`, `G` discrete:
levelwise `F_H(G, O(n))`, `Σₙ` acting on the values, `G` by right translation, the unit the
constant map at `1` and `γ` computed pointwise (induced by the diagonal of `G`).
See more: Blumberg–Hill, Operadic multiplications in equivariant spectra, norms, and transfers,
Definition 6.14.
Catalogue: ht-def-coinduction-of-an-operad. -/
def coind [DiscreteTopology G] : GOperad.{max u v} G where
  ops := O.CoindOps
  uniqueZero := { default := ⟨fun _ ↦ default, fun _ _ ↦ Subsingleton.elim _ _⟩
                  uniq := fun f ↦ Subtype.ext <| funext fun _ ↦ Subsingleton.elim _ _ }
  one := ⟨fun _ ↦ O.one, fun h _ ↦ (O.smul_one h).symm⟩
  relabel e f := ⟨fun x ↦ O.relabel e (f.1 x), fun h x ↦ by
    show O.relabel e (f.1 (h * x)) = h • O.relabel e (f.1 x); rw [f.2, O.smul_relabel]⟩
  comp js f d := ⟨fun x ↦ O.comp js (f.1 x) fun i ↦ (d i).1 x, fun h x ↦ by
    simp only [f.2, (d _).2, O.smul_comp]⟩
  continuous_relabel e := Continuous.subtype_mk (continuous_pi fun x ↦
    (O.continuous_relabel e).comp ((continuous_apply x).comp continuous_subtype_val)) _
  continuous_comp js := Continuous.subtype_mk (continuous_pi fun x ↦ (O.continuous_comp js).comp
    (((continuous_apply x).comp (continuous_subtype_val.comp continuous_fst)).prodMk
      (continuous_pi fun i ↦ (continuous_apply x).comp
        (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))))) _
  relabel_refl _ := Subtype.ext <| funext fun _ ↦ O.relabel_refl _
  relabel_trans e f _ := Subtype.ext <| funext fun _ ↦ O.relabel_trans e f _
  one_comp _ := Subtype.ext <| funext fun _ ↦ O.one_comp _
  comp_one _ := Subtype.ext <| funext fun _ ↦ O.comp_one _
  comp_assoc js ls _ _ _ := Subtype.ext <| funext fun _ ↦ O.comp_assoc js ls _ _ _
  comp_relabel_left e js _ _ := Subtype.ext <| funext fun _ ↦ O.comp_relabel_left e js _ _
  comp_relabel_right js js' τ _ _ :=
    Subtype.ext <| funext fun _ ↦ O.comp_relabel_right js js' τ _ _
  continuous_smul _ := continuous_prod_of_discrete_left.2 fun g ↦ continuous_induced_rng.2 <|
    continuous_pi fun x ↦ (continuous_apply (x * g)).comp continuous_subtype_val
  smul_one _ := rfl
  smul_relabel _ _ _ _ _ := rfl
  smul_comp _ _ _ _ _ := rfl

end GOperad

namespace CategoryTheory.ActionCategory

variable {G : Type v} [Group G] {T : Type u} [MulAction G T]

/-- The arrow `t ⟶ g • t` of the action groupoid of `T` labelled by `g`.
See more: Blumberg–Hill, Operadic multiplications in equivariant spectra, norms, and transfers,
p. 15, prose (preceding Corollary 4.13).
Catalogue: ht-con-disjoint-union-of-sets-indexed-by-a-g-set. -/
def homSmul (t : T) (g : G) : @Quiver.Hom (ActionCategory G T) _ t (g • t :) :=
  Subtype.mk g rfl

/-- The disjoint union `⊔_{t ∈ T} S_t` of a compatible family of `Stab(t)`-sets, for a `G`-set
`T`, the family being a functor `S` on the action groupoid of `T` (`S_t` a `Stab(t)`-set
through the loops at `t`, the arrows `t ⟶ g • t` the compatible bijections `S_t ≅ S_{g t}`).
It is the sigma type of the `S_t` over `t : T`.
See more: Blumberg–Hill, Operadic multiplications in equivariant spectra, norms, and transfers,
p. 15, prose (preceding Corollary 4.13).
Catalogue: ht-con-disjoint-union-of-sets-indexed-by-a-g-set. -/
def IndexedSigma (S : ActionCategory G T ⥤ Type w) : Type (max u w) :=
  Σ t : T, S.obj (t : ActionCategory G T)

/-- `G` acts on `⊔_{t ∈ T} S_t` by `g • (t, x) = (g • t, S(g : t ⟶ g • t) x)`.
See more: Blumberg–Hill, Operadic multiplications in equivariant spectra, norms, and transfers,
p. 15, prose (preceding Corollary 4.13).
Catalogue: ht-con-disjoint-union-of-sets-indexed-by-a-g-set. -/
instance IndexedSigma.instMulAction (S : ActionCategory G T ⥤ Type w) :
    MulAction G (IndexedSigma S) :=
  have key : ∀ {t a b : T} (hab : a = b) (f : @Quiver.Hom (ActionCategory G T) _ t a)
      (f' : @Quiver.Hom (ActionCategory G T) _ t b), f.val = f'.val →
      ∀ x, S.map f x ≍ S.map f' x := by
    intro t a b hab f f' hf x
    subst hab
    rw [CategoryOfElements.ext _ f f' hf]
  { smul := fun g p ↦ ⟨g • p.1, S.map (homSmul p.1 g) p.2⟩
    one_smul := fun ⟨t, x⟩ ↦ Sigma.ext (one_smul G t)
      ((key (one_smul G t) (homSmul t 1) (𝟙 _) rfl x).trans (heq_of_eq (S.map_id_apply _ x)))
    mul_smul := fun g₁ g₂ ⟨t, x⟩ ↦ Sigma.ext (mul_smul g₁ g₂ t)
      ((key (mul_smul g₁ g₂ t) (homSmul t (g₁ * g₂)) (homSmul t g₂ ≫ homSmul (g₂ • t) g₁) rfl
        x).trans (heq_of_eq (S.map_comp_apply _ _ x))) }

end CategoryTheory.ActionCategory
