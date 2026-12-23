import Canon.AlgebraicTopology.HomotopyColimit.Basic
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.CategoryTheory.SingleObj

universe u

open CategoryTheory

/-- The objects of `I_ω`: the finite sets `(n) = {1, …, n}` for `n ≥ 0`, and `ω = {1, 2, 3, …}`.
This is Dugger's `I_ω` (the sets `(n)` for `n ≥ 1`, together with `ω`) with Schwede's `0 = ∅`
adjoined. This departs from Dugger: `(0)` is kept for Schwede's `I`-functors. Dugger's `I_ω` is
the full subcategory `DuggerIOmega` (`FinInjOmega.IsDugger`).
See more: Dugger, A primer on homotopy colimits, pp. 100–101, prose, where `I_ω` is described with
objects the sets `(n)`, `n ≥ 1`, and `ω`.
See more: Schwede, Symmetric spectra: `I` with `n ≥ 0`.
Catalogue: ht-def-the-category-i-of-finite-sets-and-monomorphisms. -/
inductive FinInjOmega : Type
  /-- The finite set `(n)`, modelled by `Fin n`. -/
  | fin (n : ℕ) : FinInjOmega
  /-- The countable set `ω`, modelled by `ℕ`. -/
  | omega : FinInjOmega

namespace FinInjOmega

/-- The underlying set of an object of `I_ω`: `Fin n` for `(n)`, `ℕ` for `ω`.
See more: Dugger, A primer on homotopy colimits, p. 101, prose.
Catalogue: ht-def-the-category-i-of-finite-sets-and-monomorphisms. -/
def carrier : FinInjOmega → Type
  | fin n => Fin n
  | omega => ℕ

/-- `I_ω` is the subcategory of `Set` on these objects whose morphisms are the monomorphisms,
i.e. the injective maps.
See more: Dugger, A primer on homotopy colimits, p. 101, prose.
Catalogue: ht-def-the-category-i-of-finite-sets-and-monomorphisms. -/
instance : Category FinInjOmega where
  Hom a b := a.carrier ↪ b.carrier
  id _ := Function.Embedding.refl _
  comp f g := f.trans g
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Dugger's objects among those of `I_ω`: the sets `(n)` with `n ≥ 1`, and `ω`; `(0) = ∅` is
added in this library after Schwede and is left out.
See more: Dugger, A primer on homotopy colimits, pp. 100–101, prose, where the objects of `I_ω` are
the sets `(n)` with `n ≥ 1` together with `ω`.
Catalogue: ht-def-the-category-i-of-finite-sets-and-monomorphisms. -/
def IsDugger : FinInjOmega → Prop
  | fin n => 0 < n
  | omega => True

end FinInjOmega

/-- Dugger's `I_ω`: the full subcategory of `FinInjOmega` on the objects `(n)`, `n ≥ 1`, and `ω`,
with all injective maps between them. It sits in this library's `I_ω` by `ObjectProperty.ι`.
See more: Dugger, A primer on homotopy colimits, p. 101, prose, where `I_ω` has these objects and
the injections between them as morphisms.
Catalogue: ht-def-the-category-i-of-finite-sets-and-monomorphisms. -/
abbrev DuggerIOmega : Type := ObjectProperty.FullSubcategory FinInjOmega.IsDugger

/-- The inclusion `j : I ↪ I_ω`, `(n) ↦ (n)`, an injection to itself.
See more: Dugger, A primer on homotopy colimits, p. 101, prose.
Catalogue: ht-con-inclusion-j-i-i. -/
def FinInj.toFinInjOmega : FinInj ⥤ FinInjOmega where
  obj a := .fin a.n
  map {a b} σ := show Fin a.n ↪ Fin b.n from σ
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The inclusion `j : I ↪ I_ω` into Dugger's `I_ω`, `(n) ↦ (n)`; composed with the inclusion
`DuggerIOmega ⥤ FinInjOmega` it is `FinInj.toFinInjOmega`.
See more: Dugger, A primer on homotopy colimits, p. 101, prose.
Catalogue: ht-con-inclusion-j-i-i. -/
def FinInj.toDuggerIOmega : FinInj ⥤ DuggerIOmega :=
  ObjectProperty.lift _ FinInj.toFinInjOmega fun a ↦ a.pos

/-- The submonoid of `Function.End α` (composition, `f * g = f ∘ g`) of injective self-maps.
See more: Dugger, A primer on homotopy colimits, p. 101, prose.
See more: Schwede, Symmetric spectra, Definition 8.1.
Catalogue: ht-def-the-monoid-m-of-injective-self-maps-of-and-its-action-on-x. -/
def Function.End.injectiveSubmonoid (α : Type*) : Submonoid (Function.End α) where
  carrier := {f | Function.Injective (f : α → α)}
  one_mem' := Function.injective_id
  mul_mem' hf hg := Function.Injective.comp hf hg

/-- The injection monoid `M` of injective self-maps of `ω`, a submonoid of the endomorphisms of
`ω` under composition.
See more: Dugger, A primer on homotopy colimits, p. 101, prose.
See more: Schwede, Symmetric spectra, Definition 8.1.
Catalogue: ht-def-the-monoid-m-of-injective-self-maps-of-and-its-action-on-x. -/
abbrev InjectionMonoid : Type := Function.End.injectiveSubmonoid ℕ

namespace InjectionMonoid

/-- An element of `M` as an embedding `ω ↪ ω`.
See more: Dugger, A primer on homotopy colimits, p. 101, prose.
See more: Schwede, Symmetric spectra, Definition 8.1.
Catalogue: ht-def-the-monoid-m-of-injective-self-maps-of-and-its-action-on-x. -/
def toEmbedding (α : InjectionMonoid) : ℕ ↪ ℕ := ⟨α.1, α.2⟩

/-- The inclusion of permutations of `ω` into `M` (so `Σ_∞ ⊆ Perm ω ⊆ M`).
See more: Dugger, A primer on homotopy colimits, p. 101, prose.
See more: Schwede, Symmetric spectra, Definition 8.1.
Catalogue: ht-def-the-monoid-m-of-injective-self-maps-of-and-its-action-on-x. -/
def ofPerm : Equiv.Perm ℕ →* InjectionMonoid where
  toFun σ := ⟨(σ : ℕ → ℕ), σ.injective⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The inclusion `i : BM → I_ω`: the object goes to `ω`, `α ∈ M` to the self-map `α` of `ω`.
See more: Dugger, A primer on homotopy colimits, p. 101, prose.
Catalogue: ht-con-inclusion-i-bm-i. -/
def toFinInjOmega : SingleObj InjectionMonoid ⥤ FinInjOmega where
  obj _ := .omega
  map α := show ℕ ↪ ℕ from toEmbedding α
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The inclusion `i : BM → I_ω` into Dugger's `I_ω`: the object goes to `ω`; composed with the
inclusion `DuggerIOmega ⥤ FinInjOmega` it is `InjectionMonoid.toFinInjOmega`.
See more: Dugger, A primer on homotopy colimits, p. 101, prose.
Catalogue: ht-con-inclusion-i-bm-i. -/
def toDuggerIOmega : SingleObj InjectionMonoid ⥤ DuggerIOmega :=
  ObjectProperty.lift _ toFinInjOmega fun _ ↦ trivial

end InjectionMonoid

namespace PointedTopCat

variable (X : PointedTopCat.{u})

/-- The underlying set of `X^∞ = colim_n Xⁿ`: sequences in `X` that are eventually `*`.
See more: Dugger, A primer on homotopy colimits, p. 101, prose.
See more: Schwede, Symmetric spectra, Definition 8.1.
Catalogue: ht-def-the-monoid-m-of-injective-self-maps-of-and-its-action-on-x. -/
def InfinitePower : Type u := {x : ℕ → X.right // ∃ n, ∀ i, n ≤ i → x i = X.pt}

/-- The canonical maps `Xⁿ → X^∞`, `(x₁, …, xₙ) ↦ (x₁, …, xₙ, *, *, …)`, jointly.
See more: Dugger, A primer on homotopy colimits, p. 101, prose.
See more: Schwede, Symmetric spectra, Definition 8.1.
Catalogue: ht-def-the-monoid-m-of-injective-self-maps-of-and-its-action-on-x. -/
def InfinitePower.incl (p : Σ n, Fin n → X.right) : X.InfinitePower :=
  ⟨fun i ↦ if h : i < p.1 then p.2 ⟨i, h⟩ else X.pt, p.1, fun _ hi ↦ dif_neg (not_lt.2 hi)⟩

/-- `X^∞` carries the colimit topology: final for the maps `Xⁿ → X^∞`.
See more: Dugger, A primer on homotopy colimits, p. 101, prose.
See more: Schwede, Symmetric spectra, Definition 8.1.
Catalogue: ht-def-the-monoid-m-of-injective-self-maps-of-and-its-action-on-x. -/
instance : TopologicalSpace X.InfinitePower :=
  TopologicalSpace.coinduced (InfinitePower.incl X) inferInstance

/-- `α ∈ M` acts on `X^∞` by moving coordinate `i` to `α(i)`, with `*` off the image of `α`.
See more: Dugger, A primer on homotopy colimits, p. 101, prose.
See more: Schwede, Symmetric spectra, Definition 8.1.
Catalogue: ht-def-the-monoid-m-of-injective-self-maps-of-and-its-action-on-x. -/
noncomputable def InfinitePower.act (α : InjectionMonoid) (x : X.InfinitePower) :
    X.InfinitePower :=
  ⟨Function.extend α.1 x.1 (fun _ ↦ X.pt), by
    obtain ⟨n, hn⟩ := x.2
    refine ⟨(Finset.range n).sup α.1 + 1, fun j hj ↦ ?_⟩
    by_cases h : ∃ i, α.1 i = j
    · obtain ⟨i, rfl⟩ := h
      rw [(show Function.Injective α.1 from α.2).extend_apply]
      refine hn i (not_lt.1 fun hi ↦ ?_)
      have := Finset.le_sup (f := α.1) (Finset.mem_range.2 hi)
      omega
    · exact Function.extend_apply' _ _ _ h⟩

/-- The natural action of `M` on `X^∞`, extending the permutation action of `Σ_∞`.
See more: Dugger, A primer on homotopy colimits, p. 101, prose.
See more: Schwede, Symmetric spectra, Definition 8.1.
Catalogue: ht-def-the-monoid-m-of-injective-self-maps-of-and-its-action-on-x. -/
noncomputable def infinitePowerAction : Action TopCat.{u} InjectionMonoid where
  V := TopCat.of X.InfinitePower
  ρ :=
    { toFun := fun α ↦ TopCat.ofHom ⟨InfinitePower.act X α, by
        have hα : Function.Injective α.1 := α.2
        let N : ℕ → ℕ := fun n ↦ (Finset.range n).sup α.1 + 1
        let g : (Σ n, Fin n → X.right) → (Σ n, Fin n → X.right) := fun p ↦
          ⟨N p.1, fun k ↦ Function.extend α.1 (InfinitePower.incl X p).1 (fun _ ↦ X.pt) k⟩
        have hg : InfinitePower.act X α ∘ InfinitePower.incl X = InfinitePower.incl X ∘ g := by
          funext p
          refine Subtype.ext (funext fun j ↦ ?_)
          change _ = dite _ _ _
          split_ifs with hj
          · rfl
          show Function.extend α.1 (InfinitePower.incl X p).1 (fun _ ↦ X.pt) j = X.pt
          by_cases h : ∃ i, α.1 i = j
          · obtain ⟨i, rfl⟩ := h
            have hi : ¬ i < p.1 := fun hi ↦ by
              have := Finset.le_sup (f := α.1) (Finset.mem_range.2 hi)
              exact hj (Nat.lt_succ_of_le this)
            rw [hα.extend_apply]
            exact dif_neg hi
          · exact Function.extend_apply' _ _ _ h
        refine continuous_coinduced_dom.2 (hg ▸ continuous_coinduced_rng.comp
          (continuous_sigma fun n ↦ ?_))
        show Continuous fun y : Fin n → X.right ↦ (⟨N n, fun k ↦ Function.extend α.1
          (InfinitePower.incl X ⟨n, y⟩).1 (fun _ ↦ X.pt) k⟩ : Σ m, Fin m → X.right)
        refine continuous_sigmaMk.comp (continuous_pi fun k ↦ ?_)
        by_cases h : ∃ i, α.1 i = k
        · obtain ⟨i, hi⟩ := h
          rw [← hi]
          by_cases hn : i < n
          · exact (continuous_apply (A := fun _ : Fin n ↦ X.right) ⟨i, hn⟩).congr fun y ↦
              ((hα.extend_apply _ _ i).trans (dif_pos hn)).symm
          · exact continuous_const.congr fun y ↦ ((hα.extend_apply _ _ i).trans (dif_neg hn)).symm
        · exact continuous_const.congr fun y ↦ (Function.extend_apply' _ _ _ h).symm⟩
      map_one' := TopCat.ext fun x ↦ Subtype.ext (funext fun j ↦
        show Function.extend (1 : Function.End ℕ) x.1 (fun _ ↦ X.pt) j = x.1 j from
          Function.injective_id.extend_apply x.1 _ j)
      map_mul' α β := TopCat.ext fun x ↦
        Subtype.ext (Function.Injective.extend_comp (f₁₂ := β.1) (f₂₃ := α.1)
          β.2 α.2 x.1 (fun _ ↦ X.pt)) }

end PointedTopCat
