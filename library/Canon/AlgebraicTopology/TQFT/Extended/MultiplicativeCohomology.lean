import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal
import Mathlib.CategoryTheory.Category.Pointed
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Homotopy.HomotopyGroup

open CategoryTheory Limits unitInterval

noncomputable section

universe u

/-- Segal's `Γ^op`: the pointed sets `⟨l⟩ = Option (Fin l)` based at `none`, pointed maps. -/
local notation "Γᵒᵖ" => InducedCategory Pointed fun l : ℕ => Pointed.of (none : Option (Fin l))

namespace DeltaGenerated

variable {J : Type*} [Category J]

/-- The space of lifts `t : D → K` of `f : D → C` through `q : K → C` (diagrams of spaces): the
maps with `t ≫ q = f`, as a subspace of `∏ⱼ C(D_j, K_j)` with the compact-open topology.
See more: Lurie, On the classification of topological field theories, Remark 3.5.12.
Catalogue: qt-def-cohomology-of-an-n-category-in-degrees-below-n. -/
def LiftSpace {C D K : J ⥤ DeltaGenerated.{u}} (q : K ⟶ C) (f : D ⟶ C) : Type _ :=
  {t : D ⟶ K // t ≫ q = f}

/-- The topology of `LiftSpace`, induced from `∏ⱼ C(D_j, K_j)`.
See more: Lurie, On the classification of topological field theories, Remark 3.5.12.
Catalogue: qt-def-cohomology-of-an-n-category-in-degrees-below-n. -/
instance {C D K : J ⥤ DeltaGenerated.{u}} (q : K ⟶ C) (f : D ⟶ C) :
    TopologicalSpace (LiftSpace q f) :=
  TopologicalSpace.induced (fun t j => (t.1.app j).hom.hom) inferInstance

/-- The space of strict sections of `q : K → C` (the lifts of `𝟙 C`): the natural transformations
`t` with `t ≫ q = 𝟙 C`, with the topology of `LiftSpace`. Not claimed: that its points up to paths
are the isomorphism classes of sections of `q : K(A, m) → C`; strict sections need not compute
them (for `C` not cofibrant, or `q` not fibrant, they depend on the model).
See more: Lurie, On the classification of topological field theories, Remark 3.5.12 (auxiliary;
the printed notion is `DerivedSectionSpace`).
Catalogue: qt-def-cohomology-of-an-n-category-in-degrees-below-n. -/
abbrev SectionSpace {C K : J ⥤ DeltaGenerated.{u}} (q : K ⟶ C) : Type _ := LiftSpace q (𝟙 C)

/-- The homotopy fibre over `s₀ ∘ f` of restriction along `f : D → C`, from strict sections of
`q` to strict lifts of `f`: pairs of a section `s` and a path of lifts from `s ∘ f` to `s₀ ∘ f`.
See more: Lurie, On the classification of topological field theories, Remark 3.5.20.
Catalogue: qt-def-relative-multiplicative-cohomology-of-a-symmetric-monoidal-f. -/
abbrev RelativeSectionSpace {C D K : J ⥤ DeltaGenerated.{u}} (q : K ⟶ C) (f : D ⟶ C)
    (s₀ : SectionSpace q) : Type _ :=
  {p : SectionSpace q × C(I, LiftSpace q f) // (p.2 0).1 = f ≫ p.1.1 ∧ (p.2 1).1 = f ≫ s₀.1}

/-- The base point `(s₀, constant path at s₀ ∘ f)` of the relative section space.
See more: Lurie, On the classification of topological field theories, Remark 3.5.20.
Catalogue: qt-def-relative-multiplicative-cohomology-of-a-symmetric-monoidal-f. -/
def RelativeSectionSpace.base {C D K : J ⥤ DeltaGenerated.{u}} (q : K ⟶ C) (f : D ⟶ C)
    (s₀ : SectionSpace q) : RelativeSectionSpace q f s₀ :=
  ⟨(s₀, ContinuousMap.const I ⟨f ≫ s₀.1, by rw [Category.assoc, s₀.2, Category.comp_id]⟩),
    rfl, rfl⟩

/-- The levelwise homotopy pullback `X ×ʰ_Z Y` of `f : X → Z` and `g : Y → Z`: at `j`, the
homotopy pullback `ContinuousMap.HomotopyPullback f_j g_j` of spaces (triples `(γ, x, y)` with `γ` a
path in `Z_j` from `f x` to `g y`), made Delta-generated.
See more: Lurie, On the classification of topological field theories, Definition 3.5.15.
Catalogue: qt-def-small-extension-of-an-infinity-n-category-determined-by-a-co. -/
def homotopyPullback {X Y Z : J ⥤ DeltaGenerated.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) :
    J ⥤ DeltaGenerated.{u} :=
  ({ obj := fun j => TopCat.of (ContinuousMap.HomotopyPullback (f.app j).hom.hom (g.app j).hom.hom)
     map := fun {j j'} h => TopCat.ofHom
      { toFun := fun p => ⟨((Z.map h).hom.hom.comp p.1.1, (X.map h).hom.hom p.1.2.1,
            (Y.map h).hom.hom p.1.2.2),
          by rw [ContinuousMap.comp_apply, p.2.1]
             exact (congrArg (fun φ : X.obj j ⟶ Z.obj j' => φ.hom.hom p.1.2.1)
               (f.naturality h)).symm,
          by rw [ContinuousMap.comp_apply, p.2.2]
             exact (congrArg (fun φ : Y.obj j ⟶ Z.obj j' => φ.hom.hom p.1.2.2)
               (g.naturality h)).symm⟩
        continuous_toFun := Continuous.subtype_mk (((ContinuousMap.continuous_postcomp _).comp
          (continuous_fst.comp continuous_subtype_val)).prodMk
          (((X.map h).hom.hom.continuous.comp
            (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))).prodMk
          ((Y.map h).hom.hom.continuous.comp
            (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))))) _ }
     map_id := fun j => by
      ext p : 1
      exact Subtype.ext (by
        simp only [CategoryTheory.Functor.map_id, ObjectProperty.FullSubcategory.id_hom,
          TopCat.hom_id, ContinuousMap.id_comp, ContinuousMap.id_apply, Prod.mk.eta,
          Subtype.coe_eta, ConcreteCategory.hom_ofHom, ContinuousMap.coe_mk])
     map_comp := fun h h' => by
      ext p : 1
      exact Subtype.ext (by
        simp only [Functor.map_comp, ObjectProperty.FullSubcategory.comp_hom, TopCat.hom_comp,
          ContinuousMap.comp_assoc, ContinuousMap.comp_apply, ConcreteCategory.hom_ofHom,
          ContinuousMap.coe_mk]) } : J ⥤ TopCat.{u}) ⋙
    TopCat.toDeltaGenerated

/-- The first projection `X ×ʰ_Z Y → X`, `(γ, x, y) ↦ x`. For the small extension
`Ĉ = smallExtension s s'` (`X = Y = C`) it is the canonical forgetful functor `Ĉ → C`.
See more: Lurie, On the classification of topological field theories, Definition 3.5.15.
Catalogue: qt-def-small-extension-of-an-infinity-n-category-determined-by-a-co. -/
def homotopyPullback.fst {X Y Z : J ⥤ DeltaGenerated.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) :
    homotopyPullback f g ⟶ X where
  app _ := ObjectProperty.homMk (TopCat.ofHom
    ⟨fun p => (Topology.WithGeneratedByTopology.equiv p).1.2.1,
      (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).comp
        Topology.WithGeneratedByTopology.continuous_equiv⟩)
  naturality _ _ _ := rfl

end DeltaGenerated

namespace CategoryTheory.NFoldSimplicialObject

open DeltaGenerated

variable {n : ℕ}

/-- The homotopy group `π_{n-m}`, `m < n`, of the space of strict sections of an arbitrary
`q : K → C`, based at an arbitrary section `s₀`. The printed `H^m(C; A)` is modelled, for
derived sections only, by the case `q : K(A, n) → C` of Definition 3.5.11 with `s₀` the zero
section; nothing here ties `q` or `s₀` to a local system `A` (the form with `q` and `s₀` read off
coefficient data is `Coefficients.LowDegreeCohomology`). Not claimed: that at `q : K(A, n) → C`
the strict sections compute the printed group (see `SectionSpace`), nor that the law of `instGroup`
is the one induced by `A × A → A`. The print has ⸤K(A, M )⸥.
See more: Lurie, On the classification of topological field theories, Remark 3.5.12 (auxiliary;
the printed notion is `EilenbergMacLane.DerivedLowDegreeCohomology`).
Catalogue: qt-def-cohomology-of-an-n-category-in-degrees-below-n. -/
def LowDegreeCohomology {C K : NFoldSimplicialObject n DeltaGenerated.{u}} (q : K ⟶ C)
    (s₀ : SectionSpace q) (m : ℕ) (_hm : m < n) : Type _ :=
  HomotopyGroup.Pi (n - m) (SectionSpace q) s₀

/-- The group law of `π_{n-m}`, `n - m ≥ 1`, on `LowDegreeCohomology q s₀ m hm`, for arbitrary `q`
and `s₀`; the printed group `H^m(C; A)` is modelled, for derived sections only, by the case
`q : K(A, n) → C`, `s₀` the zero section. Not claimed: that at `q : K(A, n) → C` the strict sections
compute the printed group (see `SectionSpace`), nor that this law is the one induced by `A × A → A`.
The print has ⸤K(A, M )⸥.
See more: Lurie, On the classification of topological field theories, Remark 3.5.12 (auxiliary;
the printed notion is `EilenbergMacLane.DerivedLowDegreeCohomology`).
Catalogue: qt-def-cohomology-of-an-n-category-in-degrees-below-n. -/
instance LowDegreeCohomology.instGroup {C K : NFoldSimplicialObject n DeltaGenerated.{u}}
    (q : K ⟶ C) (s₀ : SectionSpace q) (m : ℕ) (hm : m < n) :
    Group (LowDegreeCohomology q s₀ m hm) :=
  haveI : Nonempty (Fin (n - m)) := ⟨⟨0, by omega⟩⟩
  by unfold LowDegreeCohomology; infer_instance

/-- `LowDegreeCohomology q s₀ m hm` is abelian for `m + 2 ≤ n`: `π_{n-m}` with `n - m ≥ 2`, for
arbitrary `q` and `s₀`.
See more: Lurie, On the classification of topological field theories, Remark 3.5.12.
Catalogue: qt-def-cohomology-of-an-n-category-in-degrees-below-n. -/
instance LowDegreeCohomology.instCommGroup {C K : NFoldSimplicialObject n DeltaGenerated.{u}}
    (q : K ⟶ C) (s₀ : SectionSpace q) (m : ℕ) (hm : m < n) [Fact (m + 2 ≤ n)] :
    CommGroup (LowDegreeCohomology q s₀ m hm) :=
  haveI : Nontrivial (Fin (n - m)) :=
    Fin.nontrivial_iff_two_le.2 (by have := (Fact.out : m + 2 ≤ n); omega)
  by unfold LowDegreeCohomology; infer_instance

/-- A local system `A` on an (∞,n)-category `C`, through its Eilenberg–MacLane fibration in degree
`d`: the n-fold simplicial space of `K(A, d)`, the projection `q : K(A, d) → C` and a zero section;
the non-multiplicative analogue of `MultiplicativeCoefficients C d`. `q` is a levelwise Serre
fibration, and its fibres over every multi-index have trivial `π_i` for `i ≥ 1`, `i ≠ d`, and are
path-connected when `d ≥ 1`. 
tied to coefficient data (`Coefficients.LowDegreeCohomology`). It is narrower than
Definition 3.5.11: the fibres have degree `d` at every multi-index, not degree `d - 1` over
morphisms, so Lurie's `K(A, 1) → [1]` with `A_f = ℤ` is excluded. It is wider: there is no
complete-Segal clause, unlike `MultiplicativeCoefficients` (the codiscrete nerve of `S¹` over
the point passes in degree `1`), `π₁` of the fibres is not asked to be abelian for `d = 1`,
and every `d` is admitted, though the page asks `d ≥ n`. `K(A, d)` of Definition 3.5.11
(`InftyNCategory.EilenbergMacLane`) stands in a module that imports this one, so `q` is not
computed from it here.
See more: Lurie, On the classification of topological field theories, Remark 3.5.12.
Catalogue: qt-def-cohomology-of-an-n-category-in-degrees-below-n. -/
structure Coefficients (C : NFoldSimplicialObject n DeltaGenerated.{u}) (d : ℕ) where
  /-- The n-fold simplicial space of `K(A, d)`. -/
  total : NFoldSimplicialObject n DeltaGenerated.{u}
  /-- The projection `q : K(A, d) → C`. -/
  proj : total ⟶ C
  /-- The zero section `s₀ : C → K(A, d)`. -/
  zero : C ⟶ total
  /-- The zero section is a section of the projection. -/
  zero_proj : zero ≫ proj = 𝟙 C
  /-- `q` is a levelwise Serre fibration: at every multi-index `k`, the component `q_k` has the
  homotopy lifting property for every cube `Iᴺ`. -/
  fibration (k : Fin n → SimplexCategoryᵒᵖ) : DeltaGenerated.serreFibrations (proj.app k)
  /-- The fibres of `q` (at every multi-index) have trivial `π_i` at every base point for
  `i ≥ 1`, `i ≠ d`. -/
  fibre_homotopyGroup (k : Fin n → SimplexCategoryᵒᵖ) (x : C.obj k) (i : ℕ) (hi : 0 < i)
    (hid : i ≠ d) (y : {y : total.obj k // (proj.app k).hom.hom y = x}) :
    Subsingleton (HomotopyGroup.Pi i _ y)
  /-- In degree `d ≥ 1` the fibres of `q` are path-connected. -/
  fibre_pathConnected (hd : 1 ≤ d) (k : Fin n → SimplexCategoryᵒᵖ) (x : C.obj k) :
    PathConnectedSpace {y : total.obj k // (proj.app k).hom.hom y = x}

/-- The zero section `s₀` of the coefficients `E`, a point of the space of strict sections of `q`.
See more: Lurie, On the classification of topological field theories, Remark 3.5.12.
Catalogue: qt-def-cohomology-of-an-n-category-in-degrees-below-n. -/
def Coefficients.zeroSection {C : NFoldSimplicialObject n DeltaGenerated.{u}} {d : ℕ}
    (E : Coefficients C d) : SectionSpace E.proj :=
  ⟨E.zero, E.zero_proj⟩

/-- `H^m(C; A)` for `m < n`: the homotopy group `π_{n-m}` of the space of strict sections of the
projection `q : K(A, n) → C` of the coefficients `E` of degree `n`, based at the section given by
the zero section of `E`, which models the based space of sections used in the source (the
source prints ⸤K(A, M )⸥). `q` and `s₀` are read off `E`; the parametric
`LowDegreeCohomology` has both free. Not claimed: that the strict sections compute
the printed group (see `SectionSpace`).
See more: Lurie, On the classification of topological field theories, Remark 3.5.12.
Catalogue: qt-def-cohomology-of-an-n-category-in-degrees-below-n. -/
def Coefficients.LowDegreeCohomology {C : NFoldSimplicialObject n DeltaGenerated.{u}}
    (E : Coefficients C n) (m : ℕ) (_hm : m < n) : Type _ :=
  HomotopyGroup.Pi (n - m) (SectionSpace E.proj) E.zeroSection

/-- The constant local system `f^*A` on `C` (`f : C → *`), through its Eilenberg–MacLane
fibration `K(f^*A, m) = C × K(A, m) → C`, the pullback along `f` of `E = K(A, m) → *`; `E` is
the Eilenberg–MacLane space regarded as a constant n-fold simplicial space. This is the
underlying projection only: not claimed, that the strict sections of it give the classes
`H^m(|C|; A)` of Example 3.5.14.
See more: Lurie, On the classification of topological field theories, Example 3.5.14.
Catalogue: qt-def-constant-local-system. -/
def constantCoefficients (C : NFoldSimplicialObject n DeltaGenerated.{u})
    (E : DeltaGenerated.{u}) : Over C :=
  Over.mk (prod.fst : C ⨯ (Functor.const _).obj E ⟶ C)

/-- A multiplicative local system on a symmetric monoidal (∞,n)-category `C` (a Γ-object),
through its Eilenberg–MacLane fibration in degree `m`: the Γ-object of `K(A, m)`, a map of
Γ-objects `q : K(A, m) → C` and a zero section. `q` is a levelwise Serre fibration, so its strict
fibres are its homotopy fibres and are locally constant over `C` up to weak equivalence (without
this, a retraction with jumping fibres, such as `{(r, a) ∈ [0,∞) × ℤ/2 : r > 0 ∨ a = 0} → [0,∞)`,
would present no local system). `K(A, m)` is an (∞,n)-category wherever `C` is: `K(A, m)⟨l⟩` is a
complete n-fold Segal space whenever `C⟨l⟩` is (without this, the codiscrete nerve of `S¹` over
the point passes every other field in degree `1`, yet is equivalent to the point, and its
fibrewise `π₁ = ℤ` is not the `A` it presents). The fibres of `q` are required to be
Eilenberg–MacLane of degree `m` at every `⟨l⟩` and every multi-index: their homotopy groups
`π_i`, `i ≥ 1`, vanish for `i ≠ m`, they are path-connected when `m ≥ 1`, and their `π₁` is
abelian when `m = 1` (`A` is recovered as the fibrewise `π_m`). This is narrower than the
source: in Definition 3.5.11 only the fibres over objects have degree `m`, and the fibre over a
morphism `f : x → y` has degree `m` only when the transport `A_x ⊕ A_y → A_f` is onto (Lurie's
`K(A, 1) → [1]` with `A_f = ℤ` and `A_0 = A_1 = 0` has the discrete fibre `ℤ` over `f` and is
excluded). The narrowing keeps the constant local systems (Example 3.5.14, `K = C × K(A, m)`);
stating the source's degree `m - 1` condition on the source–target fibres needs `K(A, m)` of
Definition 3.5.11, not yet in the library. `K(A, m)` is special relative to `C`: the fibre over
`x ∈ C⟨l⟩` is weakly equivalent, through the collapse maps `δ_i : ⟨l⟩ → ⟨1⟩`, to the product of
the fibres over the `C(δ_i) x`. So the fibre of `K(A, m)⟨2⟩` over `x` is
`K(A_{x₀}, m) × K(A_{x₁}, m)`, and the fold map `⟨2⟩ → ⟨1⟩` gives `m : p₀^*A × p₁^*A → T^*A` up to
that weak equivalence. In degree `0` the fibres are discrete sets: `A_x` is recovered only as a
set, and its addition is not carried.
See more: Lurie, On the classification of topological field theories, Variant 3.5.13.
Catalogue: qt-def-multiplicative-local-system-on-a-symmetric-monoidal-n-catego. -/
structure MultiplicativeCoefficients (C : Γᵒᵖ ⥤ NFoldSimplicialObject n DeltaGenerated.{u})
    (m : ℕ) where
  /-- The Γ-object of `K(A, m)` with its induced symmetric monoidal structure. -/
  total : Γᵒᵖ ⥤ NFoldSimplicialObject n DeltaGenerated.{u}
  /-- The symmetric monoidal projection `q : K(A, m) → C`. -/
  proj : total ⟶ C
  /-- The symmetric monoidal zero section. -/
  zero : C ⟶ total
  /-- The zero section is a section of the projection. -/
  zero_proj : zero ≫ proj = 𝟙 C
  /-- `q` is a levelwise Serre fibration: at every `⟨l⟩` and multi-index `k`, the component
  `q⟨l⟩_k` has the homotopy lifting property for every cube `Iᴺ`. -/
  fibration (l : Γᵒᵖ) (k : Fin n → SimplexCategoryᵒᵖ) :
    DeltaGenerated.serreFibrations ((proj.app l).app k)
  /-- The fibres of `q` (at every `⟨l⟩` and multi-index) have trivial `π_i` at every base point
  for `i ≥ 1`, `i ≠ m`. -/
  fibre_homotopyGroup (l : Γᵒᵖ) (k : Fin n → SimplexCategoryᵒᵖ) (x : (C.obj l).obj k) (i : ℕ)
    (hi : 0 < i) (him : i ≠ m)
    (y : {y : (total.obj l).obj k // ((proj.app l).app k).hom.hom y = x}) :
    Subsingleton (HomotopyGroup.Pi i _ y)
  /-- In degree `m ≥ 1` the fibres of `q` are path-connected. -/
  fibre_pathConnected (hm : 1 ≤ m) (l : Γᵒᵖ) (k : Fin n → SimplexCategoryᵒᵖ)
    (x : (C.obj l).obj k) :
    PathConnectedSpace {y : (total.obj l).obj k // ((proj.app l).app k).hom.hom y = x}
  /-- In degree `m = 1` the fundamental groups of the fibres of `q` are abelian. -/
  fibre_comm (hm : m = 1) (l : Γᵒᵖ) (k : Fin n → SimplexCategoryᵒᵖ) (x : (C.obj l).obj k)
    (y : {y : (total.obj l).obj k // ((proj.app l).app k).hom.hom y = x})
    (a b : HomotopyGroup.Pi 1 _ y) : a * b = b * a
  /-- Relative specialness: for the collapse maps `δ_i : ⟨l⟩ → ⟨1⟩` (`i ↦ 1`, `j ↦ *` for
  `j ≠ i`), the map from the fibre of `q` over `x ∈ C⟨l⟩` to `∏_{i<l}` (the fibre over
  `C(δ_i) x`), with components `total(δ_i)`, is a weak homotopy equivalence; for `l = 0` the
  fibres over `C⟨0⟩` are weakly contractible. -/
  special (l : ℕ) (k : Fin n → SimplexCategoryᵒᵖ) (x : (C.obj (l : ℕ)).obj k) :
    DeltaGenerated.weakHomotopyEquivalences (TopCat.toDeltaGenerated.map (TopCat.ofHom
      (X := TopCat.of {y : (total.obj (l : ℕ)).obj k // ((proj.app (l : ℕ)).app k).hom.hom y = x})
      (Y := TopCat.of ((i : Fin l) → {y : (total.obj (1 : ℕ)).obj k //
        ((proj.app (1 : ℕ)).app k).hom.hom y = ((C.map (X := (l : ℕ)) (Y := (1 : ℕ))
          (InducedCategory.homMk ⟨fun x => x.bind fun j => if j = i then some 0 else none,
            rfl⟩)).app k).hom.hom x}))
      ⟨fun y i => ⟨((total.map (X := (l : ℕ)) (Y := (1 : ℕ)) (InducedCategory.homMk
          ⟨fun x => x.bind fun j => if j = i then some 0 else none, rfl⟩)).app k).hom.hom y.1,
        (congrArg (fun φ : (total.obj (l : ℕ)).obj k ⟶ (C.obj (1 : ℕ)).obj k => φ.hom.hom y.1)
          (congrArg (fun φ => NatTrans.app φ k) (proj.naturality _))).trans
          (congrArg _ y.2)⟩,
        continuous_pi fun _ => Continuous.subtype_mk (ContinuousMap.continuous _ |>.comp
          continuous_subtype_val) _⟩))
  /-- `K(A, m)` is an (∞,n)-category wherever `C` is: at every `⟨l⟩` with `C⟨l⟩` a complete
  n-fold Segal space, `K(A, m)⟨l⟩` is one. -/
  complete (l : Γᵒᵖ) : (C.obj l).IsCompleteSegalSpace → (total.obj l).IsCompleteSegalSpace

namespace MultiplicativeCoefficients

variable {C : Γᵒᵖ ⥤ NFoldSimplicialObject n DeltaGenerated.{u}} {m : ℕ}
  (M : MultiplicativeCoefficients C m)

/-- The zero section, a point of the space of symmetric monoidal sections of `q`.
See more: Lurie, On the classification of topological field theories, Variant 3.5.13.
Catalogue: qt-def-multiplicative-local-system-on-a-symmetric-monoidal-n-catego. -/
def zeroSection : SectionSpace (Functor.uncurry.map M.proj) :=
  ⟨Functor.uncurry.map M.zero, by rw [← Functor.map_comp, M.zero_proj, Functor.map_id]⟩

/-- `H^m_⊗(C; A)`: path components of the space of strict symmetric monoidal sections of
`q : K(A, m) → C`. Not claimed: that these are the isomorphism classes of sections of the source.
See more: Lurie, On the classification of topological field theories, Variant 3.5.13 (auxiliary;
the printed notion is `DerivedMultiplicativeCohomology`).
Catalogue: qt-def-multiplicative-cohomology-h-m-c-a-of-a-symmetric-monoidal-n. -/
def MultiplicativeCohomology : Type _ :=
  ZerothHomotopy (SectionSpace (Functor.uncurry.map M.proj))

/-- Restriction of a symmetric monoidal section of `q : K(A, m) → C` to its `⟨1⟩` component, a
section of `q⟨1⟩ : K(A, m)⟨1⟩ → C⟨1⟩`: the underlying section of the underlying local system.
Strict sections only: the `⟨1⟩` component of a strict Γ-natural section of `M.proj`. Reading the
value at `⟨1⟩` as the underlying object is this library's Γ-model, not printed. Not claimed: that
every symmetric monoidal section of the source has a strict representative (see `SectionSpace`).
See more: Lurie, On the classification of topological field theories, Variant 3.5.13.
Catalogue: qt-def-multiplicative-cohomology-h-m-c-a-of-a-symmetric-monoidal-n. -/
def restrictOne (s : SectionSpace (Functor.uncurry.map M.proj)) :
    SectionSpace (M.proj.app ((1 : ℕ) : Γᵒᵖ)) :=
  ⟨NatTrans.mk (fun k => s.1.app (((1 : ℕ) : Γᵒᵖ), k)) (fun k k' g => by
      simpa only [Functor.uncurry_obj_obj, Functor.uncurry_obj_map, Functor.map_id,
        NatTrans.id_app, Category.id_comp] using s.1.naturality (X := (((1 : ℕ) : Γᵒᵖ), k))
          (Y := (((1 : ℕ) : Γᵒᵖ), k')) (𝟙 _, g)),
    NatTrans.ext (funext fun k => by
      simpa only [NatTrans.comp_app, NatTrans.id_app, Functor.uncurry_obj_obj,
        Functor.uncurry_map_app] using congrArg
          (fun φ : Functor.uncurry.obj C ⟶ Functor.uncurry.obj C => φ.app (((1 : ℕ) : Γᵒᵖ), k))
          s.2)⟩

/-- Auxiliary, on path components of strict sections at both ends: restriction of sections to
`⟨1⟩` (`restrictOne`) on path components, with target `π₀` of the strict sections of
`K(A, m)⟨1⟩ → C⟨1⟩`. Not claimed: that it is the printed map `H^m_⊗(C; A) → H^m(C; The print's remark that the map is generally not
an isomorphism concerns the printed map and is not claimed here.
See more: Lurie, On the classification of topological field theories, Variant 3.5.13.
Catalogue: qt-def-multiplicative-cohomology-h-m-c-a-of-a-symmetric-monoidal-n. -/
def MultiplicativeCohomology.restrictOne :
    M.MultiplicativeCohomology → ZerothHomotopy (SectionSpace (M.proj.app ((1 : ℕ) : Γᵒᵖ))) :=
  ZerothHomotopy.lift (ZerothHomotopy.mk ∘ M.restrictOne) fun _ _ p =>
    ZerothHomotopy.sound (p.map (continuous_induced_rng.2 (continuous_pi fun k =>
      have h : Continuous fun s : SectionSpace (Functor.uncurry.map M.proj) =>
          fun j => (s.1.app j).hom.hom := continuous_induced_dom
      (continuous_apply (((1 : ℕ) : Γᵒᵖ), k)).comp h)))

/-- `H^{m-k}_⊗(C, D; A)` for a symmetric monoidal `f : D → C`: `π_k` of the homotopy fibre of
restriction along `f` over the zero section, on strict sections; `k = 0` gives path components of
pairs of a strict symmetric monoidal section `s` of `K(A, m) → C` and a path from `s ∘ f` to the
zero section. Only degrees `m - k ≤ m` are reached. The source's `D′` is our `C`; its local
system on `D` is read as on `D′`, as the same page later says. Not claimed: that these are the
isomorphism classes of the source's symmetric monoidal sections.
See more: Lurie, On the classification of topological field theories, Remark 3.5.20.
Catalogue: qt-def-relative-multiplicative-cohomology-of-a-symmetric-monoidal-f. -/
def RelativeMultiplicativeCohomology {D : Γᵒᵖ ⥤ NFoldSimplicialObject n DeltaGenerated.{u}}
    (f : D ⟶ C) (k : ℕ) : Type _ :=
  HomotopyGroup.Pi k (RelativeSectionSpace _ (Functor.uncurry.map f) M.zeroSection)
    (RelativeSectionSpace.base _ _ _)

/-- The relative multiplicative cohomology `H^{m-k-1}_⊗(C, D; A)` is a group (`π_{k+1}`).
See more: Lurie, On the classification of topological field theories, Remark 3.5.20.
Catalogue: qt-def-relative-multiplicative-cohomology-of-a-symmetric-monoidal-f. -/
instance RelativeMultiplicativeCohomology.instGroup
    {D : Γᵒᵖ ⥤ NFoldSimplicialObject n DeltaGenerated.{u}} (f : D ⟶ C) (k : ℕ) :
    Group (M.RelativeMultiplicativeCohomology f (k + 1)) := by
  unfold RelativeMultiplicativeCohomology; infer_instance

/-- The relative multiplicative cohomology `H^{m-k-2}_⊗(C, D; A)` is abelian (`π_{k+2}`).
See more: Lurie, On the classification of topological field theories, Remark 3.5.20.
Catalogue: qt-def-relative-multiplicative-cohomology-of-a-symmetric-monoidal-f. -/
instance RelativeMultiplicativeCohomology.instCommGroup
    {D : Γᵒᵖ ⥤ NFoldSimplicialObject n DeltaGenerated.{u}} (f : D ⟶ C) (k : ℕ) :
    CommGroup (M.RelativeMultiplicativeCohomology f (k + 2)) := by
  unfold RelativeMultiplicativeCohomology; infer_instance

/-- The symmetric monoidal structure on the small extension by a multiplicative class
`η = [s] - [s']`: the Γ-object of the levelwise homotopy pullback of the symmetric monoidal
sections `s, s'` of `q : K(A, m) → C` presented by `M`. Lurie's Variant 3.5.17 is the case where
`M` has degree `m + 1 ≥ n + 1`, with `η = [s] - [s'] ∈ H^{m+1}_⊗(C; A)`.
See more: Lurie, On the classification of topological field theories, Variant 3.5.17.
Catalogue: qt-con-symmetric-monoidal-structure-on-a-small-extension. -/
def smallExtensionGamma (s s' : SectionSpace (Functor.uncurry.map M.proj)) :
    Γᵒᵖ ⥤ NFoldSimplicialObject n DeltaGenerated.{u} :=
  Functor.curry.obj (homotopyPullback s.1 s'.1)

end MultiplicativeCoefficients

/-- The small extension `Ĉ` of `C` by `η = [s] - [s']`, for sections `s, s'` of
`q : K(A, m + 1) → C`: the homotopy pullback of `s` and `s'`.
See more: Lurie, On the classification of topological field theories, Definition 3.5.15 (auxiliary;
the printed notion is `EilenbergMacLane.smallExtensionOfSections`).
Catalogue: qt-def-small-extension-of-an-infinity-n-category-determined-by-a-co. -/
def smallExtension {C K : NFoldSimplicialObject n DeltaGenerated.{u}} {q : K ⟶ C}
    (s s' : SectionSpace q) : NFoldSimplicialObject n DeltaGenerated.{u} :=
  homotopyPullback s.1 s'.1

end CategoryTheory.NFoldSimplicialObject
