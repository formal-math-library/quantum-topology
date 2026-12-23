import Canon.CategoryTheory.Omega.Steiner
import Canon.CategoryTheory.Strict.Orthoplex
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.CategoryTheory.Functor.KanExtension.Dense
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Homotopy.Contractible

open CategoryTheory Limits Opposite

namespace AugmentedDirectedComplex

/-- A family of oriented polytopes: Steiner `O_n` with one `n`-cell, none above, and
`ℤ ← λO_n` acyclic.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition 3.1.2.
Catalogue: ht-def-family-of-oriented-polytopes-axiomatic-definition. -/
structure OrientedPolytopeFamily where
  /-- The oriented polytope `O_n`. -/
  obj : ℕ → SteinerComplex
  /-- A Steiner basis of `O_n` with one `n`-cell and no cells above dimension `n`. -/
  topCell : ∀ n, ∃ β : (obj n).obj.SteinerBasis,
    Nonempty (Unique (β.ι n)) ∧ ∀ k, n < k → IsEmpty (β.ι k)
  /-- The augmented complex `ℤ ← λ(O_n)` is exact in every degree. -/
  acyclic : ∀ n k, (obj n).obj.augmented.ExactAt k

namespace OrientedPolytopeFamily

variable (O : OrientedPolytopeFamily)

/-- The full subcategory `O ⊂ ∞Cat^Steiner` on the `O_n`, `n ∈ ℕ`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition 3.1.2.
Catalogue: ht-def-family-of-oriented-polytopes-axiomatic-definition. -/
abbrev PolytopeCat : Type := InducedCategory SteinerComplex O.obj

/-- The antioriented polytope `Ō_n = (O_n)^co`; `n ↦ Ō_n` is the anti-family.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 3.1.5.
Catalogue: ht-not-antioriented-polytope-and-associated-anti-family. -/
abbrev anti (n : ℕ) : AugmentedDirectedComplex := (O.obj n).obj.co

/-- `O` is dense: the inclusion `O ↪ ∞Cat^Steiner` is a dense functor.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 3.1.3.
Catalogue: ht-not-dense-family-of-oriented-polytopes. -/
def IsDense : Prop := (inducedFunctor O.obj).IsDense

/-- The `O`-nerve `N_O(X) = (O_n ↦ Hom(O_n, X))`, the restricted Yoneda functor.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, §1.5, unnumbered.
Catalogue: ht-con-o-nerve-functor. -/
def nerve : AugmentedDirectedComplex ⥤ O.PolytopeCatᵒᵖ ⥤ Type :=
  Presheaf.restrictedULiftYoneda.{0} (inducedFunctor O.obj ⋙ ObjectProperty.ι _)

/-- An `O`-object in `C`: a functor `Oᵒᵖ ⥤ C`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition 3.2.1.
Catalogue: ht-def-o-object. -/
abbrev OObject (C : Type*) [Category C] : Type _ := O.PolytopeCatᵒᵖ ⥤ C

/-- An `O`-space: an `O`-object in spaces.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Example 3.2.2.
Catalogue: ht-def-o-space. -/
abbrev OSpace : Type 1 := O.OObject TopCat.{0}

end OrientedPolytopeFamily

section Globe

variable {A B C : AugmentedDirectedComplex}

private theorem nonneg_zsmul_mem {M : Type*} [AddCommGroup M] (S : AddSubmonoid M) {m : ℤ}
    (hm : 0 ≤ m) {x : M} (hx : x ∈ S) : m • x ∈ S := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm
  rw [natCast_zsmul]
  exact AddSubmonoid.nsmul_mem _ hx n

/-- `λ(∅)` is zero in every degree.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 3.2.5.
Catalogue: ht-con-boundary-o-space-n-o-d-n. -/
instance (n : ℕ) : Subsingleton (empty.complex.X n) :=
  inferInstanceAs (Subsingleton PUnit)

/-- `λ(Δ⁰)` is zero above degree `0`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 3.2.5.
Catalogue: ht-con-boundary-o-space-n-o-d-n. -/
instance (k : ℕ) : Subsingleton ((oriental 0).complex.X (k + 1)) :=
  inferInstanceAs (Subsingleton (PUnit.{1} × PUnit.{1}))

/-- The suspension `S(f) : S(A) → S(B)` of a map: the identity on `ℤ⊥ ⊕ ℤ⊤`, `f` above.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 3.2.5.
Catalogue: ht-con-boundary-o-space-n-o-d-n. -/
def suspensionMap (f : A ⟶ B) : A.suspension ⟶ B.suspension where
  hom :=
    { f := fun
        | 0 => 𝟙 _
        | k + 1 => f.hom.f k
      comm' := by
        rintro _ j rfl
        rcases j with _ | k
        · show f.hom.f 0 ≫ (B.augmentation ≫ suspensionBoundary) =
            (A.augmentation ≫ suspensionBoundary) ≫ 𝟙 _
          rw [Category.comp_id, ← Category.assoc, f.comp_augmentation]
        · exact f.hom.comm (k + 1) k }
  comp_augmentation := Category.id_comp _
  map_submonoid
    | 0, _, hx => hx
    | k + 1, x, hx => f.map_submonoid k x hx

/-- The inclusion `∂Dⁿ → ∂Dⁿ⁺¹` of the lower cells: `∅ → ∂D¹`, then suspended.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 3.2.5.
Catalogue: ht-con-boundary-o-space-n-o-d-n. -/
def globeInclusion : ∀ n, globeBoundary n ⟶ globeBoundary (n + 1)
  | 0 => fromEmpty _
  | n + 1 => suspensionMap (globeInclusion n)

/-- The globe `Dⁿ`: `D⁰ = Δ⁰`, `Dⁿ⁺¹ = Dⁿ⁺¹ ⊔_{∂Dⁿ⁺¹} ∂Dⁿ⁺¹ = attachCell (𝟙 ∂Dⁿ⁺¹)`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 3.2.5.
Catalogue: ht-con-boundary-o-space-n-o-d-n. -/
def disk : ℕ → AugmentedDirectedComplex
  | 0 => oriental 0
  | m + 1 => attachCell (𝟙 (globeBoundary (m + 1)))

/-- The boundary inclusion `∂Dⁿ → Dⁿ`: `∅ → D⁰`, then `toAttachCell`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 3.2.5.
Catalogue: ht-con-boundary-o-space-n-o-d-n. -/
def diskBoundary : ∀ n, globeBoundary n ⟶ disk n
  | 0 => fromEmpty _
  | _ + 1 => toAttachCell _

/-- The map `c ↦ c • z` on the attached `(m+1)`-cell, nonzero only in degree `m + 1`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 3.2.5.
Catalogue: ht-con-boundary-o-space-n-o-d-n. -/
def attachCellMap {m : ℕ} (z : C.complex.X (m + 1)) (k : ℕ) :
    (PLift (k = m + 1) → ℤ) →+ C.complex.X k :=
  if h : k = m + 1 then by subst h; exact (zmultiplesHom _ z).comp (Pi.evalAddMonoidHom _ ⟨rfl⟩)
  else 0

/-- The map `D^(m+1) ⊔_{∂D^(m+1)} B → C` given by `g : B → C` and the image `z` of the new cell,
with `∂z = g(α(τ - σ))`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 3.2.5.
Catalogue: ht-con-boundary-o-space-n-o-d-n. -/
def attachDesc {m : ℕ} (α : globeBoundary (m + 1) ⟶ B) (g : B ⟶ C) (z : C.complex.X (m + 1))
    (hz : (C.complex.d (m + 1) m).hom z = (g.hom.f m).hom ((α.hom.f m).hom (globeTopBoundary m)))
    (hzB : z ∈ C.submonoid (m + 1)) : attachCell α ⟶ C where
  hom :=
    { f := fun k => AddCommGrpCat.ofHom ((g.hom.f k).hom.comp (AddMonoidHom.fst _ _) +
        (attachCellMap z k).comp (AddMonoidHom.snd _ _))
      comm' := by
        rintro i j (rfl : j + 1 = i)
        rw [show (attachCell α).complex.d (j + 1) j = AddCommGrpCat.ofHom
          ((((B.complex.d (j + 1) j).hom.comp (AddMonoidHom.fst _ _)) +
            (attachBoundary ((α.hom.f m).hom (globeTopBoundary m)) j).comp
              (AddMonoidHom.snd _ _)).prod
                (0 : B.complex.X (j + 1) × (PLift (j + 1 = m + 1) → ℤ) →+ (PLift (j = m + 1) → ℤ)))
          by simp only [attachCell, ChainComplex.of_d]]
        refine AddCommGrpCat.ext fun x => ?_
        show (C.complex.d (j + 1) j).hom ((g.hom.f (j + 1)).hom x.1 +
            attachCellMap z (j + 1) x.2) =
          (g.hom.f j).hom ((B.complex.d (j + 1) j).hom x.1 +
            attachBoundary ((α.hom.f m).hom (globeTopBoundary m)) j x.2) + attachCellMap z j 0
        rw [map_add, map_add, map_zero, add_zero,
          show (C.complex.d (j + 1) j).hom ((g.hom.f (j + 1)).hom x.1) =
            (g.hom.f j).hom ((B.complex.d (j + 1) j).hom x.1) from
              congrArg (fun φ => φ.hom x.1) (g.hom.comm (j + 1) j)]
        congr 1
        by_cases h : j = m
        · subst h
          rw [attachCellMap, dif_pos rfl, attachBoundary, dif_pos rfl]
          show (C.complex.d (j + 1) j).hom (x.2 ⟨rfl⟩ • z) =
            (g.hom.f j).hom (x.2 ⟨rfl⟩ • (α.hom.f j).hom (globeTopBoundary j))
          rw [map_zsmul, map_zsmul, hz]
        · rw [attachCellMap, dif_neg (by omega), attachBoundary, dif_neg h]
          exact (map_zero _).trans (map_zero _).symm }
  comp_augmentation := AddCommGrpCat.ext fun x => by
    show C.augmentation.hom ((g.hom.f 0).hom x.1 + attachCellMap z 0 x.2) = B.augmentation.hom x.1
    rw [attachCellMap, dif_neg (by omega), AddMonoidHom.zero_apply, add_zero]
    exact congrArg (fun φ => φ.hom x.1) g.comp_augmentation
  map_submonoid k x hx := by
    obtain ⟨h1, h2⟩ := AddSubmonoid.mem_prod.1 hx
    refine add_mem (g.map_submonoid k _ h1) ?_
    show attachCellMap z k x.2 ∈ _
    by_cases h : k = m + 1
    · subst h
      rw [attachCellMap, dif_pos rfl]
      exact nonneg_zsmul_mem _
        (AddSubmonoid.mem_nonneg.1 ((AddSubmonoid.mem_pi _).1 h2 ⟨rfl⟩ (Set.mem_univ _))) hzB
    · rw [attachCellMap, dif_neg h]
      exact zero_mem _

private theorem toAttachCell_attachDesc {m : ℕ} (α : globeBoundary (m + 1) ⟶ B) (g : B ⟶ C)
    (z : C.complex.X (m + 1))
    (hz : (C.complex.d (m + 1) m).hom z = (g.hom.f m).hom ((α.hom.f m).hom (globeTopBoundary m)))
    (hzB : z ∈ C.submonoid (m + 1)) : toAttachCell α ≫ attachDesc α g z hz hzB = g :=
  Hom.ext (HomologicalComplex.hom_ext _ _ fun k => AddCommGrpCat.ext fun x => by
    show (g.hom.f k).hom x + attachCellMap z k 0 = (g.hom.f k).hom x
    rw [map_zero, add_zero])

/-- The cells `σ = ⊥` (`b = false`) and `τ = ⊤` (`b = true`) of `∂D^(m+1)` in degree `m`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 3.2.5.
Catalogue: ht-con-boundary-o-space-n-o-d-n. -/
def globeCell (b : Bool) : ∀ m, (globeBoundary (m + 1)).complex.X m
  | 0 => (((cond b 0 1 : ℤ), (cond b 1 0 : ℤ)) : ℤ × ℤ)
  | m + 1 => globeCell b m

private theorem d_globeCell (b : Bool) : ∀ m, ((globeBoundary (m + 2)).complex.d (m + 1) m).hom
    (globeCell b (m + 1)) = ((globeInclusion (m + 1)).hom.f m).hom (globeTopBoundary m)
  | 0 => by cases b <;> rfl
  | m + 1 => d_globeCell b m

private theorem globeCell_mem (b : Bool) : ∀ m, globeCell b m ∈ (globeBoundary (m + 1)).submonoid m
  | 0 => by
    cases b
    exacts [show (0 : ℤ) ≤ 1 ∧ (0 : ℤ) ≤ 0 from ⟨zero_le_one, le_rfl⟩,
      show (0 : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ 1 from ⟨le_rfl, zero_le_one⟩]
  | m + 1 => globeCell_mem b m

/-- The map `D⁰ = Δ⁰ → B` onto a vertex `v` with `ε(v) = 1`, `v ∈ B_0`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 3.2.5.
Catalogue: ht-con-boundary-o-space-n-o-d-n. -/
def fromPoint (v : B.complex.X 0) (hv : B.augmentation.hom v = 1) (hvB : v ∈ B.submonoid 0) :
    oriental 0 ⟶ B where
  hom :=
    { f := fun
        | 0 => AddCommGrpCat.ofHom ((zmultiplesHom _ v).comp (AddMonoidHom.snd PUnit ℤ))
        | _ + 1 => 0
      comm' := by
        rintro _ j rfl
        refine AddCommGrpCat.ext fun x => ?_
        obtain rfl : x = 0 := Subsingleton.elim _ _
        exact (map_zero _).trans (map_zero _).symm }
  comp_augmentation := AddCommGrpCat.ext fun (x : PUnit × ℤ) => by
    show B.augmentation.hom (x.2 • v) = 0 + x.2
    rw [map_zsmul, hv, smul_eq_mul, mul_one, zero_add]
  map_submonoid
    | 0, x, hx => nonneg_zsmul_mem _ hx.2 hvB
    | _ + 1, _, _ => zero_mem _

/-- The ends `σ` (`b = false`) and `τ` (`b = true`) `: Dⁿ → ∂Dⁿ⁺¹`: the two vertices of `∂D¹`,
then the identity on `∂Dⁿ⁺¹ ⊂ ∂Dⁿ⁺²` and the top cell to `⊥` resp. `⊤`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 3.2.5.
Catalogue: ht-con-boundary-o-space-n-o-d-n. -/
def diskEnd (b : Bool) : ∀ n, disk n ⟶ globeBoundary (n + 1)
  | 0 => fromPoint (globeCell b 0) (by cases b <;> rfl) (globeCell_mem b 0)
  | m + 1 => attachDesc (𝟙 _) (globeInclusion (m + 1)) (globeCell b (m + 1)) (d_globeCell b m)
      (globeCell_mem b (m + 1))

private theorem diskBoundary_diskEnd (b : Bool) :
    ∀ n, diskBoundary n ≫ diskEnd b n = globeInclusion n
  | 0 => Hom.ext (HomologicalComplex.hom_ext _ _ fun k => AddCommGrpCat.ext fun x => by
      obtain rfl : x = 0 := Subsingleton.elim (α := empty.complex.X k) _ _
      exact (map_zero _).trans (map_zero _).symm)
  | m + 1 => toAttachCell_attachDesc _ _ _ (d_globeCell b m) (globeCell_mem b (m + 1))

end Globe

namespace OrientedPolytopeFamily

variable (O : OrientedPolytopeFamily)

/-- `∂N_O(Dⁿ) → N_O(∂Dⁿ)`: `∅`, then `N_O(Dⁿ) ⊔_{∂N_O(Dⁿ)} N_O(Dⁿ)` via `N_O(σ)`, `N_O(τ)`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 3.2.5.
Catalogue: ht-con-boundary-o-space-n-o-d-n. -/
noncomputable def diskBoundaryNerve :
    ∀ n, Σ P : (O.PolytopeCatᵒᵖ ⥤ Type), P ⟶ O.nerve.obj (globeBoundary n)
  | 0 => ⟨⊥_ _, initial.to _⟩
  | n + 1 =>
    ⟨pushout ((diskBoundaryNerve n).2 ≫ O.nerve.map (diskBoundary n))
        ((diskBoundaryNerve n).2 ≫ O.nerve.map (diskBoundary n)),
      pushout.desc (O.nerve.map (diskEnd false n)) (O.nerve.map (diskEnd true n)) (by
        rw [Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
          diskBoundary_diskEnd, diskBoundary_diskEnd])⟩

end OrientedPolytopeFamily

section Wedge

variable {A : AugmentedDirectedComplex}

/-- The cone on a map, `f ⋆ D⁰ : A ⋆ D⁰ → B ⋆ D⁰`, `(a, c) ↦ (f a, f c)`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.7.2.
Catalogue: ht-not-canonical-functors-and-the-wedge-functor-on-orientals. -/
def coneMap {B : AugmentedDirectedComplex} (f : A ⟶ B) : A.coneRight ⟶ B.coneRight where
  hom :=
    { f := fun
        | 0 => AddCommGrpCat.ofHom ((f.hom.f 0).hom.prodMap (AddMonoidHom.id ℤ))
        | k + 1 => AddCommGrpCat.ofHom ((f.hom.f (k + 1)).hom.prodMap (f.hom.f k).hom)
      comm' := by
        have hd : ∀ i j x, (B.complex.d i j).hom ((f.hom.f i).hom x) =
            (f.hom.f j).hom ((A.complex.d i j).hom x) :=
          fun i j x => congrArg (fun g => g.hom x) (f.hom.comm i j)
        have hε : ∀ x, B.augmentation.hom ((f.hom.f 0).hom x) = A.augmentation.hom x :=
          fun x => congrArg (fun g => g.hom x) f.comp_augmentation
        rintro _ j rfl
        simp only [coneRight, ChainComplex.of_d]
        rcases j with _ | k <;> refine AddCommGrpCat.ext fun (x : _ × _) => ?_
        · exact show ((B.complex.d 1 0).hom ((f.hom.f 1).hom x.1) - (f.hom.f 0).hom x.2,
            B.augmentation.hom ((f.hom.f 0).hom x.2)) = ((f.hom.f 0).hom ((A.complex.d 1 0).hom x.1
              - x.2), A.augmentation.hom x.2) by rw [hd, hε, map_sub]
        · exact show ((B.complex.d (k + 2) (k + 1)).hom ((f.hom.f (k + 2)).hom x.1) +
            (-1 : ℤ) ^ k • (f.hom.f (k + 1)).hom x.2, (B.complex.d (k + 1) k).hom
              ((f.hom.f (k + 1)).hom x.2)) = ((f.hom.f (k + 1)).hom
                ((A.complex.d (k + 2) (k + 1)).hom x.1 + (-1 : ℤ) ^ k • x.2),
                  (f.hom.f k).hom ((A.complex.d (k + 1) k).hom x.2)) by
              rw [hd, hd, map_add, map_zsmul] }
  comp_augmentation := AddCommGrpCat.ext fun (x : A.complex.X 0 × ℤ) =>
    congrArg (· + x.2) (congrArg (fun g => g.hom x.1) f.comp_augmentation)
  map_submonoid n x hx := by
    rcases n with _ | k
    exacts [show _ ∧ _ from ⟨f.map_submonoid 0 _ hx.1, hx.2⟩,
      show _ ∧ _ from ⟨f.map_submonoid _ _ hx.1, f.map_submonoid _ _ hx.2⟩]

/-- `α : Δⁿ → Δ^(n+m)`, the front face `i ↦ i`; the pair `(α, β)` is `α + β` on the wedge.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.7.2.
Catalogue: ht-not-canonical-functors-and-the-wedge-functor-on-orientals. -/
def joinInl (n : ℕ) : ∀ m, oriental n ⟶ oriental (n + m)
  | 0 => 𝟙 _
  | m + 1 => joinInl n m ≫ (oriental (n + m)).toConeRight

/-- `β : Δᵐ → Δ^(n+m)`, the back face `j ↦ n + j` (for `m = 0` the last vertex).
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.7.2.
Catalogue: ht-not-canonical-functors-and-the-wedge-functor-on-orientals. -/
def joinInr (n : ℕ) : ∀ m, oriental m ⟶ oriental (n + m)
  | 0 => match n with
    | 0 => 𝟙 _
    | n + 1 => coneMap (oriental n).fromEmpty
  | m + 1 => coneMap (joinInr n m)

end Wedge

section Cone

variable {A : AugmentedDirectedComplex}

/-- A vertex `(a, m) = a + m v` of `A ⋆ D⁰`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.7.3.
Catalogue: ht-not-quotient-functors-p-a-a-q-a-for-a-bipointed-steiner-category. -/
def pr0 (a : A.complex.X 0) (m : ℤ) : A.coneRight.complex.X 0 :=
  show A.complex.X 0 × ℤ from (a, m)

/-- A cell `(a, c) = a + c ⋆ v` of `A ⋆ D⁰` in degree `k + 1`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.7.3.
Catalogue: ht-not-quotient-functors-p-a-a-q-a-for-a-bipointed-steiner-category. -/
def prS (k : ℕ) (a : A.complex.X (k + 1)) (c : A.complex.X k) : A.coneRight.complex.X (k + 1) :=
  show A.complex.X (k + 1) × A.complex.X k from (a, c)

end Cone

section TensorElements

open HomologicalComplex

variable {K L : ChainComplex AddCommGrpCat.{0} ℕ}

local notation "ιT" => ιMapBifunctor K L AddCommGrpCat.tensorBifunctor (ComplexShape.down ℕ)

/-- The element `x ⊗ y` of the summand `K_p ⊗ L_q` of `(K ⊗ L)_n`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.7.3.
Catalogue: ht-not-quotient-functors-p-a-a-q-a-for-a-bipointed-steiner-category. -/
noncomputable def tι (p q n : ℕ) (h : p + q = n) (x : K.X p) (y : L.X q) :
    (tensorComplex K L).X n :=
  (tensorι K L p q n h).hom (x ⊗ₜ[ℤ] y)

private theorem d_tι_left (k n : ℕ) (h : k + 1 + 0 = n + 1) (x : K.X (k + 1)) (y : L.X 0) :
    ((tensorComplex K L).d (n + 1) n).hom (tι (k + 1) 0 (n + 1) h x y) =
      tι k 0 n (by omega) ((K.d (k + 1) k).hom x) y := by
  obtain rfl : k = n := by omega
  have key : ιT (k + 1) 0 (k + 1) h ≫ (tensorComplex K L).d (k + 1) k =
      (AddCommGrpCat.tensorBifunctor.map (K.d (k + 1) k)).app (L.X 0) ≫ ιT k 0 k rfl := by
    rw [mapBifunctor.d_eq, Preadditive.comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂,
      mapBifunctor.d₂_eq_zero _ _ _ _ _ 0 _ (Nat.succ_ne_zero _), add_zero,
      mapBifunctor.d₁_eq _ _ _ _ (show (ComplexShape.down ℕ).Rel (k + 1) k from rfl) 0 k rfl]
    exact one_smul _ _
  exact congrArg (fun f => f.hom (x ⊗ₜ[ℤ] y)) key

private theorem d_tι_right (k n : ℕ) (h : 0 + (k + 1) = n + 1) (x : K.X 0) (y : L.X (k + 1)) :
    ((tensorComplex K L).d (n + 1) n).hom (tι 0 (k + 1) (n + 1) h x y) =
      tι 0 k n (by omega) x ((L.d (k + 1) k).hom y) := by
  obtain rfl : k = n := by omega
  have key : ιT 0 (k + 1) (k + 1) h ≫ (tensorComplex K L).d (k + 1) k =
      (AddCommGrpCat.tensorBifunctor.obj (K.X 0)).map (L.d (k + 1) k) ≫ ιT 0 k k (zero_add k) := by
    rw [mapBifunctor.d_eq, Preadditive.comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂,
      mapBifunctor.d₁_eq_zero _ _ _ _ 0 _ _ (Nat.succ_ne_zero _), zero_add,
      mapBifunctor.d₂_eq _ _ _ _ 0 (show (ComplexShape.down ℕ).Rel (k + 1) k from rfl) k
        (zero_add k)]
    exact one_smul _ _
  exact congrArg (fun f => f.hom (x ⊗ₜ[ℤ] y)) key

private theorem d_tι_mid (p q n : ℕ) (h : p + 1 + (q + 1) = n + 1) (x : K.X (p + 1))
    (y : L.X (q + 1)) :
    ((tensorComplex K L).d (n + 1) n).hom (tι (p + 1) (q + 1) (n + 1) h x y) =
      tι p (q + 1) n (by omega) ((K.d (p + 1) p).hom x) y +
        (-1 : ℤ) ^ (p + 1) • tι (p + 1) q n (by omega) x ((L.d (q + 1) q).hom y) := by
  have key : ιT (p + 1) (q + 1) (n + 1) h ≫ (tensorComplex K L).d (n + 1) n =
      (AddCommGrpCat.tensorBifunctor.map (K.d (p + 1) p)).app (L.X (q + 1)) ≫
        ιT p (q + 1) n (show p + (q + 1) = n by omega) +
      ((-1 : ℤ) ^ (p + 1)) •
        ((AddCommGrpCat.tensorBifunctor.obj (K.X (p + 1))).map (L.d (q + 1) q) ≫
        ιT (p + 1) q n (show p + 1 + q = n by omega)) := by
    rw [mapBifunctor.d_eq, Preadditive.comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂,
      mapBifunctor.d₁_eq _ _ _ _ (show (ComplexShape.down ℕ).Rel (p + 1) p from rfl) (q + 1) n
        (show p + (q + 1) = n by omega),
      mapBifunctor.d₂_eq _ _ _ _ (p + 1) (show (ComplexShape.down ℕ).Rel (q + 1) q from rfl) n
        (show p + 1 + q = n by omega)]
    congr 1
    exact one_smul _ _
  refine (congrArg (fun f => f.hom (x ⊗ₜ[ℤ] y)) key).trans ?_
  rw [AddCommGrpCat.hom_add, AddCommGrpCat.hom_zsmul]
  rfl

end TensorElements

section Collapse

variable (A : AugmentedDirectedComplex)

private theorem susp_d_one_zero (c : A.complex.X 0) :
    (A.suspension.complex.d 1 0).hom c =
      (show ℤ × ℤ from (-A.augmentation.hom c, A.augmentation.hom c)) := by
  rfl

private theorem susp_d_succ (k : ℕ) (c : A.complex.X (k + 1)) :
    (A.suspension.complex.d (k + 2) (k + 1)).hom c = (A.complex.d (k + 1) k).hom c := by
  rfl

/-- The components of `ℓ_A`: `(a, m) ↦ ε(a)⊥ + m⊤` on vertices, `(a, c) ↦ c` above.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.7.3.
Catalogue: ht-not-quotient-functors-p-a-a-q-a-for-a-bipointed-steiner-category. -/
noncomputable def collapseF : ∀ n, A.coneRight.complex.X n ⟶ A.suspension.complex.X n
  | 0 => AddCommGrpCat.ofHom (A.augmentation.hom.prodMap (AddMonoidHom.id ℤ))
  | k + 1 => AddCommGrpCat.ofHom (AddMonoidHom.snd (A.complex.X (k + 1)) (A.complex.X k))

end Collapse

section Squash

open TensorProduct

/-- The coefficient of `v₀` in a vertex of `Δ¹`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.7.3.
Catalogue: ht-not-quotient-functors-p-a-a-q-a-for-a-bipointed-steiner-category. -/
def vx : (oriental 1).complex.X 0 →+ ℤ :=
  show (PUnit.{1} × ℤ) × ℤ →+ ℤ from (AddMonoidHom.snd _ _).comp (AddMonoidHom.fst _ _)

/-- The coefficient of `v₁` in a vertex of `Δ¹`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.7.3.
Catalogue: ht-not-quotient-functors-p-a-a-q-a-for-a-bipointed-steiner-category. -/
def vy : (oriental 1).complex.X 0 →+ ℤ :=
  show (PUnit.{1} × ℤ) × ℤ →+ ℤ from AddMonoidHom.snd _ _

/-- The coefficient of the edge `e : v₀ → v₁` in a `1`-chain of `Δ¹`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.7.3.
Catalogue: ht-not-quotient-functors-p-a-a-q-a-for-a-bipointed-steiner-category. -/
def ec : (oriental 1).complex.X 1 →+ ℤ :=
  show (PUnit.{1} × PUnit.{1}) × (PUnit.{1} × ℤ) →+ ℤ from
    (AddMonoidHom.snd _ _).comp (AddMonoidHom.snd _ _)

/-- The vertex `v₀` of `Δ¹`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.7.3.
Catalogue: ht-not-quotient-functors-p-a-a-q-a-for-a-bipointed-steiner-category. -/
def v₀ : (oriental 1).complex.X 0 := (((0, 1), 0) : (PUnit.{1} × ℤ) × ℤ)

/-- The vertex `v₁` of `Δ¹`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.7.3.
Catalogue: ht-not-quotient-functors-p-a-a-q-a-for-a-bipointed-steiner-category. -/
def v₁ : (oriental 1).complex.X 0 := (((0, 0), 1) : (PUnit.{1} × ℤ) × ℤ)

/-- The edge `e : v₀ → v₁` of `Δ¹`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.7.3.
Catalogue: ht-not-quotient-functors-p-a-a-q-a-for-a-bipointed-steiner-category. -/
def e₁ : (oriental 1).complex.X 1 := (((0, 0), (0, 1)) : (PUnit.{1} × PUnit.{1}) × (PUnit.{1} × ℤ))

/-- `λ(Δ¹)` is zero above degree `1`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.7.3.
Catalogue: ht-not-quotient-functors-p-a-a-q-a-for-a-bipointed-steiner-category. -/
instance (q : ℕ) : Subsingleton ((oriental 1).complex.X (q + 2)) :=
  inferInstanceAs (Subsingleton ((PUnit.{1} × PUnit.{1}) × (PUnit.{1} × PUnit.{1})))

/-- A `ℤ`-bilinear map, as a map out of the tensor product.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.7.3.
Catalogue: ht-not-quotient-functors-p-a-a-q-a-for-a-bipointed-steiner-category. -/
noncomputable def lift₂ {M N : Type} [AddCommGroup M] [AddCommGroup N] {P : AddCommGrpCat.{0}}
    (f : M →+ N →+ P) : AddCommGrpCat.of (M ⊗[ℤ] N) ⟶ P :=
  AddCommGrpCat.ofHom (TensorProduct.liftAddHom f fun r m n => by
    rw [map_zsmul, map_zsmul, AddMonoidHom.smul_apply])

variable {A : AugmentedDirectedComplex}

/-- `a ⊗ (x v₀ + y v₁) ↦ x a + y ε(a) v` on vertices.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.7.3.
Catalogue: ht-not-quotient-functors-p-a-a-q-a-for-a-bipointed-steiner-category. -/
noncomputable def bil00 : A.complex.X 0 →+ (oriental 1).complex.X 0 →+ A.coneRight.complex.X 0 :=
  AddMonoidHom.mk' (fun a =>
    AddMonoidHom.mk' (fun y => pr0 (vx y • a) (vy y * A.augmentation.hom a))
    fun y y' => by
      show pr0 _ _ = pr0 (vx y • a + vx y' • a)
        (vy y * A.augmentation.hom a + vy y' * A.augmentation.hom a)
      rw [map_add, map_add, add_smul, add_mul])
    fun a a' => AddMonoidHom.ext fun y => by
      show pr0 _ _ = pr0 (vx y • a + vx y • a')
        (vy y * A.augmentation.hom a + vy y * A.augmentation.hom a')
      rw [smul_add, map_add, mul_add]

/-- `a ⊗ (x v₀ + y v₁) ↦ x a` on cells of positive dimension.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.7.3.
Catalogue: ht-not-quotient-functors-p-a-a-q-a-for-a-bipointed-steiner-category. -/
noncomputable def bilS (k : ℕ) :
    A.complex.X (k + 1) →+ (oriental 1).complex.X 0 →+ A.coneRight.complex.X (k + 1) :=
  AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun y => prS k (vx y • a) 0)
    fun y y' => by
      show prS k _ _ = prS k (vx y • a + vx y' • a) (0 + 0)
      rw [map_add, add_smul, add_zero])
    fun a a' => AddMonoidHom.ext fun y => by
      show prS k _ _ = prS k (vx y • a + vx y • a') (0 + 0)
      rw [smul_add, add_zero]

/-- `a ⊗ t e ↦ t (a ⋆ v)`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.7.3.
Catalogue: ht-not-quotient-functors-p-a-a-q-a-for-a-bipointed-steiner-category. -/
noncomputable def bil1 (p : ℕ) :
    A.complex.X p →+ (oriental 1).complex.X 1 →+ A.coneRight.complex.X (p + 1) :=
  AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun e => prS p 0 (ec e • a))
    fun e e' => by
      show prS p _ _ = prS p (0 + 0) (ec e • a + ec e' • a)
      rw [map_add, add_smul, add_zero])
    fun a a' => AddMonoidHom.ext fun e => by
      show prS p _ _ = prS p (0 + 0) (ec e • a + ec e • a')
      rw [smul_add, add_zero]

/-- The summands of `p_A` on `A_p ⊗ λ(Δ¹)_q`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.7.3.
Catalogue: ht-not-quotient-functors-p-a-a-q-a-for-a-bipointed-steiner-category. -/
noncomputable def squashComp (p q : ℕ) :
    AddCommGrpCat.of (A.complex.X p ⊗[ℤ] (oriental 1).complex.X q) ⟶
      A.coneRight.complex.X (p + q) :=
  match q, p with
  | 0, 0 => lift₂ bil00
  | 0, k + 1 => lift₂ (bilS k)
  | 1, p => lift₂ (bil1 p)
  | _ + 2, _ => 0

/-- The components of `p_A`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.7.3.
Catalogue: ht-not-quotient-functors-p-a-a-q-a-for-a-bipointed-steiner-category. -/
noncomputable def squashF (n : ℕ) :
    (tensorComplex A.complex (oriental 1).complex).X n ⟶ A.coneRight.complex.X n :=
  HomologicalComplex.mapBifunctorDesc fun p q h =>
    squashComp p q ≫ eqToHom (congrArg A.coneRight.complex.X h)

private theorem squashF_tι (p q n : ℕ) (h : p + q = n) (a : A.complex.X p)
    (y : (oriental 1).complex.X q) :
    (squashF n).hom (tι p q n h a y) = (squashComp p q ≫ eqToHom (congrArg _ h)).hom (a ⊗ₜ y) := by
  have := HomologicalComplex.ι_mapBifunctorDesc (F := AddCommGrpCat.tensorBifunctor)
    (K₁ := A.complex) (K₂ := (oriental 1).complex) (c := ComplexShape.down ℕ)
    (fun p q (h : p + q = n) =>
      squashComp (A := A) p q ≫ eqToHom (congrArg A.coneRight.complex.X h))
    p q h
  exact congrArg (fun f => f.hom (a ⊗ₜ[ℤ] y)) this

end Squash

section Section

/-- `λ(D¹ ⊠ D¹)`, the chains of the square.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.8.1.
Catalogue: ht-not-the-comparison-functor-s. -/
noncomputable abbrev squareComplex : ChainComplex AddCommGrpCat.{0} ℕ :=
  tensorComplex (oriental 1).complex (oriental 1).complex

/-- The components of `s`, with `(x, y) = (a, d)` for `a ⊗ d`: `v₀ ↦ (0, 0)`, `v₁ ↦ (1, 0)`,
`v₂ ↦ (1, 1)`; `e₀₁ ↦ e ⊗ v₀`, `e₁₂ ↦ v₁ ⊗ e`, `e₀₂ ↦ v₀ ⊗ e + e ⊗ v₁` (the path through
`(0, 1)`); the `2`-cell `↦ e ⊗ e`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.8.1.
Catalogue: ht-not-the-comparison-functor-s. -/
noncomputable def sectionF : ∀ n, (oriental 1).coneRight.complex.X n ⟶ squareComplex.X n
  | 0 => AddCommGrpCat.ofHom (show (oriental 1).complex.X 0 × ℤ →+ squareComplex.X 0 from
      AddMonoidHom.mk' (fun z => tι 0 0 0 rfl z.1 v₀ + z.2 • tι 0 0 0 rfl v₁ v₁)
        fun z z' => by
          simp only [Prod.fst_add, Prod.snd_add, tι, TensorProduct.add_tmul, map_add, add_smul]
          abel)
  | 1 => AddCommGrpCat.ofHom
      (show (oriental 1).complex.X 1 × (oriental 1).complex.X 0 →+ squareComplex.X 1 from
        AddMonoidHom.mk' (fun z => tι 1 0 1 rfl z.1 v₀ + tι 0 1 1 rfl z.2 e₁ +
            tι 1 0 1 rfl (vx z.2 • e₁) v₁)
          fun z z' => by
            simp only [Prod.fst_add, Prod.snd_add, tι, TensorProduct.add_tmul, map_add, add_smul]
            abel)
  | 2 => AddCommGrpCat.ofHom
      (show (oriental 1).complex.X 2 × (oriental 1).complex.X 1 →+ squareComplex.X 2 from
        AddMonoidHom.mk' (fun z => tι 1 1 2 rfl z.2 e₁)
          fun z z' => by simp only [Prod.snd_add, tι, TensorProduct.add_tmul, map_add])
  | _ + 3 => 0

end Section

/-- A vertex of `A ⋆ D⁰` is `pr0` of its two coordinates.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.7.3.
Catalogue: ht-not-quotient-functors-p-a-a-q-a-for-a-bipointed-steiner-category. -/
theorem pr0_eta {A : AugmentedDirectedComplex} (x : A.coneRight.complex.X 0) :
    x = pr0 (show A.complex.X 0 × ℤ from x).1 (show A.complex.X 0 × ℤ from x).2 := rfl

/-- A cell of `A ⋆ D⁰` in degree `k + 1` is `prS` of its two coordinates.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.7.3.
Catalogue: ht-not-quotient-functors-p-a-a-q-a-for-a-bipointed-steiner-category. -/
theorem prS_eta {A : AugmentedDirectedComplex} (k : ℕ) (x : A.coneRight.complex.X (k + 1)) :
    x = prS k (show A.complex.X (k + 1) × A.complex.X k from x).1
      (show A.complex.X (k + 1) × A.complex.X k from x).2 := rfl

/-- The differential of `A ⋆ D⁰` from degree `1` to degree `0` in coordinates.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.7.3.
Catalogue: ht-not-quotient-functors-p-a-a-q-a-for-a-bipointed-steiner-category. -/
theorem coneRight_d_one_zero {A : AugmentedDirectedComplex} (a : A.complex.X 1)
    (c : A.complex.X 0) :
    (A.coneRight.complex.d 1 0).hom (prS 0 a c) =
      pr0 ((A.complex.d 1 0).hom a - c) (A.augmentation.hom c) := by
  rw [show A.coneRight.complex.d 1 0 = coneD A 0 from
    ChainComplex.of_d (coneX A) (coneD A) 0]
  rfl

/-- The differential of `A ⋆ D⁰` from degree `k + 2` to degree `k + 1` in coordinates.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.7.3.
Catalogue: ht-not-quotient-functors-p-a-a-q-a-for-a-bipointed-steiner-category. -/
theorem coneRight_d_succ {A : AugmentedDirectedComplex} (k : ℕ) (a : A.complex.X (k + 2))
    (c : A.complex.X (k + 1)) :
    (A.coneRight.complex.d (k + 2) (k + 1)).hom (prS (k + 1) a c) =
      prS k ((A.complex.d (k + 2) (k + 1)).hom a + (-1 : ℤ) ^ k • c)
        ((A.complex.d (k + 1) k).hom c) := by
  rw [show A.coneRight.complex.d (k + 2) (k + 1) = coneD A (k + 1) from
    ChainComplex.of_d _ _ (k + 1)]
  rfl

/-- The augmentation of `A ⋆ D⁰` in coordinates.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.7.3.
Catalogue: ht-not-quotient-functors-p-a-a-q-a-for-a-bipointed-steiner-category. -/
theorem coneRight_augmentation {A : AugmentedDirectedComplex} (a : A.complex.X 0) (m : ℤ) :
    A.coneRight.augmentation.hom (pr0 a m) = A.augmentation.hom a + m :=
  rfl

/-- `prS` is additive in its coordinates.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.7.3.
Catalogue: ht-not-quotient-functors-p-a-a-q-a-for-a-bipointed-steiner-category. -/
theorem prS_add {A : AugmentedDirectedComplex} (k : ℕ) (a a' : A.complex.X (k + 1))
    (c c' : A.complex.X k) : prS k a c + prS k a' c' = prS k (a + a') (c + c') := rfl

/-- `pr0` is additive in its coordinates.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.7.3.
Catalogue: ht-not-quotient-functors-p-a-a-q-a-for-a-bipointed-steiner-category. -/
theorem pr0_add {A : AugmentedDirectedComplex} (a a' : A.complex.X 0) (m m' : ℤ) :
    pr0 a m + pr0 a' m' = pr0 (a + a') (m + m') := rfl

/-- `prS` of zero coordinates is zero.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.7.3.
Catalogue: ht-not-quotient-functors-p-a-a-q-a-for-a-bipointed-steiner-category. -/
theorem prS_zero {A : AugmentedDirectedComplex} (k : ℕ) :
    prS k (0 : A.complex.X (k + 1)) (0 : A.complex.X k) = 0 := rfl

/-- `pr0` of zero coordinates is zero.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.7.3.
Catalogue: ht-not-quotient-functors-p-a-a-q-a-for-a-bipointed-steiner-category. -/
theorem pr0_zero {A : AugmentedDirectedComplex} : pr0 (0 : A.complex.X 0) 0 = 0 := rfl

/-- `prS` is injective in its coordinates.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.7.3.
Catalogue: ht-not-quotient-functors-p-a-a-q-a-for-a-bipointed-steiner-category. -/
theorem prS_inj {A : AugmentedDirectedComplex} {k : ℕ} {a a' : A.complex.X (k + 1)}
    {c c' : A.complex.X k} : prS k a c = prS k a' c' ↔ a = a' ∧ c = c' := Prod.ext_iff

/-- `pr0` is injective in its coordinates.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.7.3.
Catalogue: ht-not-quotient-functors-p-a-a-q-a-for-a-bipointed-steiner-category. -/
theorem pr0_inj {A : AugmentedDirectedComplex} {a a' : A.complex.X 0} {m m' : ℤ} :
    pr0 a m = pr0 a' m' ↔ a = a' ∧ m = m' :=
  Prod.ext_iff

/-- `prS` commutes with scalar multiplication.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.7.3.
Catalogue: ht-not-quotient-functors-p-a-a-q-a-for-a-bipointed-steiner-category. -/
theorem prS_smul {A : AugmentedDirectedComplex} (k : ℕ) (m : ℤ) (a : A.complex.X (k + 1))
    (c : A.complex.X k) : m • prS k a c = prS k (m • a) (m • c) := rfl

/-- `pr0` commutes with scalar multiplication.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.7.3.
Catalogue: ht-not-quotient-functors-p-a-a-q-a-for-a-bipointed-steiner-category. -/
theorem pr0_smul {A : AugmentedDirectedComplex} (m n : ℤ) (a : A.complex.X 0) :
    m • pr0 a n = pr0 (m • a) (m • n) := rfl

/-- `x ⊗ y` is additive in `x`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.7.3.
Catalogue: ht-not-quotient-functors-p-a-a-q-a-for-a-bipointed-steiner-category. -/
theorem tι_add_left {K L : ChainComplex AddCommGrpCat.{0} ℕ} (p q n : ℕ) (h : p + q = n)
    (x x' : K.X p) (y : L.X q) :
    tι p q n h (x + x') y = tι p q n h x y + tι p q n h x' y := by
  rw [tι, tι, tι, TensorProduct.add_tmul, map_add]

/-- `x ⊗ y` is additive in `y`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.7.3.
Catalogue: ht-not-quotient-functors-p-a-a-q-a-for-a-bipointed-steiner-category. -/
theorem tι_add_right {K L : ChainComplex AddCommGrpCat.{0} ℕ} (p q n : ℕ) (h : p + q = n)
    (x : K.X p) (y y' : L.X q) :
    tι p q n h x (y + y') = tι p q n h x y + tι p q n h x y' := by
  rw [tι, tι, tι, TensorProduct.tmul_add, map_add]

/-- `x ⊗ y` commutes with scalars in `x`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.7.3.
Catalogue: ht-not-quotient-functors-p-a-a-q-a-for-a-bipointed-steiner-category. -/
theorem tι_smul_left {K L : ChainComplex AddCommGrpCat.{0} ℕ} (p q n : ℕ) (h : p + q = n)
    (m : ℤ) (x : K.X p) (y : L.X q) : tι p q n h (m • x) y = m • tι p q n h x y := by
  rw [tι, tι, ← TensorProduct.smul_tmul', map_zsmul]

/-- `x ⊗ y` commutes with scalars in `y`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.7.3.
Catalogue: ht-not-quotient-functors-p-a-a-q-a-for-a-bipointed-steiner-category. -/
theorem tι_smul_right {K L : ChainComplex AddCommGrpCat.{0} ℕ} (p q n : ℕ) (h : p + q = n)
    (m : ℤ) (x : K.X p) (y : L.X q) : tι p q n h x (m • y) = m • tι p q n h x y := by
  rw [tι, tι, TensorProduct.tmul_smul, map_zsmul]

/-- `x ⊗ y` commutes with subtraction in `x`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.7.3.
Catalogue: ht-not-quotient-functors-p-a-a-q-a-for-a-bipointed-steiner-category. -/
theorem tι_sub_left {K L : ChainComplex AddCommGrpCat.{0} ℕ} (p q n : ℕ) (h : p + q = n)
    (x x' : K.X p) (y : L.X q) :
    tι p q n h (x - x') y = tι p q n h x y - tι p q n h x' y := by
  rw [tι, tι, tι, TensorProduct.sub_tmul, map_sub]

/-- `x ⊗ y` commutes with subtraction in `y`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.7.3.
Catalogue: ht-not-quotient-functors-p-a-a-q-a-for-a-bipointed-steiner-category. -/
theorem tι_sub_right {K L : ChainComplex AddCommGrpCat.{0} ℕ} (p q n : ℕ) (h : p + q = n)
    (x : K.X p) (y y' : L.X q) :
    tι p q n h x (y - y') = tι p q n h x y - tι p q n h x y' := by
  rw [tι, tι, tι, TensorProduct.tmul_sub, map_sub]

/-- `0 ⊗ y = 0`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.7.3.
Catalogue: ht-not-quotient-functors-p-a-a-q-a-for-a-bipointed-steiner-category. -/
theorem tι_zero_left {K L : ChainComplex AddCommGrpCat.{0} ℕ} (p q n : ℕ) (h : p + q = n)
    (y : L.X q) : tι p q n h (0 : K.X p) y = 0 := by
  rw [tι, TensorProduct.zero_tmul, map_zero]

/-- `x ⊗ 0 = 0`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.7.3.
Catalogue: ht-not-quotient-functors-p-a-a-q-a-for-a-bipointed-steiner-category. -/
theorem tι_zero_right {K L : ChainComplex AddCommGrpCat.{0} ℕ} (p q n : ℕ) (h : p + q = n)
    (x : K.X p) : tι p q n h x (0 : L.X q) = 0 := by
  rw [tι, TensorProduct.tmul_zero, map_zero]

/-- `mapBifunctorMap φ ψ` sends `x ⊗ y` to `φ x ⊗ ψ y`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.8.6.
Catalogue: ht-not-the-induced-endomorphism-h-x. -/
theorem mapBifunctorMap_tι {K K' L L' : ChainComplex AddCommGrpCat.{0} ℕ} (φ : K ⟶ K')
    (ψ : L ⟶ L') (p q n : ℕ) (h : p + q = n) (x : K.X p) (y : L.X q) :
    ((HomologicalComplex.mapBifunctorMap φ ψ AddCommGrpCat.tensorBifunctor
      (ComplexShape.down ℕ)).f n).hom (tι p q n h x y) =
        tι p q n h ((φ.f p).hom x) ((ψ.f q).hom y) :=
  congrArg (fun f => AddCommGrpCat.Hom.hom f (x ⊗ₜ[ℤ] y))
    (HomologicalComplex.ι_mapBifunctorMap φ ψ AddCommGrpCat.tensorBifunctor
      (ComplexShape.down ℕ) p q n h)

/-- The component of `ℓ_A` in degree `0` on `(a, m)`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.7.3.
Catalogue: ht-not-quotient-functors-p-a-a-q-a-for-a-bipointed-steiner-category. -/
theorem collapseF_zero (A : AugmentedDirectedComplex) (a : A.complex.X 0) (m : ℤ) :
    (collapseF A 0).hom (pr0 a m) = (show ℤ × ℤ from (A.augmentation.hom a, m)) := rfl

/-- The component of `ℓ_A` in degree `k + 1` on `(a, c)`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.7.3.
Catalogue: ht-not-quotient-functors-p-a-a-q-a-for-a-bipointed-steiner-category. -/
theorem collapseF_succ (A : AugmentedDirectedComplex) (k : ℕ) (a : A.complex.X (k + 1))
    (c : A.complex.X k) : (collapseF A (k + 1)).hom (prS k a c) = c := rfl

/-- The augmentation of `Δ¹` on a vertex is the sum of its `v₀`- and `v₁`-coefficients.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.7.3.
Catalogue: ht-not-quotient-functors-p-a-a-q-a-for-a-bipointed-steiner-category. -/
theorem augmentation_oriental_one_apply (y : (oriental 1).complex.X 0) :
    (oriental 1).augmentation.hom y = vx y + vy y := by
  obtain ⟨⟨u, x⟩, z⟩ := (show (PUnit.{1} × ℤ) × ℤ from y)
  show 0 + x + z = x + z
  rw [zero_add]

/-- The `v₀`-coefficient of `v₀` is `1`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.7.3.
Catalogue: ht-not-quotient-functors-p-a-a-q-a-for-a-bipointed-steiner-category. -/
theorem vx_v₀ : vx v₀ = 1 := rfl

/-- The `v₁`-coefficient of `v₀` is `0`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.7.3.
Catalogue: ht-not-quotient-functors-p-a-a-q-a-for-a-bipointed-steiner-category. -/
theorem vy_v₀ : vy v₀ = 0 := rfl

/-- The `v₀`-coefficient of `v₁` is `0`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.7.3.
Catalogue: ht-not-quotient-functors-p-a-a-q-a-for-a-bipointed-steiner-category. -/
theorem vx_v₁ : vx v₁ = 0 := rfl

/-- The `v₁`-coefficient of `v₁` is `1`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.7.3.
Catalogue: ht-not-quotient-functors-p-a-a-q-a-for-a-bipointed-steiner-category. -/
theorem vy_v₁ : vy v₁ = 1 := rfl

/-- The `e`-coefficient of `e` is `1`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.7.3.
Catalogue: ht-not-quotient-functors-p-a-a-q-a-for-a-bipointed-steiner-category. -/
theorem ec_e₁ : ec e₁ = 1 := rfl

/-- `p_A` on `a ⊗ y` for a vertex `a` and a vertex `y`: `pr0 (x a) (y ε(a))`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.7.3.
Catalogue: ht-not-quotient-functors-p-a-a-q-a-for-a-bipointed-steiner-category. -/
theorem squashF_tι_zero_zero {A : AugmentedDirectedComplex} (h : 0 + 0 = 0) (a : A.complex.X 0)
    (y : (oriental 1).complex.X 0) :
    (squashF 0).hom (tι 0 0 0 h a y) = pr0 (vx y • a) (vy y * A.augmentation.hom a) := by
  rw [squashF_tι]
  rfl

/-- `p_A` on `a ⊗ y` for a `(k + 1)`-cell `a` and a vertex `y`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.7.3.
Catalogue: ht-not-quotient-functors-p-a-a-q-a-for-a-bipointed-steiner-category. -/
theorem squashF_tι_succ_zero {A : AugmentedDirectedComplex} (k : ℕ) (h : k + 1 + 0 = k + 1)
    (a : A.complex.X (k + 1)) (y : (oriental 1).complex.X 0) :
    (squashF (k + 1)).hom (tι (k + 1) 0 (k + 1) h a y) = prS k (vx y • a) 0 := by
  rw [squashF_tι]
  rfl

/-- `p_A` on `a ⊗ e` for a `1`-chain `e` of `Δ¹`: the cone `a ⋆ v`, `e`-coefficient times.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.7.3.
Catalogue: ht-not-quotient-functors-p-a-a-q-a-for-a-bipointed-steiner-category. -/
theorem squashF_tι_right_one {A : AugmentedDirectedComplex} (p : ℕ) (h : p + 1 = p + 1)
    (a : A.complex.X p) (e : (oriental 1).complex.X 1) :
    (squashF (p + 1)).hom (tι p 1 (p + 1) h a e) = prS p 0 (ec e • a) := by
  rw [squashF_tι]
  rfl

/-- `p_A` vanishes on `a ⊗ y` for `y` of degree at least `2`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.7.3.
Catalogue: ht-not-quotient-functors-p-a-a-q-a-for-a-bipointed-steiner-category. -/
theorem squashF_tι_right_add_two {A : AugmentedDirectedComplex} (p q n : ℕ)
    (h : p + (q + 2) = n) (a : A.complex.X p) (y : (oriental 1).complex.X (q + 2)) :
    (squashF n).hom (tι p (q + 2) n h a y) = 0 := by
  obtain rfl : y = 0 := Subsingleton.elim _ _
  rw [tι_zero_right, map_zero]

/-- `p_{D¹}` on `a ⊗ y` for a `1`-chain `a` and a vertex `y`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.7.3.
Catalogue: ht-not-quotient-functors-p-a-a-q-a-for-a-bipointed-steiner-category. -/
theorem squashF_tι_one_zero (h : 1 + 0 = 1) (a : (oriental 1).complex.X 1)
    (y : (oriental 1).complex.X 0) : (squashF 1).hom (tι 1 0 1 h a y) = prS 0 (vx y • a) 0 :=
  squashF_tι_succ_zero 0 h a y

/-- `p_{D¹}` on `a ⊗ e` for a vertex `a` and a `1`-chain `e`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.7.3.
Catalogue: ht-not-quotient-functors-p-a-a-q-a-for-a-bipointed-steiner-category. -/
theorem squashF_tι_zero_one (h : 0 + 1 = 1) (a : (oriental 1).complex.X 0)
    (e : (oriental 1).complex.X 1) : (squashF 1).hom (tι 0 1 1 h a e) = prS 0 0 (ec e • a) :=
  squashF_tι_right_one 0 h a e

/-- `p_{D¹}` on `a ⊗ e` for two `1`-chains `a`, `e`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.7.3.
Catalogue: ht-not-quotient-functors-p-a-a-q-a-for-a-bipointed-steiner-category. -/
theorem squashF_tι_one_one (h : 1 + 1 = 2) (a e : (oriental 1).complex.X 1) :
    (squashF 2).hom (tι 1 1 2 h a e) = prS 1 0 (ec e • a) :=
  squashF_tι_right_one 1 h a e

/-- The component of `s` in degree `0` on `(x, m)`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.8.1.
Catalogue: ht-not-the-comparison-functor-s. -/
theorem sectionF_zero (x : (oriental 1).complex.X 0) (m : ℤ) :
    (sectionF 0).hom (pr0 x m) = tι 0 0 0 rfl x v₀ + m • tι 0 0 0 rfl v₁ v₁ := rfl

/-- The component of `s` in degree `1` on `(a, c)`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.8.1.
Catalogue: ht-not-the-comparison-functor-s. -/
theorem sectionF_one (a : (oriental 1).complex.X 1) (c : (oriental 1).complex.X 0) :
    (sectionF 1).hom (prS 0 a c) =
      tι 1 0 1 rfl a v₀ + tι 0 1 1 rfl c e₁ + tι 1 0 1 rfl (vx c • e₁) v₁ := rfl

/-- The component of `s` in degree `2` on `(a, c)`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.8.1.
Catalogue: ht-not-the-comparison-functor-s. -/
theorem sectionF_two (a : (oriental 1).complex.X 2) (c : (oriental 1).complex.X 1) :
    (sectionF 2).hom (prS 1 a c) = tι 1 1 2 rfl c e₁ := rfl

section Collapse

variable (A : AugmentedDirectedComplex)

/-- `ℓ_A : A ⋆ D⁰ → S(A)`, collapsing `A` to the bottom point `⊥` of the suspension: the cone
`c ⋆ v` on a cell `c` of `A` becomes the suspended cell `Sc`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.7.3.
Catalogue: ht-not-quotient-functors-p-a-a-q-a-for-a-bipointed-steiner-category. -/
noncomputable def collapse : A.coneRight ⟶ A.suspension where
  hom :=
    { f := collapseF A
      comm' := by
        rintro _ j rfl
        rcases j with _ | k
        · refine AddCommGrpCat.ext fun x => ?_
          rw [prS_eta 0 x]
          generalize (show A.complex.X 1 × A.complex.X 0 from x).1 = a
          generalize (show A.complex.X 1 × A.complex.X 0 from x).2 = c
          show (A.suspension.complex.d 1 0).hom ((collapseF A 1).hom (prS 0 a c)) =
            (collapseF A 0).hom ((A.coneRight.complex.d 1 0).hom (prS 0 a c))
          rw [coneRight_d_one_zero, collapseF_zero, collapseF_succ, susp_d_one_zero, map_sub,
            show A.augmentation.hom ((A.complex.d 1 0).hom a) = 0 from
              congrArg (fun f => f.hom a) A.d_comp_augmentation, zero_sub]
        · refine AddCommGrpCat.ext fun x => ?_
          rw [prS_eta (k + 1) x]
          generalize (show A.complex.X (k + 2) × A.complex.X (k + 1) from x).1 = a
          generalize (show A.complex.X (k + 2) × A.complex.X (k + 1) from x).2 = c
          show (A.suspension.complex.d (k + 2) (k + 1)).hom ((collapseF A (k + 2)).hom
              (prS (k + 1) a c)) =
            (collapseF A (k + 1)).hom ((A.coneRight.complex.d (k + 2) (k + 1)).hom
              (prS (k + 1) a c))
          rw [coneRight_d_succ, collapseF_succ, collapseF_succ, susp_d_succ] }
  comp_augmentation := AddCommGrpCat.ext fun x => by
    rw [pr0_eta x]
    rfl
  map_submonoid n x hx := by
    rcases n with _ | k
    · exact ⟨A.augmentation_nonneg _ hx.1, hx.2⟩
    · exact hx.2

end Collapse

section Squash

open TensorProduct

variable {A : AugmentedDirectedComplex}

private theorem d_D1 (a : (oriental 0).complex.X 1) (c : (oriental 0).complex.X 0) :
    ((oriental 1).complex.d 1 0).hom (prS 0 a c) =
      pr0 (-c) ((oriental 0).augmentation.hom c) := by
  obtain rfl : a = 0 := Subsingleton.elim _ _
  exact (coneRight_d_one_zero (A := oriental 0) 0 c).trans (by rw [map_zero, zero_sub])

private theorem vx_d (e : (oriental 1).complex.X 1) :
    vx ((oriental 1).complex.d 1 0 |>.hom e) = -ec e := by
  rw [prS_eta (A := oriental 0) 0 e, d_D1]
  generalize (show (oriental 0).complex.X 1 × (oriental 0).complex.X 0 from e).2 = c
  obtain ⟨u, t⟩ := (show PUnit.{1} × ℤ from c)
  rfl

private theorem vy_d (e : (oriental 1).complex.X 1) :
    vy ((oriental 1).complex.d 1 0 |>.hom e) = ec e := by
  rw [prS_eta (A := oriental 0) 0 e, d_D1]
  generalize (show (oriental 0).complex.X 1 × (oriental 0).complex.X 0 from e).2 = c
  obtain ⟨u, t⟩ := (show PUnit.{1} × ℤ from c)
  show (0 : PUnit →+ ℤ) u + t = t
  rw [AddMonoidHom.zero_apply, zero_add]

private theorem aug_d (A : AugmentedDirectedComplex) (a : A.complex.X 1) :
    A.augmentation.hom ((A.complex.d 1 0).hom a) = 0 :=
  congrArg (fun f => f.hom a) A.d_comp_augmentation

private theorem squash_comm (j p q : ℕ) (h : p + q = j + 1) (a : A.complex.X p)
    (y : (oriental 1).complex.X q) :
    (A.coneRight.complex.d (j + 1) j).hom ((squashF (j + 1)).hom (tι p q (j + 1) h a y)) =
      (squashF j).hom (((tensorComplex A.complex (oriental 1).complex).d (j + 1) j).hom
        (tι p q (j + 1) h a y)) := by
  rcases q with _ | _ | q
  · rcases p with _ | p
    · omega
    obtain rfl : j = p := by omega
    rw [squashF_tι_succ_zero]
    refine Eq.trans ?_ (congrArg (squashF j).hom (d_tι_left j j h a y).symm)
    rcases j with _ | j
    · rw [coneRight_d_one_zero, squashF_tι_zero_zero, map_zero, sub_zero, map_zsmul,
        show A.augmentation.hom ((A.complex.d (0 + 1) 0).hom a) = 0 from aug_d A a, mul_zero]
    · rw [coneRight_d_succ, squashF_tι_succ_zero, map_zero, smul_zero, add_zero, map_zsmul]
  · rcases p with _ | p
    · obtain rfl : j = 0 := by omega
      rw [squashF_tι_right_one]
      refine Eq.trans ?_ (congrArg (squashF 0).hom (d_tι_right 0 0 h a y).symm)
      rw [coneRight_d_one_zero, squashF_tι_zero_zero, map_zero, zero_sub, vx_d, vy_d, map_zsmul,
        smul_eq_mul, neg_smul]
    · obtain rfl : j = p + 1 := by omega
      rw [squashF_tι_right_one]
      refine Eq.trans ?_ (congrArg (squashF (p + 1)).hom (d_tι_mid p 0 (p + 1) h a y).symm)
      rw [map_add, map_zsmul, coneRight_d_succ]
      erw [squashF_tι_right_one, squashF_tι_succ_zero]
      rw [vx_d, prS_smul, smul_zero, prS_add, map_zero, zero_add, add_zero, map_zsmul, zero_add,
        smul_smul, smul_smul]
      congr 2
      ring
  · rw [squashF_tι_right_add_two, map_zero]
    obtain rfl : y = 0 := Subsingleton.elim _ _
    rw [tι_zero_right, map_zero, map_zero]

/-- `p_A : A ⊠ D¹ → A ⋆ D⁰`, collapsing `A ⊠ {1}` to the cone point `v`: `a ⊗ v₀ ↦ a`,
`a ⊗ v₁ ↦ ε(a) v`, `a ⊗ e ↦ a ⋆ v`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.7.3.
Catalogue: ht-not-quotient-functors-p-a-a-q-a-for-a-bipointed-steiner-category. -/
noncomputable def squash : A.tensor (oriental 1) ⟶ A.coneRight where
  hom :=
    { f := squashF
      comm' := by
        rintro _ j rfl
        refine HomologicalComplex.mapBifunctor.hom_ext fun p q h => AddCommGrpCat.ext fun t => ?_
        induction t using TensorProduct.induction_on with
        | zero => exact (map_zero _).trans (map_zero _).symm
        | tmul a y => exact squash_comm j p q h a y
        | add x x' hx hx' =>
          exact (map_add _ _ _).trans ((congrArg₂ (· + ·) hx hx').trans (map_add _ _ _).symm) }
  comp_augmentation := by
    refine HomologicalComplex.mapBifunctor.hom_ext fun p q h => AddCommGrpCat.ext fun t => ?_
    obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by
      have : p + q = 0 := h
      omega
    induction t using TensorProduct.induction_on with
    | zero => exact (map_zero _).trans (map_zero _).symm
    | tmul a y =>
      have e := HomologicalComplex.ι_mapBifunctorDesc (F := AddCommGrpCat.tensorBifunctor)
        (K₁ := A.complex) (K₂ := (oriental 1).complex) (c := ComplexShape.down ℕ)
        (j := 0) (fun p q _ => match p, q with
          | 0, 0 => AddCommGrpCat.ofHom (liftAddHom ((AddMonoidHom.mul.comp
              A.augmentation.hom).compl₂ (oriental 1).augmentation.hom) fun r a b => by
                show A.augmentation.hom (r • a) * (oriental 1).augmentation.hom b =
                  A.augmentation.hom a * (oriental 1).augmentation.hom (r • b)
                rw [map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul, mul_assoc, mul_left_comm])
          | _, _ => 0) 0 0 h
      refine Eq.trans ?_ (congrArg (fun f => f.hom (a ⊗ₜ[ℤ] y)) e).symm
      show A.coneRight.augmentation.hom ((squashF 0).hom (tι 0 0 0 h a y)) = _
      rw [squashF_tι_zero_zero, coneRight_augmentation, map_zsmul, smul_eq_mul]
      show _ = A.augmentation.hom a * (oriental 1).augmentation.hom y
      rw [augmentation_oriental_one_apply]
      ring
    | add x x' hx hx' =>
      exact (map_add _ _ _).trans ((congrArg₂ (· + ·) hx hx').trans (map_add _ _ _).symm)
  map_submonoid n x hx := by
    induction hx using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨p, q, h, a, ha, b, hb, rfl⟩ := hx
      subst h
      show (squashF _).hom (tι p q _ rfl a b) ∈ _
      rcases q with _ | _ | q
      · rcases p with _ | p
        · rw [squashF_tι_zero_zero]
          exact ⟨nonneg_zsmul_mem _ hb.1.2 ha, mul_nonneg hb.2 (A.augmentation_nonneg a ha)⟩
        · rw [squashF_tι_succ_zero]
          exact ⟨nonneg_zsmul_mem _ hb.1.2 ha, zero_mem _⟩
      · rw [squashF_tι_right_one]
        exact ⟨zero_mem _, nonneg_zsmul_mem _ hb.2.2 ha⟩
      · rw [squashF_tι_right_add_two]
        exact zero_mem _
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy

end Squash

/-- `q_A = ℓ_A ∘ p_A : A ⊠ D¹ → S(A)`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.7.3.
Catalogue: ht-not-quotient-functors-p-a-a-q-a-for-a-bipointed-steiner-category. -/
noncomputable def suspensionQuotient (A : AugmentedDirectedComplex) :
    A.tensor (oriental 1) ⟶ A.suspension :=
  squash ≫ collapse A

section Section

open TensorProduct

private theorem D1_decomp0 (y : (oriental 1).complex.X 0) : y = vx y • v₀ + vy y • v₁ := by
  obtain ⟨⟨u, x⟩, z⟩ := (show (PUnit.{1} × ℤ) × ℤ from y)
  show ((u, x), z) = (((x • (0 : PUnit.{1}), x • 1), x • 0) + ((z • 0, z • 0), z • 1) :
    (PUnit.{1} × ℤ) × ℤ)
  simp only [smul_zero, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero, zero_add]

private theorem D1_decomp1 (e : (oriental 1).complex.X 1) : e = ec e • e₁ := by
  obtain ⟨⟨u, w⟩, ⟨u', t⟩⟩ := (show (PUnit.{1} × PUnit.{1}) × (PUnit.{1} × ℤ) from e)
  show (((u, w), (u', t)) : (PUnit.{1} × PUnit.{1}) × (PUnit.{1} × ℤ)) =
    ((t • 0, t • 0), (t • 0, t • 1))
  simp only [smul_zero, smul_eq_mul, mul_one]

private theorem d_e₁ : ((oriental 1).complex.d 1 0).hom e₁ = v₁ - v₀ := by
  rw [D1_decomp0 ((oriental 1).complex.d 1 0 |>.hom e₁), vx_d, vy_d]
  show (-1 : ℤ) • v₀ + (1 : ℤ) • v₁ = _
  module

private theorem d10 (h : 1 + 0 = 1) (x : (oriental 1).complex.X 1) (y : (oriental 1).complex.X 0) :
    (squareComplex.d 1 0).hom (tι 1 0 1 h x y) =
      tι 0 0 0 rfl (((oriental 1).complex.d 1 0).hom x) y :=
  d_tι_left 0 0 h x y

private theorem d01 (h : 0 + 1 = 1) (x : (oriental 1).complex.X 0) (y : (oriental 1).complex.X 1) :
    (squareComplex.d 1 0).hom (tι 0 1 1 h x y) =
      tι 0 0 0 rfl x (((oriental 1).complex.d 1 0).hom y) :=
  d_tι_right 0 0 h x y

private theorem d11 (h : 1 + 1 = 2) (x y : (oriental 1).complex.X 1) :
    (squareComplex.d 2 1).hom (tι 1 1 2 h x y) =
      tι 0 1 1 rfl (((oriental 1).complex.d 1 0).hom x) y -
      tι 1 0 1 rfl x (((oriental 1).complex.d 1 0).hom y) := by
  rw [sub_eq_add_neg, ← neg_one_zsmul]
  exact d_tι_mid 0 0 1 h x y

private theorem tensor_aug (A B : AugmentedDirectedComplex) (h : 0 + 0 = 0) (a : A.complex.X 0)
    (b : B.complex.X 0) :
    (A.tensor B).augmentation.hom (tι 0 0 0 h a b) =
      A.augmentation.hom a * B.augmentation.hom b := by
  have e := HomologicalComplex.ι_mapBifunctorDesc (F := AddCommGrpCat.tensorBifunctor)
    (K₁ := A.complex) (K₂ := B.complex) (c := ComplexShape.down ℕ)
    (j := 0) (fun p q _ => match p, q with
      | 0, 0 => AddCommGrpCat.ofHom (liftAddHom ((AddMonoidHom.mul.comp
          A.augmentation.hom).compl₂ B.augmentation.hom) fun r a b => by
            show A.augmentation.hom (r • a) * B.augmentation.hom b =
              A.augmentation.hom a * B.augmentation.hom (r • b)
            rw [map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul, mul_assoc, mul_left_comm])
      | _, _ => 0) 0 0 h
  exact congrArg (fun f => f.hom (a ⊗ₜ[ℤ] b)) e

/-- `λ(Δ²) = λ(Δ¹ ⋆ D⁰)` is zero above degree `2`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.8.1.
Catalogue: ht-not-the-comparison-functor-s. -/
instance (k : ℕ) : Subsingleton ((oriental 1).coneRight.complex.X (k + 3)) :=
  inferInstanceAs
    (Subsingleton ((oriental 1).complex.X (k + 3) × (oriental 1).complex.X (k + 2)))

private theorem v₀_mem : v₀ ∈ (oriental 1).submonoid 0 :=
  show _ ∧ _ from ⟨show _ ∧ _ from ⟨zero_mem _, zero_le_one⟩, le_rfl⟩

private theorem v₁_mem : v₁ ∈ (oriental 1).submonoid 0 :=
  show _ ∧ _ from ⟨show _ ∧ _ from ⟨zero_mem _, le_rfl⟩, zero_le_one⟩

private theorem e₁_mem : e₁ ∈ (oriental 1).submonoid 1 :=
  show _ ∧ _ from ⟨show _ ∧ _ from ⟨zero_mem _, zero_mem _⟩,
    show _ ∧ _ from ⟨zero_mem _, zero_le_one⟩⟩

private theorem gen_mem (p q n : ℕ) (h : p + q = n) {a : (oriental 1).complex.X p}
    (ha : a ∈ (oriental 1).submonoid p) {b : (oriental 1).complex.X q}
    (hb : b ∈ (oriental 1).submonoid q) :
    tι p q n h a b ∈ ((oriental 1).tensor (oriental 1)).submonoid n :=
  AddSubmonoid.subset_closure ⟨p, q, h, a, ha, b, hb, rfl⟩

/-- `s : Δ² → D¹ ⊠ D¹`, with `(x, y) = (a, d)` for `a ⊗ d`: `v₀ ↦ (0, 0)`, `v₁ ↦ (1, 0)`,
`v₂ ↦ (1, 1)`, `e₀₂ ↦ v₀ ⊗ e + e ⊗ v₁` (the path through `(0, 1)`), and the `2`-cell `↦ e ⊗ e`,
from that path to the path through `(1, 0)`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.8.1.
Catalogue: ht-not-the-comparison-functor-s. -/
noncomputable def squareSection : (oriental 1).coneRight ⟶ (oriental 1).tensor (oriental 1) where
  hom :=
    { f := sectionF
      comm' := by
        rintro _ j rfl
        rcases j with _ | _ | j
        · refine AddCommGrpCat.ext fun x => ?_
          rw [prS_eta 0 x]
          generalize (show (oriental 1).complex.X 1 × (oriental 1).complex.X 0 from x).1 = a
          generalize (show (oriental 1).complex.X 1 × (oriental 1).complex.X 0 from x).2 = c
          show (squareComplex.d 1 0).hom ((sectionF 1).hom (prS 0 a c)) =
            (sectionF 0).hom (((oriental 1).coneRight.complex.d 1 0).hom (prS 0 a c))
          rw [sectionF_one, map_add, map_add, d10, d01, d10, coneRight_d_one_zero, sectionF_zero,
            d_e₁, map_zsmul, d_e₁, augmentation_oriental_one_apply]
          have hc := D1_decomp0 c
          generalize vx c = x at hc ⊢
          generalize vy c = y at hc ⊢
          subst hc
          simp only [tι_add_left, tι_sub_left, tι_sub_right, tι_smul_left]
          module
        · refine AddCommGrpCat.ext fun x => ?_
          rw [prS_eta 1 x]
          generalize (show (oriental 1).complex.X 2 × (oriental 1).complex.X 1 from x).1 = a
          generalize (show (oriental 1).complex.X 2 × (oriental 1).complex.X 1 from x).2 = c
          obtain rfl : a = 0 := Subsingleton.elim _ _
          show (squareComplex.d 2 1).hom ((sectionF 2).hom (prS 1 0 c)) =
            (sectionF 1).hom (((oriental 1).coneRight.complex.d 2 1).hom (prS 1 0 c))
          rw [sectionF_two, d11, show ((oriental 1).coneRight.complex.d 2 1).hom (prS 1 0 c) =
            prS 0 (((oriental 1).complex.d 2 1).hom 0 + (-1 : ℤ) ^ 0 • c)
              (((oriental 1).complex.d 1 0).hom c) from coneRight_d_succ 0 0 c, sectionF_one,
            map_zero, show (0 : (oriental 1).complex.X 1) + (-1 : ℤ) ^ 0 • c = c by
              rw [pow_zero, one_smul, zero_add], d_e₁]
          have hc := D1_decomp1 c
          generalize ec c = t at hc ⊢
          subst hc
          rw [map_zsmul, d_e₁, map_zsmul, map_sub, vx_v₁, vx_v₀]
          simp only [tι_sub_left, tι_sub_right, tι_smul_left]
          module
        · refine AddCommGrpCat.ext fun x => ?_
          obtain rfl : x = 0 := Subsingleton.elim _ _
          exact (map_zero _).trans (map_zero _).symm }
  comp_augmentation := AddCommGrpCat.ext fun x => by
    rw [pr0_eta x]
    generalize (show (oriental 1).complex.X 0 × ℤ from x).1 = a
    generalize (show (oriental 1).complex.X 0 × ℤ from x).2 = m
    show ((oriental 1).tensor (oriental 1)).augmentation.hom ((sectionF 0).hom (pr0 a m)) =
      (oriental 1).coneRight.augmentation.hom (pr0 a m)
    rw [sectionF_zero]
    erw [map_add, map_zsmul]
    rw [tensor_aug, tensor_aug, coneRight_augmentation, augmentation_oriental_one_apply v₀,
      augmentation_oriental_one_apply v₁, vx_v₀, vy_v₀, vx_v₁, vy_v₁, smul_eq_mul]
    ring
  map_submonoid n x hx := by
    rcases n with _ | _ | _ | n
    · rw [pr0_eta x] at hx ⊢
      generalize (show (oriental 1).complex.X 0 × ℤ from x).1 = a at hx ⊢
      generalize (show (oriental 1).complex.X 0 × ℤ from x).2 = m at hx ⊢
      obtain ⟨ha, hm⟩ := hx
      exact add_mem (gen_mem 0 0 0 rfl ha v₀_mem)
        (nonneg_zsmul_mem _ hm (gen_mem 0 0 0 rfl v₁_mem v₁_mem))
    · rw [prS_eta 0 x] at hx ⊢
      generalize (show (oriental 1).complex.X 1 × (oriental 1).complex.X 0 from x).1 = a at hx ⊢
      generalize (show (oriental 1).complex.X 1 × (oriental 1).complex.X 0 from x).2 = c at hx ⊢
      obtain ⟨ha, hc⟩ := hx
      exact add_mem (add_mem (gen_mem 1 0 1 rfl ha v₀_mem) (gen_mem 0 1 1 rfl hc e₁_mem))
        (gen_mem 1 0 1 rfl (nonneg_zsmul_mem _ hc.1.2 e₁_mem) v₁_mem)
    · rw [prS_eta 1 x] at hx ⊢
      generalize (show (oriental 1).complex.X 2 × (oriental 1).complex.X 1 from x).1 = a at hx ⊢
      generalize (show (oriental 1).complex.X 2 × (oriental 1).complex.X 1 from x).2 = c at hx ⊢
      obtain ⟨-, hc⟩ := hx
      exact gen_mem 1 1 2 rfl hc e₁_mem
    · exact zero_mem _

end Section

/-- The endomorphism `h = s ∘ q` of `D¹ ⊠ D¹`, with `q = p_{D¹}` the quotient `squash`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.8.4.
Catalogue: ht-not-the-endomorphism-h-of-the-square. -/
noncomputable def squareEndo :
    (oriental 1).tensor (oriental 1) ⟶ (oriental 1).tensor (oriental 1) :=
  squash ≫ squareSection

/-- The tensor product `f ⊠ g : A ⊠ B → A' ⊠ B'` of maps of augmented directed complexes.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.8.6.
Catalogue: ht-not-the-induced-endomorphism-h-x. -/
noncomputable def tensorHom {A A' B B' : AugmentedDirectedComplex} (f : A ⟶ A') (g : B ⟶ B') :
    A.tensor B ⟶ A'.tensor B' where
  hom := HomologicalComplex.mapBifunctorMap f.hom g.hom _ _
  comp_augmentation := by
    refine HomologicalComplex.mapBifunctor.hom_ext fun p q h => AddCommGrpCat.ext fun t => ?_
    obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by
      have : p + q = 0 := h
      omega
    induction t using TensorProduct.induction_on with
    | zero => exact (map_zero _).trans (map_zero _).symm
    | tmul a b =>
      show (A'.tensor B').augmentation.hom ((HomologicalComplex.mapBifunctorMap f.hom g.hom
        AddCommGrpCat.tensorBifunctor (ComplexShape.down ℕ) |>.f 0).hom (tι 0 0 0 h a b)) =
          (A.tensor B).augmentation.hom (tι 0 0 0 h a b)
      have hf : ∀ a, A'.augmentation.hom ((f.hom.f 0).hom a) = A.augmentation.hom a :=
        fun a => congrArg (fun φ => φ.hom a) f.comp_augmentation
      have hg : ∀ b, B'.augmentation.hom ((g.hom.f 0).hom b) = B.augmentation.hom b :=
        fun b => congrArg (fun φ => φ.hom b) g.comp_augmentation
      rw [mapBifunctorMap_tι, tensor_aug, tensor_aug, hf, hg]
    | add x x' hx hx' =>
      exact (map_add _ _ _).trans ((congrArg₂ (· + ·) hx hx').trans (map_add _ _ _).symm)
  map_submonoid n x hx := by
    induction hx using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨p, q, h, a, ha, b, hb, rfl⟩ := hx
      exact AddSubmonoid.subset_closure ⟨p, q, h, _, f.map_submonoid p a ha, _,
        g.map_submonoid q b hb, (mapBifunctorMap_tι f.hom g.hom p q n h a b).symm⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy

/-- `h_X = h ⊠ id_X : D¹ ⊠ D¹ ⊠ X → D¹ ⊠ D¹ ⊠ X`, a map of augmented directed complexes.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.8.6.
Catalogue: ht-not-the-induced-endomorphism-h-x. -/
noncomputable def squareEndoTensor (X : AugmentedDirectedComplex) :
    ((oriental 1).tensor (oriental 1)).tensor X ⟶ ((oriental 1).tensor (oriental 1)).tensor X :=
  tensorHom squareEndo (𝟙 X)

end AugmentedDirectedComplex

namespace CategoryTheory.Presheaf

/-- A presheaf of spaces is reduced if its value at the initial object is contractible.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 3.7.1.
Catalogue: ht-def-reduced-presheaf. -/
def IsReduced {C : Type} [SmallCategory C] [HasInitial C] (F : Cᵒᵖ ⥤ TopCat.{0}) : Prop :=
  ContractibleSpace (F.obj (op (⊥_ C)))

/-- `P_red(C) ⊂ P(C)`, the full subcategory of reduced presheaves.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 3.7.1.
Catalogue: ht-def-reduced-presheaf. -/
abbrev Reduced (C : Type) [SmallCategory C] [HasInitial C] : Type 1 :=
  ObjectProperty.FullSubcategory (IsReduced (C := C))

end CategoryTheory.Presheaf
