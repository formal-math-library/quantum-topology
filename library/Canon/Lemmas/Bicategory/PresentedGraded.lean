import Canon.Bicategory.Presented
import Canon.Bicategory.Graded
import Canon.Lemmas.GradedModule.Internal
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module

/-!
# Gradings of 2-categories given by generators and relations

Let `gdeg : G → ℤ` give a degree to every generating 2-morphism of a presented 2-category
`PresentedBicategory k act reg dom cod R`. A layer gets the degree of its generator and a
diagram the sum of the degrees of its layers.

* `PresentedBicategory.PreCell.homogeneousPart k gdeg n` is the span of the diagrams of degree
  `n` in the free algebra on the layers; it contains the layers and the unit, and is stable
  under products (degrees add), powers, and writing words on both sides.
* `PresentedBicategory.Hom₂.degree gdeg R a x y n` is the module of the 2-morphisms that are
  classes of homogeneous spans of diagrams of degree `n`.
* When every given relation is homogeneous, the 2-morphisms are the direct sum of these
  modules (`PresentedBicategory.Hom₂.isInternal_degree`); the resulting grading of the
  2-category is `PresentedBicategory.grading` in `Canon.Bicategory.Presented.Graded`.

The decomposition into homogeneous components is read off from the algebra map `degHom` to
Laurent polynomials over the free algebra that multiplies a layer of degree `n` by the `n`-th
power of the variable.
-/

universe u₁ u₂ u₃ u₄

open CategoryTheory

/-- A family of submodules indexed by `ι` is an internal direct sum as soon as it spans the
module and there are linear endomorphisms `π n` that restrict to the identity on the `n`-th
submodule and to zero on the others. -/
theorem DirectSum.isInternal_submodule_of_projections {ι k M : Type*} [DecidableEq ι] [Ring k]
    [AddCommGroup M] [Module k M] (A : ι → Submodule k M) (π : ι → M →ₗ[k] M)
    (hπ : ∀ n, ∀ y ∈ A n, ∀ m, π m y = if m = n then y else 0) (htop : ⨆ n, A n = ⊤) :
    DirectSum.IsInternal A := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨fun n => ?_, htop⟩
  rw [Submodule.disjoint_def]
  intro y hy hy'
  have h1 : π n y = y := by simpa using hπ n y hy n
  have h2 : (⨆ (m : ι) (_ : m ≠ n), A m) ≤ LinearMap.ker (π n) := by
    refine iSup₂_le fun m hm z hz => ?_
    rw [LinearMap.mem_ker, hπ m z hz n, if_neg (Ne.symm hm)]
  rw [← h1]
  exact LinearMap.mem_ker.1 (h2 hy')

namespace PresentedBicategory

variable {X : Type u₁} {L : Type u₂} {G : Type u₃}

section PreCell

variable (k : Type u₄) [CommRing k] (gdeg : G → ℤ)

/-- The degree of a list of layers: the sum of the degrees of its generators. -/
def layersDeg (d : List (Layer L G)) : ℤ := (d.map fun l => gdeg l.2.1).sum

/-- The empty list of layers has degree zero. -/
@[simp]
theorem layersDeg_nil : layersDeg gdeg ([] : List (Layer L G)) = 0 := rfl

/-- The degree of a list of layers is the degree of its first layer plus the degree of the
rest. -/
@[simp]
theorem layersDeg_cons (l : Layer L G) (d : List (Layer L G)) :
    layersDeg gdeg (l :: d) = gdeg l.2.1 + layersDeg gdeg d := by
  simp [layersDeg]

/-- The degree of a concatenation is the sum of the degrees. -/
theorem layersDeg_append (d e : List (Layer L G)) :
    layersDeg gdeg (d ++ e) = layersDeg gdeg d + layersDeg gdeg e := by
  simp [layersDeg]

/-- The homogeneous part of degree `n` of the free algebra on the layers, for the grading in
which the layer `(u, g, v)` has the degree `gdeg g` of its generator: the span of the products
of lists of layers of total degree `n`. -/
def PreCell.homogeneousPart (n : ℤ) : Submodule k (PreCell k L G) :=
  Submodule.span k
    {m | ∃ d : List (Layer L G), layersDeg gdeg d = n ∧ m = (d.map (FreeAlgebra.ι k)).prod}

variable {k gdeg}

/-- The product of a list of layers is homogeneous of the degree of the list. -/
theorem prod_mem_homogeneousPart (d : List (Layer L G)) :
    (d.map (FreeAlgebra.ι k)).prod ∈ PreCell.homogeneousPart k gdeg (layersDeg gdeg d) :=
  Submodule.subset_span ⟨d, rfl, rfl⟩

/-- Membership in a homogeneous part only depends on the value of the degree. -/
theorem mem_homogeneousPart_of_eq {m : PreCell k L G} {p q : ℤ}
    (hm : m ∈ PreCell.homogeneousPart k gdeg p) (h : p = q) :
    m ∈ PreCell.homogeneousPart k gdeg q :=
  h ▸ hm

/-- A layer is homogeneous of the degree of its generator. -/
theorem ι_mem_homogeneousPart (l : Layer L G) :
    FreeAlgebra.ι k l ∈ PreCell.homogeneousPart k gdeg (gdeg l.2.1) := by
  have h := prod_mem_homogeneousPart (k := k) (gdeg := gdeg) [l]
  simpa using h

/-- The unit is homogeneous of degree zero. -/
theorem one_mem_homogeneousPart : (1 : PreCell k L G) ∈ PreCell.homogeneousPart k gdeg 0 := by
  have h := prod_mem_homogeneousPart (k := k) (gdeg := gdeg) ([] : List (Layer L G))
  simpa using h

/-- Scalars are homogeneous of degree zero. -/
theorem algebraMap_mem_homogeneousPart (c : k) :
    algebraMap k (PreCell k L G) c ∈ PreCell.homogeneousPart k gdeg 0 := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ _ one_mem_homogeneousPart

/-- Products add degrees. -/
theorem mul_mem_homogeneousPart {m n : PreCell k L G} {p q : ℤ}
    (hm : m ∈ PreCell.homogeneousPart k gdeg p) (hn : n ∈ PreCell.homogeneousPart k gdeg q) :
    m * n ∈ PreCell.homogeneousPart k gdeg (p + q) := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, rfl, rfl⟩ := hm
    induction hn using Submodule.span_induction with
    | mem n hn =>
      obtain ⟨e, rfl, rfl⟩ := hn
      rw [← List.prod_append, ← List.map_append, ← layersDeg_append]
      exact prod_mem_homogeneousPart (d ++ e)
    | zero => simp
    | add n n' _ _ ihn ihn' =>
      rw [mul_add]
      exact add_mem ihn ihn'
    | smul c n _ ihn =>
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ _ ihn
  | zero => simp
  | add m m' _ _ ihm ihm' =>
    rw [add_mul]
    exact add_mem ihm ihm'
  | smul c m _ ihm =>
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ _ ihm

/-- Powers multiply the degree. -/
theorem pow_mem_homogeneousPart {m : PreCell k L G} {p : ℤ}
    (hm : m ∈ PreCell.homogeneousPart k gdeg p) (j : ℕ) :
    m ^ j ∈ PreCell.homogeneousPart k gdeg (j * p) := by
  induction j with
  | zero => simpa using one_mem_homogeneousPart (k := k) (gdeg := gdeg)
  | succ j ih =>
    rw [pow_succ]
    exact mem_homogeneousPart_of_eq (mul_mem_homogeneousPart ih hm) (by push_cast; ring)

/-- Writing words on both sides of every layer does not change the degree. -/
theorem whisk_mem_homogeneousPart (u v : List L) {m : PreCell k L G} {p : ℤ}
    (hm : m ∈ PreCell.homogeneousPart k gdeg p) :
    whisk k u v m ∈ PreCell.homogeneousPart k gdeg p := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, rfl, rfl⟩ := hm
    rw [whisk_prod]
    refine mem_homogeneousPart_of_eq (prod_mem_homogeneousPart _) ?_
    simp [layersDeg, Function.comp_def]
  | zero => simp
  | add m m' _ _ ih ih' =>
    rw [map_add]
    exact add_mem ih ih'
  | smul c m _ ih =>
    rw [map_smul]
    exact Submodule.smul_mem _ _ ih

variable (k gdeg)

/-- The algebra map that multiplies every layer by the power of the variable given by its
degree; it records the decomposition of an element into homogeneous parts. -/
noncomputable def degHom : PreCell k L G →ₐ[k] AddMonoidAlgebra (PreCell k L G) ℤ :=
  FreeAlgebra.lift k fun l => AddMonoidAlgebra.single (gdeg l.2.1) (FreeAlgebra.ι k l)

/-- The homogeneous component of degree `n` of an element of the free algebra on the layers. -/
noncomputable def proj (n : ℤ) : PreCell k L G →ₗ[k] PreCell k L G where
  toFun m := (degHom k gdeg m).coeff n
  map_add' m m' := by simp [AddMonoidAlgebra.coeff_add]
  map_smul' c m := by simp [AddMonoidAlgebra.coeff_smul]

variable {k gdeg}

/-- The degree map multiplies the product of a list of layers by the power of the variable
given by the degree of the list. -/
theorem degHom_prod (d : List (Layer L G)) :
    degHom k gdeg ((d.map (FreeAlgebra.ι k)).prod) =
      AddMonoidAlgebra.single (layersDeg gdeg d) ((d.map (FreeAlgebra.ι k)).prod) := by
  induction d with
  | nil => simp [AddMonoidAlgebra.one_def]
  | cons l d ih =>
    rw [List.map_cons, List.prod_cons, map_mul, ih, layersDeg_cons]
    simp [degHom, AddMonoidAlgebra.single_mul_single]

/-- On a homogeneous element the degree map is multiplication by a power of the variable. -/
theorem degHom_of_mem {m : PreCell k L G} {n : ℤ} (hm : m ∈ PreCell.homogeneousPart k gdeg n) :
    degHom k gdeg m = AddMonoidAlgebra.single n m := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, rfl, rfl⟩ := hm
    exact degHom_prod d
  | zero => simp
  | add m m' _ _ ih ih' => rw [map_add, ih, ih', AddMonoidAlgebra.single_add]
  | smul c m _ ih => rw [map_smul, ih, AddMonoidAlgebra.smul_single]

/-- The component of degree `m` of a homogeneous element of degree `n` is the element itself
when `m = n` and zero otherwise. -/
theorem proj_of_mem {m : PreCell k L G} {n : ℤ} (hm : m ∈ PreCell.homogeneousPart k gdeg n)
    (j : ℤ) : proj k gdeg j m = if j = n then m else 0 := by
  change (degHom k gdeg m).coeff j = _
  rw [degHom_of_mem hm, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  simp only [eq_comm]

end PreCell

section Cells

variable {k : Type u₄} [CommRing k] {act : L → X → X} {reg : G → X} {dom cod : G → List L}
variable {R : X → List L → List L → Set (PreCell k L G)} (gdeg : G → ℤ)

/-- The homogeneous components of a span of diagrams are spans of diagrams. -/
theorem proj_mem_cells {a : X} {x y : List L} {m : PreCell k L G}
    (hm : m ∈ cells k act reg dom cod a x y) (n : ℤ) :
    proj k gdeg n m ∈ cells k act reg dom cod a x y := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    rw [proj_of_mem (prod_mem_homogeneousPart d)]
    split_ifs
    · exact prod_mem_cells hd
    · exact zero_mem _
  | zero => simp
  | add m m' _ _ ih ih' =>
    rw [map_add]
    exact add_mem ih ih'
  | smul c m _ ih =>
    rw [map_smul]
    exact Submodule.smul_mem _ _ ih

/-- Interchange elements are homogeneous. -/
theorem exch_homogeneous {a : X} {x y : List L} {ρ : PreCell k L G}
    (hρ : ρ ∈ exch k act reg dom cod a x y) : ∃ n, ρ ∈ PreCell.homogeneousPart k gdeg n := by
  obtain ⟨p, g, q, g', r, -, -, h⟩ := hρ
  refine ⟨gdeg g + gdeg g', ?_⟩
  rw [h]
  have h1 := ι_mem_homogeneousPart (k := k) (gdeg := gdeg) (p, g, q ++ dom g' ++ r)
  have h2 := ι_mem_homogeneousPart (k := k) (gdeg := gdeg) (p ++ cod g ++ q, g', r)
  have h3 := ι_mem_homogeneousPart (k := k) (gdeg := gdeg) (p ++ dom g ++ q, g', r)
  have h4 := ι_mem_homogeneousPart (k := k) (gdeg := gdeg) (p, g, q ++ cod g' ++ r)
  exact sub_mem (mul_mem_homogeneousPart h1 h2)
    (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart h3 h4) (add_comm _ _))

/-- If a homogeneous element `w` gives relations when spans of diagrams are put before and
after it, then so do the homogeneous components of these products. -/
theorem proj_mul_mul_mem_ideal {a : X} {x y x₁ y₁ : List L} {w : PreCell k L G} {r : ℤ}
    (hw : w ∈ PreCell.homogeneousPart k gdeg r)
    (h : ∀ α β, α ∈ cells k act reg dom cod a x x₁ → β ∈ cells k act reg dom cod a y₁ y →
      α * w * β ∈ ideal k act reg dom cod R a x y)
    {α β : PreCell k L G} (hα : α ∈ cells k act reg dom cod a x x₁)
    (hβ : β ∈ cells k act reg dom cod a y₁ y) (n : ℤ) :
    proj k gdeg n (α * w * β) ∈ ideal k act reg dom cod R a x y := by
  induction hα using Submodule.span_induction with
  | mem α hα =>
    obtain ⟨d, hd, rfl⟩ := hα
    induction hβ using Submodule.span_induction with
    | mem β hβ =>
      obtain ⟨e, he, rfl⟩ := hβ
      rw [proj_of_mem (mul_mem_homogeneousPart (mul_mem_homogeneousPart
        (prod_mem_homogeneousPart d) hw) (prod_mem_homogeneousPart e))]
      split_ifs
      · exact h _ _ (prod_mem_cells hd) (prod_mem_cells he)
      · exact zero_mem _
    | zero => simp
    | add β β' _ _ ih ih' =>
      rw [mul_add, map_add]
      exact add_mem ih ih'
    | smul c β _ ih =>
      rw [mul_smul_comm, map_smul]
      exact Submodule.smul_mem _ _ ih
  | zero => simp
  | add α α' _ _ ih ih' =>
    rw [add_mul, add_mul, map_add]
    exact add_mem ih ih'
  | smul c α _ ih =>
    rw [smul_mul_assoc, smul_mul_assoc, map_smul]
    exact Submodule.smul_mem _ _ ih

/-- When the given relations are homogeneous, the homogeneous components of a relation are
relations. -/
theorem proj_mem_ideal
    (hR : ∀ a x y ρ, ρ ∈ R a x y → ρ ∈ cells k act reg dom cod a x y →
      ∃ n, ρ ∈ PreCell.homogeneousPart k gdeg n)
    {a : X} {x y : List L} {m : PreCell k L G} (hm : m ∈ ideal k act reg dom cod R a x y)
    (n : ℤ) : proj k gdeg n m ∈ ideal k act reg dom cod R a x y := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨u, v, x', y', ρ, α, β, hρR, hρ, hα, hβ, rfl⟩ := hm
    obtain ⟨r, hr⟩ : ∃ r, ρ ∈ PreCell.homogeneousPart k gdeg r := by
      rcases hρR with h | h
      · exact hR _ _ _ ρ h hρ
      · exact exch_homogeneous gdeg h
    exact proj_mul_mul_mem_ideal gdeg (whisk_mem_homogeneousPart u v hr)
      (fun α β hα hβ => Submodule.subset_span ⟨u, v, x', y', ρ, α, β, hρR, hρ, hα, hβ, rfl⟩)
      hα hβ n
  | zero => simp
  | add m m' _ _ ih ih' =>
    rw [map_add]
    exact add_mem ih ih'
  | smul c m _ ih =>
    rw [map_smul]
    exact Submodule.smul_mem _ _ ih

end Cells

namespace Hom₂

variable {k : Type u₄} [CommRing k] {act : L → X → X} {reg : G → X} {dom cod : G → List L}
variable (gdeg : G → ℤ) (R : X → List L → List L → Set (PreCell k L G))

/-- The 2-morphisms from `x` to `y` that are homogeneous of degree `n`: the classes of the
spans of diagrams that are homogeneous of degree `n`. -/
def degree (a : X) (x y : List L) (n : ℤ) : Submodule k (Hom₂ k act reg dom cod R a x y) :=
  ((PreCell.homogeneousPart k gdeg n).comap (cells k act reg dom cod a x y).subtype).map
    (Submodule.mkQ _)

variable {gdeg R} {a : X} {x y z : List L}

/-- A 2-morphism has degree `n` exactly when it is the class of a span of diagrams that is
homogeneous of degree `n`. -/
theorem mem_degree_iff {f : Hom₂ k act reg dom cod R a x y} {n : ℤ} :
    f ∈ degree gdeg R a x y n ↔
      ∃ (m : PreCell k L G) (hm : m ∈ cells k act reg dom cod a x y),
        m ∈ PreCell.homogeneousPart k gdeg n ∧ mk R m hm = f := by
  constructor
  · rintro ⟨⟨m, hm⟩, hmn, rfl⟩
    exact ⟨m, hm, hmn, rfl⟩
  · rintro ⟨m, hm, hmn, rfl⟩
    exact ⟨⟨m, hm⟩, hmn, rfl⟩

/-- The class of a homogeneous span of diagrams is homogeneous of the same degree. -/
theorem mk_mem_degree {m : PreCell k L G} (hm : m ∈ cells k act reg dom cod a x y) {n : ℤ}
    (hmn : m ∈ PreCell.homogeneousPart k gdeg n) : mk R m hm ∈ degree gdeg R a x y n :=
  mem_degree_iff.2 ⟨m, hm, hmn, rfl⟩

/-- The identity 2-morphism has degree zero. -/
theorem one_mem_degree (a : X) (x : List L) :
    one (act := act) (reg := reg) (dom := dom) (cod := cod) R a x ∈ degree gdeg R a x x 0 :=
  mk_mem_degree _ one_mem_homogeneousPart

/-- Vertical composition adds degrees. -/
theorem comp_mem_degree {f : Hom₂ k act reg dom cod R a x y}
    {g : Hom₂ k act reg dom cod R a y z} {p q : ℤ} (hf : f ∈ degree gdeg R a x y p)
    (hg : g ∈ degree gdeg R a y z q) : comp f g ∈ degree gdeg R a x z (p + q) := by
  obtain ⟨m, hm, hmp, rfl⟩ := mem_degree_iff.1 hf
  obtain ⟨n, hn, hnq, rfl⟩ := mem_degree_iff.1 hg
  rw [comp_mk]
  exact mk_mem_degree _ (mul_mem_homogeneousPart hmp hnq)

/-- Whiskering preserves the degree. -/
theorem whisker_mem_degree (u v : List L) {b : X} (hb : wordAct act v a = b) {x' y' : List L}
    (hx : u ++ x ++ v = x') (hy : u ++ y ++ v = y') {f : Hom₂ k act reg dom cod R b x y}
    {p : ℤ} (hf : f ∈ degree gdeg R b x y p) :
    whisker u v hb hx hy f ∈ degree gdeg R a x' y' p := by
  obtain ⟨m, hm, hmp, rfl⟩ := mem_degree_iff.1 hf
  rw [whisker_mk]
  exact mk_mem_degree _ (whisk_mem_homogeneousPart u v hmp)

/-- The homogeneous parts span the module of 2-morphisms. -/
theorem iSup_degree :
    ⨆ n, degree gdeg R a x y n = (⊤ : Submodule k (Hom₂ k act reg dom cod R a x y)) := by
  rw [eq_top_iff]
  rintro f -
  obtain ⟨m, hm, rfl⟩ := exists_mk f
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    exact Submodule.mem_iSup_of_mem (layersDeg gdeg d)
      (mk_mem_degree _ (prod_mem_homogeneousPart d))
  | zero => exact zero_mem _
  | add m m' hm hm' ih ih' => exact add_mem ih ih'
  | smul c m hm ih => exact Submodule.smul_mem _ c ih

variable (gdeg) in
/-- The homogeneous component of degree `n` of a 2-morphism, when the given relations are
homogeneous. -/
noncomputable def proj
    (hR : ∀ a x y ρ, ρ ∈ R a x y → ρ ∈ cells k act reg dom cod a x y →
      ∃ n, ρ ∈ PreCell.homogeneousPart k gdeg n)
    (a : X) (x y : List L) (n : ℤ) :
    Hom₂ k act reg dom cod R a x y →ₗ[k] Hom₂ k act reg dom cod R a x y :=
  Submodule.mapQ _ _
    ((PresentedBicategory.proj k gdeg n).restrict fun _ hm => proj_mem_cells gdeg hm n)
    fun _ hm => proj_mem_ideal gdeg hR hm n

/-- The homogeneous component of a class is the class of the homogeneous component. -/
theorem proj_mk
    (hR : ∀ a x y ρ, ρ ∈ R a x y → ρ ∈ cells k act reg dom cod a x y →
      ∃ n, ρ ∈ PreCell.homogeneousPart k gdeg n)
    {m : PreCell k L G} (hm : m ∈ cells k act reg dom cod a x y) (n : ℤ) :
    proj gdeg hR a x y n (mk R m hm) =
      mk R (PresentedBicategory.proj k gdeg n m) (proj_mem_cells gdeg hm n) :=
  rfl

/-- The component of degree `j` of a 2-morphism of degree `n` is the 2-morphism itself when
`j = n` and zero otherwise. -/
theorem proj_of_mem_degree
    (hR : ∀ a x y ρ, ρ ∈ R a x y → ρ ∈ cells k act reg dom cod a x y →
      ∃ n, ρ ∈ PreCell.homogeneousPart k gdeg n)
    {f : Hom₂ k act reg dom cod R a x y} {n : ℤ} (hf : f ∈ degree gdeg R a x y n) (j : ℤ) :
    proj gdeg hR a x y j f = if j = n then f else 0 := by
  obtain ⟨m, hm, hmn, rfl⟩ := mem_degree_iff.1 hf
  rw [proj_mk]
  split_ifs with h
  · exact mk_congr (by rw [proj_of_mem hmn, if_pos h])
  · rw [← mk_zero (R := R)]
    exact mk_congr (by rw [proj_of_mem hmn, if_neg h])

/-- When the given relations are homogeneous, the module of 2-morphisms is the direct sum of
its homogeneous parts. -/
theorem isInternal_degree
    (hR : ∀ a x y ρ, ρ ∈ R a x y → ρ ∈ cells k act reg dom cod a x y →
      ∃ n, ρ ∈ PreCell.homogeneousPart k gdeg n)
    (a : X) (x y : List L) :
    DirectSum.IsInternal
      (degree gdeg R a x y : ℤ → Submodule k (Hom₂ k act reg dom cod R a x y)) :=
  DirectSum.isInternal_submodule_of_projections _ (proj gdeg hR a x y)
    (fun _ _ hf j => proj_of_mem_degree hR hf j) iSup_degree

/-- When the given relations are homogeneous, the group of 2-morphisms is the direct sum of
its homogeneous parts. -/
theorem isInternal_toAddSubgroup_degree
    (hR : ∀ a x y ρ, ρ ∈ R a x y → ρ ∈ cells k act reg dom cod a x y →
      ∃ n, ρ ∈ PreCell.homogeneousPart k gdeg n)
    (a : X) (x y : List L) :
    DirectSum.IsInternal
      ((fun n => (degree gdeg R a x y n).toAddSubgroup) :
        ℤ → AddSubgroup (Hom₂ k act reg dom cod R a x y)) :=
  GradedModule.isInternal_of_coe_eq (fun _ => rfl) (isInternal_degree hR a x y)

end Hom₂

section Grading

variable {k : Type u₄} [CommRing k] {act : L → X → X} {reg : G → X} {dom cod : G → List L}
variable {R : X → List L → List L → Set (PreCell k L G)}

/-- Horizontal composition in a presented 2-category is additive in each variable. -/
instance locallyPreadditive :
    Bicategory.LocallyPreadditive (PresentedBicategory k act reg dom cod R) where
  whiskerLeft_add f _ _ η θ := by simpa using whiskerLeft_smul_add f (1 : k) η θ
  add_whiskerRight η θ h := by simpa using smul_add_whiskerRight (1 : k) η θ h

end Grading

end PresentedBicategory
