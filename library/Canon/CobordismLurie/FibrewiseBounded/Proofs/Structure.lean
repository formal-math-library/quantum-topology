import Canon.CobordismLurie.FibrewiseBounded.Proofs.Calculus
import Canon.CobordismLurie.FibrewiseSimplex
import Canon.Lemmas.CobordismLurie.FibrewiseBounded.Structured

/-!
# Structures on compressed families of bordisms

The compression of `CobordismLurie.Compression` carries a structure on a family of bordisms to
one on the compressed family: a point comes from its expansion, a vertical vector from its
division by the derivatives, and the values in the bundle stay.  Nothing here needs the family to
be bounded.

## Main definitions

* `CobordismLurie.Compression.expand`: the inverse of the compression on its image.
* `CobordismLurie.Compression.graphOf`: the graph in `ℝ^∞` of a structure on a family.

## Main results

* `CobordismLurie.Compression.exists_structure_total`: the structure on a compressed family,
  whose graph is the compressed graph.
* `CobordismLurie.Compression.exists_fibStrSimplex`: a compressed fibrewise bounded structured
  family is one.
* `CobordismLurie.Compression.exists_strSimplex`: when its image in `ℝ^r` is bounded it is a
  structured simplex of the spaces of uniformly bounded bordisms.
-/

open Bundle HigherBord

namespace CobordismLurie.Compression

variable {r n d l : ℕ} {k : Fin d → ℕ}

/-- The inverse of the compression of `ℝ^r × ℝ^d × |Δ^l|_e` on its image. -/
noncomputable def expand (w : Fin (l + 1) → ℝ) (y : Total r d l) : Total r d l :=
  (fun i => unscale (ExtSimplex.stepTime w y.2.2) (y.1 i), y.2)

/-- The derivative of the compression at the point `x` on vertical vectors. -/
noncomputable def vecEquiv (w : Fin (l + 1) → ℝ) (x : Total r d l) :
    ((Fin r → ℝ) × (Fin d → ℝ)) ≃ₗ[ℝ] ((Fin r → ℝ) × (Fin d → ℝ)) where
  toFun v := (fun i => slope (ExtSimplex.stepTime w x.2.2) (x.1 i) * v.1 i, v.2)
  map_add' _ _ := Prod.ext (funext fun _ => mul_add _ _ _) rfl
  map_smul' _ _ := Prod.ext (funext fun _ => mul_left_comm _ _ _) rfl
  invFun v := (fun i => (slope (ExtSimplex.stepTime w x.2.2) (x.1 i))⁻¹ * v.1 i, v.2)
  left_inv _ := Prod.ext (funext fun _ => inv_mul_cancel_left₀ (slope_pos _ _).ne' _) rfl
  right_inv _ := Prod.ext (funext fun _ => mul_inv_cancel_left₀ (slope_pos _ _).ne' _) rfl

/-- The inverse derivative divides the coordinates by the derivatives. -/
theorem vecEquiv_symm_apply (w : Fin (l + 1) → ℝ) (x : Total r d l)
    (v : (Fin r → ℝ) × (Fin d → ℝ)) :
    (vecEquiv w x).symm v =
      (fun i => (slope (ExtSimplex.stepTime w x.2.2) (x.1 i))⁻¹ * v.1 i, v.2) :=
  rfl

/-- Expanding a compressed point gives the point back. -/
theorem expand_total (w : Fin (l + 1) → ℝ) (x : Total r d l) : expand w (total w x) = x :=
  Prod.ext (funext fun _ => unscale_scale _ _) rfl

/-- Expansion maps a compressed set back into the set. -/
theorem expand_mem {w : Fin (l + 1) → ℝ} {M : Set (Total r d l)} {y : Total r d l}
    (hy : y ∈ total w '' M) : expand w y ∈ M := by
  obtain ⟨x, hx, rfl⟩ := hy
  rwa [expand_total]

/-- Compressing the expansion of a compressed point gives the point back. -/
theorem total_expand {w : Fin (l + 1) → ℝ} {M : Set (Total r d l)} {y : Total r d l}
    (hy : y ∈ total w '' M) : total w (expand w y) = y := by
  obtain ⟨x, hx, rfl⟩ := hy
  rw [expand_total]

/-- Expansion is continuous on a compressed set. -/
theorem continuousOn_expand (w : Fin (l + 1) → ℝ) (M : Set (Total r d l)) :
    ContinuousOn (expand w) (total w '' M) :=
  (continuousOn_unscale_total w).mono (Set.image_subset_range _ _)

/-- The derivative of the compression depends continuously on a continuous time and point. -/
theorem continuous_slope_comp {Z : Type*} [TopologicalSpace Z] {f g : Z → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun z => slope (f z) (g z) :=
  continuous_slope.comp (hf.prodMk hg)

/-- The inverse derivative applied to the vector is continuous in the point and the vector. -/
theorem continuous_vecEquiv_symm (w : Fin (l + 1) → ℝ) :
    Continuous fun p : Total r d l × ((Fin r → ℝ) × (Fin d → ℝ)) =>
      (vecEquiv w p.1).symm p.2 := by
  simp only [vecEquiv_symm_apply]
  have hx : ∀ i : Fin r,
      Continuous fun p : Total r d l × ((Fin r → ℝ) × (Fin d → ℝ)) => p.1.1 i := fun i => by
    fun_prop
  have hu : ∀ i : Fin r,
      Continuous fun p : Total r d l × ((Fin r → ℝ) × (Fin d → ℝ)) => p.2.1 i := fun i => by
    fun_prop
  have ht : Continuous fun p : Total r d l × ((Fin r → ℝ) × (Fin d → ℝ)) =>
      ExtSimplex.stepTime w p.1.2.2 :=
    Continuous.comp' (g := fun x : Total r d l => ExtSimplex.stepTime w x.2.2) (continuous_time w)
      continuous_fst
  refine Continuous.prodMk (continuous_pi fun i => Continuous.mul (Continuous.inv₀ ?_ ?_) (hu i))
    (by fun_prop)
  · exact continuous_slope_comp ht (hx i)
  · exact fun p => (slope_pos (ExtSimplex.stepTime w p.1.2.2) (p.1.1 i)).ne'

/-- Expansion and division by the derivatives take vertical vectors of a compressed family to
vertical vectors of the family. -/
theorem symm_mem_verticalSpace {J : ∀ i, IntSimplex (k i) l} {M : Set (Total r d l)}
    (hM : IsFamily n J M) (w : Fin (l + 1) → ℝ) {y : Total r d l} (hy : y ∈ total w '' M)
    {u : (Fin r → ℝ) × (Fin d → ℝ)} (hu : u ∈ verticalSpace (total w '' M) y) :
    (vecEquiv w (expand w y)).symm u ∈ verticalSpace M (expand w y) := by
  obtain ⟨x, hx, rfl⟩ := hy
  obtain ⟨v, hv, h1, h2⟩ := (mem_verticalSpace_total hM w hx u).1 hu
  rw [expand_total]
  have h : vecEquiv w x v = u := Prod.ext h1 h2
  rwa [← h, LinearEquiv.symm_apply_apply]

/-- The derivative takes vertical vectors of a family to those of the compressed family. -/
theorem vecEquiv_mem_verticalSpace {J : ∀ i, IntSimplex (k i) l} {M : Set (Total r d l)}
    (hM : IsFamily n J M) (w : Fin (l + 1) → ℝ) {x : Total r d l} (hx : x ∈ M)
    {v : (Fin r → ℝ) × (Fin d → ℝ)} (hv : v ∈ verticalSpace M x) :
    vecEquiv w x v ∈ verticalSpace (total w '' M) (total w x) :=
  (mem_verticalSpace_total hM w hx _).2 ⟨v, hv, rfl, rfl⟩

variable {X : Type} {F : Type} {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]

variable (F) in
/-- The graph in `ℝ^∞` of a map to the base and isomorphisms on vertical tangent spaces. -/
def graphOf {M : Set (Total r d l)} (base : M → X)
    (triv : ∀ x : M, verticalSpace M x ≃ₗ[ℝ] E (base x)) : Set (GraphInf F E d l) :=
  Set.range fun q : verticalBundle M =>
    ((q.1.1.toInf, (extendZero r q.1.2.1, q.1.2.2)),
      TotalSpace.mk' F (base ⟨q.1.1, q.2.1⟩) (triv ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩))

omit [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] in
/-- Compressing a point of the graph of a structure moves the point and the vector as the
compression does. -/
theorem graph_toInf (w : Fin (l + 1) → ℝ) (x : Total r d l) (v : (Fin r → ℝ) × (Fin d → ℝ))
    (e : TotalSpace F E) :
    graph w (((x.toInf, (extendZero r v.1, v.2)), e) : GraphInf F E d l) =
      (((total w x).toInf, (extendZero r (vecEquiv w x v).1, (vecEquiv w x v).2)), e) := by
  refine Prod.ext (Prod.ext (toInf_total w x).symm (Prod.ext (funext fun i => ?_) rfl)) rfl
  simp only [graph, vecEquiv, Total.toInf, extendZero, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk]
  split_ifs <;> simp

/-- The data of a structure agree at equal points and vectors. -/
theorem mk_congr {M : Set (Total r d l)} (base : M → X)
    (triv : ∀ x : M, verticalSpace M x ≃ₗ[ℝ] E (base x)) {q q' : verticalBundle M}
    (h : q.1 = q'.1) :
    (TotalSpace.mk' F (base ⟨q.1.1, q.2.1⟩) (triv ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩) :
        TotalSpace F E) =
      TotalSpace.mk' F (base ⟨q'.1.1, q'.2.1⟩) (triv ⟨q'.1.1, q'.2.1⟩ ⟨q'.1.2, q'.2.2⟩) := by
  obtain rfl : q = q' := Subtype.ext h
  rfl

variable [TopologicalSpace X] [TopologicalSpace (TotalSpace F E)]

/-- **A structure on a family gives one on the compressed family**, with the compressed graph. -/
theorem exists_structure_total {J : ∀ i, IntSimplex (k i) l} {M : Set (Total r d l)}
    (hM : IsFamily n J M) (base : M → X) (hbase : Continuous base)
    (triv : ∀ x : M, verticalSpace M x ≃ₗ[ℝ] E (base x))
    (hcont : Continuous fun q : verticalBundle M =>
      TotalSpace.mk' F (base ⟨q.1.1, q.2.1⟩) (triv ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩))
    (w : Fin (l + 1) → ℝ) :
    ∃ (base' : total w '' M → X)
      (triv' : ∀ y : total w '' M, verticalSpace (total w '' M) y ≃ₗ[ℝ] E (base' y)),
      Continuous base' ∧
      Continuous (fun q : verticalBundle (total w '' M) =>
        TotalSpace.mk' F (base' ⟨q.1.1, q.2.1⟩) (triv' ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩)) ∧
      graphOf F base' triv' = graph w '' graphOf F base triv := by
  let ex : total w '' M → M := fun y => ⟨expand w y.1, expand_mem y.2⟩
  have hex : Continuous ex :=
    (continuousOn_iff_continuous_domRestrict.1 (continuousOn_expand w M)).subtype_mk _
  have hmap : ∀ y : total w '' M,
      (verticalSpace (total w '' M) (y : Total r d l)).map
          ((vecEquiv w (expand w y.1)).symm : _ →ₗ[ℝ] _) = verticalSpace M (expand w y.1) := by
    intro y
    refine le_antisymm ?_ fun v hv => ⟨vecEquiv w (expand w y.1) v, ?_,
      LinearEquiv.symm_apply_apply _ _⟩
    · rintro _ ⟨u, hu, rfl⟩
      exact symm_mem_verticalSpace hM w y.2 hu
    · have h := vecEquiv_mem_verticalSpace hM w (expand_mem y.2) hv
      rwa [total_expand y.2] at h
  let down : ∀ y : total w '' M,
      verticalSpace (total w '' M) (y : Total r d l) ≃ₗ[ℝ] verticalSpace M (ex y : Total r d l) :=
    fun y => (vecEquiv w (expand w y.1)).symm.ofSubmodules _ _ (hmap y)
  refine ⟨fun y => base (ex y), fun y => (down y).trans (triv (ex y)), hbase.comp hex, ?_, ?_⟩
  · let φ : verticalBundle (total w '' M) → verticalBundle M := fun q =>
      ⟨((ex ⟨q.1.1, q.2.1⟩ : Total r d l), (vecEquiv w (expand w q.1.1)).symm q.1.2),
        expand_mem q.2.1, symm_mem_verticalSpace hM w q.2.1 q.2.2⟩
    have h1 : Continuous fun q : verticalBundle (total w '' M) =>
        ((ex ⟨q.1.1, q.2.1⟩ : M) : Total r d l) :=
      continuous_subtype_val.comp (hex.comp
        ((continuous_fst.comp continuous_subtype_val).subtype_mk _))
    have hφ : Continuous φ :=
      (h1.prodMk ((continuous_vecEquiv_symm w).comp
        (h1.prodMk (continuous_snd.comp continuous_subtype_val)))).subtype_mk _
    exact hcont.comp hφ
  · ext z
    constructor
    · rintro ⟨q, rfl⟩
      refine ⟨_, ⟨⟨(expand w q.1.1, (vecEquiv w (expand w q.1.1)).symm q.1.2),
        expand_mem q.2.1, symm_mem_verticalSpace hM w q.2.1 q.2.2⟩, rfl⟩, ?_⟩
      rw [graph_toInf, total_expand q.2.1, LinearEquiv.apply_symm_apply]
      rfl
    · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
      refine ⟨⟨(total w q.1.1, vecEquiv w q.1.1 q.1.2), Set.mem_image_of_mem _ q.2.1,
        vecEquiv_mem_verticalSpace hM w q.2.1 q.2.2⟩, ?_⟩
      rw [graph_toInf]
      refine Prod.ext rfl ?_
      have he : ((expand w (total w q.1.1),
          (vecEquiv w (expand w (total w q.1.1))).symm (vecEquiv w q.1.1 q.1.2)) :
            Total r d l × ((Fin r → ℝ) × (Fin d → ℝ))) = q.1 := by
        rw [expand_total, LinearEquiv.symm_apply_apply]
      exact mk_congr base triv (q' := q)
        (q := ⟨(expand w (total w q.1.1),
          (vecEquiv w (expand w (total w q.1.1))).symm (vecEquiv w q.1.1 q.1.2)),
          expand_mem (Set.mem_image_of_mem _ q.2.1),
          symm_mem_verticalSpace hM w (Set.mem_image_of_mem _ q.2.1)
            (vecEquiv_mem_verticalSpace hM w q.2.1 q.2.2)⟩) he

variable [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- A compressed fibrewise bounded structured family is one, with the compressed graph. -/
theorem exists_fibStrSimplex (σ : FibStrSimplex F E r n d k l) (w : Fin (l + 1) → ℝ) :
    ∃ τ : FibStrSimplex F E r n d k l, τ.I = σ.I ∧ τ.graphInf = graph w '' σ.graphInf := by
  have hM : IsFamily n σ.I σ.M :=
    ⟨σ.subset_box, σ.proper, σ.submersion, σ.cut_submersive⟩
  obtain ⟨base', triv', hb', hc', hG⟩ :=
    exists_structure_total (F := F) hM σ.base σ.continuous_base σ.triv σ.continuous_total w
  have h' := isFamily_total hM w
  have hbd : ∀ s : ExtSimplex l, Bornology.IsBounded
      (Prod.fst '' {x : Total r d l | x ∈ total w '' σ.M ∧ x.2.2 = s}) := fun s => by
    refine (isBounded_fst_image_total w (σ.isBounded_fibre s)).subset (Set.image_mono ?_)
    rintro _ ⟨⟨x, hx, rfl⟩, hs⟩
    exact ⟨x, ⟨hx, hs⟩, rfl⟩
  exact ⟨⟨⟨σ.I, total w '' σ.M, h'.subset_box, hbd, fun _ hx hbox => h'.mem_of_mem_closure hx hbox,
    h'.proper, h'.submersion, h'.cut_submersive⟩, base', hb', triv',
    isHomeomorph_verticalBundle h'.submersion base' triv' hc'⟩, rfl, hG⟩

/-- A compressed fibrewise bounded structured family whose image in `ℝ^r` is bounded is a
structured simplex of the spaces of uniformly bounded bordisms, with the compressed graph. -/
theorem exists_strSimplex (σ : FibStrSimplex F E r n d k l) (w : Fin (l + 1) → ℝ)
    (hb : Bornology.IsBounded (Prod.fst '' (total w '' σ.M))) :
    ∃ τ : StrSimplex F E r n d k l, τ.I = σ.I ∧ τ.graphInf = graph w '' σ.graphInf := by
  have hM : IsFamily n σ.I σ.M :=
    ⟨σ.subset_box, σ.proper, σ.submersion, σ.cut_submersive⟩
  obtain ⟨base', triv', hb', hc', hG⟩ :=
    exists_structure_total (F := F) hM σ.base σ.continuous_base σ.triv σ.continuous_total w
  exact ⟨StrSimplex.ofContinuous ((isFamily_total hM w).toPBord hb) base' hb' triv' hc', rfl, hG⟩

end CobordismLurie.Compression
