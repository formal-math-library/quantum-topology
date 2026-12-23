import Canon.Bordism.Higher.StructuredBoxBordism
import Canon.Lemmas.Bordism.Higher.StructuredBoxBordism
import Canon.Lemmas.Bordism.Higher.Cap

/-!
# Tests for the bordisms embedded in a box with a tangential structure

* The conditions of the source: without the structure the tuple is a bordism embedded in a
  box; the map to `X` is continuous; the structure and its inverse are continuous; the fibres
  of the bundle, and its model fibre when the bordism is not empty, have the dimension of the
  bordism.  The empty bordism has a structure for every bundle.
* A continuous family of linear isomorphisms from the tangent spaces onto the fibres is a
  structure: its inverse is continuous as well.
* The tuples are the vertices of the levels of the space of embedded bordisms with a
  tangential structure: every structured family over the one-point extended simplex gives a
  tuple, and a tuple comes from such a family, with the same map to the total space of the
  bundle.
* Examples: the open unit cube, the thickened point, with a frame of a fibre of any bundle;
  the open unit interval with its standard framing; every bordism embedded in a box, such as
  the cap of Example 5.2 of the source, with its Gauss map to the Grassmannian and the
  tautological bundle.
* The framings `c · dt` of the open unit interval by a nowhere vanishing function `c` are the
  structures for the trivial line bundle over a point exactly when `c` is continuous.
* Non-examples: the open unit interval with the framing that changes sign at `1/2`; the open
  unit interval with its standard framing and an interval that spans a smaller box.
-/

namespace HigherBord

namespace StructuredBoxBordismSanity

open Bundle

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  {r n d : ℕ} {k : Fin d → ℕ} {I : ∀ i : Fin d, (Fin (k i + 1) → ℝ) × (Fin (k i + 1) → ℝ)}
  {M : Set ((Fin r → ℝ) × (Fin d → ℝ))} {f : M → X}
  {triv : ∀ y : M, tangentSpace M (y : (Fin r → ℝ) × (Fin d → ℝ)) ≃ₗ[ℝ] E (f y)}

/-! ### The conditions of the source -/

/-- Without the map to `X` and the isomorphism, a tuple is a bordism embedded in a box. -/
theorem isBoxBordism (h : IsStructuredBoxBordism F E r n I M f triv) : IsBoxBordism r n I M :=
  h.1

/-- The map to `X` of a tuple is continuous. -/
theorem continuous_base (h : IsStructuredBoxBordism F E r n I M f triv) : Continuous f :=
  h.2.1

/-- The structure of a tuple is a continuous map from the tangent bundle of the bordism to the
total space of `E`: the image of a tangent vector depends continuously on the vector and on
its base point. -/
theorem continuous_total (h : IsStructuredBoxBordism F E r n I M f triv) :
    Continuous fun p : {p : M × ((Fin r → ℝ) × (Fin d → ℝ)) //
        p.2 ∈ tangentSpace M (p.1 : (Fin r → ℝ) × (Fin d → ℝ))} =>
      TotalSpace.mk' F (f p.1.1) (triv p.1.1 ⟨p.1.2, p.2⟩) :=
  (Pullback.continuous_lift F E f).comp h.2.2.continuous

/-- The inverse of the structure of a tuple is continuous: the tangent vector that goes to a
vector of the pullback of `E` depends continuously on it. -/
theorem continuous_symm (h : IsStructuredBoxBordism F E r n I M f triv) :
    Continuous fun z : TotalSpace F (Bundle.Pullback f E) =>
      (((triv z.proj).symm z.2 : tangentSpace M (z.proj : (Fin r → ℝ) × (Fin d → ℝ))) :
        (Fin r → ℝ) × (Fin d → ℝ)) := by
  have h1 := (h.2.2.homeomorph _).symm.continuous
  have h2 : Continuous fun z : TotalSpace F (Bundle.Pullback f E) =>
      ((h.2.2.homeomorph _).symm z).1.2 :=
    continuous_snd.comp (continuous_subtype_val.comp h1)
  refine h2.congr fun z => ?_
  obtain ⟨p, rfl⟩ := (h.2.2.homeomorph _).surjective z
  rw [Homeomorph.symm_apply_apply]
  exact congrArg Subtype.val ((triv p.1.1).symm_apply_apply ⟨p.1.2, p.2⟩).symm

/-- The fibre of `E` over the image of a point of a tuple has the dimension of the bordism. -/
theorem finrank_fibre (h : IsStructuredBoxBordism F E r n I M f triv) (y : M) :
    Module.finrank ℝ (E (f y)) = n := by
  rw [← (triv y).finrank_eq]
  exact finrank_tangentSpace h.1.isSubmanifold y.2

/-- The bundle of a tuple with a non-empty bordism has rank the dimension of the bordism, as
the source asks of `E`. -/
theorem finrank_eq (h : IsStructuredBoxBordism F E r n I M f triv) (hne : M.Nonempty) :
    Module.finrank ℝ F = n := by
  obtain ⟨y, hy⟩ := hne
  rw [← finrank_fibre_eq (E := E) (f ⟨y, hy⟩)]
  exact finrank_fibre h ⟨y, hy⟩

/-- A continuous family of linear isomorphisms from the tangent spaces of a bordism embedded in
a box onto the fibres of `E` is an isomorphism of vector bundles: its inverse is continuous as
well, so the tuple has a tangential structure. -/
theorem isStructuredBoxBordism_of_continuous (h : IsBoxBordism r n I M) (hf : Continuous f)
    (hcont : Continuous fun p : {p : M × ((Fin r → ℝ) × (Fin d → ℝ)) //
        p.2 ∈ tangentSpace M (p.1 : (Fin r → ℝ) × (Fin d → ℝ))} =>
      TotalSpace.mk' F (f p.1.1) (triv p.1.1 ⟨p.1.2, p.2⟩)) :
    IsStructuredBoxBordism F E r n I M f triv := by
  obtain ⟨τ, hI, hM⟩ := h
  exact ⟨⟨τ, hI, hM⟩, hf, τ.isHomeomorph_tangent_of_continuous hM f hf triv hcont⟩

/-- The empty bordism has a tangential structure for every bundle, of any rank. -/
theorem isStructuredBoxBordism_empty (h : IsBoxBordism r n I ∅)
    (f : (∅ : Set ((Fin r → ℝ) × (Fin d → ℝ))) → X)
    (triv : ∀ y : (∅ : Set ((Fin r → ℝ) × (Fin d → ℝ))),
      tangentSpace (∅ : Set ((Fin r → ℝ) × (Fin d → ℝ))) (y : (Fin r → ℝ) × (Fin d → ℝ)) ≃ₗ[ℝ]
        E (f y)) :
    IsStructuredBoxBordism F E r n I ∅ f triv :=
  isStructuredBoxBordism_of_continuous h continuous_of_discreteTopology
    continuous_of_discreteTopology

/-! ### The vertices of the space of embedded bordisms with a tangential structure -/

/-- Every structured family of bordisms over the one-point extended simplex gives a tuple: its
intervals and its base, with its map to `X` and its isomorphisms read on the tangent spaces of
the base. -/
theorem isStructuredBoxBordism_of_vertex (σ : StrSimplex F E r n d k 0)
    (hM : σ.M = {x | (x.1, x.2.1) ∈ M}) :
    IsStructuredBoxBordism F E r n
      (fun i => ((fun j => (σ.I i).a j (ExtSimplex.vertex 0)),
        (fun j => (σ.I i).b j (ExtSimplex.vertex 0))))
      M (σ.tangentBase hM) (σ.tangentTriv hM) :=
  ⟨⟨σ.toPBordSimplex, fun i s => by rw [ExtSimplex.eq_vertex_zero s], hM⟩,
    σ.isHomeomorph_tangentTriv hM⟩

/-- A tuple comes from a structured family over the one-point extended simplex: one with the
same intervals, with the bordism as its base, and whose map from the vertical tangent bundle
to the total space of `E` is given by the map to `X` and the isomorphisms of the tuple. -/
theorem exists_strSimplex (h : IsStructuredBoxBordism F E r n I M f triv) :
    ∃ σ : StrSimplex F E r n d k 0,
      (∀ i s, ((fun j => (σ.I i).a j s), (fun j => (σ.I i).b j s)) = I i) ∧
        σ.M = {x | (x.1, x.2.1) ∈ M} ∧
        ∀ (q : verticalBundle σ.M) (hy : (q.1.1.1, q.1.1.2.1) ∈ M)
          (hv : q.1.2 ∈ tangentSpace M (q.1.1.1, q.1.1.2.1)),
          σ.total q = TotalSpace.mk' F (f ⟨_, hy⟩) (triv ⟨_, hy⟩ ⟨q.1.2, hv⟩) := by
  obtain ⟨τ, hI, hM⟩ := h.1
  obtain ⟨σ, rfl, hσ⟩ :=
    τ.exists_strSimplex_of_continuous hM f h.2.1 triv (continuous_total h)
  exact ⟨σ, hI, hM, hσ⟩

/-! ### Examples -/

/-- The open unit cube of `ℝ^n`, which stands for a point thickened by its `n` normal
directions, sent to a point `x` of `X` and with its tangent spaces, all equal to `ℝ^n`,
identified with the fibre of `E` over `x` by a linear isomorphism `g`, a frame of that fibre,
is an `n`-dimensional bordism with an `(X, E)`-structure. -/
theorem isStructuredBoxBordism_unit_cube [∀ x, IsTopologicalAddGroup (E x)]
    [∀ x, ContinuousSMul ℝ (E x)] (n : ℕ) (x : X) (g : (Fin n → ℝ) ≃ₗ[ℝ] E x) :
    IsStructuredBoxBordism F E 0 n (k := fun _ : Fin n => 0)
      (fun _ => ((fun _ => 0), (fun _ => 1))) {x | ∀ i, 0 < x.2 i ∧ x.2 i < 1}
      (fun _ => x) (openTriv (isOpen_unitCube n) fun _ => g) :=
  ⟨isBoxBordism_unitCube n, continuous_const,
    (PBordSimplex.box fun _ => IntSimplex.const 0 0 0 1 one_pos).isHomeomorph_openTriv_const rfl
      (isOpen_unitCube n) x g⟩

/-- The framing `c · dt` of the open unit interval, with the interval `[0, 1]`, by a nowhere
vanishing function `c` is a structure for the trivial line bundle over a point exactly when
`c` is continuous. -/
theorem isStructuredBoxBordism_intervalFraming_iff
    (c : {x : (Fin 0 → ℝ) × (Fin 1 → ℝ) | 0 < x.2 0 ∧ x.2 0 < 1} → ℝ) (hc : ∀ y, c y ≠ 0) :
    IsStructuredBoxBordism ℝ (Bundle.Trivial PUnit.{1} ℝ) 0 1 (k := fun _ : Fin 1 => 0)
      (fun _ => ((fun _ => 0), (fun _ => 1))) {x | 0 < x.2 0 ∧ x.2 0 < 1}
      (fun _ => PUnit.unit) (intervalFraming c hc) ↔ Continuous c :=
  ⟨fun h => (isHomeomorph_intervalFraming_iff c hc).1 h.2.2, fun h =>
    ⟨isBoxBordism_unitInterval, continuous_const, (isHomeomorph_intervalFraming_iff c hc).2 h⟩⟩

/-- The open unit interval with its standard framing `dt`, which sends the tangent vector
`(u, w)` to `w 0`, is a framed `1`-dimensional bordism: a bordism with a structure for the
trivial line bundle over a point. -/
theorem isStructuredBoxBordism_unit_interval :
    IsStructuredBoxBordism ℝ (Bundle.Trivial PUnit.{1} ℝ) 0 1 (k := fun _ : Fin 1 => 0)
      (fun _ => ((fun _ => 0), (fun _ => 1))) {x | 0 < x.2 0 ∧ x.2 0 < 1}
      (fun _ => PUnit.unit) (intervalFraming (fun _ => 1) fun _ => one_ne_zero) :=
  (isStructuredBoxBordism_intervalFraming_iff _ _).2 continuous_const

/-- Every bordism embedded in a box has a tangential structure for the tautological bundle over
the Grassmannian of `n`-planes of `ℝ^(r+d)`: its Gauss map, which sends a point to the tangent
plane at that point, with the isomorphisms that send a tangent vector to itself. -/
theorem exists_gauss (h : IsBoxBordism r n I M) :
    ∃ (f : M → RealGrassmannian n (EuclideanSpace ℝ (Fin r ⊕ Fin d)))
      (triv : ∀ y : M, tangentSpace M (y : (Fin r → ℝ) × (Fin d → ℝ)) ≃ₗ[ℝ]
        RealGrassmannian.Tautological n (EuclideanSpace ℝ (Fin r ⊕ Fin d)) (f y)),
      IsStructuredBoxBordism (EuclideanSpace ℝ (Fin n))
        (RealGrassmannian.Tautological n (EuclideanSpace ℝ (Fin r ⊕ Fin d))) r n I M f triv ∧
      (∀ y : M, (f y).toSubmodule =
        (tangentSpace M (y : (Fin r → ℝ) × (Fin d → ℝ))).map
          ((euclid r d).toLinearEquiv : _ →ₗ[ℝ] _)) ∧
      ∀ (y : M) (v : tangentSpace M (y : (Fin r → ℝ) × (Fin d → ℝ))),
        (triv y v).val = euclid r d v := by
  obtain ⟨f, triv, hf, htriv, hc, hh⟩ := h.exists_gauss
  exact ⟨f, triv, ⟨h, hc, hh⟩, hf, htriv⟩

/-- The cap of Example 5.2 of the source, the arc `t = 3/2 - v^2`, `0 < t` of a parabola in the
plane with the four intervals `[0, 1] ≤ [2, 3] ≤ [4, 5] ≤ [6, 7]`, has a tangential structure
for the tautological line bundle over the Grassmannian of lines of the plane: its Gauss map. -/
theorem exists_gauss_cap :
    ∃ (f : {x : (Fin 1 → ℝ) × (Fin 1 → ℝ) | x.2 0 = 3 / 2 - x.1 0 ^ 2 ∧ 0 < x.2 0} →
        RealGrassmannian 1 (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)))
      (triv : ∀ y : {x : (Fin 1 → ℝ) × (Fin 1 → ℝ) | x.2 0 = 3 / 2 - x.1 0 ^ 2 ∧ 0 < x.2 0},
        tangentSpace {x : (Fin 1 → ℝ) × (Fin 1 → ℝ) | x.2 0 = 3 / 2 - x.1 0 ^ 2 ∧ 0 < x.2 0}
          (y : (Fin 1 → ℝ) × (Fin 1 → ℝ)) ≃ₗ[ℝ]
          RealGrassmannian.Tautological 1 (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (f y)),
      IsStructuredBoxBordism (EuclideanSpace ℝ (Fin 1))
        (RealGrassmannian.Tautological 1 (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))) 1 1
        (k := fun _ : Fin 1 => 3)
        (fun _ => ((![0, 2, 4, 6] : Fin 4 → ℝ), (![1, 3, 5, 7] : Fin 4 → ℝ)))
        {x | x.2 0 = 3 / 2 - x.1 0 ^ 2 ∧ 0 < x.2 0} f triv := by
  obtain ⟨σ, hI, hM⟩ := PBordSimplex.exists_cap
  obtain ⟨f, triv, h, -, -⟩ := exists_gauss (r := 1) (n := 1) (k := fun _ : Fin 1 => 3)
    (I := fun _ => ((![0, 2, 4, 6] : Fin 4 → ℝ), (![1, 3, 5, 7] : Fin 4 → ℝ)))
    ⟨σ, fun i s => by rw [hI]; rfl, hM⟩
  exact ⟨f, triv, h⟩

/-! ### Non-examples -/

/-- The open unit interval with the framing that is `dt` below `1/2` and `-dt` from `1/2` on
is no bordism with a tangential structure: every tangent space is sent isomorphically onto the
fibre, but the framing is not continuous. -/
theorem not_isStructuredBoxBordism_flip :
    ¬ IsStructuredBoxBordism ℝ (Bundle.Trivial PUnit.{1} ℝ) 0 1 (k := fun _ : Fin 1 => 0)
      (fun _ => ((fun _ => 0), (fun _ => 1))) {x | 0 < x.2 0 ∧ x.2 0 < 1}
      (fun _ => PUnit.unit) (intervalFraming intervalFlip intervalFlip_ne_zero) := fun h =>
  not_continuous_intervalFlip ((isStructuredBoxBordism_intervalFraming_iff _ _).1 h)

/-- The open unit interval with its standard framing and the interval `[0, 1/2]` is no tuple
of the level: the interval spans the box `(0, 1/2)`, which does not contain the bordism. -/
theorem not_isStructuredBoxBordism_small_box :
    ¬ IsStructuredBoxBordism ℝ (Bundle.Trivial PUnit.{1} ℝ) 0 1 (k := fun _ : Fin 1 => 0)
      (fun _ => ((fun _ => 0), (fun _ => 1 / 2))) {x | 0 < x.2 0 ∧ x.2 0 < 1}
      (fun _ => PUnit.unit) (intervalFraming (fun _ => 1) fun _ => one_ne_zero) := by
  rintro ⟨⟨σ, hI, hM⟩, -⟩
  have hx : (((0 : Fin 0 → ℝ), (fun _ => 3 / 4 : Fin 1 → ℝ), ExtSimplex.vertex 0) :
      Total 0 1 0) ∈ σ.M := by
    rw [hM]
    change (0 : ℝ) < 3 / 4 ∧ (3 : ℝ) / 4 < 1
    norm_num
  have hb := (σ.subset_box _ hx 0).2
  have hI' := congrFun (congrArg Prod.snd (hI 0 (ExtSimplex.vertex 0))) 0
  change (σ.I 0).b 0 (ExtSimplex.vertex 0) = 1 / 2 at hI'
  change (3 : ℝ) / 4 < (σ.I 0).b (Fin.last 0) (ExtSimplex.vertex 0) at hb
  have h0 : Fin.last 0 = 0 := rfl
  rw [h0, hI'] at hb
  norm_num at hb

end StructuredBoxBordismSanity

end HigherBord
