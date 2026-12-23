import Canon.Lemmas.CobordismGeneral.ClassifyingSpace.StepData
import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The cells of the points of a realisation

Every point of the geometric realisation of a simplicial set is the image of exactly one interior
point of exactly one nondegenerate simplex, its cell.  Closed sets are tested on the characteristic
maps.

## Main definitions

* `CobordismGeneral.RealisationCell X`: a nondegenerate simplex with an interior point of it.
* `CobordismGeneral.cellAt`: the cell of a point of the realisation.

## Main results

* `CobordismGeneral.isClosed_realisation_iff`: closed sets are tested in simplices.
* `CobordismGeneral.cellAt_toTopSimplexMap`, `CobordismGeneral.toTopSimplexMap_cellAt`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet

namespace CobordismGeneral

/-- The topological simplex of an object of the simplex category. -/
abbrev Simp (n : SimplexCategory) : Type := stdSimplex ℝ (Fin (n.len + 1))

variable {X : SSet.{u}} {n m k : SimplexCategory}

/-- A set in a realisation is closed exactly when its preimages in all simplices are closed. -/
theorem isClosed_realisation_iff (U : Set (SSet.toTop.obj X)) :
    IsClosed U ↔ ∀ n (x : X.obj (op n)), IsClosed (toTopSimplexMap x ⁻¹' U) :=
  ⟨fun h _ x => h.preimage (toTopSimplexMap x).continuous, fun h =>
    isOpen_compl_iff.1 (Monodromy.isOpen_of_forall_preimage _ fun n x => (h n x).isOpen_compl)⟩

/-- A point of a topological simplex is interior when all its coordinates are positive. -/
def IsInterior (z : Simp n) : Prop :=
  ∀ i, 0 < z i

/-- A coordinate of an image is positive exactly when a positive one goes to it. -/
theorem pos_map_iff {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι → κ) (z : stdSimplex ℝ ι)
    (j : κ) : 0 < stdSimplex.map f z j ↔ ∃ i, f i = j ∧ 0 < z i := by
  classical
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_pos_iff_of_nonneg
    fun i _ => stdSimplex.zero_le z i]
  simp

/-- The image of an interior point under a map is interior exactly when the map is surjective. -/
theorem IsInterior.map_iff {f : n ⟶ m} {z : Simp n} (hz : IsInterior z) :
    IsInterior (n := m) (stdSimplex.map f.toOrderHom z) ↔ Epi f := by
  rw [SimplexCategory.epi_iff_surjective]
  exact ⟨fun h j => ((pos_map_iff _ z j).1 (h j)).imp fun i hi => hi.1,
    fun h j => (pos_map_iff _ z j).2 ((h j).imp fun i hi => ⟨hi, hz i⟩)⟩

/-- Every point of a simplex is an interior point of a face. -/
theorem exists_mono_interior (z : Simp n) :
    ∃ (k : ℕ) (δ : ⦋k⦌ ⟶ n) (w : Simp ⦋k⦌), Mono δ ∧ IsInterior w ∧
      stdSimplex.map δ.toOrderHom w = z := by
  classical
  let S : Finset (Fin (n.len + 1)) := Finset.univ.filter fun i => 0 < z i
  have hS : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    have h1 := stdSimplex.sum_eq_one z
    rw [Finset.sum_eq_zero fun i _ => le_antisymm (not_lt.1 (h (Finset.mem_univ i)))
      (stdSimplex.zero_le z i)] at h1
    exact zero_ne_one h1
  obtain ⟨k, hk⟩ : ∃ k, S.card = k + 1 := ⟨S.card - 1, (Nat.succ_pred_eq_of_pos hS.card_pos).symm⟩
  let e := S.orderEmbOfFin hk
  have hz : ∀ j, j ∉ Set.range e → z j = 0 := fun j hj => by
    rw [Finset.range_orderEmbOfFin] at hj
    exact le_antisymm (not_lt.1 fun h => hj (by simpa [S] using h)) (stdSimplex.zero_le z j)
  have hsum : ∑ i, z (e i) = 1 := by
    rw [← stdSimplex.sum_eq_one z]
    refine Fintype.sum_of_injective e e.injective (fun i => z (e i)) z hz fun i => rfl
  refine ⟨k, SimplexCategory.Hom.mk e.toOrderHom,
    ⟨fun i => z (e i), fun i => stdSimplex.zero_le z _, hsum⟩,
    SimplexCategory.mono_iff_injective.2 e.injective,
    fun i => (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem S hk i)).2, ?_⟩
  refine stdSimplex.ext (funext fun j => ?_)
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  change ∑ i ∈ Finset.univ.filter (fun i => e i = j), z (e i) = z j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hj
    rw [Finset.sum_eq_single i]
    · exact fun b hb hne => absurd (e.injective (Finset.mem_filter.1 hb).2) hne
    · exact fun h => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ i, (rfl : e i = e i)⟩) h
  · rw [hz j hj, Finset.sum_eq_zero]
    exact fun b hb => absurd ⟨b, (Finset.mem_filter.1 hb).2⟩ hj

/-- Pushing along an injection keeps the coordinates. -/
theorem map_apply_of_injective {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι → κ)
    (hf : Function.Injective f) (z : stdSimplex ℝ ι) (i : ι) :
    stdSimplex.map f z (f i) = z i := by
  classical
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  rw [Finset.sum_eq_single i]
  · exact fun b hb hne => absurd (hf (Finset.mem_filter.1 hb).2) hne
  · exact fun h => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ i, (rfl : f i = f i)⟩) h

/-- The face of which a point is an interior point, and the interior point, are unique. -/
theorem mono_interior_unique {k k' : ℕ} {δ : ⦋k⦌ ⟶ n} {δ' : ⦋k'⦌ ⟶ n} [Mono δ] [Mono δ']
    {w : Simp ⦋k⦌} {w' : Simp ⦋k'⦌} (hw : IsInterior w) (hw' : IsInterior w')
    (h : stdSimplex.map δ.toOrderHom w = stdSimplex.map δ'.toOrderHom w') :
    ∃ e : k = k', δ = eqToHom (by rw [e]) ≫ δ' ∧ HEq w w' := by
  classical
  have hr : Set.range δ.toOrderHom = Set.range δ'.toOrderHom := by
    ext j
    have key : ∀ {l : ℕ} (g : ⦋l⦌ ⟶ n) (v : Simp ⦋l⦌), IsInterior v →
        (0 < stdSimplex.map g.toOrderHom v j ↔ j ∈ Set.range g.toOrderHom) := fun g v hv =>
      (pos_map_iff _ v j).trans ⟨fun ⟨i, hi⟩ => ⟨i, hi.1⟩, fun ⟨i, hi⟩ => ⟨i, hi, hv i⟩⟩
    rw [← key δ w hw, ← key δ' w' hw', h]
  have i₁ : Function.Injective δ.toOrderHom := SimplexCategory.mono_iff_injective.1 inferInstance
  have i₂ : Function.Injective δ'.toOrderHom := SimplexCategory.mono_iff_injective.1 inferInstance
  obtain rfl : k = k' := by
    have := congrArg Nat.card (congrArg Set.Elem hr)
    rw [Nat.card_range_of_injective i₁, Nat.card_range_of_injective i₂] at this
    simpa using this
  have hδ : δ = δ' := by
    ext a : 3
    exact congrFun ((StrictMono.range_inj (δ.toOrderHom.monotone.strictMono_of_injective i₁)
      (δ'.toOrderHom.monotone.strictMono_of_injective i₂)).1 hr) a
  subst hδ
  refine ⟨rfl, by simp, heq_of_eq ?_⟩
  ext i
  have h1 := DFunLike.congr_fun h (δ.toOrderHom i)
  rwa [map_apply_of_injective _ i₁, map_apply_of_injective _ i₁] at h1

/-- A nondegenerate simplex of a simplicial set with an interior point of it. -/
structure RealisationCell (X : SSet.{u}) : Type u where
  /-- The dimension. -/
  dim : ℕ
  /-- The nondegenerate simplex. -/
  simplex : X.nonDegenerate dim
  /-- The point. -/
  coord : Simp ⦋dim⦌
  /-- The point is interior. -/
  interior : IsInterior coord

/-- The cell `c` reads the point `z` of the simplex `x`: `z` is interior to a face of `x` that
collapses onto the simplex of `c`, taking `z` to the point of `c`. -/
def Reads (x : X.obj (op n)) (z : Simp n) (c : RealisationCell X) : Prop :=
  ∃ (k : ℕ) (δ : ⦋k⦌ ⟶ n) (σ : ⦋k⦌ ⟶ ⦋c.dim⦌) (w : Simp ⦋k⦌), Mono δ ∧ IsInterior w ∧
    stdSimplex.map δ.toOrderHom w = z ∧ stdSimplex.map σ.toOrderHom w = c.coord ∧
    X.map δ.op x = X.map σ.op c.simplex.1

/-- Every point of a simplex is read by a cell. -/
theorem exists_reads (x : X.obj (op n)) (z : Simp n) : ∃ c, Reads x z c := by
  obtain ⟨k, δ, w, hδ, hw, rfl⟩ := exists_mono_interior z
  obtain ⟨d, σ, hσ, y, hy⟩ := X.exists_nonDegenerate (X.map δ.op x)
  exact ⟨⟨d, y, stdSimplex.map σ.toOrderHom w, hw.map_iff.2 hσ⟩, k, δ, σ, w, hδ, hw, rfl, rfl, hy⟩

/-- A cell reading a point has that point as its image. -/
theorem Reads.toTopSimplexMap_eq {x : X.obj (op n)} {z : Simp n} {c : RealisationCell X}
    (h : Reads x z c) : toTopSimplexMap x z = toTopSimplexMap c.simplex.1 c.coord := by
  obtain ⟨k, δ, σ, w, hδ, hw, rfl, hc, he⟩ := h
  rw [← hc]
  exact (toTopSimplexMap_map δ x w).symm.trans
    ((congrArg (fun y => toTopSimplexMap y w) he).trans (toTopSimplexMap_map σ _ w))

/-- The cells that read a point along a map of simplices agree. -/
theorem Reads.eq_of_map {x : X.obj (op m)} {f : n ⟶ m} {z : Simp n} {c c' : RealisationCell X}
    (h : Reads (X.map f.op x) z c) (h' : Reads x (stdSimplex.map f.toOrderHom z) c') : c = c' := by
  obtain ⟨k, δ, σ, w, hδ, hw, rfl, hc, he⟩ := h
  obtain ⟨k', δ', σ', w', hδ', hw', hz', hc', he'⟩ := h'
  obtain ⟨d, y, v, hv⟩ := c
  obtain ⟨d', y', v', hv'⟩ := c'
  have hσ : Epi σ := hw.map_iff.1 (hc.symm ▸ hv)
  let e := Limits.factorThruImage (δ ≫ f)
  let ι := Limits.image.ι (δ ≫ f)
  have hι : stdSimplex.map ι.toOrderHom (stdSimplex.map e.toOrderHom w) =
      stdSimplex.map δ'.toOrderHom w' := by
    rw [hz', stdSimplex.map_comp_apply, stdSimplex.map_comp_apply]
    exact congrArg (fun g => stdSimplex.map g w)
      (congrArg (fun g : ⦋k⦌ ⟶ m => (g.toOrderHom : Fin (k + 1) → Fin (m.len + 1)))
        (Limits.image.fac (δ ≫ f)))
  have he₀ : IsInterior (stdSimplex.map e.toOrderHom w) := hw.map_iff.2 inferInstance
  obtain ⟨r, hr, hr'⟩ := mono_interior_unique (k := (Limits.image (δ ≫ f)).len) (δ := ι) (δ' := δ')
    he₀ hw' hι
  subst r
  have hw₀ : stdSimplex.map e.toOrderHom w = w' := eq_of_heq hr'
  rw [eqToHom_refl, Category.id_comp] at hr
  have h2 : X.map δ.op (X.map f.op x) = X.map (e ≫ σ').op y'.1 := by
    calc X.map δ.op (X.map f.op x) = X.map (δ ≫ f).op x := by simp
      _ = X.map (e ≫ δ').op x := by
        rw [← hr]
        exact congrArg (fun g : ⦋k⦌ ⟶ m => X.map g.op x) (Limits.image.fac (δ ≫ f)).symm
      _ = X.map (e ≫ σ').op y'.1 := by simp [he']
  have : Epi (e ≫ σ') := by
    have : Epi σ' := hw'.map_iff.1 (hc'.symm ▸ hv')
    exact epi_comp _ _
  obtain rfl := X.unique_nonDegenerate_dim _ σ y he (e ≫ σ') y' h2
  obtain rfl := X.unique_nonDegenerate_simplex _ σ y he (e ≫ σ') y' h2
  obtain rfl := X.unique_nonDegenerate_map _ σ y he (e ≫ σ') y h2
  congr 1
  exact hc.symm.trans ((stdSimplex.map_comp_apply e.toOrderHom σ'.toOrderHom w).symm.trans
    ((congrArg (stdSimplex.map σ'.toOrderHom) hw₀).trans hc'))

/-- At most one cell reads a point. -/
theorem Reads.eq {x : X.obj (op n)} {z : Simp n} {c c' : RealisationCell X}
    (h : Reads x z c) (h' : Reads x z c') : c = c' := by
  refine Reads.eq_of_map (x := x) (f := 𝟙 n) (z := z) ?_ ?_
  · simpa using h
  · simpa using h'

/-- The cells of the points of a realisation form a function. -/
theorem exists_cellAt : ∃ g : SSet.toTop.obj X → RealisationCell X,
    ∀ (n : SimplexCategory) (x : X.obj (op n)) (z : Simp n),
      g (toTopSimplexMap x z) = (exists_reads x z).choose := by
  let : TopologicalSpace (RealisationCell X) := ⊤
  obtain ⟨g, hg⟩ := Monodromy.exists_continuousMap_toTopSimplexMap (X := X)
    (TopCat.of (RealisationCell X))
    (fun {n} x => ⟨fun z => (exists_reads x z).choose, continuous_top⟩)
    fun {n m} f x z => (exists_reads (X.map f.op x) z).choose_spec.eq_of_map
      (exists_reads x (stdSimplex.map f.toOrderHom z)).choose_spec
  exact ⟨g, hg⟩

/-- The cell of a point of a realisation. -/
noncomputable def cellAt : SSet.toTop.obj X → RealisationCell X :=
  exists_cellAt.choose

/-- The cell of a point is the cell that reads any of its representatives. -/
theorem cellAt_toTopSimplexMap {x : X.obj (op n)} {z : Simp n} {c : RealisationCell X}
    (h : Reads x z c) : cellAt (toTopSimplexMap x z) = c :=
  (exists_cellAt.choose_spec n x z).trans ((exists_reads x z).choose_spec.eq h)

/-- A point is the image of its cell. -/
theorem toTopSimplexMap_cellAt (p : SSet.toTop.obj X) :
    toTopSimplexMap (cellAt p).simplex.1 (cellAt p).coord = p := by
  obtain ⟨n, x, z, rfl⟩ := exists_toTopSimplexMap_eq p
  obtain ⟨c, hc⟩ := exists_reads x z
  rw [cellAt_toTopSimplexMap hc, ← hc.toTopSimplexMap_eq]

end CobordismGeneral
