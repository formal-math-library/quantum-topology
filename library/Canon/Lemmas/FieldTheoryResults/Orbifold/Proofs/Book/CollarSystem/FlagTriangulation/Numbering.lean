/-
Numberings of the vertices of a flag complex.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.CollarSystem.FlagComplex
import Canon.Triangulation.Simplex
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Separation.Hausdorff

/-!
# Triangulations by flag complexes

A flag complex is a simplicial triangulation once its vertices are numbered.  The numbering puts
a vertex before those of smaller colour, so every triangle runs from colour `2` to colour `0`.

## Main definitions

* `FieldTheoryResults.Orbifold.FlagComplex.map`: a flag complex moved by a homeomorphism.
* `FieldTheoryResults.Orbifold.FlagComplex.VertexNumbering`: numberings by decreasing colour.
* `FieldTheoryResults.Orbifold.FlagComplex.VertexNumbering.triangulation`: the triangulation.
* `FieldTheoryResults.Orbifold.FlagComplex.VertexNumbering.simplexEquiv`: flags are its triangles.
-/

open Set Function AbstractSimplicialComplex
open Relation (EqvGen)

noncomputable section

namespace FieldTheoryResults.Orbifold.FlagComplex

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {F : Type}

/-- A flag complex moved by a homeomorphism. -/
def map (K : FlagComplex X F) (h : X ≃ₜ Y) : FlagComplex Y F where
  tri f := (⟨h, h.continuous⟩ : C(X, Y)).comp (K.tri f)
  adj := K.adj
  positive := K.positive
  adj_adj := K.adj_adj
  positive_adj := K.positive_adj
  surjective y := by
    obtain ⟨f, x, hx⟩ := K.surjective (h.symm y)
    exact ⟨f, x, show h (K.tri f x) = y by rw [hx, h.apply_symm_apply]⟩
  eq_iff f g y y' := h.injective.eq_iff.trans (K.eq_iff f g y y')
  simplicial f g y hy := congrArg h (K.simplicial f g y fun a ha => h.injective (hy a ha))

/-- The triangles of a moved flag complex. -/
@[simp] theorem map_tri (K : FlagComplex X F) (h : X ≃ₜ Y) (f : F)
    (y : stdSimplex ℝ (Fin 3)) : (K.map h).tri f y = h (K.tri f y) :=
  rfl

variable (K : FlagComplex X F)

/-- A numbering of the vertices in which every vertex comes before those of smaller colour. -/
structure VertexNumbering where
  /-- The number of vertices. -/
  count : ℕ
  /-- The number of the vertex of a flag of a colour. -/
  number : F → Fin 3 → Fin count
  /-- Every number is used. -/
  exists_number : ∀ v, ∃ f c, number f c = v
  /-- Vertices have equal numbers exactly when they are equal. -/
  number_eq_iff : ∀ f g c c',
    number f c = number g c' ↔ K.tri f (stdSimplex.vertex c) = K.tri g (stdSimplex.vertex c')
  /-- Larger colours come first. -/
  number_lt : ∀ f g c c', c < c' → number g c' < number f c

/-- A vertex has one colour. -/
theorem colour_eq_of_tri_vertex_eq {f g : F} {c c' : Fin 3}
    (h : K.tri f (stdSimplex.vertex c) = K.tri g (stdSimplex.vertex c')) : c = c' :=
  stdSimplex.vertex_injective (K.tri_eq_tri_iff.1 h).1

/-- The vertices of a finite flag complex can be numbered by decreasing colour. -/
theorem exists_vertexNumbering [Finite F] : Nonempty K.VertexNumbering := by
  classical
  let V := range fun p : F × Fin 3 => K.tri p.1 (stdSimplex.vertex p.2)
  have : Fintype V := (finite_range _).fintype
  let colour : V → Fin 3 := fun v => v.2.choose.2
  let mk : F → Fin 3 → V := fun f c => ⟨_, (f, c), rfl⟩
  have hcol : ∀ f c, colour (mk f c) = c := fun f c =>
    K.colour_eq_of_tri_vertex_eq (mk f c).2.choose_spec
  let a := Fintype.equivFin V
  let key : Fin (Fintype.card V) → (Fin 3)ᵒᵈ := fun i => OrderDual.toDual (colour (a.symm i))
  let e : V ≃ Fin (Fintype.card V) := a.trans (Tuple.sort key).symm
  have hord : ∀ v w, e w ≤ e v → colour v ≤ colour w := fun v w hle => by
    have := Tuple.monotone_sort key hle
    simpa [key, e, OrderDual.toDual_le_toDual] using this
  refine ⟨⟨_, fun f c => e (mk f c), fun v => ?_, fun f g c c' => ?_, fun f g c c' hc => ?_⟩⟩
  · obtain ⟨⟨f, c⟩, h⟩ := (e.symm v).2
    refine ⟨f, c, ?_⟩
    rw [show mk f c = e.symm v from Subtype.ext h, e.apply_symm_apply]
  · exact e.injective.eq_iff.trans Subtype.ext_iff
  · refine lt_of_not_ge fun hle => hc.not_ge ?_
    simpa [hcol] using hord (mk g c') (mk f c) hle

namespace VertexNumbering

variable {K} (N : K.VertexNumbering)

/-- The vertices of one flag have different numbers. -/
theorem number_injective (f : F) : Injective (N.number f) := fun _ _ h =>
  K.colour_eq_of_tri_vertex_eq ((N.number_eq_iff f f _ _).1 h)

/-- Within a flag the numbers increase as the colours decrease. -/
theorem strictMono_number_rev (f : F) : StrictMono (N.number f ∘ Fin.rev) := fun _ _ h =>
  N.number_lt f f _ _ (Fin.rev_lt_rev.2 h)

/-- The vertex set of a flag. -/
def flagVertices (f : F) : Finset (Fin N.count) :=
  Finset.univ.image (N.number f)

/-- The numbers of a flag lie in its vertex set. -/
theorem number_mem (f : F) (c : Fin 3) : N.number f c ∈ N.flagVertices f :=
  Finset.mem_image_of_mem _ (Finset.mem_univ c)

/-- A flag has three vertices. -/
theorem card_flagVertices (f : F) : (N.flagVertices f).card = 3 :=
  (Finset.card_image_of_injective _ (N.number_injective f)).trans (Fintype.card_fin 3)

/-- The coordinates at the numbered vertices of a point of a flag. -/
def place (f : F) : C(stdSimplex ℝ (Fin 3), stdSimplex ℝ (Fin N.count)) :=
  ⟨stdSimplex.map (N.number f), stdSimplex.continuous_map _⟩

/-- The coordinate at a vertex of the flag. -/
theorem place_number (f : F) (y : stdSimplex ℝ (Fin 3)) (c : Fin 3) :
    N.place f y (N.number f c) = y c := by
  show stdSimplex.map (N.number f) y (N.number f c) = y c
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_eq_single c]
  · exact fun b hb hne => absurd (N.number_injective f (Finset.mem_filter.1 hb).2) hne
  · exact fun h => absurd (by simp) h

/-- The coordinates vanish off the vertices of the flag. -/
theorem place_mem_closedFace (f : F) (y : stdSimplex ℝ (Fin 3)) :
    (N.place f y : Fin N.count → ℝ) ∈ closedFace (N.flagVertices f) :=
  map_mem_closedFace _ (N.number_mem f) y

/-- Points of two flags agree exactly when their coordinates at the vertices do. -/
theorem place_eq_place_iff {f g : F} {y y' : stdSimplex ℝ (Fin 3)} :
    N.place f y = N.place g y' ↔ K.tri f y = K.tri g y' := by
  constructor
  · intro h
    have hkey : ∀ {f g : F} {y y' : stdSimplex ℝ (Fin 3)}, N.place f y = N.place g y' →
        ∀ c, y c ≠ 0 → N.number g c = N.number f c ∧ y' c = y c := by
      intro f g y y' h c hc
      have hval : N.place g y' (N.number f c) = y c := by rw [← h, N.place_number]
      have hmem : N.number f c ∈ N.flagVertices g := by
        by_contra hn
        exact hc (hval.symm.trans ((N.place_mem_closedFace g y').2 _ hn))
      obtain ⟨c', -, hc'⟩ := Finset.mem_image.1 hmem
      obtain rfl : c' = c := K.colour_eq_of_tri_vertex_eq ((N.number_eq_iff g f c' c).1 hc')
      rw [← hc', N.place_number] at hval
      exact ⟨hc', hval⟩
    obtain rfl : y' = y := Subtype.ext (funext fun c => by
      by_cases hc : y c = 0
      · by_cases hc' : y' c = 0
        · exact hc'.trans hc.symm
        · exact (hkey h.symm c hc').2.symm
      · exact (hkey h c hc).2)
    exact K.simplicial f g y' fun a ha => (N.number_eq_iff _ _ _ _).1 (hkey h a ha).1.symm
  · intro h
    obtain ⟨rfl, hgen⟩ := (K.eq_iff f g y y').1 h
    clear h
    induction hgen with
    | rel a b hab =>
      obtain ⟨j, hj, rfl⟩ := hab
      refine Subtype.ext (funext fun v => ?_)
      show stdSimplex.map (N.number a) y v = stdSimplex.map (N.number (K.adj j a)) y v
      simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
      refine Finset.sum_congr rfl fun c _ => ?_
      rcases eq_or_ne c j with rfl | hc
      · simp [hj]
      · rw [show N.number (K.adj j a) c = N.number a c from (N.number_eq_iff _ _ _ _).2
          ((K.eq_iff _ _ _ _).2 ⟨rfl, .rel _ _ ⟨j, by simp [hc], K.adj_adj j a⟩⟩)]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- The simplices: the nonempty sets of vertices of one flag. -/
def simplices : Set (Finset (Fin N.count)) :=
  {s | s.Nonempty ∧ ∃ f, s ⊆ N.flagVertices f}

/-- The vertex set of a flag is a simplex. -/
theorem flagVertices_mem (f : F) : N.flagVertices f ∈ N.simplices :=
  ⟨⟨_, N.number_mem f 0⟩, f, Finset.Subset.refl _⟩

/-- The colour coordinates of a point of a simplex in a flag that contains it. -/
theorem exists_place_eq {f : F} {s : Finset (Fin N.count)} (hs : s ⊆ N.flagVertices f)
    {z : Fin N.count → ℝ} (hz : z ∈ closedFace s) :
    ∃ y : stdSimplex ℝ (Fin 3), (∀ c, y c = z (N.number f c)) ∧
      (N.place f y : Fin N.count → ℝ) = z := by
  have hsum : ∑ c, z (N.number f c) = 1 := by
    rw [← Finset.sum_image (f := z) (fun c _ c' _ h => N.number_injective f h),
      Finset.sum_subset (Finset.subset_univ _) fun v _ hv => hz.2 v fun h => hv ?_]
    · exact hz.1.2
    · exact hs h
  refine ⟨⟨fun c => z (N.number f c), fun c => hz.1.1 _, hsum⟩, fun c => rfl,
    funext fun v => ?_⟩
  by_cases hv : v ∈ N.flagVertices f
  · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hv
    exact N.place_number f _ c
  · exact ((N.place_mem_closedFace f _).2 v hv).trans (hz.2 v fun h => hv (hs h)).symm

variable [Finite F] [T2Space X]

/-- The coordinates at the vertices carry the space onto the realisation. -/
theorem exists_homeomorph : ∃ h : ↥(⋃ s ∈ N.simplices, closedFace s) ≃ₜ X,
    ∀ (z : ↥(⋃ s ∈ N.simplices, closedFace s)) (f : F) (y : stdSimplex ℝ (Fin 3)),
      (N.place f y : Fin N.count → ℝ) = z → h z = K.tri f y := by
  let _ : TopologicalSpace F := ⊥
  have : DiscreteTopology F := ⟨rfl⟩
  let p : F × stdSimplex ℝ (Fin 3) → X := fun q => K.tri q.1 q.2
  have hp : Continuous p := continuous_prod_of_discrete_left.2 fun f => (K.tri f).continuous
  have hps : Surjective p := fun x => by
    obtain ⟨f, y, h⟩ := K.surjective x
    exact ⟨(f, y), h⟩
  have : CompactSpace X := ⟨hps.range_eq ▸ isCompact_range hp⟩
  let q : F × stdSimplex ℝ (Fin 3) → ↥(⋃ s ∈ N.simplices, closedFace s) := fun u =>
    ⟨N.place u.1 u.2, mem_biUnion (N.flagVertices_mem u.1) (N.place_mem_closedFace u.1 u.2)⟩
  have hq : Continuous q := (continuous_prod_of_discrete_left.2 fun f =>
    continuous_subtype_val.comp (N.place f).continuous).subtype_mk _
  have hfib : ∀ u w, q u = q w ↔ p u = p w := fun u w =>
    ⟨fun h => N.place_eq_place_iff.1 (Subtype.ext (congrArg (fun z => z.1) h)),
      fun h => Subtype.ext (congrArg (fun z => z.1) (N.place_eq_place_iff.2 h))⟩
  let inv : X → ↥(⋃ s ∈ N.simplices, closedFace s) := fun x => q (hps x).choose
  have hinv : ∀ u, inv (p u) = q u := fun u => (hfib _ _).2 (hps (p u)).choose_spec
  have hbij : Bijective inv := by
    refine ⟨fun x x' h => ?_, fun z => ?_⟩
    · rw [← (hps x).choose_spec, ← (hps x').choose_spec]
      exact (hfib _ _).1 h
    · obtain ⟨s, hs, hz⟩ := mem_iUnion₂.1 z.2
      obtain ⟨f, hf⟩ := hs.2
      obtain ⟨y, -, hy⟩ := N.exists_place_eq hf hz
      exact ⟨p (f, y), (hinv (f, y)).trans (Subtype.ext hy)⟩
  have hc : Continuous inv := (Topology.IsQuotientMap.of_surjective_continuous hps hp).continuous_iff.2
    (by rwa [show inv ∘ p = q from funext hinv])
  refine ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective inv hbij) hc).symm,
    fun z f y h => ?_⟩
  rw [show z = inv (p (f, y)) from ((hinv (f, y)).trans (Subtype.ext h)).symm]
  exact Homeomorph.symm_apply_apply _ (p (f, y))

/-- The triangulation by a numbered flag complex. -/
def triangulation : TriangulationB X where
  numVertices := N.count
  faces := N.simplices
  nonempty_of_mem _ hs := hs.1
  down_closed _ hs _ hts ht := ⟨ht, hs.2.imp fun _ h => hts.trans h⟩
  singleton_mem v := by
    obtain ⟨f, c, rfl⟩ := N.exists_number v
    exact ⟨Finset.singleton_nonempty _, f, Finset.singleton_subset_iff.2 (N.number_mem f c)⟩
  toHomeomorph := N.exists_homeomorph.choose

/-- A point of a flag has its coordinates at the vertices of the flag. -/
theorem triangulation_apply (z : N.triangulation.complex.stdRealization) (f : F)
    (y : stdSimplex ℝ (Fin 3)) (h : (N.place f y : Fin N.count → ℝ) = z.1) :
    N.triangulation.toHomeomorph z = K.tri f y :=
  N.exists_homeomorph.choose_spec z f y h

/-- The triangle of a flag. -/
def flagSimplex (f : F) : N.triangulation.Simplex 2 :=
  ⟨N.flagVertices f, N.flagVertices_mem f, N.card_flagVertices f⟩

/-- The triangle of a flag in the vertex order runs through decreasing colours. -/
theorem flagSimplex_vertex (f : F) (i : Fin 3) :
    (N.flagSimplex f).vertex i = N.number f i.rev :=
  (congrFun (Finset.orderEmbOfFin_unique (f := N.number f ∘ Fin.rev) _
    (fun i => N.number_mem f i.rev) (N.strictMono_number_rev f)) i).symm

/-- The singular simplex of a flag is its triangle with the colours reversed. -/
theorem flagSimplex_toSingular (f : F) (y : stdSimplex ℝ (Fin 3)) :
    (N.flagSimplex f).toSingular y = K.tri f (stdSimplex.map Fin.rev y) := by
  refine N.triangulation_apply _ f _ ?_
  show (stdSimplex.map (N.number f) (stdSimplex.map Fin.rev y) : Fin N.count → ℝ) =
    stdSimplex.map (N.flagSimplex f).vertex y
  rw [stdSimplex.map_comp_apply]
  exact congrArg (fun g : Fin 3 → Fin N.count => (stdSimplex.map g y : Fin N.count → ℝ))
    (funext (N.flagSimplex_vertex f)).symm

/-- The flags are the triangles. -/
theorem bijective_flagSimplex : Bijective N.flagSimplex := by
  refine ⟨fun f g h => ?_, fun s => ?_⟩
  · have hv : N.number f = N.number g := funext fun c => by
      rw [← Fin.rev_rev c, ← N.flagSimplex_vertex, ← N.flagSimplex_vertex, h]
    let y : stdSimplex ℝ (Fin 3) := ⟨fun _ => 3⁻¹, fun _ => by norm_num, by
      rw [Fin.sum_const]
      norm_num⟩
    have hy : K.tri f y = K.tri g y := N.place_eq_place_iff.1 <| Subtype.ext <| by
      show (stdSimplex.map (N.number f) y : Fin N.count → ℝ) = stdSimplex.map (N.number g) y
      rw [hv]
    have hgen := (K.eq_iff f g y y).1 hy |>.2
    clear hy hv h
    induction hgen with
    | rel a b hab =>
      obtain ⟨j, hj, -⟩ := hab
      exact absurd hj (show (3 : ℝ)⁻¹ ≠ 0 by norm_num)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  · obtain ⟨f, hf⟩ := s.2.1.2
    exact ⟨f, Subtype.ext (Finset.eq_of_subset_of_card_le hf
      ((N.card_flagVertices f).trans s.2.2.symm).le).symm⟩

/-- Flags as triangles of the triangulation. -/
def simplexEquiv : F ≃ N.triangulation.Simplex 2 :=
  Equiv.ofBijective N.flagSimplex N.bijective_flagSimplex

end VertexNumbering

end FieldTheoryResults.Orbifold.FlagComplex
