/-
Parts of triangulated bordisms.
-/
import Canon.DefectTQFT.Orbifold.DualGraph
import Canon.DefectTQFT.Orbifold.Proofs.Family.Renumber
import Canon.DefectTQFT.Orbifold.Proofs.Family.States
import Canon.DefectTQFT.Orbifold.Proofs.Family.IsSum
import Canon.DefectTQFT.Orbifold.Proofs.Family.Coherence
import Canon.Lemmas.CGP.DiffeomorphicEquivalence

/-!
# Parts of triangulated bordisms

A triangulated bordism is a part of a second one when its vertices go increasingly to vertices of
the second, with a union of components as image, compatibly with the points, the signs and the
ends.  Simplices, barycentric coordinates and Euler weights of a part are read in the whole, and
two bordisms with given triangulations of their ends are the parts of a triangulation of their
disjoint union.

## Main definitions

* `FieldTheoryResults.Orbifold.IsPart`: a part of a triangulated bordism.
* `FieldTheoryResults.Orbifold.IsPart.mapSimplex`: a simplex of a part, in the whole.

## Main results

* `FieldTheoryResults.Orbifold.IsPart.dualWeight_image`: the Euler weights of a part are those of the whole.
* `FieldTheoryResults.Orbifold.exists_union_triangulation`: the triangulation of a disjoint union.
-/

open Set Function AbstractSimplicialComplex
open scoped Manifold ContDiff
open DefectTQFT

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {X₁ Y₁ X Y : BordismB.ClosedOrientedManifold 2} {W₁ : BordismB X₁ Y₁} {W : BordismB X Y}
  {τ₁ : OrderedTriangulation X₁} {τ₁' : OrderedTriangulation Y₁} {τ : OrderedTriangulation X}
  {τ' : OrderedTriangulation Y} {t₁ : BordismTriangulation W₁ τ₁ τ₁'}
  {t : BordismTriangulation W τ τ'}

/-- The triangulated bordism `t₁` is a part of `t` along the increasing map `α` of vertices and
the map `f` of spaces: simplices, points, signs and simplices of the ends are those of `t`, and a
simplex of `t` with a vertex in the part lies in it. -/
structure IsPart (t₁ : BordismTriangulation W₁ τ₁ τ₁') (t : BordismTriangulation W τ τ')
    (α : Fin t₁.toTriangulation.numVertices → Fin t.toTriangulation.numVertices)
    (f : W₁.carrier → W.carrier) : Prop where
  /-- The order of the vertices is kept. -/
  strictMono : StrictMono α
  /-- Simplices go to simplices. -/
  mem : ∀ s ∈ t₁.toTriangulation.faces, s.image α ∈ t.toTriangulation.faces
  /-- A simplex with a vertex in the part is in the part. -/
  exists_of_mem : ∀ s ∈ t.toTriangulation.faces, ∀ v, α v ∈ s →
    ∃ r ∈ t₁.toTriangulation.faces, r.image α = s
  /-- The points are those of the whole. -/
  apply : ∀ (y : t₁.toTriangulation.complex.stdRealization)
    (y' : t.toTriangulation.complex.stdRealization),
    (∀ v, (y' : Fin t.toTriangulation.numVertices → ℝ) (α v) =
      (y : Fin t₁.toTriangulation.numVertices → ℝ) v) →
      t.toTriangulation.toHomeomorph y' = f (t₁.toTriangulation.toHomeomorph y)
  /-- The signs are those of the whole. -/
  sign_eq : ∀ (s : t₁.toTriangulation.Simplex (2 + 1)) (s' : t.toTriangulation.Simplex (2 + 1)),
    s'.1 = s.1.image α → t.sign s' = t₁.sign s
  /-- The simplices of the incoming end are those of the whole in the part. -/
  in_iff : ∀ r : Finset (Fin t₁.toTriangulation.numVertices),
    (∃ q ∈ τ.toTriangulation.faces, q.image t.inVertex = r.image α) ↔
      ∃ q ∈ τ₁.toTriangulation.faces, q.image t₁.inVertex = r
  /-- The simplices of the outgoing end are those of the whole in the part. -/
  out_iff : ∀ r : Finset (Fin t₁.toTriangulation.numVertices),
    (∃ q ∈ τ'.toTriangulation.faces, q.image t.outVertex = r.image α) ↔
      ∃ q ∈ τ₁'.toTriangulation.faces, q.image t₁.outVertex = r

namespace IsPart

variable {α : Fin t₁.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}
  {f : W₁.carrier → W.carrier} (hP : IsPart t₁ t α f) {d : ℕ}

include hP

/-- A simplex of a part, in the whole. -/
def mapSimplex (s : t₁.toTriangulation.Simplex d) : t.toTriangulation.Simplex d :=
  ⟨s.1.image α, hP.mem _ s.2.1,
    (Finset.card_image_of_injective _ hP.strictMono.injective).trans s.2.2⟩

/-- The vertices of a simplex of a part in the whole. -/
theorem vertex_mapSimplex (s : t₁.toTriangulation.Simplex d) (i : Fin (d + 1)) :
    (hP.mapSimplex s).vertex i = α (s.vertex i) :=
  (congrFun (Finset.orderEmbOfFin_unique (hP.mapSimplex s).2.2
    (fun a => Finset.mem_image_of_mem α (Finset.orderEmbOfFin_mem _ _ a))
    (hP.strictMono.comp s.vertex.strictMono)) i).symm

/-- Distinct simplices of a part stay distinct. -/
theorem mapSimplex_injective :
    Injective (hP.mapSimplex : t₁.toTriangulation.Simplex d → t.toTriangulation.Simplex d) :=
  fun _ _ h =>
    Subtype.ext (Finset.image_injective hP.strictMono.injective (congrArg Subtype.val h))

/-- A face of a simplex of a part, in the whole. -/
theorem face_mapSimplex (s : t₁.toTriangulation.Simplex (d + 1)) (i : Fin (d + 2)) :
    (hP.mapSimplex s).face i = hP.mapSimplex (s.face i) := by
  refine Subtype.ext ?_
  show (s.1.image α).erase ((hP.mapSimplex s).vertex i) = (s.1.erase (s.vertex i)).image α
  rw [hP.vertex_mapSimplex, Finset.image_erase hP.strictMono.injective]

/-- An edge of a simplex of a part, in the whole. -/
theorem edge_mapSimplex (s : t₁.toTriangulation.Simplex d) (i j : Fin (d + 1)) (h : i < j) :
    (hP.mapSimplex s).edge i j h = hP.mapSimplex (s.edge i j h) := by
  refine Subtype.ext ?_
  show ({(hP.mapSimplex s).vertex i, (hP.mapSimplex s).vertex j} : Finset _) =
    ({s.vertex i, s.vertex j} : Finset _).image α
  rw [hP.vertex_mapSimplex, hP.vertex_mapSimplex, Finset.image_insert, Finset.image_singleton]

/-- A simplex containing a simplex of the part is one of the part. -/
theorem exists_of_subset {e : ℕ} (s : t.toTriangulation.Simplex d)
    (r : t₁.toTriangulation.Simplex e) (h : (hP.mapSimplex r).1 ⊆ s.1) :
    ∃ s₀, hP.mapSimplex s₀ = s ∧ r.1 ⊆ s₀.1 := by
  obtain ⟨v, hv⟩ := t₁.toTriangulation.nonempty_of_mem _ r.2.1
  obtain ⟨r', hr', he⟩ := hP.exists_of_mem s.1 s.2.1 v (h (Finset.mem_image_of_mem α hv))
  refine ⟨⟨r', hr', ?_⟩, Subtype.ext he, ?_⟩
  · rw [← s.2.2, ← he, Finset.card_image_of_injective _ hP.strictMono.injective]
  · rw [← Finset.image_subset_image_iff hP.strictMono.injective, he]
    exact h

/-- The coordinates in the whole of a point of a part. -/
theorem coordinates_apply (x : W₁.carrier) :
    coordinates t.toTriangulation (f x) = extend α (coordinates t₁.toTriangulation x) 0 := by
  obtain ⟨y', hy'⟩ := HQFT.StateSum.exists_extend_mem_stdRealization hP.strictMono.injective
    hP.mem (t₁.toTriangulation.toHomeomorph.symm x)
  have h := hP.apply (t₁.toTriangulation.toHomeomorph.symm x) y' fun v =>
    (congrFun hy' _).trans (hP.strictMono.injective.extend_apply _ _ v)
  rw [Homeomorph.apply_symm_apply] at h
  rw [coordinates, ← h, Homeomorph.symm_apply_apply]
  exact hy'

/-- The coordinates at the vertices of a part. -/
theorem coordinates_apply_vertex (x : W₁.carrier) (v : Fin t₁.toTriangulation.numVertices) :
    coordinates t.toTriangulation (f x) (α v) = coordinates t₁.toTriangulation x v := by
  rw [hP.coordinates_apply, hP.strictMono.injective.extend_apply]

/-- A point of a part is in a simplex of the part exactly when it is in it in the whole. -/
theorem mem_simplex_iff (s : Finset (Fin t₁.toTriangulation.numVertices)) (x : W₁.carrier) :
    f x ∈ t.toTriangulation.simplex (s.image α) ↔ x ∈ t₁.toTriangulation.simplex s := by
  have key : ∀ {Z : Type} [TopologicalSpace Z] (T : TriangulationB Z)
      (r : Finset (Fin T.numVertices)) (z : Z),
      z ∈ T.simplex r ↔ ∀ v, v ∉ r → coordinates T z v = 0 := by
    intro Z _ T r z
    refine ⟨?_, fun h => ⟨T.toHomeomorph.symm z,
      ⟨realization_subset_stdSimplex T.complex (T.toHomeomorph.symm z).2, h⟩,
      T.toHomeomorph.apply_symm_apply z⟩⟩
    rintro ⟨y, hy, rfl⟩ v hv
    rw [coordinates, Homeomorph.symm_apply_apply]
    exact hy.2 v hv
  rw [key, key]
  constructor
  · intro h v hv
    rw [← hP.coordinates_apply_vertex]
    exact h _ fun hm => hv ((Finset.mem_image.1 hm).elim fun a ha =>
      hP.strictMono.injective ha.2 ▸ ha.1)
  · intro h v hv
    rw [hP.coordinates_apply]
    by_cases hr : ∃ a, α a = v
    · obtain ⟨a, rfl⟩ := hr
      rw [hP.strictMono.injective.extend_apply]
      exact h a fun ha => hv (Finset.mem_image_of_mem α ha)
    · exact extend_apply' _ _ _ hr

/-- The Euler weight of a simplex of a part is its weight in the whole. -/
theorem dualWeight_image (r : Finset (Fin t₁.toTriangulation.numVertices)) :
    SpecialOrbifoldDatum.dualWeight t (r.image α) = SpecialOrbifoldDatum.dualWeight t₁ r := by
  classical
  unfold SpecialOrbifoldDatum.dualWeight
  refine if_congr (or_congr ?_ ?_) rfl rfl
  · exact hP.in_iff r
  · exact hP.out_iff r

end IsPart

variable {X₂ Y₂ : BordismB.ClosedOrientedManifold 2} {W₂ : BordismB X₂ Y₂}
  {τ₂ : OrderedTriangulation X₂} {τ₂' : OrderedTriangulation Y₂}

/-- An end simplex of a union of two triangulations lies over a simplex of the part it is in. -/
theorem exists_image_eq_iff {n n₁ n₂ m m₁ m₂ : ℕ} {F : Set (Finset (Fin m))}
    {F₁ : Set (Finset (Fin m₁))} {F₂ : Set (Finset (Fin m₂))} {j : Fin m → Fin n}
    {j₁ : Fin m₁ → Fin n₁} {j₂ : Fin m₂ → Fin n₂} {a : Fin m₁ → Fin m} {b : Fin m₂ → Fin m}
    {α : Fin n₁ → Fin n} {β : Fin n₂ → Fin n} (hαi : Injective α)
    (hαβ : ∀ u v, α u ≠ β v) (ha : ∀ q ∈ F₁, q.image a ∈ F)
    (hF : ∀ q ∈ F, (∃ q₁ ∈ F₁, q₁.image a = q) ∨ ∃ q₂ ∈ F₂, q₂.image b = q)
    (hne : ∀ q₂ ∈ F₂, q₂.Nonempty)
    (hja : ∀ u, j (a u) = α (j₁ u)) (hjb : ∀ v, j (b v) = β (j₂ v)) (r : Finset (Fin n₁)) :
    (∃ q ∈ F, q.image j = r.image α) ↔ ∃ q ∈ F₁, q.image j₁ = r := by
  constructor
  · rintro ⟨q, hq, he⟩
    rcases hF q hq with ⟨q₁, hq₁, rfl⟩ | ⟨q₂, hq₂, rfl⟩
    · refine ⟨q₁, hq₁, Finset.image_injective hαi ?_⟩
      rw [← he, Finset.image_image, Finset.image_image]
      exact Finset.image_congr fun u _ => (hja u).symm
    · obtain ⟨v, hv⟩ := hne q₂ hq₂
      have h : j (b v) ∈ r.image α :=
        he ▸ Finset.mem_image_of_mem j (Finset.mem_image_of_mem b hv)
      obtain ⟨u, -, hu⟩ := Finset.mem_image.1 h
      exact absurd (hu.trans (hjb v)) (hαβ u _)
  · rintro ⟨q, hq, rfl⟩
    refine ⟨q.image a, ha q hq, ?_⟩
    rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun u _ => hja u

/-- **The triangulation of a disjoint union.**  Two bordisms and triangulations of the ends of
their disjoint union have triangulations with full ends that are the two parts of one of any
bordism equivalent to the disjoint union, with all its vertices. -/
theorem exists_union_triangulation {W : BordismB (X₁.sum X₂) (Y₁.sum Y₂)}
    (ψ : (W₁.sum W₂).carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.carrier)
    (hψ : CGP.IsBordismEquiv (W₁.sum W₂) W ψ) {τ : OrderedTriangulation (X₁.sum X₂)}
    {τ' : OrderedTriangulation (Y₁.sum Y₂)}
    (hτ : ∃ a b, OrderedTriangulation.IsSum (X := X₁) (Y := X₂) τ τ₁ τ₂ a b)
    (hτ' : ∃ a b, OrderedTriangulation.IsSum (X := Y₁) (Y := Y₂) τ' τ₁' τ₂' a b) :
    ∃ (t₁ : BordismTriangulation W₁ τ₁ τ₁') (t₂ : BordismTriangulation W₂ τ₂ τ₂')
      (t : BordismTriangulation W τ τ')
      (α : Fin t₁.toTriangulation.numVertices → Fin t.toTriangulation.numVertices)
      (β : Fin t₂.toTriangulation.numVertices → Fin t.toTriangulation.numVertices),
      t₁.IsFull ∧ t₂.IsFull ∧ t.IsFull ∧ IsPart t₁ t α (fun x => ψ (Sum.inl x)) ∧
      IsPart t₂ t β (fun x => ψ (Sum.inr x)) ∧ Bijective (Sum.elim α β) := by
  classical
  obtain ⟨a, b, h⟩ := hτ
  obtain ⟨c, d, h'⟩ := hτ'
  obtain ⟨u₁, hu₁⟩ := exists_bordismTriangulation W₁ τ₁ τ₁'
  obtain ⟨u₂, hu₂⟩ := exists_bordismTriangulation W₂ τ₂ τ₂'
  obtain ⟨A, B, σ, s₀, s₁, sl, sr⟩ := hu₁.toFullEnds.exists_renumber_sum hu₂.toFullEnds
    h.equiv.symm h'.equiv.symm
    (fun i j hij => by simpa using h.strictMono_left hij)
    (fun i j hij => by simpa using h.strictMono_right hij)
    (fun i j hij => by simpa using h'.strictMono_left hij)
    (fun i j hij => by simpa using h'.strictMono_right hij)
  let F : FullEndsTriangulation W τ.toTriangulation τ'.toTriangulation :=
    (A.sum B).transport ψ (h.endIso.symm id fun _ => rfl) (h'.endIso.symm id fun _ => rfl)
      (fun x => hψ.apply_inEnd x) (fun x => hψ.apply_outEnd x) σ s₀ s₁
  let α : Fin A.T.numVertices → Fin F.T.numVertices := fun v => σ (inlV v)
  let β : Fin B.T.numVertices → Fin F.T.numVertices := fun v => σ (inrV v)
  have hne : ∀ u v, α u ≠ β v := fun u v e => inlV_ne_inrV u v (σ.injective e)
  have hl : ∀ r, r ∈ A.T.faces → r.image α ∈ F.T.faces := fun r hr =>
    Eq.subst (motive := (· ∈ F.T.faces)) Finset.image_image
      ((mem_reindex_faces (A.sum B).T σ).2 (image_inlV_mem.2 hr))
  have hr : ∀ r, r ∈ B.T.faces → r.image β ∈ F.T.faces := fun r hr =>
    Eq.subst (motive := (· ∈ F.T.faces)) Finset.image_image
      ((mem_reindex_faces (A.sum B).T σ).2 (image_inrV_mem.2 hr))
  have hfaces : ∀ s ∈ F.T.faces, (∃ r ∈ A.T.faces, r.image α = s) ∨
      ∃ r ∈ B.T.faces, r.image β = s := fun s hs => by
    obtain ⟨r, hr', rfl⟩ := exists_of_mem_reindex_faces (A.sum B).T σ hs
    rcases mem_sum_faces.1 hr' with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · exact Or.inl ⟨q, hq, Finset.image_image.symm⟩
    · exact Or.inr ⟨q, hq, Finset.image_image.symm⟩
  have happl : ∀ (y : A.T.complex.stdRealization) (y' : F.T.complex.stdRealization),
      (∀ v, y'.1 (α v) = y.1 v) → F.T.toHomeomorph y' = ψ (Sum.inl (A.T.toHomeomorph y)) := by
    intro y y' hy
    obtain ⟨w, hw⟩ := HQFT.StateSum.exists_extend_mem_stdRealization
      (T' := (A.sum B).T) strictMono_inlV.injective (fun _ hs => image_inlV_mem.2 hs) y
    have hwv : ∀ v, w.1 (inlV v) = y.1 v := fun v =>
      (congrFun hw _).trans (strictMono_inlV.injective.extend_apply _ _ v)
    exact congrArg ψ ((reindex_apply (A.sum B).T σ w y' (TriangulationB.apply_eq_of_comp_eq
      (A := A.T) (T := F.T)
      σ.injective strictMono_inlV.injective y w y' hwv hy)).trans (sum_apply_inlV y w hwv))
  have happr : ∀ (y : B.T.complex.stdRealization) (y' : F.T.complex.stdRealization),
      (∀ v, y'.1 (β v) = y.1 v) → F.T.toHomeomorph y' = ψ (Sum.inr (B.T.toHomeomorph y)) := by
    intro y y' hy
    obtain ⟨w, hw⟩ := HQFT.StateSum.exists_extend_mem_stdRealization
      (T' := (A.sum B).T) strictMono_inrV.injective (fun _ hs => image_inrV_mem.2 hs) y
    have hwv : ∀ v, w.1 (inrV v) = y.1 v := fun v =>
      (congrFun hw _).trans (strictMono_inrV.injective.extend_apply _ _ v)
    exact congrArg ψ ((reindex_apply (A.sum B).T σ w y' (TriangulationB.apply_eq_of_comp_eq
      (A := B.T) (T := F.T)
      σ.injective strictMono_inrV.injective y w y' hwv hy)).trans (sum_apply_inrV y w hwv))
  have hin₁ : ∀ v, F.ι₀ (a v) = α (A.ι₀ v) := fun v => by
    show σ ((A.sum B).ι₀ (h.equiv.symm (a v))) = _
    rw [← h.equiv_inlV, Equiv.symm_apply_apply]
    exact congrArg σ
      (sumCasesV_inlV (fun v => inlV (A.ι₀ v)) (fun v => inrV (B.ι₀ v)) v)
  have hin₂ : ∀ v, F.ι₀ (b v) = β (B.ι₀ v) := fun v => by
    show σ ((A.sum B).ι₀ (h.equiv.symm (b v))) = _
    rw [← h.equiv_inrV, Equiv.symm_apply_apply]
    exact congrArg σ
      (sumCasesV_inrV (fun v => inlV (A.ι₀ v)) (fun v => inrV (B.ι₀ v)) v)
  have hout₁ : ∀ v, F.ι₁ (c v) = α (A.ι₁ v) := fun v => by
    show σ ((A.sum B).ι₁ (h'.equiv.symm (c v))) = _
    rw [← h'.equiv_inlV, Equiv.symm_apply_apply]
    exact congrArg σ
      (sumCasesV_inlV (fun v => inlV (A.ι₁ v)) (fun v => inrV (B.ι₁ v)) v)
  have hout₂ : ∀ v, F.ι₁ (d v) = β (B.ι₁ v) := fun v => by
    show σ ((A.sum B).ι₁ (h'.equiv.symm (d v))) = _
    rw [← h'.equiv_inrV, Equiv.symm_apply_apply]
    exact congrArg σ
      (sumCasesV_inrV (fun v => inlV (A.ι₁ v)) (fun v => inrV (B.ι₁ v)) v)
  refine ⟨A.toBordismTriangulation, B.toBordismTriangulation, F.toBordismTriangulation, α, β,
    A.isFull_toBordismTriangulation, B.isFull_toBordismTriangulation,
    F.isFull_toBordismTriangulation, ?_, ?_, ?_⟩
  · refine ⟨sl, hl, fun s hs v hv => ?_, happl, fun s s' e => ?_, fun r => ?_, fun r => ?_⟩
    · rcases hfaces s hs with h1 | ⟨r, hr', rfl⟩
      · exact h1
      · obtain ⟨w, -, hw⟩ := Finset.mem_image.1 hv
        exact absurd hw.symm (hne v w)
    · exact A.sign_eq_of_map F (f := fun x => ψ (Sum.inl x))
        ((ψ.contMDiff.comp ContMDiff.inl).of_le (by simp))
        (ψ.injective.comp Sum.inl_injective) (hψ.1.comp
          (Manifold.Orientation.preserves_inl _ _) (ψ.mdifferentiable (by simp))
          (ContMDiff.inl.mdifferentiable one_ne_zero)) sl happl e
    · exact exists_image_eq_iff sl.injective hne h.left_mem (fun q hq => h.exists_of_mem hq)
        τ₂.toTriangulation.nonempty_of_mem hin₁ hin₂ r
    · exact exists_image_eq_iff sl.injective hne h'.left_mem (fun q hq => h'.exists_of_mem hq)
        τ₂'.toTriangulation.nonempty_of_mem hout₁ hout₂ r
  · refine ⟨sr, hr, fun s hs v hv => ?_, happr, fun s s' e => ?_, fun r => ?_, fun r => ?_⟩
    · rcases hfaces s hs with ⟨r, hr', rfl⟩ | h1
      · obtain ⟨w, -, hw⟩ := Finset.mem_image.1 hv
        exact absurd hw (hne w v)
      · exact h1
    · exact B.sign_eq_of_map F (f := fun x => ψ (Sum.inr x))
        ((ψ.contMDiff.comp ContMDiff.inr).of_le (by simp))
        (ψ.injective.comp Sum.inr_injective) (hψ.1.comp
          (Manifold.Orientation.preserves_inr _ _) (ψ.mdifferentiable (by simp))
          (ContMDiff.inr.mdifferentiable one_ne_zero)) sr happr e
    · exact exists_image_eq_iff sr.injective (fun u v => (hne v u).symm) h.right_mem
        (fun q hq => (h.exists_of_mem hq).symm) τ₁.toTriangulation.nonempty_of_mem hin₂ hin₁ r
    · exact exists_image_eq_iff sr.injective (fun u v => (hne v u).symm) h'.right_mem
        (fun q hq => (h'.exists_of_mem hq).symm) τ₁'.toTriangulation.nonempty_of_mem hout₂ hout₁ r
  · refine ⟨?_, fun v => ?_⟩
    · exact sl.injective.sumElim sr.injective hne
    · rcases exists_inlV_or_inrV (T₁ := A.T) (T₂ := B.T) (σ.symm v) with ⟨u, hu⟩ | ⟨u, hu⟩
      · exact ⟨.inl u, (congrArg σ hu).trans (σ.apply_symm_apply v)⟩
      · exact ⟨.inr u, (congrArg σ hu).trans (σ.apply_symm_apply v)⟩

end FieldTheoryResults.Orbifold

end
