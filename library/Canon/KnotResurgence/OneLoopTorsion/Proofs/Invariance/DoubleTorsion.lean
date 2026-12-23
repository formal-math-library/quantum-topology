/-
The torsions of cones over a double of a triangulated space.
-/
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.Double
import Canon.Lemmas.SpineCalculus.Torsion.Double
import Canon.Lemmas.Triangulation.TwistedBoundary

/-!
# Torsion and doubles

A monotone renumbering of the vertices that maps the simplices of a triangulation to simplices of
another, over a map of spaces, carries the twisted boundary matrices to those of the pulled back
representation.  On the double along a full subcomplex the matrices are therefore those of the
subcomplex and of two copies of the other simplices, so that for chain maps that respect the two
copies the square of the torsion of the cone is the product of those of the double and of the
subcomplex.

## Main definitions

* `SpineCalculus.copySimplex`: the image of a simplex under a renumbering.

## Main results

* `SpineCalculus.twistedBoundary_copySimplex`, `SpineCalculus.twistedBoundary_copySimplex_eq_zero`
* `SpineCalculus.exists_doubleLifts`: lifts on the double over given lifts.
* `SpineCalculus.exists_sq_matTorsion_coneMat_eq_of_double`: the formula.
-/

open Matrix Set

noncomputable section

namespace SpineCalculus

variable {X : Type*} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y]

/-! ### Path classes under a map -/

/-- The image of a composite of path classes is the composite of the images. -/
theorem quotientMap_trans {a b c : X} (p : Path.Homotopic.Quotient a b)
    (q : Path.Homotopic.Quotient b c) (f : C(X, Y)) :
    (p.trans q).map f = (p.map f).trans (q.map f) := by
  induction p, q using Quotient.inductionOn₂ with
  | _ p q => exact congrArg Path.Homotopic.Quotient.mk (p.map_trans q f.continuous)

/-- The image of an inverse path class is the inverse of the image. -/
theorem quotientMap_symm {a b : X} (p : Path.Homotopic.Quotient a b) (f : C(X, Y)) :
    p.symm.map f = (p.map f).symm := by
  induction p using Quotient.inductionOn with
  | _ p => exact congrArg Path.Homotopic.Quotient.mk (p.map_symm f.continuous).symm

/-- The loop class of a path under a map, for lifts that correspond under the map. -/
theorem mapOfEq_conj {x₀ : X} {y₀ : Y} (f : C(Y, X)) (h₀ : f y₀ = x₀)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) (γY : ∀ y, Path.Homotopic.Quotient y₀ y)
    (hγ : ∀ y, (γY y).map f = (γ (f y)).cast h₀ rfl) {a b : Y} (p : Path a b) {a' b' : X}
    (ha : f a = a') (hb : f b = b') (q : Path a' b') (hq : ∀ t, q t = f (p t)) :
    FundamentalGroup.mapOfEq f h₀ (FundamentalGroup.fromPath
        (((γY a).trans (Path.Homotopic.Quotient.mk p)).trans (γY b).symm)) =
      FundamentalGroup.fromPath
        (((γ a').trans (Path.Homotopic.Quotient.mk q)).trans (γ b').symm) := by
  subst ha hb h₀
  obtain rfl : q = p.map f.continuous := Path.ext (funext hq)
  rw [FundamentalGroup.mapOfEq_apply]
  simp only [Path.Homotopic.Quotient.cast_rfl_rfl, quotientMap_trans, quotientMap_symm, hγ,
    Path.Homotopic.Quotient.mk_map]

/-! ### Copies of a triangulation -/

section Copy

variable (T : TriangulationB X) (D : TriangulationB Y)
  (ι : Fin T.numVertices ↪o Fin D.numVertices)
  (hι : ∀ s ∈ T.faces, s.map ι.toEmbedding ∈ D.faces)

/-- The image of a simplex under a renumbering of the vertices. -/
def copySimplex {k : ℕ} (s : T.Simplex k) : D.Simplex k :=
  ⟨s.1.map ι.toEmbedding, hι _ s.2.1, (Finset.card_map _).trans s.2.2⟩

/-- Renumberings of simplices are injective. -/
theorem copySimplex_injective (k : ℕ) : Function.Injective (copySimplex T D ι hι (k := k)) :=
  fun _ _ h => Subtype.ext (Finset.map_injective _ (congrArg Subtype.val h))

/-- The vertices of a renumbered simplex are the renumbered vertices. -/
theorem copySimplex_vertex {k : ℕ} (s : T.Simplex k) (i : Fin (k + 1)) :
    (copySimplex T D ι hι s).vertex i = ι (s.vertex i) := by
  have h : ι ∘ s.vertex = (copySimplex T D ι hι s).1.orderEmbOfFin
      (copySimplex T D ι hι s).2.2 :=
    Finset.orderEmbOfFin_unique _
      (fun j => Finset.mem_map_of_mem _ (Finset.orderEmbOfFin_mem s.1 s.2.2 j))
      (ι.strictMono.comp s.vertex.strictMono)
  exact (congrFun h i).symm

variable (f : C(Y, X))
  (hf : ∀ (y : ↥T.complex.stdRealization) (z : ↥D.complex.stdRealization),
    (z : Fin D.numVertices → ℝ) = TriangulationB.extendZero ι.toEmbedding y →
    f (D.toHomeomorph z) = T.toHomeomorph y)

include hf in
/-- A renumbered vertex lies over the vertex. -/
theorem map_vertex_copy (v : Fin T.numVertices) : f (D.vertex (ι v)) = T.vertex v := by
  refine hf (T.complex.vertex v) (D.complex.vertex (ι v)) (funext fun k => ?_)
  rw [AbstractSimplicialComplex.coe_vertex, AbstractSimplicialComplex.coe_vertex]
  by_cases hk : ∃ i, ι i = k
  · obtain ⟨i, rfl⟩ := hk
    refine Eq.trans ?_ (TriangulationB.extendZero_apply ι.toEmbedding _ i).symm
    simp [Pi.single_apply, ι.injective.eq_iff]
  · refine Eq.trans ?_ (TriangulationB.extendZero_of_notMem ι.toEmbedding _
      fun i hi => hk ⟨i, hi⟩).symm
    simp [fun i => Ne.symm (not_exists.1 hk i)]

variable {x₀ : X} {y₀ : Y} (h₀ : f y₀ = x₀) {γ : ∀ x, Path.Homotopic.Quotient x₀ x}
  {γY : ∀ y, Path.Homotopic.Quotient y₀ y} (hγ : ∀ y, (γY y).map f = (γ (f y)).cast h₀ rfl)

include hι hf hγ in
/-- The loop of a renumbered edge lies over the loop of the edge. -/
theorem mapOfEq_edgeLoop_copy {v w : Fin T.numVertices} (hvw : {v, w} ∈ T.complex.faces) :
    FundamentalGroup.mapOfEq f h₀ (D.edgeLoop γY (ι v) (ι w)) = T.edgeLoop γ v w := by
  classical
  have h' : {ι v, ι w} ∈ D.complex.faces := by
    have := hι _ hvw
    rwa [Finset.map_insert, Finset.map_singleton] at this
  rw [T.edgeLoop_of_mem γ hvw, D.edgeLoop_of_mem γY h']
  refine mapOfEq_conj f h₀ γ γY hγ _ (map_vertex_copy T D ι f hf v) (map_vertex_copy T D ι f hf w)
    _ fun t => (hf _ _ (funext fun k => ?_)).symm
  rw [AbstractSimplicialComplex.linePath_apply, AbstractSimplicialComplex.linePath_apply,
    AbstractSimplicialComplex.coe_vertex, AbstractSimplicialComplex.coe_vertex,
    AbstractSimplicialComplex.coe_vertex, AbstractSimplicialComplex.coe_vertex]
  by_cases hk : ∃ i, ι i = k
  · obtain ⟨i, rfl⟩ := hk
    refine Eq.trans ?_ (TriangulationB.extendZero_apply ι.toEmbedding _ i).symm
    simp [Pi.single_apply, ι.injective.eq_iff]
  · refine Eq.trans ?_ (TriangulationB.extendZero_of_notMem ι.toEmbedding _
      fun i hi => hk ⟨i, hi⟩).symm
    simp [fun i => Ne.symm (not_exists.1 hk i)]

variable {F : Type*} [Field F] {r : ℕ}
  (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin r) F)

include hf hγ in
/-- **Renumbered simplices have the same twisted boundary matrices**, for the pulled back
representation. -/
theorem twistedBoundary_copySimplex (n : ℕ) (p : T.Simplex n × Fin r)
    (q : T.Simplex (n + 1) × Fin r) :
    D.twistedBoundary (ρ.comp (FundamentalGroup.mapOfEq f h₀)) γY n
        (copySimplex T D ι hι p.1, p.2) (copySimplex T D ι hι q.1, q.2) =
      T.twistedBoundary ρ γ n p q := by
  classical
  unfold TriangulationB.twistedBoundary
  refine (Finset.sum_map q.1.1 ι.toEmbedding _).trans (Finset.sum_congr rfl fun v _ => ?_)
  have herase : (copySimplex T D ι hι q.1).1.erase (ι.toEmbedding v) =
      (q.1.1.erase v).map ι.toEmbedding := (Finset.map_erase _ _ _).symm
  simp only
  by_cases hp : q.1.1.erase v = p.1.1
  · refine (if_pos (herase.trans (congrArg _ hp))).trans ?_
    rw [if_pos hp]
    congr 1
    · congr 1
      show (Finset.filter _ (q.1.1.map ι.toEmbedding)).card = _
      rw [Finset.filter_map, Finset.card_map]
      exact congrArg Finset.card (Finset.filter_congr fun w _ => ι.lt_iff_lt)
    · have hm := mapOfEq_edgeLoop_copy T D ι hι f hf h₀ hγ (T.pair_mem_faces q.1.2.1
        (Finset.orderEmbOfFin_mem q.1.1 q.1.2.2 0) (Finset.mem_of_mem_erase
          (hp.symm.subset (Finset.orderEmbOfFin_mem p.1.1 p.1.2.2 0))))
      rw [MonoidHom.comp_apply, copySimplex_vertex, copySimplex_vertex]
      exact congrArg (fun g => (ρ g : Matrix (Fin r) (Fin r) F) p.2 q.2) hm
  · rw [if_neg hp]
    refine if_neg ?_
    exact fun h => hp (Finset.map_injective ι.toEmbedding (herase.symm.trans h))

/-- The faces of a renumbered simplex are renumbered simplices. -/
theorem twistedBoundary_copySimplex_eq_zero {y₁ : Y}
    (ρY : FundamentalGroup Y y₁ →* Matrix.GeneralLinearGroup (Fin r) F)
    (δ : ∀ y, Path.Homotopic.Quotient y₁ y) (n : ℕ) (z : D.Simplex n × Fin r)
    (q : T.Simplex (n + 1) × Fin r) (hz : ∀ p, copySimplex T D ι hι p ≠ z.1) :
    D.twistedBoundary ρY δ n z (copySimplex T D ι hι q.1, q.2) = 0 := by
  classical
  refine D.twistedBoundary_apply_of_forall_ne ρY δ n z _ fun v hv he => ?_
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hv
  have hc : (q.1.1.erase w).card = n + 1 :=
    (Finset.card_erase_of_mem hw).trans (congrArg (· - 1) q.1.2.2)
  exact hz ⟨q.1.1.erase w, T.down_closed _ q.1.2.1 _ (Finset.erase_subset _ _)
    (Finset.card_pos.1 (hc.symm ▸ Nat.succ_pos n)), hc⟩
    (Subtype.ext ((Finset.map_erase _ _ _).trans he))

end Copy

/-! ### The double -/

/-- A matrix that is the given one on two copies of its indices, and zero from each copy to the
indices outside it, is the double of that matrix. -/
theorem submatrix_eq_double {R : Type*} [Zero R] {α α' β β' : Type*} {p : α → Prop}
    {q : β → Prop} {A : Matrix α β R} {D : Matrix α' β' R}
    {σ₁ σ₂ : α → α'} {τ₁ τ₂ : β → β'} (hσ : ∀ x y, σ₁ x = σ₂ y ↔ x = y ∧ p x)
    (hτ : ∀ x, q x → τ₁ x = τ₂ x) (hz : ∀ x y, ¬p x → q y → A x y = 0)
    (h₁ : ∀ x y, D (σ₁ x) (τ₁ y) = A x y) (h₁' : ∀ z y, (∀ x, σ₁ x ≠ z) → D z (τ₁ y) = 0)
    (h₂ : ∀ x y, D (σ₂ x) (τ₂ y) = A x y) (h₂' : ∀ z y, (∀ x, σ₂ x ≠ z) → D z (τ₂ y) = 0) :
    D.submatrix (Sum.elim (fun x : {x // p x} => σ₁ x.1)
        (Sum.elim (fun x : {x // ¬p x} => σ₁ x.1) (fun x : {x // ¬p x} => σ₂ x.1)))
      (Sum.elim (fun x : {x // q x} => τ₁ x.1)
        (Sum.elim (fun x : {x // ¬q x} => τ₁ x.1) (fun x : {x // ¬q x} => τ₂ x.1))) =
      fromBlocks (A.submatrix Subtype.val Subtype.val)
        (fromCols (A.submatrix Subtype.val Subtype.val) (A.submatrix Subtype.val Subtype.val)) 0
        (fromBlocks (A.submatrix Subtype.val Subtype.val) 0 0
          (A.submatrix Subtype.val Subtype.val)) := by
  ext (x | x | x) (y | y | y)
  · exact h₁ _ _
  · exact h₁ _ _
  · show D (σ₁ x.1) (τ₂ y.1) = A x.1 y.1
    rw [(hσ x.1 x.1).2 ⟨rfl, x.2⟩, h₂]
  · exact (h₁ _ _).trans (hz _ _ x.2 y.2)
  · exact h₁ _ _
  · exact h₂' _ _ fun w hw => x.2 ((hσ x.1 w).1 hw.symm).2
  · show D (σ₂ x.1) (τ₁ y.1) = 0
    rw [hτ _ y.2, h₂]
    exact hz _ _ x.2 y.2
  · exact h₁' _ _ fun w hw => x.2 (((hσ w x.1).1 hw).1 ▸ ((hσ w x.1).1 hw).2)
  · exact h₂ _ _

variable {B : Set X} (T : TriangulationB X) (D : TriangulationB (Double B))
  (ι₁ ι₂ : Fin T.numVertices ↪o Fin D.numVertices)

/-- The simplices lying in a set, as a predicate on the indices of twisted chains. -/
def InSet (T : TriangulationB X) (A : Set X) (r k : ℕ) (q : T.Simplex k × Fin r) : Prop :=
  T.carrier q.1.1 ⊆ A

/-- Faces of simplices in a set lie in it. -/
theorem twistedBoundary_eq_zero_of_inSet {x₀ : X} {F : Type*} [Field F] {r : ℕ}
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin r) F)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) (A : Set X) (n : ℕ) (p : T.Simplex n × Fin r)
    (q : T.Simplex (n + 1) × Fin r) (hp : ¬InSet T A r n p) (hq : InSet T A r (n + 1) q) :
    T.twistedBoundary ρ γ n p q = 0 :=
  T.twistedBoundary_apply_of_not_subset ρ γ n p q fun hsub => hp fun _ ⟨y, hy, hyx⟩ =>
    hq ⟨y, AbstractSimplicialComplex.closedFace_mono hsub hy, hyx⟩

/-- Two numberings of the vertices make a triangulation of the double from one of the space. -/
structure IsDoubleTriangulation : Prop where
  /-- The numberings agree exactly on the vertices in the subset. -/
  eq_iff : ∀ v w, ι₁ v = ι₂ w ↔ v = w ∧ T.vertex v ∈ B
  /-- The simplices are those of the two copies. -/
  faces_eq : D.faces = (fun s => s.map ι₁.toEmbedding) '' T.faces ∪
    (fun s => s.map ι₂.toEmbedding) '' T.faces
  /-- A simplex with its vertices in the subset lies in it. -/
  full : ∀ s ∈ T.faces, (∀ v ∈ s, T.vertex v ∈ B) → T.carrier s ⊆ B

namespace IsDoubleTriangulation

variable {T D ι₁ ι₂}

/-- The first copy of a simplex is a simplex. -/
theorem map_mem₁ (h : IsDoubleTriangulation T D ι₁ ι₂) (s : Finset (Fin T.numVertices))
    (hs : s ∈ T.faces) : s.map ι₁.toEmbedding ∈ D.faces :=
  h.faces_eq ▸ Or.inl ⟨s, hs, rfl⟩

/-- The second copy of a simplex is a simplex. -/
theorem map_mem₂ (h : IsDoubleTriangulation T D ι₁ ι₂) (s : Finset (Fin T.numVertices))
    (hs : s ∈ T.faces) : s.map ι₂.toEmbedding ∈ D.faces :=
  h.faces_eq ▸ Or.inr ⟨s, hs, rfl⟩

variable (r : ℕ)

/-- The first copy of the indices of twisted chains. -/
def copy₁ (h : IsDoubleTriangulation T D ι₁ ι₂) (k : ℕ) (q : T.Simplex k × Fin r) :
    D.Simplex k × Fin r :=
  (copySimplex T D ι₁ h.map_mem₁ q.1, q.2)

/-- The second copy of the indices of twisted chains. -/
def copy₂ (h : IsDoubleTriangulation T D ι₁ ι₂) (k : ℕ) (q : T.Simplex k × Fin r) :
    D.Simplex k × Fin r :=
  (copySimplex T D ι₂ h.map_mem₂ q.1, q.2)

/-- The two copies agree exactly on the simplices in the subset. -/
theorem copy₁_eq_copy₂_iff (h : IsDoubleTriangulation T D ι₁ ι₂) (k : ℕ)
    (p q : T.Simplex k × Fin r) :
    h.copy₁ r k p = h.copy₂ r k q ↔ p = q ∧ InSet T B r k p := by
  constructor
  · intro he
    have hs : p.1.1.map ι₁.toEmbedding = q.1.1.map ι₂.toEmbedding :=
      congrArg (fun z => z.1.1) he
    have hv : ∀ v ∈ p.1.1, v ∈ q.1.1 ∧ T.vertex v ∈ B := fun v hv => by
      obtain ⟨w, hw, hwv⟩ := Finset.mem_map.1
        (show ι₁.toEmbedding v ∈ q.1.1.map ι₂.toEmbedding from hs ▸ Finset.mem_map_of_mem _ hv)
      obtain ⟨rfl, hB⟩ := (h.eq_iff v w).1 hwv.symm
      exact ⟨hw, hB⟩
    have hpq : p.1.1 = q.1.1 := Finset.eq_of_subset_of_card_le (fun v hp => (hv v hp).1)
      (by rw [p.1.2.2, q.1.2.2])
    exact ⟨Prod.ext (Subtype.ext hpq) (congrArg Prod.snd he :),
      h.full _ p.1.2.1 fun v hp => (hv v hp).2⟩
  · rintro ⟨rfl, hp⟩
    refine Prod.ext (Subtype.ext ?_) rfl
    show p.1.1.map ι₁.toEmbedding = p.1.1.map ι₂.toEmbedding
    rw [Finset.map_eq_image, Finset.map_eq_image]
    exact Finset.image_congr fun v hv =>
      (h.eq_iff v v).2 ⟨rfl, hp ((vertex_mem_carrier_iff T).2 hv)⟩

/-- The indices of the double are those in the subset and two copies of the others. -/
theorem bijective_copies (h : IsDoubleTriangulation T D ι₁ ι₂) (k : ℕ) :
    Function.Bijective (Sum.elim (fun q : {q // InSet T B r k q} => h.copy₁ r k q.1)
      (Sum.elim (fun q : {q // ¬InSet T B r k q} => h.copy₁ r k q.1)
        (fun q : {q // ¬InSet T B r k q} => h.copy₂ r k q.1))) := by
  have hi₁ : Function.Injective (h.copy₁ r k) := fun a b he => Prod.ext
    (copySimplex_injective T D ι₁ h.map_mem₁ k (congrArg Prod.fst he)) (congrArg Prod.snd he :)
  have hi₂ : Function.Injective (h.copy₂ r k) := fun a b he => Prod.ext
    (copySimplex_injective T D ι₂ h.map_mem₂ k (congrArg Prod.fst he)) (congrArg Prod.snd he :)
  constructor
  · rintro (a | a | a) (b | b | b) he <;> simp only [Sum.elim_inl, Sum.elim_inr] at he
    · rw [Subtype.ext (hi₁ he)]
    · exact absurd (hi₁ he ▸ a.2) b.2
    · exact absurd (((h.copy₁_eq_copy₂_iff r k _ _).1 he).1 ▸ a.2) b.2
    · exact absurd ((hi₁ he).symm ▸ b.2) a.2
    · rw [Subtype.ext (hi₁ he)]
    · exact absurd ((h.copy₁_eq_copy₂_iff r k _ _).1 he).2 a.2
    · exact absurd (((h.copy₁_eq_copy₂_iff r k _ _).1 he.symm).1 ▸ b.2) a.2
    · exact absurd ((h.copy₁_eq_copy₂_iff r k _ _).1 he.symm).2 b.2
    · rw [Subtype.ext (hi₂ he)]
  · rintro ⟨⟨t, ht, hc⟩, i⟩
    have ht' : t ∈ D.faces := ht
    rw [h.faces_eq] at ht'
    rcases ht' with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · by_cases hB : InSet T B r k (⟨s, hs, (Finset.card_map _).symm.trans hc⟩, i)
      · exact ⟨Sum.inl ⟨_, hB⟩, rfl⟩
      · exact ⟨Sum.inr (Sum.inl ⟨_, hB⟩), rfl⟩
    · by_cases hB : InSet T B r k (⟨s, hs, (Finset.card_map _).symm.trans hc⟩, i)
      · exact ⟨Sum.inl ⟨_, hB⟩, ((h.copy₁_eq_copy₂_iff r k _ _).2 ⟨rfl, hB⟩).trans rfl⟩
      · exact ⟨Sum.inr (Sum.inr ⟨_, hB⟩), rfl⟩

end IsDoubleTriangulation

/-- Lifts on the double over given lifts, starting in the first copy. -/
theorem exists_doubleLifts (hB : B.Nonempty) {x₀ : X} (γ : ∀ x, Path.Homotopic.Quotient x₀ x) :
    ∃ γD : ∀ y, Path.Homotopic.Quotient (Double.incl₁ B x₀) y,
      ∀ y, (γD y).map (Double.fold B) =
        (γ (Double.fold B y)).cast (Double.fold_incl₁ B x₀) rfl := by
  obtain ⟨b, hb⟩ := hB
  suffices ∀ y, ∃ p : Path.Homotopic.Quotient (Double.incl₁ B x₀) y,
      p.map (Double.fold B) = (γ (Double.fold B y)).cast (Double.fold_incl₁ B x₀) rfl from
    ⟨fun y => (this y).choose, fun y => (this y).choose_spec⟩
  have hid : ∀ (i : C(X, Double B)) (hi : ∀ x, Double.fold B (i x) = x) {a c : X}
      (p : Path.Homotopic.Quotient a c),
      (p.map i).map (Double.fold B) = p.cast (hi a) (hi c) := fun i hi a c p => by
    induction p using Quotient.inductionOn with
    | _ p => exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => hi (p t)))
  intro y
  obtain ⟨z, rfl⟩ := Quotient.mk_surjective y
  rcases z with x | x
  · exact ⟨(γ x).map (Double.incl₁ B), hid _ (Double.fold_incl₁ B) _⟩
  · show ∃ p : Path.Homotopic.Quotient (Double.incl₁ B x₀) (Double.incl₂ B x),
      p.map (Double.fold B) = (γ x).cast (Double.fold_incl₁ B x₀) (Double.fold_incl₂ B x)
    have hb' : Double.incl₁ B b = Double.incl₂ B b := (Double.incl₁_eq_incl₂_iff B).2 ⟨rfl, hb⟩
    refine ⟨((γ b).map (Double.incl₁ B)).trans
      (((((γ b).symm.trans (γ x)).map (Double.incl₂ B))).cast hb' rfl), ?_⟩
    rw [quotientMap_trans, Path.Homotopic.Quotient.map_cast, hid _ (Double.fold_incl₁ B),
      hid _ (Double.fold_incl₂ B)]
    generalize γ b = p
    generalize γ x = q
    induction p, q using Quotient.inductionOn₂ with
    | _ p q =>
      refine Quotient.sound ?_
      refine Nonempty.intro ?_
      exact ((Path.Homotopy.refl p).hcomp
        (Path.Homotopy.refl (p.symm.trans q))).trans
        (((Path.Homotopy.transAssoc p p.symm q).symm).trans
          ((((Path.Homotopy.reflTransSymm p).symm).hcomp (Path.Homotopy.refl q)).trans
            (Path.Homotopy.reflTrans q)))

open Classical in
/-- **Doubles.**  For two triangulations, each with a double, and chain maps that are copies of
one another, the square of the torsion of the cone is the product of the torsions of the cones
for the double and for the subcomplex, up to a sign that does not depend on the representation
or on the maps. -/
theorem exists_sq_matTorsion_coneMat_eq_of_double (F : Type) [Field F] (r : ℕ)
    {T T' : TriangulationB X} {D D' : TriangulationB (Double B)}
    {ι₁ ι₂ : Fin T.numVertices ↪o Fin D.numVertices}
    {ι₁' ι₂' : Fin T'.numVertices ↪o Fin D'.numVertices}
    (h : IsDoubleTriangulation T D ι₁ ι₂) (h' : IsDoubleTriangulation T' D' ι₁' ι₂')
    (hf₁ : ∀ (y : ↥T.complex.stdRealization) (z : ↥D.complex.stdRealization),
      (z : Fin D.numVertices → ℝ) = TriangulationB.extendZero ι₁.toEmbedding y →
      D.toHomeomorph z = Double.incl₁ B (T.toHomeomorph y))
    (hf₂ : ∀ (y : ↥T.complex.stdRealization) (z : ↥D.complex.stdRealization),
      (z : Fin D.numVertices → ℝ) = TriangulationB.extendZero ι₂.toEmbedding y →
      D.toHomeomorph z = Double.incl₂ B (T.toHomeomorph y))
    (hf₁' : ∀ (y : ↥T'.complex.stdRealization) (z : ↥D'.complex.stdRealization),
      (z : Fin D'.numVertices → ℝ) = TriangulationB.extendZero ι₁'.toEmbedding y →
      D'.toHomeomorph z = Double.incl₁ B (T'.toHomeomorph y))
    (hf₂' : ∀ (y : ↥T'.complex.stdRealization) (z : ↥D'.complex.stdRealization),
      (z : Fin D'.numVertices → ℝ) = TriangulationB.extendZero ι₂'.toEmbedding y →
      D'.toHomeomorph z = Double.incl₂ B (T'.toHomeomorph y)) :
    ∃ s : ℤˣ, ∀ {x₀ : X} (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin r) F)
      (γ γ' : ∀ x, Path.Homotopic.Quotient x₀ x)
      (γD γD' : ∀ y, Path.Homotopic.Quotient (Double.incl₁ B x₀) y),
      (∀ y, (γD y).map (Double.fold B) =
        (γ (Double.fold B y)).cast (Double.fold_incl₁ B x₀) rfl) →
      (∀ y, (γD' y).map (Double.fold B) =
        (γ' (Double.fold B y)).cast (Double.fold_incl₁ B x₀) rfl) →
      ∀ (P : ∀ k, Matrix (T'.Simplex k × Fin r) (T.Simplex k × Fin r) F)
        (Q : ∀ k, Matrix (D'.Simplex k × Fin r) (D.Simplex k × Fin r) F),
      (∀ k, T'.twistedBoundary ρ γ' k * P (k + 1) = P k * T.twistedBoundary ρ γ k) →
      (∀ k, D'.twistedBoundary
            (ρ.comp (FundamentalGroup.mapOfEq (Double.fold B) (Double.fold_incl₁ B x₀))) γD' k *
          Q (k + 1) =
        Q k * D.twistedBoundary
            (ρ.comp (FundamentalGroup.mapOfEq (Double.fold B) (Double.fold_incl₁ B x₀))) γD k) →
      (∀ k p q, ¬InSet T' B r k p → InSet T B r k q → P k p q = 0) →
      (∀ k p q, Q k (h'.copy₁ r k p) (h.copy₁ r k q) = P k p q) →
      (∀ k z q, (∀ p, h'.copy₁ r k p ≠ z) → Q k z (h.copy₁ r k q) = 0) →
      (∀ k p q, Q k (h'.copy₂ r k p) (h.copy₂ r k q) = P k p q) →
      (∀ k z q, (∀ p, h'.copy₂ r k p ≠ z) → Q k z (h.copy₂ r k q) = 0) →
      Torsion.matTorsion (Torsion.coneMat
          (fun k => ((T'.twistedBoundary ρ γ' k).submatrix Subtype.val Subtype.val :
            Matrix {p // InSet T' B r k p} {q // InSet T' B r (k + 1) q} F))
          (fun k => ((T.twistedBoundary ρ γ k).submatrix Subtype.val Subtype.val :
            Matrix {p // InSet T B r k p} {q // InSet T B r (k + 1) q} F))
          (fun k => ((P k).submatrix Subtype.val Subtype.val :
            Matrix {p // InSet T' B r k p} {q // InSet T B r k q} F))) ≠ 0 →
      Torsion.matTorsion (Torsion.coneMat (T'.twistedBoundary ρ γ') (T.twistedBoundary ρ γ) P)
        ≠ 0 →
      Torsion.matTorsion (Torsion.coneMat (T'.twistedBoundary ρ γ') (T.twistedBoundary ρ γ) P)
          ^ 2 =
        ((s : ℤ) : F) * (Torsion.matTorsion (Torsion.coneMat
            (D'.twistedBoundary
              (ρ.comp (FundamentalGroup.mapOfEq (Double.fold B) (Double.fold_incl₁ B x₀))) γD')
            (D.twistedBoundary
              (ρ.comp (FundamentalGroup.mapOfEq (Double.fold B) (Double.fold_incl₁ B x₀))) γD)
            Q) *
          Torsion.matTorsion (Torsion.coneMat
            (fun k => ((T'.twistedBoundary ρ γ' k).submatrix Subtype.val Subtype.val :
              Matrix {p // InSet T' B r k p} {q // InSet T' B r (k + 1) q} F))
            (fun k => ((T.twistedBoundary ρ γ k).submatrix Subtype.val Subtype.val :
              Matrix {p // InSet T B r k p} {q // InSet T B r (k + 1) q} F))
            (fun k => ((P k).submatrix Subtype.val Subtype.val :
              Matrix {p // InSet T' B r k p} {q // InSet T B r k q} F)))) := by
  have hbound : ∀ (S : TriangulationB X) i, T.numVertices + T'.numVertices < i →
      S.numVertices ≤ T.numVertices + T'.numVertices → IsEmpty (S.Simplex i × Fin r) :=
    fun S i hi hS => ⟨fun q => absurd ((Nat.le_of_eq q.1.2.2.symm).trans
      ((Finset.card_le_univ _).trans (Nat.le_of_eq (Fintype.card_fin _)))) (by omega)⟩
  obtain ⟨s, hs⟩ := Torsion.exists_sq_matTorsion_coneMat_eq_double (F := F)
    (fun k => InSet T' B r k) (fun k => InSet T B r k)
    (fun k => Equiv.ofBijective _ (h'.bijective_copies r k))
    (fun k => Equiv.ofBijective _ (h.bijective_copies r k))
    (m := T.numVertices + T'.numVertices)
    (fun i hi => hbound T' i hi (Nat.le_add_left _ _))
    (fun i hi => hbound T i hi (Nat.le_add_right _ _))
  refine ⟨s, fun {x₀} ρ γ γ' γD γD' hγ hγ' P Q hP hQ hPB hQ₁ hQ₁' hQ₂ hQ₂' hne hneX => ?_⟩
  have hfold : ∀ (S : TriangulationB X) (E : TriangulationB (Double B))
      (ι : Fin S.numVertices ↪o Fin E.numVertices) (i : C(X, Double B)),
      (∀ x, Double.fold B (i x) = x) →
      (∀ (y : ↥S.complex.stdRealization) (z : ↥E.complex.stdRealization),
        (z : Fin E.numVertices → ℝ) = TriangulationB.extendZero ι.toEmbedding y →
        E.toHomeomorph z = i (S.toHomeomorph y)) →
      ∀ (y : ↥S.complex.stdRealization) (z : ↥E.complex.stdRealization),
        (z : Fin E.numVertices → ℝ) = TriangulationB.extendZero ι.toEmbedding y →
        Double.fold B (E.toHomeomorph z) = S.toHomeomorph y :=
    fun S E ι i hi hS y z hz => by rw [hS y z hz, hi]
  refine hs _ _ _ _ _ _
    (Torsion.coneMat_mul_eq_zero _ _ _ (T'.twistedBoundary_mul_twistedBoundary ρ γ')
      (T.twistedBoundary_mul_twistedBoundary ρ γ) hP)
    (Torsion.coneMat_mul_eq_zero _ _ _ (D'.twistedBoundary_mul_twistedBoundary _ γD')
      (D.twistedBoundary_mul_twistedBoundary _ γD) hQ)
    (fun n p q => twistedBoundary_eq_zero_of_inSet T' ρ γ' B n p q)
    (fun n p q => twistedBoundary_eq_zero_of_inSet T ρ γ B n p q) hPB
    (fun n => ?_) (fun n => ?_) (fun n => ?_) hne hneX
  · exact submatrix_eq_double (h'.copy₁_eq_copy₂_iff r n)
      (fun x hx => (h'.copy₁_eq_copy₂_iff r (n + 1) x x).2 ⟨rfl, hx⟩)
      (fun p q => twistedBoundary_eq_zero_of_inSet T' ρ γ' B n p q)
      (twistedBoundary_copySimplex T' D' ι₁' h'.map_mem₁ (Double.fold B)
        (hfold T' D' ι₁' _ (Double.fold_incl₁ B) hf₁') _ hγ' ρ n)
      (fun z q hz => twistedBoundary_copySimplex_eq_zero T' D' ι₁' h'.map_mem₁ _ γD' n z q
        fun p hp => hz (p, z.2) (Prod.ext hp rfl))
      (twistedBoundary_copySimplex T' D' ι₂' h'.map_mem₂ (Double.fold B)
        (hfold T' D' ι₂' _ (Double.fold_incl₂ B) hf₂') _ hγ' ρ n)
      (fun z q hz => twistedBoundary_copySimplex_eq_zero T' D' ι₂' h'.map_mem₂ _ γD' n z q
        fun p hp => hz (p, z.2) (Prod.ext hp rfl))
  · exact submatrix_eq_double (h.copy₁_eq_copy₂_iff r n)
      (fun x hx => (h.copy₁_eq_copy₂_iff r (n + 1) x x).2 ⟨rfl, hx⟩)
      (fun p q => twistedBoundary_eq_zero_of_inSet T ρ γ B n p q)
      (twistedBoundary_copySimplex T D ι₁ h.map_mem₁ (Double.fold B)
        (hfold T D ι₁ _ (Double.fold_incl₁ B) hf₁) _ hγ ρ n)
      (fun z q hz => twistedBoundary_copySimplex_eq_zero T D ι₁ h.map_mem₁ _ γD n z q
        fun p hp => hz (p, z.2) (Prod.ext hp rfl))
      (twistedBoundary_copySimplex T D ι₂ h.map_mem₂ (Double.fold B)
        (hfold T D ι₂ _ (Double.fold_incl₂ B) hf₂) _ hγ ρ n)
      (fun z q hz => twistedBoundary_copySimplex_eq_zero T D ι₂ h.map_mem₂ _ γD n z q
        fun p hp => hz (p, z.2) (Prod.ext hp rfl))
  · exact submatrix_eq_double (h'.copy₁_eq_copy₂_iff r n)
      (fun x hx => (h.copy₁_eq_copy₂_iff r n x x).2 ⟨rfl, hx⟩)
      (hPB n) (hQ₁ n) (hQ₁' n) (hQ₂ n) (hQ₂' n)

end SpineCalculus

end
