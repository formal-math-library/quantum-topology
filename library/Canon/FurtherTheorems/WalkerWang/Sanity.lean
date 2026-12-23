/-
Tests for transparent labels and for strings in the bulk of a Walker–Wang model.
-/
import Canon.CategoryTheory.Monoidal.Fusion.Braided
import Canon.FusionTheory.Coordinates
import Canon.FusionTheory.Nondegenerate.Sanity
import Canon.Lemmas.FusionTheory.WalkerWang.VisitUnitary
import Canon.Lemmas.LatticeConjectures.WalkerWangExamples.SignTheories
import Canon.Lemmas.FurtherTheorems.WalkerWang.ClosedLattice
import Canon.Lemmas.FurtherTheorems.WalkerWang.Confinement
import Canon.FurtherTheorems.WalkerWang
import Canon.Models.FurtherTheorems.WalkerWang.Prism

/-!
# Tests for strings in the bulk of a Walker–Wang model

* A label is transparent exactly when its simple object is, in any category with these coordinates
  (`isTransparent_iff`), and exactly when moving it round another label changes no topological spin
  (`isTransparent_iff_topologicalSpin`). The vacuum always is, and a braiding is nondegenerate when
  nothing else is (`isNondegenerate_iff`). Labels in products of transparent ones are transparent.
* The charge of the toric code in three dimensions is transparent, a semion is not
  (`isTransparent_signBraiding`), and neither is a charge of the toric code in two dimensions, which
  braids trivially with itself (`exists_toricCode`).
* A triangular prism is a lattice in a closed three-manifold with two balls
  (`nonempty_latticeIn_faces`). A string that goes through a triangle from one ball to the other
  threads this triangle alone (`exists_through`). It threads none if it comes back or ends at a
  vertex of the triangle (`exists_inAndOut`, `exists_inOnly`).
* The semion model is confined in the bulk, the toric code is not (`isBulkConfined_signBraiding`).
* No string runs along the curve of a two-cell (`not_along`), the curves of the two-cells are among
  those for the string (`edge_of_mem_loop`), and the path determines the two-cells that it threads
  (`toStringPath_injective`).
-/

namespace FurtherTheorems.WalkerWang.Sanity

open CategoryTheory MonoidalCategory FusionTheory Limits LatticeConjectures.SignModel

universe u v w

section Transparent

variable {M : Type w} [Fintype M] [DecidableEq M] {T : FusionTheory M} {B : T.Braiding}

/-- **Transparent labels are transparent objects**: if `T` and `B` are the coordinates of a braided
category for the simple objects `S a`, then `s` is transparent exactly when the double braiding of
`S s` with every object is the identity. -/
theorem isTransparent_iff {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} {S : M → C}
    (h : B.IsCoordinatesOf θ S) (s : M) :
    IsTransparent B s ↔ BraidedCategory.IsTransparent (S s) := by
  obtain ⟨⟨_, _⟩, -, hs, -, -, -, hall, -, -, -, -, e, -, -, -, hR⟩ := h
  have key (a c : M) (ψ : T.V s a c) : e s a c ψ ≫ (β_ (S s) (S a)).hom ≫ (β_ (S a) (S s)).hom =
      ∑ ψ', (B.R s a c * B.R a s c) ψ ψ' • e s a c ψ' := by
    rw [← Category.assoc, hR, Preadditive.sum_comp]
    simp only [Linear.smul_comp, hR, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
    exact Finset.sum_comm
  have dec (Y : C) : ∃ (n : ℕ) (l : Fin n → M) (p : ∀ i, Y ⟶ S (l i)) (g : ∀ i, S (l i) ⟶ Y),
      ∑ i, p i ≫ g i = 𝟙 Y := by
    obtain ⟨n, W, b, hW, ⟨hb⟩, ⟨f⟩⟩ := hs.isSemisimpleObject Y
    choose l i using fun i => hall (W i) (hW i)
    refine ⟨n, l, fun j => f.hom ≫ b.π j ≫ (i j).some.hom,
      fun j => (i j).some.inv ≫ b.ι j ≫ f.inv, ?_⟩
    simpa [Preadditive.sum_comp, Preadditive.comp_sum] using
      congrArg (fun g => f.hom ≫ g ≫ f.inv) (IsBilimit.total hb)
  constructor
  · intro hB Y
    have hg {X : C} {f : X ⟶ X} (hf : ∀ a (g : S a ⟶ X), g ≫ f = g) : f = 𝟙 X := by
      obtain ⟨n, l, p, g, h1⟩ := dec X
      rw [← Category.id_comp f, ← h1, Preadditive.sum_comp]
      exact Finset.sum_congr rfl fun i _ => by rw [Category.assoc, hf]
    have ha (a : M) : (β_ (S s) (S a)).hom ≫ (β_ (S a) (S s)).hom = 𝟙 _ := hg fun c g => by
      rw [← (e s a c).sum_repr g, Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun ψ _ => ?_
      rw [Linear.smul_comp, key, hB a c]
      simp [Matrix.one_apply]
    obtain ⟨n, l, p, g, h1⟩ := dec Y
    rw [← Category.id_comp (_ ≫ _), ← whiskerLeft_id, ← h1, whiskerLeft_sum, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [whiskerLeft_comp, Category.assoc, BraidedCategory.braiding_naturality_right_assoc,
      BraidedCategory.braiding_naturality_left, reassoc_of% (ha (l i))]
  · intro hB a c
    ext ψ ψ'
    have h1 := key a c ψ
    rw [hB, Category.comp_id] at h1
    simpa [Matrix.one_apply, Finsupp.single_apply] using
      (congrArg (fun g => (e s a c).repr g ψ') h1).symm

/-- Moving a label round another one is a quotient of topological spins. -/
theorem isTransparent_iff_topologicalSpin (s : M) : IsTransparent B s ↔
    ∀ a c, T.V s a c → T.topologicalSpin B c = T.topologicalSpin B s * T.topologicalSpin B a := by
  have h0 (a : M) := mul_ne_zero (B.topologicalSpin_ne_zero s) (B.topologicalSpin_ne_zero a)
  refine forall₂_congr fun a c => ?_
  rw [B.R_mul_R]
  refine ⟨fun h ψ => ?_, fun h => ?_⟩
  · have := congrFun (congrFun h ψ) ψ
    simpa [div_eq_one_iff_eq (h0 a)] using this
  · cases isEmpty_or_nonempty (T.V s a c) with
    | inl _ => exact Subsingleton.elim _ _
    | inr hV => rw [h hV.some, div_self (h0 a), one_smul]

/-- The vacuum is transparent, and in a nondegenerate braiding nothing else is. -/
theorem isNondegenerate_iff : B.IsNondegenerate ↔ ∀ s, IsTransparent B s ↔ s = T.one := by
  have h1 : IsTransparent B T.one := (isTransparent_iff_topologicalSpin _).2 fun a c ψ => by
    rw [← T.vacuum_left a c ψ, B.topologicalSpin_one, one_mul]
  refine forall_congr' fun s => ⟨fun h => ⟨fun hs => ?_, fun hs => hs ▸ h1⟩, fun h hs => ?_⟩
  · by_contra hne
    obtain ⟨a, c, hac⟩ := h hne
    exact hac (hs a c)
  · by_contra! hac
    exact hs (h.1 hac)

/-- All labels in the product of two transparent ones are transparent. -/
theorem isTransparent_of_splitting {s t u : M} (hs : IsTransparent B s) (ht : IsTransparent B t)
    (ψ : T.V s t u) : IsTransparent B u := by
  rw [isTransparent_iff_topologicalSpin] at *
  intro a c ξ
  obtain ⟨⟨f, ξ', η⟩, h⟩ : ∃ r, T.F s t a c ⟨u, ψ, ξ⟩ r ≠ 0 := by
    by_contra! h
    simpa [h] using T.F_mul_star s t a c ⟨u, ψ, ξ⟩ ⟨u, ψ, ξ⟩
  rw [hs _ _ ξ', ht _ _ η, hs _ _ ψ, mul_assoc]

/-- In a group with bimultiplicative phases a label is transparent when its phases with each label
in the two orders are inverse to each other. -/
theorem isTransparent_pointedBraiding {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (r : G → G → ℂ) (hunit hright hleft) (s : G) :
    IsTransparent (pointedBraiding r hunit hright hleft) s ↔ ∀ a, r s a * r a s = 1 := by
  refine ⟨fun h a => by_contra fun ha => monodromy_pointedBraiding_ne_one ha (h a _),
    fun h a c => Matrix.ext fun ψ ψ' => ?_⟩
  obtain ⟨rfl⟩ := ψ
  obtain rfl : ⟨rfl⟩ = ψ' := Subsingleton.elim (α := PLift _) _ _
  exact Matrix.mul_apply.trans ((sum_V_pointed (mul_comm a s) _).trans
    ((h a).trans (Matrix.one_apply_eq _).symm))

/-- The charge of the toric code in three dimensions is transparent, a semion is not. -/
theorem isTransparent_signBraiding (w : Bool) :
    IsTransparent (signBraiding w) (-1) ↔ w = false := by
  cases w
  · exact iff_of_true ((isTransparent_pointedBraiding (fun _ _ => 1) (fun _ _ => by simp)
      (fun _ _ _ => one_mul _) (fun _ _ _ => one_mul _) _).2 fun _ => mul_one 1) rfl
  · exact iff_of_false (fun h => absurd
      ((isNondegenerate_iff.1 (NondegenerateTest.isNondegenerate_semion semionBraiding) _).1 h)
      (by decide)) (by decide)

/-- A charge of the toric code in two dimensions braids trivially with itself and is not
transparent: it braids with a flux. -/
theorem exists_toricCode : ∃ B : (pointed (ℤˣ × ℤˣ)).Braiding,
    (∀ c, B.R (-1, 1) (-1, 1) c * B.R (-1, 1) (-1, 1) c = 1) ∧ ∀ s, IsTransparent B s ↔ s = 1 := by
  obtain ⟨B, -, h1, h⟩ := NondegenerateTest.exists_isNondegenerate_toricCode
  exact ⟨B, h1, isNondegenerate_iff.1 h⟩

end Transparent

section BulkPath

open CombinatorialMapB LatticeConjectures FurtherNotions.BoundaryStrings Prism

/-- The faces of a triangular prism cut a closed three-manifold into two balls. -/
theorem nonempty_latticeIn_faces : Nonempty (LatticeIn faces faces.cellulatedSpace) :=
  nonempty_latticeIn isCellulation_faces once_faces

/-- The path of a string in the prism that keeps to the curves for strings. -/
def pathOf (C : StringPath curves) (h : ∀ x ∈ C.start :: C.inner, 5 ≤ curveOf x) :
    BulkPath faces curves (Fin.castAdd 3) where
  toStringPath := C
  sourceCells := {p | C.source ∈ faces.plaquetteVertices p}
  targetCells := {p | C.target ∈ faces.plaquetteVertices p}
  threaded := {p | C.source ∉ faces.plaquetteVertices p ∧ C.target ∉ faces.plaquetteVertices p ∧
    ∃! w, StepsOver C w ∧
      (w ∈ curves.loop (p.castAdd 3) ∨ curves.chord w ∈ curves.loop (p.castAdd 3))}
  isSubsystem := ⟨place, isSubsystem⟩
  isGuided x hx p := by
    rw [← not_or, mem_loop]
    intro h₁
    have h₂ : 5 ≤ p.castAdd 3 := h₁ ▸ h x hx
    exact absurd p.2 (not_lt.2 h₂)
  mem_sourceCells _ := Iff.rfl
  mem_targetCells _ := Iff.rfl
  mem_threaded _ := Iff.rfl

theorem mem_threaded_pathOf {C : StringPath curves} {h : ∀ x ∈ C.start :: C.inner, 5 ≤ curveOf x}
    {p : Fin 5} : p ∈ (pathOf C h).threaded ↔ C.source ∉ faces.plaquetteVertices p ∧
      C.target ∉ faces.plaquetteVertices p ∧ ∃! w, StepsOver C w ∧ curveOf w = p.castAdd 3 := by
  simp only [← mem_loop]
  rfl

set_option synthInstance.maxSize 4000 in
/-- A string that goes through the triangle `3` from one ball to the other threads this triangle and
no other face. Three faces pass its source, and three its target. -/
theorem exists_through : ∃ C : BulkPath faces curves (Fin.castAdd 3), C.toStringPath = through ∧
    C.sourceCells = {0, 2, 4} ∧ C.targetCells = {0, 1, 4} ∧ C.threaded = {3} := by
  refine ⟨pathOf through (by decide +kernel), rfl, ?_, ?_, ?_⟩ <;> ext p
  · rw [BulkPath.mem_sourceCells, mem_plaquetteVertices]
    decide +kernel +revert
  · rw [BulkPath.mem_targetCells, mem_plaquetteVertices]
    decide +kernel +revert
  · simp only [mem_threaded_pathOf, mem_plaquetteVertices, StepsOver, exists_step_iff, ExistsUnique]
    decide +kernel +revert

set_option synthInstance.maxSize 4000 in
/-- A string that goes through the triangle and back threads no face. -/
theorem exists_inAndOut : ∃ C : BulkPath faces curves (Fin.castAdd 3),
    C.toStringPath = inAndOut ∧ C.threaded = ∅ := by
  refine ⟨pathOf inAndOut (by decide +kernel), rfl, Set.ext fun p => ?_⟩
  simp only [mem_threaded_pathOf, mem_plaquetteVertices, StepsOver, exists_step_iff, ExistsUnique]
  decide +kernel +revert

set_option synthInstance.maxSize 4000 in
/-- A string that goes through the triangle and ends at one of its vertices threads no face. -/
theorem exists_inOnly : ∃ C : BulkPath faces curves (Fin.castAdd 3),
    C.toStringPath = inOnly ∧ C.threaded = ∅ := by
  refine ⟨pathOf inOnly (by decide +kernel), rfl, Set.ext fun p => ?_⟩
  simp only [mem_threaded_pathOf, mem_plaquetteVertices, StepsOver, exists_step_iff, ExistsUnique]
  decide +kernel +revert

/-- No string runs along the curve of a face. -/
theorem not_along :
    ¬ ∃ C : BulkPath faces curves (Fin.castAdd 3), C.toStringPath = along := by
  rintro ⟨C, hC⟩
  have h := C.isGuided C.start (by simp) 3
  rw [← not_or, mem_loop, hC] at h
  exact h (by decide +kernel)

/-- Among the curves for the string, the one that belongs to a face runs along the same edges. -/
theorem edge_of_mem_loop (i : Fin 5 → Fin 8) (C : BulkPath faces curves i) (p : Fin 5) :
    ∀ x ∈ curves.loop (i p), ∃ y ∈ faces.loop p, graph.edge y.1 = graph.edge x.1 := by
  obtain ⟨f, hf⟩ := C.isSubsystem
  rw [FurtherNotions.WalkerWang.loop_subsystem hf.1 hf.2.1 hf.2.2, List.forall_mem_map]
  exact fun y hy => ⟨y, hy, rfl⟩

/-- The path determines the faces that it threads. -/
theorem toStringPath_injective {D V E F P Q : Type*} [Fintype D] [DecidableEq D] [DecidableEq V]
    {Γ : CombinatorialMapB D V E F} {L : PlaquetteCurves Γ P} {K : PlaquetteCurves Γ Q}
    {i : P → Q} : Function.Injective (BulkPath.toStringPath : BulkPath L K i → StringPath K) := by
  intro C C' h
  have hs : C.sourceCells = C'.sourceCells := Set.ext fun p => by
    rw [C.mem_sourceCells, C'.mem_sourceCells, h]
  have ht : C.targetCells = C'.targetCells := Set.ext fun p => by
    rw [C.mem_targetCells, C'.mem_targetCells, h]
  have hp : C.threaded = C'.threaded := Set.ext fun p => by
    rw [C.mem_threaded, C'.mem_threaded, h, hs, ht]
  cases C
  cases C'
  simp_all

end BulkPath

/-- In three dimensions the semion model is confined in the bulk, and the toric code is not. -/
theorem isBulkConfined_signBraiding (w : Bool) :
    IsBulkConfined (signTheory w) (signBraiding w) ↔ w = true := by
  cases w
  · exact iff_of_false (not_isBulkConfined (s := -1) (by decide)
      ((isTransparent_signBraiding false).2 rfl)) (by decide)
  · exact iff_of_true (isBulkConfined_of_isNondegenerate
      (NondegenerateTest.isNondegenerate_semion semionBraiding)) rfl

/-- A model without labels other than the vacuum is confined. -/
theorem isBulkConfined_trivial (B : trivial.Braiding) : IsBulkConfined trivial B :=
  fun _ _ _ s hs => absurd (Subsingleton.elim s _) hs

end FurtherTheorems.WalkerWang.Sanity
