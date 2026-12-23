/-
Tests for the category of open boundary types.
-/
import Canon.AlgebraicTopology.TQFT.TCFT.Chains
import Canon.ChainFactorization.OpenCategory
import Canon.ChainFactorization.CellularChains.Sanity
import Canon.ChainFactorization.OpenClosedCategory.Sanity
import Canon.ChainFactorization.OpenClosedMonoidal.Sanity
import Canon.Lemmas.ChainFactorization.ClosedSector.OpenIntervals

/-!
# Tests for `O^d_Λ`

* open boundaries, and the empty boundary, are objects; a circle is none;
* morphisms, their degrees and differentials are those of `OC^d_Λ`, and the differential is
  not zero;
* the union of open types is the union in `OC^d_Λ`, and the category is not zero;
* the union is strictly associative with the empty type as strict unit, every open type is the union
  of its intervals, and the order matters: the exchange of two intervals carries the Koszul sign and
  is no identity;
* along the boundary of a surface every brane ends as often as it starts, so an interval between two
  different branes bounds none; without branes only the empty surface is left.
-/

noncomputable section

namespace ChainFactorization.OpenTests

open CategoryTheory DGSymmetricMonoidalCategory CellularChainsTests

/-- An open boundary and the empty one are objects of `O^d_Λ`. -/
theorem hasNoClosed_loop (K : Type) [Field K] [CharZero K] (d : ℤ) :
    OpenClosed.hasNoClosed K d Bool ⟨loop⟩ ∧ OpenClosed.hasNoClosed K d Bool ⟨nothing⟩ :=
  ⟨rfl, rfl⟩

/-- Its objects are the purely open boundary types `openObjects`. -/
theorem hasNoClosed_iff_openObjects (K : Type) [Field K] [CharZero K] (d : ℤ)
    (α : OpenClosedBoundary Bool) :
    OpenClosed.hasNoClosed K d Bool ⟨α⟩ ↔ α ∈ OpenClosedBoundary.openObjects :=
  Iff.rfl

/-- A closed boundary is no object of `O^d_Λ`. -/
theorem not_hasNoClosed_circle (K : Type) [Field K] [CharZero K] (d : ℤ) :
    ¬ OpenClosed.hasNoClosed K d Bool ⟨circle⟩ :=
  Nat.one_ne_zero

/-- Every object of `O^d_Λ` has no closed boundary, and each such boundary type is one. -/
theorem exists_open_iff (K : Type) [Field K] [CharZero K] (d : ℤ) (α : OpenClosedBoundary Bool) :
    (∃ X : Open K d Bool, X.obj.boundary = α) ↔ α.numClosed = 0 :=
  ⟨fun ⟨X, h⟩ => h ▸ X.property, fun h => ⟨⟨⟨α⟩, h⟩, rfl⟩⟩

/-- Without branes the empty boundary type is still an object. -/
theorem nonempty_open_empty (K : Type) [Field K] [CharZero K] (d : ℤ) : Nonempty (Open K d Empty) :=
  ⟨⟨⟨⟨0, 0, Fin.elim0, Fin.elim0⟩⟩, rfl⟩⟩

/-- The union of two open types is their union among all types. -/
theorem tensorObj_open (K : Type) [Field K] [CharZero K] (d : ℤ) (X Y : Open K d Bool) :
    (tensorObj (R := K) X Y).obj.boundary = X.obj.boundary.union Y.obj.boundary :=
  rfl

/-- The complexes of morphisms and the union of morphisms are those of `OC^d_Λ`. -/
theorem openInclusion_complexes (K : Type) [Field K] [CharZero K] (d : ℤ)
    (X Y X' Y' : Open K d Bool) (f : X ⟶ Y) (g : X' ⟶ Y') (n : ℤ) :
    (f ∈ ChainDGCategory.homDeg (R := K) X Y n ↔
        f.hom ∈ ChainDGCategory.homDeg (R := K) X.obj Y.obj n) ∧
      (ChainDGCategory.d (R := K) X Y f).hom = ChainDGCategory.d (R := K) X.obj Y.obj f.hom ∧
      (tensorHom (R := K) f g).hom = tensorHom (R := K) f.hom g.hom :=
  ⟨Iff.rfl, rfl, rfl⟩

/-- The differential is not zero: a square of open boundaries degenerates into two nodal cells. -/
theorem exists_open_d_ne_zero :
    ∃ (X Y : Open ℚ 0 (Fin 4)) (f : X ⟶ Y), ChainDGCategory.d (R := ℚ) X Y f ≠ 0 := by
  refine ⟨⟨⟨fourBranes⟩, rfl⟩, ⟨⟨noBranes⟩, rfl⟩, ObjectProperty.homMk (chainClass ℚ 0 squareDisc),
    fun h => OpenClosedTests.d_square_ne_zero.1 ?_⟩
  have h' := congrArg InducedCategory.Hom.hom h
  exact h'

/-- Four intervals, the sides of a square. -/
abbrev fourIntervals (K : Type) [Field K] [CharZero K] (d : ℤ) : Open K d (Fin 4) :=
  ⟨⟨fourBranes⟩, rfl⟩

/-- No interval, with four branes. -/
abbrev noIntervals (K : Type) [Field K] [CharZero K] (d : ℤ) : Open K d (Fin 4) :=
  ⟨⟨noBranes⟩, rfl⟩

/-- The boundary of the square is the difference of its two degenerations into triangles, with these
signs. -/
theorem d_square (K : Type) [Field K] [CharZero K] (d : ℤ) :
    (ChainDGCategory.d (fourIntervals K d) (noIntervals K d)
      (ObjectProperty.homMk (chainClass K d squareDisc))).hom =
        chainClass K d OpenClosedTests.nodalB - chainClass K d OpenClosedTests.nodalA :=
  OpenClosedTests.d_square K d

/-- A union of open types has the braiding of `OC^d_Λ`. -/
theorem braiding_open_hom (K : Type) [Field K] [CharZero K] (d : ℤ) (X Y : Open K d Bool) :
    (braiding (R := K) X Y).hom.hom = (braiding (R := K) X.obj Y.obj).hom :=
  rfl

/-- The category is not the zero category. -/
theorem exists_id_ne_zero (d : ℤ) : ∃ X : Open ℚ d Bool, 𝟙 X ≠ 0 :=
  ⟨⟨⟨nothing⟩, rfl⟩, fun h => chainClass_empty_ne_zero d
    (congrArg InducedCategory.Hom.hom h)⟩

section Union

/-- One interval with both ends on the brane `true`. -/
abbrev interval (K : Type) [Field K] [CharZero K] (d : ℤ) : Open K d Bool := ⟨⟨loop⟩, rfl⟩

/-- The empty boundary type. -/
abbrev emptyType (K : Type) [Field K] [CharZero K] (d : ℤ) : Open K d Bool := ⟨⟨nothing⟩, rfl⟩

/-- The disc with one incoming interval, the counit. -/
abbrev counit (K : Type) [Field K] [CharZero K] (d : ℤ) : interval K d ⟶ emptyType K d :=
  ObjectProperty.homMk (chainClass K d ([.disc [(0, some true)], .openIn 0 0] :
    CellList loop nothing))

/-- Disjoint union of open types is strictly associative, and the empty boundary type is a strict
unit on both sides. -/
theorem exists_strictUnital (K : Type) [Field K] [CharZero K] (d : ℤ) :
    ∃ S : StrictUnitalDGSymmetricMonoidalCategory K (Open K d Bool),
      S.toDGSymmetricMonoidalCategory = Open.disjointUnion ∧ S.unit = emptyType K d :=
  ⟨fullStrictUnital _ OpenClosed.hasNoClosed_tensorObj rfl, rfl, rfl⟩

/-- Every object of `O^d_Λ` is the union of its intervals, in their order. -/
theorem eq_union_intervals (K : Type) [Field K] [CharZero K] (d : ℤ) (X : Open K d Bool) :
    X = (List.ofFn fun i => (⟨⟨⟨0, 1, fun _ => X.obj.boundary.src i,
      fun _ => X.obj.boundary.tgt i⟩⟩, rfl⟩ : Open K d Bool)).foldr
        (tensorObj (R := K)) (emptyType K d) := by
  conv_lhs => rw [ClosedSector.eq_foldr_tensorObj X]
  have h (p : Bool × Bool) : (TheoryCalabiYau.openObject [p] : Open K d Bool) =
      ⟨⟨⟨0, 1, fun _ => p.1, fun _ => p.2⟩⟩, rfl⟩ :=
    ObjectProperty.FullSubcategory.ext (congrArg OpenClosed.mk
      (congrArg₂ (OpenClosedBoundary.mk 0 1) (funext fun i => by fin_cases i; rfl)
        (funext fun i => by fin_cases i; rfl)))
  simp only [h]
  rfl

/-- The union depends on the order of its factors: the intervals of the first come first. -/
theorem tensorObj_ne_swap (K : Type) [Field K] [CharZero K] (d : ℤ) :
    ∃ X Y : Open K d Bool, tensorObj (R := K) X Y ≠ tensorObj (R := K) Y X := by
  refine ⟨⟨⟨⟨0, 1, fun _ => false, fun _ => true⟩⟩, rfl⟩, interval K d, fun h => ?_⟩
  exact Bool.false_ne_true (congrArg (fun X : Open K d Bool =>
    if h : 0 < X.obj.boundary.numOpen then X.obj.boundary.src ⟨0, h⟩ else true) h)

/-- The union of two counits is the surface of the two discs, with sign `+1` for every twist. -/
theorem tensorHom_counit (K : Type) [Field K] [CharZero K] (d : ℤ) :
    (tensorHom (R := K) (counit K d) (counit K d)).hom =
      chainClass K d ([.disc [(0, some true)], .openIn ⟨0, by decide⟩ 0,
        .disc [(1, some true)], .openIn ⟨1, by decide⟩ 1] :
          CellList (loop.union loop) (nothing.union nothing)) :=
  (CellList.unionChains_chainClass _ _).trans rfl

/-- The counit has degree `d`. -/
theorem counit_mem (K : Type) [Field K] [CharZero K] (d : ℤ) :
    counit K d ∈ ChainDGCategory.homDeg (interval K d) (emptyType K d) d := by
  have h := chainClass_mem (K := K) (d := d) ([.disc [(0, some true)], .openIn 0 0] :
    CellList loop nothing)
  rwa [show CellList.degree ([.disc [(0, some true)], .openIn 0 0] : CellList loop nothing) d = d by
    simp [CellList.degree, CellItem.degree, CellItem.cellDim, CellItem.detCount]] at h

/-- The exchange carries the Koszul sign: for `d = 1` it changes the sign of the union of two
counits, which is not zero. -/
theorem braiding_comp_counits :
    (braiding (R := ℚ) (interval ℚ 1) (interval ℚ 1)).hom ≫
        tensorHom (counit ℚ 1) (counit ℚ 1) = -tensorHom (counit ℚ 1) (counit ℚ 1) ∧
      tensorHom (R := ℚ) (counit ℚ 1) (counit ℚ 1) ≠ 0 := by
  refine ⟨?_, fun h => ?_⟩
  · have h := braiding_naturality (R := ℚ) (counit_mem ℚ 1) (counit_mem ℚ 1)
    rw [show (braiding (R := ℚ) (emptyType ℚ 1) (emptyType ℚ 1)).hom = 𝟙 _ from rfl,
      Category.comp_id, mul_one, Int.negOnePow_one, Units.neg_smul, one_smul] at h
    exact (neg_eq_iff_eq_neg.2 h).symm
  · have h' := congrArg InducedCategory.Hom.hom h
    exact OpenClosedMonoidalTests.tensorHom_openCap_ne_zero h'

/-- So the exchange of two intervals is not the identity. -/
theorem braiding_interval_ne_id :
    (braiding (R := ℚ) (interval ℚ 1) (interval ℚ 1)).hom ≠ 𝟙 _ := fun h => by
  have h' := congrArg InducedCategory.Hom.hom h
  exact OpenClosedMonoidalTests.braiding_ne_id.1 h'

end Union

section Branes

variable {L : Type*} {α β : OpenClosedBoundary L}

/-- A sum over the values of a partial function. -/
theorem sum_filterMap {X : Type*} {n : ℕ} (f : X → Option (Fin n × ℕ)) (g : Fin n → ℕ) {l : List X}
    (h : ((l.filterMap f).map Prod.fst).Perm (List.finRange n)) :
    (l.map fun x => (f x).elim 0 fun p => g p.1).sum = ∑ o, g o := by
  rw [Fin.sum_univ_def, ← (h.map g).sum_eq]
  clear h
  induction l with
  | nil => rfl
  | cons x l ih => cases h : f x <;> simp [h, ih]

open Classical in
/-- Along the boundary of a surface every brane ends as often as it starts. -/
theorem sum_src_add_sum_tgt {l : CellList α β} (h : l.IsNodal) (x : L) :
    (∑ o, if α.src o = x then 1 else 0) + (∑ o, if β.tgt o = x then 1 else 0) =
      (∑ o, if α.tgt o = x then 1 else 0) + ∑ o, if β.src o = x then 1 else 0 := by
  let A : ℕ → ℕ := fun a => if l.labelAfter a = some x then 1 else 0
  let B : ℕ → ℕ := fun a => if l.labelBefore a = some x then 1 else 0
  have h1 : (l.slots.map A).sum = (l.slots.map B).sum := by
    have hp : (l.slots.map l.next).Perm l.slots :=
      (List.subperm_of_subset (h.nodup_slots.map l.next.injective)
        (List.forall_mem_map.2 fun a => h.next_mem_slots)).perm_of_length_le (by simp)
    rw [← (hp.map B).sum_eq, List.map_map]
    simp [A, B, Function.comp_def, CellList.labelBefore_next]
  rw [← (h.ends_perm.map A).sum_eq, ← (h.ends_perm.map B).sum_eq, List.flatMap_def,
    List.map_flatten, List.map_flatten, List.sum_flatten, List.sum_flatten] at h1
  simp only [List.map_map, Function.comp_def] at h1
  rw [← sum_filterMap _ _ h.openIn_perm, ← sum_filterMap _ _ h.openIn_perm,
    ← sum_filterMap _ _ h.openOut_perm, ← sum_filterMap _ _ h.openOut_perm]
  refine Nat.add_left_cancel (n := (l.map fun y => (y.ends.map A).sum).sum) ?_
  nth_rw 2 [h1]
  simp only [← List.sum_map_add]
  refine congrArg List.sum (List.map_congr_left fun y hy => ?_)
  cases y <;> simp only [A, B, CellItem.ends, CellItem.openInIndex, CellItem.openOutIndex]
  case edge a b => simp [h.edge_labels a b hy, add_comm]
  case openIn o a => simp [h.openIn_labels o a hy, add_comm]
  case openOut o a => simp [h.openOut_labels o a hy, add_comm]
  case closedIn o a => simp [h.closedIn_labels o a hy]
  all_goals rfl

/-- Non-example. No surface has an interval between two different branes for its whole boundary, so
there is no morphism but zero. -/
theorem hom_eq_zero_of_ne (K : Type) [Field K] [CharZero K] (d : ℤ)
    (f : (⟨⟨⟨0, 1, fun _ => false, fun _ => true⟩⟩, rfl⟩ : Open K d Bool) ⟶
      ⟨⟨⟨0, 0, Fin.elim0, Fin.elim0⟩⟩, rfl⟩) : f = 0 := by
  refine InducedCategory.hom_ext ?_
  have h : LinearMap.id (R := K) (M := SurfaceChains K d
      (⟨0, 1, fun _ => false, fun _ => true⟩ : OpenClosedBoundary Bool)
      ⟨0, 0, Fin.elim0, Fin.elim0⟩) = 0 :=
    surfaceChains_ext fun l hl => absurd (sum_src_add_sum_tgt hl true) (by simp)
  exact LinearMap.congr_fun h f.hom

/-- Value. Without branes there is only the empty surface. -/
theorem eq_smul_id (K : Type) [Field K] [CharZero K] (d : ℤ) (X : Open K d Empty) (f : X ⟶ X) :
    ∃ c : K, f = c • 𝟙 X := by
  obtain ⟨⟨⟨C, O, s, t⟩⟩, hC⟩ := X
  change C = 0 at hC
  subst hC
  cases O with
  | succ n => exact (s 0).elim
  | zero =>
    let S : Submodule K (SurfaceChains K d ⟨0, 0, s, t⟩ ⟨0, 0, s, t⟩) := K ∙ chainClass K d []
    have h : ∀ l : CellList (⟨0, 0, s, t⟩ : OpenClosedBoundary Empty) ⟨0, 0, s, t⟩,
        l.IsNodal → l = [] := fun l hl => List.eq_nil_iff_forall_not_mem.2 fun x hx => by
      have hs : ∀ a, a ∉ l.slots := fun a ha =>
        hl.labelAfter_ne_none rfl ha (Subsingleton.elim _ _)
      match x with
      | .freeDisc x => exact x.elim
      | .disc [] => exact hl.disc_ne_nil _ hx rfl
      | .disc (p :: w) => exact hs p.1 (List.mem_map_of_mem (List.mem_flatMap_of_mem hx
          (List.mem_cons_self : p ∈ p :: w)))
      | .annulus c w => exact c.elim0
      | .edge a b => exact hs a (hl.end_mem_slots hx List.mem_cons_self)
      | .closedIn c a => exact c.elim0
      | .openIn o a => exact o.elim0
      | .openOut o a => exact o.elim0
    have hf : ∀ y : SurfaceChains K d ⟨0, 0, s, t⟩ ⟨0, 0, s, t⟩, y ∈ S := fun y =>
      (Submodule.Quotient.mk_eq_zero S).1
      (LinearMap.congr_fun (surfaceChains_ext (F := S.mkQ) (G := 0) fun l hl => by
        rw [h l hl]
        exact (Submodule.Quotient.mk_eq_zero S).2 (Submodule.mem_span_singleton_self _)) y)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hf f.hom)
    exact ⟨c, InducedCategory.hom_ext hc.symm⟩

end Branes

end ChainFactorization.OpenTests

end
