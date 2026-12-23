/-
Framed disks and pairs under disjoint union as a symmetric monoidal ∞-category.
-/
import Canon.ChainFactorization.MarkedCubes
import Canon.Lemmas.InfinityCat.OperadicNerveMonoidal

/-!
# Framed disks and pairs form a symmetric monoidal ∞-category

A union of pieces is the disjoint union of two others when its pieces are theirs, with their
marks.

## Main results

* `ChainFactorization.isSymmetricMonoidal_markedDiskOp`.
* `ChainFactorization.isCoCartesianEdge_markedDiskOp`: the tensor product is disjoint union.
-/

open CategoryTheory Topology Simplicial InfinityCat FactorizationHomology
open scoped unitInterval

noncomputable section

namespace ChainFactorization

variable {d n : ℕ}

namespace MarkedCubes

variable (a b : MarkedCubes d n)

/-- The pieces of one of two unions. -/
def side : Bool → MarkedCubes d n := fun i => bif i then b else a

/-- The pieces of two unions, numbered one after the other. -/
def sumEquiv : (Σ i, Fin (side a b i).card) ≃ Fin (a.card + b.card) :=
  Fintype.equivFinOfCardEq <| by
    rw [Fintype.card_sigma, Fintype.sum_bool, Fintype.card_fin, Fintype.card_fin]
    exact add_comm _ _

/-- Two unions side by side. -/
def union : MarkedCubes d n :=
  ⟨a.card + b.card,
    fun c => (side a b ((sumEquiv a b).symm c).1).marked ((sumEquiv a b).symm c).2⟩

theorem marked_union (i : Bool) (c : Fin (side a b i).card) :
    (union a b).marked (sumEquiv a b ⟨i, c⟩) = (side a b i).marked c := by
  change (side a b ((sumEquiv a b).symm (sumEquiv a b ⟨i, c⟩)).1).marked
    ((sumEquiv a b).symm (sumEquiv a b ⟨i, c⟩)).2 = _
  rw [Equiv.symm_apply_apply]

/-- One of the two unions inside both. -/
def incl (i : Bool) : side a b i ⟶ union a b :=
  ⟨Emb1.inclCubes (sumEquiv a b) i, fun p => by
    obtain ⟨c, y⟩ := p
    exact and_congr (Eq.congr_left (marked_union a b i c)) Iff.rfl,
    fun p _ t v hv => hv⟩

variable {a b}

/-- A point of the union comes from one side. -/
theorem exists_incl_eq (p : (union a b).pts) : ∃ i q, (incl a b i).1.map q = p := by
  obtain ⟨c, y⟩ := p
  obtain ⟨⟨i, x⟩, rfl⟩ := (sumEquiv a b).surjective c
  exact ⟨i, (x, y), rfl⟩

/-- Morphisms on the two sides with disjoint images as one morphism. -/
def glue {Z : MarkedCubes d n} (g : ∀ i, side a b i ⟶ Z)
    (hg : ∀ i i', i ≠ i' → Disjoint (Set.range (g i).1.map) (Set.range (g i').1.map)) :
    union a b ⟶ Z :=
  ⟨Emb1.glueCubes (sumEquiv a b) (fun i => (g i).1) hg, by
    have h : ∀ i, (Emb1.glueCubes (sumEquiv a b) (fun i => (g i).1) hg).comp (incl a b i).1 =
        (g i).1 := Emb1.glueCubes_comp_inclCubes _ _ hg
    refine ⟨fun p => ?_, fun p hp t => ?_⟩ <;> obtain ⟨i, q, rfl⟩ := exists_incl_eq p
    · refine Iff.trans ?_ ((incl a b i).2.1 q).symm
      refine Iff.trans ?_ ((g i).2.1 q)
      rw [← h i]
      rfl
    · have h₁ := (g i).2.2 q (((incl a b i).2.1 q).1 hp) t
      have e := DFunLike.congr_fun (congrArg Emb1.path (h i)) (q, t)
      change _ * (1 : GLn n) = _ at e
      rw [mul_one] at e
      exact e ▸ h₁⟩

theorem incl_comp_glue {Z : MarkedCubes d n} (g : ∀ i, side a b i ⟶ Z)
    (hg : ∀ i i', i ≠ i' → Disjoint (Set.range (g i).1.map) (Set.range (g i').1.map))
    (i : Bool) :
    incl a b i ≫ glue g hg = g i :=
  Subtype.ext (Emb1.glueCubes_comp_inclCubes _ _ hg i)

/-- A morphism out of the union is the glued one of its restrictions. -/
theorem disjoint_range_incl_comp {Z : MarkedCubes d n} (f : union a b ⟶ Z) (i i' : Bool)
    (h : i ≠ i') :
    Disjoint (Set.range (incl a b i ≫ f).1.map) (Set.range (incl a b i' ≫ f).1.map) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨⟨c, y⟩, rfl⟩ ⟨⟨c', y'⟩, hc⟩
  have h₁ := congrArg Prod.fst (f.1.injective_map hc)
  exact h (congrArg Sigma.fst ((sumEquiv a b).injective h₁)).symm

theorem eq_glue {Z : MarkedCubes d n} (f : union a b ⟶ Z) :
    f = glue (fun i => incl a b i ≫ f) (disjoint_range_incl_comp f) :=
  Subtype.ext (Emb1.eq_glueCubes _ _ (disjoint_range_incl_comp f) f.1 fun _ => rfl)

variable (a b)

theorem isBinaryDisjointUnion :
    IsBinaryDisjointUnion (points d n) a b (union a b) (incl a b false) (incl a b true) := by
  refine ⟨⟨(incl a b false).1.injective_map, (incl a b true).1.injective_map⟩, ?_, ?_,
    fun Z => ?_, fun Z f g _ _ hfg => ?_⟩
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨⟨c, y⟩, rfl⟩ ⟨⟨c', y'⟩, hc⟩
    exact Bool.false_ne_true
      (congrArg Sigma.fst ((sumEquiv a b).injective (congrArg Prod.fst hc))).symm
  · refine Set.eq_univ_of_forall fun p => ?_
    obtain ⟨i, q, rfl⟩ := exists_incl_eq p
    cases i
    exacts [Or.inl ⟨q, rfl⟩, Or.inr ⟨q, rfl⟩]
  · let r : (union a b ⟶ Z) → (a ⟶ Z) × (b ⟶ Z) :=
      fun f => (incl a b false ≫ f, incl a b true ≫ f)
    have hr : Continuous r := by
      exact ((continuous_comp _ _ _).comp (continuous_const.prodMk continuous_id)).prodMk
        ((continuous_comp _ _ _).comp (continuous_const.prodMk continuous_id))
    let pick : (a ⟶ Z) × (b ⟶ Z) → ∀ i, side a b i ⟶ Z :=
      fun p i => Bool.rec (motive := fun i => side a b i ⟶ Z) p.1 p.2 i
    have hp : ∀ f : Set.range r, ∀ i i', i ≠ i' →
        Disjoint (Set.range (pick f i).1.map) (Set.range (pick f i').1.map) := by
      rintro ⟨_, f, rfl⟩ i i' h
      cases i <;> cases i' <;> first
        | exact absurd rfl h
        | exact disjoint_range_incl_comp f _ _ h
    have hc : Continuous fun f : Set.range r => glue (pick f) (hp f) := by
      refine Continuous.subtype_mk (Emb1.continuous_glueCubes (sumEquiv a b)
        (fun (f : Set.range r) i => (pick f i).1) hp fun i => ?_) _
      cases i
      exacts [continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val),
        continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)]
    have hl : ∀ f, glue (pick (r f)) (hp ⟨r f, f, rfl⟩) = f := fun f => by
      refine Subtype.ext (Emb1.eq_glueCubes _ _ (hp ⟨r f, f, rfl⟩) f.1 fun i => ?_).symm
      cases i <;> rfl
    refine (IsEmbedding.subtypeVal (p := (· ∈ Set.range r))).comp
      (f := Set.rangeFactorization r)
      (Function.LeftInverse.isEmbedding (f := fun f : Set.range r => glue (pick f) (hp f))
        (g := Set.rangeFactorization r) hl hc ?_)
    exact hr.subtype_mk _
  · refine ⟨glue (fun i => Bool.rec (motive := fun i => side a b i ⟶ Z) f g i) ?_,
      incl_comp_glue _ _ false, incl_comp_glue _ _ true⟩
    intro i i' h
    cases i <;> cases i' <;> first
      | exact absurd rfl h
      | exact hfg
      | exact hfg.symm

/-- The empty union. -/
def empty : MarkedCubes d n :=
  ⟨0, Fin.elim0⟩

/-- There is exactly one morphism out of the empty union. -/
theorem nonempty_unique_empty_hom (Z : MarkedCubes d n) : Nonempty (Unique (empty ⟶ Z)) := by
  let e : (Σ i : PEmpty.{1}, Fin (PEmpty.elim i)) ≃ Fin 0 := Equiv.equivOfIsEmpty _ _
  refine ⟨⟨⟨Emb1.glueCubes e (fun i => i.elim) fun i => i.elim, fun p => p.1.elim0,
    fun p => p.1.elim0⟩⟩, fun f => Subtype.ext ?_⟩
  exact Emb1.eq_glueCubes e _ (fun i => i.elim) f.1 fun i => i.elim

end MarkedCubes

variable (d n)

/-- Framed disks and pairs under disjoint union form a symmetric monoidal ∞-category. -/
theorem isSymmetricMonoidal_markedDiskOp : IsSymmetricMonoidal (markedDiskOp.proj d n) :=
  OperadicNerve.isSymmetricMonoidal_proj (MarkedCubes.points d n) MarkedCubes.continuous_comp
    ⟨MarkedCubes.empty, ⟨fun p => p.1.elim0⟩, MarkedCubes.nonempty_unique_empty_hom⟩
    fun a b => ⟨_, _, _, MarkedCubes.isBinaryDisjointUnion a b⟩

variable {d n}

/-- **The tensor product of framed disks and pairs is their disjoint union.**  If `Y j` is the
disjoint union of the members of a family that a map of pointed sets sends to `j`, the inclusions
form a coCartesian edge. -/
theorem isCoCartesianEdge_markedDiskOp
    (X : OperadicNerve.Fam (MarkedCubes.points d n) MarkedCubes.continuous_comp) {l : ℕ}
    (α : Fin X.1 → Option (Fin l)) (Y : Fin l → MarkedCubes d n)
    (inc : ∀ (j : Fin l) (i : {i : Fin X.1 // α i = some j}), X.2 i ⟶ Y j)
    (hY : ∀ j, IsDisjointUnion (MarkedCubes.points d n)
      (fun i : {i : Fin X.1 // α i = some j} => X.2 i) (Y j) (inc j)) :
    IsCoCartesianEdge (markedDiskOp.proj d n)
      (OperadicNerve.edge (OperadicNerve.Fam.pushHom X α Y inc hY)) :=
  OperadicNerve.isCoCartesianEdge_edge_pushHom X α Y inc hY

end ChainFactorization
