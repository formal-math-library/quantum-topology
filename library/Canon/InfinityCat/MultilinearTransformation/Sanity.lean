import Canon.InfinityCat.MultilinearTransformation
import Canon.InfinityCat.ProjectionMap.Sanity
import Canon.Lemmas.InfinityCat.Cylinder

/-!
# Tests of multilinear transformations

Over a point tuples and tensor transformations are the tensor triples of edges.  For
join-semilattices a pair with a third element above both is multilinear, and is a tensor product
only when the third is the join.  Composing with a constant transformation changes nothing.
-/

noncomputable section

namespace InfinityCat.MultilinearTransformationSanity

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SymmetricMonoidalInfinityCategory JoinFam

universe u

section Point

variable (C : SymmetricMonoidalInfinityCategory.{u})

/-- An edge, as a transformation over a point. -/
def ofEdge (e : C.total _⦋1⦌) : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ C.total :=
  snd _ _ ≫ yonedaEquiv.symm e

/-- The ends of an edge are the ends of its transformation. -/
theorem ofEdge_ι {y z : C.total _⦋0⦌} (e : Edge y z) :
    ι₀ ≫ ofEdge C e.edge = SSet.const y ∧ ι₁ ≫ ofEdge C e.edge = SSet.const z := by
  constructor
  · rw [ofEdge, ι₀_snd_assoc, SSet.const_comp]
    refine congrArg SSet.const ?_
    rw [← stdSimplex_δ_one_id]
    exact ((SSet.δ_naturality_apply (yonedaEquiv.symm e.edge) (1 : Fin 2) _).trans
      (congrArg (C.total.δ 1) ((SSet.yonedaEquiv_comp (𝟙 _) (yonedaEquiv.symm e.edge)).symm.trans
        (by rw [Category.id_comp, Equiv.apply_symm_apply])))).trans e.src_eq
  · rw [ofEdge, ι₁_snd_assoc, SSet.const_comp]
    refine congrArg SSet.const ?_
    rw [← stdSimplex_δ_zero_id]
    exact ((SSet.δ_naturality_apply (yonedaEquiv.symm e.edge) (0 : Fin 2) _).trans
      (congrArg (C.total.δ 0) ((SSet.yonedaEquiv_comp (𝟙 _) (yonedaEquiv.symm e.edge)).symm.trans
        (by rw [Category.id_comp, Equiv.apply_symm_apply])))).trans e.tgt_eq

/-- An edge is a coCartesian transformation over a point when it is a coCartesian edge. -/
theorem isCoCartesianTransformation_ofEdge_iff {f : NFin.{u} _⦋1⦌} (e : C.total _⦋1⦌) :
    IsCoCartesianTransformation C.proj f (ofEdge C e) ↔
      C.proj.app _ e = f ∧ IsCoCartesianEdge C.proj e := by
  have hsnd : lift (SSet.const ((stdSimplex.objEquiv.symm (𝟙 _) : (Δ[0] : SSet.{u}) _⦋0⦌)))
      (𝟙 (Δ[1] : SSet.{u})) ≫ snd (Δ[0] : SSet.{u}) Δ[1] = 𝟙 _ := lift_snd _ _
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨?_, ?_⟩
    · have h := congrArg (lift (SSet.const ((stdSimplex.objEquiv.symm (𝟙 _) :
        (Δ[0] : SSet.{u}) _⦋0⦌))) (𝟙 (Δ[1] : SSet.{u})) ≫ ·) h₁
      simp only [ofEdge, ← Category.assoc, hsnd, Category.id_comp] at h
      have h' := congrArg yonedaEquiv h
      rwa [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h'
    · have h := h₂ (stdSimplex.objEquiv.symm (𝟙 _))
      simp only [ofEdge, ← Category.assoc, hsnd, Category.id_comp,
        Equiv.apply_symm_apply] at h
      exact h
  · rintro ⟨h₁, h₂⟩
    refine ⟨?_, fun k => ?_⟩
    · rw [ofEdge, Category.assoc]
      congr 1
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, h₁]
    · simpa only [ofEdge, ← Category.assoc, lift_snd, Category.id_comp,
        Equiv.apply_symm_apply] using h₂

/-- A tensor triple is a tuple with a tensor transformation. -/
theorem of_isTensorTriple {x : C.total _⦋0⦌} {a b w : (underlying C.proj : SSet.{u}) _⦋0⦌}
    {r₀ : Edge x a.1} {r₁ : Edge x b.1} {t : Edge x w.1} (h : C.IsTensorTriple r₀ r₁ t) :
    IsTupleOf C.proj (fun i => SSet.const (![a, b] i)) (SSet.const x)
        (fun i => ofEdge C (![r₀.edge, r₁.edge] i)) ∧
      IsTensorTransformation C.proj 2 (SSet.const x) (SSet.const w) (ofEdge C t.edge) := by
  obtain ⟨⟨h₀, h₀'⟩, ⟨h₁, h₁'⟩, ht, ht'⟩ := h
  have hs := fun {y z : C.total _⦋0⦌} (e : Edge y z) => ofEdge_ι C e
  have hc : ∀ {y : C.total _⦋0⦌}, (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C.total) ≫ C.proj =
      SSet.const (C.proj.app _ y) := fun {y} => SSet.const_comp _ _
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨(hs t).1, (hs t).2.trans (SSet.const_comp w (underlying C.proj).ι).symm, ?_⟩,
    (isCoCartesianTransformation_ofEdge_iff C t.edge).2 ⟨ht, ht'⟩⟩
  · rw [hc]
    refine congrArg SSet.const ?_
    rw [← r₀.src_eq, SSet.δ_naturality_apply, h₀]
    exact (NFin.rho.{u} 2 0).src_eq
  · intro i; fin_cases i
    · exact (hs r₀).1
    · exact (hs r₁).1
  · intro i; fin_cases i
    · exact (hs r₀).2.trans (SSet.const_comp a (underlying C.proj).ι).symm
    · exact (hs r₁).2.trans (SSet.const_comp b (underlying C.proj).ι).symm
  · intro i; fin_cases i
    · exact (isCoCartesianTransformation_ofEdge_iff C r₀.edge).2 ⟨h₀, h₀'⟩
    · exact (isCoCartesianTransformation_ofEdge_iff C r₁.edge).2 ⟨h₁, h₁'⟩
  · exact ((isCoCartesianTransformation_ofEdge_iff C t.edge).2 ⟨ht, ht'⟩).1

/-- A tensor triple exhibits a tensor product of two functors out of a point. -/
theorem isTensorOf_of_isTensorTriple {x : C.total _⦋0⦌}
    {a b w : (underlying C.proj : SSet.{u}) _⦋0⦌}
    {r₀ : Edge x a.1} {r₁ : Edge x b.1} {t : Edge x w.1} (h : C.IsTensorTriple r₀ r₁ t) :
    IsPointwiseTensorOf C.proj (fun i => SSet.const (![a, b] i)) (SSet.const x)
      (fun i => ofEdge C (![r₀.edge, r₁.edge] i)) (SSet.const w) (ofEdge C t.edge) :=
  of_isTensorTriple C h

end Point

section Joins

variable {L : Type u} [SemilatticeSup L] [OrderBot L]

/-- An element, as an object of the underlying infinity-category. -/
abbrev member (a : L) : (underlying (joinCat L).proj : SSet.{u}) _⦋0⦌ :=
  ⟨ComposableArrows.mk₀ (point a), mk₀_point_mem_fibre a⟩

/-- The family of two elements. -/
abbrev two (a b : L) : JoinFam L := ⟨2, ![a, b]⟩

/-- The map from two elements to one above both. -/
def upperHom {a b c : L} (h : a ≤ c) (h' : b ≤ c) : two a b ⟶ point c :=
  ⟨FinPtd.fold.{u} 2, fun i _ _ => by fin_cases i <;> assumption⟩

open ProjectionMapSanity in
/-- For a join-semilattice a pair and an element above both give a multilinear transformation; it
exhibits a tensor product only when the element is the join. -/
theorem isTensor_join_iff (a b c : L) (h : a ≤ c) (h' : b ≤ c) :
    IsMultilinearTransformation (joinCat L).proj 2 (SSet.const (ComposableArrows.mk₀ (two a b)))
        (SSet.const (member c)) (ofEdge (joinCat L) (nerve.edgeMk (upperHom h h')).edge) ∧
      (IsTensorTransformation (joinCat L).proj 2 (SSet.const (ComposableArrows.mk₀ (two a b)))
          (SSet.const (member c)) (ofEdge (joinCat L) (nerve.edgeMk (upperHom h h')).edge) ↔
        c = a ⊔ b) := by
  let f := upperHom h h' 
  have hp : (joinCat L).proj.app _ (nerve.edgeMk f).edge = (NFin.fold.{u} 2).edge :=
    nerveMap_app_mk₁ (index L) f
  have key : IsMultilinearTransformation (joinCat L).proj 2
      (SSet.const (ComposableArrows.mk₀ (pair a b))) (SSet.const (pt c))
      (ofEdge (joinCat L) (nerve.edgeMk f).edge) :=
    ⟨(ofEdge_ι (joinCat L) (nerve.edgeMk f)).1,
      (ofEdge_ι (joinCat L) (nerve.edgeMk f)).2.trans
        (SSet.const_comp (pt c) (underlying (joinCat L).proj).ι).symm, by
      rw [ofEdge, Category.assoc]
      congr 1
      apply yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hp]⟩
  refine ⟨key, fun ht => ?_, ?_⟩
  · obtain ⟨-, hc⟩ := (isCoCartesianTransformation_ofEdge_iff (joinCat L) (nerve.edgeMk f).edge).1 ht.2
    exact ProjectionMapSanity.eq_sup_of_isTensorTriple (a := a) (b := b) (c := c)
      (r₀ := nerve.edgeMk (fstHom a b)) (r₁ := nerve.edgeMk (sndHom a b)) (t := nerve.edgeMk f)
      ⟨(isTensorTriple_pair a b).1, (isTensorTriple_pair a b).2.1, hp, hc⟩
  · rintro rfl
    have hf : upperHom (a := a) (b := b) h h' = joinHom a b := Subtype.ext rfl
    exact ⟨key, (isCoCartesianTransformation_ofEdge_iff (joinCat L) (nerve.edgeMk f).edge).2
      ⟨hp, (isTensorTriple_pair a b).2.2.2⟩⟩

/-- The map of an element to itself over the map sending the one point to one. -/
def selfHom (a : L) : point a ⟶ point a :=
  ⟨FinPtd.fold.{u} 1, fun _ _ _ => le_rfl⟩

omit [SemilatticeSup L] [OrderBot L] in
/-- Constant maps out of the point to different vertices are different. -/
theorem const_injective {E : SSet.{u}} {x y : E _⦋0⦌}
    (h : (SSet.const x : (Δ[0] : SSet.{u}) ⟶ E) = SSet.const y) : x = y := by
  have := congrArg (fun g : (Δ[0] : SSet.{u}) ⟶ E =>
    g.app _ (stdSimplex.obj₀Equiv.symm 0)) h
  simpa [const_app_vertex] using this

/-- The tuple of no functors lies over the empty set of points, so an element is not one. -/
theorem not_isTupleOf_empty (a : L) :
    ¬ IsTupleOf (joinCat L).proj (K := Δ[0]) (n := 0) Fin.elim0
      (SSet.const (ComposableArrows.mk₀ (point a))) Fin.elim0 := fun h => by
  have h' := const_injective ((SSet.const_comp _ _).symm.trans h.over)
  have h'' := congrArg (fun s : ComposableArrows FinPtd.{u} 0 => (s.obj 0).down) h'
  exact Nat.one_ne_zero h''

/-- The source of the edge of an element is that element only. -/
theorem ne_of_selfHom {a b : L} (hab : a ≠ b) :
    ι₀ ≫ ofEdge (joinCat L) (nerve.edgeMk (selfHom a)).edge ≠
      SSet.const (ComposableArrows.mk₀ (point b)) := fun h =>
  hab (mk₀_point_eq_iff.1
    (const_injective ((ofEdge_ι (joinCat L) (nerve.edgeMk (selfHom a))).1.symm.trans h)))

/-- The identity projection of `a` does not exhibit another element as a tuple of `a`. -/
theorem not_isTupleOf_other (a b : L) (hab : a ≠ b) :
    ¬ IsTupleOf (joinCat L).proj (K := Δ[0]) (fun _ : Fin 1 => SSet.const (member a))
      (SSet.const (ComposableArrows.mk₀ (point b)))
      (fun _ => ofEdge (joinCat L) (nerve.edgeMk (selfHom a)).edge) :=
  fun h => ne_of_selfHom hab (h.ι₀_proj 0)

/-- The identity of `a` is not multilinear out of another element. -/
theorem not_isMultilinear_other (a b : L) (hab : a ≠ b) :
    ¬ IsMultilinearTransformation (joinCat L).proj 1 (K := Δ[0])
      (SSet.const (ComposableArrows.mk₀ (point b))) (SSet.const (member a))
      (ofEdge (joinCat L) (nerve.edgeMk (selfHom a)).edge) :=
  fun h => ne_of_selfHom hab h.ι₀_eq

/-- A composite of the edge of an inequality and a constant is not constant. -/
theorem not_composite_constant (a b : L) (h : a ≤ b) (hab : a ≠ b) :
    ¬ IsCompositeTransformation
      (ofEdge (joinCat L) (nerve.edgeMk (pointHom h)).edge)
      (fst (Δ[0] : SSet.{u}) Δ[1] ≫ SSet.const (ComposableArrows.mk₀ (point b)))
      (fst (Δ[0] : SSet.{u}) Δ[1] ≫ SSet.const (ComposableArrows.mk₀ (point b))) := by
  rintro ⟨σ, h2, -, h1⟩
  have hv : ι₀ ≫ ((Δ[0] : SSet.{u}) ◁ stdSimplex.δ (1 : Fin 3)) =
      ι₀ ≫ ((Δ[0] : SSet.{u}) ◁ stdSimplex.δ (2 : Fin 3)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp only [Category.assoc, whiskerLeft_snd, ι₀_snd_assoc, SSet.const_comp]
      congr 1
  have := congrArg (ι₀ ≫ ·) h2
  simp only [← Category.assoc, ← hv] at this
  simp only [Category.assoc, h1] at this
  rw [← Category.assoc, ι₀_fst, Category.id_comp] at this
  exact hab.symm (mk₀_point_eq_iff.1
    (const_injective (this.trans (ofEdge_ι (joinCat L) (nerve.edgeMk (pointHom h))).1)))

end Joins

/-- Composing with a constant transformation changes nothing. -/
theorem isComposite_constant {E K : SSet.{u}} (u : K ⊗ Δ[1] ⟶ E) :
    IsCompositeTransformation u (fst K Δ[1] ≫ ι₁ ≫ u) u := by
  refine ⟨(K ◁ stdSimplex.σ (1 : Fin 2)) ≫ u, ?_, ?_, ?_⟩
  · rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
      show stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) from
        (SSet.stdSimplex : CosimplicialObject SSet.{u}).δ_comp_σ_succ (i := (1 : Fin 2)),
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  · rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
      show stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
          stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) from
        (SSet.stdSimplex : CosimplicialObject SSet.{u}).δ_comp_σ_of_le (i := (0 : Fin 2))
          (j := (0 : Fin 1)) (by simp), ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp only [whiskerLeft_snd, Category.assoc, ι₁_snd, SSet.comp_const]
      refine (congrArg (snd K Δ[1] ≫ ·) ?_).trans (SSet.comp_const _ _)
      exact congrArg (fun g => g ≫ stdSimplex.δ (0 : Fin 2))
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ (SSet.const (stdSimplex.obj₀Equiv.symm 0)))
        |>.trans (by rw [SSet.const_comp]; congr 1)
  · rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
      show stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) from
        (SSet.stdSimplex : CosimplicialObject SSet.{u}).δ_comp_σ_self (i := (1 : Fin 2)),
      MonoidalCategory.whiskerLeft_id, Category.id_comp]

end InfinityCat.MultilinearTransformationSanity

end
