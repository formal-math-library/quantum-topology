/-
Edges of the operadic nerve of surfaces and of `PrOp k` for embeddings of planes.
-/
import Canon.FactorizationHomology.SurfaceHomology
import Canon.Lemmas.FactorizationHomology.EmptyImage
import Canon.Lemmas.FactorizationHomology.SingleHom
import Canon.Lemmas.FactorizationHomology.ZeroAlgebra
import Canon.Lemmas.FactorizationHomology.ZeroAlgebraEdge
import Canon.Lemmas.InfinityCat.OperadicNerveCells
import Canon.Lemmas.InfinityCat.OperadicNerveDegenerate
import Canon.Lemmas.InfinityCat.OperadicNerveMember
import Canon.Lemmas.PrOperad.Morphisms
import Canon.Lemmas.PrOperad.Object
import Canon.Lemmas.PrOperad.Simplices

/-!
# Edges for embeddings of planes

Lemmas on edges of the ∞-category of surfaces and of `PrTensor.PrOp k` that the tests of the
functor of an embedding of discs use.  None of them mentions that notion.

* `InfinityCat.OperadicNerve.edge_eq_edge_ofEmpty`: edges of morphisms from a family without
  members.
* `PrTensor.PrOp.edge_ofMulti_eq_edge_ofObj`: the edge of a functor of no variable is the edge
  of an object.
* `FactorizationHomology.const_app_edge`: a constant map on an edge.
* `FactorizationHomology.nonempty_iso_of_app_edge_comp`: a map of simplicial sets to `PrOp k`
  takes a composite of morphisms of families of surfaces to a functor isomorphic to the
  composite of the functors.
* `InfinityCat.OperadicNerve.Fam.memberHom_copies_one`, `PrTensor.PrOp.Fam.Hom.proj_single`:
  the projection of a one-member family to its member is the identity.
* `FactorizationHomology.zeroAlgebra_app_edge_memberHom`: the zero algebra on the projections
  of a family of planes.
* `FactorizationHomology.Mfld2Op.permHom`, `FactorizationHomology.Mfld2Op.permHom_comp_memberHom`:
  the permutations of a family of copies of a surface and their composites with the
  projections.
* `FactorizationHomology.nonempty_functor_iso_comap_of_app_edge_permHom`: a map that sends
  projections to projections sends a permutation of copies of a surface to a functor isomorphic
  to the permutation of the variables.
-/

universe w u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite InfinityCat

namespace InfinityCat.OperadicNerve

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}

/-- The edge of a morphism from a family without members is the edge of the morphism from the
empty family. -/
theorem edge_eq_edge_ofEmpty {X Y : Fam U hC} (hX : X = Fam.empty U hC) (f : X ⟶ Y) :
    edge f = edge (Fam.Hom.ofEmpty Y) := by
  subst hX
  exact congrArg edge (Fam.Hom.eq_ofEmpty f)

/-- The morphism from a family with one member to this member is the identity. -/
theorem Fam.memberHom_copies_one (d : C) (i : Fin 1) :
    Fam.memberHom (Fam.copies U hC 1 d) i = 𝟙 (Fam.copies U hC 1 d) := by
  refine Subtype.ext (funext fun j => ?_)
  obtain rfl : j = i := Subsingleton.elim _ _
  obtain rfl : j = 0 := Subsingleton.elim _ _
  exact Fam.memberHom_apply_self _ _

end InfinityCat.OperadicNerve

namespace PrTensor.PrOp

variable {k : Type w} [CommRing k]

/-- The edge of a functor of no variable is the edge of its object. -/
theorem edge_ofMulti_eq_edge_ofObj {X : PrOp.Fam.{w} k} (hX : X = Fam.empty k)
    {D : Pr.{w, w, w+1} k} (G : X.total ⥤ D.carrier) (hG : IsCocontinuousMultilinear k G)
    (x : X.total) : edge (Fam.Hom.ofMulti G hG) = edge (Fam.Hom.ofObj (G.obj x)) := by
  subst hX
  rw [← Fam.Hom.ofObj_toObj (Fam.Hom.ofMulti G hG)]
  exact congrArg (fun d => edge (Fam.Hom.ofObj d))
    (congrArg G.obj (funext fun i => i.elim0))

/-- The identity of a one-member family sends its index to the index of the target. -/
theorem Fam.Hom.index_id_single (C : Pr.{w, w, w+1} k) (i : Fin (Fam.single C).1) :
    Fam.Hom.index (𝟙 (Fam.single C)) i = some 0 :=
  (Fam.Hom.index_id _ i).trans (congrArg some (Subsingleton.elim _ _))

/-- The functor of one variable `(V) ↦ V` is cocontinuous and linear. -/
theorem isCocontinuousMultilinear_eval (C : Pr.{w, w, w+1} k) :
    IsCocontinuousMultilinear k (Pi.eval (fun _ : Fin 1 => C.carrier) 0) :=
  Fam.Hom.isCocontinuousMultilinear_multi (𝟙 (Fam.single C)) (Fam.Hom.index_id_single C)

/-- The identity of a one-member family is the morphism of the functor `(V) ↦ V`. -/
theorem Fam.Hom.ofMulti_eval (C : Pr.{w, w, w+1} k) :
    Fam.Hom.ofMulti (X := Fam.single C) (Pi.eval (fun _ : Fin 1 => C.carrier) 0)
      (isCocontinuousMultilinear_eval C) = 𝟙 (Fam.single C) :=
  Fam.Hom.ofMulti_multi (𝟙 (Fam.single C)) (Fam.Hom.index_id_single C)

/-- The projection of a one-member family to its member is the identity. -/
theorem Fam.Hom.proj_single (C : Pr.{w, w, w+1} k) (i : Fin (Fam.single C).1) :
    Fam.Hom.proj (Fam.single C) i = 𝟙 (Fam.single C) := by
  obtain rfl : i = 0 := Subsingleton.elim _ _
  refine Fam.Hom.ext' (funext fun j => ?_) ?_
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    exact (Fam.Hom.index_proj_self _ _).trans (Fam.Hom.index_id _ _).symm
  · refine (Fam.Hom.functor_reindex _ _ _).trans ?_
    refine Functor.pi_ext _ _ fun j => ?_
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rfl

end PrTensor.PrOp

namespace FactorizationHomology

open PrTensor

variable {k : Type w} [CommRing k]

/-- Two morphisms with the same source and the same target that give the same chain of one
arrow are equal. -/
theorem eq_of_mk₁_eq {E : Type*} [Category E] {X Y : E} {f g : X ⟶ Y}
    (h : ComposableArrows.mk₁ f = ComposableArrows.mk₁ g) : f = g :=
  CoherentNerve.hom_eq_of_sigma_mk_eq (congrArg
    (fun F : ComposableArrows E 1 =>
      (⟨F.obj 0, F.obj 1, F.map (homOfLE (Fin.zero_le (1 : Fin 2)))⟩ : Σ A B : E, A ⟶ B)) h)

variable (k) in
/-- Every functor of several variables from the zero category to the zero category is
cocontinuous and linear in each variable. -/
theorem isCocontinuousMultilinear_zero {n : ℕ}
    (G : (Fin n → (PrCat.zero.{w} k).carrier) ⥤ (PrCat.zero.{w} k).carrier) :
    IsCocontinuousMultilinear k G :=
  fun _ _ => PrCat.additive_linear_preservesColimits_zero k _

variable (k) in
/-- The zero algebra sends the projections of a family of planes to the projections of the
family of copies of the zero category. -/
theorem zeroAlgebra_app_edge_memberHom (s : Bool) (n : ℕ) (i : Fin n) :
    (zeroAlgebra k s).app _ (OperadicNerve.edge (OperadicNerve.Fam.memberHom
      (OperadicNerve.Fam.copies (Surface.forget.{w+1} s) (Surface.continuous_comp.{w+1} s) n
        (Surface.plane s)) i)) =
      PrOp.edge (PrOp.Fam.Hom.proj (PrOp.Fam.of fun _ : Fin n => PrCat.zero.{w} k) i) :=
  zeroAlgebra_app_edge k s _ _ (funext fun j => by
    rw [OperadicNerve.Fam.index_memberHom]
    by_cases h : j = i
    · subst h
      rw [if_pos rfl]
      exact PrOp.Fam.Hom.index_proj_self _ _
    · rw [if_neg h]
      exact PrOp.Fam.Hom.index_proj_of_ne _ h)

/-- The map that is constant at a category `C` sends every edge to the edge of the identity of
the one-member family of `C`. -/
theorem const_app_edge {X : SSet.{w + 2}} (C : Pr.{w, w, w+1} k) (x : X _⦋1⦌) :
    (SSet.const (PrOp.pt C) : X ⟶ PrOp.{w} k).app (op ⦋1⦌) x =
      PrOp.edge (𝟙 (PrOp.Fam.single C)) := by
  have hσ : (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) = SimplexCategory.σ 0 := by
    ext i : 3
    exact Subsingleton.elim (α := Fin 1) _ _
  have h1 : (SSet.const (PrOp.pt C) : X ⟶ PrOp.{w} k).app (op ⦋1⦌) x =
      (PrOp.{w} k).σ 0 (PrOp.pt C) := by
    change (PrOp.{w} k).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (PrOp.pt C) = _
    rw [hσ]
    rfl
  rw [h1, PrOp.pt_eq_vertex, PrOp.σ_zero_vertex]

variable {s : Bool} {𝔽 : (Mfld2Op.{w+1} s).1 ⟶ PrOp.{w} k}

/-- The image of the edge of a composite of morphisms of families of surfaces is the edge of a
morphism of families of categories whose functor is isomorphic to the composite of the
functors of the images of the two morphisms. -/
theorem nonempty_iso_of_app_edge_comp
    {X Y Z : OperadicNerve.Fam (Surface.forget.{w+1} s) (Surface.continuous_comp.{w+1} s)}
    (f : X ⟶ Y) (g : Y ⟶ Z) {X' Y' Z' : PrOp.Fam.{w} k} (f' : X' ⟶ Y') (g' : Y' ⟶ Z')
    (h' : X' ⟶ Z') (hf : 𝔽.app _ (OperadicNerve.edge f) = PrOp.edge f')
    (hg : 𝔽.app _ (OperadicNerve.edge g) = PrOp.edge g')
    (hh : 𝔽.app _ (OperadicNerve.edge (f ≫ g)) = PrOp.edge h') :
    Nonempty (PrOp.Fam.Hom.functor h' ≅ PrOp.Fam.Hom.functor f' ⋙ PrOp.Fam.Hom.functor g') := by
  let τ : (Mfld2Op.{w+1} s).1 _⦋2⦌ := OperadicNerve.triangle f g (Path.refl _)
  have h2 : (PrOp.{w} k).δ 2 (𝔽.app _ τ) = PrOp.edge f' := by
    rw [← SSet.δ_naturality_apply]
    exact (congrArg (𝔽.app _) (OperadicNerve.δ_two_triangle _ _ _)).trans hf
  have h0 : (PrOp.{w} k).δ 0 (𝔽.app _ τ) = PrOp.edge g' := by
    rw [← SSet.δ_naturality_apply]
    exact (congrArg (𝔽.app _) (OperadicNerve.δ_zero_triangle _ _ _)).trans hg
  have h1 : (PrOp.{w} k).δ 1 (𝔽.app _ τ) = PrOp.edge h' := by
    rw [← SSet.δ_naturality_apply]
    exact (congrArg (𝔽.app _) (OperadicNerve.δ_one_triangle _ _ _)).trans hh
  exact ((PrOp.exists_two_simplex_iff_comp _ _ _).1 ⟨_, h2, h0, h1⟩).2

/-- What the morphism from a family of copies of a surface to its member of index `j` does
with the member of index `i`. -/
theorem Mfld2Op.memberHom_copies_apply (S : Surface.{w} s) {n : ℕ} (j i : Fin n) :
    (OperadicNerve.Fam.memberHom
      (OperadicNerve.Fam.copies (Surface.forget.{w} s) (Surface.continuous_comp.{w} s) n S)
        j).1 i = if i = j then Sum.inr ⟨0, 𝟙 S⟩ else Sum.inl PUnit.unit := by
  by_cases h : i = j
  · subst h
    rw [if_pos rfl]
    exact OperadicNerve.Fam.memberHom_apply_self _ _
  · rw [if_neg h]
    exact OperadicNerve.Fam.memberHom_apply_of_ne _ h

/-- The morphism of the family of `n` copies of a surface to itself that permutes the
members: the `i`-th copy goes to the `σ i`-th copy by the identity. -/
noncomputable def Mfld2Op.permHom (S : Surface.{w} s) {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    OperadicNerve.Fam.copies (Surface.forget.{w} s) (Surface.continuous_comp.{w} s) n S ⟶
      OperadicNerve.Fam.copies _ _ n S :=
  OperadicNerve.Fam.Hom.ofCopies σ (fun _ => 𝟙 S) (fun _ => Surface.Hom.injective _)
    (fun _ _ h h' => absurd (σ.injective h') h)

/-- Permuting the members and then keeping the member of index `j` keeps the member of index
`σ⁻¹ j`. -/
theorem Mfld2Op.permHom_comp_memberHom (S : Surface.{w} s) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (j : Fin n) :
    Mfld2Op.permHom S σ ≫ OperadicNerve.Fam.memberHom
        (OperadicNerve.Fam.copies (Surface.forget.{w} s) (Surface.continuous_comp.{w} s) n S) j =
      OperadicNerve.Fam.memberHom (OperadicNerve.Fam.copies _ _ n S) (σ.symm j) := by
  refine Subtype.ext (funext fun i => ?_)
  rw [OperadicNerve.Fam.comp_apply, Mfld2Op.memberHom_copies_apply]
  have hi : (Mfld2Op.permHom S σ).1 i = Sum.inr ⟨σ i, 𝟙 S⟩ := rfl
  rw [hi]
  by_cases h : i = σ.symm j
  · have h' : σ i = j := by rw [h, σ.apply_symm_apply]
    rw [if_pos h]
    refine (OperadicNerve.Fam.compComponent_inr_of_eq_inr
      (X := OperadicNerve.Fam.copies (Surface.forget.{w} s) (Surface.continuous_comp.{w} s) n S)
      (Y := OperadicNerve.Fam.copies (Surface.forget.{w} s) (Surface.continuous_comp.{w} s) n S)
      (Z := OperadicNerve.Fam.singleObj (Surface.forget.{w} s) (Surface.continuous_comp.{w} s) S)
      (i := i) (j := σ i) (𝟙 S) (m := 0) (g := 𝟙 S)
      ((Mfld2Op.memberHom_copies_apply S j (σ i)).trans (if_pos h'))).trans ?_
    rw [Category.comp_id]
  · have h' : σ i ≠ j := fun h'' => h (by rw [← h'', σ.symm_apply_apply])
    rw [if_neg h]
    exact OperadicNerve.Fam.compComponent_inr_of_eq_inl
      (X := OperadicNerve.Fam.copies (Surface.forget.{w} s) (Surface.continuous_comp.{w} s) n S)
      (Y := OperadicNerve.Fam.copies (Surface.forget.{w} s) (Surface.continuous_comp.{w} s) n S)
      (Z := OperadicNerve.Fam.singleObj (Surface.forget.{w} s) (Surface.continuous_comp.{w} s) S)
      (i := i) (j := σ i) (𝟙 S)
      ((Mfld2Op.memberHom_copies_apply S j (σ i)).trans (if_neg h'))

/-- Let `𝔽` send the projections of the family of `n` copies of a surface `S` to the
projections of the family of `n` copies of a category `A`.  Then the functor of the morphism
to which `𝔽` sends the permutation of the copies of `S` by `σ` is isomorphic to the
permutation of the variables: it sends `(V_i)` to `(V_{σ⁻¹ j})_j`. -/
theorem nonempty_functor_iso_comap_of_app_edge_permHom {n : ℕ} {S : Surface.{w+1} s}
    {A : Pr.{w, w, w+1} k}
    (hproj : ∀ i : Fin n, 𝔽.app _ (OperadicNerve.edge (OperadicNerve.Fam.memberHom
      (OperadicNerve.Fam.copies (Surface.forget.{w+1} s) (Surface.continuous_comp.{w+1} s) n S)
        i)) = PrOp.edge (PrOp.Fam.Hom.proj (PrOp.Fam.of fun _ : Fin n => A) i))
    (σ : Equiv.Perm (Fin n))
    (T : PrOp.Fam.of (fun _ : Fin n => A) ⟶ PrOp.Fam.of (fun _ : Fin n => A))
    (hT : 𝔽.app _ (OperadicNerve.edge (Mfld2Op.permHom S σ)) = PrOp.edge T) :
    Nonempty (PrOp.Fam.Hom.functor T ≅ Pi.comap (fun _ : Fin n => A.carrier) σ.symm) := by
  have key : ∀ j : Fin n,
      Nonempty (PrOp.Fam.Hom.functor T ⋙ Pi.eval (fun _ : Fin n => A.carrier) j ≅
        Pi.comap (fun _ : Fin n => A.carrier) σ.symm ⋙
          Pi.eval (fun _ : Fin n => A.carrier) j) := by
    intro j
    obtain ⟨ε⟩ := nonempty_iso_of_app_edge_comp (Mfld2Op.permHom S σ)
      (OperadicNerve.Fam.memberHom _ j) T (PrOp.Fam.Hom.proj _ j)
      (PrOp.Fam.Hom.proj (PrOp.Fam.of fun _ : Fin n => A) (σ.symm j)) hT (hproj j)
      (by rw [Mfld2Op.permHom_comp_memberHom]; exact hproj (σ.symm j))
    exact ⟨(Functor.isoWhiskerRight ε (Pi.eval (fun _ : Fin 1 => A.carrier) 0)).symm⟩
  exact ⟨NatIso.pi' fun j => Classical.choice (key j)⟩

end FactorizationHomology
