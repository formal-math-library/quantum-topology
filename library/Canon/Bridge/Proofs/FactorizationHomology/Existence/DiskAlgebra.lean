/-
The restriction of a symmetric monoidal functor of surfaces to the disks.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.SymMon
import Canon.Bridge.Proofs.FactorizationHomology.Products.Segal
import Canon.Bridge.Proofs.FactorizationHomology.StandardAlgebra.DiskUnions
import Canon.Bridge.Proofs.InfinityCat.Powers.Composition
import Canon.Lemmas.InfinityCat.OperadicNerveDegenerate

/-!
# Disk algebras from functors of surfaces

An edge that is coCartesian among the disks is coCartesian among all families of surfaces: it is
the push of its source followed by an equivalence. So the restriction to the disks of a symmetric
monoidal functor of surfaces is a disk algebra.

* `isCoCartesianEdge_of_disk`: the coCartesian edges of the disks.
* `isDiskAlgebra_restrict`: the disk algebra.
-/

universe w

open CategoryTheory Simplicial Opposite InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

open OperadicNerve PrTensor

/-- The operadic nerve of oriented surfaces is symmetric monoidal over finite pointed sets. -/
theorem isSymmetricMonoidal_surfaces :
    IsSymmetricMonoidal (OperadicNerve.proj (Surface.forget.{w + 1} false)
      (Surface.continuous_comp.{w + 1} false)) :=
  OperadicNerve.isSymmetricMonoidal_proj (U := Surface.forget.{w + 1} false)
    (hC := Surface.continuous_comp.{w + 1} false)
    ⟨(Surface.plane.{w + 1} false).restrict ⊥, Surface.isEmpty_restrict_bot _,
      fun Z => Surface.nonempty_unique_hom_of_isEmpty _ Z⟩
    fun A B => let ⟨S, inl, inr, _, _, h⟩ := Surface.exists_isBinaryDisjointUnion A B
      ⟨S, inl, inr, h⟩

/-- An edge that is coCartesian among the disks is coCartesian among all families of surfaces. -/
theorem isCoCartesianEdge_of_disk (e : (Disk2Op.{w + 1} false false : SSet.{w + 2}) _⦋1⦌)
    (he : IsCoCartesianEdge ((Disk2Op.{w + 1} false false).ι ≫ (Mfld2Op.{w + 1} false).2) e) :
    IsCoCartesianEdge (Mfld2Op.{w + 1} false).2 e.1 := by
  obtain ⟨e, hF⟩ := e
  obtain ⟨X, Y, F, rfl⟩ := OperadicNerve.exists_edge_eq e
  have hX : ∀ i, (X.2 i).IsDiskUnion false := by
    have h₀ : family ((OperadicNerve _ _).map (SimplexCategory.δ (1 : Fin 2)).op (edge F)) = X :=
      (congrArg family (δ_one_edge F)).trans (family_vertex X)
    exact (show ∀ i, (X.2 i).IsDiskUnion false from h₀ ▸ hF (SimplexCategory.δ (1 : Fin 2)))
  choose S inc hS hY using fun j : Fin Y.1 =>
    exists_isDisjointUnion (U := Surface.forget.{w + 1} false)
      (Surface.continuous_comp.{w + 1} false) (Surface.IsDiskUnion false) exists_empty_diskUnion
      exists_sum_diskUnion {i : Fin X.1 // Fam.Hom.index F i = some j} (fun i => X.2 i)
      fun i => hX i
  let P : OperadicNerve.Fam (Surface.forget.{w + 1} false)
    (Surface.continuous_comp.{w + 1} false) := Fam.ofFn _ _ S
  let u : X ⟶ P := Fam.pushHom X (Fam.Hom.index F) S inc hY
  have key : ∀ G : OperadicNerve.Fam (Surface.forget.{w + 1} false)
      (Surface.continuous_comp.{w + 1} false), G = X ∨ G = P →
      ∀ j, (G.2 j).IsDiskUnion false := by
    rintro G (rfl | rfl) j
    · exact hX j
    · exact hS j
  have hmem : edge u ∈ (Disk2Op.{w + 1} false false).obj (op ⦋1⦌) :=
    fun v => key _ (family_map_edge _ v)
  obtain ⟨g, g', γ₁, γ₂, hg, h₁, h₁', h₂, h₂'⟩ :=
    CoherentNerve.exists_homotopyInverse_of_isCoCartesianEdge_fullSubcomplex
      (Fam.indexFunctor (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false))
      (Fam.isConstantOnEdges_indexFunctor _ _) (proj _ _) (fun _ _ => rfl) _ u
      (Fam.isStrictlyCoCartesian_pushHom X _ S inc hY) F (𝟙 _) (𝟙 _) (Category.id_comp _)
      (Category.id_comp _)
      ((Category.comp_id _).trans (Fam.index_pushHom X _ S inc hY)) hmem hF he
  have hpath : ∀ {Z : OperadicNerve.Fam (Surface.forget.{w + 1} false)
      (Surface.continuous_comp.{w + 1} false)} (h : Z ⟶ Z)
      (γ : (SimplicialCategory.sHom Z Z) _⦋1⦌),
      (SimplicialCategory.sHom Z Z).δ 1 γ = SimplicialCategory.homEquiv' Z Z (𝟙 Z) →
      (SimplicialCategory.sHom Z Z).δ 0 γ = SimplicialCategory.homEquiv' Z Z h →
      Joined (𝟙 Z) h := fun {Z} h γ e1 e0 =>
    joined_of_edge γ
      (by rw [← OperadicNerve.Fam.homEquiv'_symm_eq]
          exact (congrArg _ e1).trans (Equiv.symm_apply_apply _ _))
      (by rw [← OperadicNerve.Fam.homEquiv'_symm_eq]
          exact (congrArg _ e0).trans (Equiv.symm_apply_apply _ _))
  obtain ⟨p⟩ := hpath _ γ₁ h₁ h₁'
  obtain ⟨q⟩ := hpath _ γ₂ h₂ h₂'
  have hq : SSet.InnerFibration (OperadicNerve.proj (Surface.forget.{w + 1} false)
      (Surface.continuous_comp.{w + 1} false)) :=
    isSymmetricMonoidal_surfaces.{w}.isCoCartesianFibration.1
  have hge : IsCoCartesianEdge (OperadicNerve.proj (Surface.forget.{w + 1} false)
      (Surface.continuous_comp.{w + 1} false)) (edge g) := by
    refine isCoCartesianEdge_of_isEquivalenceEdge hq ?_
    let ed : ∀ {A B : OperadicNerve.Fam (Surface.forget.{w + 1} false)
        (Surface.continuous_comp.{w + 1} false)}, (A ⟶ B) →
        SSet.Edge (OperadicNerve.vertex A) (OperadicNerve.vertex B) := fun {A B} h =>
      SSet.Edge.mk (edge h) (OperadicNerve.δ_one_edge h) (OperadicNerve.δ_zero_edge h)
    refine SSet.isEquivalenceEdge_of_edge_eq (e := ed g) rfl ⟨⟨ed g', ?_, ?_⟩⟩
    · exact SSet.Edge.CompStruct.mk (OperadicNerve.triangle g g' p)
        (OperadicNerve.δ_two_triangle g g' p) (OperadicNerve.δ_zero_triangle g g' p)
        ((OperadicNerve.δ_one_triangle g g' p).trans (OperadicNerve.σ_zero_vertex P).symm)
    · exact SSet.Edge.CompStruct.mk (OperadicNerve.triangle g' g q)
        (OperadicNerve.δ_two_triangle g' g q) (OperadicNerve.δ_zero_triangle g' g q)
        ((OperadicNerve.δ_one_triangle g' g q).trans (OperadicNerve.σ_zero_vertex Y).symm)
  let t := OperadicNerve.triangle u g (Path.refl (u ≫ g))
  have ht := IsCoCartesianEdge.comp_triangle hq t
    ((OperadicNerve.δ_two_triangle u g _).symm ▸
      OperadicNerve.isCoCartesianEdge_edge_pushHom X _ S inc hY)
    ((OperadicNerve.δ_zero_triangle u g _).symm ▸ hge)
  rw [OperadicNerve.δ_one_triangle, hg] at ht
  exact ht

variable {k : Type w} [CommRing k] {𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k}

/-- The restriction to the disks of a symmetric monoidal functor of surfaces is a disk algebra. -/
theorem isDiskAlgebra_restrict [IsSymmetricMonoidal (PrOp.proj.{w} k)]
    (h : IsSymMonFunctor (Mfld2Op.{w + 1} false).2 (PrOp.proj k) 𝔽) :
    IsDiskAlgebra false false (PrOp.proj k) ((Disk2Op.{w + 1} false false).ι ≫ 𝔽) :=
  ⟨inferInstance, by rw [Category.assoc, h.1],
    fun e he => h.2 e.1 (isCoCartesianEdge_of_disk e he)⟩

end FactorizationHomology.Bridge

end
