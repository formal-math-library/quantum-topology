/-
The disks over a surface without boundary.
-/
import Canon.FactorizationHomology.SurfaceHomology
import Canon.Lemmas.FactorizationHomology.SurfaceInvariant

/-!
# The disks over a surface without boundary

A morphism of surfaces sends boundary points to boundary points.  So a disjoint union of
model disks with corners that has a morphism to a surface `M` without boundary point is a
disjoint union of copies of the plane: every disk with corners over `M` is a disjoint union
of planes over `M`.

## Main results

* `InfinityCat.isLeftKanExtendedAt_congr`, `InfinityCat.isColimitCocone_subcomplexOverCocone_congr`:
  the condition for a left Kan extension at an object depends on the simplicial subset only
  through its part over the object.
* `FactorizationHomology.Surface.IsDiskUnion.false_of_not_isBoundaryPoint`: a disjoint union
  of model disks with corners that has no boundary point is a disjoint union of copies of the
  plane.
* `FactorizationHomology.subcomplexOver_disk2Op_true_le_false`: the disks with corners over a
  surface without boundary point are disjoint unions of planes over it.
* `FactorizationHomology.restrict_comp_eq_fromPreimage_homOfLE`: a functor that is `A` on a
  simplicial subset is the restriction of `A` on a smaller one.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat

namespace InfinityCat

variable {P V : SSet.{u}} (q : V ⟶ NFin.{u}) (p : P ⟶ NFin.{u}) {D D' : P.Subcomplex}
  {m : (underlying p : SSet.{u}) _⦋0⦌}

/-- Two simplicial subsets with the same part over an object `m` give the same left Kan
extensions at `m`. -/
theorem isLeftKanExtendedAt_congr (h : subcomplexOver p D m = subcomplexOver p D' m)
    (F : P ⟶ V) : IsLeftKanExtendedAt q p D F m ↔ IsLeftKanExtendedAt q p D' F m := by
  unfold IsLeftKanExtendedAt subcomplexOverCocone
  rw [h]

variable {q p} in
/-- Two simplicial subsets with the same part over an object `m` give the same colimit
cocones there. -/
theorem isColimitCocone_subcomplexOverCocone_congr
    (h : subcomplexOver p D m = subcomplexOver p D' m)
    (F : (underlying p : SSet.{u}) ⟶ (underlying q : SSet.{u}))
    (x : (underlying q : SSet.{u}) _⦋0⦌) :
    IsColimitCocone (subcomplexOverCocone p D m ≫ F) x ↔
      IsColimitCocone (subcomplexOverCocone p D' m ≫ F) x := by
  unfold subcomplexOverCocone
  rw [h]

/-- A map that is `A` on the part of a simplicial subset `D'` is, on the part of a smaller
simplicial subset `D`, the restriction of `A`. -/
theorem restrict_comp_eq_fromPreimage_homOfLE {W : SSet.{u}} (f : W ⟶ P) (hle : D ≤ D')
    {A : (D' : SSet.{u}) ⟶ V} {G : W ⟶ V}
    (h : (D'.preimage f).ι ≫ G = D'.fromPreimage f ≫ A) :
    (D.preimage f).ι ≫ G = D.fromPreimage f ≫ Subcomplex.homOfLE hle ≫ A := by
  have h1 : (D.preimage f).ι =
      Subcomplex.homOfLE (show D.preimage f ≤ D'.preimage f from fun _ _ hx => hle _ hx) ≫
        (D'.preimage f).ι := rfl
  have h2 : D.fromPreimage f ≫ Subcomplex.homOfLE hle =
      Subcomplex.homOfLE (show D.preimage f ≤ D'.preimage f from fun _ _ hx => hle _ hx) ≫
        D'.fromPreimage f := rfl
  rw [h1, Category.assoc, h, ← Category.assoc, ← h2, Category.assoc]

end InfinityCat

namespace FactorizationHomology

variable {s : Bool}

/-- A disjoint union of model disks with corners that has no boundary point is a disjoint
union of copies of the plane: the origin of a half-plane or of a quadrant among the disks
would be a boundary point. -/
theorem Surface.IsDiskUnion.false_of_not_isBoundaryPoint {N : Surface.{u} s}
    (h : Surface.IsDiskUnion true N) (hN : ∀ x : N, ¬ N.corners.IsBoundaryPoint x) :
    Surface.IsDiskUnion false N := by
  obtain ⟨k, σ, φ, hσ, hφ, hdisj, hcover⟩ := h
  refine ⟨k, σ, φ, fun a => Finset.mem_singleton.2 ?_, hφ, hdisj, hcover⟩
  by_contra hne
  have h1 : (1 : Fin 2) ∈ σ a := by
    have h2 : σ a = ∅ ∨ σ a = {1} ∨ σ a = {0, 1} := by
      simpa [Surface.diskModels] using hσ a
    rcases h2 with h2 | h2 | h2
    · exact absurd h2 hne
    · rw [h2]
      exact Finset.mem_singleton_self 1
    · rw [h2]
      decide
  exact hN _ ((Surface.Hom.isBoundaryPoint_iff (φ a) _).2
    (ModelDisk.isBoundaryPoint_orthant_zero h1))

variable (M : Surface.{u} s)

/-- A property of surfaces that is inherited along morphisms passes to `M` from the surface
that a vertex of the fat slice over `M` projects to: this surface has a morphism to `M`. -/
theorem of_forget_app_eq_pt (P : Surface.{u} s → Prop)
    (hP : ∀ ⦃M N : Surface.{u} s⦄, (M ⟶ N) → P M → P N)
    (k : (altSliceOver (yonedaEquiv.symm (Mfld2Op.vertex M))) _⦋0⦌) {N : Surface.{u} s}
    (hN : ((altSliceOver.forget (yonedaEquiv.symm (Mfld2Op.vertex M))).app _ k).1 =
      Mfld2Op.pt N) (h : P N) : P M := by
  obtain ⟨e, he1, he0⟩ := altSliceOver.exists_edge_of_vertex (Mfld2Op.vertex M) k
  have h' : (∃ i, P ((OperadicNerve.family ((Mfld2Op.{u} s).1.δ 1 e.1)).2 i)) →
      ∃ i, P ((OperadicNerve.family ((Mfld2Op.{u} s).1.δ 0 e.1)).2 i) :=
    OperadicNerve.exists_family_of_edge P hP e.1 e.2
  have he1' : (Mfld2Op.{u} s).1.δ 1 e.1 = Mfld2Op.pt N := (congrArg Subtype.val he1).trans hN
  have he0' : (Mfld2Op.{u} s).1.δ 0 e.1 = Mfld2Op.pt M := congrArg Subtype.val he0
  rw [he1', he0'] at h'
  exact (h' ⟨(0 : Fin 1), h⟩).elim fun _ h => h

/-- A disk with corners over a surface `M` without boundary point is a disjoint union of
copies of the plane: the surface that a vertex of the fat slice over `M` projects to has a
morphism to `M`, so it has no boundary point. -/
theorem forget_app_mem_disk2Op_false (hM : ∀ x : M, ¬ M.corners.IsBoundaryPoint x)
    (k : (altSliceOver (yonedaEquiv.symm (Mfld2Op.vertex M))) _⦋0⦌)
    (hk : ((altSliceOver.forget (yonedaEquiv.symm (Mfld2Op.vertex M))).app _ k).1 ∈
      (Disk2Op.{u} s true).obj (op ⦋0⦌)) :
    ((altSliceOver.forget (yonedaEquiv.symm (Mfld2Op.vertex M))).app _ k).1 ∈
      (Disk2Op.{u} s false).obj (op ⦋0⦌) := by
  obtain ⟨N, hN⟩ := Mfld2Op.exists_eq_pt
    ((altSliceOver.forget (yonedaEquiv.symm (Mfld2Op.vertex M))).app _ k)
  have hM' : ∀ x : N, ¬ N.corners.IsBoundaryPoint x := fun x hx =>
    (of_forget_app_eq_pt M (fun S : Surface.{u} s => ∃ x : S, S.corners.IsBoundaryPoint x)
      (fun _ _ g => Surface.exists_isBoundaryPoint_of_hom g) k hN ⟨x, hx⟩).elim hM
  rw [hN] at hk ⊢
  have hk' : Surface.IsDiskUnion true N := (vertex_mem_fullSubcomplex_iff _).1 hk (0 : Fin 1)
  exact (vertex_mem_fullSubcomplex_iff _).2 fun _ => hk'.false_of_not_isBoundaryPoint hM'

/-- The disks with corners over a surface without boundary point are disjoint unions of
planes over it: a simplex of the fat slice over the surface whose vertices project to
disjoint unions of model disks with corners has vertices that project to disjoint unions of
copies of the plane. -/
theorem subcomplexOver_disk2Op_true_le_false (hM : ∀ x : M, ¬ M.corners.IsBoundaryPoint x) :
    subcomplexOver (Mfld2Op.{u} s).2 (Disk2Op.{u} s true) (Mfld2Op.vertex M) ≤
      subcomplexOver (Mfld2Op.{u} s).2 (Disk2Op.{u} s false) (Mfld2Op.vertex M) := by
  intro Δ x hx
  change (altSliceOver.forget _ ≫ (underlying (Mfld2Op.{u} s).2).ι).app Δ x ∈
    (Disk2Op.{u} s true).obj Δ at hx
  change (altSliceOver.forget _ ≫ (underlying (Mfld2Op.{u} s).2).ι).app Δ x ∈
    (Disk2Op.{u} s false).obj Δ
  intro v
  have hv := (vertex_mem_fullSubcomplex_iff _).2 (hx v)
  rw [← NatTrans.naturality_apply] at hv ⊢
  exact (vertex_mem_fullSubcomplex_iff _).1
    (forget_app_mem_disk2Op_false M hM ((altSliceOver _).map v.op x) hv)

end FactorizationHomology
