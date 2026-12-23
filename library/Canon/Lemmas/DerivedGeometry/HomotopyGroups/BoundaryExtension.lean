import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ClassesProduct
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

/-!
# Extension of homotopic maps from the boundary of a simplex

In a Kan complex, of two homotopic maps from the boundary of a simplex one extends to the simplex
as soon as the other does.

* `DerivedGeometry.extendsToSimplex_iff_of_classOf_eq`: the invariance of extendability.
* `DerivedGeometry.boundary_hom_ext`: maps from the boundary agree if they do on all faces.
-/

universe u

open SSet.modelCategoryQuillen CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial SimplicialCategory
  Opposite SSet

namespace DerivedGeometry

variable {X : SSet.{u}} {m : ℕ}

/-- A map from the boundary of a simplex extends to the simplex. -/
def ExtendsToSimplex (f : ((∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ X) : Prop :=
  ∃ F : Δ[m] ⟶ X, (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι ≫ F = f

/-- If one end of a homotopy of maps from the boundary extends to the simplex, so does the
other. -/
theorem extendsToSimplex_of_homotopy [KanComplex X]
    (h : ((∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex) : SSet.{u}) ⊗ Δ[1] ⟶ X) (i j : Fin 2)
    (hi : ExtendsToSimplex (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ h)) :
    ExtendsToSimplex (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ h) := by
  classical
  obtain ⟨F, hF⟩ := hi
  let A : (Δ[m] : SSet.{u}).Subcomplex := ∂Δ[m]
  let U := Subcomplex.unionProd (Λ[1, i] : (Δ[1] : SSet.{u}).Subcomplex) A
  have hmem : ∀ {d} (x : (Δ[1] ⊗ Δ[m] : SSet.{u}).obj d), x ∈ U.obj d →
      x.2 ∉ A.obj d → ∀ l, stdSimplex.asOrderHom x.1 l = i := by
    intro d x hx hA l
    rcases (Subcomplex.mem_unionProd_iff _ _ x).1 hx with h' | h'
    · exact absurd h' hA
    · by_contra hl
      refine (mem_horn_iff _ _).1 h' (Set.eq_univ_of_forall fun y => ?_)
      by_cases hy : y = i
      · exact Or.inr hy
      · exact Or.inl ⟨l, by omega⟩
  let G : (U : SSet.{u}) ⟶ X :=
    { app := fun d => ↾fun x => if hx : x.1.2 ∈ A.obj d then h.app d (⟨x.1.2, hx⟩, x.1.1)
        else F.app d x.1.2
      naturality := fun d d' θ => by
        ext x
        change (if hx : (Δ[m] : SSet.{u}).map θ x.1.2 ∈ A.obj d' then
            h.app d' (⟨(Δ[m] : SSet.{u}).map θ x.1.2, hx⟩, (Δ[1] : SSet.{u}).map θ x.1.1)
            else F.app d' ((Δ[m] : SSet.{u}).map θ x.1.2)) =
          X.map θ (if hx : x.1.2 ∈ A.obj d then h.app d (⟨x.1.2, hx⟩, x.1.1)
            else F.app d x.1.2)
        by_cases hx : x.1.2 ∈ A.obj d
        · have hx' : (Δ[m] : SSet.{u}).map θ x.1.2 ∈ A.obj d' := A.map θ hx
          rw [dif_pos hx, dif_pos hx']
          exact NatTrans.naturality_apply h θ
            ((⟨x.1.2, hx⟩, x.1.1) : (A : SSet.{u}).obj d × (Δ[1] : SSet.{u}).obj d)
        · rw [dif_neg hx]
          refine Eq.trans ?_ (NatTrans.naturality_apply F θ x.1.2)
          split_ifs with hx'
          · refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hF.symm d')
              (⟨(Δ[m] : SSet.{u}).map θ x.1.2, hx'⟩ : (A : SSet.{u}).obj d'))
            exact congrArg (fun t => h.app d' (⟨(Δ[m] : SSet.{u}).map θ x.1.2, hx'⟩, t))
              (stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
                (funext fun l => hmem x.1 x.2 hx (θ.unop.toOrderHom l)))))
          · rfl }
  have hU : anodyneExtensions U.ι :=
    anodyneExtensions_unionProd_ι' (Λ[1, i] : (Δ[1] : SSet.{u}).Subcomplex) A
      (anodyneExtensions.horn_ι i)
  have sq : CommSq G U.ι (terminal.from X) (terminal.from _) :=
    ⟨terminal.hom_ext _ _⟩
  have : HasLiftingProperty U.ι (terminal.from X) :=
    hU _ (HomotopicalAlgebra.mem_fibrations (terminal.from X))
  refine ⟨lift (SSet.const (stdSimplex.obj₀Equiv.symm j)) (𝟙 _) ≫ sq.lift, ?_⟩
  ext d s
  have hs : ((stdSimplex.obj₀Equiv.symm j : (Δ[1] : SSet.{u}) _⦋0⦌)) =
    stdSimplex.obj₀Equiv.symm j := rfl
  let t : (Δ[1] : SSet.{u}).obj d :=
    (SSet.const (stdSimplex.obj₀Equiv.symm j) : (Δ[m] : SSet.{u}) ⟶ Δ[1]).app d s.1
  have hx : ((t, s.1) : (Δ[1] ⊗ Δ[m] : SSet.{u}).obj d) ∈ U.obj d :=
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl s.2)
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left d)
    (⟨(t, s.1), hx⟩ : (U : SSet.{u}).obj d)).trans ?_
  exact dif_pos s.2

/-- In a Kan complex extendability to the simplex depends only on the class. -/
theorem extendsToSimplex_iff_of_classOf_eq [KanComplex X]
    {f g : ((∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ X}
    (h : classOf _ f = classOf _ g) : ExtendsToSimplex f ↔ ExtendsToSimplex g := by
  let B := ((∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex) : SSet.{u})
  suffices ∀ v w : (sHom B X) _⦋0⦌, Relation.EqvGen π₀Rel v w →
      (ExtendsToSimplex ((homEquiv' B X).symm v) ↔
        ExtendsToSimplex ((homEquiv' B X).symm w)) by
    simpa [B] using this _ _ ((π₀.mk_eq_mk_iff _ _).1 h)
  intro v w hvw
  induction hvw with
  | rel v w hvw =>
    obtain ⟨E⟩ := hvw
    obtain ⟨H, hH⟩ := exists_mapEdge E.edge
    have h₀ : lift (𝟙 B) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ H =
        (homEquiv' B X).symm v :=
      (homEquiv' B X).eq_symm_apply.2
        ((δ_one_mapEdge H).symm.trans ((congrArg _ hH).trans E.src_eq))
    have h₁ : lift (𝟙 B) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ H =
        (homEquiv' B X).symm w :=
      (homEquiv' B X).eq_symm_apply.2
        ((δ_zero_mapEdge H).symm.trans ((congrArg _ hH).trans E.tgt_eq))
    rw [← h₀, ← h₁]
    exact ⟨extendsToSimplex_of_homotopy H 0 1, extendsToSimplex_of_homotopy H 1 0⟩
  | refl v => exact Iff.rfl
  | symm v w _ ih => exact ih.symm
  | trans v w z _ _ ih ih' => exact ih.trans ih'

/-- A simplex of the boundary comes from a face. -/
theorem exists_δ_of_mem_boundary {n : ℕ} {d : SimplexCategoryᵒᵖ}
    (s : ((∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex) : SSet.{u}).obj d) :
    ∃ (j : Fin (n + 2)) (q : d.unop ⟶ ⦋n⦌),
      stdSimplex.objEquiv s.1 = q ≫ SimplexCategory.δ j :=
  SimplexCategory.eq_comp_δ_of_not_surjective (stdSimplex.objEquiv s.1) s.2

/-- The face `j`, as a simplex of the boundary. -/
def boundaryFace (n : ℕ) (j : Fin (n + 2)) :
    ((∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex) : SSet.{u}) _⦋n⦌ :=
  ⟨stdSimplex.objEquiv.symm (SimplexCategory.δ j), fun h => by
    obtain ⟨l, hl⟩ := h j
    exact Fin.succAbove_ne j l hl⟩

/-- The faces generate the boundary. -/
theorem exists_map_boundaryFace {n : ℕ} {d : SimplexCategoryᵒᵖ}
    (s : ((∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex) : SSet.{u}).obj d) :
    ∃ (j : Fin (n + 2)) (q : op ⦋n⦌ ⟶ d),
      ((∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex) : SSet.{u}).map q (boundaryFace n j) = s := by
  obtain ⟨j, q, hq⟩ := exists_δ_of_mem_boundary s
  exact ⟨j, q.op, Subtype.ext (stdSimplex.objEquiv.injective hq.symm)⟩

/-- Maps out of the boundary agree when they agree on the faces. -/
theorem boundary_hom_ext {n : ℕ}
    {f g : ((∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ X}
    (h : ∀ j, f.app _ (boundaryFace n j) = g.app _ (boundaryFace n j)) : f = g := by
  ext d s
  obtain ⟨j, q, rfl⟩ := exists_map_boundaryFace s
  exact (NatTrans.naturality_apply f q _).trans
    ((congrArg (X.map q) (h j)).trans (NatTrans.naturality_apply g q _).symm)

end DerivedGeometry
