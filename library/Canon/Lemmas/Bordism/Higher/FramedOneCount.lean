import Canon.Bordism.Higher.BordFr
import Canon.Lemmas.Bordism.Higher.FramedPointCount

/-!
# The signed count in a category of framed one-bordisms

A framed bordism is the only entry of a tuple of length one, so the signed count of framed
one-bordisms is a map from their space to the integers.  It factors through every replacement of
that space, and so objects joined by an arrow in a framed bordism category have equal counts.

## Main results

* `HigherBord.StableStrSimplex.toTuple`: a bordism as a tuple of length one.
* `HigherBord.PBordFr.signedCount_eq_of_arrow`: objects whose images in a framed bordism category
  of dimension one are joined by an arrow have equal signed counts.
* `HigherBord.PBordFr.signedCount_eq_of_isEquivalentObj`: so have objects with equivalent images.
-/

open CategoryTheory Opposite Simplicial HigherCat NUpleSimplicialSpace Bundle

noncomputable section

namespace HigherBord

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  {n d l : ℕ} {k : Fin d → ℕ}

/-- A structured bordism as a tuple of length one. -/
def StableStrSimplex.toTuple (p : StableStrSimplex F E n d k l) :
    StableStrTuple F E n d 1 k l :=
  ⟨(p.1.1, fun _ => p.1.2), by
    obtain ⟨r, σ, hI, hG⟩ := p.2
    exact ⟨⟨r, fun _ => ⟨σ, hI, hG⟩⟩, Subsingleton.pairwise⟩⟩

/-- The only entry of a tuple of length one. -/
def StableStrTuple.entry (p : StableStrTuple F E n d 1 k l) : StableStrSimplex F E n d k l :=
  ⟨(p.1.1, p.1.2 0), by
    obtain ⟨⟨r, h⟩, -⟩ := p.2
    exact ⟨r, h 0⟩⟩

/-- A tuple of length one is given by its entry. -/
theorem StableStrTuple.toTuple_entry (p : StableStrTuple F E n d 1 k l) :
    p.entry.toTuple = p :=
  Subtype.ext (Prod.ext rfl (funext fun β => congrArg p.1.2 (Subsingleton.elim 0 β)))

namespace PBordFr

open PBordFrGamma

/-- The count of a vertex of a level of the space of framed one-bordisms. -/
def vertexCount (K : (Fin 1 → SimplexCategory)ᵒᵖ) (x : ((PBordFr 1 1).obj K).obj (op ⦋0⦌)) : ℤ :=
  signedCount (k := fun i => (K.unop i).len) (StableStrSimplex.toTuple x)

/-- The two ends of an edge have the same count. -/
theorem vertexCount_eq_of_edge (K : (Fin 1 → SimplexCategory)ᵒᵖ)
    {x y : ((PBordFr 1 1).obj K).obj (op ⦋0⦌)} (e : SSet.Edge x y) :
    vertexCount K x = vertexCount K y := by
  obtain ⟨p, hsrc, htgt⟩ := e
  subst hsrc htgt
  exact signedCount_spatial_eq (k := fun i => (K.unop i).len) (l := 1)
    (StableStrSimplex.toTuple p) _ _

/-- The count as a map to the integers from the space of framed one-bordisms. -/
def vertexCountTrans :
    PBordFr 1 1 ⟶ (Functor.const _).obj ℤ ⋙ discrete where
  app K := discreteHomEquiv.symm (SSet.π₀.lift (vertexCount K)
    fun _ _ e => vertexCount_eq_of_edge K e)
  naturality K K' g := by
    apply discreteHomEquiv.injective
    funext c
    induction c with | _ x
    have h : ((Functor.const (Fin 1 → SimplexCategory)ᵒᵖ).obj ℤ ⋙ discrete).map g = 𝟙 _ :=
      discrete.map_id ℤ
    rw [h, Category.comp_id, discreteHomEquiv_comp, Function.comp_apply, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    exact signedCount_reindex (k := fun i => (K.unop i).len)
      (fun i => (g.unop i).toOrderHom) (StableStrSimplex.toTuple x)

/-- If there is an arrow between the images of two objects in a framed bordism category of
dimension one, their counts are equal. -/
theorem signedCount_eq_of_arrow (B : BordFr 1) (x y : NUpleSimplicialSpace.Obj (PBordFr 1 1))
    (u : (B.obj.homSpace (objMap B.incl x) (objMap B.incl y)).Obj) :
    signedCount (k := fun _ => 0) (StableStrSimplex.toTuple x) =
      signedCount (k := fun _ => 0) (StableStrSimplex.toTuple y) := by
  obtain ⟨C, f, P, j, i, rfl, hj, hi⟩ := B
  obtain ⟨c, hc⟩ := exists_factor_of_bijective_mapπ₀ j (fun K => (hj K).bijective_mapπ₀)
    vertexCountTrans
  let c' : P ⟶ NUpleSimplicialSpace.const 1 (discrete.obj ℤ) :=
    { app := c.app
      naturality := fun K K' g => c.naturality g }
  obtain ⟨a, -⟩ := (IsWeakEquivalence.bijective_mapπ₀
    (hi.2.2.2 (objMap j x) (objMap j y))).2 (SSet.π₀.mk u)
  obtain ⟨v, -⟩ := SSet.π₀.mk_surjective a
  have h' := eq_of_homSpace_const_discrete
    ((homSpaceMap c' _ _).app (op (zeroIndex 0)) |>.app (op ⦋0⦌) v)
  have hval : ∀ z : NUpleSimplicialSpace.Obj (PBordFr 1 1),
      objMap c' (objMap j z) =
        signedCount (k := fun _ => 0) (StableStrSimplex.toTuple z) := fun z =>
    (congrArg (fun t => discreteHomEquiv (t.app (op (zeroIndex 1))) (SSet.π₀.mk z)) hc).trans (by
      show discreteHomEquiv (vertexCountTrans.app _) _ = _
      simp only [vertexCountTrans, Equiv.apply_symm_apply]
      rfl)
  rw [hval, hval] at h'
  exact h'

/-- Objects with equivalent images in a framed bordism category of dimension one have equal
counts. -/
theorem signedCount_eq_of_isEquivalentObj (B : BordFr 1)
    (x y : NUpleSimplicialSpace.Obj (PBordFr 1 1))
    (h : IsEquivalentObj B.obj (objMap B.incl x) (objMap B.incl y)) :
    signedCount (k := fun _ => 0) (StableStrSimplex.toTuple x) =
      signedCount (k := fun _ => 0) (StableStrSimplex.toTuple y) := by
  obtain ⟨u, -, -⟩ := h
  obtain ⟨u, rfl⟩ := Quot.exists_rep u
  exact signedCount_eq_of_arrow B x y u

end PBordFr

end HigherBord
