import Canon.Lemmas.Bordism.Higher.FaceRetraction
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# Families over the boundary of an extended simplex

The retractions of a simplex onto its proper faces are its idempotent endomorphisms other than the
identity.  A map of simplicial sets lifts against the boundary of the simplex if simplices of the
same dimension over all retractions, compatible with each other, come from one simplex.  Compatible
functions on an extended simplex, one for every retraction, agree with one function at the points
that the retractions fix.

## Main definitions

* `HigherBord.FaceRetraction l`: the retractions of the `l`-simplex onto its proper faces.

## Main results

* `HigherBord.FaceRetraction.rlp_monomorphisms_of_extension`: lifts against boundaries.
* `HigherBord.FaceRetraction.exists_glue`: functions on the boundary.
-/

open CategoryTheory Simplicial Opposite SSet

universe u

namespace HigherBord

/-- The retractions of the `l`-simplex onto its proper faces. -/
abbrev FaceRetraction (l : ℕ) : Type :=
  {α : ⦋l⦌ ⟶ ⦋l⦌ // α ≫ α = α ∧ ¬Function.Surjective α.toOrderHom}

namespace FaceRetraction

variable {l : ℕ}

/-- The retraction onto a face that is given by its vertices. -/
theorem exists_of_ne_univ {T : Finset (Fin (l + 1))} (hT : T.Nonempty) (hT' : T ≠ Finset.univ) :
    ∃ α : FaceRetraction l, (∀ i, α.1.toOrderHom i ∈ T) ∧ ∀ i ∈ T, α.1.toOrderHom i = i := by
  obtain ⟨ρ, hρ, hρ'⟩ := ExtSimplex.exists_retraction hT
  refine ⟨⟨SimplexCategory.mkHom ρ, SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i =>
    hρ' _ (hρ i))), fun h => hT' (Finset.eq_univ_of_forall fun i => ?_)⟩, hρ, hρ'⟩
  obtain ⟨k, rfl⟩ := h i
  exact hρ k

variable {X Y : SSet.{u}} {p : X ⟶ Y}

/-- **Lifts against boundaries.**  A map lifts against the boundary of every simplex, and so against
all monomorphisms, if for every simplex `y` of its target a compatible family of simplices over the
images of `y` under the retractions onto proper faces comes from a simplex over `y`. -/
theorem rlp_monomorphisms_of_extension (h : ∀ (l : ℕ) (y : Y _⦋l⦌) (x : FaceRetraction l → X _⦋l⦌),
    (∀ α, p.app _ (x α) = Y.map α.1.op y) →
      (∀ α γ : FaceRetraction l, γ.1 ≫ α.1 = γ.1 → X.map γ.1.op (x α) = x γ) →
        ∃ z : X _⦋l⦌, p.app _ z = y ∧ ∀ α, X.map α.1.op z = x α) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp p := by
  suffices H : ∀ l : ℕ, HasLiftingProperty (∂Δ[l] : Δ[l].Subcomplex).ι p by
    rw [rlp_monomorphisms]
    rintro _ _ _ ⟨l⟩
    exact H l
  refine fun l => ⟨fun {f g} sq => ?_⟩
  let v (α : FaceRetraction l) : (∂Δ[l] : SSet.{u}).obj (op ⦋l⦌) :=
    ⟨stdSimplex.objEquiv.symm α.1, α.2.2⟩
  have hv {k : SimplexCategoryᵒᵖ} {β : k.unop ⟶ ⦋l⦌} {α : FaceRetraction l}
      {s : (∂Δ[l] : SSet.{u}).obj k} (e : β ≫ α.1 = stdSimplex.objEquiv s.1) :
      X.map β.op (f.app _ (v α)) = f.app k s := by
    have e' : (∂Δ[l] : SSet.{u}).map β.op (v α) = s :=
      Subtype.ext (congrArg (fun δ : k.unop ⟶ ⦋l⦌ => stdSimplex.objEquiv.symm δ) e)
    exact (ConcreteCategory.congr_hom (f.naturality β.op) (v α)).symm.trans (congrArg (f.app _) e')
  obtain ⟨y, rfl⟩ := yonedaEquiv.symm.surjective g
  obtain ⟨z, hz, hzα⟩ := h l y (fun α => f.app _ (v α))
    (fun α => ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op ⦋l⦌)) (v α))
    fun α γ e => hv e
  refine ⟨⟨⟨yonedaEquiv.symm z, ?_, ?_⟩⟩⟩
  · ext k s
    let β : k.unop ⟶ ⦋l⦌ := stdSimplex.objEquiv s.1
    obtain ⟨α, -, hα⟩ := exists_of_ne_univ (T := Finset.univ.image β.toOrderHom)
      (Finset.univ_nonempty.image _) fun h => s.2 fun i => by
        obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (h.ge (Finset.mem_univ i))
        exact ⟨j, hj⟩
    have e : β ≫ α.1 = β := SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun i => hα _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
    calc X.map β.op z = X.map (β ≫ α.1).op z := by rw [e]
      _ = X.map β.op (X.map α.1.op z) := by simp
      _ = f.app k s := (congrArg _ (hzα α)).trans (hv e)
  · rw [yonedaEquiv_symm_comp, hz]

/-- **Functions on the boundary.**  A compatible family of functions, one for every retraction, is
given by one function at the points that the retractions fix. -/
theorem exists_glue {V : Type*} [Nonempty V] {u : FaceRetraction l → ExtSimplex l → V}
    (hu : ∀ α γ : FaceRetraction l, γ.1 ≫ α.1 = γ.1 → ∀ y,
      u α (ExtSimplex.map γ.1.toOrderHom y) = u γ y) :
    ∃ U : ExtSimplex l → V, ∀ α y, ExtSimplex.map α.1.toOrderHom y = y → U y = u α y := by
  classical
  have h (y : ExtSimplex l) (hy : ∃ β : FaceRetraction l, ExtSimplex.map β.1.toOrderHom y = y) :
      ∃ v, ∀ α : FaceRetraction l, ExtSimplex.map α.1.toOrderHom y = y → v = u α y := by
    have him {α : FaceRetraction l} (hα : ExtSimplex.map α.1.toOrderHom y = y) {i : Fin (l + 1)}
        (hi : y.1 i ≠ 0) : ∃ k, α.1.toOrderHom k = i := by
      by_contra! hk
      exact hi (hα ▸ ExtSimplex.map_apply_eq_zero hk y)
    obtain ⟨β, hβ⟩ := hy
    obtain ⟨γ, hγ, hγ'⟩ := exists_of_ne_univ (T := {i | y.1 i ≠ 0})
      (Finset.filter_nonempty_iff.2 <| by
        by_contra! h0
        exact zero_ne_one ((Finset.sum_eq_zero h0).symm.trans y.2))
      fun e => β.2.2 fun i => him hβ (Finset.mem_filter.1 (e.ge (Finset.mem_univ i))).2
    refine ⟨u γ y, fun α hα => (hu α γ (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun i => ?_))) y).symm.trans (congrArg (u α) (ExtSimplex.map_retraction hγ hγ'
        fun i hi => by simpa using hi))⟩
    obtain ⟨k, hk⟩ := him hα (Finset.mem_filter.1 (hγ i)).2
    exact (congrArg α.1.toOrderHom hk.symm).trans
      ((DFunLike.congr_fun (congrArg SimplexCategory.Hom.toOrderHom α.2.1) k).trans hk)
  choose! U hU using h
  exact ⟨U, fun α y hα => hU y ⟨α, hα⟩ α hα⟩

end FaceRetraction

end HigherBord
