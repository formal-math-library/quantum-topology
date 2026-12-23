import Canon.Lemmas.DerivedGeometry.AffineMorphism.With
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.InitialFibre
import Canon.Lemmas.InfinityCat.CoCartesianBaseEquivalence

/-!
# Base change of affine maps along any map

A left fibration that is affine with base changes in a set `S` of maps of algebras keeps this
property under base change along every map of left fibrations, also one that is not a fibration
itself: the affine of a point is equivalent to the affine of its image.

## Main results

* `DerivedGeometry.IsAffineMorphismWith.baseChange`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace DerivedGeometry

open InfinityCat

variable {B W X Y Z : SSet.{u}} {S : Set (B _⦋1⦌)}

/-- **Base change along any map of left fibrations** keeps left fibrations that are affine with
base changes in `S`. -/
theorem IsAffineMorphismWith.baseChange [Quasicategory B] {q : Y ⟶ B} {p : Z ⟶ B}
    (hcomp : ∀ t : B _⦋2⦌, B.δ 2 t ∈ S → B.δ 0 t ∈ S → B.δ 1 t ∈ S)
    (hinv : ∀ {a b : B _⦋0⦌} (e : Edge a b), IsInvertibleEdge e → e.edge ∈ S)
    (hq : leftFibrations q) (hp : leftFibrations p) {l' : W ⟶ X} {f' : W ⟶ Z} {f : X ⟶ Y}
    {l : Z ⟶ Y} (hlp : l ≫ q = p) (hl : leftFibrations f) (hf : IsAffineMorphismWith q S f)
    (h : IsPullback l' f' f l) : IsAffineMorphismWith p S f' := by
  have := hq.innerFibration
  have : Quasicategory Y := quasicategory_of_innerFibration q
  have := hp.innerFibration
  have : Quasicategory Z := quasicategory_of_innerFibration p
  have := hl.innerFibration
  have : Quasicategory X := quasicategory_of_innerFibration f
  have hf' : leftFibrations f' := MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) h hl
  have := hf'.innerFibration
  have : Quasicategory W := quasicategory_of_innerFibration f'
  refine isAffineMorphismWith_of_forall hcomp hinv hp ?_ ?_
  any_goals first
    | exact MorphismProperty.comp_mem leftHornInclusions.{u}.rlp _ _ hf' hp
    | exact hf'
  intro z
  let τ := altSlice.forget (SSet.const z : Δ[0] ⟶ Z)
  let τ' := altSlice.forget (SSet.const (l.app _ z) : Δ[0] ⟶ Y)
  have hτ : leftFibrations τ := altSlice.leftFibrations_forget _
  have hτ' : leftFibrations τ' := altSlice.leftFibrations_forget _
  have hs := HomInitial.isStronglyInitial_identity z
  have hs' := HomInitial.isStronglyInitial_identity (l.app _ z)
  have hz : (τ ≫ l).app _ (sliceIdentity z) = l.app _ z :=
    congrArg (l.app _) (SSet.yonedaEquiv_const z)
  obtain ⟨g, hg, hgs⟩ := leftFibrations.exists_map_of_isStronglyInitial hτ' (τ ≫ l) hs
    (sliceIdentity (l.app _ z)) ((SSet.yonedaEquiv_const _).trans hz.symm)
  have hge : IsEquivalence g := leftFibrations.isEquivalence_of_isStronglyInitial
    (MorphismProperty.comp_mem leftHornInclusions.{u}.rlp _ _ hτ hp)
    (MorphismProperty.comp_mem leftHornInclusions.{u}.rlp _ _ hτ' hq) g
    (by rw [reassoc_of% hg, hlp]) hs (hgs.symm ▸ hs')
  obtain ⟨v', e', hv', he'⟩ := hf.exists_edge_pullback hcomp hinv hq hτ' hs'
  -- the pullback to the slice under `z` is that of the pullback to the slice under its image
  let k : pullback τ f' ⟶ pullback τ' f := pullback.lift (pullback.fst τ f' ≫ g)
    (pullback.snd τ f' ≫ l') (by
      rw [Category.assoc, hg, Category.assoc, h.w, pullback.condition_assoc])
  have sq : IsPullback k (pullback.fst τ f') (pullback.fst τ' f) g :=
    IsPullback.of_right (by
      rw [pullback.lift_snd, hg]
      exact (IsPullback.of_hasPullback τ f').flip.paste_horiz h) (pullback.lift_fst _ _ _)
      (IsPullback.of_hasPullback τ' f).flip
  obtain ⟨-, -, g', -, hg'⟩ := id hge
  have hfst : leftFibrations (pullback.fst τ' f) :=
    MorphismProperty.pullback_fst (P := leftHornInclusions.{u}.rlp) τ' f hl
  obtain ⟨hk, j, -, hj⟩ := (leftFibrations.isCoCartesianFibration hfst)
    |>.exists_isEquivalence_lift_of_isPullback sq hge hg'.symm
  have hv := hj.isStronglyInitial_app hv'
  obtain ⟨e⟩ := hs.nonempty_edge ((pullback.fst τ f').app _ (j.app _ v'))
  refine ⟨_, τ, sliceIdentity z, j.app _ v', e, hτ, hs, SSet.yonedaEquiv_const _, hv, ?_⟩
  -- the edge to this vertex lies over the composite of the given one with an invertible edge
  have hkv := hk.isStronglyInitial_app hv
  obtain ⟨t⟩ := hv'.nonempty_edge (k.app _ (j.app _ v'))
  have hkf : (pullback.fst τ' f).app _ (k.app _ (j.app _ v')) =
      g.app _ ((pullback.fst τ f').app _ (j.app _ v')) :=
    congrArg (fun φ => φ.app _ (j.app _ v')) sq.w
  let e₂ := (t.map (pullback.fst τ' f)).ofEq rfl hkf
  obtain ⟨s⟩ := hs'.nonempty_compStruct e' e₂ ((e.map g).ofEq hgs rfl)
  let s' := (s.map τ').map q
  have h' := hcomp s'.simplex (by rw [s'.d₂]; exact he') (by
    rw [s'.d₀]
    exact hinv _ ((((InfinityCat.isInvertibleEdge_iff_edge e₂).2
      ((InfinityCat.isInvertibleEdge_iff_edge (t.map (pullback.fst τ' f))).1
        ((hv'.isInvertibleEdge hkv t).map (pullback.fst τ' f)))).map τ').map q))
  rw [s'.d₁] at h'
  refine (congrArg (· ∈ S) ?_).mp h'
  subst hlp
  exact congrArg (fun φ => q.app _ (φ.app _ e.edge)) hg

end DerivedGeometry
