import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.LevelPushouts
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.LevelTruncation

/-!
# The levels of a smooth point are flat over it

The levels of a smooth point are smooth points, being iterated fibre products of smooth affines.
So each member is reached from the point by a smooth edge, a base change of a smooth affine, and
the algebra of components of a level is flat over that of the point along each map from one point.

## Main results

* `DerivedGeometry.Prestack.isSmoothPoint_levels`: the levels are smooth points.
* `DerivedGeometry.Prestack.isSmooth_memberEdge`: the edges to members are smooth.
* `DerivedGeometry.SupportConditions.flat_componentAlgebras_map`: flatness.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat (IsStronglyInitial altSlice IsInvertibleEdge)
open DerivedGeometry.tuplePower (SmallIndex singleton onePoint)

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {Y : Prestack k} {y₀ : Y.points _⦋0⦌}

/-- **The levels of a smooth point are smooth points.** -/
theorem isSmoothPoint_levels (hy : IsSmoothPoint Y y₀) (S : FintypeCat.{0}) [Nonempty S]
    (c : ((Y.pointPowers y₀).obj (op S)) _⦋0⦌) (hc : IsStronglyInitial c) :
    IsSmoothPoint Y (((tuplePower.image _).app (op S)).app _ c) := by
  classical
  have := Y.quasicategory_points
  let f := altSlice.forget (const y₀ : Δ[0] ⟶ Y.points)
  have hf : leftFibrations f := InfinityCat.altSlice.leftFibrations_forget _
  have hid := InfinityCat.HomInitial.isStronglyInitial_identity (X := Y.points) y₀
  induction hn : Nat.card S using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    obtain ⟨s⟩ := ‹Nonempty S›
    obtain hS | hS := isEmpty_or_nonempty (tuplePower.others s)
    · have : Subsingleton S := ⟨fun a b => by
        have h : ∀ a : S, a = s := fun a => by
          by_contra ha
          exact hS.elim ⟨a, ha⟩
        rw [h a, h b]⟩
      have := tuplePower.isIso_member (f := f) s
      have hm : IsStronglyInitial ((tuplePower.member f s).app _ c) :=
        (InfinityCat.isStronglyInitial_app_iff_of_isIso (tuplePower.member f s) c).2 hc
      obtain ⟨e⟩ := hid.nonempty_edge ((tuplePower.member f s).app _ c)
      have hy₁ : IsSmoothPoint Y (f.app (op ⦋0⦌) (identityPoint y₀)) :=
        (congrArg (IsSmoothPoint Y) (SSet.yonedaEquiv_const y₀)).mpr hy
      have h : IsSmoothPoint Y (f.app (op ⦋0⦌) ((tuplePower.member f s).app _ c)) :=
        hy₁.of_isInvertibleEdge (e.map f) ((hid.isInvertibleEdge hm e).map f)
      rw [← tuplePower.member_comp f s]
      exact h
    · obtain ⟨d, hd⟩ := Y.exists_isStronglyInitial_tuple hy
        ⟨tuplePower.others s, inferInstance⟩
      have hcard : Nat.card (tuplePower.others s) < n :=
        hn ▸ Finite.card_subtype_lt (p := fun a => a ≠ s) (x := s) (by simp)
      have hy₁ : IsSmoothPoint Y (f.app (op ⦋0⦌) (identityPoint y₀)) :=
        (congrArg (IsSmoothPoint Y) (SSet.yonedaEquiv_const y₀)).mpr hy
      let π := (tuplePower.image f).app (op (tuplePower.others s))
      obtain ⟨v, hv, hvs⟩ := exists_smooth_fibreProduct (p := π) (p₂ := f)
        (tuplePower.leftFibrations_image hf _) hd (ih _ hcard (tuplePower.others s) d hd rfl) hf
        hid hy₁
      let i := (tuplePower.isPullback_member f s).flip.isoPullback
      have hw : IsStronglyInitial (i.hom.app _ c) :=
        (InfinityCat.isStronglyInitial_app_iff_of_isIso i.hom c).2 hc
      obtain ⟨e⟩ := hv.nonempty_edge (i.hom.app _ c)
      have h : IsSmoothPoint Y
          ((Limits.pullback.fst π f ≫ π).app (op ⦋0⦌) (i.hom.app _ c)) :=
        hvs.of_isInvertibleEdge (e.map (Limits.pullback.fst π f ≫ π))
          ((hv.isInvertibleEdge hw e).map _)
      have e' : i.hom ≫ Limits.pullback.fst π f ≫ π = (tuplePower.image f).app (op S) := by
        rw [← Category.assoc, IsPullback.isoPullback_hom_fst]
        exact (tuplePower.image f).naturality (tuplePower.othersHom s).op |>.trans
          (Category.comp_id _)
      rw [← e']
      exact h

/-- An invertible edge over the points has a smooth map of algebras. -/
theorem isSmooth_map_of_isInvertibleEdge {P : SSet.{u + 1}} (F : P ⟶ Y.points) {x y : P _⦋0⦌}
    {e : Edge x y} (he : IsInvertibleEdge e) :
    animatedAlgebras.IsSmooth (Y.proj.app _ (e.map F).edge) :=
  animatedAlgebras.isSmooth_of_isInvertibleEdge ((e.map F).map Y.proj) ((he.map F).map Y.proj)

/-- **The edges from a smooth point to the members of its levels are smooth.** -/
theorem isSmooth_memberEdge (hy : IsSmoothPoint Y y₀) (S : FintypeCat.{0}) (s : S)
    (c : ((Y.pointPowers y₀).obj (op S)) _⦋0⦌) (hc : IsStronglyInitial c)
    (ω : Edge (identityPoint y₀) ((tuplePower.member _ s).app _ c)) :
    animatedAlgebras.IsSmooth
      (Y.proj.app _ (ω.map (altSlice.forget (const y₀ : Δ[0] ⟶ Y.points))).edge) := by
  classical
  have := Y.quasicategory_points
  let f := altSlice.forget (const y₀ : Δ[0] ⟶ Y.points)
  have hf : leftFibrations f := InfinityCat.altSlice.leftFibrations_forget _
  have hid := InfinityCat.HomInitial.isStronglyInitial_identity (X := Y.points) y₀
  obtain hS | hS := isEmpty_or_nonempty (tuplePower.others s)
  · have : Subsingleton S := ⟨fun a b => by
      have h : ∀ a : S, a = s := fun a => by
        by_contra ha
        exact hS.elim ⟨a, ha⟩
      rw [h a, h b]⟩
    have := tuplePower.isIso_member (f := f) s
    have hm : IsStronglyInitial ((tuplePower.member f s).app _ c) :=
      (InfinityCat.isStronglyInitial_app_iff_of_isIso (tuplePower.member f s) c).2 hc
    exact isSmooth_map_of_isInvertibleEdge f (hid.isInvertibleEdge hm ω)
  · obtain ⟨d, hd⟩ := Y.exists_isStronglyInitial_tuple hy ⟨tuplePower.others s, inferInstance⟩
    let π := (tuplePower.image f).app (op (tuplePower.others s))
    have hd' : IsSmoothPoint Y (π.app (op ⦋0⦌) d) :=
      isSmoothPoint_levels hy (tuplePower.others s) d hd
    obtain ⟨v, hv, hve⟩ := exists_smooth_baseChange (p := π) (π := f)
      (tuplePower.leftFibrations_image hf _) hd hd' hf hid
    let i := (tuplePower.isPullback_member f s).isoPullback
    have hw : IsStronglyInitial (i.hom.app _ c) :=
      (InfinityCat.isStronglyInitial_app_iff_of_isIso i.hom c).2 hc
    obtain ⟨a⟩ := hid.nonempty_edge ((Limits.pullback.fst f π).app _ v)
    obtain ⟨b⟩ := hv.nonempty_edge (i.hom.app _ c)
    let m := Limits.pullback.fst f π
    have hfst : m.app _ (i.hom.app _ c) = (tuplePower.member f s).app _ c :=
      ConcreteCategory.congr_hom (NatTrans.congr_app
        (tuplePower.isPullback_member f s).isoPullback_hom_fst (op ⦋0⦌)) c
    let b' : Edge (m.app _ v) ((tuplePower.member f s).app _ c) := (b.map m).ofEq rfl hfst
    obtain ⟨τ⟩ := hid.nonempty_compStruct a b' ω
    have h₁ : animatedAlgebras.IsSmooth ((a.map f).map Y.proj).edge := hve a
    have hb : IsInvertibleEdge b' :=
      InfinityCat.isInvertibleEdge_of_edge_eq (f := b.map m) rfl
        ((hv.isInvertibleEdge hw b).map m)
    have h₂ : animatedAlgebras.IsSmooth ((b'.map f).map Y.proj).edge :=
      isSmooth_map_of_isInvertibleEdge f hb
    have t : Edge.CompStruct ((a.map f).map Y.proj) ((b'.map f).map Y.proj)
        ((ω.map f).map Y.proj) := (τ.map f).map Y.proj
    have h := animatedAlgebras.IsSmooth.comp t h₁ h₂
    rw [Edge.map_edge] at h
    exact h

end DerivedGeometry.Prestack

namespace DerivedGeometry.SupportConditions

variable {k : Type u} [Field k] {W : Prestack k}

/-- **The algebras of components of the levels of a smooth point are flat over it** along each
map from the one-point set. -/
theorem flat_componentAlgebras_map {L : nerve SmallIndex.{u} ⟶ W.points} {z : W.points _⦋0⦌}
    (hz : Prestack.IsSmoothPoint W z) {T : SmallIndex.{u}} (θ : singleton ⟶ T)
    {c : ((W.pointPowers z).obj (op (AsSmall.down.obj T).1)) _⦋0⦌} (hc : IsStronglyInitial c)
    (ω : Edge (identityPoint z)
      ((tuplePower.member _ ((AsSmall.down.map θ).hom PUnit.unit)).app _ c))
    (hω : (forgetEdge ω).edge = ((nerve.edgeMk θ).map L).edge) :
    ((componentAlgebras (L ≫ W.proj)).map θ).hom.toRingHom.Flat :=
  (sends_componentAlgebras_map L θ).flat ((congrArg (fun E => animatedAlgebras.IsFlat
    (W.proj.app (op ⦋1⦌) E)) hω).mp (Prestack.isSmooth_memberEdge hz _ _ c hc ω).1)

end DerivedGeometry.SupportConditions
