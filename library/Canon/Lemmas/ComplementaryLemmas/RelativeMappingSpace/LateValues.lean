import Canon.Lemmas.ComplementaryLemmas.Quasicategory.ClassifiedStages
import Canon.Lemmas.ComplementaryLemmas.RelativeMappingSpace.Contraction
import Canon.Lemmas.ComplementaryLemmas.RelativeMappingSpace.Values
import Canon.Lemmas.SatakeTheory.IndCompletion.FilteredColimitsNerve

/-!
# Mapping spaces that do not commute with filtered colimits

Let `X` be a constant functor on `ℕ ∪ {∞}` and let `Y` be a functor that has the value of `X` at
`∞` and trivial values before.  The identity at `∞` does not come from a map at a finite stage, so
the mapping spaces between `X` and `Y` do not commute with filtered colimits.

## Main result

* `ComplementaryLemmas.RelativeMappingSpace.not_preservesFilteredColimits`
-/

universe w u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open InfinityCat

namespace ComplementaryLemmas.RelativeMappingSpace

section Edge

variable {C M : SSet.{w + 1}} [Quasicategory M] {X Y : C ⟶ M} (Q : M ⟶ nerve (Type w))
  {v v' : (relativeMappingSpace X Y) _⦋0⦌}

/-- If the first of two joined points has a trivial target, while the second point and the functor
`X` give injective maps of sets, then the source of the first point is trivial as well. -/
theorem subsingleton_of_edge (e : Edge v v') [Mono (nerve.homEquiv ((pointValue v').map Q))]
    [Mono (nerve.homEquiv (((e.map (relativeMappingSpace.proj X Y)).map X).map Q))]
    [Subsingleton (nerveEquiv (Q.app _ (Y.app _ ((relativeMappingSpace.proj X Y).app _ v))))] :
    Subsingleton (nerveEquiv (Q.app _ (X.app _ ((relativeMappingSpace.proj X Y).app _ v)))) := by
  let Φ := SatakeTheory.IndCompletion.homotopyFunctor.{w, w + 1} Q
  have hΦ {x y : M _⦋0⦌} (f : Edge x y) : Φ.map (edgeClass f) = nerve.homEquiv (f.map Q) :=
    SatakeTheory.IndCompletion.homotopyFunctor_map.{w, w + 1} Q f
  have h := congrArg Φ.map (pointValue_comp e)
  rw [Functor.map_comp, Functor.map_comp, hΦ, hΦ, hΦ, hΦ] at h
  refine ⟨fun x y ↦ ?_⟩
  refine (mono_iff_injective (nerve.homEquiv (((e.map (relativeMappingSpace.proj X Y)).map X).map Q)
    ≫ nerve.homEquiv ((pointValue v').map Q))).1 (mono_comp _ _) ?_
  refine (ConcreteCategory.congr_hom h x).symm.trans (Eq.trans ?_ (ConcreteCategory.congr_hom h y))
  exact congrArg (nerve.homEquiv (((e.map (relativeMappingSpace.proj X Y)).map Y).map Q))
    (Subsingleton.elim _ _)

end Edge

/-- The arrows from an object out of which there are no arrows to other objects. -/
theorem target_const_of_isThin {J : Type (u + 1)} [Category.{u} J] [Quiver.IsThin J] {j : J}
    (hj : ∀ i, (j ⟶ i) → i = j) :
    arrowsFrom.target (SSet.const (nerveEquiv.symm j) : Δ[0] ⟶ nerve J) =
      SSet.const (nerveEquiv.symm j) := by
  let f : Δ[0] ⟶ nerve J := SSet.const (nerveEquiv.symm j)
  refine nerve_hom_ext_of_isThin fun p ↦ ?_
  have h : ι₁ ≫ arrowsFrom.homotopy f = arrowsFrom.target f :=
    (arrowsFrom.lift_target f _ _ (arrowsFrom.ι₀_homotopy f)).symm.trans
      ((congrArg (· ≫ _) (arrowsFrom.lift_self f)).trans (Category.id_comp _))
  have h₀ : ι₀ ≫ arrowsFrom.homotopy f = SSet.const (nerveEquiv.symm j) :=
    (arrowsFrom.ι₀_homotopy f).trans (SSet.comp_const _ _)
  have hp : (SSet.const (nerveEquiv.symm j) : arrowsFrom f ⟶ nerve J).app _ p = nerveEquiv.symm j :=
    SSet.const_app_vertex _ _
  refine Eq.trans (nerveEquiv.injective (hj _ ?_)) hp.symm
  exact eqToHom (congrArg nerveEquiv hp).symm ≫
    nerve.homEquiv (MapEdge.component (arrowsFrom.homotopy f) h₀ h p)

/-- Degenerate edges are carried to isomorphisms of sets. -/
theorem mono_homEquiv_of_edge_eq {M : SSet.{w + 1}} (Q : M ⟶ nerve (Type w)) {x y z : M _⦋0⦌}
    (a : Edge x y) (h : a.edge = M.σ 0 z) : Mono (nerve.homEquiv (a.map Q)) := by
  obtain rfl : z = x := (δ_comp_σ_succ_apply (i := (0 : Fin 1)) z).symm.trans
    ((congrArg (M.δ 1) h).symm.trans a.src_eq)
  obtain rfl : z = y := (δ_comp_σ_self_apply (i := (0 : Fin 1)) z).symm.trans
    ((congrArg (M.δ 0) h).symm.trans a.tgt_eq)
  obtain rfl : a = Edge.id z := Edge.ext h
  have e : nerve.homEquiv ((Edge.id z).map Q) = 𝟙 _ :=
    (congrArg nerve.homEquiv (Edge.map_id z Q)).trans (nerve.homEquiv_id _)
  exact e ▸ inferInstanceAs (Mono (𝟙 _))

section Nerve

variable {D : Type (w + 1)} [Category.{w} D] {P : nerve D ⟶ nerve (Type w)} {f : D ⥤ Type w}

/-- The images of edges under the nerve of a functor with injective maps. -/
theorem mono_homEquiv_map (hP : P = nerveMap f) (hf : ∀ {i j : D} (k : i ⟶ j), Mono (f.map k))
    {x y : (nerve D) _⦋0⦌} (e : Edge x y) : Mono (nerve.homEquiv (e.map P)) := by
  subst hP
  obtain ⟨i, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨k, rfl⟩ := nerve.edgeMk_surjective e
  exact nerve.homEquiv_edgeMk_map_nerveMap k f ▸ hf k

/-- Trivial values of the nerve of a functor. -/
theorem subsingleton_app (hP : P = nerveMap f) {x : (nerve D) _⦋0⦌} {i : D}
    (hx : x = nerveEquiv.symm i) [Subsingleton (f.obj i)] :
    Subsingleton (nerveEquiv (P.app _ x)) := by
  subst hP hx
  assumption

/-- Nontrivial values of the nerve of a functor. -/
theorem nontrivial_app (hP : P = nerveMap f) {x : (nerve D) _⦋0⦌} {i : D}
    (hx : x = nerveEquiv.symm i) [Nontrivial (f.obj i)] :
    Nontrivial (nerveEquiv (P.app _ x)) := by
  subst hP hx
  assumption

end Nerve

/-- **Mapping spaces to a functor whose values come late do not commute with filtered colimits.** -/
theorem not_preservesFilteredColimits {J D : Type (w + 1)} [Category.{w} J] [Category.{w} D]
    [Quiver.IsThin D] [IsFiltered J] [Small.{w} J] {G : J ⥤ D} {s : Cocone G} (hs : IsColimit s)
    (hD : ∀ i, (s.pt ⟶ i) → i = s.pt) {M : SSet.{w + 1}} [Quasicategory M] {X Y : nerve D ⟶ M}
    (h : X.app (op ⦋0⦌) (nerveEquiv.symm s.pt) = Y.app (op ⦋0⦌) (nerveEquiv.symm s.pt))
    (Q : M ⟶ nerve (Type w)) {f g : D ⥤ Type w} (hX : X ≫ Q = nerveMap f) (hY : Y ≫ Q = nerveMap g)
    (hf : ∀ {i j : D} (k : i ⟶ j), Mono (f.map k)) (hf' : ∀ j, Nontrivial (f.obj (G.obj j)))
    (hg : ∀ j, Subsingleton (g.obj (G.obj j))) {F : nerve D ⟶ kanComplexNerve.{w}}
    (hF : InfinityFoundations.IsClassifiedBySpaces (relativeMappingSpace.proj X Y) F) :
    ¬ InfinityCat.PreservesFilteredColimits.{w} F := by
  intro hF'
  obtain ⟨c, hc, hcx⟩ := exists_coconeCylinder_eq (nerveCocone s) (nerveEquiv.symm s.pt)
    (ι₀_nerveCocone s) (ι₁_nerveCocone s)
  have hcol : SSet.IsColimitCocone c := by
    rw [isColimitCocone_nerve_iff_infinityCat.{w, w + 1}, hc, hcx]
    exact (isColimitCocone_nerveCocone_iff s).2 ⟨hs⟩
  obtain ⟨v, hv, hv'⟩ := exists_pointValue_eq (target_const_of_isThin hD) h
  obtain ⟨k, u, e, he⟩ := exists_edge_over_coconeLeg hF hF'
    (fun n ↦ small_nerve_obj_of_locallySmall.{w} J n)
    SatakeTheory.IndCompletion.isCardinalFiltered_nerve.{w, w, w + 1} hcol (hv.trans hcx.symm)
  obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective k
  have hu : (relativeMappingSpace.proj X Y).app _ u = nerveEquiv.symm (G.obj j) :=
    (e.map (relativeMappingSpace.proj X Y)).src_eq.symm.trans ((congrArg ((nerve D).δ 1) he).trans
      ((coconeLeg c _).src_eq.trans (nerveMap_app_mk₀ G j)))
  have := mono_homEquiv_of_edge_eq Q (pointValue v) hv'
  have : Mono (nerve.homEquiv (((e.map (relativeMappingSpace.proj X Y)).map X).map Q)) :=
    mono_homEquiv_map hX hf (e.map (relativeMappingSpace.proj X Y))
  have := hf' j
  have := hg j
  have : Subsingleton (nerveEquiv (Q.app _ (Y.app _ ((relativeMappingSpace.proj X Y).app _ u)))) :=
    subsingleton_app hY hu
  have h₁ := subsingleton_of_edge Q e
  exact not_subsingleton_iff_nontrivial.2 (nontrivial_app hX hu) h₁

end ComplementaryLemmas.RelativeMappingSpace
