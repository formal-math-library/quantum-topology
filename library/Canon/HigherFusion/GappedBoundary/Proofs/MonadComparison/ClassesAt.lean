import Canon.Bridge.Proofs.HigherCat.Components
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Full
import Canon.CobordismLow.Powers.Proofs.Components
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.HomBridge
import Canon.HigherCat.ZeroTruncated

/-!
# Classes of paths at one element

Let two maps out of a discrete simplicial set take an element to the images of two vertices of a
union of components. The classes of paths between the maps over this element are those of paths
between the vertices, and they are homotopy discrete as soon as these are at every element.

## Main definitions

* `HigherFusion.pathsAt e f g w`: paths between the vertices as paths between the maps.

## Main results

* `HigherFusion.injective_mapπ₀_pathsAt`, `exists_mapπ₀_pathsAt_eq`
* `HigherFusion.isHomotopicallyDiscrete_of_cover`
-/

open CategoryTheory Simplicial Opposite Limits
open HigherCat CobordismLow.DualLink CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace HigherFusion

variable {T : Type} {Z Z' : SSet.{0}} (e : Z' ⟶ Z) (f g : discrete.obj T ⟶ Z) (w : T)
  {a b : Z' _⦋0⦌} (ha : e.app (op ⦋0⦌) a = f.app (op ⦋0⦌) w)
  (hb : e.app (op ⦋0⦌) b = g.app (op ⦋0⦌) w)

/-- A map sends a vertex to the value of another map at an element. -/
theorem const_comp_eq {f : discrete.obj T ⟶ Z} {a : Z' _⦋0⦌}
    (ha : e.app (op ⦋0⦌) a = f.app (op ⦋0⦌) w) :
    (SSet.const a : Δ[0] ⟶ Z') ≫ e =
      (SSet.const (w : (discrete.obj T) _⦋0⦌) : Δ[0] ⟶ discrete.obj T) ≫ f :=
  (SSet.const_comp _ _).trans ((congrArg SSet.const ha).trans (SSet.const_comp _ _).symm)

/-- Paths between the two vertices, as paths between the maps over the element. -/
abbrev pathsAt : hoPullback (SSet.const a : Δ[0] ⟶ Z') (SSet.const b : Δ[0] ⟶ Z') ⟶
    hoPullback f g :=
  hoPullback.map (SSet.const (X := Δ[0]) (Y := discrete.obj T) w)
    (SSet.const (X := Δ[0]) (Y := discrete.obj T) w) e (const_comp_eq e w ha) (const_comp_eq e w hb)

variable (he : IsComponentInclusion e)

include he

/-- The paths at an element form a union of components. -/
theorem isComponentInclusion_pathsAt : IsComponentInclusion (pathsAt e f g w ha hb) :=
  IsComponentInclusion.hoPullback_map
    (FusionFieldTheory.Dualizable.isComponentInclusion_const_discrete w)
    (FusionFieldTheory.Dualizable.isComponentInclusion_const_discrete w) he _ _

/-- Classes of paths at an element are determined by their images. -/
theorem injective_mapπ₀_pathsAt [SSet.KanComplex Z] :
    Function.Injective (SSet.mapπ₀ (pathsAt e f g w ha hb)) :=
  have : SSet.KanComplex (discrete.obj T) := discrete_kanComplex _
  have := kanComplex_hoPullback f g
  injective_mapπ₀_of_componentInclusion (isComponentInclusion_pathsAt e f g w ha hb he)

/-- **Every class over the element comes from a path between the vertices.** -/
theorem exists_mapπ₀_pathsAt_eq {c : SSet.π₀ (hoPullback f g)}
    (h₀ : SSet.mapπ₀ (hoPullback.fst f g) c = SSet.π₀.mk (w : (discrete.obj T) _⦋0⦌))
    (h₁ : SSet.mapπ₀ (hoPullback.snd f g) c = SSet.π₀.mk (w : (discrete.obj T) _⦋0⦌)) :
    ∃ d, SSet.mapπ₀ (pathsAt e f g w ha hb) d = c := by
  obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective c
  have hv : ∀ (π : hoPullback f g ⟶ discrete.obj T),
      SSet.mapπ₀ π (SSet.π₀.mk v) = SSet.π₀.mk (w : (discrete.obj T) _⦋0⦌) →
      ∀ t : (Δ[0] : SSet.{0}) _⦋0⦌, (SSet.yonedaEquiv.symm v ≫ π).app (op ⦋0⦌) t ∈
        Set.range ((SSet.const (X := Δ[0]) (Y := discrete.obj T) w).app (op ⦋0⦌)) :=
    fun π hπ t => ⟨t, by
      rw [symm_comp_eq_const, const_app_vertex, const_app_vertex]
      exact (π₀DiscreteEquiv T).symm.injective (hπ.symm.trans (SSet.mapπ₀_mk _ _))⟩
  obtain ⟨ψ, hψ⟩ := IsComponentInclusion.exists_lift_hoPullback
    (FusionFieldTheory.Dualizable.isComponentInclusion_const_discrete w)
    (FusionFieldTheory.Dualizable.isComponentInclusion_const_discrete w) he
    (const_comp_eq e w ha) (const_comp_eq e w hb) (SSet.yonedaEquiv.symm v) (hv _ h₀) (hv _ h₁)
  refine ⟨SSet.π₀.mk (SSet.yonedaEquiv ψ), (SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk ?_)⟩
  exact (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv hψ).trans (Equiv.apply_symm_apply _ _))

omit he

/-- A Kan complex covered by homotopy discrete unions of components is homotopy discrete. -/
theorem isHomotopicallyDiscrete_of_cover {H : SSet.{0}} [SSet.KanComplex H]
    (h : ∀ c : SSet.π₀ H, ∃ (P : SSet.{0}) (i : P ⟶ H), IsComponentInclusion i ∧
      IsHomotopicallyDiscrete P ∧ c ∈ Set.range (SSet.mapπ₀ i)) :
    IsHomotopicallyDiscrete H := by
  refine Bridge.isWeakEquivalence_toComponents_of_components fun c => ?_
  obtain ⟨P, i, hi, hP, d, hd⟩ := h c
  let C := Canon.componentsSubcomplex H {c}
  have hC : IsComponentInclusion C.ι :=
    CobordismLow.Powers.isComponentInclusion_componentsSubcomplex _
  have hmem : ∀ x : (C : SSet.{0}) _⦋0⦌, C.ι.app (op ⦋0⦌) x ∈ Set.range (i.app (op ⦋0⦌)) := by
    intro x
    obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective d
    exact (hi.mem_range_of_π₀_eq ((SSet.mapπ₀_mk _ _).symm.trans (hd.trans
      (Canon.π₀_mk_mem_of_componentsSubcomplex _ x).symm))).1 ⟨p, rfl⟩
  obtain ⟨k, hk⟩ := hi.exists_lift C.ι hmem
  have : SSet.KanComplex P := hi.kanComplex
  have hk' : IsComponentInclusion k :=
    { injective := fun l x y hxy => hC.injective l (by
        rw [← hk]
        exact congrArg (i.app l) hxy)
      mem_range := fun {m} s v hs => by
        obtain ⟨r, hr⟩ := hs
        obtain ⟨y, hy⟩ := hC.mem_range (i.app _ s) v ⟨r, by
          rw [← hk, ← NatTrans.naturality_apply]
          exact congrArg (i.app _) hr⟩
        refine ⟨y, hi.injective _ ?_⟩
        exact (congrArg (fun φ => φ.app (op ⦋m⦌) y) hk).trans hy }
  have : SSet.KanComplex (discrete.obj (SSet.π₀ P)) := discrete_kanComplex _
  have hto : IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from (C : SSet.{0})) := by
    refine IsComponentInclusion.isWeakEquivalence hk'
      (FusionFieldTheory.Dualizable.isComponentInclusion_const_discrete d)
      (f := discreteHomEquiv.symm id) ?_ ?_ hP
    · refine discrete_hom_ext fun x => ?_
      refine Eq.trans ?_ (discreteHomEquiv_symm_app id (k.app (op ⦋0⦌) x)).symm
      refine (const_app_vertex (Z := discrete.obj (SSet.π₀ P)) d _).trans ?_
      refine injective_mapπ₀_of_componentInclusion hi ?_
      refine hd.trans ((SSet.mapπ₀_mk i _).trans ?_).symm
      exact ((congrArg (fun φ : (C : SSet.{0}) ⟶ H => SSet.π₀.mk (φ.app (op ⦋0⦌) x)) hk :)).trans
        (Canon.π₀_mk_mem_of_componentsSubcomplex _ x)
    · rintro p ⟨t, ht⟩
      have hp : SSet.π₀.mk p = d := (discreteHomEquiv_symm_app id p).symm.trans (
        ht.symm.trans (const_app_vertex (Z := discrete.obj (SSet.π₀ P)) d t))
      obtain ⟨y, hy⟩ := hC.mem_range (i.app (op ⦋0⦌) p) (𝟙 _) ⟨⟨i.app (op ⦋0⦌) p, fun j => by
        rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ j) (𝟙 ⦋0⦌), op_id, H.map_id]
        exact ((SSet.mapπ₀_mk _ _).symm.trans ((congrArg (SSet.mapπ₀ i) hp).trans hd))⟩, by
        exact (ConcreteCategory.congr_hom (H.map_id (op ⦋0⦌)) (i.app (op ⦋0⦌) p)).symm⟩
      exact ⟨y, hi.injective _ ((congrArg (fun φ => φ.app (op ⦋0⦌) y) hk).trans hy)⟩
  refine (Bridge.isWeakEquivalence_iff _).2 ?_
  rw [← show SSet.stdSimplex.isTerminalObj₀.from (C : SSet.{0}) ≫
    terminal.from _ = terminal.from (C : SSet.{0}) from terminal.hom_ext _ _]
  have : IsIso (terminal.from (Δ[0] : SSet.{0})) :=
    (IsTerminal.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀ terminalIsTerminal).isIso_hom
  exact hto.comp (isWeakEquivalence_of_isIso _)

end HigherFusion
