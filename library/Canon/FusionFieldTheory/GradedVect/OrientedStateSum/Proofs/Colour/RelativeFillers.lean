/-
Paths of cells relative to retracts of the corepresented cell.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.RimLoops
import Canon.FusionFieldTheory.Proofs.Components.SpineLifting

/-!
# Paths relative to retracts

In an injectively fibrant diagram, paths at the retracts of one index which agree where two
retracts meet are the restrictions of a path at that index from any point with these restrictions
at the start: the retracts span a part of the corepresented diagram, and restriction to it is a
Kan fibration.

## Main results

* `FusionFieldTheory.exists_path_of_retracts`: **paths relative to retracts.**
* `FusionFieldTheory.exists_path_fixing_faces`: paths whose faces move in a space with connected
  loops can be replaced by paths which fix the faces.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HomotopicalAlgebra
open CartesianMonoidalCategory SSet.modelCategoryQuillen
open Canon (mapSpace)

noncomputable section

namespace FusionFieldTheory

variable {J : Type} [SmallCategory J] {d : J} {ι : Type} (r : ι → (d ⟶ d))

/-- The maps out of an index which factor through one of the retracts. -/
def retractMaps : J ⥤ Type where
  obj e := {g : d ⟶ e // ∃ i, r i ≫ g = g}
  map a := ↾fun g ↦ ⟨g.1 ≫ a, g.2.imp fun _ h ↦ by rw [← Category.assoc, h]⟩
  map_id e := by
    ext g
    exact Category.comp_id g.1
  map_comp a b := by
    ext g
    exact (Category.assoc g.1 a b).symm

/-- They include into all maps out of the index. -/
def retractMapsι : retractMaps r ⋙ HigherCat.discrete ⟶ Canon.mapSpace.corep d :=
  Functor.whiskerRight
    ({ app := fun _ ↦ ↾fun g ↦ g.1
       naturality := fun _ _ _ ↦ rfl } : retractMaps r ⟶ coyoneda.obj (op d)) HigherCat.discrete

instance mono_retractMapsι : Mono (retractMapsι r) :=
  (NatTrans.mono_iff_mono_app _).2 fun _ ↦ (NatTrans.mono_iff_mono_app _).2 fun _ ↦
    (mono_iff_injective _).2 fun _ _ h ↦ Subtype.ext h

variable {Y : J ⥤ SSet.{0}}

/-- The maps out of an index go to the maps out of the part through a retract. -/
def retractIncl (hr : ∀ i, r i ≫ r i = r i) (i : ι) :
    Canon.mapSpace.corep d ⟶ retractMaps r ⋙ HigherCat.discrete :=
  Functor.whiskerRight
    ({ app := fun _ ↦ ↾fun g ↦ ⟨r i ≫ g, i, by rw [← Category.assoc, hr]⟩
       naturality := fun _ _ _ ↦ by
        ext g
        exact Subtype.ext (Category.assoc _ _ _).symm } :
      coyoneda.obj (op d) ⟶ retractMaps r) HigherCat.discrete

/-- The restriction of cells to the part spanned by the retracts. -/
def retractRestrict (Y : J ⥤ SSet.{0}) :
    Y.obj d ⟶ mapSpace (retractMaps r ⋙ HigherCat.discrete) Y :=
  (Canon.mapSpace.evalCorep d Y).inv ≫ Canon.mapSpace.precomp (retractMapsι r) Y

/-- Restriction to the part is a Kan fibration. -/
theorem fibration_retractRestrict (hY : Canon.IsInjectivelyFibrant Y) :
    Fibration (retractRestrict r Y) := by
  have := Canon.mapSpace.fibration_precomp (retractMapsι r) hY
  exact inferInstanceAs (Fibration ((Canon.mapSpace.evalCorep d Y).inv ≫ _))

/-- The value of a map out of the part at a retract. -/
def retractEval (hr : ∀ i, r i ≫ r i = r i) (i : ι) (Y : J ⥤ SSet.{0}) :
    mapSpace (retractMaps r ⋙ HigherCat.discrete) Y ⟶ Y.obj d :=
  Canon.mapSpace.precomp (retractIncl r hr i) Y ≫ (Canon.mapSpace.evalCorep d Y).hom

variable (hr : ∀ i, r i ≫ r i = r i)

/-- The value at a retract of a restriction is the restriction along the retract. -/
theorem retractRestrict_retractEval (i : ι) :
    retractRestrict r Y ≫ retractEval r hr i Y = Y.map (r i) := by
  refine SSet.hom_ext fun m ↦ ?_
  ext z
  let s : (SSet.stdSimplex.obj m.unop : SSet.{0}).obj m := Canon.mapSpace.idSimplex m
  change (Y.map (r i ≫ 𝟙 d)).app m ((Y.obj d).map (SSet.stdSimplex.objEquiv s).op z) = _
  rw [Category.comp_id]
  exact congrArg ((Y.map (r i)).app m) ((Y.obj d).map_id_apply _ _)

/-- Maps into the maps out of the part are determined by their values at the retracts. -/
theorem retract_hom_ext {U : SSet.{0}}
    {φ ψ : U ⟶ mapSpace (retractMaps r ⋙ HigherCat.discrete) Y}
    (h : ∀ i, φ ≫ retractEval r hr i Y = ψ ≫ retractEval r hr i Y) : φ = ψ := by
  refine SSet.hom_ext fun m ↦ ?_
  ext u
  refine NatTrans.ext (funext fun e ↦ SSet.hom_ext fun k ↦ ?_)
  ext x
  obtain ⟨g, σ⟩ := x
  obtain ⟨g, i, hg⟩ := g
  let c : k.unop ⟶ m.unop := SSet.stdSimplex.objEquiv σ
  have key : ∀ χ : U ⟶ mapSpace (retractMaps r ⋙ HigherCat.discrete) Y,
      ((χ.app m u).app e).app k (⟨g, i, hg⟩, σ) =
        (Y.map g).app k ((χ ≫ retractEval r hr i Y).app k (U.map c.op u)) := fun χ ↦ by
    have hn := ConcreteCategory.congr_hom (NatTrans.congr_app ((χ.app m u).naturality g) k)
      ⟨(⟨r i ≫ 𝟙 d, i, by rw [Category.comp_id, hr]⟩ : (retractMaps r).obj d), σ⟩
    have hg' : (r i ≫ 𝟙 d) ≫ g = g := by rw [Category.comp_id, hg]
    refine Eq.trans ?_ ((hn.trans (congrArg ((Y.map g).app k) ?_)))
    · exact congrArg (fun q ↦ ((χ.app m u).app e).app k (q, σ)) (Subtype.ext hg'.symm)
    · have hc := NatTrans.naturality_apply χ c.op u
      refine Eq.trans ?_ (congrArg (fun t ↦ (t.app d).app k
        ((⟨r i ≫ 𝟙 d, i, by rw [Category.comp_id, hr]⟩ : (retractMaps r).obj d),
          Canon.mapSpace.idSimplex k)) hc).symm
      exact congrArg (fun q ↦ ((χ.app m u).app d).app k
        ((⟨r i ≫ 𝟙 d, i, by rw [Category.comp_id, hr]⟩ : (retractMaps r).obj d), q))
        (SSet.stdSimplex.objEquiv.injective (Category.id_comp c).symm)
  exact (key φ).trans ((congrArg (fun χ : U ⟶ Y.obj d ↦ (Y.map g).app k
    (χ.app k (U.map c.op u))) (h i)).trans (key ψ).symm)

/-- Families at the retracts which agree where two of them meet are values of one family of maps
out of the part. -/
theorem exists_retractFamily {T : SSet.{0}} (y : ι → (T ⟶ Y.obj d))
    (hy : ∀ i, y i ≫ Y.map (r i) = y i)
    (agree : ∀ {e : J} (g : d ⟶ e) i j, r i ≫ g = g → r j ≫ g = g →
      y i ≫ Y.map g = y j ≫ Y.map g) :
    ∃ β : T ⟶ mapSpace (retractMaps r ⋙ HigherCat.discrete) Y,
      ∀ i, β ≫ retractEval r hr i Y = y i := by
  let idx : ∀ {e : J}, (retractMaps r).obj e → ι := fun g ↦ g.2.choose
  have hidx : ∀ {e : J} (g : (retractMaps r).obj e), r (idx g) ≫ g.1 = g.1 :=
    fun g ↦ g.2.choose_spec
  let F : (retractMaps r ⋙ HigherCat.discrete) ⋙ tensorRight T ⟶ Y :=
    { app := fun e ↦
        { app := fun m ↦ ↾fun x ↦ (y (idx (e := e) x.1) ≫ Y.map x.1.1).app m x.2
          naturality := fun m m' b ↦ by
            ext x
            exact NatTrans.naturality_apply (y (idx (e := e) x.1) ≫ Y.map x.1.1) b x.2 }
      naturality := fun e e' a ↦ by
        refine SSet.hom_ext fun m ↦ ?_
        ext x
        let g' : (retractMaps r).obj e' := (retractMaps r).map a x.1
        change (y (idx g') ≫ Y.map (x.1.1 ≫ a)).app m x.2 =
          (Y.map a).app m ((y (idx (e := e) x.1) ≫ Y.map x.1.1).app m x.2)
        rw [← NatTrans.comp_app_apply, Category.assoc, ← Y.map_comp,
          agree (x.1.1 ≫ a) (idx g') (idx (e := e) x.1) (hidx g')
            (by rw [← Category.assoc, hidx])] }
  refine ⟨
    { app := fun m ↦ ↾fun t ↦ Functor.whiskerLeft (retractMaps r ⋙ HigherCat.discrete)
          ((tensoringRight SSet.{0}).map (SSet.yonedaEquiv.symm t)) ≫ F
      naturality := fun m m' b ↦ ?_ }, fun i ↦ ?_⟩
  · ext t
    refine NatTrans.ext (funext fun e ↦ SSet.hom_ext fun k ↦ ?_)
    ext x
    exact congrArg (fun q ↦ (F.app e).app k (x.1, q))
      ((T.map_comp_apply b (SSet.stdSimplex.objEquiv x.2).op t).symm)
  · refine SSet.hom_ext fun m ↦ ?_
    ext t
    let g : (retractMaps r).obj d := ⟨r i ≫ 𝟙 d, i, by rw [Category.comp_id, hr]⟩
    change (y (idx g) ≫ Y.map g.1).app m (T.map (𝟙 _) t) = _
    rw [agree g.1 (idx g) i (hidx g) (by rw [← Category.assoc, hr]), T.map_id_apply]
    exact congrArg (fun φ : T ⟶ Y.obj d ↦ φ.app m t) (by
      rw [show g.1 = r i from Category.comp_id _, hy i])

/-- **Paths relative to retracts.** Paths at the retracts of an index which agree where two of
them meet, with the start the restrictions of one point, are the restrictions of a path from it. -/
theorem exists_path_of_retracts (hY : Canon.IsInjectivelyFibrant Y)
    (hr : ∀ i, r i ≫ r i = r i) (y : ι → (Δ[1] ⟶ Y.obj d))
    (hy : ∀ i, y i ≫ Y.map (r i) = y i)
    (agree : ∀ {e : J} (g : d ⟶ e) i j, r i ≫ g = g → r j ≫ g = g →
      y i ≫ Y.map g = y j ≫ Y.map g)
    (z : (Y.obj d) _⦋0⦌) (hz : ∀ i, intervalVertex 0 ≫ y i = SSet.const z ≫ Y.map (r i)) :
    ∃ w : Δ[1] ⟶ Y.obj d, intervalVertex 0 ≫ w = SSet.const z ∧ ∀ i, w ≫ Y.map (r i) = y i := by
  obtain ⟨β, hβ⟩ := exists_retractFamily r hr y hy agree
  have := fibration_retractRestrict r hY
  obtain ⟨l, hl, hlp⟩ := exists_path_lift_at (retractRestrict r Y) 0 (SSet.const z) β
    (retract_hom_ext r hr fun i ↦ by
      rw [Category.assoc, hβ, hz, Category.assoc, retractRestrict_retractEval])
  refine ⟨l, hl, fun i ↦ ?_⟩
  rw [← retractRestrict_retractEval r hr i, ← Category.assoc, hlp, hβ]

/-- **Paths which fix the retracts.** A path whose restrictions to the retracts are the images of
a loop in a space with connected loops can be replaced by one which fixes them. -/
theorem exists_path_fixing_retracts (hY : Canon.IsInjectivelyFibrant Y)
    (hr : ∀ i, r i ≫ r i = r i) {T : SSet.{0}} [SSet.KanComplex T] (y : ι → (T ⟶ Y.obj d))
    (hy : ∀ i, y i ≫ Y.map (r i) = y i)
    (agree : ∀ {e : J} (g : d ⟶ e) i j, r i ≫ g = g → r j ≫ g = g →
      y i ≫ Y.map g = y j ≫ Y.map g)
    {τ : T _⦋0⦌} (hτ : Converse.LoopsConnected T τ) {x x' : (Y.obj d) _⦋0⦌}
    (R : Δ[1] ⟶ Y.obj d) (S : Δ[1] ⟶ T) (h : ∀ i, R ≫ Y.map (r i) = S ≫ y i)
    (hx : intervalVertex 0 ≫ R = SSet.const x) (hx' : intervalVertex 1 ≫ R = SSet.const x')
    (hs : intervalVertex 0 ≫ S = SSet.const τ) (hs' : intervalVertex 1 ≫ S = SSet.const τ) :
    ∃ w : Δ[1] ⟶ Y.obj d, intervalVertex 0 ≫ w = SSet.const x ∧
      intervalVertex 1 ≫ w = SSet.const x' ∧
      ∀ i, w ≫ Y.map (r i) = SSet.const ((Y.map (r i)).app (op ⦋0⦌) x) := by
  obtain ⟨β, hβ⟩ := exists_retractFamily r hr y hy agree
  have := fibration_retractRestrict r hY
  obtain ⟨e, he⟩ := Extension.exists_edge_const_image (retractRestrict r Y) β hτ R S
    (retract_hom_ext r hr fun i ↦ by
      rw [Category.assoc, retractRestrict_retractEval, Category.assoc, hβ, h]) hx hx' hs hs'
  refine ⟨SSet.yonedaEquiv.symm e.edge, intervalVertex_zero_comp_edge e,
    intervalVertex_one_comp_edge e, fun i ↦ ?_⟩
  have hq : SSet.yonedaEquiv.symm e.edge ≫ retractRestrict r Y =
      SSet.const ((retractRestrict r Y).app (op ⦋0⦌) x) := by
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, he]
    exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ ↦ (mapSpace _ Y).map θ.op _) (Subsingleton.elim _ _)
  rw [← retractRestrict_retractEval r hr i, ← Category.assoc, hq, SSet.const_comp,
    NatTrans.comp_app_apply]

/-- Families at two faces agree at a map out of the part of both when they agree after the
retraction to the other face. -/
theorem comp_map_eq_of_swap {Y : J ⥤ SSet.{0}} {c : ι → J} {f : ∀ i, d ⟶ c i}
    {p : ∀ i, c i ⟶ d} {T : SSet.{0}} {γ : ∀ i, T ⟶ Y.obj (c i)} {i j : ι} {e : J} {g : d ⟶ e}
    (hi : (f i ≫ p i) ≫ g = g) (hj : (f j ≫ p j) ≫ g = g)
    (h : γ i ≫ Y.map (p i ≫ f j ≫ p j) = γ j ≫ Y.map (p j ≫ f i ≫ p i)) :
    γ i ≫ Y.map (p i ≫ g) = γ j ≫ Y.map (p j ≫ g) := by
  have key : ∀ k l, (f l ≫ p l) ≫ g = g →
      γ k ≫ Y.map (p k ≫ g) = (γ k ≫ Y.map (p k ≫ f l ≫ p l)) ≫ Y.map g := fun k l hl ↦ by
    rw [Category.assoc, ← Y.map_comp, Category.assoc, hl]
  rw [key i j hj, key j i hi, h]

/-- **Paths relative to faces.** The same for retracts through other indices: paths at these
which agree where two of them meet are the faces of a path. -/
theorem exists_path_of_faces {Y : J ⥤ SSet.{0}} (hY : Canon.IsInjectivelyFibrant Y) {c : ι → J}
    (f : ∀ i, d ⟶ c i) (p : ∀ i, c i ⟶ d) (hp : ∀ i, p i ≫ f i = 𝟙 (c i))
    (γ : ∀ i, Δ[1] ⟶ Y.obj (c i))
    (hγ : ∀ {e : J} (g : d ⟶ e) i j, (f i ≫ p i) ≫ g = g → (f j ≫ p j) ≫ g = g →
      γ i ≫ Y.map (p i ≫ g) = γ j ≫ Y.map (p j ≫ g))
    (z : (Y.obj d) _⦋0⦌) (hz : ∀ i, intervalVertex 0 ≫ γ i = SSet.const z ≫ Y.map (f i)) :
    ∃ w : Δ[1] ⟶ Y.obj d, intervalVertex 0 ≫ w = SSet.const z ∧ ∀ i, w ≫ Y.map (f i) = γ i := by
  have hrf : ∀ i, (f i ≫ p i) ≫ f i = f i := fun i ↦ by
    rw [Category.assoc, hp, Category.comp_id]
  obtain ⟨w, hw, hwr⟩ := exists_path_of_retracts (fun i ↦ f i ≫ p i) hY
    (fun i ↦ by rw [← Category.assoc, hrf]) (fun i ↦ γ i ≫ Y.map (p i))
    (fun i ↦ by
      rw [Category.assoc, ← Y.map_comp, ← Category.assoc (p i), hp, Category.id_comp])
    (fun g i j hi hj ↦ by
      rw [Category.assoc, Category.assoc, ← Y.map_comp, ← Y.map_comp]
      exact hγ g i j hi hj)
    z (fun i ↦ by
      rw [← Category.assoc, hz, Category.assoc, ← Y.map_comp])
  refine ⟨w, hw, fun i ↦ ?_⟩
  calc w ≫ Y.map (f i) = (w ≫ Y.map (f i ≫ p i)) ≫ Y.map (f i) := by
        rw [Category.assoc, ← Y.map_comp, hrf]
    _ = γ i := by rw [hwr, Category.assoc, ← Y.map_comp, hp, Y.map_id, Category.comp_id]

/-- **Paths which fix the faces.** The same for retracts through other indices. -/
theorem exists_path_fixing_faces {Y : J ⥤ SSet.{0}} (hY : Canon.IsInjectivelyFibrant Y)
    {c : ι → J} (f : ∀ i, d ⟶ c i) (p : ∀ i, c i ⟶ d) (hp : ∀ i, p i ≫ f i = 𝟙 (c i))
    {T : SSet.{0}} [SSet.KanComplex T] (y : ∀ i, T ⟶ Y.obj (c i))
    (hγ : ∀ {e : J} (g : d ⟶ e) i j, (f i ≫ p i) ≫ g = g → (f j ≫ p j) ≫ g = g →
      y i ≫ Y.map (p i ≫ g) = y j ≫ Y.map (p j ≫ g))
    {τ : T _⦋0⦌} (hτ : Converse.LoopsConnected T τ) {x x' : (Y.obj d) _⦋0⦌}
    (R : Δ[1] ⟶ Y.obj d) (S : Δ[1] ⟶ T) (h : ∀ i, R ≫ Y.map (f i) = S ≫ y i)
    (hx : intervalVertex 0 ≫ R = SSet.const x) (hx' : intervalVertex 1 ≫ R = SSet.const x')
    (hs : intervalVertex 0 ≫ S = SSet.const τ) (hs' : intervalVertex 1 ≫ S = SSet.const τ) :
    ∃ w : Δ[1] ⟶ Y.obj d, intervalVertex 0 ≫ w = SSet.const x ∧
      intervalVertex 1 ≫ w = SSet.const x' ∧
      ∀ i, w ≫ Y.map (f i) = SSet.const ((Y.map (f i)).app (op ⦋0⦌) x) := by
  have hrf : ∀ i, (f i ≫ p i) ≫ f i = f i := fun i ↦ by
    rw [Category.assoc, hp, Category.comp_id]
  obtain ⟨w, hw, hw', hwr⟩ := exists_path_fixing_retracts (fun i ↦ f i ≫ p i) hY
    (fun i ↦ by rw [← Category.assoc, hrf]) (fun i ↦ y i ≫ Y.map (p i))
    (fun i ↦ by
      rw [Category.assoc, ← Y.map_comp, ← Category.assoc (p i), hp, Category.id_comp])
    (fun g i j hi hj ↦ by
      rw [Category.assoc, Category.assoc, ← Y.map_comp, ← Y.map_comp]
      exact hγ g i j hi hj)
    hτ R S (fun i ↦ by rw [Y.map_comp, ← Category.assoc, h, Category.assoc]) hx hx' hs hs'
  refine ⟨w, hw, hw', fun i ↦ ?_⟩
  calc w ≫ Y.map (f i) = (w ≫ Y.map (f i ≫ p i)) ≫ Y.map (f i) := by
        rw [Category.assoc, ← Y.map_comp, hrf]
    _ = _ := by
      rw [hwr, SSet.const_comp, ← NatTrans.comp_app_apply, ← Y.map_comp, hrf]

end FusionFieldTheory

end
