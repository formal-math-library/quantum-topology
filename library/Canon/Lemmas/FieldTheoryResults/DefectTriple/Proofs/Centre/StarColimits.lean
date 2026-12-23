/-
Actions on the lines and stars are extended from a cofinal part.
-/
import Canon.Lemmas.InfinityCat.CoCartesianTransportRel
import Canon.Lemmas.InfinityCat.ModuleUnit.GluedCylinder
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.StarPart
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Proofs.Centre.CollapsedColimits

/-!
# Actions on lines and stars are colimits on cofinal slices

Let the part on `P` of the slice over `h` be cofinal in the slice over `π h` of the target.  An
action on lines and stars that is pulled back from the target at the module colour is extended
from `P` at `h` at every small family: at the algebra colours its edges are coCartesian, and at a
mixed family the cylinder is pushed, through the two leaves of the star, to one that factors
through the slice of the target (compare Lurie, *Higher topos theory*, 4.3.1.9 and *Higher
algebra*, 4.2.2.9).

## Main results

* `FieldTheoryResults.DefectTriple.exists_pushedCentre`: the pushed cylinder.
* `FieldTheoryResults.DefectTriple.isExtendedAt_starFamily`: the centre of a family on a star.
* `FieldTheoryResults.DefectTriple.isExtendedAt_starAction`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat ChainFactorization
open InfinityCat.KanExtensions (IsExtendedAt sliceCylinder)
open Canon.RelativeExtension (slice)

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {L D E V S : SSet.{u}}

/-- A vertex of the star with a parameter. -/
abbrev atStar (T : SSet.{u}) (s : (Star.{u} 2) _⦋0⦌) : T ⟶ Star.{u} 2 ⊗ T :=
  lift (SSet.const s) (𝟙 T)

/-- The collapse fixes the degenerate edge. -/
theorem idVertex_collapse (y : D _⦋0⦌) {X : SSet.{u}} :
    (SSet.const (overVertex.idVertex y) : X ⟶ overVertex y) ▷ Δ[1] ≫ overVertex.collapse y =
      SSet.const (overVertex.idVertex y) := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun a => Subtype.ext ?_
  show D.map _ (D.map _ (D.map _ y)) = D.map _ (D.map _ y)
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← Functor.map_comp_apply]
  exact congrArg (fun g => D.map g y)
    (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))

/-- **Maps on a slice are pushed into the fibre over its vertex**, keeping the vertex. -/
theorem exists_collapsedPush [Quasicategory S] {q : V ⟶ S} (hq : IsCoCartesianFibration q)
    (v : D ⟶ S)
    (b : D ⟶ V) (hb : b ≫ q = v) (y : D _⦋0⦌) :
    ∃ β : overVertex y ⊗ Δ[1] ⟶ V,
      β ≫ q = overVertex.collapse y ≫ overVertex.forget y ≫ v ∧
      ι₀ ≫ β = overVertex.forget y ≫ b ∧
      (SSet.const (overVertex.idVertex y) : Δ[0] ⟶ overVertex y) ▷ Δ[1] ≫ β =
        SSet.const (b.app _ y) ∧
      (ι₁ ≫ β) ≫ q = SSet.const (v.app _ y) ∧
      (SSet.const (overVertex.idVertex y) : Δ[0] ⟶ overVertex y) ≫ ι₁ ≫ β =
        SSet.const (b.app _ y) ∧
      ∀ o, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const o) (𝟙 Δ[1]) ≫ β)) := by
  let pt : (Δ[0] : SSet.{u}) ⟶ overVertex y := SSet.const (overVertex.idVertex y)
  have : Mono pt := (NatTrans.mono_iff_mono_app _).2 fun d => (mono_iff_injective _).2
    fun a a' _ => stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)
  have hy : (overVertex.forget y).app _ (overVertex.idVertex y) = y :=
    overVertex.forget_idVertex y
  obtain ⟨β, hβq, hβpt, hβ₀, hβc⟩ := hq.exists_coCartesian_homotopy_of_mono pt
    (overVertex.forget y ≫ b) (overVertex.collapse y ≫ overVertex.forget y ≫ v)
    (SSet.const (b.app _ y))
    (by rw [← Category.assoc, ι₀_collapse, Category.id_comp, Category.assoc, hb])
    (by
      rw [reassoc_of% idVertex_collapse y, SSet.const_comp, SSet.const_comp]
      refine congrArg SSet.const ?_
      rw [NatTrans.comp_app_apply, hy]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hb _) y)
    (by rw [comp_const, SSet.const_comp, NatTrans.comp_app_apply, hy])
    fun k => by
      rw [comp_const, yonedaEquiv_const_one]
      exact isCoCartesianEdge_σ hq.1 _
  refine ⟨β, hβq, hβ₀, hβpt, ?_, ?_, hβc⟩
  · rw [Category.assoc, hβq, ← Category.assoc, ι₁_collapse, SSet.const_comp,
      NatTrans.comp_app_apply, hy]
  · rw [← ι₁_comp_assoc, hβpt, comp_const]

variable {q : V ⟶ NFin.{u}} [IsSymmetricMonoidal q] [Quasicategory D] {π : L ⟶ D}
  {P : L _⦋0⦌ → Prop} {h : L _⦋0⦌} (t₀ : D ⟶ E) (p : E ⟶ NFin.{u}) (b : D ⟶ V)

section Star

variable (x : SmallFamily.{u}) {i : Fin x.obj.obj.points.1} (hi : i ∈ x.obj.obj.points.2)
  (F : Star.{u} 2 ⊗ L ⟶ V) (hFq : F ≫ q = Star.{u} 2 ◁ π ≫ pointStar x hi ▷ D ≫ smallProj t₀ p)

/-- The families at `h`. -/
abbrev starAt (h : L _⦋0⦌) : Star.{u} 2 ⟶ V :=
  lift (𝟙 _) (SSet.const h) ≫ F

include hFq in
/-- **The family on the slice of the target** with given leaves, at the centre and its vertex. -/
theorem exists_collapsedStar (β₁ : overVertex (π.app _ h) ⟶ V)
    (hβq : β₁ ≫ q = SSet.const ((atStar D (Star.leaf 1) ≫ pointStar x hi ▷ D ≫ smallProj t₀ p).app _
      (π.app _ h)))
    (hβpt : (SSet.const (overVertex.idVertex _) : Δ[0] ⟶ overVertex (π.app _ h)) ≫ β₁ =
      SSet.const ((atStar L (Star.leaf 1) ≫ F).app _ h))
    (hray : ∀ j l, IsCoCartesianEdge q (F.app _ ((Star.rayEdge j).edge, L.σ 0 l))) :
    ∃ Gk : Star.{u} 2 ⊗ overVertex (π.app _ h) ⟶ V,
      Gk ≫ q = Star.{u} 2 ◁ SSet.const (π.app _ h) ≫ pointStar x hi ▷ D ≫ smallProj t₀ p ∧
      atStar _ (Star.leaf 0) ≫ Gk = lift (SSet.const (Star.leaf 0)) (SSet.const h) ≫ F ∧
      atStar _ (Star.leaf 1) ≫ Gk = β₁ ∧
      (∀ d (s : (Star.{u} 2).obj d),
        Gk.app d (s, (SSet.const (overVertex.idVertex _) :
          Star.{u} 2 ⟶ overVertex (π.app _ h)).app d s) = (starAt F h).app d s) ∧
      ∀ j o, IsCoCartesianEdge q
        (Gk.app _ ((Star.rayEdge j).edge, (overVertex (π.app _ h)).σ 0 o)) := by
  let O := overVertex (π.app _ h)
  let pt : (Δ[0] : SSet.{u}) ⟶ O := SSet.const (overVertex.idVertex _)
  let S₀ : Star.{u} 2 ⊗ D ⟶ NFin.{u} := pointStar x hi ▷ D ≫ smallProj t₀ p
  obtain ⟨Gk, hGkq, hGkl, hGkR, hGkr⟩ := exists_pointStar_extension x hi (q := q) t₀ p
    (Subcomplex.range pt) (SSet.const (π.app _ h) : O ⟶ D)
    ![lift (SSet.const (Star.leaf 0)) (SSet.const h) ≫ F, β₁] (fst _ _ ≫ starAt F h)
    (Fin.forall_fin_two.2 ⟨by
      change (lift (SSet.const (Star.leaf 0)) (SSet.const h) ≫ F) ≫ q = _
      rw [Category.assoc, hFq, lift_whiskerLeft_assoc, lift_whiskerLeft_assoc, SSet.const_comp,
        Category.id_comp], by
      refine hβq.trans ?_
      rw [lift_whiskerLeft_assoc, Category.id_comp,
        ← SSet.const_comp (π.app _ h)
          (atStar D (Star.leaf 1) ≫ pointStar x hi ▷ D ≫ smallProj t₀ p),
        comp_lift_assoc, comp_const, Category.comp_id]⟩)
    (by
      rw [Category.assoc, Category.assoc, hFq]
      ext d ⟨s, r⟩
      exact congrArg (fun z => S₀.app d (s, z)) (NatTrans.naturality_apply π _ h))
    (Fin.forall_fin_two.2 ⟨by
      change _ = _ ≫ lift (SSet.const (Star.leaf 0)) (SSet.const h) ≫ F
      rw [lift_fst_assoc, ← Category.assoc, ← Category.assoc, comp_lift, comp_lift, comp_const,
        comp_const, comp_const, Category.comp_id], by
      change _ = _ ≫ β₁
      rw [← cancel_epi (Subcomplex.toRange pt), lift_fst_assoc, SSet.const_comp, comp_const,
        ← Category.assoc, Subcomplex.toRange_ι, hβpt]
      refine congrArg SSet.const (congrArg (F.app _) (Prod.ext ?_ ?_))
      · exact (InfinityCat.const_app_vertex (X := L) (Star.leaf.{u} (1 : Fin 2)) h).symm
      · exact InfinityCat.const_app_vertex (X := Star.{u} 2) h (Star.leaf 1)⟩)
    (fun j r => by
      refine (congrArg (IsCoCartesianEdge q) ?_).mpr (hray j h)
      change F.app _ ((Star.rayEdge j).edge, (SSet.const h : Star.{u} 2 ⟶ L).app _ _) = _
      rw [const_app_one])
  refine ⟨Gk, hGkq, hGkl 0, hGkl 1, fun d s => ?_, hGkr⟩
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app hGkR d)
    ((s, ⟨_, ⟨stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0), rfl⟩⟩) :
      (Star.{u} 2 ⊗ (Subcomplex.range pt : SSet.{u})).obj d) :)

include hFq in
/-- **A cylinder at the centre pushed to one on the slice of the target.**  The later time enters
only through its values at the start and at the end. -/
theorem exists_pushedCentre {K : SSet.{u}} (sc : K ⊗ Δ[1] ⟶ L)
    (col : K ⊗ Δ[1] ⟶ overVertex (π.app _ h)) (hsc₁ : ι₁ ≫ sc = SSet.const h)
    (hcol₁ : ι₁ ≫ col = SSet.const (overVertex.idVertex _))
    (hscπ : sc ≫ π = col ≫ overVertex.forget _)
    (lt : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ K ⊗ Δ[1]) (hlt₀ : ι₀ ≫ lt = 𝟙 _)
    (hlt₁ : ι₁ ≫ lt = fst _ _ ≫ ι₁) (hlt₁' : (ι₁ : K ⟶ _) ▷ Δ[1] ≫ lt = fst _ _ ≫ ι₁)
    (hcollatest : col ▷ Δ[1] ≫ overVertex.collapse _ = lt ≫ col)
    (β : overVertex (π.app _ h) ⊗ Δ[1] ⟶ V)
    (hβq : β ≫ q = overVertex.collapse _ ≫ overVertex.forget _ ≫
      atStar D (Star.leaf 1) ≫ pointStar x hi ▷ D ≫ smallProj t₀ p)
    (hβ₀ : ι₀ ≫ β = overVertex.forget _ ≫ b)
    (hβpt : (SSet.const (overVertex.idVertex _) : Δ[0] ⟶ overVertex (π.app _ h)) ▷ Δ[1] ≫ β =
      SSet.const (b.app _ (π.app _ h)))
    (hβc : ∀ o, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const o) (𝟙 Δ[1]) ≫ β)))
    (hFM : atStar L (Star.leaf 1) ≫ F = π ≫ b)
    (hFA : ∀ l : L _⦋1⦌, IsCoCartesianEdge q ((atStar L (Star.leaf 0) ≫ F).app _ l))
    (hray : ∀ j l, IsCoCartesianEdge q (F.app _ ((Star.rayEdge j).edge, L.σ 0 l)))
    (Gk : Star.{u} 2 ⊗ overVertex (π.app _ h) ⟶ V)
    (hGkq : Gk ≫ q = Star.{u} 2 ◁ SSet.const (π.app _ h) ≫ pointStar x hi ▷ D ≫ smallProj t₀ p)
    (hGk₀ : atStar _ (Star.leaf 0) ≫ Gk = lift (SSet.const (Star.leaf 0)) (SSet.const h) ≫ F)
    (hGk₁ : atStar _ (Star.leaf 1) ≫ Gk = ι₁ ≫ β)
    (hGkh : ∀ d (s : (Star.{u} 2).obj d),
      Gk.app d (s, (SSet.const (overVertex.idVertex _) :
        Star.{u} 2 ⟶ overVertex (π.app _ h)).app d s) = (starAt F h).app d s)
    (hGkr : ∀ j o, IsCoCartesianEdge q
      (Gk.app _ ((Star.rayEdge j).edge, (overVertex (π.app _ h)).σ 0 o))) :
    ∃ gC : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ V,
      ι₀ ≫ gC = sc ≫ atStar L (Star.centre 2) ≫ F ∧
      ι₁ ▷ Δ[1] ≫ gC = SSet.const ((atStar L (Star.centre 2) ≫ F).app _ h) ∧
      ι₁ ≫ gC = col ≫ atStar _ (Star.centre 2) ≫ Gk ∧
      ∀ c, IsCoCartesianEdge q
        (SSet.yonedaEquiv (lift (SSet.const c) (𝟙 Δ[1]) ≫ ι₀ ▷ Δ[1] ≫ gC)) := by
  classical
  let S₀ : Star.{u} 2 ⊗ D ⟶ NFin.{u} := pointStar x hi ▷ D ≫ smallProj t₀ p
  -- the prescribed part: the start, the end over the module, and the final end
  let A₁ : ((K ⊗ Δ[1]) ⊗ Δ[1]).Subcomplex :=
    Subcomplex.range ι₀ ⊔ Subcomplex.range ((ι₁ : K ⟶ _) ▷ Δ[1])
  let A₂ : ((K ⊗ Δ[1]) ⊗ Δ[1]).Subcomplex := Subcomplex.range ι₁
  let F₁ : ((K ⊗ Δ[1]) ⊗ Δ[1]) ⊗ Star.{u} 2 ⟶ V :=
    (β_ _ _).hom ≫ Star.{u} 2 ◁ (lt ≫ sc) ≫ F
  let F₂ : ((K ⊗ Δ[1]) ⊗ Δ[1]) ⊗ Star.{u} 2 ⟶ V :=
    (β_ _ _).hom ≫ Star.{u} 2 ◁ (fst _ _ ≫ col) ≫ Gk
  have hend₁ : (ι₁ : K ⟶ _) ▷ Δ[1] ≫ lt ≫ sc = SSet.const h := by
    rw [reassoc_of% hlt₁',
      hsc₁, comp_const]
  have hend₂ : (ι₁ : K ⊗ Δ[1] ⟶ _) ≫ lt ≫ sc = SSet.const h := by
    rw [reassoc_of% hlt₁,
      hsc₁, comp_const]
  have hlatest₁ : ∀ {d} (k : K.obj d) (r : (Δ[1] : SSet.{u}).obj d),
      sc.app d (lt.app d ((ι₁ : K ⟶ _).app d k, r)) =
        L.map (SimplexCategory.const d.unop ⦋0⦌ 0).op h := fun {d} k r =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hend₁ d) ((k, r) : (K ⊗ Δ[1]).obj d)
  have hlatest₂ : ∀ {d} (a : (K ⊗ Δ[1]).obj d),
      sc.app d (lt.app d ((ι₁ : K ⊗ Δ[1] ⟶ _).app d a)) =
        L.map (SimplexCategory.const d.unop ⦋0⦌ 0).op h := fun {d} a =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hend₂ d) a
  let cst : ∀ d : SimplexCategoryᵒᵖ, Fin 2 → (Star.{u} 2).obj d := fun d j =>
    (Star.{u} 2).map (SimplexCategory.const d.unop ⦋0⦌ 0).op (Star.leaf j)
  have hM' : ∀ d (l : L.obj d), F.app d (cst d 1, l) = b.app d (π.app d l) := fun d l =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hFM d) l
  have hK₀ : ∀ d (o : (overVertex (π.app _ h)).obj d), Gk.app d (cst d 0, o) =
      F.app d (cst d 0, L.map (SimplexCategory.const d.unop ⦋0⦌ 0).op h) := fun d o =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hGk₀ d) o
  have hK₁ : ∀ d (o : (overVertex (π.app _ h)).obj d), Gk.app d (cst d 1, o) =
      β.app d ((ι₁ : overVertex (π.app _ h) ⟶ _).app d o) := fun d o =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hGk₁ d) o
  have hβ₀' : ∀ d (o : (overVertex (π.app _ h)).obj d),
      β.app d ((ι₀ : overVertex (π.app _ h) ⟶ _).app d o) =
        b.app d ((overVertex.forget _).app d o) := fun d o =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hβ₀ d) o
  have hstart : ∀ d (a : (K ⊗ Δ[1]).obj d),
      b.app d (π.app d (sc.app d (lt.app d ((ι₀ : K ⊗ Δ[1] ⟶ _).app d a)))) =
        b.app d ((overVertex.forget _).app d (col.app d a)) := fun d a =>
    congrArg (fun l => b.app d l) ((congrArg (fun l => π.app d (sc.app d l))
      (ConcreteCategory.congr_hom (NatTrans.congr_app hlt₀ d) a)).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hscπ d) a))
  have hβend : ∀ d (k : K.obj d) (r : (Δ[1] : SSet.{u}).obj d),
      β.app d (col.app d ((ι₁ : K ⟶ _).app d k), r) =
        b.app d (D.map (SimplexCategory.const d.unop ⦋0⦌ 0).op (π.app _ h)) := fun d k r => by
    have e : ((ι₁ : K ⟶ _) ≫ col) ▷ Δ[1] ≫ β = SSet.const (b.app _ (π.app _ h)) := by
      rw [hcol₁, ← comp_const (Y := (Δ[0] : SSet.{u})) (stdSimplex.isTerminalObj₀.from K)
        (overVertex.idVertex (π.app _ h)), comp_whiskerRight_assoc, hβpt, comp_const]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app e d) ((k, r) : (K ⊗ Δ[1]).obj d)).trans
      (NatTrans.naturality_apply b _ _).symm
  have hcol₁' : ∀ d (k : K.obj d), col.app d ((ι₁ : K ⟶ _).app d k) =
      (overVertex (π.app _ h)).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
        (overVertex.idVertex (π.app _ h)) := fun d k =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hcol₁ d) k
  have hGkh' : ∀ d (s : (Star.{u} 2).obj d),
      Gk.app d (s, (overVertex (π.app _ h)).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
        (overVertex.idVertex (π.app _ h))) =
          F.app d (s, L.map (SimplexCategory.const d.unop ⦋0⦌ 0).op h) := hGkh
  have hGkq' : ∀ d (s : (Star.{u} 2).obj d) (o : (overVertex (π.app _ h)).obj d),
      q.app d (Gk.app d (s, o)) =
        S₀.app d (s, D.map (SimplexCategory.const d.unop ⦋0⦌ 0).op (π.app _ h)) := fun d s o =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hGkq d)
      ((s, o) : (Star.{u} 2 ⊗ overVertex (π.app _ h)).obj d)
  have hFq' : ∀ d (s : (Star.{u} 2).obj d) (l : L.obj d),
      q.app d (F.app d (s, l)) = S₀.app d (s, π.app d l) := fun d s l =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hFq d) ((s, l) : (Star.{u} 2 ⊗ L).obj d)
  obtain ⟨g, hg₁, hg₂⟩ := Subcomplex.exists_glue_tensor A₁ A₂ F₁ F₂ fun d z h₁ h₂ s => by
    obtain ⟨a, rfl⟩ := h₂
    rcases h₁ with ⟨c, hc⟩ | ⟨⟨k, r⟩, hc⟩
    · have := congrArg (fun v => stdSimplex.asOrderHom v.2 0) hc
      exact absurd this (show (0 : Fin 2) ≠ 1 by decide)
    · obtain rfl : a = (ι₁ : K ⟶ _).app d k := (congrArg Prod.fst hc :).symm
      change F.app d (s, sc.app d (lt.app d ((ι₁ : K ⊗ Δ[1] ⟶ _).app d
        ((ι₁ : K ⟶ _).app d k)))) = Gk.app d (s, col.app d ((ι₁ : K ⟶ _).app d k))
      rw [hlatest₂, hcol₁' d k]
      exact (hGkh' d s).symm
  obtain ⟨G, hGq, hGl, hGA, hGray⟩ := exists_pointStar_extension x hi (q := q) t₀ p (A₁ ⊔ A₂)
    (lt ≫ sc ≫ π) ![lt ≫ sc ≫ atStar L (Star.leaf 0) ≫ F, col ▷ Δ[1] ≫ β]
    ((β_ _ _).hom ≫ g)
    (Fin.forall_fin_two.2 ⟨by
      change (lt ≫ sc ≫ atStar L (Star.leaf 0) ≫ F) ≫ q = _
      simp only [Category.assoc]
      rw [hFq]
      ext d a
      rfl, by
      change (col ▷ Δ[1] ≫ β) ≫ q = _
      rw [Category.assoc, hβq, reassoc_of% hcollatest, hscπ]
      ext d a
      rfl⟩)
    (by
      ext d ⟨s, ⟨z, hz⟩⟩
      change q.app d (g.app d (⟨z, hz⟩, s)) =
        S₀.app d (s, π.app d (sc.app d (lt.app d z)))
      by_cases h₁ : z ∈ A₁.obj d
      · rw [hg₁ d z hz s h₁]
        exact hFq' d s (sc.app d (lt.app d z))
      · have h₂ : z ∈ A₂.obj d := hz.resolve_left h₁
        rw [hg₂ d z hz s h₂]
        obtain ⟨a, rfl⟩ := h₂
        change q.app d (Gk.app d (s, col.app d a)) = _
        rw [hlatest₂ a, NatTrans.naturality_apply π]
        exact hGkq' d s (col.app d a))
    (Fin.forall_fin_two.2 ⟨by
      ext d ⟨z, hz⟩
      change g.app d (⟨z, hz⟩, cst d 0) = F.app d (cst d 0, sc.app d (lt.app d z))
      by_cases h₁ : z ∈ A₁.obj d
      · exact (hg₁ d z hz _ h₁).trans rfl
      · have h₂ : z ∈ A₂.obj d := hz.resolve_left h₁
        rw [hg₂ d z hz _ h₂]
        obtain ⟨a, rfl⟩ := h₂
        exact (hK₀ d _).trans (congrArg (fun l => F.app d (cst d 0, l)) (hlatest₂ a)).symm, by
      ext d ⟨z, hz⟩
      change g.app d (⟨z, hz⟩, cst d 1) = β.app d (col.app d z.1, z.2)
      by_cases h₁ : z ∈ A₁.obj d
      · rw [hg₁ d z hz _ h₁]
        refine (hM' d (sc.app d (lt.app d z))).trans ?_
        rcases h₁ with ⟨a, rfl⟩ | ⟨⟨k, r⟩, rfl⟩
        · exact (hstart d a).trans (hβ₀' d (col.app d a)).symm
        · refine Eq.trans ?_ (hβend d k r).symm
          exact congrArg (fun l => b.app d l)
            ((congrArg (fun l => π.app d l) (hlatest₁ k r)).trans
              (NatTrans.naturality_apply π _ h))
      · have h₂ : z ∈ A₂.obj d := hz.resolve_left h₁
        rw [hg₂ d z hz _ h₂]
        obtain ⟨a, rfl⟩ := h₂
        exact hK₁ d (col.app d a)⟩)
    (fun j r => by
      obtain ⟨z, hz⟩ := r
      have hσ : ((K ⊗ Δ[1]) ⊗ Δ[1]).σ 0 z ∈ (A₁ ⊔ A₂ : Subcomplex _).obj (op ⦋1⦌) :=
        (A₁ ⊔ A₂ : Subcomplex _).map _ hz
      let e := (Star.rayEdge.{u} j).edge
      change IsCoCartesianEdge q (g.app (op ⦋1⦌) (⟨((K ⊗ Δ[1]) ⊗ Δ[1]).σ 0 z, hσ⟩, e))
      by_cases h₁ : z ∈ A₁.obj _
      · rw [hg₁ (op ⦋1⦌) _ hσ e (A₁.map _ h₁)]
        change IsCoCartesianEdge q
          (F.app (op ⦋1⦌) (e, (lt ≫ sc).app (op ⦋1⦌) (((K ⊗ Δ[1]) ⊗ Δ[1]).σ 0 z)))
        rw [σ_naturality_apply (lt ≫ sc) 0 z]
        exact hray j _
      · rw [hg₂ (op ⦋1⦌) _ hσ e (A₂.map _ (hz.resolve_left h₁))]
        change IsCoCartesianEdge q
          (Gk.app (op ⦋1⦌) (e, (fst _ _ ≫ col).app (op ⦋1⦌) (((K ⊗ Δ[1]) ⊗ Δ[1]).σ 0 z)))
        rw [σ_naturality_apply (fst _ _ ≫ col) 0 z]
        exact hGkr j _)
  have hval₁ : ∀ d z (_ : z ∈ A₁.obj d) (s : (Star.{u} 2).obj d),
      G.app d (s, z) = F.app d (s, sc.app d (lt.app d z)) := fun d z hz s =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app hGA d) ((s, ⟨z, Or.inl hz⟩) :
      (Star.{u} 2 ⊗ ((A₁ ⊔ A₂ : Subcomplex _) : SSet.{u})).obj d) :).trans (hg₁ d z _ s hz)
  refine ⟨atStar _ (Star.centre 2) ≫ G, ?_, ?_, ?_, fun c => ?_⟩
  · ext d a
    refine (hval₁ d _ (Or.inl ⟨a, rfl⟩) _).trans ?_
    exact congrArg (fun z => (atStar L (Star.centre 2) ≫ F).app d (sc.app d z))
      (ConcreteCategory.congr_hom (NatTrans.congr_app hlt₀ d) a)
  · ext d ⟨k, r⟩
    refine (hval₁ d _ (Or.inr ⟨(k, r), rfl⟩) _).trans ?_
    exact (congrArg ((atStar L (Star.centre 2) ≫ F).app d) (hlatest₁ k r)).trans
      (NatTrans.naturality_apply (atStar L (Star.centre 2) ≫ F) _ h)
  · ext d a
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hGA d)
      (((SSet.const (Star.centre 2) : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ _).app d
        ((ι₁ : K ⊗ Δ[1] ⟶ _).app d a), ⟨(ι₁ : K ⊗ Δ[1] ⟶ _).app d a, Or.inr ⟨a, rfl⟩⟩) :
        (Star.{u} 2 ⊗ ((A₁ ⊔ A₂ : Subcomplex _) : SSet.{u})).obj d) :).trans ?_
    exact hg₂ d _ _ _ ⟨a, rfl⟩
  rw [← Category.assoc _ (ι₀ ▷ Δ[1]), SSet.yonedaEquiv_comp]
  generalize he : SSet.yonedaEquiv (lift (SSet.const c) (𝟙 Δ[1]) ≫
    (ι₀ : K ⟶ K ⊗ Δ[1]) ▷ Δ[1]) = e
  refine (congrArg (IsCoCartesianEdge q) (congrArg (G.app _)
    (Prod.ext (const_app_one (Star.centre.{u} 2) e) rfl))).mpr
      (isCoCartesianEdge_pointStar_centre x hi t₀ p (lt ≫ sc ≫ π) G hGq hGray e
        (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
  · refine (congrArg (IsCoCartesianEdge q) ?_).mpr (hFA (sc.app _ (lt.app _ e)))
    exact (congrArg (G.app _) (Prod.ext (const_app_one (Star.leaf.{u} (0 : Fin 2)) e).symm
      rfl)).trans (ConcreteCategory.congr_hom (NatTrans.congr_app (hGl 0) _) e)
  · refine (congrArg (IsCoCartesianEdge q) ?_).mpr (hβc (col.app _ ((ι₀ : K ⟶ _).app _ c)))
    refine ((congrArg (G.app _) (Prod.ext (const_app_one (Star.leaf.{u} (1 : Fin 2)) e).symm
      rfl)).trans (ConcreteCategory.congr_hom (NatTrans.congr_app (hGl 1) _) e)).trans ?_
    subst he
    exact (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
      (SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun r =>
        congrArg (fun z => β.app d (z, r)) (NatTrans.naturality_apply (ι₀ ≫ col) _ c)))

include hFq in
/-- **The centre of a family on a star is extended** from a cofinal part. -/
theorem isExtendedAt_starFamily [Quasicategory V] (hFM : atStar L (Star.leaf 1) ≫ F = π ≫ b)
    (hb : b ≫ q = atStar D (Star.leaf 1) ≫ pointStar x hi ▷ D ≫ smallProj t₀ p)
    (hFA : ∀ l : L _⦋1⦌, IsCoCartesianEdge q ((atStar L (Star.leaf 0) ≫ F).app _ l))
    (hray : ∀ j l, IsCoCartesianEdge q (F.app _ ((Star.rayEdge j).edge, L.σ 0 l)))
    (hj : SSet.IsCofinal (toTargetSlice π P h)) :
    IsExtendedAt P (atStar L (Star.centre 2) ≫ F) h := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have hq := IsSymmetricMonoidal.isCoCartesianFibration (p := q)
  have := hq.1
  let S₀ : Star.{u} 2 ⊗ D ⟶ NFin.{u} := pointStar x hi ▷ D ≫ smallProj t₀ p
  obtain ⟨β, hβq, hβ₀, hβpt, hβ₁q, hβ₁pt, hβc⟩ := exists_collapsedPush hq _ b hb (π.app _ h)
  have hM : (atStar L (Star.leaf 1) ≫ F).app _ h = b.app _ (π.app _ h) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hFM _) h
  obtain ⟨Gk, hGkq, hGk₀, hGk₁, hGkh, hGkr⟩ := exists_collapsedStar t₀ p x hi F hFq (ι₁ ≫ β)
    hβ₁q (by rw [hβ₁pt, hM]) hray
  have hcol₁ : (ι₁ : (slice P h : SSet.{u}) ⟶ _) ≫ collapsedSlice π P h =
      SSet.const (overVertex.idVertex _) := by
    rw [collapsedSlice, ι₁_comp_assoc, ι₁_collapse, comp_const]
  have hcollatest : collapsedSlice π P h ▷ Δ[1] ≫ overVertex.collapse _ =
      latest _ ≫ collapsedSlice π P h := by
    rw [collapsedSlice, comp_whiskerRight, Category.assoc, collapse_collapse,
      reassoc_of% whiskerRight_latest (toTargetSlice π P h)]
  obtain ⟨gC, hgC₀, hgC₁, hgCr, hcomp⟩ := exists_pushedCentre t₀ p b x hi F hFq (sliceCylinder P h)
    (collapsedSlice π P h) (KanExtensions.ι₁_sliceCylinder P h) hcol₁
    (collapsedSlice_forget π P h).symm (latest _) (ι₀_latest _) (ι₁_latest _)
    (ι₁_whiskerRight_latest _) hcollatest β hβq hβ₀ hβpt hβc hFM hFA hray Gk hGkq hGk₀
    hGk₁ hGkh hGkr
  let k : overVertex (π.app _ h) ⟶ V := atStar _ (Star.centre 2) ≫ Gk
  have hk₁ : k.app _ (overVertex.idVertex _) = (atStar L (Star.centre 2) ≫ F).app _ h := by
    let c := Star.centre.{u} 2
    let o := overVertex.idVertex (π.app _ h)
    refine Eq.trans ?_ ((hGkh _ c).trans ?_)
    · exact congrArg (fun z => Gk.app (op ⦋0⦌) z) (Prod.ext
        (InfinityCat.const_app_vertex c o) (InfinityCat.const_app_vertex o c).symm)
    · exact congrArg (fun z => F.app (op ⦋0⦌) z) (Prod.ext
        (InfinityCat.const_app_vertex c h).symm (InfinityCat.const_app_vertex h c))
  refine isColimitCylinder_of_pushed q gC (fst _ _ ≫ ι₁ ≫ gC) hgC₀ hgC₁ (fun c => ?_) ?_
    (by rw [ι₀_fst_assoc]) ?_ (fun c => ?_) ?_
  · exact hcomp c
  · have e : (sliceCylinder P h ≫ atStar L (Star.centre 2) ≫ F) ≫ q =
        sliceCylinder P h ≫ π ≫ atStar D (Star.centre 2) ≫ S₀ := by
      simp only [Category.assoc, hFq]
      ext d a
      rfl
    rw [e]
    have hbase : IsExtendedAt P (π ≫ atStar D (Star.centre 2) ≫ S₀) h := isExtendedAt_comp hj _
    refine (congrArg (SSet.IsColimitCylinder _) ?_).mp hbase
    have hval : π ≫ atStar D (Star.centre 2) ≫ S₀ = (atStar L (Star.centre 2) ≫ F) ≫ q := by
      rw [Category.assoc, hFq]
      ext d a
      rfl
    rw [hval]
    rfl
  · rw [whiskerRight_fst_assoc, hgCr, ← Category.assoc ι₁, hcol₁, SSet.const_comp, comp_const, hk₁]
  · rw [lift_fst_assoc, SSet.const_comp]
    exact (congrArg V.IsInvertibleEdge (yonedaEquiv_const_one _)).mpr
      ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩
  · rw [ι₁_fst_assoc, hgCr]
    exact (congrArg (SSet.IsColimitCylinder _) hk₁).mp (isColimitCylinder_collapse hj k)

end Star

/-- **Actions on lines and stars are extended** from a cofinal part, at every small family. -/
theorem isExtendedAt_starAction [Quasicategory V]
    (hb : b ≫ q = lift (SSet.const (nerveEquiv.symm smallModule)) (𝟙 D) ≫ smallProj t₀ p)
    (hj : SSet.IsCofinal (toTargetSlice π P h))
    (f : (starPart.{u} : SSet.{u}) ⊗ L ⟶ V)
    (hfq : f ≫ q = starPart.ι ▷ L ≫ smallProj (π ≫ t₀) p) (hf : IsStarAction q (π ≫ b) f)
    (w : (starPart.{u} : SSet.{u}) _⦋0⦌) :
    IsExtendedAt P (lift (SSet.const w) (𝟙 L) ≫ f) h := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have := (IsSymmetricMonoidal.isCoCartesianFibration (p := q)).1
  obtain ⟨x, rfl⟩ : ∃ x, w = starVertex x :=
    ⟨nerveEquiv w.1, Subtype.ext (nerveEquiv.symm_apply_apply w.1).symm⟩
  by_cases ha : IsAlgebraFamily x.obj
  · refine isExtendedAt_of_coCartesian q hj
      (lift (SSet.const (nerveEquiv.symm x)) (𝟙 D) ≫ smallProj t₀ p) _ ?_ fun l => ?_
    · rw [Category.assoc, hfq]
      ext d l
      rfl
    · refine (congrArg (IsCoCartesianEdge q) (congrArg (f.app _) (Prod.ext ?_ rfl))).mpr
        (hf.line x ha l)
      exact const_app_one (starVertex x) l
  by_cases hm : x = smallModule
  · subst hm
    rw [hf.module]
    exact isExtendedAt_comp hj b
  let x' : {x : SmallFamily.{u} // IsMixed x} := ⟨x, ha, hm⟩
  let hi := x'.2.exists_point.choose_spec
  have hFat : ∀ (s : (Star.{u} 2) _⦋0⦌) (z : SmallFamily.{u}),
      (pointStar x hi).app _ s = nerveEquiv.symm z →
        atStar L s ≫ toStarPart x' ▷ L ≫ f = lift (SSet.const (starVertex z)) (𝟙 L) ≫ f :=
    fun s z hs => by
      rw [lift_whiskerRight_assoc, SSet.const_comp,
        show (toStarPart x').app _ s = starVertex z from Subtype.ext hs]
  rw [← hFat _ _ (pointStar_centre x hi)]
  refine isExtendedAt_starFamily t₀ p b x hi (toStarPart x' ▷ L ≫ f) ?_ ?_ ?_ (fun l => ?_)
    (fun j l => hf.ray x' j l) hj
  · ext d ⟨s, l⟩
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hfq d)
      (((toStarPart x').app d s, l) : ((starPart : SSet.{u}) ⊗ L).obj d) :)
  · rw [hFat _ _ (pointStar_leaf x hi 1)]
    exact hf.module
  · rw [hb, lift_whiskerRight_assoc, SSet.const_comp, pointStar_leaf]
    rfl
  · rw [hFat _ _ (pointStar_leaf x hi 0)]
    refine (congrArg (IsCoCartesianEdge q) (congrArg (f.app _) (Prod.ext ?_ rfl))).mpr
      (hf.line _ (isAlgebraFamily_dropModules _) l)
    exact const_app_one (starVertex _) l

end FieldTheoryResults.DefectTriple

end
