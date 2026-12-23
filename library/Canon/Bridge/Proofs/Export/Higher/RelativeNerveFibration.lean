import Canon.InfinityCat.CoCartesian
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.RelativeNerve
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SpecialHorn
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeNerve.Quasicategory
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeNerve.Fibre

/-!
# The projection of a relative nerve to the nerve of its base

The older part of the library proves that the relative nerve of a diagram of quasicategories is a
quasicategory for index categories in the lowest universe.  A horn over a given chain of the index
category is the image of a horn in the relative nerve of the diagram restricted to that chain,
whose index category is a finite ordinal, so the lifting properties hold over any small category:
the projection is an inner fibration and a coCartesian fibration.

## Main results

* `Export.RelativeNerve.isCoCartesianFibration_baseMap`
* `Export.RelativeNerve.quasicategory_relativeNerve`
-/

open CategoryTheory Simplicial Opposite SSet

universe u

namespace Export.RelativeNerve

open Canon (relativeNerve)
open Canon.RelativeNerve (Simplex IsCocartesianEdge points mapNat vertexMap)

section Pullback

variable {I : Type u} [Category.{u} I] {D : Type*} [Category D]

/-- A simplex of the relative nerve of a restricted diagram as one of that of the diagram. -/
def pullSimplex (G : D ⥤ I) {F : I ⥤ SSet.{u}} {m : ℕ} (s : Simplex (G ⋙ F) m) : Simplex F m where
  base := s.base ⋙ G
  fibre := s.fibre
  compat := s.compat

/-- Two simplices over one chain of a restricted index category with the same image are equal. -/
theorem pullSimplex_injective (G : D ⥤ I) {F : I ⥤ SSet.{u}} {m : ℕ} {s t : Simplex (G ⋙ F) m}
    (hb : s.base = t.base) (h : pullSimplex G s = pullSimplex G t) : s = t := by
  obtain ⟨b, f, hf⟩ := s
  obtain ⟨b', f', hf'⟩ := t
  obtain rfl : b = b' := hb
  simp only [pullSimplex, Simplex.mk.injEq, heq_eq_eq, true_and] at h
  subst h
  rfl

end Pullback

variable {I : Type u} [Category.{u} I] {F : I ⥤ SSet.{u}}

variable (F) in
/-- The projection of the relative nerve to the nerve of the index category. -/
def baseMap : relativeNerve F ⟶ nerve I where
  app _ := ↾fun s ↦ s.base
  naturality _ _ _ := rfl

/-- The relative nerve along a chain, as part of that of the whole diagram. -/
def pullHom {n : ℕ} (v : ComposableArrows I n) : relativeNerve (v ⋙ F) ⟶ relativeNerve F where
  app _ := ↾fun s ↦ pullSimplex v s
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

/-- A simplex over a reindexed chain comes from the relative nerve along that chain. -/
theorem exists_pullSimplex {n m : ℕ} (v : ComposableArrows I n) (g : Fin (m + 1) →o Fin (n + 1))
    (x : Simplex F m) (h : x.base = v.whiskerLeft g.monotone.functor) :
    ∃ s : Simplex (v ⋙ F) m, s.base = g.monotone.functor ∧ pullSimplex v s = x := by
  obtain ⟨b, fib, hc⟩ := x
  dsimp only at h
  subst h
  exact ⟨⟨g.monotone.functor, fib, hc⟩, rfl, rfl⟩

/-- The diagram of points on a finite ordinal, at its tautological chain. -/
def pointsChain (n : ℕ) : Simplex (points.{u} (Fin (n + 1))) n where
  base := 𝟭 _
  fibre _ := PUnit.unit
  compat _ _ _ := rfl

/-- The unique map of a diagram on a finite ordinal to the diagram of points. -/
def toPoints {n : ℕ} (G : Fin (n + 1) ⥤ SSet.{u}) : G ⟶ points.{u} (Fin (n + 1)) where
  app _ := { app := fun _ ↦ ↾fun _ ↦ PUnit.unit }

/-- A map to the relative nerve over a chain comes from the relative nerve along the chain, over
the tautological chain there. -/
theorem exists_lift_pullHom {n : ℕ} {A : (Δ[n] : SSet.{u}).Subcomplex} (v : ComposableArrows I n)
    (f : (A : SSet.{u}) ⟶ relativeNerve F)
    (hf : f ≫ baseMap F = A.ι ≫ yonedaEquiv.symm (show (nerve I) _⦋n⦌ from v)) :
    ∃ f' : (A : SSet.{u}) ⟶ relativeNerve (v ⋙ F), f' ≫ pullHom v = f ∧
      ∀ {m} (w : (A : SSet.{u}).obj m),
        (mapNat (toPoints (v ⋙ F))).app m (f'.app m w) = (pointsChain n).pull (vertexMap w) := by
  have hb : ∀ {m} (w : (A : SSet.{u}).obj m),
      (f.app m w).base = v.whiskerLeft (vertexMap w).toOrderHom.monotone.functor := fun {m} w ↦ by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hf m) w).trans ?_
    show (yonedaEquiv.symm (show (nerve I) _⦋n⦌ from v)).app m w.1 = _
    refine Eq.trans (congrArg _ (Equiv.symm_apply_apply stdSimplex.objEquiv w.1).symm) ?_
    exact yonedaEquiv_symm_app_objEquiv_symm ..
  choose s hs hs' using fun (m : SimplexCategoryᵒᵖ) (w : (A : SSet.{u}).obj m) ↦
    exists_pullSimplex v (vertexMap w).toOrderHom (f.app m w) (hb w)
  refine ⟨{ app := fun m ↦ ↾s m
            naturality := fun m m' u ↦ ConcreteCategory.hom_ext _ _ fun w ↦
              pullSimplex_injective v ?_ ?_ }, ?_, fun {m} w ↦ ?_⟩
  · show (s m' ((A : SSet.{u}).map u w)).base = ((s m w).pull u.unop).base
    rw [hs]
    show _ = (s m w).base.whiskerLeft u.unop.toOrderHom.monotone.functor
    rw [hs]
    rfl
  · show pullSimplex v (s m' ((A : SSet.{u}).map u w)) = _
    rw [hs']
    refine (NatTrans.naturality_apply f u w).trans ?_
    rw [← hs' m w]
    exact (NatTrans.naturality_apply (pullHom v) u (s m w)).symm
  · exact NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun w ↦ hs' m w)
  · exact Simplex.ext (hs m w) (Function.hfunext rfl fun j j' hj ↦ by
      cases eq_of_heq hj
      exact Subsingleton.helim (α := PUnit) (β := PUnit) rfl _ _)

/-- A map to the relative nerve along a chain over the tautological chain maps to the chain. -/
theorem pullHom_baseMap {n : ℕ} (v : ComposableArrows I n)
    (z : (Δ[n] : SSet.{u}) ⟶ relativeNerve (v ⋙ F))
    (hz : z ≫ mapNat (toPoints (v ⋙ F)) =
      yonedaEquiv.symm (show (relativeNerve (points.{u} (Fin (n + 1)))) _⦋n⦌ from pointsChain n)) :
    (z ≫ pullHom v) ≫ baseMap F = yonedaEquiv.symm (show (nerve I) _⦋n⦌ from v) := by
  refine yonedaEquiv.injective ?_
  rw [Equiv.apply_symm_apply]
  have h : (yonedaEquiv z).base = 𝟭 _ := by
    have h' := congrArg yonedaEquiv hz
    rw [Equiv.apply_symm_apply, yonedaEquiv_comp] at h'
    exact congrArg Simplex.base h'
  show (yonedaEquiv z).base ⋙ v = v
  rw [h]
  exact Functor.id_comp v

variable (hF : ∀ i, SSet.Quasicategory (F.obj i))
include hF

/-- The projection of the relative nerve of a diagram of quasicategories is an inner fibration. -/
theorem innerFibration_baseMap : SSet.InnerFibration (baseMap F) := by
  refine ⟨?_⟩
  rintro _ _ _ ⟨i, h₀, hn⟩
  constructor
  intro f t sq
  rename_i n
  let v : ComposableArrows I (n + 2) := yonedaEquiv t
  have hv : yonedaEquiv.symm (show (nerve I) _⦋n + 2⦌ from v) = t := Equiv.symm_apply_apply _ _
  obtain ⟨f', hf', hf''⟩ := exists_lift_pullHom v f (sq.w.trans (by rw [hv]))
  have := Canon.RelativeNerve.innerFibrations_mapNat (toPoints (v ⋙ F)) fun c ↦ by
    have := (quasicategory_iff_of_isTerminal ((toPoints (v ⋙ F)).app c)
      Canon.RelativeNerve.isTerminalPoint).1 (hF (v.obj c))
    exact this.mem
  have hl := this _ (horn_ι_mem_innerHornInclusions h₀ hn)
  have sq' : CommSq f' Λ[n + 2, i].ι (mapNat (toPoints (v ⋙ F)))
      (yonedaEquiv.symm (show (relativeNerve (points.{u} (Fin (n + 3)))) _⦋n + 2⦌ from
        pointsChain (n + 2))) := ⟨by
    refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun w ↦ ?_)
    refine (hf'' w).trans (Eq.symm ?_)
    show (yonedaEquiv.symm (show (relativeNerve (points.{u} (Fin (n + 3)))) _⦋n + 2⦌ from
      pointsChain (n + 2))).app m w.1 = _
    refine Eq.trans (congrArg _ (Equiv.symm_apply_apply stdSimplex.objEquiv w.1).symm) ?_
    exact yonedaEquiv_symm_app_objEquiv_symm ..⟩
  refine ⟨⟨⟨sq'.lift ≫ pullHom v, ?_, ?_⟩⟩⟩
  · rw [← Category.assoc, sq'.fac_left, hf']
  · rw [pullHom_baseMap v _ sq'.fac_right, hv]

/-- The relative nerve of a diagram of quasicategories is a quasicategory. -/
theorem quasicategory_relativeNerve : SSet.Quasicategory (relativeNerve F) :=
  have := innerFibration_baseMap hF
  SSet.quasicategory_of_innerFibration (baseMap F)

/-- An edge whose component at its target is an equivalence is coCartesian for the projection. -/
theorem isCoCartesianEdge_baseMap {e : (relativeNerve F) _⦋1⦌} (he : IsCocartesianEdge e) :
    InfinityCat.IsCoCartesianEdge (baseMap F) e := by
  intro k σ₀ τ w hd
  let v : ComposableArrows I (k + 2) := yonedaEquiv τ
  have hv : yonedaEquiv.symm (show (nerve I) _⦋k + 2⦌ from v) = τ := Equiv.symm_apply_apply _ _
  obtain ⟨f', hf', hf''⟩ := exists_lift_pullHom v σ₀ (w.trans (by rw [hv]))
  have he' : IsCocartesianEdge (f'.app _ (InfinityCat.hornInitialEdge k)) := by
    have h : pullSimplex v (f'.app _ (InfinityCat.hornInitialEdge k)) = e :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app hf' _) _).trans hd
    subst h
    exact he
  have hA : ∀ j : Fin (k + 2),
      stdSimplex.objEquiv.symm (Canon.RelativeNerve.initialSegment j.castSucc) ∈
        (Λ[k + 2, 0] : (Δ[k + 2] : SSet.{u}).Subcomplex).obj (op ⦋(j : ℕ)⦌) := fun j h ↦ by
    rcases (h.symm ▸ Set.mem_univ (Fin.last (k + 2)) :
      Fin.last (k + 2) ∈ Set.range
        (Canon.RelativeNerve.initialSegment j.castSucc).toOrderHom ∪ {0}) with ⟨a, ha⟩ | ha
    · have := congrArg Fin.val ha
      have h' : (a : ℕ) < (j : ℕ) + 1 := a.2
      change (a : ℕ) = k + 2 at this
      omega
    · exact absurd (congrArg Fin.val ha) (by simp)
  let α := toPoints (v ⋙ F)
  let pm := Canon.RelativeNerve.partialMap α (pointsChain (k + 2)) f' hf''
  have hpm : IsEquivalenceEdge_o (Edge.mk' (pm.app _ (InfinityCat.hornInitialEdge k))) := by
    have key : ∀ (s : (relativeNerve (v ⋙ F)) _⦋1⦌), IsCocartesianEdge s →
        ∀ {c c' : Fin (k + 3)} (h : s.base.obj (Fin.last 1) = c) (φ : c ⟶ c'),
        IsEquivalenceEdge_o (Edge.mk' (((v ⋙ F).map φ).app (op ⦋1⦌)
          (Canon.RelativeNerve.lastValue s h))) := by
      rintro s hs _ c' rfl φ
      refine isEquivalenceEdge_mk'_app ?_ ((v ⋙ F).map φ)
      exact isEquivalenceEdge_mk'_app hs ((v ⋙ F).map (eqToHom rfl))
    exact key _ he' _ _
  have hX := hF (v.obj ((pointsChain.{u} (k + 2)).base.obj (Fin.last (k + 2))))
  have hT : Limits.IsTerminal (Canon.RelativeNerve.point.{u}) :=
    Canon.RelativeNerve.isTerminalPoint
  let π : (v ⋙ F).obj ((pointsChain.{u} (k + 2)).base.obj (Fin.last (k + 2))) ⟶
      Canon.RelativeNerve.point.{u} := α.app _
  have : InnerFibration π := (quasicategory_iff_of_isTerminal π hT).1 hX
  have : Quasicategory Canon.RelativeNerve.point.{u} :=
    ⟨fun _ _ _ _ _ ↦ ⟨hT.from _, hT.hom_ext _ _⟩⟩
  obtain ⟨l, hl₀, hl₁⟩ := exists_lift_horn_zero_of_isEquivalenceEdge (F := π) pm
    (SSet.yonedaEquiv.symm ((pointsChain (k + 2)).fibre (Fin.last (k + 2))))
    (hT.hom_ext _ _) (InfinityCat.hornInitialEdge k) rfl rfl hpm
  obtain ⟨z, hz₀, hz₁⟩ :=
    Canon.RelativeNerve.exists_lift_mapNat α (pointsChain (k + 2)) f' hA hf'' hl₀ hl₁
  refine ⟨z ≫ pullHom v, ?_, ?_⟩
  · rw [← Category.assoc, hz₀, hf']
  · rw [pullHom_baseMap v z hz₁, hv]

/-- The relative nerve of a diagram of quasicategories is a coCartesian fibration over the nerve of
the index category. -/
theorem isCoCartesianFibration_baseMap : InfinityCat.IsCoCartesianFibration (baseMap F) := by
  refine ⟨innerFibration_baseMap hF, fun x f hf ↦ ?_⟩
  obtain ⟨c, c', g, hg⟩ := ComposableArrows.mk₁_surjective (show ComposableArrows I 1 from f)
  subst hg
  have hx : x.base = (Functor.const _).obj c :=
    ComposableArrows.ext₀ (Functor.congr_obj hf 0).symm
  let a : (F.obj c) _⦋0⦌ := Canon.RelativeNerve.toFibre x hx
  refine ⟨Canon.RelativeNerve.pushEdge g a, ?_, rfl,
    isCoCartesianEdge_baseMap hF (Canon.RelativeNerve.isCocartesianEdge_pushEdge g a)⟩
  refine (Canon.RelativeNerve.pull_pushEdge_source g a).trans
    (Canon.RelativeNerve.ext_toFibre (c := c) rfl hx ?_)
  show (F.map (𝟙 c)).app _ ((F.obj c).map
    (Canon.RelativeNerve.initialSegment (Fin.last 0)).op a) = a
  rw [F.map_id]
  refine Eq.trans (congrArg (fun q ↦ (F.obj c).map q a) (Quiver.Hom.unop_inj
    (SimplexCategory.isTerminalZero.hom_ext _ _))) ((F.obj c).map_id_apply _ a)

end Export.RelativeNerve
