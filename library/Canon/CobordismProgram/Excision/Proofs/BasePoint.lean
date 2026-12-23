import Canon.CobordismGeneral.Slices.Proofs.Contractible
import Canon.CobordismGeneral.Slices.Proofs.Evaluation
import Canon.CobordismProgram.Completion.Proofs.PointValue
import Canon.CobordismProgram.Completion.Proofs.TheoryValues
import Canon.CobordismProgram.Excision.Proofs.GroupLocal
import Canon.CobordismProgram.Excision.Proofs.Invariance
import Canon.CobordismProgram.Excision.Proofs.RealiseLocal

/-!
# The base case of the comparison

Realised, the bordisms over a contractible set with a section are generated, up to group-local
maps, by a framed point over it: into a grouplike target theories of them are their values there.
So a map out of them is group-local when the image of that point generates the target so.

## Main results

* `CobordismProgram.Excision.isGroupLocal_elementMap_realise`
* `CobordismProgram.Excision.isGroupLocal_elementMap_pointOver`
* `CobordismProgram.Excision.IsGroupLocal.of_elementMap`
-/

open CategoryTheory Simplicial Opposite Canon.Bordism HigherCat HigherBord CobordismLow
open CobordismLow.Slices (elementMap)
open HigherCat.NUpleSimplicialSpace

noncomputable section

namespace CobordismProgram.Excision

variable {n : ℕ}

/-- A map is group-local when it carries a vertex that generates its domain up to group-local maps
to one that generates its codomain so. -/
theorem IsGroupLocal.of_elementMap {N : ℕ} {F F' : Local.Diagram N} (φ : F ⟶ F')
    {d : Local.Index N} (x : (F.obj d) _⦋0⦌) (hx : IsGroupLocal (elementMap x))
    (hφx : IsGroupLocal (elementMap ((φ.app d).app (op ⦋0⦌) x))) : IsGroupLocal φ :=
  hx.of_comp_left ((CobordismGeneral.Slices.elementMap_comp x φ).symm ▸ hφx)

/-- The point of `Γ` is the realisation of the point with several directions. -/
def pointRealise (n : ℕ) :
    Local.corep (objectIndex 0) ⟶ (realise n).obj (Local.corep (objectIndex n)) :=
  elementMap (F := (realise n).obj (Local.corep (objectIndex n))) (d := objectIndex 0)
    (𝟙 (objectIndex n))

/-- Zero indices being terminal, the realisation of the point with several directions is the
point. -/
theorem isIso_pointRealise (n : ℕ) : IsIso (pointRealise n) := by
  have : ∀ e, IsIso ((pointRealise n).app e) := fun e ↦ by
    have : ∀ l, IsIso (((pointRealise n).app e).app l) := fun l ↦ by
      refine (isIso_iff_bijective _).2 ⟨fun f g h ↦ Prod.ext ?_ ?_, fun p ↦
        ⟨Prod.mkHom p.1 (Quiver.Hom.op (fun i ↦ i.elim0 : e.2.unop ⟶ zeroIndex 0)),
          Prod.ext (Category.id_comp p.1) ?_⟩⟩
      · exact (Category.id_comp f.1).symm.trans ((congrArg Prod.fst h).trans (Category.id_comp g.1))
      · exact Quiver.Hom.unop_inj (funext fun i ↦ i.elim0)
      · exact Quiver.Hom.unop_inj (funext fun _ ↦ SimplexCategory.isTerminalZero.hom_ext _ _)
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- The level at the zero index of a grouplike target in dimension zero has invertible objects. -/
theorem isInvertibleObj_evaluation {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 0}
    (hC : IsGrouplikeTarget C) (x : (C.obj (1 : ℕ)).Obj) :
    IsInvertibleObj (constantTarget 0 (C ⋙ (evaluation _ _).obj (op (zeroIndex 0)))) x := by
  let k : ∀ i, i ⟶ op (zeroIndex 0) := fun i =>
    eqToHom (Opposite.unop_injective (funext fun j => j.elim0))
  let F : C ⟶ constantTarget 0 (C ⋙ (evaluation _ _).obj (op (zeroIndex 0))) :=
    { app := fun m =>
        { app := fun i => (C.obj m).map (k i)
          naturality := fun i j f => by
            refine ((C.obj m).map_comp f (k j)).symm.trans (Eq.trans ?_ (Category.comp_id _).symm)
            exact congrArg (C.obj m).map (Quiver.Hom.unop_inj (funext fun j => j.elim0)) }
      naturality := fun m m' g =>
        NatTrans.ext (funext fun i => (C.map g).naturality (k i) |>.symm) }
  obtain ⟨y, p, e, h₀, h₁, h₂⟩ := hC.invertible x
  have nat : ∀ {m m' : SegalGamma} (f : m ⟶ m') (z : (C.obj m).Obj),
      objMap ((constantTarget 0 (C ⋙ (evaluation _ _).obj (op (zeroIndex 0)))).map f)
        (objMap (F.app m) z) = objMap (F.app m') (objMap (C.map f) z) :=
    fun f z => congrArg (fun t => objMap t z) (F.naturality f).symm
  refine (congrArg (IsInvertibleObj _) ?_).mp (show IsInvertibleObj _ (objMap (F.app _) x) from
    ⟨objMap (F.app _) y, objMap (F.app _) p, objMap (F.app _) e, ?_, ?_, ?_⟩)
  pick_goal 2
  · rw [nat]
    exact congrArg (SSet.mapπ₀ ((F.app _).app _)) h₀
  pick_goal 2
  · rw [nat]
    exact congrArg (SSet.mapπ₀ ((F.app _).app _)) h₁
  pick_goal 2
  · rw [nat, nat]
    exact congrArg (SSet.mapπ₀ ((F.app _).app _)) h₂
  show ((C.obj (1 : ℕ)).map (k (op (zeroIndex 0)))).app (op ⦋0⦌) x = x
  rw [show k (op (zeroIndex 0)) = 𝟙 _ from rfl, CategoryTheory.Functor.map_id]
  rfl

/-- A vertex at which theories in grouplike constant diagrams are evaluated by weak equivalences
generates the realisation up to group-local maps. -/
theorem isGroupLocal_elementMap_realise {F : Local.Diagram n}
    (x : (F.obj (objectIndex n)) _⦋0⦌)
    (h : ∀ D : SegalGamma ⥤ SSet.{0}, IsSegalSpecial D →
      (∀ y, IsInvertibleObj (constantTarget 1 D) y) → HigherCat.IsWeakEquivalence
        (coherentNat.evalAt (G := Functor.uncurry.obj (constantTarget n D)) (objectIndex n) x)) :
    IsGroupLocal (elementMap (F := (realise n).obj F) (d := objectIndex 0) x) := by
  have e : pointRealise n ≫ (realise n).map (elementMap x) =
      elementMap (F := (realise n).obj F) (d := objectIndex 0) x :=
    (CobordismGeneral.Slices.elementMap_comp (F := (realise n).obj (Local.corep (objectIndex n)))
      (d := objectIndex 0) (𝟙 (objectIndex n)) _).trans
      (congrArg (elementMap (F := (realise n).obj F) (d := objectIndex 0))
        (CobordismLow.Slices.elementMap_app_id x))
  rw [← e]
  have := isIso_pointRealise n
  refine (isGroupLocal_of_isLocal (Local.isLocal_of_isIso (pointRealise n))).comp ?_
  intro C hC
  have hD : IsSegalSpecial (C ⋙ (evaluation _ _).obj (op (zeroIndex 0))) :=
    ⟨fun m => hC.target.kan (m, op (zeroIndex 0)),
      fun m => hC.target.special m (op (zeroIndex 0))⟩
  exact isWeakEquivalence_precomp_realise hC.target
    ((CobordismGeneral.Slices.isWeakEquivalence_evalAt_iff_precomp x).1
      (h _ hD fun y => isInvertibleObj_constantTarget hD 1 (isInvertibleObj_evaluation hC y)))

variable {P X : Type} [TopologicalSpace P] [TopologicalSpace X]
  [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) P] (π : C(P, X))
  (hπ : ∀ (g : Matrix.orthogonalGroup (Fin n) ℝ) p, π (g • p) = π p) {S : Set X} {p₀ : P}
  (hp : π p₀ ∈ S)

/-- **The base case.** Over a contractible set with a section the framed point at any point
generates the realised bordisms up to group-local maps. -/
theorem isGroupLocal_elementMap_pointOver
    (h : IsPrincipalBundle (Matrix.orthogonalGroup (Fin n) ℝ) π) [ContractibleSpace S]
    (hsec : ∃ s : S → P, Continuous s ∧ ∀ x, π (s x) = x) :
    IsGroupLocal (elementMap (F := (realisedSub (valuesOver π hπ S)).toDiagram)
      (d := objectIndex 0) (CobordismGeneral.Slices.pointOver π hπ hp)) := by
  have := isGroupLocal_elementMap_realise (CobordismGeneral.Slices.pointOver π hπ hp)
    fun D hD hG => by
      rw [CobordismGeneral.Slices.pointOver, ← coherentNat.precomp_evalAt]
      exact (Bridge.isWeakEquivalence_precomp
        (CobordismGeneral.Slices.isWeakEquivalence_framedOver_app π hπ hp h hsec)
        fun d => hD.kan d.1).comp (isWeakEquivalence_evalAt_point hD hG n)
  let e := realisedSubIso (valuesOver π hπ S)
  let x : (((realise n).obj (valuesOver π hπ S).toDiagram).obj (objectIndex 0)) _⦋0⦌ :=
    CobordismGeneral.Slices.pointOver π hπ hp
  have hc := CobordismGeneral.Slices.elementMap_comp x e.hom
  have h' : IsGroupLocal (elementMap x ≫ e.hom) :=
    this.comp (isGroupLocal_of_isLocal (Local.isLocal_of_isIso e.hom))
  rw [hc] at h'
  exact h'

end CobordismProgram.Excision
