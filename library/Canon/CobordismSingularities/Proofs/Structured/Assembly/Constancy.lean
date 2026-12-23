import Canon.CobordismSingularities.Proofs.Structured.Assembly.ConstancyTransfer
import Canon.CobordismSingularities.Proofs.Structured.Assembly.Globular
import Canon.CobordismSingularities.Proofs.Structured.Assembly.Objects
import Canon.CobordismSingularities.Proofs.Structured.Assembly.RegularInclusion

/-!
# The field theories of bordisms with structured singularities form an `∞`-groupoid

An object of the bordisms of a structured datum has no singular points, so up to a path it is an
object of the bordisms with a structure in the bundle of codimension zero. Such an object is up
to a path a union of framed objects put in at single fibres, and these are sent to fully
dualizable objects. As the bordisms are globular, the field theories form an `∞`-groupoid.

## Main definitions

* `CobordismSingularities.Structured.fibreInclusion`: the framed bordisms put in at one fibre.

## Main results

* `CobordismSingularities.Structured.exists_framedObjects`: objects with structure are unions
  of framed ones.
* `CobordismSingularities.Structured.isEssentiallyConstant_symmMonoidalFun_bord`
-/

open CategoryTheory Simplicial Opposite Bundle HigherBord
open CobordismProgram.Powers (pointedForm objectsAt)

noncomputable section

namespace CobordismSingularities.Structured

variable {N : ℕ} {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- The framed bordisms put in at one fibre. -/
def fibreInclusion (x : X) (φ : EuclideanSpace ℝ (Fin (N + 1)) ≃ₗ[ℝ] E x) :
    PBordFrGamma (N + 1) (N + 1) ⟶ PBordStrGamma F E (N + 1) (N + 1) where
  app m :=
    { app := fun K =>
        { app := fun L => TypeCat.ofHom fun p => StableStrTuple.postcomp
            (Objects.fibreMap x φ L.unop.len) (Objects.isFibrewiseIso_fibreMap x φ _) p
          naturality := fun L L' f => by
            ext p : 3
            exact (StableStrTuple.postcomp_spatial (Objects.isFibrewiseIso_fibreMap x φ _)
              f.unop.toOrderHom p).symm }
      naturality := fun K K' g => by
        ext L p : 4
        exact (StableStrTuple.postcomp_reindex (Objects.isFibrewiseIso_fibreMap x φ _)
          (fun i => (g.unop i).toOrderHom) p).symm }
  naturality m m' f := by
    ext K L p : 6
    exact (StableStrTuple.postcomp_gamma (Objects.isFibrewiseIso_fibreMap x φ _)
      f.hom.toFun p).symm

variable {m m' : ℕ}

/-- A pointed map acts on the objects of bordisms with structure by unions. -/
theorem map_pointedForm_str (u : Canon.SegalGamma.mk m ⟶ Canon.SegalGamma.mk m')
    (y : StableStrTuple F E (N + 1) (N + 1) m (fun _ => 0) 0) :
    ((pointedForm (PBordStrGamma F E (N + 1) (N + 1))).map
      ((u, 𝟙 _) : objectsAt (N + 1) m ⟶ objectsAt (N + 1) m')).app (op ⦋0⦌) y =
      y.gamma (HigherCat.Bridge.fromCanonGamma.map u).hom.toFun := by
  show (((PBordStrGamma F E (N + 1) (N + 1)).map (HigherCat.Bridge.fromCanonGamma.map u)).app _ ≫
    ((PBordStrGamma F E (N + 1) (N + 1)).obj _).map
      (𝟙 (op (HigherCat.zeroIndex (N + 1))))).app (op ⦋0⦌) y = _
  rw [CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

/-- **An object with a structure is, up to paths, a union of framed objects at single fibres.** -/
theorem exists_framedObjects (φ : ∀ x, EuclideanSpace ℝ (Fin (N + 1)) ≃ₗ[ℝ] E x)
    (o : ((PBordStrGamma F E (N + 1) (N + 1)).obj (1 : ℕ)).obj
      (op (HigherCat.zeroIndex (N + 1))) _⦋0⦌) :
    ∃ (m : ℕ) (u : Canon.SegalGamma.mk m ⟶ Canon.SegalGamma.mk 1)
      (y : ((pointedForm (PBordStrGamma F E (N + 1) (N + 1))).obj
        (objectsAt (N + 1) m)) _⦋0⦌),
      SSet.π₀.mk o = SSet.π₀.mk (((pointedForm (PBordStrGamma F E (N + 1) (N + 1))).map
        ((u, 𝟙 _) : objectsAt (N + 1) m ⟶ objectsAt (N + 1) 1)).app (op ⦋0⦌) y) ∧
      ∀ β, ∃ (x : X) (q : HigherCat.NUpleSimplicialSpace.Obj
          ((PBordFrGamma (N + 1) (N + 1)).obj (1 : ℕ))),
        SSet.π₀.mk (((pointedForm (PBordStrGamma F E (N + 1) (N + 1))).map
          ((Canon.SegalGamma.proj m β, 𝟙 _) :
            objectsAt (N + 1) m ⟶ objectsAt (N + 1) 1)).app (op ⦋0⦌) y) = SSet.π₀.mk
          ((((fibreInclusion x (φ x)).app (1 : ℕ)).app
            (op (HigherCat.zeroIndex (N + 1)))).app (op ⦋0⦌) q) := by
  obtain ⟨m, P, hI, -, hU, hend⟩ := Objects.exists_framedPath N.succ_pos φ
    (o : StableStrTuple F E (N + 1) (N + 1) 1 (fun _ => 0) 0)
  let c : Fin (1 + 1) → Fin (0 + 1) := fun _ => 0
  have hIv : ∀ v : Fin (1 + 1), (P.spatial fun _ : Fin (0 + 1) => v).1.1 =
      (o : StableStrTuple F E (N + 1) (N + 1) 1 (fun _ => 0) 0).1.1 := fun v => funext fun i => by
    show (P.1.1 i).spatial _ = _
    rw [hI]
    show ((IntSimplex.spatial c _)).spatial _ = _
    rw [← IntSimplex.spatial_comp,
      show (c ∘ fun _ : Fin (0 + 1) => v) = id from
        funext fun _ => Subsingleton.elim (α := Fin 1) _ _,
      IntSimplex.spatial_id]
  let u : Canon.SegalGamma.mk m ⟶ Canon.SegalGamma.mk 1 := ⟨fun _ => some 0⟩
  let y : StableStrTuple F E (N + 1) (N + 1) m (fun _ => 0) 0 :=
    P.spatial fun _ : Fin (0 + 1) => (0 : Fin (1 + 1))
  have hval : ∀ {m'} (f : Canon.SegalGamma.mk m ⟶ Canon.SegalGamma.mk m') (γ : Fin m),
      (HigherCat.Bridge.fromCanonGamma.map f).hom.toFun γ.succ =
        (finSuccEquiv _).symm (f.toFun γ) := fun f γ => rfl
  refine ⟨m, u, y, congrArg SSet.π₀.mk (Eq.trans ?_ (map_pointedForm_str u y).symm),
    fun β => ?_⟩
  · refine Subtype.ext (Prod.ext (hIv 0).symm (funext fun b => ?_))
    obtain rfl := Subsingleton.elim (α := Fin 1) b 0
    show _ = ⋃ γ, ⋃ (_ : _ = _), y.1.2 γ
    have htrue : ∀ γ : Fin m, (HigherCat.Bridge.fromCanonGamma.map u).hom.toFun γ.succ =
        (0 : Fin 1).succ := fun γ => (hval u γ).trans (finSuccEquiv_symm_some 0)
    exact hU.symm.trans
      (Set.iUnion_congr fun γ => (iSup_pos (f := fun _ => y.1.2 γ) (htrue γ)).symm)
  · obtain ⟨x, q, hqI, hq⟩ := hend β
    refine ⟨x, q, ?_⟩
    let g := (HigherCat.Bridge.fromCanonGamma.map (Canon.SegalGamma.proj m β)).hom.toFun
    refine (congrArg SSet.π₀.mk (map_pointedForm_str _ y)).trans (SSet.π₀.sound (SSet.Edge.mk
      ((P.gamma g : StableStrTuple F E (N + 1) (N + 1) 1 (fun _ => 0) 1) :
        ((PBordStrGamma F E (N + 1) (N + 1)).obj (1 : ℕ)).obj
          (op (HigherCat.zeroIndex (N + 1))) _⦋1⦌) ?_ ?_))
    · show (P.gamma g).spatial _ = y.gamma g
      refine (StableStrTuple.gamma_spatial g _ P).symm.trans
        (congrArg (StableStrTuple.gamma g) (congrArg (P.spatial ·) (funext fun i => ?_)))
      obtain rfl := Subsingleton.elim (α := Fin 1) i 0
      rfl
    · show (P.gamma g).spatial _ = q.postcomp (Objects.fibreMap x (φ x) 0)
        (Objects.isFibrewiseIso_fibreMap x (φ x) 0)
      have hv : (SimplexCategory.δ (0 : Fin 2)).op.unop.toOrderHom.toFun =
          fun _ : Fin (0 + 1) => (1 : Fin (1 + 1)) := funext fun i => by
        obtain rfl := Subsingleton.elim (α := Fin 1) i 0
        rfl
      refine (congrArg (StableStrTuple.spatial · (P.gamma g)) hv).trans ?_
      refine (StableStrTuple.gamma_spatial g _ P).symm.trans ?_
      refine Subtype.ext (Prod.ext ((hIv 1).trans hqI.symm) (funext fun b => ?_))
      obtain rfl := Subsingleton.elim (α := Fin 1) b 0
      refine Eq.trans ?_ hq
      have hβ : ∀ γ : Fin m, g γ.succ = (0 : Fin 1).succ ↔ γ = β := fun γ => by
        show (HigherCat.Bridge.fromCanonGamma.map (Canon.SegalGamma.proj m β)).hom.toFun γ.succ = _
          ↔ _
        rw [hval]
        show (finSuccEquiv 1).symm (if γ = β then some 0 else none) = _ ↔ _
        split_ifs with h <;> simp [h]
      show (⋃ γ, ⋃ (_ : _ = _), _) = _
      refine Set.ext fun z => ⟨fun h => ?_, fun h =>
        Set.mem_iUnion.2 ⟨β, Set.mem_iUnion.2 ⟨(hβ β).2 rfl, h⟩⟩⟩
      obtain ⟨γ, hγ⟩ := Set.mem_iUnion.1 h
      obtain ⟨hγ', hz⟩ := Set.mem_iUnion.1 hγ
      exact (hβ γ).1 hγ' ▸ hz

/-- **The field theories of bordisms with structured singularities form an `∞`-groupoid.** -/
theorem isEssentiallyConstant_symmMonoidalFun_bord {k : ℕ} (S : StructuredShape (N + 1) k)
    (hS : S.IsDatumShape)
    (C : HigherCat.SegalGamma ⥤ HigherCat.NUpleSimplicialSpace.{0} (N + 1))
    (hC : HigherCat.IsSymmetricMonoidalComplete C) :
    HigherCat.IsEssentiallyConstant (HigherCat.symmMonoidalFun S.bord C) := by
  let φ : ∀ x : (S.bundle 0).Base,
      EuclideanSpace ℝ (Fin (N + 1)) ≃ₗ[ℝ] (S.bundle 0).Fiber x := fun x =>
    ((trivializationAt (EuclideanSpace ℝ (Fin (N + 1 - ((0 : Fin (k + 1)) : ℕ))))
      (S.bundle 0).Fiber x).continuousLinearEquivAt
        ℝ x (mem_baseSet_trivializationAt _ _ x)).symm.toLinearEquiv
  exact isEssentiallyConstant_of_framedObjects_of_reached
    (isEssentiallyConstant_freeze_bord S) (regularInclusion S hS)
    (fun y => exists_π₀_mk_eq_regularInclusion S N.succ_pos y)
    (fun x => fibreInclusion x (φ x)) (exists_framedObjects φ) C hC

end CobordismSingularities.Structured
