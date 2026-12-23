import Canon.CobordismLow.Structured.Proofs.Assembly.Deform
import Canon.CobordismLow.Structured.Proofs.Frames.Restrict
import Canon.CobordismSingularities.Structured.Proofs.Collar.ClassMap
import Canon.CobordismSingularities.Structured.Proofs.Descent.Exhaust

/-!
# Class configurations over a part of the space of frames

For an invariant subspace of a space of frames the classes of its points are a subspace of all
classes, and an injective equivariant map reflects class configurations.  So the class
configurations over the frames over a subset `T` of the base are the class configurations all of
whose base points lie in `T`, also without wall.

## Main definitions

* `CobordismSingularities.Collar.classIncl`, `classLowerIncl`: the two maps.

## Main results

* `CobordismSingularities.Collar.isEmbedding_mapClass_inclPoint`: a subspace of classes.
* `CobordismSingularities.Collar.isIso_classIncl`, `isIso_classLowerIncl`: isomorphisms.
-/

open CategoryTheory Set Canon Canon.Bordism HigherCat Topology
open CobordismLow.Opens (fieldBord fieldBordMap fieldBordMap_injective value mapValue)
open CobordismLow (inclPoint inclPoint_smul overSet)
open CobordismSingularities.Excision CobordismSingularities.Descent

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow (Local.Sub Local.Index)

variable {n k : ℕ} {X : SingularityShape n (k + 1)} {P : Type} [TopologicalSpace P]
  [MulAction (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) P]

/-- The classes of an invariant subspace form a subspace of all classes. -/
theorem isEmbedding_mapClass_inclPoint
    (A : SubMulAction (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) P) :
    IsEmbedding (mapClass (X := X) (inclPoint A) (inclPoint_smul A)) := by
  have hinj : Function.Injective (mapClass (X := X) (inclPoint A) (inclPoint_smul A)) :=
    mapClassFun_injective (inclPoint_smul A) Subtype.val_injective
  refine ⟨⟨le_antisymm (mapClass (inclPoint A) (inclPoint_smul A)).continuous.le_induced
    fun U hU => ?_⟩, hinj⟩
  obtain ⟨O, hO, hOU⟩ := ((IsInducing.id (X := ConfigValue X)).prodMap
    (IsInducing.subtypeVal (t := (A : Set P)))).isOpen_iff.1 (hU.preimage continuous_classMk)
  refine ⟨(fun x : ConfigValue X × P => classMk x.1 x.2) '' O,
    isOpenQuotientMap_classMk.isOpenMap O hO, ?_⟩
  ext x
  obtain ⟨v, u, rfl⟩ := exists_classMk_eq x
  constructor
  · rintro ⟨o, ho, hoz⟩
    obtain ⟨g, -, h₂⟩ := classMk_eq_classMk_iff.1 hoz
    have hoA : o.2 ∈ A := (A.smul_mem_iff' g).1 (h₂.symm ▸ u.2)
    have hU' : classMk o.1 (⟨o.2, hoA⟩ : A) ∈ U := by
      exact (Set.ext_iff.1 hOU (o.1, ⟨o.2, hoA⟩)).1 ho
    have heq : mapClass (inclPoint A) (inclPoint_smul A) (classMk o.1 (⟨o.2, hoA⟩ : A)) =
        mapClass (inclPoint A) (inclPoint_smul A) (classMk v u) := hoz
    exact hinj heq ▸ hU'
  · intro hz
    have hz' : (v, u) ∈ Prod.map id Subtype.val ⁻¹' O := hOU.symm ▸ hz
    exact ⟨_, hz', rfl⟩

variable {B : Type} [TopologicalSpace B] {π : C(P, B)}
  (hπ : ∀ (g : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) u, π (g • u) = π u) (T : Set B)

omit [ContinuousSMul (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) P] in
/-- The classes of frames over a subset lie over it. -/
theorem classPointBase_mapClass_mem (x : (classType X (overSet π hπ T)).Value) :
    classPointBase π hπ (mapClass (inclPoint _) (inclPoint_smul (overSet π hπ T)) x) ∈ T := by
  obtain ⟨v, u, rfl⟩ := exists_classMk_eq x
  exact u.2

omit [ContinuousSMul (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) P] in
/-- A class over the subset comes from the frames over it. -/
theorem exists_mapClass_eq {y : (classType X P).Value} (hy : classPointBase π hπ y ∈ T) :
    ∃ x : (classType X (overSet π hπ T)).Value,
      mapClass (inclPoint _) (inclPoint_smul (overSet π hπ T)) x = y := by
  obtain ⟨v, u, rfl⟩ := exists_classMk_eq y
  exact ⟨classMk v (⟨u, hy⟩ : overSet π hπ T), rfl⟩

/-- A family over the subset comes from a family of classes of frames over it. -/
theorem exists_mapValue_eq {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}
    (σ : StructuredFamily (fieldStructure (classType X P)) m K a)
    (hσ : ∀ p, classPointBase π hπ (value σ p) ∈ T) :
    ∃ τ : StructuredFamily (fieldStructure (classType X (overSet π hπ T))) m K a,
      mapValue (mapClass (inclPoint _) (inclPoint_smul (overSet π hπ T))) τ (fun _ => trivial) =
        σ := by
  choose x hx using fun p => exists_mapClass_eq hπ T (hσ p)
  let φ : TangentField (classType X P) σ.family.total := σ.str
  let ψ : TangentField (classType X (overSet π hπ T)) σ.family.total :=
    { value := x
      continuous_value := (isEmbedding_mapClass_inclPoint _).isInducing.continuous_iff.2
        (φ.continuous_value.congr fun p => (hx p).symm)
      isAdmissible := fun _ => trivial }
  exact ⟨⟨σ.family, ψ⟩, StructuredFamily.eq_of_value_eq rfl fun p _ _ => hx _⟩

variable (X)

/-- The class configurations of the frames over a subset, over it. -/
def classIncl : (classConfigSub X (overSet π hπ T)).toDiagram ⟶
    (valuesIn (classPointBase π hπ) (classConfigSub X P) T).toDiagram :=
  Local.Sub.lift
    (Local.Sub.restrictMap (fieldBordMap (mapClass (inclPoint _) (inclPoint_smul (overSet π hπ T)))
      (isAdmissible_mapClass _ _)) _ _
        (mapsInto_classConfigSub (inclPoint _) (inclPoint_smul (overSet π hπ T))))
    _ fun {_ _} _ _ => classPointBase_mapClass_mem hπ T _

/-- The class configurations without wall of the frames over a subset, over it. -/
def classLowerIncl : (classLowerSub X (overSet π hπ T)).toDiagram ⟶
    (valuesIn (classPointBase π hπ) (classLowerSub X P) T).toDiagram :=
  Local.Sub.lift
    (Local.Sub.restrictMap (fieldBordMap (mapClass (inclPoint _) (inclPoint_smul (overSet π hπ T)))
      (isAdmissible_mapClass _ _)) _ _
        (mapsInto_classLowerSub (inclPoint _) (inclPoint_smul (overSet π hπ T))))
    _ fun {_ _} _ _ => classPointBase_mapClass_mem hπ T _

/-- **The class configurations over a subset are those of the frames over it.** -/
theorem isIso_classIncl : IsIso (classIncl X hπ T) := by
  have hd : ∀ i, IsIso ((classIncl X hπ T).app i) := fun i => by
    have hL : ∀ l, IsIso (((classIncl X hπ T).app i).app l) := fun l => by
      refine (isIso_iff_bijective _).2 ⟨fun z z' e => Subtype.ext ?_, fun w => ?_⟩
      · exact fieldBordMap_injective _ (isAdmissible_mapClass _ _)
          (mapClassFun_injective (inclPoint_smul (overSet π hπ T)) Subtype.val_injective)
          (congrArg (fun q => q.1.1) e)
      · obtain ⟨τ, hτ⟩ := exists_mapValue_eq hπ T
          (w.1.1 : StructuredFamily (fieldStructure (classType X P)) _ _ _) w.2
        exact ⟨⟨τ, IsClassConfig.of_mapValue _ _ Subtype.val_injective (hτ.symm ▸ w.1.2)⟩,
          Subtype.ext (Subtype.ext hτ)⟩
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- **The class configurations without wall over a subset are those of the frames over it.** -/
theorem isIso_classLowerIncl : IsIso (classLowerIncl X hπ T) := by
  have hd : ∀ i, IsIso ((classLowerIncl X hπ T).app i) := fun i => by
    have hL : ∀ l, IsIso (((classLowerIncl X hπ T).app i).app l) := fun l => by
      refine (isIso_iff_bijective _).2 ⟨fun z z' e => Subtype.ext ?_, fun w => ?_⟩
      · exact fieldBordMap_injective _ (isAdmissible_mapClass _ _)
          (mapClassFun_injective (inclPoint_smul (overSet π hπ T)) Subtype.val_injective)
          (congrArg (fun q => q.1.1) e)
      · obtain ⟨τ, hτ⟩ := exists_mapValue_eq hπ T
          (w.1.1 : StructuredFamily (fieldStructure (classType X P)) _ _ _) w.2
        have hw : (classLowerSub X P).Mem
            (mapValue (mapClass (inclPoint _) (inclPoint_smul (overSet π hπ T))) τ
              fun _ => trivial) := hτ.symm ▸ w.1.2
        exact ⟨⟨τ, IsClassConfig.of_mapValue _ _ Subtype.val_injective hw.1, fun p =>
            (classCodim_mapClassFun (inclPoint_smul (overSet π hπ T)) (value τ p)).symm.trans_le
              (hw.2 p)⟩,
          Subtype.ext (Subtype.ext hτ)⟩
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

end CobordismSingularities.Collar
