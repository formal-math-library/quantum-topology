import Canon.CobordismSingularities.Structured.Proofs.Collar.CompressFamily

/-!
# Collar families whose deepest stratum avoids the odd coordinates

The shadow of a collar family lies in coordinates which leave free the odd ones of the deepest
stratum.  Doubling these coordinates deforms the collar families into those whose deepest stratum
avoids the odd ones, and keeps those.  Collar families without deepest stratum satisfy the
condition.

## Main definitions

* `CobordismSingularities.Collar.topCompressedSub X`: the deepest stratum avoids odd coordinates.
* `CobordismSingularities.Collar.compressCollarMap X d`: the deformation at an index.

## Main results

* `CobordismSingularities.Collar.collarLowerSub_le_topCompressed`.
* `CobordismSingularities.Collar.topCompressedSub_mem_compress`: the deformation keeps a compressed
  deepest stratum and ends in one.
* `CobordismSingularities.Collar.isMemberwise_topCompressedSub`: the condition is memberwise.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat MonoidalCategory
open CobordismLow.Opens (fieldBord value)
open CobordismSingularities.Excision (coordPart oddCollarCoords anyWeight PositionMove compressMove
  doublePositions coordPart_doublePositions doublePositions_of_lt doubleTop_odd doubleTop_zero
  doubleVector IsMemberwise)
open CobordismSingularities.Structured.Excision (ConfigShape ConfigValue TopDatum configType
  collarType collarSub collarLowerSub forgetCollar codim mapValueVec mapClass mapValueVec_id
  mapClass_id)
open scoped Topology unitInterval

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k m : ℕ} {X : ConfigShape n (k + 1)} {K : Fin n → ℕ} {a b : SimplexCategory}

/-- The points of the deepest stratum avoid its odd coordinates. -/
def IsTopCompressed (τ : StructuredFamily (fieldStructure (configType X)) m K a) : Prop :=
  ∀ p : τ.family.total, codim (value τ p) = k + 1 →
    ∀ q ∈ oddCollarCoords k, coordPart n p.1.1.1 q = 0

variable (X) in
/-- The families whose deepest stratum avoids its odd coordinates. -/
def topCompressedSub : Local.Sub (fieldBord (configType X)) :=
  Local.Sub.ofMem
    (fun {_ _} τ ↦ IsTopCompressed (τ : StructuredFamily (fieldStructure (configType X)) _ _ _))
    (fun _ τ h p ↦
      h (Opens.basePoint (τ : StructuredFamily (fieldStructure (configType X)) _ _ _) _ _ _ p))
    fun {_ _} f {L} τ h ↦ (Opens.fieldBord_map_apply f (L := L) τ).symm ▸ fun p ↦
      h (Opens.basePoint (τ : StructuredFamily (fieldStructure (configType X)) _ _ _) _ _ _ p)

variable (X) in
/-- **Without deepest stratum** there is nothing to avoid. -/
theorem collarLowerSub_le_topCompressed :
    collarLowerSub X ≤
      Local.Sub.inter (collarSub X) (anyWeight (TopDatum X) (topCompressedSub X)) :=
  fun _ _ _ h ↦ ⟨⟨h.1, h.2.1⟩, fun p hp ↦ absurd (hp.symm.trans_le (h.2.2 p)) (by omega)⟩

variable {u : C(Canon.TopologicalSimplex a.len, I)}
  {τ : StructuredFamily (fieldStructure (configType X)) m K a}

/-- A moved configuration avoids the odd coordinates if the family does, or at the time one. -/
theorem isTopCompressed_compressConfig (h : IsTopCompressed τ ∨ ∀ s, u s = 1) :
    IsTopCompressed (compressConfig u τ) := by
  rintro ⟨y, hy⟩ hc q hq
  obtain ⟨γ, hγ⟩ := mem_iUnion.1 hy
  obtain ⟨p, -, rfl, hv⟩ := exists_oldPoint_compress hγ
  refine (congrFun (coordPart_doublePositions (u p.1.2 : ℝ) p.1.1.1) q).trans ?_
  rw [doubleTop_odd _ _ hq]
  rcases h with h | h
  · rw [h p ((congrArg codim hv).symm.trans hc) q hq, mul_zero]
  · simp [h p.1.2]

/-- At the time zero nothing moves. -/
theorem compressCollar_zero {τ : StructuredFamily (fieldStructure (collarType X)) m K a}
    (hu : ∀ s, u s = 0) : compressCollar u τ = τ := by
  have h0 : ∀ s, (u s : ℝ) = 0 := fun s ↦ congrArg Subtype.val (hu s)
  have hT : ∀ s, doubleVector n k (u s) = LinearMap.id := fun s ↦
    LinearMap.ext fun e ↦ Prod.ext (by simp [doubleVector, h0 s, doubleTop_zero]) rfl
  refine PositionMove.moveField_eq_self (D := collarType X) (fun _ _ ↦ ⟨trivial, trivial⟩) τ
    (fun p ↦ ?_) fun s v ↦ ?_
  · refine Prod.ext (Prod.ext (funext fun q ↦ ?_) rfl) rfl
    rcases lt_or_ge q (n + 2) with hq | hq
    · exact doublePositions_of_lt _ _ (by omega)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hq
      refine (congrFun (coordPart_doublePositions (u p.2 : ℝ) p.1.1) j).trans ?_
      rw [h0, doubleTop_zero]
      rfl
  · show (mapValueVec (doubleVector n k (u s)) v.1, v.2.mapVec (doubleVector n k (u s))) = v
    rw [hT]
    refine Eq.trans (congrArg (·, _) (mapValueVec_id v.1)) ?_
    refine Prod.ext rfl (congrArg TopDatum.mk ?_)
    exact (congrArg (Option.map · v.2.get) (funext fun q ↦ mapClass_id q)).trans Option.map_id_apply

/-- Moving commutes with reindexing. -/
theorem compressCollar_reindex {m' : ℕ} {K' : Fin n → ℕ}
    (v : C(Canon.TopologicalSimplex b.len, I)) (f : a ⟶ b)
    (τ : StructuredFamily (fieldStructure (collarType X)) m K b) (φ : Fin m → Option (Fin m'))
    (g : ∀ i, Fin (K' i + 1) →o Fin (K i + 1)) :
    compressCollar (v.comp (Canon.TopologicalSimplex.map f)) (τ.reindex φ g f) =
      (compressCollar v τ).reindex φ g f :=
  PositionMove.moveField_reindex (D := collarType X) (fun _ _ ↦ ⟨trivial, trivial⟩) f
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) τ φ g

variable (X) in
/-- The deformation at an index. -/
def compressCollarMap (d : Local.Index n) :
    (fieldBord (collarType X)).obj d ⊗ Δ[1] ⟶ (fieldBord (collarType X)).obj d where
  app L := ↾fun z ↦ compressCollar (edgeParam z.2)
    (z.1 : StructuredFamily (fieldStructure (collarType X)) _ _ _)
  naturality L L' f := ConcreteCategory.hom_ext _ _ fun z ↦ by
    refine Eq.trans ?_ (compressCollar_reindex (edgeParam z.2) f.unop
      (z.1 : StructuredFamily (fieldStructure (collarType X)) _ _ _) some fun _ ↦ OrderHom.id)
    exact congrArg (fun v ↦ compressCollar v _) (edgeParam_map f z.2)

/-- The deformation keeps collar families. -/
theorem collarSub_mem_compress {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    (z : ((fieldBord (collarType X)).obj d).obj L)
    (v : C(Canon.TopologicalSimplex L.unop.len, I)) (h : (collarSub X).Mem z) :
    (collarSub X).Mem (d := d) (l := L)
      (compressCollar v (z : StructuredFamily (fieldStructure (collarType X)) _ _ _)) :=
  ⟨IsCollarFamily.compressCollar h.1, IsConfig.compressConfig h.2⟩

/-- It keeps a compressed deepest stratum, and gives one at the time one. -/
theorem topCompressedSub_mem_compress {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    (z : ((fieldBord (collarType X)).obj d).obj L)
    (v : C(Canon.TopologicalSimplex L.unop.len, I))
    (h : (anyWeight (TopDatum X) (topCompressedSub X)).Mem z ∨ ∀ s, v s = 1) :
    (anyWeight (TopDatum X) (topCompressedSub X)).Mem (d := d) (l := L)
      (compressCollar v (z : StructuredFamily (fieldStructure (collarType X)) _ _ _)) :=
  isTopCompressed_compressConfig (τ := forgetCollar
    (z : StructuredFamily (fieldStructure (collarType X)) _ _ _)) h

/-- Having a compressed deepest stratum is decided at the members. -/
theorem isMemberwise_topCompressedSub : IsMemberwise (topCompressedSub X) :=
  .of_forall (fun e v ↦ codim v = k + 1 → ∀ q ∈ oddCollarCoords k, coordPart n e.1 q = 0)
    fun _ ↦ Iff.rfl

end CobordismSingularities.Collar
