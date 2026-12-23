import Canon.CobordismSingularities.Structured.Proofs.Collar.CollarCompress
import Canon.CobordismSingularities.Structured.Proofs.Collar.CollarSplit
import Canon.CobordismSingularities.Structured.Proofs.Collar.UnlinkedCollar
import Canon.CobordismSingularities.Structured.Proofs.Collar.WallSides

/-!
# The side of the empty links

Let a clopen part of the base contain the projections of all linked frames.  Over its complement
the collar families are the wall classes, and those without deepest stratum the families without
points.

## Main definitions

* `CobordismSingularities.Collar.sideWallSub`, `sideEmptySub`: the wall classes, none.
* `CobordismSingularities.Collar.sideCollarSub`, `sideLowerSub`: the collar families on the side.
* `CobordismSingularities.Collar.sideToCollar`, `sideToCollarLower`: the maps between them.

## Main results

* `CobordismSingularities.Collar.isLocal_sideToCollar`, `isLocal_sideToCollarLower`: they are
  local.
* `CobordismSingularities.Collar.sideToCollarLower_homOfLE`: they commute with the inclusions.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow.Opens (fieldBord value valueSub fieldBordMap)
open CobordismSingularities.Structured.Excision (ConfigShape mkValue collarType collarSub
  collarLowerSub forgetCollar mapValueVec)
open scoped unitInterval

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k : ℕ} {X : ConfigShape n (k + 1)} {B : Type} [TopologicalSpace B]
  (π : C(X.Frame (Fin.last k).succ, B))
  (hπ : ∀ (g : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) u, π (g • u) = π u) (B₁ : Set B)

/-- The wall classes on the side of the empty links. -/
abbrev sideWallSub : Local.Sub
    (fieldBord (classType (unlinkedShape (pointShape n k)) (X.Frame (Fin.last k).succ))) :=
  overBase (classPointBase π hπ) (classWallSub (pointShape n k) (X.Frame (Fin.last k).succ))
    (clopenSide B₁ false)

/-- The families of classes without points on it. -/
abbrev sideEmptySub : Local.Sub
    (fieldBord (classType (unlinkedShape (pointShape n k)) (X.Frame (Fin.last k).succ))) :=
  overBase (classPointBase π hπ) (classEmptySub (pointShape n k) (X.Frame (Fin.last k).succ))
    (clopenSide B₁ false)

/-- The collar families on the side of the empty links. -/
abbrev sideCollarSub : Local.Sub (fieldBord (collarType X)) :=
  clopenPart (collarSub X) (topSide π B₁) false

/-- The collar families without deepest stratum on it. -/
abbrev sideLowerSub : Local.Sub (fieldBord (collarType X)) :=
  clopenPart (collarLowerSub X) (topSide π B₁) false

variable {π B₁} (hne : ∀ f, IsLinked X f → π f ∈ B₁)

omit [TopologicalSpace B] in
/-- A value off the side of `B₁` is one of the deepest stratum over the complement. -/
theorem exists_rep_of_notMem_topSide {π : X.Frame (Fin.last k).succ → B}
    {v : (collarType X).Value} (h : v ∉ topSide π B₁) :
    ∃ r, v.1 = mkValue (Fin.last k).succ r ∧ π r.frame ∉ B₁ := by
  simpa [topSide] using h

include hne in
/-- Wall classes on the side are over frames with empty links. -/
theorem sideWallSub_le : sideWallSub π hπ B₁ ≤ unlinkedWallSub X := by
  refine fun d L z hz ↦ ⟨hz.1, fun p ↦ ?_⟩
  obtain ⟨v, u, hv⟩ := exists_classMk_eq
    (value (z : StructuredFamily (fieldStructure (classType (unlinkedShape (pointShape n k))
      (X.Frame (Fin.last k).succ))) _ _ L.unop) p)
  have h₁ := hz.1.2 p
  have h₂ := hz.2 p
  rw [← hv] at h₁ h₂ ⊢
  exact ⟨h₁, fun hl ↦ Bool.false_ne_true (h₂.1 (hne u hl))⟩

include hne in
/-- The collar families on the side are over frames with empty links. -/
theorem sideCollarSub_le : sideCollarSub π B₁ ≤ unlinkedCollarSub X := fun _ _ _ hz ↦
  ⟨hz.2, fun p ↦ (exists_rep_of_notMem_topSide fun h ↦ Bool.false_ne_true ((hz.1 p).1 h)).imp
    fun _ h ↦ ⟨h.1, fun hl ↦ h.2 (hne _ hl)⟩⟩

include hne in
/-- Wall classes on the side go to collar families on it. -/
theorem sideToCollar_mem {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    (z : ((sideWallSub π hπ B₁).toDiagram.obj d).obj L) :
    (sideCollarSub π B₁).Mem ((((sideWallSub π hπ B₁).ι ≫
      fieldBordMap (collarOfWall X) fun _ _ _ ↦ ⟨trivial, trivial⟩).app d).app L z) := by
  refine ⟨fun p ↦ ?_, (mapsInto_collarOfWall z.1 (sideWallSub_le hπ hne z.1 z.2)).1⟩
  obtain ⟨v, u, hv⟩ := exists_classMk_eq
    (value (z.1 : StructuredFamily (fieldStructure (classType (unlinkedShape (pointShape n k))
      (X.Frame (Fin.last k).succ))) _ _ L.unop) p)
  have h₂ : u ∈ π ⁻¹' clopenSide B₁ false := (congrArg (fun c ↦ classPointBase π hπ c ∈ _) hv).mpr
    (z.2.2 p)
  refine ⟨fun h ↦ h₂.1 (h (wallRep v.2 u) ?_), fun h ↦ nomatch h⟩
  exact congrArg (fun c ↦ (collarOfWall X c).1) hv.symm

include hne in
/-- **Wall classes on the side as collar families.** -/
def sideToCollar : (sideWallSub π hπ B₁).toDiagram ⟶ (sideCollarSub π B₁).toDiagram :=
  Local.Sub.lift ((sideWallSub π hπ B₁).ι ≫
    fieldBordMap (collarOfWall X) fun _ _ _ ↦ ⟨trivial, trivial⟩) _
    (sideToCollar_mem hπ hne)

/-- The map is injective. -/
theorem sideToCollar_injective {d : Local.Index n} {L : SimplexCategoryᵒᵖ} :
    Function.Injective ((((sideWallSub π hπ B₁).ι ≫
      fieldBordMap (collarOfWall X) fun _ _ _ ↦ ⟨trivial, trivial⟩).app d).app L) :=
  fun z z' e ↦ Subtype.ext (StructuredFamily.eq_of_value_eq (congrArg Sigma.fst e :) fun p hp hp' ↦
    eq_of_collarOfWall_eq (z.2.1.2 ⟨p, hp⟩) (z'.2.1.2 ⟨p, hp'⟩)
      (StructuredFamily.value_congr e hp hp'))

include hne in
/-- **It is an isomorphism**, so local. -/
theorem isLocal_sideToCollar : Local.IsLocal (sideToCollar hπ hne) := by
  have : IsIso (sideToCollar hπ hne) := by
    refine Local.Sub.isIso_lift _ _ _ (fun {_ _} ↦ sideToCollar_injective hπ) fun {d L} z hz ↦ ?_
    obtain ⟨hz₁, hz₂⟩ := sideCollarSub_le hne z hz
    obtain ⟨τ₀, hτ₀, hu, he⟩ := exists_wallClasses hz₁.1 hz₁.2 hz₂
    refine ⟨⟨τ₀, ⟨hτ₀, fun p ↦ ?_⟩, fun p ↦ ?_⟩, he⟩
    · obtain ⟨v, u, hv⟩ := exists_classMk_eq (value τ₀ p)
      have := hu p
      rw [← hv] at this ⊢
      exact this.1
    · obtain ⟨v, u, hv⟩ := exists_classMk_eq (value τ₀ p)
      subst he
      obtain ⟨r, hr, hπr⟩ := exists_rep_of_notMem_topSide
        fun h ↦ Bool.false_ne_true ((hz.1 p).1 h)
      obtain ⟨g, hg⟩ := Structured.Excision.mkValue_eq_iff.1
        (hr.symm.trans (congrArg (fun c ↦ (collarOfWall X c).1) hv.symm))
      rw [← hg] at hπr
      replace hπr : π (g • u) ∉ B₁ := hπr
      rw [hπ] at hπr
      rw [← hv]
      exact iff_of_false hπr Bool.false_ne_true
  exact Local.isLocal_of_isIso _

include hne in
/-- Families without points on the side go to collar families on it without deepest stratum. -/
theorem sideToCollarLower_mem {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    (z : ((sideEmptySub π hπ B₁).toDiagram.obj d).obj L) :
    (sideLowerSub π B₁).Mem ((((sideEmptySub π hπ B₁).ι ≫
      fieldBordMap (collarOfWall X) fun _ _ _ ↦ ⟨trivial, trivial⟩).app d).app L z) := by
  obtain ⟨h₁, h₂, h₃⟩ := sideToCollar_mem hπ hne ⟨z.1, classEmptySub_le _ _ _ z.2.1, z.2.2⟩
  exact ⟨h₁, h₂, h₃, fun p ↦ (z.2.1 p).elim⟩

include hne in
/-- The families without points on the side, as collar families on it without deepest
stratum. -/
def sideToCollarLower : (sideEmptySub π hπ B₁).toDiagram ⟶ (sideLowerSub π B₁).toDiagram :=
  Local.Sub.lift ((sideEmptySub π hπ B₁).ι ≫
    fieldBordMap (collarOfWall X) fun _ _ _ ↦ ⟨trivial, trivial⟩) _
    (sideToCollarLower_mem hπ hne)

include hne in
/-- **It is local.** -/
theorem isLocal_sideToCollarLower : Local.IsLocal (sideToCollarLower hπ hne) := by
  have : IsIso (sideToCollarLower hπ hne) := by
    refine Local.Sub.isIso_lift _ _ _ (fun {d L} z z' e ↦ ?_) fun {d L} z hz ↦ ?_
    · exact Subtype.ext (StructuredFamily.eq_of_value_eq (congrArg Sigma.fst e :)
        fun p hp _ ↦ (z.2.1 ⟨p, hp⟩).elim)
    · have hz' : (sideCollarSub π B₁).Mem z := ⟨hz.1, hz.2.1, hz.2.2.1⟩
      have hno : ∀ p, False := fun (p : (z : StructuredFamily (fieldStructure (collarType X))
          _ _ L.unop).family.total) ↦
        Bool.false_ne_true ((hz.1 p).1 (mem_topSide_of_codim_le (hz.2.2.2 p)))
      obtain ⟨hz₁, hz₂⟩ := sideCollarSub_le hne z hz'
      obtain ⟨τ₀, -, -, he⟩ := exists_wallClasses hz₁.1 hz₁.2 hz₂
      subst he
      exact ⟨⟨τ₀, fun p ↦ hno p, fun p ↦ (hno p).elim⟩, rfl⟩
  exact Local.isLocal_of_isIso _

omit [TopologicalSpace B] in
/-- Compression keeps the side. -/
theorem sideCollarSub_mem_compress {π : X.Frame (Fin.last k).succ → B} {d : Local.Index n}
    {L : SimplexCategoryᵒᵖ} (τ : ((fieldBord (collarType X)).obj d).obj L)
    (v : C(TopologicalSimplex L.unop.len, I))
    (h : (clopenPart (collarSub X) (topSide π B₁) false).Mem τ) :
    (clopenPart (collarSub X) (topSide π B₁) false).Mem (d := d) (l := L)
      (compressCollar v (τ : StructuredFamily (fieldStructure (collarType X)) _ _ _)) := by
  refine ⟨fun p ↦ ⟨fun hp ↦ ?_, fun h ↦ nomatch h⟩, collarSub_mem_compress τ v h.2⟩
  obtain ⟨γ, hγ⟩ := mem_iUnion.1 p.2
  obtain ⟨q, -, -, hv⟩ := exists_oldPoint_compress
    (ρ := forgetCollar (τ : StructuredFamily (fieldStructure (collarType X)) _ _ _)) hγ
  obtain ⟨r, hr, hπr⟩ := exists_rep_of_notMem_topSide
    fun h' ↦ Bool.false_ne_true ((h.1 q).1 h')
  exact absurd (hp (r.mapVec _) (hv.trans (congrArg (mapValueVec _) hr))) hπr

omit [TopologicalSpace B] in
/-- Compression keeps the side without deepest stratum. -/
theorem sideLowerSub_mem_compress {π : X.Frame (Fin.last k).succ → B} {d : Local.Index n}
    {L : SimplexCategoryᵒᵖ} (τ : ((fieldBord (collarType X)).obj d).obj L)
    (v : C(TopologicalSimplex L.unop.len, I))
    (h : (clopenPart (collarLowerSub X) (topSide π B₁) false).Mem τ) :
    (clopenPart (collarLowerSub X) (topSide π B₁) false).Mem (d := d) (l := L)
      (compressCollar v (τ : StructuredFamily (fieldStructure (collarType X)) _ _ _)) := by
  obtain ⟨h₁, h₂⟩ := sideCollarSub_mem_compress τ v ⟨h.1, h.2.1, h.2.2.1⟩
  refine ⟨h₁, h₂.1, h₂.2, fun p ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := mem_iUnion.1 p.2
  obtain ⟨q, -, -, hv⟩ := exists_oldPoint_compress
    (ρ := forgetCollar (τ : StructuredFamily (fieldStructure (collarType X)) _ _ _)) hγ
  exact (congrArg Structured.Excision.codim hv).trans_le (h.2.2.2 q)

omit [TopologicalSpace B] in
variable (π B₁) in
/-- The collar families without deepest stratum on the side are collar families on it. -/
theorem sideLowerSub_le_sideCollarSub {π : X.Frame (Fin.last k).succ → B} :
    clopenPart (collarLowerSub X) (topSide π B₁) false ≤
      clopenPart (collarSub X) (topSide π B₁) false :=
  fun _ _ _ h ↦ ⟨h.1, h.2.1, h.2.2.1⟩

variable (π B₁) in
/-- The families without points on the side are wall classes on it. -/
theorem sideEmptySub_le_sideWallSub : sideEmptySub π hπ B₁ ≤ sideWallSub π hπ B₁ :=
  fun _ _ z h ↦ ⟨classEmptySub_le _ _ z h.1, h.2⟩

include hne in
/-- The two maps commute with the inclusions. -/
theorem sideToCollarLower_homOfLE :
    sideToCollarLower hπ hne ≫ Local.Sub.homOfLE (sideLowerSub_le_sideCollarSub B₁) =
      Local.Sub.homOfLE (sideEmptySub_le_sideWallSub π hπ B₁) ≫ sideToCollar hπ hne :=
  (cancel_mono (sideCollarSub π B₁).ι).1 rfl

end CobordismSingularities.Collar
