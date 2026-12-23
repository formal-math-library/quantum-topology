import Canon.CobordismSingularities.Structured.Proofs.Collar.ClassOrbits
import Canon.CobordismSingularities.Structured.Proofs.Collar.Export
import Canon.CobordismSingularities.Structured.Proofs.Collar.FrameCollar
import Canon.CobordismSingularities.Structured.Proofs.Collar.LinkedFrames
import Canon.CobordismSingularities.Structured.Proofs.Collar.RotationStable

/-!
# Lifting the pairing with frames to collar families

Give every simplex of a space with rotations over the frames of the deepest bundle walls along its
frames, compatibly with the maps of simplices and with the rotations.  When identifications over
class configurations give collar families, a configuration of the point datum and such a simplex
have one collar family, natural and invariant: the orbits map to the collar families.

## Main definitions

* `CobordismSingularities.Collar.HasRecordedFamilies X`: identifications give collar families.
* `CobordismSingularities.Collar.IsSimplexWalls v W`: walls along the frames of every simplex.
* `CobordismSingularities.Collar.frameLift`: the map out of the orbits.

## Main results

* `CobordismSingularities.Collar.isFrameCollar_frameLift`: the map on a representative.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open HigherBord CobordismLow
open CobordismLow.Opens (fieldBord value)
open CobordismSingularities.Excision (isPartRestriction_reindex)
open CobordismSingularities.Structured.Excision (ConfigShape Walls rotWalls collarType collarSub
  collarLowerSub forgetCollar)

noncomputable section

namespace CobordismSingularities.Collar

variable {n k : ℕ} {X : ConfigShape n (k + 1)}
  [ContinuousSMul (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) (X.Frame (Fin.last k).succ)]

variable (X) in
/-- Identifications over class configurations of the point datum over linked frames give collar
families with their walls recorded. -/
def HasRecordedFamilies : Prop :=
  ∀ ⦃m : ℕ⦄ ⦃K : Fin n → ℕ⦄ ⦃a : SimplexCategory⦄ (σ : StructuredFamily
    (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K a)
    (ω : Point n a.len → X.Frame (Fin.last k).succ → Walls n),
    IsClassConfig σ → (∀ β, ∀ z ∈ liftStrata σ β, IsLinked X z.2.2) → IsIdentification σ ω →
      ∃ τ : StructuredFamily (fieldStructure (collarType X)) m K a,
        Structured.Excision.IsConfig (forgetCollar τ) ∧ Structured.Excision.IsCollarFamily τ ∧
          IsShadow σ τ ∧ IsRecordedBy τ ω

variable {S : SSet.{0}} [ModObj (extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)) S]

/-- Walls along the frames of every simplex: natural in the simplices and seen in rotated frames
over rotated simplices. -/
structure IsSimplexWalls (v : S ⟶ extComplex (X.Frame (Fin.last k).succ))
    (W : ∀ c : SimplexCategoryᵒᵖ, S.obj c → Canon.TopologicalSimplex c.unop.len → Walls n) :
    Prop where
  /-- They are walls along the frames. -/
  walls : ∀ c s, IsFrameWalls (stdRestrict (v.app c s)) (W c s)
  /-- They pull back along maps of simplices. -/
  natural : ∀ (c c' : SimplexCategoryᵒᵖ) (f : c ⟶ c') s,
    W c' (S.map f s) = W c s ∘ Canon.TopologicalSimplex.map f.unop
  /-- Rotated simplices have rotated walls. -/
  smul : ∀ c (g : (extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)).obj c) s,
    W c (smulApp (extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)) S g s) =
      fun t ↦ rotWalls (c := (Fin.last k).succ) (stdRestrict g t) (W c s t)

omit [ContinuousSMul (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)
  (X.Frame (Fin.last k).succ)] in
/-- Walls along the frames restrict along equivariant maps, as to a part of the simplices. -/
theorem IsSimplexWalls.comp {v : S ⟶ extComplex (X.Frame (Fin.last k).succ)}
    {W : ∀ c : SimplexCategoryᵒᵖ, S.obj c → Canon.TopologicalSimplex c.unop.len → Walls n}
    (h : IsSimplexWalls v W) {S' : SSet.{0}}
    [ModObj (extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)) S'] (ι : S' ⟶ S)
    [IsModHom (extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)) ι] :
    IsSimplexWalls (ι ≫ v) fun c s ↦ W c (ι.app c s) where
  walls c s := h.walls c _
  natural c c' f s := by
    rw [NatTrans.naturality_apply ι f s]
    exact h.natural c c' f _
  smul c g s := by
    rw [CobordismLow.app_smulApp ι g s]
    exact h.smul c g _

variable {v : S ⟶ extComplex (X.Frame (Fin.last k).succ)}
  [IsModHom (extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)) v]
  {W : ∀ c : SimplexCategoryᵒᵖ, S.obj c → Canon.TopologicalSimplex c.unop.len → Walls n}
  [T2Space (X.Frame (Fin.last k).succ)]
  (hfree : ∀ (g : Matrix.orthogonalGroup (Fin (n - (Fin.last k).succ)) ℝ)
    (f : X.Frame (Fin.last k).succ), g • f = f → g = 1)
  (hk : k < n) (hex : HasRecordedFamilies X) (hW : IsSimplexWalls v W)
  (hlink : ∀ c s t, IsLinked X (stdRestrict (v.app c s) t))

include hfree hk hex hW hlink in
omit [IsModHom (extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)) v] in
/-- **A configuration and a simplex with walls have a collar family.** -/
theorem exists_isFrameCollar {m : ℕ} {K : Fin n → ℕ} {c : SimplexCategoryᵒᵖ}
    {σ : StructuredFamily (fieldStructure (Excision.configType (pointShape n k))) m K c.unop}
    (hσ : Excision.IsConfig σ) (s : S.obj c) :
    ∃ τ, IsFrameCollar (stdRestrict (v.app c s)) (W c s) σ τ := by
  have : ContinuousSMul (Matrix.orthogonalGroup (Fin (n - (Fin.last k).succ)) ℝ)
      (X.Frame (Fin.last k).succ) :=
    ‹ContinuousSMul (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) (X.Frame (Fin.last k).succ)›
  have hl : ∀ β, ∀ z ∈ liftStrata (pairField (classPairMap (pointShape n k)
      (X.Frame (Fin.last k).succ)) isAdmissible_classPairMap (stdRestrict (v.app c s)) σ) β,
      IsLinked X z.2.2 := fun β z hz ↦ by
    obtain ⟨q, -, he⟩ := (mem_liftStrata_pairField_iff _ σ β z).1 hz
    obtain ⟨g, -, hu⟩ := classMk_eq_classMk_iff.1 he
    exact hu ▸ (isLinked_smul_iff X g _).2 (hlink c s z.1.2)
  obtain ⟨τ, h₁, h₂, h₃, h₄⟩ := hex _ _
    (isClassConfig_pairField (isRotationStable_pointShape hk) (stdRestrict (v.app c s)) hσ)
    hl (isIdentification_frameIdentification σ hfree hk hσ (hW.walls c s))
  exact ⟨τ, h₁, h₂, h₃, h₄⟩

/-- The collar family of a configuration and a simplex with walls, at an index. -/
def framePairing (d : Local.Index n) :
    (Excision.configSub (pointShape n k)).toDiagram.obj d ⊗ S ⟶
      (collarSub X).toDiagram.obj d where
  app c := ↾fun z ↦ ⟨(exists_isFrameCollar hfree hk hex hW hlink z.1.2 z.2).choose,
    (exists_isFrameCollar hfree hk hex hW hlink z.1.2 z.2).choose_spec.collar,
    (exists_isFrameCollar hfree hk hex hW hlink z.1.2 z.2).choose_spec.config⟩
  naturality c c' f := by
    ext z
    refine Subtype.ext ?_
    have h := (exists_isFrameCollar hfree hk hex hW hlink z.1.2 z.2).choose_spec
    have h' := (exists_isFrameCollar hfree hk hex hW hlink
      ((((Excision.configSub (pointShape n k)).toDiagram.obj d).map f z.1)).2
      (S.map f z.2)).choose_spec
    refine h'.eq ?_
    have hu : stdRestrict (v.app c' (S.map f z.2)) =
        (stdRestrict (v.app c z.2)).comp (Canon.TopologicalSimplex.map f.unop) := by
      rw [NatTrans.naturality_apply v f z.2]
      exact stdRestrict_map _ f.unop
    rw [hu, hW.natural]
    exact h.of_restriction (isPartRestriction_reindex _ _ _ f.unop)
      (isPartRestriction_reindex _ _ _ f.unop)
      (congrArg (fun I : IntervalGrid _ _ ↦ I.reindex (fun _ ↦ OrderHom.id) f.unop)
        h.shadow.intervals_eq)

omit [IsModHom (extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)) v] in
/-- The pairing picks the collar family on every pair. -/
theorem isFrameCollar_framePairing (d : Local.Index n) (c : SimplexCategoryᵒᵖ)
    (x : ((Excision.configSub (pointShape n k)).toDiagram.obj d).obj c) (s : S.obj c) :
    IsFrameCollar (stdRestrict (v.app c s)) (W c s) x.1
      ((framePairing hfree hk hex hW hlink d).app c (x, s)).1 :=
  (exists_isFrameCollar hfree hk hex hW hlink x.2 s).choose_spec

omit [IsModHom (extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)) v] in
/-- The pairing is natural in the indices. -/
theorem framePairing_natural (d d' : Local.Index n) (f : d ⟶ d') :
    (Excision.configSub (pointShape n k)).toDiagram.map f ▷ _ ≫
        framePairing hfree hk hex hW hlink d' =
      framePairing hfree hk hex hW hlink d ≫ (collarSub X).toDiagram.map f := by
  ext c z
  refine Subtype.ext ?_
  have h := isFrameCollar_framePairing hfree hk hex hW hlink d c z.1 z.2
  have h' := isFrameCollar_framePairing hfree hk hex hW hlink d' c
    (((Excision.configSub (pointShape n k)).toDiagram.map f).app c z.1) z.2
  refine h'.eq ?_
  have e := fun {D : FieldType n} (σ : ((fieldBord D).obj d).obj c) ↦
    Opens.fieldBord_map_apply f σ
  show IsFrameCollar _ _ (((fieldBord _).map f).app c z.1.1)
    (((fieldBord _).map f).app c _)
  rw [e, e]
  have hu : (stdRestrict (v.app c z.2)).comp (Canon.TopologicalSimplex.map (𝟙 c.unop)) =
      stdRestrict (v.app c z.2) := by ext; simp
  have hw : W c z.2 ∘ Canon.TopologicalSimplex.map (𝟙 c.unop) = W c z.2 := by funext; simp
  rw [← hu, ← hw]
  exact h.of_restriction (isPartRestriction_reindex _ _ _ _) (isPartRestriction_reindex _ _ _ _)
    (congrArg (fun I : IntervalGrid _ _ ↦ I.reindex (fun i ↦ (f.2.unop i).toOrderHom) (𝟙 c.unop))
      h.shadow.intervals_eq)

/-- Pairs moved by the same matrices have one collar family. -/
theorem framePairing_invariant (d : Local.Index n) (c : SimplexCategoryᵒᵖ)
    (g : (extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)).obj c)
    (x : ((Excision.configSub (pointShape n k)).toDiagram.obj d).obj c) (s : S.obj c) :
    letI := configModObj (isRotationStable_pointShape hk)
    (framePairing hfree hk hex hW hlink d).app c
        (smulApp (extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)) _ g x,
          smulApp (extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)) S g s) =
      (framePairing hfree hk hex hW hlink d).app c (x, s) := by
  let _ := configModObj (isRotationStable_pointShape hk) (n := n)
  refine Subtype.ext ?_
  refine (isFrameCollar_framePairing hfree hk hex hW hlink d c _ _).eq ?_
  rw [hW.smul]
  exact (isFrameCollar_framePairing hfree hk hex hW hlink d c x s).rotate (stdRestrict g)
    fun t ↦ DFunLike.congr_fun (congrArg stdRestrict
      (app_smulApp v g s)) t

/-- **The lift on configurations.** -/
def frameLift : configOrbitsWith (isRotationStable_pointShape hk) S ⟶ (collarSub X).toDiagram :=
  letI := configModObj (isRotationStable_pointShape hk) (n := n)
  haveI := configIsModHom (isRotationStable_pointShape hk) (n := n)
  PairOrbit.desc (framePairing hfree hk hex hW hlink) (framePairing_natural hfree hk hex hW hlink)
    (framePairing_invariant hfree hk hex hW hlink)

/-- The lift on a representative. -/
theorem isFrameCollar_frameLift (d : Local.Index n) (c : SimplexCategoryᵒᵖ)
    (x : ((Excision.configSub (pointShape n k)).toDiagram.obj d).obj c) (s : S.obj c) :
    IsFrameCollar (stdRestrict (v.app c s)) (W c s) x.1
      (((frameLift hfree hk hex hW hlink).app d).app c (Quot.mk _ (x, s))).1 :=
  isFrameCollar_framePairing hfree hk hex hW hlink d c x s

end CobordismSingularities.Collar
