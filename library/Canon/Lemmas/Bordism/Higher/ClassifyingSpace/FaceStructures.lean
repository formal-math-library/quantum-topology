/-
Structures over the faces of a family of oriented bordisms.
-/
import Canon.Lemmas.Bordism.Higher.ClassifyingSpace.StructureLifts
import Canon.Lemmas.Bordism.Higher.StrStabilize
import Canon.Lemmas.CobordismProgram.StrictLifts.Serre

/-!
# Structures over the faces

Structures over the faces of a family of oriented bordisms that agree where two faces meet extend to
a structure for the whole family.

## Main results

* `HigherBord.exists_extend_faces`
-/

open Bundle Module Set Topology Filter

noncomputable section

namespace HigherBord

variable {r n d l : ℕ} {k : Fin d → ℕ} {X : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle (EuclideanSpace ℝ (Fin n)) E]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E] {ω : ∀ x, (Fin n → E x) → SignType}

/-- The projection to a face. -/
def Total.faceProj (j : Fin (l + 2)) (x : Total r d (l + 1)) : Total r d l :=
  (x.1, x.2.1, ExtSimplex.faceProj j x.2.2)

theorem Total.map_faceProj {j : Fin (l + 2)} {x : Total r d (l + 1)} (hx : x.2.2.1 j = 0) :
    Total.map j.succAbove (Total.faceProj j x) = x :=
  Prod.ext rfl (Prod.ext rfl (ExtSimplex.map_faceProj j _ hx))

theorem Total.faceProj_map (j : Fin (l + 2)) (x : Total r d l) :
    Total.faceProj j (Total.map j.succAbove x) = x :=
  Prod.ext rfl (Prod.ext rfl (ExtSimplex.faceProj_map j _))

/-- Structures over the faces that agree where two faces meet extend to the family. -/
theorem exists_extend_faces (hω : IsUniversalOrientation ω) {σ : PBordSimplex r n d k (l + 1)}
    {f : verticalTuples (Fin n) σ.M → SignType} (hf : (orientedKind n k).Mem σ f)
    {ρ : Fin (l + 2) → StrSimplex (EuclideanSpace ℝ (Fin n)) E r n d k l}
    (hρ : ∀ j, (ρ j).toPBordSimplex = σ.spatial j.succAbove)
    (hs : ∀ j q hq hq', (ρ j).sign ω ⟨q, hq⟩ = f ⟨(Total.map j.succAbove q.1, q.2), hq'⟩)
    (hij : ∀ i j x v, x.2.2.1 i = 0 → x.2.2.1 j = 0 → ∀ hi hj,
      (ρ i).total ⟨(Total.faceProj i x, v), hi⟩ = (ρ j).total ⟨(Total.faceProj j x, v), hj⟩) :
    ∃ τ : StrSimplex (EuclideanSpace ℝ (Fin n)) E r n d k (l + 1), τ.toPBordSimplex = σ ∧
      (∀ q hq, τ.sign ω q = f ⟨q.1, hq⟩) ∧ ∀ j, τ.spatial j.succAbove = ρ j := by
  have hM : ∀ j x, x ∈ (ρ j).M ↔ Total.map j.succAbove x ∈ σ.M := fun j x => by
    rw [hρ]
    rfl
  have hv : ∀ j x, x ∈ (ρ j).M →
      verticalSpace (ρ j).M x = verticalSpace σ.M (Total.map j.succAbove x) := fun j x hx => by
    rw [hρ]
    exact σ.verticalSpace_spatial _ _ ((hM j x).1 hx)
  have hMf : ∀ j (x : σ.M), x.1.2.2.1 j = 0 → Total.faceProj j x.1 ∈ (ρ j).M := fun j x hx => by
    rw [hM, Total.map_faceProj hx]
    exact x.2
  have hvf : ∀ j (x : σ.M), x.1.2.2.1 j = 0 →
      verticalSpace (ρ j).M (Total.faceProj j x.1) = verticalSpace σ.M x := fun j x hx => by
    rw [hv j _ (hMf j x hx), Total.map_faceProj hx]
  -- the structures over the faces, as functions of the projected vectors
  have hvb : ∀ j (x : σ.M), x.1.2.2.1 j = 0 → ∀ v : verticalSpace σ.M x,
      (Total.faceProj j x.1, (v : (Fin r → ℝ) × (Fin d → ℝ))) ∈ verticalBundle (ρ j).M :=
    fun j x hx v => ⟨hMf j x hx, (hvf j x hx).ge v.2⟩
  let D (j) (x : σ.M) (hx : x.1.2.2.1 j = 0) :
      X × ((Fin r → ℝ) × (Fin d → ℝ) → TotalSpace (EuclideanSpace ℝ (Fin n)) E) :=
    ((ρ j).base ⟨_, hMf j x hx⟩, fun v =>
      (ρ j).total ⟨_, hvb j x hx (StructureExtension.proj σ x v)⟩)
  have hD : ∀ x : σ.M, ∃ y, ∀ j hj, y = D j x hj := fun x => by
    by_cases hx : ∃ i, x.1.2.2.1 i = 0
    · obtain ⟨i, hi⟩ := hx
      refine ⟨D i x hi, fun j hj => Prod.ext ?_ (funext fun v => hij i j x _ hi hj _ _)⟩
      exact congrArg TotalSpace.proj (hij i j x _ hi hj (hvb i x hi 0) (hvb j x hj 0))
    · exact ⟨((hasCubeLifts_structurePoint hω hf).nonempty x).some.1.2,
        fun j hj => (hx ⟨j, hj⟩).elim⟩
  choose g hg using hD
  have hgc : ContinuousOn g {x | ∃ i, x.1.2.2.1 i = 0} := by
    rw [ofPred_exists]
    refine (locallyFinite_of_finite _).continuousOn_iUnion (fun j => isClosed_eq
      ((continuous_apply j).comp (continuous_subtype_val.comp (by fun_prop))) continuous_const)
        fun j => continuousOn_iff_continuous_domRestrict.2 ?_
    have hφ : Continuous fun y : ({y | y.1.2.2.1 j = 0} : Set σ.M) => Total.faceProj j y.1.1 :=
      Continuous.prodMk (by fun_prop) (Continuous.prodMk (by fun_prop)
        ((ExtSimplex.continuous_faceProj j).comp (by fun_prop)))
    refine Continuous.congr (f := fun y : ({y | y.1.2.2.1 j = 0} : Set σ.M) => D j y.1 y.2)
      (((ρ j).continuous_base.comp (hφ.subtype_mk _)).prodMk (continuous_pi fun v => ?_))
        fun y => (hg y.1 j y.2).symm
    exact (ρ j).continuous_total.comp ((hφ.prodMk ((StructureExtension.continuous_proj σ v).comp
      continuous_subtype_val)).subtype_mk _)
  have hgm : ∀ x : σ.M, (∃ i, x.1.2.2.1 i = 0) → (x, g x) ∈ structureSpace σ f ω := by
    rintro x ⟨j, hj⟩
    rw [hg x j hj]
    refine ⟨(LinearEquiv.ofEq _ _ (hvf j x hj).symm).trans ((ρ j).triv ⟨_, hMf j x hj⟩),
      fun v => ?_, fun v => rfl⟩
    have hm := Total.map_faceProj hj
    refine (hs j (Total.faceProj j x.1, fun i => v i) ⟨hMf j x hj, fun i => (hvb j x hj (v i)).2⟩
      ⟨hm.symm ▸ x.2, fun i => hm.symm ▸ (v i).2⟩).trans ?_
    exact congrArg f (Subtype.ext (Prod.ext hm rfl))
  obtain ⟨τ, hτ, hτf, hτg⟩ := exists_extend_of_mem_structureSpace hω hf hgc hgm
  refine ⟨τ, hτ, hτf, fun j => StrSimplex.ext_total ?_ fun q hq hq' => ?_⟩
  · exact (congrArg (PBordSimplex.spatial j.succAbove) hτ).trans (hρ j).symm
  · have h₀ : (Total.map j.succAbove q.1).2.2.1 j = 0 := ExtSimplex.map_succAbove_val_self j q.1.2.2
    have hx := (hM j _).1 hq'.1
    refine (hτg ⟨_, hx⟩ ⟨j, h₀⟩ q.2 ⟨hq.1, (τ.toPBordSimplex.verticalSpace_spatial j.succAbove q.1
      hq.1).le hq.2⟩).trans ?_
    rw [hg _ j h₀]
    refine (ρ j).total_congr (Prod.ext (Total.faceProj_map j q.1) ?_)
    exact congrArg Subtype.val (StructureExtension.proj_apply σ ⟨_, hx⟩ ⟨q.2, hv j _ hq'.1 ▸ hq'.2⟩)

end HigherBord
