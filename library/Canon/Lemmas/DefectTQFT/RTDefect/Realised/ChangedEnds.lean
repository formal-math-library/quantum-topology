/-
Defect cobordisms from subdivided ones.
-/
import Canon.Lemmas.FurtherTheory.PointDefects.StarComplement
import Canon.Lemmas.FurtherTheory.PointDefects.Subdivisions
import Canon.Lemmas.FurtherTheory.RTDefect.Category.Composites
import Canon.Lemmas.FurtherTheory.RTDefect.LagrangianChange

/-!
# Defect cobordisms from subdivided ones

If a subdivision of a decorated bordism is the complex of a defect cobordism, between two defect
surfaces with their triangulations subdivided in the same way, then the bordism itself represents
the morphism of a defect cobordism between the surfaces: the cylinders that change the
triangulations back are glued to the ends.

## Main results

* `DefectTQFT.RTDefect.exists_toHom_eq_of_isSubdivision`.
-/

open Finset CategoryTheory DefectTQFT DefectTQFT.StratifiedComplex FurtherTheory
  FurtherTheory.RTDefect
open FieldTheoryResults.RTDefect (realise surfaceSpace)

universe u

/-- The map of an end of a subdivision is linear on simplices. -/
theorem FurtherTheory.RTDefect.IsAlong.exists_evalAt {n c c' : ℕ} {L : Fin (n + 1) → Type u}
    {P A : StratifiedComplex L c} {R R' : StratifiedComplex L c'} {m m' : ℕ → ℕ} {C : Iso A P}
    {g : ℕ → ℕ → ℝ} (hC : ∀ x, (C.toHomeomorph x).1 = evalAt A g x) (hm : Marks R A m)
    (hm' : Marks R' P m') {h : R.Space → R'.Space} (k : IsAlong C m m' h) :
    ∃ g' : ℕ → ℕ → ℝ, ∀ x, (h x).1 = evalAt R g' x := by
  refine ⟨fun v u => if u ∈ R'.vertexFinset then g (m v) (m' u) else 0, fun x => funext fun u => ?_⟩
  obtain ⟨y, hy⟩ := hm.exists_point x
  have hx := k x y hy
  rw [hC, PointDefects.evalAt_eq_of_markPoint (fun v hv => subset_vertexFinset (hm.image_mem {v}
    (mem_vertexFinset.1 hv)) (mem_image_of_mem m (mem_singleton_self v))) hy] at hx
  have hx' := congrFun hx (m' u)
  by_cases hu : u ∈ R'.vertexFinset
  · rw [markPoint_apply hm'.injOn hu] at hx'
    simp [evalAt, hu, ← hx']
  · simp [evalAt, hu, (h x).2.2.1 u hu]

namespace DefectTQFT.RTDefect

variable {D : DefectData.{u} 3} {S K : DefectSurface D} {M' N' : DefectObj D}

/-- **Defect cobordisms from subdivided ones.**  If a subdivision of a decorated bordism is the
complex of a defect cobordism between the subdivided defect surfaces, then the bordism represents
the morphism of a defect cobordism. -/
theorem exists_toHom_eq_of_isSubdivision (W : DefectBordism S.shape K.shape)
    {P' : DefectBordism M' N'} {C : Iso P'.complex W.complex} {g : ℕ → ℕ → ℝ}
    {a : Iso M'.complex S.shape.complex} {b : Iso N'.complex K.shape.complex}
    (hP : IsSubdivision P' W C g a b) {T : TriangulationB S.surface.carrier}
    {v : Fin T.numVertices → ℕ} {T' : TriangulationB K.surface.carrier}
    {v' : Fin T'.numVertices → ℕ} (h : IsRealisation M'.complex T v S.surface.orientation 2)
    (hS : ∀ x, realise h x = surfaceSpace S (a.toHomeomorph x))
    (h' : IsRealisation N'.complex T' v' K.surface.orientation 2)
    (hK : ∀ x, realise h' x = surfaceSpace K (b.toHomeomorph x))
    (X : DefectCobordism (retriangulate S M' h) (retriangulate K N' h')) (hX : X.shape = P') :
    ∃ M : DefectCobordism S K, M.shape.toHom = W.toHom := by
  obtain ⟨g₁, hg₁⟩ := hP.isAlong_in.exists_evalAt hP.isLinearChart.eval (marks_in P'.hasEnds)
    (marks_in W.hasEnds)
  obtain ⟨g₂, hg₂⟩ := hP.isAlong_out.exists_evalAt hP.isLinearChart.eval (marks_out P'.hasEnds)
    (marks_out W.hasEnds)
  obtain ⟨U, -, E, -, hi, ho⟩ := exists_changeIn a hg₁
  obtain ⟨V₀, _, E₁, hE₁, hi₁, ho₁⟩ := exists_changeOut a hg₁
  obtain ⟨U₀, _, E₂, hE₂, hi₂, ho₂⟩ := exists_changeIn b hg₂
  obtain ⟨⟨I, P, R, w, hR, hin, hout⟩, -, hI⟩ := exists_cylinder S 0
  obtain rfl : P = DefectBordism.cylinder S.shape := hI
  obtain ⟨V, -, hV⟩ := exists_retriangulated (S := S) (K := S)
    ⟨I, DefectBordism.cylinder S.shape, R, w, hR, hin, hout⟩ S.isRealisation h (f := id)
    (fun _ => rfl) hS V₀ E₁ hE₁ hi₁ ho₁
  obtain ⟨⟨I', P, R', w', hR', hin', hout'⟩, -, hI'⟩ := exists_cylinder K 0
  obtain rfl : P = DefectBordism.cylinder K.shape := hI'
  obtain ⟨Y, -, hY⟩ := exists_retriangulated (S := K) (K := K)
    ⟨I', DefectBordism.cylinder K.shape, R', w', hR', hin', hout'⟩ h' K.isRealisation hK (f' := id)
    (fun _ => rfl) U₀ E₂ hE₂ hi₂ ho₂
  obtain ⟨Z, hZ⟩ := exists_isGluing X Y
  obtain ⟨M, hM⟩ := exists_isGluing V Z
  subst hX
  subst hV
  subst hY
  have hZ' : Z.shape.toHom = X.shape.toHom ≫ Y.shape.toHom := Quotient.sound hZ.2
  have h₁ := toHom_comp_change a.toHomeomorph.toEquiv b hP.isoAlong ⟨E, hi, ho⟩ ⟨E₂, hi₂, ho₂⟩
  have h₂ := (toHom_change_comp a ⟨E, hi, ho⟩ ⟨E₁, hi₁, ho₁⟩).2
  refine ⟨M, Eq.trans (Quotient.sound hM.2) (Eq.trans (congrArg (V.shape.toHom ≫ ·)
    (hZ'.trans h₁.symm)) ?_)⟩
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ W.toHom) h₂).trans (Category.id_comp W.toHom))

end DefectTQFT.RTDefect
