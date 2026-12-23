/-
Colimits of orthogonal spectra with compactly generated weak Hausdorff levels.
-/
import Canon.Lemmas.ComplementaryLemmas.OrthogonalSmash.Existence
import Mathlib.CategoryTheory.Limits.HasLimits

/-!
# Colimits of orthogonal spectra

The orthogonal spectra with compactly generated weak Hausdorff levels have all small colimits.  The
colimit of a diagram consists of the points of its spectra; two points are equal if every cocone
sends them to the same point.

## Main statements

* `hasColimits_convenientSpectrum`: the existence of colimits.
-/

universe u

open CategoryTheory KTop Limits OnePoint OrthogonalSpectrum Topology

namespace ComplementaryLemmas.OrthogonalSmash

variable {J : Type u} [Category.{u} J] (F : J ⥤ ConvenientSpectrum.{u})

/-- The points at level `k` of the spectra of a diagram, and one further point. -/
abbrev DiagramPoint (k : ℕ) : Type u := (Σ j, (F.obj j).obj.X k) ⊕ PUnit.{u + 1}

variable {F} in
/-- The image of a point of the diagram under a cocone; the further point goes to the basepoint. -/
def evalCocone (c : Cocone F) {k : ℕ} (w : DiagramPoint F k) : c.pt.obj.X k :=
  w.elim (fun p => (c.ι.app p.1).hom.f k p.2) fun _ => c.pt.obj.base k

variable {F} in
theorem continuous_evalCocone (c : Cocone F) (k : ℕ) :
    Continuous (evalCocone c : DiagramPoint F k → c.pt.obj.X k) :=
  (continuous_sigma fun j => (c.ι.app j).hom.continuous_f k).sumElim continuous_const

/-- Two points of the diagram are identified if every cocone sends them to the same point. -/
def pointSetoid (k : ℕ) : Setoid (DiagramPoint F k) where
  r w w' := ∀ c : Cocone F, evalCocone c w = evalCocone c w'
  iseqv := ⟨fun _ _ => rfl, fun h c => (h c).symm, fun h h' c => (h c).trans (h' c)⟩

variable {F}

/-- The action of `O(k)` on the points of the diagram. -/
def actPoint {k : ℕ} (C : Matrix.orthogonalGroup (Fin k) ℝ) : DiagramPoint F k → DiagramPoint F k :=
  Sum.map (Sigma.map id fun j => (F.obj j).obj.act k C) id

/-- The structure maps on the points of the diagram. -/
def σPoint {k p l : ℕ} (h : k + p = l) (w : DiagramPoint F k) (v : OnePoint (Fin p → ℝ)) :
    DiagramPoint F l :=
  Sum.map (Sigma.map id fun j x => (F.obj j).obj.σ k p l h x v) id w

variable (c : Cocone F)

theorem evalCocone_actPoint {k : ℕ} (C : Matrix.orthogonalGroup (Fin k) ℝ) (w : DiagramPoint F k) :
    evalCocone c (actPoint C w) = c.pt.obj.act k C (evalCocone c w) := by
  rcases w with ⟨j, x⟩ | w
  exacts [(c.ι.app j).hom.f_act k C x, (c.pt.obj.act_base k C).symm]

theorem evalCocone_σPoint {k p l : ℕ} (h : k + p = l) (w : DiagramPoint F k)
    (v : OnePoint (Fin p → ℝ)) :
    evalCocone c (σPoint h w v) = c.pt.obj.σ k p l h (evalCocone c w) v := by
  rcases w with ⟨j, x⟩ | w
  exacts [(c.ι.app j).hom.f_σ k p l h x v, (c.pt.obj.σ_base k p l h v).symm]

variable (F)

/-- A map on `DiagramPoint F k × L` is continuous if it is so on the parts. -/
theorem continuous_diagramPoint_prod {k : ℕ} {L W : Type*} [TopologicalSpace L]
    [TopologicalSpace W] {G : DiagramPoint F k × L → W}
    (h : ∀ j, Continuous fun p : (F.obj j).obj.X k × L => G (.inl ⟨j, p.1⟩, p.2))
    (h' : Continuous fun v : L => G (.inr PUnit.unit, v)) : Continuous G := by
  rw [← Homeomorph.sumProdDistrib.symm.comp_continuous_iff']
  exact continuous_sum_dom.2 ⟨continuous_sigma_prod h, h'.comp continuous_snd⟩

/-- The spectrum of the points of the diagram. -/
def colimitSpectrum : OrthogonalSpectrum.{u} where
  X k := Quotient (pointSetoid F k)
  base k := ⟦.inr PUnit.unit⟧
  act k C := Quotient.map (actPoint C) fun _ _ h c => by
    rw [evalCocone_actPoint, evalCocone_actPoint, h c]
  σ k p l h z v := Quotient.map (σPoint h · v) (fun _ _ h c => by
    simp only [evalCocone_σPoint, h c]) z
  act_one k := Quotient.ind fun w => Quotient.sound fun c => by
    rw [evalCocone_actPoint, c.pt.obj.act_one]
  act_mul k A B := Quotient.ind fun w => Quotient.sound fun c => by
    simp only [evalCocone_actPoint, c.pt.obj.act_mul]
  act_base _ _ := rfl
  continuous_act k := by
    have := compactSpace_orthogonalGroup k
    refine isQuotientMap_quotient_mk'.continuous_lift_prod_right (continuous_quotient_mk'.comp ?_)
    exact (continuous_diagramPoint_prod F (G := fun p : DiagramPoint F k ×
      Matrix.orthogonalGroup (Fin k) ℝ => actPoint p.2 p.1) (fun j => continuous_inl.comp
        (continuous_sigmaMk.comp (((F.obj j).obj.continuous_act k).comp continuous_swap)))
          continuous_const).comp continuous_swap
  continuous_σ k p l h := isQuotientMap_quotient_mk'.continuous_lift_prod_left
    (continuous_quotient_mk'.comp (continuous_diagramPoint_prod F
      (G := fun q : DiagramPoint F k × OnePoint (Fin p → ℝ) => σPoint h q.1 q.2)
      (fun j => continuous_inl.comp
        (continuous_sigmaMk.comp ((F.obj j).obj.continuous_σ k p l h))) continuous_const))
  σ_base _ _ _ _ _ := rfl
  σ_infty k p l h := Quotient.ind fun w => Quotient.sound fun c => by
    simp only [evalCocone_σPoint, c.pt.obj.σ_infty]
    rfl
  σ_zero k := Quotient.ind fun w => Quotient.sound fun c => by
    simp only [evalCocone_σPoint, c.pt.obj.σ_zero]
  σ_assoc k p q l r h₁ h₂ := Quotient.ind fun w a b => Quotient.sound fun c => by
    simp only [evalCocone_σPoint]
    exact c.pt.obj.σ_assoc k p q l r h₁ h₂ _ a b
  σ_equivariant k p l h A B C hC := Quotient.ind fun w v => Quotient.sound fun c => by
    simp only [evalCocone_σPoint, evalCocone_actPoint]
    exact c.pt.obj.σ_equivariant k p l h A B C hC _ v

theorem hasConvenientLevels_colimitSpectrum : HasConvenientLevels (colimitSpectrum F) := by
  have hF : ∀ j k, IsGeneratedBy KTest.{u} ((F.obj j).obj.X k) := fun j k =>
    (KTop.isGeneratedBy_iff _).2 ((F.obj j).property k).1
  have hl : ∀ k, IsGeneratedBy KTest.{u} (Quotient (pointSetoid F k)) := fun k => inferInstance
  refine fun k => ⟨(KTop.isGeneratedBy_iff _).1 (hl k), ?_⟩
  have hc : ∀ c : Cocone F, IsGeneratedBy KTest.{u} (c.pt.obj.X k) := fun c =>
    (KTop.isGeneratedBy_iff _).2 (c.pt.property k).1
  exact KTopStar.wh_of_jointly_injective (X := GeneratedByTopCat.of (Quotient (pointSetoid F k)))
    (C := fun c : Cocone F => GeneratedByTopCat.of (c.pt.obj.X k))
    (fun c => (c.pt.property k).2)
    (fun c => KTop.mk (Quotient.lift (evalCocone c) fun _ _ h => h c)
      ((continuous_evalCocone c k).quotient_lift _))
    (Quotient.ind fun w => Quotient.ind fun w' h => Quotient.sound fun c => h c)

/-- The cocone of the spectrum of the points of the diagram. -/
def colimitCocone : Cocone F where
  pt := ⟨colimitSpectrum F, hasConvenientLevels_colimitSpectrum F⟩
  ι :=
    { app j := ObjectProperty.homMk
        { f := fun _ x => ⟦.inl ⟨j, x⟩⟧
          continuous_f := fun _ => continuous_quotient_mk'.comp
            (continuous_inl.comp continuous_sigmaMk)
          f_base := fun k => Quotient.sound fun c => (c.ι.app j).hom.f_base k
          f_act := fun _ _ _ => rfl
          f_σ := fun _ _ _ _ _ _ => rfl }
      naturality _ _ f := ObjectProperty.hom_ext _ (OrthogonalSpectrum.hom_ext (funext fun k =>
        funext fun x => Quotient.sound fun c => congrArg (fun φ => φ.hom.f k x) (c.w f))) }

/-- The spectrum of the points of the diagram is its colimit. -/
def isColimitColimitCocone : IsColimit (colimitCocone F) where
  desc c := ObjectProperty.homMk
    { f := fun _ => Quotient.lift (evalCocone c) fun _ _ h => h c
      continuous_f := fun k => (continuous_evalCocone c k).quotient_lift _
      f_base := fun _ => rfl
      f_act := fun _ C => Quotient.ind (evalCocone_actPoint c C)
      f_σ := fun _ _ _ h => Quotient.ind (evalCocone_σPoint c h) }
  fac _ _ := rfl
  uniq c m h := ObjectProperty.hom_ext _ (OrthogonalSpectrum.hom_ext (funext fun k =>
    funext (Quotient.ind fun w => by
      rcases w with ⟨j, x⟩ | w
      exacts [congrArg (fun φ => φ.hom.f k x) (h j), m.hom.f_base k])))

/-- The orthogonal spectra with compactly generated weak Hausdorff levels have all colimits. -/
instance hasColimits_convenientSpectrum : HasColimits ConvenientSpectrum.{u} :=
  ⟨fun _ _ => ⟨fun F => ⟨⟨colimitCocone F, isColimitColimitCocone F⟩⟩⟩⟩

end ComplementaryLemmas.OrthogonalSmash
