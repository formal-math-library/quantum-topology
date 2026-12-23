/-
Affine torsors over filtered colimits of algebras come from the stages.
-/
import Canon.Lemmas.AffineGroup.Torsor.Model
import Canon.Lemmas.CommAlgCat.FinitePresentationColimit

/-!
# Affine torsors over filtered colimits

Let `G = Spec H` be smooth over a field and `B` a filtered colimit of algebras `B_j`.  A torsor
over `B` comes from a stage, as it has a model over an algebra of finite type.  The isomorphisms
of two torsors over a stage form an algebra of finite presentation, so two maps of torsors at a
stage into one over `B` factor through one map at a later stage, and two maps that agree over `B`
agree at a later stage.

## Main results

* `HopfAlgebra.AffineTorsor.exists_stage`
* `HopfAlgebra.AffineTorsor.Hom.exists_stage_cospan`
* `HopfAlgebra.AffineTorsor.Hom.exists_stage_eq`
-/

noncomputable section

universe w u

open CategoryTheory Limits TensorProduct

namespace HopfAlgebra.AffineTorsor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {J : Type w} [Category.{u} J]
  [IsFiltered J] [EssentiallySmall.{u} J] {F : J ⥤ CommAlgCat.{u} k} {c : Cocone F}

/-- **A torsor over a filtered colimit comes from a stage.** -/
theorem exists_stage [Algebra.Smooth k H] (hc : IsColimit c) (T : AffineTorsor k H c.pt) :
    ∃ (j : J) (T' : AffineTorsor k H (F.obj j)), Nonempty (Hom (c.ι.app j).hom T' T) := by
  obtain ⟨R, _, _, hR, ι, T₁, ⟨a⟩⟩ := exists_finiteType_model T
  have : Algebra.FinitePresentation k R := Algebra.FinitePresentation.of_finiteType.1 hR
  obtain ⟨j, g, hg⟩ := CommAlgCat.exists_stage_of_finitePresentation hc ι
  obtain ⟨e, -⟩ := (T₁.baseChangeHom g).existsUnique_extend (χ := (c.ι.app j).hom) (χ' := ι)
    (fun r => (hg r).symm) a
  exact ⟨j, T₁.baseChange g, ⟨e⟩⟩

namespace Hom

variable [Algebra.FinitePresentation k H] {i : J}

/-- **Two maps from a stage into a torsor over the colimit factor through a later stage.** -/
theorem exists_stage_cospan (hc : IsColimit c) {P Q : AffineTorsor k H (F.obj i)}
    {X : AffineTorsor k H c.pt} (h : Hom (c.ι.app i).hom P X) (h' : Hom (c.ι.app i).hom Q X) :
    ∃ (j : J) (f : i ⟶ j) (X' : AffineTorsor k H (F.obj j)) (g : Hom (F.map f).hom P X')
      (g' : Hom (F.map f).hom Q X') (t : Hom (c.ι.app j).hom X' X),
      t.toAlgHom.comp g.toAlgHom = h.toAlgHom ∧ t.toAlgHom.comp g'.toAlgHom = h'.toAlgHom := by
  have : Algebra.FinitePresentation (F.obj i) (isom P Q) :=
    P.isTorsor.finitePresentation_isomAlgebra Q.isTorsor
  obtain ⟨φ, hφ, -⟩ := existsUnique_point h h'
  obtain ⟨j, f, φ', hφ', hφφ'⟩ := CommAlgCat.exists_stage_over_of_finitePresentation hc
    (a := AlgHom.id k (F.obj i)) φ fun b => point_algebraMap h h' hφ b
  let X' := P.baseChange (F.map f).hom
  let g : Hom (F.map f).hom P X' := P.baseChangeHom _
  obtain ⟨g', hg'⟩ := exists_hom_of_point g φ' hφ'
  have hw : ∀ b, (c.ι.app i).hom b = (c.ι.app j).hom ((F.map f).hom b) := fun b =>
    congr(CommAlgCat.Hom.hom $(c.w f) b).symm
  obtain ⟨t, ht, -⟩ := g.existsUnique_extend hw h
  refine ⟨j, f, X', g, g', t, ht, ?_⟩
  refine congrArg Hom.toAlgHom (eq_of_point_eq (h := h) (h' := t.comp g' hw) (h'' := h') fun b => ?_)
  refine ((point_comp hg' t (g := h) (g' := t.comp g' hw) ht.symm rfl b).symm).trans ?_
  rw [hφφ' b]
  exact hφ b

/-- **Two maps between stages that agree over the colimit agree at a later stage.** -/
theorem exists_stage_eq (hc : IsColimit c) {j : J} {f : i ⟶ j} {P : AffineTorsor k H (F.obj i)}
    {Q : AffineTorsor k H (F.obj j)} (g g' : Hom (F.map f).hom P Q) {X : AffineTorsor k H c.pt}
    (t : Hom (c.ι.app j).hom Q X) (h : t.toAlgHom.comp g.toAlgHom = t.toAlgHom.comp g'.toAlgHom) :
    ∃ (l : J) (u : j ⟶ l),
      (Q.baseChangeHom (F.map u).hom).toAlgHom.comp g.toAlgHom =
        (Q.baseChangeHom (F.map u).hom).toAlgHom.comp g'.toAlgHom := by
  have : Algebra.FinitePresentation (F.obj i) (isom P P) :=
    P.isTorsor.finitePresentation_isomAlgebra P.isTorsor
  obtain ⟨φ, hφ, -⟩ := existsUnique_point g g
  obtain ⟨φ', hφ', -⟩ := existsUnique_point g g'
  have hpt : ∀ b, (c.ι.app j).hom (φ b) = (c.ι.app j).hom (φ' b) := fun b => by
    refine injective_algebraMap X ?_
    have hw : ∀ x, (c.ι.app i).hom x = (c.ι.app j).hom ((F.map f).hom x) := fun x =>
      congr(CommAlgCat.Hom.hom $(c.w f) x).symm
    exact (point_comp hφ t (g := t.comp g hw) (g' := t.comp g hw) rfl rfl b).trans
      (point_comp hφ' t (g := t.comp g hw) (g' := t.comp g hw) rfl h b).symm
  obtain ⟨l, v, hv⟩ := CommAlgCat.exists_stage_eq_of_finiteType hc
    (a := (F.map f).hom) φ φ' (fun b => point_algebraMap g g hφ b)
    (fun b => point_algebraMap g g' hφ' b) hpt
  let u := Q.baseChangeHom (F.map v).hom
  let w := (F.map v).hom.comp (F.map f).hom
  refine ⟨l, v, congrArg Hom.toAlgHom (eq_of_point_eq (h := u.comp g (χ := w) fun _ => rfl)
    (h' := u.comp g (χ := w) fun _ => rfl) (h'' := u.comp g' (χ := w) fun _ => rfl) fun b => ?_)⟩
  rw [← point_comp hφ u (g := u.comp g (χ := w) fun _ => rfl)
      (g' := u.comp g (χ := w) fun _ => rfl) rfl rfl b,
    ← point_comp hφ' u (g := u.comp g (χ := w) fun _ => rfl)
      (g' := u.comp g' (χ := w) fun _ => rfl) rfl rfl b, hv b]

end Hom

end HopfAlgebra.AffineTorsor

end
