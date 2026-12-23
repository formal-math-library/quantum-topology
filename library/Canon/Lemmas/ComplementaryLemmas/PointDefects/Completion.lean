import Canon.Lemmas.ComplementaryLemmas.PointDefects.Shells

/-!
# The completion of a defect theory by points

Every defect theory on data without points extends to a theory with points that is complete: its
labels of points are the invariant states on one sphere of each class, and a label goes to its state
on the boundary of the ball around a positive point.

## Main results

* `ComplementaryLemmas.PointDefects.exists_isPointComplete`: the completion of a theory by points.
-/

open CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.StratifiedComplex FurtherTheory
  FurtherTheory.PointDefects
open Functor.LaxMonoidal

noncomputable section

universe u w

namespace ComplementaryLemmas.PointDefects

variable {n : ℕ} {D : DefectTQFT.DefectData.{u} (n + 1)} [IsEmpty (D.Label 0)] {k : Type w}
  [Field k]

/-- The sphere of a label of points is that around a positive point. -/
theorem nonempty_iso_of_isPointBall {P : Type u} {σ : P → PointSphere D} {S : DefectObj D} {x : P}
    {B : DefectBordism (DefectObj.empty (withPoints σ)) ((addPoints σ).functor.obj S)}
    (hB : IsPointBall B (D := withPoints σ) x 1) : Nonempty (Iso (σ x).1.complex S.complex) :=
  equivalent_of_mapLabel (DefectMap.AddsPoints.injective (h := addPoints σ))
    (class_mk_eq_mk_iff.1 ((adjacency_withPoints_one x).symm.trans
      (class_mk_eq_of_isPointBall hB).symm))

/-- A theory extends to added points with given invariant states: around a positive point of label
`x` the ball has the state `s x`, read on its boundary. -/
theorem exists_extension_of_invariantStates {P : Type u} {σ : P → PointSphere D}
    (Z : DefectObj D ⥤ ModuleCat.{w} k) [Z.Braided] (s : ∀ x, invariantStates Z (σ x)) :
    ∃ (Z' : DefectObj (withPoints σ) ⥤ ModuleCat.{w} k) (_ : Z'.Braided)
      (e : (addPoints σ).functor ⋙ Z' ≅ Z), NatTrans.IsMonoidal e.hom ∧
        ∀ (x : P) (S : DefectObj D)
          (B : DefectBordism (DefectObj.empty (withPoints σ)) ((addPoints σ).functor.obj S)),
          IsPointBall B (D := withPoints σ) x 1 → ∀ f : Iso (σ x).1.complex S.complex,
            (e.hom.app S).hom (stateOf Z' B) = (Z.map (isoHom f)).hom (s x).1 := by
  have hiso (j : PointBall (addPoints σ)) (hj : j.sign = 1) :
      Nonempty (Iso (σ j.label).1.complex j.sphere.complex) := by
    obtain ⟨S, x, ε, B, hB⟩ := j
    obtain rfl : ε = 1 := hj
    exact nonempty_iso_of_isPointBall hB
  let ψ (j : PointBall (addPoints σ)) : 𝟙_ (ModuleCat.{w} k) ⟶ Z.obj j.sphere :=
    if hj : j.sign = 1 then ModuleCat.ofHom (LinearMap.toSpanSingleton k _
      ((Z.map (isoHom (hiso j hj).some)).hom (s j.label).1)) else 0
  obtain ⟨Z', hZ', e, he, hst⟩ := exists_extension_of_addsPoints (h := addPoints σ) Z ψ
    fun i j f hx hε => by
      obtain ⟨S, x, ε, B, hB⟩ := i
      obtain ⟨S', x', ε', B', hB'⟩ := j
      obtain rfl : x = x' := hx
      obtain rfl : ε = ε' := hε
      by_cases h : ε = 1
      · simp only [ψ, dif_pos h]
        refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
        refine (congrArg _ (one_smul k _)).trans (.trans ?_ (one_smul k _).symm)
        have := map_isoHom_eq (s x).2 ((hiso ⟨S, x, ε, B, hB⟩ h).some.trans f)
          (hiso ⟨S', x, ε, B', hB'⟩ h).some
        rwa [isoHom_trans, Z.map_comp] at this
      · simp only [ψ, dif_neg h, Limits.zero_comp]
  refine ⟨Z', hZ', e, he, fun x S B hB f => ?_⟩
  have := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (hst ⟨S, x, 1, B, hB⟩)) (1 : k)
  refine this.trans ?_
  simp only [ψ, dif_pos]
  exact (one_smul k _).trans (map_isoHom_eq (s x).2 _ f)

/-- **Every defect theory has a completion by points.**  A symmetric monoidal functor on the
bordisms over data without points extends to the bordisms with points, for suitable labels of
points, and the extension is complete for points. -/
theorem exists_isPointComplete [UnivLE.{w, u}] (Z : DefectObj D ⥤ ModuleCat.{w} k) [Z.Braided] :
    ∃ (P : Type u) (σ : P → PointSphere D) (Z' : DefectObj (withPoints σ) ⥤ ModuleCat.{w} k)
      (_ : Z'.Braided) (e : (addPoints σ).functor ⋙ Z' ≅ Z), NatTrans.IsMonoidal e.hom ∧
        IsPointComplete Z' := by
  let R (c : {c : Class D.Label 1 // ∃ S : PointSphere D, Class.mk S.1.complex = c}) :
    PointSphere D := c.2.choose
  have hR c : Class.mk (R c).1.complex = c.1 := c.2.choose_spec
  let σ (x : Σ c, Shrink.{u} (invariantStates Z (R c))) : PointSphere D := R x.1
  obtain ⟨Z', hZ', e, he, hst⟩ := exists_extension_of_invariantStates (σ := σ) Z
    fun x => (equivShrink _).symm x.2
  refine ⟨_, σ, Z', hZ', e, he, fun S φ hφ => ?_⟩
  have heS : Function.Injective (e.hom.app S.1).hom :=
    (ConcreteCategory.bijective_of_isIso (e.hom.app S.1)).1
  have hφ' : (e.hom.app S.1).hom φ ∈ invariantStates Z S := fun H hH =>
    (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (e.hom.naturality H)) φ).symm.trans
      (congrArg (e.hom.app S.1).hom (hφ H hH))
  let c : {c : Class D.Label 1 // ∃ S : PointSphere D, Class.mk S.1.complex = c} := ⟨_, S, rfl⟩
  obtain ⟨f⟩ := class_mk_eq_mk_iff.1 (hR c)
  have hinv : ∀ v, (Z.map (isoHom f)).hom ((Z.map (isoHom f.symm)).hom v) = v := fun v =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (Z.mapIso (isoOfIso f)).inv_hom_id) v
  have hinv' : ∀ v, (Z.map (isoHom f.symm)).hom ((Z.map (isoHom f)).hom v) = v := fun v =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (Z.mapIso (isoOfIso f)).hom_inv_id) v
  refine ⟨⟨c, equivShrink _ ⟨_, map_isoHom_mem hφ' f.symm⟩⟩, ⟨hR c, fun B hB => heS ?_⟩, ?_⟩
  · refine (hst _ _ B hB f).trans (Eq.trans ?_ (hinv _))
    exact congrArg (fun v : invariantStates Z (R c) => (Z.map (isoHom f)).hom v.1)
      (Equiv.symm_apply_apply _ _)
  · rintro ⟨c', y⟩ ⟨hc, hy⟩
    obtain rfl : c' = c := Subtype.ext ((hR c').symm.trans hc)
    obtain ⟨B, hB⟩ := exists_isPointBall ((addPoints σ).functor.obj S.1) ⟨c, y⟩ 1
      ((class_mk_eq_mk_iff.2 ((class_mk_eq_mk_iff.1 hc.symm).mapLabel _)).trans
        (adjacency_withPoints_one (σ := σ) ⟨c, y⟩).symm)
    refine congrArg (Sigma.mk c) ((equivShrink _).symm_apply_eq.1 (Subtype.ext ?_))
    have := (hst ⟨c, y⟩ _ B hB f).symm.trans (congrArg _ (hy B hB))
    exact (hinv' _).symm.trans (congrArg _ this)

end ComplementaryLemmas.PointDefects
