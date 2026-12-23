import Canon.AlgebraicTopology.Spectrum.Basic
import Canon.Lemmas.Spectrum.SphereJoin
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.CategoryTheory.Equivalence

/-!
# Change of indexing set

Restriction along an indexing set `A` of `U` is an equivalence from the spectra on all finite
dimensional subspaces of `U` to the spectra on `A`. A quasi-inverse sends a spectrum `X` on `A` to
the spectrum whose space at `V` is the space of compatible families of based loops
`S^{W − V} → X W`, for `W` in `A` containing `V`; evaluation at any single such `W` is a
homeomorphism onto the loop space.

## Main definitions

* `CoordinateFree.Spectrum.restrictIndexingSet`: restriction to an indexing set.
* `CoordinateFree.Spectrum.extendIndexingSet`: extension from an indexing set.
* `CoordinateFree.Spectrum.restrictIndexingSetEquivalence`: the two are inverse equivalences.
-/

universe u

open CategoryTheory OnePoint Topology

noncomputable section

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

instance IndexingSet.finiteDimensional {A : IndexingSet U} (V : A) : FiniteDimensional ℝ V.1 :=
  A.finiteDimensional_of_mem V.1 V.2

/-- For `V ≤ W ≤ W'`, addition identifies the product of the orthogonal complements of `V` in `W`
and of `W` in `W'` with that of `V` in `W'`. -/
def complementAdd {V W W' : Submodule ℝ U} (h : V ≤ W) (h' : W ≤ W') [FiniteDimensional ℝ W'] :
    (↥(W ⊓ Vᗮ) × ↥(W' ⊓ Wᗮ)) ≃ₜ ↥(W' ⊓ Vᗮ) :=
  have : FiniteDimensional ℝ W := Submodule.finiteDimensional_of_le h'
  let f : (↥(W ⊓ Vᗮ) × ↥(W' ⊓ Wᗮ)) →ₗ[ℝ] ↥(W' ⊓ Vᗮ) :=
    { toFun := fun z => ⟨z.1.1 + z.2.1, add_mem (h' z.1.2.1) z.2.2.1,
        add_mem z.1.2.2 (Submodule.orthogonal_le h z.2.2.2)⟩
      map_add' := fun z z' => Subtype.ext (add_add_add_comm _ _ _ _)
      map_smul' := fun c z => Subtype.ext (smul_add c z.1.1 z.2.1).symm }
  have hf : Function.Bijective f := by
    constructor
    · refine (injective_iff_map_eq_zero f).2 fun z hz => ?_
      have hz' : z.1.1 + z.2.1 = 0 := congrArg Subtype.val hz
      have h₂ : z.2.1 = 0 := by
        have hW : z.2.1 ∈ W ⊓ Wᗮ :=
          ⟨by rw [eq_neg_of_add_eq_zero_right hz']; exact neg_mem z.1.2.1, z.2.2.2⟩
        simpa [Submodule.inf_orthogonal_eq_bot] using hW
      exact Prod.ext (Subtype.ext (by simpa [h₂] using hz')) (Subtype.ext h₂)
    · intro x
      obtain ⟨y, hy, z, hz, hx⟩ := W.exists_add_mem_mem_orthogonal x.1
      have hyV : y ∈ Vᗮ := by
        rw [eq_sub_of_add_eq hx.symm]
        exact sub_mem x.2.2 (Submodule.orthogonal_le h hz)
      have hzW : z ∈ W' := by
        rw [eq_sub_of_add_eq' hx.symm]
        exact sub_mem x.2.1 (h' hy)
      exact ⟨(⟨y, hy, hyV⟩, ⟨z, hzW, hz⟩), Subtype.ext hx.symm⟩
  { toFun := fun z => ⟨z.1.1 + z.2.1, (f z).2⟩
    invFun := (LinearEquiv.ofBijective f hf).symm
    left_inv := (LinearEquiv.ofBijective f hf).symm_apply_apply
    right_inv := (LinearEquiv.ofBijective f hf).apply_symm_apply
    continuous_toFun := f.continuous_of_finiteDimensional
    continuous_invFun :=
      (LinearEquiv.ofBijective f hf).symm.toLinearMap.continuous_of_finiteDimensional }

@[simp]
theorem coe_complementAdd {V W W' : Submodule ℝ U} (h : V ≤ W) (h' : W ≤ W')
    [FiniteDimensional ℝ W'] (z : ↥(W ⊓ Vᗮ) × ↥(W' ⊓ Wᗮ)) :
    (complementAdd h h' z).1 = z.1.1 + z.2.1 := rfl

/-- Postcomposition of based maps with a based homeomorphism. -/
def basedMapPostcomp {P Y Z : Type*} [TopologicalSpace P] [TopologicalSpace Y] [TopologicalSpace Z]
    {p : P} {y : Y} {z : Z} (e : Y ≃ₜ Z) (he : e y = z) :
    ContinuousMap.BasedMap p y ≃ₜ ContinuousMap.BasedMap p z where
  toFun φ := ⟨(e : C(Y, Z)).comp φ.1, (congrArg e φ.2).trans he⟩
  invFun ψ := ⟨(e.symm : C(Z, Y)).comp ψ.1,
    (congrArg e.symm (ψ.2.trans he.symm)).trans (e.symm_apply_apply y)⟩
  left_inv φ := Subtype.ext (ContinuousMap.ext fun q => e.symm_apply_apply (φ.1 q))
  right_inv ψ := Subtype.ext (ContinuousMap.ext fun q => e.apply_symm_apply (ψ.1 q))
  continuous_toFun :=
    ((ContinuousMap.continuous_postcomp _).comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((ContinuousMap.continuous_postcomp _).comp continuous_subtype_val).subtype_mk _

namespace Prespectrum

variable {A : IndexingSet U}

/-- The structure maps compose along the identification of spheres. -/
theorem structureMap_join (X : Prespectrum.{u, u} A) (V₁ V₂ V₃ : A) (h₁₂ : V₁.1 ≤ V₂.1)
    (h₂₃ : V₂.1 ≤ V₃.1) (x : X.space V₁) (a : OnePoint ↥(V₂.1 ⊓ V₁.1ᗮ))
    (b : OnePoint ↥(V₃.1 ⊓ V₂.1ᗮ)) :
    X.structureMap V₂ V₃ h₂₃ (X.structureMap V₁ V₂ h₁₂ (x, a), b) =
      X.structureMap V₁ V₃ (h₁₂.trans h₂₃) (x, join (complementAdd h₁₂ h₂₃) (a, b)) := by
  induction a using OnePoint.rec with
  | infty => rw [X.structureMap_infty, X.structureMap_base, join_infty_left, X.structureMap_infty]
  | coe a =>
    induction b using OnePoint.rec with
    | infty => rw [X.structureMap_infty, join_infty_right, X.structureMap_infty]
    | coe b => exact X.structureMap_trans V₁ V₂ V₃ h₁₂ h₂₃ x a b

/-- A levelwise homeomorphism of prespectra is an isomorphism. -/
def isoOfIsHomeomorph {X Y : Prespectrum.{u, u} A} (f : X ⟶ Y)
    (hf : ∀ V, IsHomeomorph (f.map V)) : X ≅ Y where
  hom := f
  inv :=
    { map := fun V => ((hf V).homeomorph.symm : C(Y.space V, X.space V))
      map_base := fun V => (congrArg (hf V).homeomorph.symm (f.map_base V).symm).trans
        ((hf V).homeomorph.symm_apply_apply _)
      map_structureMap := fun V W h p => (hf W).injective <|
        ((hf W).homeomorph.apply_symm_apply _).trans <| Eq.symm <|
          (f.map_structureMap V W h _).trans <|
            congrArg (fun y => Y.structureMap V W h (y, p.2))
              ((hf V).homeomorph.apply_symm_apply p.1) }
  hom_inv_id := Hom.ext (funext fun V => ContinuousMap.ext (hf V).homeomorph.symm_apply_apply)
  inv_hom_id := Hom.ext (funext fun V => ContinuousMap.ext (hf V).homeomorph.apply_symm_apply)

/-- The based loops on `X W` over the orthogonal complement of `V` in `W`. -/
abbrev Loop (X : Prespectrum.{u, u} A) (V : Submodule ℝ U) (W : A) : Type u :=
  ContinuousMap.BasedMap (∞ : OnePoint ↥(W.1 ⊓ Vᗮ)) (X.base W)

/-- A family of loops on the spaces `X W`, `V ≤ W`, is compatible when the structure maps carry it
to itself. -/
def IsCompatible (X : Prespectrum.{u, u} A) (V : Submodule ℝ U)
    (φ : ∀ W : {W : A // V ≤ W.1}, X.Loop V W.1) : Prop :=
  ∀ (W W' : {W : A // V ≤ W.1}) (h : W.1.1 ≤ W'.1.1)
    (z : OnePoint ↥(W.1.1 ⊓ Vᗮ) × OnePoint ↥(W'.1.1 ⊓ W.1.1ᗮ)),
    X.structureMap W.1 W'.1 h ((φ W).1 z.1, z.2) = (φ W').1 (join (complementAdd W.2 h) z)

/-- The space at `V` of the extension of `X` to all finite dimensional subspaces. -/
abbrev CompatibleLoops (X : Prespectrum.{u, u} A) (V : Submodule ℝ U) : Type u :=
  {φ : ∀ W : {W : A // V ≤ W.1}, X.Loop V W.1 // X.IsCompatible V φ}

/-- The prespectrum of compatible loops on all finite dimensional subspaces. -/
def extendIndexingSet (X : Prespectrum.{u, u} A) :
    Prespectrum.{u, u} (IndexingSet.univ : IndexingSet U) where
  space V := X.CompatibleLoops V.1
  base V := ⟨fun W => ⟨ContinuousMap.const _ (X.base W.1), rfl⟩,
    fun W W' h z => X.structureMap_base W.1 W'.1 h z.2⟩
  structureMap V V' h := ⟨fun p => ⟨fun W =>
      ⟨⟨fun q => (p.1.1 ⟨W.1, h.trans W.2⟩).1 (join (complementAdd h W.2) (p.2, q)), by fun_prop⟩,
        (congrArg (p.1.1 ⟨W.1, h.trans W.2⟩).1 (join_infty_right _ p.2)).trans
          (p.1.1 ⟨W.1, h.trans W.2⟩).2⟩,
      fun W W' hW z => (p.1.2 ⟨W.1, h.trans W.2⟩ ⟨W'.1, h.trans W'.2⟩ hW (_, z.2)).trans
        (congrArg (p.1.1 ⟨W'.1, h.trans W'.2⟩).1
          (join_assoc _ _ _ _ (fun _ _ _ => Subtype.ext (add_assoc _ _ _)) p.2 z.1 z.2))⟩, by
    refine Continuous.subtype_mk (continuous_pi fun W => ?_) _
    refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
    have hc : Continuous fun φ : X.CompatibleLoops V.1 => (φ.1 ⟨W.1, h.trans W.2⟩).1 :=
      continuous_subtype_val.comp ((continuous_apply _).comp continuous_subtype_val)
    exact continuous_eval.comp ((hc.comp (continuous_fst.comp continuous_fst)).prodMk
      ((join (complementAdd h W.2)).continuous.comp
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))⟩
  structureMap_base V V' h a := Subtype.ext (funext fun W => Subtype.ext rfl)
  structureMap_infty V V' h x := Subtype.ext <| funext fun W => Subtype.ext <|
    ContinuousMap.ext fun q => (x.1 ⟨W.1, h.trans W.2⟩).2
  structureMap_self V x := Subtype.ext <| funext fun W => Subtype.ext <|
    ContinuousMap.ext fun q => by
      refine congrArg (x.1 W).1 ?_
      induction q using OnePoint.rec with
      | infty => rfl
      | coe q => exact congrArg OnePoint.some (Subtype.ext (zero_add q.1))
  structureMap_trans V₁ V₂ V₃ h₁₂ h₂₃ x a b := Subtype.ext <| funext fun W => Subtype.ext <|
    ContinuousMap.ext fun q => congrArg (x.1 ⟨W.1, _⟩).1
      (join_assoc (complementAdd h₁₂ h₂₃) _ _ _
        (fun _ _ _ => Subtype.ext (add_assoc _ _ _)) a b q).symm

/-- Restriction of a prespectrum to an indexing set. -/
def restrictIndexingSet (A : IndexingSet U) :
    Prespectrum.{u, u} (IndexingSet.univ : IndexingSet U) ⥤ Prespectrum.{u, u} A where
  obj X :=
    { space := fun V => X.space ⟨V.1, A.finiteDimensional_of_mem _ V.2⟩
      base := fun V => X.base ⟨V.1, A.finiteDimensional_of_mem _ V.2⟩
      structureMap := fun V W => X.structureMap ⟨V.1, _⟩ ⟨W.1, _⟩
      structureMap_base := fun V W => X.structureMap_base ⟨V.1, _⟩ ⟨W.1, _⟩
      structureMap_infty := fun V W => X.structureMap_infty ⟨V.1, _⟩ ⟨W.1, _⟩
      structureMap_self := fun V => X.structureMap_self ⟨V.1, _⟩
      structureMap_trans := fun V₁ V₂ V₃ =>
        X.structureMap_trans ⟨V₁.1, _⟩ ⟨V₂.1, _⟩ ⟨V₃.1, _⟩ }
  map f :=
    { map := fun V => f.map ⟨V.1, _⟩
      map_base := fun V => f.map_base ⟨V.1, _⟩
      map_structureMap := fun V W => f.map_structureMap ⟨V.1, _⟩ ⟨W.1, _⟩ }

end Prespectrum

namespace Spectrum

open Prespectrum

variable {A : IndexingSet U} (X : Spectrum.{u, u} A) {V : Submodule ℝ U}

/-- The homeomorphism between loops on two levels of a spectrum, for `V ≤ W ≤ W'`. -/
def shift (W W' : {W : A // V ≤ W.1}) (h : W.1.1 ≤ W'.1.1) :
    X.obj.Loop V W'.1 ≃ₜ X.obj.Loop V W.1 :=
  (loopJoinHomeomorph (complementAdd W.2 h) (X.obj.base W'.1)).trans
    (basedMapPostcomp (X.property W.1 W'.1 h).homeomorph.symm <|
      ((X.property W.1 W'.1 h).homeomorph.symm_apply_eq).2 <| Subtype.ext <|
        ContinuousMap.ext fun a => (X.obj.structureMap_base W.1 W'.1 h a).symm)

theorem structureMap_shift (W W' : {W : A // V ≤ W.1}) (h : W.1.1 ≤ W'.1.1)
    (ψ : X.obj.Loop V W'.1) (z : OnePoint ↥(W.1.1 ⊓ Vᗮ) × OnePoint ↥(W'.1.1 ⊓ W.1.1ᗮ)) :
    X.obj.structureMap W.1 W'.1 h ((X.shift W W' h ψ).1 z.1, z.2) =
      ψ.1 (join (complementAdd W.2 h) z) :=
  congrArg (fun r => r.1 z.2) ((X.property W.1 W'.1 h).homeomorph.apply_symm_apply
    ((loopJoinHomeomorph (complementAdd W.2 h) _ ψ).1 z.1))

theorem eq_shift (W W' : {W : A // V ≤ W.1}) (h : W.1.1 ≤ W'.1.1) {φ : X.obj.Loop V W.1}
    {ψ : X.obj.Loop V W'.1}
    (hφ : ∀ z : OnePoint ↥(W.1.1 ⊓ Vᗮ) × OnePoint ↥(W'.1.1 ⊓ W.1.1ᗮ),
      X.obj.structureMap W.1 W'.1 h (φ.1 z.1, z.2) = ψ.1 (join (complementAdd W.2 h) z)) :
    φ = X.shift W W' h ψ :=
  Subtype.ext <| ContinuousMap.ext fun p => (X.property W.1 W'.1 h).injective <| Subtype.ext <|
    ContinuousMap.ext fun a => (hφ (p, a)).trans (X.structureMap_shift W W' h ψ (p, a)).symm

theorem shift_shift (W W' W'' : {W : A // V ≤ W.1}) (h : W.1.1 ≤ W'.1.1)
    (h' : W'.1.1 ≤ W''.1.1) (ψ : X.obj.Loop V W''.1) :
    X.shift W W' h (X.shift W' W'' h' ψ) = X.shift W W'' (h.trans h') ψ := by
  refine X.eq_shift W W'' (h.trans h') fun z => ?_
  obtain ⟨p, c⟩ := z
  obtain ⟨⟨a, b⟩, rfl⟩ := join_surjective (complementAdd h h') c
  rw [← X.obj.structureMap_join W.1 W'.1 W''.1 h h', X.structureMap_shift W W' h _ (p, a),
    X.structureMap_shift W' W'' h' ψ (_, b)]
  exact congrArg ψ.1 (join_assoc _ _ _ _ (fun _ _ _ => Subtype.ext (add_assoc _ _ _)) p a b)

theorem exists_upper (W W' : {W : A // V ≤ W.1}) :
    ∃ W'' : {W : A // V ≤ W.1}, W.1.1 ≤ W''.1.1 ∧ W'.1.1 ≤ W''.1.1 := by
  obtain ⟨T, hT, hle⟩ := A.exists_le (W.1.1 ⊔ W'.1.1) inferInstance
  exact ⟨⟨⟨T, hT⟩, W.2.trans (le_sup_left.trans hle)⟩, le_sup_left.trans hle,
    le_sup_right.trans hle⟩

/-- The loop at `W` determined by a loop at `W₀`. -/
def transport (W₀ W : {W : A // V ≤ W.1}) (ψ : X.obj.Loop V W₀.1) : X.obj.Loop V W.1 :=
  X.shift W _ (exists_upper W₀ W).choose_spec.2
    ((X.shift W₀ _ (exists_upper W₀ W).choose_spec.1).symm ψ)

theorem transport_eq {W₀ W W₃ : {W : A // V ≤ W.1}} (h₀ : W₀.1.1 ≤ W₃.1.1)
    (h : W.1.1 ≤ W₃.1.1) (ψ : X.obj.Loop V W₀.1) :
    X.transport W₀ W ψ = X.shift W W₃ h ((X.shift W₀ W₃ h₀).symm ψ) := by
  have key : ∀ (S T : {W : A // V ≤ W.1}) (hS₀ : W₀.1.1 ≤ S.1.1) (hS : W.1.1 ≤ S.1.1)
      (hST : S.1.1 ≤ T.1.1), X.shift W S hS ((X.shift W₀ S hS₀).symm ψ) =
        X.shift W T (hS.trans hST) ((X.shift W₀ T (hS₀.trans hST)).symm ψ) := by
    intro S T hS₀ hS hST
    have : (X.shift W₀ S hS₀).symm ψ =
        X.shift S T hST ((X.shift W₀ T (hS₀.trans hST)).symm ψ) := by
      rw [Homeomorph.symm_apply_eq, X.shift_shift, Homeomorph.apply_symm_apply]
    rw [this, X.shift_shift]
  obtain ⟨T, hT, hT'⟩ := exists_upper (exists_upper W₀ W).choose W₃
  exact (key _ T _ _ hT).trans (key W₃ T h₀ h hT').symm

/-- Evaluation of compatible loops at any level is a homeomorphism. -/
def evalAt (W₀ : {W : A // V ≤ W.1}) : X.obj.CompatibleLoops V ≃ₜ X.obj.Loop V W₀.1 where
  toFun φ := φ.1 W₀
  invFun ψ := ⟨fun W => X.transport W₀ W ψ, fun W W' h z => by
    obtain ⟨T, hT₀, hT⟩ := exists_upper W₀ W'
    have : X.transport W₀ W ψ = X.shift W W' h (X.transport W₀ W' ψ) := by
      rw [X.transport_eq hT₀ hT, X.shift_shift, X.transport_eq hT₀ (h.trans hT)]
    simp only [this]
    exact X.structureMap_shift W W' h _ z⟩
  left_inv φ := Subtype.ext <| funext fun W => by
    obtain ⟨T, hT₀, hT⟩ := exists_upper W₀ W
    show X.transport W₀ W (φ.1 W₀) = φ.1 W
    rw [X.transport_eq hT₀ hT, X.eq_shift W T hT (φ.2 W T hT), X.eq_shift W₀ T hT₀ (φ.2 W₀ T hT₀),
      Homeomorph.symm_apply_apply]
  right_inv ψ := by
    obtain ⟨T, hT₀, hT⟩ := exists_upper W₀ W₀
    exact (X.transport_eq hT₀ hT ψ).trans (Homeomorph.apply_symm_apply _ ψ)
  continuous_toFun := (continuous_apply W₀).comp continuous_subtype_val
  continuous_invFun := Continuous.subtype_mk (continuous_pi fun _ =>
    (Homeomorph.continuous _).comp (Homeomorph.continuous _)) _

theorem isSpectrum_extendIndexingSet : IsSpectrum X.obj.extendIndexingSet := by
  intro V V' h
  obtain ⟨T, hT, hle⟩ := A.exists_le V'.1 inferInstance
  have : FiniteDimensional ℝ T := A.finiteDimensional_of_mem T hT
  let e := (X.evalAt (V := V.1) ⟨⟨T, hT⟩, h.trans hle⟩).trans
    ((loopJoinHomeomorph (complementAdd h hle) _).trans
      (basedMapPostcomp (p := (∞ : OnePoint ↥(V'.1 ⊓ V.1ᗮ)))
        (z := X.obj.extendIndexingSet.base V')
        (X.evalAt (V := V'.1) ⟨⟨T, hT⟩, hle⟩).symm <|
        ((X.evalAt _).symm_apply_eq).2 rfl))
  refine (funext fun φ => Subtype.ext (ContinuousMap.ext fun b => ?_) :
    ⇑e = X.obj.extendIndexingSet.adjointStructureMap V V' h) ▸ e.isHomeomorph
  exact (X.evalAt (V := V'.1) ⟨⟨T, hT⟩, hle⟩).symm_apply_eq.2 rfl

/-- Extension of spectra from an indexing set to all finite dimensional subspaces. -/
def extendIndexingSet (A : IndexingSet U) :
    Spectrum.{u, u} A ⥤ Spectrum.{u, u} (IndexingSet.univ : IndexingSet U) where
  obj X := ⟨X.obj.extendIndexingSet, X.isSpectrum_extendIndexingSet⟩
  map {X Y} f := ObjectProperty.homMk
    { map := fun V => ⟨fun φ => ⟨fun W => ⟨(f.hom.map W.1).comp (φ.1 W).1,
          (congrArg (f.hom.map W.1) (φ.1 W).2).trans (f.hom.map_base W.1)⟩,
          fun W W' h z => (f.hom.map_structureMap W.1 W'.1 h ((φ.1 W).1 z.1, z.2)).symm.trans
            (congrArg (f.hom.map W'.1) (φ.2 W W' h z))⟩,
        Continuous.subtype_mk (continuous_pi fun W => Continuous.subtype_mk
          ((ContinuousMap.continuous_postcomp (f.hom.map W.1)).comp
            (continuous_subtype_val.comp ((continuous_apply W).comp continuous_subtype_val))) _) _⟩
      map_base := fun V => Subtype.ext <| funext fun W => Subtype.ext <|
        ContinuousMap.ext fun _ => f.hom.map_base W.1
      map_structureMap := fun _ _ _ _ => rfl }

/-- Restriction of spectra to an indexing set. -/
def restrictIndexingSet (A : IndexingSet U) :
    Spectrum.{u, u} (IndexingSet.univ : IndexingSet U) ⥤ Spectrum.{u, u} A :=
  ObjectProperty.lift _ ((IsSpectrum.{u, u} (A := IndexingSet.univ)).ι ⋙
      Prespectrum.restrictIndexingSet A)
    fun X V W h => X.property ⟨V.1, _⟩ ⟨W.1, _⟩ h

/-- A spectrum is the extension of its restriction. -/
def isoExtendRestrict (A : IndexingSet U) (Z : Spectrum.{u, u} (IndexingSet.univ : IndexingSet U)) :
    Z ≅ (extendIndexingSet A).obj ((restrictIndexingSet A).obj Z) :=
  ObjectProperty.isoMk _ <| isoOfIsHomeomorph
    { map := fun V => ⟨fun x => ⟨fun W =>
          Z.obj.adjointStructureMap V ⟨W.1.1, A.finiteDimensional_of_mem _ W.1.2⟩ W.2 x,
          fun W W' h z => Z.obj.structureMap_join V ⟨W.1.1, _⟩ ⟨W'.1.1, _⟩ W.2 h x z.1 z.2⟩,
        Continuous.subtype_mk (continuous_pi fun W =>
          (Z.property V ⟨W.1.1, _⟩ W.2).continuous) _⟩
      map_base := fun V => Subtype.ext <| funext fun W => Subtype.ext <|
        ContinuousMap.ext fun a => Z.obj.structureMap_base V ⟨W.1.1, _⟩ W.2 a
      map_structureMap := fun V V' h p => Subtype.ext <| funext fun W => Subtype.ext <|
        ContinuousMap.ext fun q => Z.obj.structureMap_join V V' ⟨W.1.1, _⟩ h W.2 p.1 p.2 q }
    fun V => by
      obtain ⟨T, hT, hle⟩ := A.exists_le V.1 inferInstance
      let W : {W : A // V.1 ≤ W.1} := ⟨⟨T, hT⟩, hle⟩
      refine Eq.subst (motive := IsHomeomorph) ?_
        ((((restrictIndexingSet A).obj Z).evalAt W).symm.isHomeomorph.comp
          (Z.property V ⟨T, A.finiteDimensional_of_mem T hT⟩ hle))
      funext x
      exact (Homeomorph.symm_apply_eq _).2 rfl

/-- A spectrum on `A` is the restriction of its extension. -/
def isoRestrictExtend :
    X ≅ (restrictIndexingSet A).obj ((extendIndexingSet A).obj X) :=
  ObjectProperty.isoMk _ <| isoOfIsHomeomorph
    { map := fun V => ⟨fun x => ⟨fun W => X.obj.adjointStructureMap V W.1 W.2 x,
          fun W W' h z => X.obj.structureMap_join V W.1 W'.1 W.2 h x z.1 z.2⟩,
        Continuous.subtype_mk (continuous_pi fun W => (X.property V W.1 W.2).continuous) _⟩
      map_base := fun V => Subtype.ext <| funext fun W => Subtype.ext <|
        ContinuousMap.ext fun a => X.obj.structureMap_base V W.1 W.2 a
      map_structureMap := fun V V' h p => Subtype.ext <| funext fun W => Subtype.ext <|
        ContinuousMap.ext fun q => X.obj.structureMap_join V V' W.1 h W.2 p.1 p.2 q }
    fun V => by
      refine Eq.subst (motive := IsHomeomorph) ?_
        ((X.evalAt ⟨V, le_rfl⟩).symm.isHomeomorph.comp (X.property V V le_rfl))
      funext x
      exact (Homeomorph.symm_apply_eq _).2 rfl

/-- Restriction to an indexing set `A` of `U` is an equivalence from spectra over `U`, indexed on
all finite dimensional subspaces, to spectra on `A`; its inverse takes compatible loops.
See more: rezk-hopkins-miller-notes p.17 -/
def restrictIndexingSetEquivalence (A : IndexingSet U) :
    Spectrum.{u, u} (IndexingSet.univ : IndexingSet U) ≌ Spectrum.{u, u} A :=
  .mk (restrictIndexingSet A) (extendIndexingSet A)
    (NatIso.ofComponents (isoExtendRestrict A) fun f => ObjectProperty.hom_ext _ <|
      Prespectrum.Hom.ext <| funext fun V => ContinuousMap.ext fun x => Subtype.ext <|
        funext fun W => Subtype.ext <| ContinuousMap.ext fun a =>
          (f.hom.map_structureMap V ⟨W.1.1, _⟩ W.2 (x, a)).symm)
    (NatIso.ofComponents (fun X => X.isoRestrictExtend) fun f => ObjectProperty.hom_ext _ <|
      Prespectrum.Hom.ext <| funext fun V => ContinuousMap.ext fun x => Subtype.ext <|
        funext fun W => Subtype.ext <| ContinuousMap.ext fun a =>
          (f.hom.map_structureMap V W.1 W.2 (x, a)).symm).symm

end Spectrum

end CoordinateFree
