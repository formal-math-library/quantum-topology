/-
The category of based three-manifolds and the images of their Spin^c structures.
-/
import Canon.FloerAnalysis.Naturality.Based
import Canon.Lemmas.HeegaardFloer.SpinClassPushforward
import Canon.Lemmas.Manifold.OrientationPreserves

/-!
# Based diffeomorphisms

Based diffeomorphisms compose and invert, two with the same values are equal, and the one that
follows the first of two isotopic diffeomorphisms to the second is isotopic to the identity.  Each
carries every `Spin^c` structure to exactly one, functorially.

## Main definitions

* `FloerAnalysis.BasedDiffeomorphism.id`, `FloerAnalysis.BasedDiffeomorphism.comp`,
  `FloerAnalysis.BasedDiffeomorphism.inv`: identity, composite, inverse.

## Main results

* `FloerAnalysis.BasedDiffeomorphism.existsUnique_pushesForward`: the image of a structure.
* `FloerAnalysis.BasedDiffeomorphism.PushesForward.comp`,
  `FloerAnalysis.BasedDiffeomorphism.PushesForward.inv`: the images compose and invert.
* `FloerAnalysis.BasedDiffeomorphism.isIsotopicToId_comp_inv`: `d' ∘ d⁻¹` for isotopic `d`, `d'`.
-/

open scoped Manifold ContDiff
open Manifold (pushField)

noncomputable section

namespace FloerAnalysis.BasedDiffeomorphism

variable {X X' X'' : BasedThreeManifold}

/-- Based diffeomorphisms with the same values are equal. -/
theorem ext {d d' : BasedDiffeomorphism X X'} (h : ∀ p, d p = d' p) : d = d' := by
  obtain ⟨e, he, hb⟩ := d
  obtain ⟨e', he', hb'⟩ := d'
  obtain rfl : e = e' := Diffeomorph.ext h
  rfl

/-- The identity of a based manifold. -/
protected def id (X : BasedThreeManifold) : BasedDiffeomorphism X X where
  toDiffeomorph := Diffeomorph.refl (𝓡 3) X.carrier ∞
  preserves := Manifold.Orientation.Preserves.id X.orientation
  map_basepoint := rfl

/-- The composite `e ∘ d`. -/
def comp (e : BasedDiffeomorphism X' X'') (d : BasedDiffeomorphism X X') :
    BasedDiffeomorphism X X'' where
  toDiffeomorph := d.toDiffeomorph.trans e.toDiffeomorph
  preserves := e.preserves.comp d.preserves
    (e.toDiffeomorph.contMDiff.mdifferentiable (by simp))
    (d.toDiffeomorph.contMDiff.mdifferentiable (by simp))
  map_basepoint := (congrArg e.toDiffeomorph d.map_basepoint).trans e.map_basepoint

/-- The inverse. -/
def inv (d : BasedDiffeomorphism X X') : BasedDiffeomorphism X' X where
  toDiffeomorph := d.toDiffeomorph.symm
  preserves := d.preserves.of_inverse d.toDiffeomorph.apply_symm_apply
    (d.toDiffeomorph.contMDiff.mdifferentiable (by simp))
    (d.toDiffeomorph.symm.contMDiff.mdifferentiable (by simp))
  map_basepoint := by rw [← d.map_basepoint, d.toDiffeomorph.symm_apply_apply]

@[simp] theorem id_apply (p : X.carrier) : BasedDiffeomorphism.id X p = p := rfl

@[simp] theorem comp_apply (e : BasedDiffeomorphism X' X'') (d : BasedDiffeomorphism X X')
    (p : X.carrier) : e.comp d p = e (d p) := rfl

/-- The inverse undoes the map. -/
theorem inv_apply_apply (d : BasedDiffeomorphism X X') (p : X.carrier) : d.inv (d p) = p :=
  d.toDiffeomorph.symm_apply_apply p

/-- The map undoes its inverse. -/
theorem apply_inv_apply (d : BasedDiffeomorphism X X') (p : X'.carrier) : d (d.inv p) = p :=
  d.toDiffeomorph.apply_symm_apply p

/-- A diffeomorphism followed by the identity is itself. -/
@[simp] theorem id_comp (d : BasedDiffeomorphism X X') :
    (BasedDiffeomorphism.id X').comp d = d :=
  ext fun _ => rfl

/-! ### Isotopy -/

/-- A diffeomorphism is isotopic to itself. -/
theorem AreIsotopic.refl (d : BasedDiffeomorphism X X') : AreIsotopic d d :=
  ⟨fun _ => d, d.toDiffeomorph.contMDiff.comp contMDiff_snd, fun _ => rfl, fun _ => rfl⟩

/-- The identity is isotopic to the identity. -/
theorem isIsotopicToId_id (X : BasedThreeManifold) :
    IsIsotopicToId (BasedDiffeomorphism.id X) :=
  ⟨_, fun _ => rfl, AreIsotopic.refl _⟩

/-- For isotopic `d` and `d'` the diffeomorphism `d' ∘ d⁻¹` is isotopic to the identity. -/
theorem isIsotopicToId_comp_inv {d d' : BasedDiffeomorphism X X'} (h : AreIsotopic d d') :
    IsIsotopicToId (d'.comp d.inv) := by
  obtain ⟨Ψ, hΨ, h0, h1⟩ := h
  exact ⟨(Ψ 0).comp d.inv, fun x => (h0 _).trans (d.apply_inv_apply x),
    fun t => (Ψ t).comp d.inv,
    hΨ.comp (contMDiff_fst.prodMk (d.inv.toDiffeomorph.contMDiff.comp contMDiff_snd)),
    fun _ => rfl, fun x => h1 (d.inv x)⟩

/-- Conjugates of diffeomorphisms isotopic to the identity are isotopic to the identity. -/
theorem IsIsotopicToId.conj {φ : BasedDiffeomorphism X X} (h : IsIsotopicToId φ)
    (d : BasedDiffeomorphism X X') : IsIsotopicToId (d.comp (φ.comp d.inv)) := by
  obtain ⟨i, hi, Ψ, hΨ, h0, h1⟩ := h
  refine ⟨d.comp (i.comp d.inv), fun x => ?_, fun t => d.comp ((Ψ t).comp d.inv),
    d.toDiffeomorph.contMDiff.comp (hΨ.comp
      (contMDiff_fst.prodMk (d.inv.toDiffeomorph.contMDiff.comp contMDiff_snd))),
    fun x => congrArg d.toDiffeomorph (h0 (d.inv x)),
    fun x => congrArg d.toDiffeomorph (h1 (d.inv x))⟩
  show d (i (d.inv x)) = x
  rw [hi, d.apply_inv_apply]

/-! ### Images of `Spin^c` structures -/

variable {s : X.SpinClass} {s' : X'.SpinClass}

/-- A structure has exactly one image. -/
theorem existsUnique_pushesForward (d : BasedDiffeomorphism X X') (s : X.SpinClass) :
    ∃! s', d.PushesForward s s' := by
  obtain ⟨s', hs'⟩ := exists_isCarriedBy d.toDiffeomorph s
  exact ⟨s', hs', fun t ht => (IsCarriedBy.eq d.toDiffeomorph ht hs').symm ▸ rfl⟩

/-- The image is unique. -/
theorem PushesForward.unique {d : BasedDiffeomorphism X X'} {t : X'.SpinClass}
    (h : d.PushesForward s s') (h' : d.PushesForward s t) : s' = t :=
  (d.existsUnique_pushesForward s).unique h h'

/-- The identity carries every structure to itself. -/
theorem pushesForward_id (s : X.SpinClass) : (BasedDiffeomorphism.id X).PushesForward s s := by
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quotient.exists_rep s
  refine ⟨u, hu, u, hu, rfl, rfl, fun q => ?_⟩
  erw [mfderiv_id]
  rfl

/-- Images compose. -/
theorem PushesForward.comp {d : BasedDiffeomorphism X X'} {e : BasedDiffeomorphism X' X''}
    {s'' : X''.SpinClass} (h : d.PushesForward s s') (h' : e.PushesForward s' s'') :
    (e.comp d).PushesForward s s'' := by
  obtain ⟨u, hu, u', hu', rfl, rfl, hd⟩ := h
  let v := pushField (𝓡 3) (𝓡 3) e.toDiffeomorph u'
  refine ⟨u, hu, v, isRelativeVectorField_pushField _ hu', rfl, ?_, fun q => ?_⟩
  · exact mk_pushField_eq_of_isCarriedBy e.toDiffeomorph h' hu' rfl
  · show v (e.toDiffeomorph (d.toDiffeomorph q)) = mfderiv (𝓡 3) (𝓡 3)
      (e.toDiffeomorph ∘ d.toDiffeomorph) q (u q)
    rw [show v (e.toDiffeomorph (d.toDiffeomorph q)) = _ from pushField_diffeomorph_apply _ u' _,
      mfderiv_comp_apply q
      (e.toDiffeomorph.mdifferentiable (by simp) _) (d.toDiffeomorph.mdifferentiable (by simp) _)]
    exact congrArg _ (hd q)

/-- Images invert. -/
theorem PushesForward.inv {d : BasedDiffeomorphism X X'} (h : d.PushesForward s s') :
    d.inv.PushesForward s' s :=
  IsCarriedBy.symm d.toDiffeomorph h

end FloerAnalysis.BasedDiffeomorphism

end
