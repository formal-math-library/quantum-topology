/-
Changing the parametrisation of the top surface of a cobordism.
-/
import Canon.Lemmas.FiniteTypeFoundations.ProductModel
import Canon.Lemmas.FiniteTypeFoundations.StandardSurface
import Canon.Lemmas.FiniteTypeFoundations.Topology.BoundaryOrientation

/-!
# Reparametrised tops

A homeomorphism of `F_g` fixing the rim extends by the identity to the model surface.  Composing the parametrisation of a cobordism with it gives a
cobordism on the same manifold.

## Main results

* `FiniteTypeFoundations.Cobordism.reparametrise`: the cobordism with a new top.
* `FiniteTypeFoundations.exists_reparametrised`: the reparametrised cobordism.
-/

open Set Topology

noncomputable section

namespace FiniteTypeFoundations.TopReparametrisation

variable {g f : ℕ}

theorem sub_vertical_mem {p : modelSurface g f} (hp : 1 ≤ (p : Space) 2) :
    (p : Space) - vertical ∈ standardSurface g := by
  rcases p.2 with (⟨x, hx, h⟩ | hs) | ⟨x, hx, h⟩
  · rw [← h]; simpa using hx
  · have h2 : (p : Space) 2 = 1 := le_antisymm (abs_le.1 hs.2).2 hp
    refine ⟨?_, ?_, ?_, Or.inl ⟨?_, fun i => ?_⟩⟩
    · simpa [vertical] using (le_max_left _ _).trans hs.1.le
    · simpa [vertical] using (le_max_right _ _).trans hs.1.le
    · simp [vertical, h2]
    · simp [vertical, h2]
    · by_contra hc
      have h0 := abs_zero_lt_one (i := i) (q := (p : Space) - vertical)
        (lt_of_le_of_lt (abs_handleCoord_le_of_coreDistSq_le (not_le.1 hc).le) (by norm_num))
      have h1 := (bounds_of_coreDistSq_le (not_le.1 hc).le).2.2
      simp [vertical] at h0 h1
      exact (max_lt h0 (by linarith)).ne hs.1
  · exfalso
    have h2 : (p : Space) 2 = x 2 - 1 := by rw [← h]; simp [vertical]
    rcases hx.2.2.2 with ⟨hz, -⟩ | ⟨i, hi⟩
    · linarith
    · have hb := (bounds_of_coreDistSq_le hi.le).2.1
      have : x 2 ≤ √(handleCoord f i x ^ 2 + x 2 ^ 2) :=
        (Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))).trans' (le_abs_self _)
      linarith

theorem modelTop_two (x : standardSurface g) :
    (modelTop g f x : Space) 2 = (x : Space) 2 + 1 := by
  show ((x : Space) + vertical) 2 = _
  simp [vertical]

/-- The map of the model which is `φ` on the top. -/
def extend (φ : standardSurface g → standardSurface g) (p : modelSurface g f) : modelSurface g f :=
  if h : 1 ≤ (p : Space) 2 then modelTop g f (φ ⟨_, sub_vertical_mem h⟩) else p

theorem extend_modelTop (φ : standardSurface g → standardSurface g) (x : standardSurface g) :
    extend φ (modelTop g f x) = modelTop g f (φ x) := by
  rw [extend, dif_pos (by rw [modelTop_two]; linarith [x.2.2.2.1])]
  exact congrArg (fun y => modelTop g f (φ y)) (Subtype.ext (add_sub_cancel_right (x : Space) vertical))

/-- The vertical faces and everything below height zero. -/
def lowerPart (g f : ℕ) : Set (modelSurface g f) :=
  {p | max |(p : Space) 0| |(p : Space) 1| = 1 ∨ (p : Space) 2 ≤ 0}

theorem mem_lowerPart_of_lt {p : modelSurface g f} (hp : ¬1 ≤ (p : Space) 2) :
    p ∈ lowerPart g f := by
  rcases p.2 with (⟨x, hx, h⟩ | hs) | ⟨x, hx, h⟩
  · exact absurd (by rw [← h]; simp [vertical]; linarith [hx.2.2.1]) hp
  · exact Or.inl hs.1
  · refine Or.inr ?_
    rw [← h]
    simp [vertical]
    linarith [apply_two_le hx]

theorem extend_of_mem_lowerPart {φ : standardSurface g → standardSurface g}
    (hfix : ∀ x : standardSurface g, max |(x : Space) 0| |(x : Space) 1| = 1 → φ x = x)
    {p : modelSurface g f} (hp : p ∈ lowerPart g f) : extend φ p = p := by
  rw [extend]
  split_ifs with h
  · rcases hp with hp | hp
    · rw [hfix _ (by simpa [vertical] using hp)]
      exact Subtype.ext (sub_add_cancel _ _)
    · linarith
  · rfl

theorem continuous_extend {φ : standardSurface g → standardSurface g} (hφ : Continuous φ)
    (hfix : ∀ x : standardSurface g, max |(x : Space) 0| |(x : Space) 1| = 1 → φ x = x) :
    Continuous (extend φ : modelSurface g f → modelSurface g f) := by
  have hc : ∀ k, Continuous fun p : modelSurface g f => (p : Space) k := fun k =>
    (EuclideanSpace.proj (k : Fin 3)).continuous.comp continuous_subtype_val
  rw [← continuousOn_univ, show (univ : Set (modelSurface g f)) =
    {p : modelSurface g f | 1 ≤ (p : Space) 2} ∪ lowerPart g f from
      (eq_univ_of_forall fun p : modelSurface g f =>
        (em (1 ≤ (p : Space) 2)).imp id mem_lowerPart_of_lt).symm]
  refine ContinuousOn.union_of_isClosed ?_
    (continuousOn_id.congr fun p hp => extend_of_mem_lowerPart hfix hp)
    (isClosed_le continuous_const (hc 2))
    ((isClosed_eq ((hc 0).abs.max (hc 1).abs) continuous_const).union
      (isClosed_le (hc 2) continuous_const))
  rw [continuousOn_iff_continuous_domRestrict]
  refine ((modelTop g f).continuous.comp (hφ.comp (Continuous.subtype_mk
    ((continuous_subtype_val.comp continuous_subtype_val).sub continuous_const)
      fun p : {p : modelSurface g f | 1 ≤ (p : Space) 2} => sub_vertical_mem p.2))).congr
    fun p => ?_
  show _ = extend φ p.1
  rw [extend, dif_pos (show 1 ≤ ((p.1 : modelSurface g f) : Space) 2 from p.2)]
  rfl

/-- The extension as a homeomorphism. -/
def homeomorph (φ : standardSurface g ≃ₜ standardSurface g)
    (hfix : ∀ x : standardSurface g, max |(x : Space) 0| |(x : Space) 1| = 1 → φ x = x) : modelSurface g f ≃ₜ modelSurface g f :=
  have hsymm : ∀ x : standardSurface g, max |(x : Space) 0| |(x : Space) 1| = 1 →
      φ.symm x = x := fun x hx => by
    conv_lhs => rw [← hfix x hx]
    exact φ.symm_apply_apply x
  have hinv : ∀ (a b : standardSurface g ≃ₜ standardSurface g),
      (∀ x : standardSurface g, max |(x : Space) 0| |(x : Space) 1| = 1 → a x = x) →
      (∀ x : standardSurface g, max |(x : Space) 0| |(x : Space) 1| = 1 → b x = x) →
      (∀ x, a (b x) = x) → ∀ p : modelSurface g f, extend a (extend b p) = p :=
    fun a b ha hb hab p => by
      by_cases h : 1 ≤ (p : Space) 2
      · rw [show extend b p = modelTop g f (b ⟨_, sub_vertical_mem h⟩) from dif_pos h,
          extend_modelTop, hab]
        exact Subtype.ext (sub_add_cancel _ _)
      · rw [extend_of_mem_lowerPart hb (mem_lowerPart_of_lt h),
          extend_of_mem_lowerPart ha (mem_lowerPart_of_lt h)]
  { toFun := extend φ
    invFun := extend φ.symm
    left_inv := hinv φ.symm φ hsymm hfix φ.symm_apply_apply
    right_inv := hinv φ φ.symm hfix hsymm φ.apply_symm_apply
    continuous_toFun := continuous_extend φ.continuous hfix
    continuous_invFun := continuous_extend φ.symm.continuous hsymm }

end TopReparametrisation

open TopReparametrisation

/-- The cobordism `M` with `φ` before the parametrisation of the top, `φ` fixing the rim. -/
def Cobordism.reparametrise {g f : ℕ} (M : Cobordism g f)
    (φ : standardSurface g ≃ₜ standardSurface g)
    (hfix : ∀ x : standardSurface g, max |(x : Space) 0| |(x : Space) 1| = 1 → φ x = x) :
    Cobordism g f :=
  have hi : IsEmbedding (M.param.comp ⟨homeomorph (f := f) φ hfix, (homeomorph (f := f) φ hfix).continuous⟩) :=
    M.isEmbedding_param.comp (homeomorph φ hfix).isEmbedding
  have hr : range (M.param.comp ⟨homeomorph (f := f) φ hfix, (homeomorph (f := f) φ hfix).continuous⟩) =
      TopManifold.manifoldBoundary 3 M.carrier := by
    rw [show ⇑(M.param.comp ⟨homeomorph (f := f) φ hfix, (homeomorph (f := f) φ hfix).continuous⟩) =
      M.param ∘ homeomorph φ hfix from rfl, range_comp,
      (homeomorph φ hfix).surjective.range_eq, image_univ]
    exact M.range_param
  have := M.compactSpace
  { carrier := M.carrier
    isTopologicalManifold := M.isTopologicalManifold
    compactSpace := M.compactSpace
    connectedSpace := M.connectedSpace
    orientation := (exists_preservesBoundaryOrientation M.isTopologicalManifold hi hr
      ⟨M.orientation⟩).choose
    param := M.param.comp ⟨homeomorph (f := f) φ hfix, (homeomorph (f := f) φ hfix).continuous⟩
    isEmbedding_param := hi
    range_param := hr
    preservesBoundaryOrientation := (exists_preservesBoundaryOrientation M.isTopologicalManifold
      hi hr ⟨M.orientation⟩).choose_spec }

namespace Cobordism

variable {g f : ℕ} (M : Cobordism g f) (φ : standardSurface g ≃ₜ standardSurface g)
  (hfix : ∀ x : standardSurface g, max |(x : Space) 0| |(x : Space) 1| = 1 → φ x = x)

theorem reparametrise_top (x : standardSurface g) :
    (M.reparametrise φ hfix).top x = M.top (φ x) :=
  congrArg M.param (extend_modelTop φ x)

theorem reparametrise_bottom (x : standardSurface f) :
    (M.reparametrise φ hfix).bottom x = M.bottom x := by
  refine congrArg M.param (extend_of_mem_lowerPart hfix (Or.inr ?_))
  show ((x : Space) - vertical) 2 ≤ 0
  simp [vertical]
  linarith [apply_two_le x.2]

theorem reparametrise_side (x : sideFaces) :
    (M.reparametrise φ hfix).side x = M.side x :=
  congrArg M.param (extend_of_mem_lowerPart hfix (Or.inl x.2.1))

end Cobordism

/-- **A cobordism with a reparametrised top**: the same manifold, with `φ` before the
parametrisation of the top and the same bottom. -/
theorem exists_reparametrised {g f : ℕ} (M : Cobordism g f)
    (φ : standardSurface g ≃ₜ standardSurface g) (hfix : ∀ x : standardSurface g, max |(x : Space) 0| |(x : Space) 1| = 1 → φ x = x) :
    ∃ (N : Cobordism g f) (e : M.carrier ≃ₜ N.carrier),
      (∀ x, N.top x = e (M.top (φ x))) ∧ ∀ x, N.bottom x = e (M.bottom x) :=
  ⟨M.reparametrise φ hfix, Homeomorph.refl M.carrier, M.reparametrise_top φ hfix,
    M.reparametrise_bottom φ hfix⟩

/-- The same, with the side kept too. -/
theorem exists_reparametrised_side {g f : ℕ} (M : Cobordism g f)
    (φ : standardSurface g ≃ₜ standardSurface g)
    (hfix : ∀ x : standardSurface g, max |(x : Space) 0| |(x : Space) 1| = 1 → φ x = x) :
    ∃ (N : Cobordism g f) (e : M.carrier ≃ₜ N.carrier),
      (∀ x, N.top x = e (M.top (φ x))) ∧ (∀ p, N.side p = e (M.side p)) ∧
        ∀ x, N.bottom x = e (M.bottom x) :=
  ⟨M.reparametrise φ hfix, Homeomorph.refl M.carrier, M.reparametrise_top φ hfix,
    M.reparametrise_side φ hfix, M.reparametrise_bottom φ hfix⟩

end FiniteTypeFoundations
