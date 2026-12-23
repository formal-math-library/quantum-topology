import Canon.Lemmas.Bordism.Higher.TautologicalBundle
import Mathlib.Analysis.InnerProductSpace.Orientation
import Mathlib.Analysis.Normed.Module.Alternating.Basic

/-!
# The oriented Grassmannian and its tautological bundle

The oriented Grassmannian of `d`-planes of a Euclidean space is the space of the pairs of a
`d`-plane and of one of its two orientations.  An orientation of a plane is recorded here by its
volume form, extended to the ambient space along the orthogonal projection onto the plane: an
alternating `d`-form that does not change when its arguments are projected to the plane and that
takes the value `1` or `-1` on every orthonormal basis of the plane.  A plane has exactly two
volume forms, opposite to each other, so that the oriented Grassmannian is a double cover of the
Grassmannian; its topology is that of a subspace of the product of the Grassmannian and of the
normed space of alternating forms.

The tautological bundle over the oriented Grassmannian, whose fibre over an oriented plane is the
plane and whose total space is a subspace of the product of the oriented Grassmannian and of the
ambient space, is a vector bundle of rank `d`.  Its trivialisation at an oriented plane is that
of the tautological bundle over the Grassmannian at the underlying plane, read over the oriented
planes.

## Main definitions

* `RealGrassmannian.IsVolumeForm P ω`: the alternating form `ω` is a volume form of the plane `P`.
* `RealGrassmannian.Oriented d E`: the oriented Grassmannian of `d`-planes of `E`, with the maps
  `RealGrassmannian.Oriented.plane` and `RealGrassmannian.Oriented.form` and the change of
  orientation `RealGrassmannian.Oriented.neg`.
* `RealGrassmannian.Oriented.Tautological d E`: the tautological bundle over the oriented
  Grassmannian, with the topology of its total space as a subspace of the product of the oriented
  Grassmannian and of `E`.

## Main results

* `RealGrassmannian.exists_isVolumeForm`, `RealGrassmannian.IsVolumeForm.eq_or_eq_neg`: a plane
  has a volume form, and any two of its volume forms are equal or opposite.
* `RealGrassmannian.Oriented.isClopen_setOf_eq`: two continuous families of orientations of the
  same planes agree on a set that is open and closed.
* `RealGrassmannian.Oriented.Tautological.fiberBundle`,
  `RealGrassmannian.Oriented.Tautological.vectorBundle`: the tautological bundle over the
  oriented Grassmannian is a fibre bundle and a vector bundle with fibre `ℝ^d`.
-/

open Bundle Module Set Topology

namespace RealGrassmannian

variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- An alternating `d`-form `ω` on `E` is a volume form of the `d`-plane `P` when it does not
change if its arguments are projected orthogonally to the plane and it takes the value `1` or
`-1` on every orthonormal basis of the plane.  The plane has two volume forms, which are its two
orientations. -/
def IsVolumeForm (P : RealGrassmannian d E) (ω : E [⋀^Fin d]→L[ℝ] ℝ) : Prop :=
  (∀ v : Fin d → E, ω (fun i => P.1 (v i)) = ω v) ∧
    ∀ b : OrthonormalBasis (Fin d) ℝ P.toSubmodule, |ω fun i => (b i : E)| = 1

/-- The opposite of a volume form of a plane is a volume form of that plane. -/
theorem IsVolumeForm.neg {P : RealGrassmannian d E} {ω : E [⋀^Fin d]→L[ℝ] ℝ}
    (h : IsVolumeForm P ω) : IsVolumeForm P (-ω) :=
  ⟨fun v => by simp [h.1 v], fun b => by simp [h.2 b]⟩

/-- A volume form of a plane is different from its opposite. -/
theorem IsVolumeForm.ne_neg {P : RealGrassmannian d E} {ω : E [⋀^Fin d]→L[ℝ] ℝ}
    (h : IsVolumeForm P ω) : ω ≠ -ω := by
  intro h'
  have hb := h.2 P.orthonormalBasis
  have h0 := congrArg (fun f : E [⋀^Fin d]→L[ℝ] ℝ => f fun i => (P.orthonormalBasis i : E)) h'
  simp only [ContinuousAlternatingMap.neg_apply] at h0
  have h1 : (ω fun i => (P.orthonormalBasis i : E)) = 0 := by linarith
  rw [h1] at hb
  simp at hb

/-- Every plane has a volume form: the volume form of the plane for one of its orientations,
applied to the orthogonal projections of the vectors. -/
theorem exists_isVolumeForm (P : RealGrassmannian d E) : ∃ ω, IsVolumeForm P ω := by
  have : Fact (finrank ℝ P.toSubmodule = d) := ⟨P.2.2⟩
  let o : Orientation ℝ P.toSubmodule (Fin d) := P.orthonormalBasis.toBasis.orientation
  let vol : P.toSubmodule [⋀^Fin d]→L[ℝ] ℝ :=
    o.volumeForm.mkContinuous 1 fun m => by
      simpa using o.abs_volumeForm_apply_le m
  refine ⟨vol.compContinuousLinearMap P.toSubmodule.orthogonalProjectionOnto, fun v => ?_,
    fun b => ?_⟩
  · rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
    funext i
    simp only [Function.comp_apply]
    rw [val_eq_starProjection, Submodule.starProjection_apply,
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  · rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    have hb : (P.toSubmodule.orthogonalProjectionOnto ∘ fun i => (b i : E)) = b := by
      funext i
      simp
    rw [hb]
    exact o.abs_volumeForm_apply_of_orthonormal b

/-- Two volume forms of a plane are equal or opposite: the alternating `d`-forms on a space of
dimension `d` are the multiples of a determinant. -/
theorem IsVolumeForm.eq_or_eq_neg {P : RealGrassmannian d E} {ω ω' : E [⋀^Fin d]→L[ℝ] ℝ}
    (h : IsVolumeForm P ω) (h' : IsVolumeForm P ω') : ω' = ω ∨ ω' = -ω := by
  let b := P.orthonormalBasis
  have key : ∀ η : E [⋀^Fin d]→L[ℝ] ℝ, IsVolumeForm P η → ∀ v : Fin d → E,
      η v = η (fun i => (b i : E)) *
        b.toBasis.det fun i => P.toSubmodule.orthogonalProjectionOnto (v i) := by
    intro η hη v
    have h1 := (η.toAlternatingMap.compLinearMap P.toSubmodule.subtype).eq_smul_basis_det
      b.toBasis
    have h2 := congrArg (fun f : P.toSubmodule [⋀^Fin d]→ₗ[ℝ] ℝ =>
      f fun i => P.toSubmodule.orthogonalProjectionOnto (v i)) h1
    rw [← hη.1 v]
    simp only [AlternatingMap.compLinearMap_apply, AlternatingMap.smul_apply, smul_eq_mul] at h2
    have h3 : (fun i => P.1 (v i)) =
        fun i => P.toSubmodule.subtype (P.toSubmodule.orthogonalProjectionOnto (v i)) := by
      funext i
      rw [val_eq_starProjection]
      rfl
    rw [h3]
    exact h2
  rcases abs_eq_abs.mp ((h'.2 b).trans (h.2 b).symm) with hb | hb
  · left
    ext v
    rw [key ω' h' v, key ω h v, hb]
  · right
    ext v
    rw [ContinuousAlternatingMap.neg_apply, key ω' h' v, key ω h v, hb, neg_mul]

/-- The oriented Grassmannian of `d`-planes of a Euclidean space `E`: the pairs of a `d`-plane
and of one of its two volume forms.  It is a subspace of the product of the Grassmannian and of
the space of alternating `d`-forms on `E`. -/
def Oriented (d : ℕ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : Type :=
  {p : RealGrassmannian d E × (E [⋀^Fin d]→L[ℝ] ℝ) // IsVolumeForm p.1 p.2}

namespace Oriented

noncomputable instance : TopologicalSpace (Oriented d E) :=
  inferInstanceAs (TopologicalSpace
    {p : RealGrassmannian d E × (E [⋀^Fin d]→L[ℝ] ℝ) // IsVolumeForm p.1 p.2})

/-- The plane of an oriented plane. -/
def plane (p : Oriented d E) : RealGrassmannian d E :=
  p.1.1

/-- The volume form of an oriented plane. -/
def form (p : Oriented d E) : E [⋀^Fin d]→L[ℝ] ℝ :=
  p.1.2

/-- The form of an oriented plane is a volume form of its plane. -/
theorem isVolumeForm (p : Oriented d E) : IsVolumeForm p.plane p.form :=
  p.2

/-- The volume form of an oriented plane depends continuously on the oriented plane. -/
theorem continuous_form : Continuous (form : Oriented d E → E [⋀^Fin d]→L[ℝ] ℝ) :=
  continuous_snd.comp continuous_subtype_val

/-- The plane of an oriented plane depends continuously on the oriented plane. -/
theorem continuous_plane : Continuous (plane : Oriented d E → RealGrassmannian d E) :=
  continuous_fst.comp continuous_subtype_val

/-- Two oriented planes with the same plane and the same volume form are equal. -/
theorem ext {p q : Oriented d E} (h₁ : p.plane = q.plane) (h₂ : p.form = q.form) : p = q :=
  Subtype.ext (Prod.ext h₁ h₂)

/-- The same plane with the opposite orientation. -/
def neg (p : Oriented d E) : Oriented d E :=
  ⟨(p.plane, -p.form), p.isVolumeForm.neg⟩

/-- A plane with the opposite orientation is another point of the oriented Grassmannian. -/
theorem neg_ne (p : Oriented d E) : p.neg ≠ p := fun h =>
  p.isVolumeForm.ne_neg (congrArg form h).symm

/-- The two orientations of a plane: an oriented plane with the same plane as `p` is `p` or its
opposite. -/
theorem eq_or_eq_neg {p q : Oriented d E} (h : p.plane = q.plane) : q = p ∨ q = p.neg := by
  have hq : IsVolumeForm p.plane q.form := h ▸ q.isVolumeForm
  rcases p.isVolumeForm.eq_or_eq_neg hq with h' | h'
  · exact Or.inl (ext h.symm h')
  · exact Or.inr (ext h.symm h')

/-- The oriented Grassmannian of `d`-planes of a space of dimension `d` is not empty. -/
theorem nonempty_of_finrank_eq (h : finrank ℝ E = d) : Nonempty (Oriented d E) := by
  obtain ⟨ω, hω⟩ := exists_isVolumeForm
    (ofSubmodule (⊤ : Submodule ℝ E) ((finrank_top ℝ E).trans h))
  exact ⟨⟨(_, ω), hω⟩⟩

/-- Two continuous families of oriented planes with the same planes agree on a set that is open
and closed: where they differ the volume forms are opposite, and this is a closed condition
too. -/
theorem isClopen_setOf_eq {α : Type*} [TopologicalSpace α] {g g' : α → Oriented d E}
    (hg : Continuous g) (hg' : Continuous g') (h : ∀ a, (g a).plane = (g' a).plane) :
    IsClopen {a | g a = g' a} := by
  have h1 : {a | g a = g' a} = {a | (g a).form = (g' a).form} := by
    ext a
    exact ⟨fun e => congrArg form e, fun e => ext (h a) e⟩
  have h2 : {a | g a = g' a}ᶜ = {a | (g' a).form = -(g a).form} := by
    ext a
    constructor
    · intro hne
      rcases eq_or_eq_neg (h a) with e | e
      · exact absurd e.symm hne
      · exact congrArg form e
    · intro e e'
      exact (g a).isVolumeForm.ne_neg ((congrArg form e').trans e)
  refine ⟨?_, ?_⟩
  · rw [h1]
    exact isClosed_eq (continuous_form.comp hg) (continuous_form.comp hg')
  · rw [← isClosed_compl_iff, h2]
    exact isClosed_eq (continuous_form.comp hg') (continuous_form.comp hg).neg

/-- The tautological bundle over the oriented Grassmannian: the fibre over an oriented plane is
the plane, with its structure of a vector space. -/
def Tautological (d : ℕ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (p : Oriented d E) : Type :=
  p.plane.toSubmodule

noncomputable instance Tautological.addCommGroup (p : Oriented d E) :
    AddCommGroup (Tautological d E p) :=
  inferInstanceAs (AddCommGroup p.plane.toSubmodule)

noncomputable instance Tautological.module (p : Oriented d E) :
    Module ℝ (Tautological d E p) :=
  inferInstanceAs (Module ℝ p.plane.toSubmodule)

/-- A vector of the tautological bundle over the oriented Grassmannian, as a vector of the
ambient space. -/
def Tautological.val {p : Oriented d E} (v : Tautological d E p) : E :=
  (show p.plane.toSubmodule from v : E)

/-- A vector of the tautological bundle lies in the plane over which it sits. -/
theorem Tautological.val_mem {p : Oriented d E} (v : Tautological d E p) :
    v.val ∈ p.plane.toSubmodule :=
  Subtype.property (show p.plane.toSubmodule from v)

/-- Two points of the total space of the tautological bundle over the same oriented plane and
with the same vector of the ambient space are equal. -/
theorem Tautological.ext (F : Type) {p q : TotalSpace F (Tautological d E)}
    (h₁ : p.proj = q.proj) (h₂ : p.snd.val = q.snd.val) : p = q := by
  obtain ⟨P, v⟩ := p
  obtain ⟨Q, w⟩ := q
  dsimp only at h₁
  subst h₁
  congr 1
  exact Subtype.ext h₂

/-- The topology of the total space of the tautological bundle over the oriented Grassmannian:
the pairs of an oriented plane and of a vector of that plane form a subspace of the product of
the oriented Grassmannian and of the ambient space. -/
noncomputable instance Tautological.topologicalSpace (F : Type) :
    TopologicalSpace (TotalSpace F (Tautological d E)) :=
  TopologicalSpace.induced (fun p => (p.proj, p.snd.val)) inferInstance

/-- A map to the total space of the tautological bundle over the oriented Grassmannian is
continuous exactly when the oriented plane and the vector, seen in the ambient space, depend
continuously on the point. -/
theorem Tautological.continuous_iff (F : Type) {α : Type*} [TopologicalSpace α]
    {f : α → TotalSpace F (Tautological d E)} :
    Continuous f ↔ Continuous fun a => ((f a).proj, (f a).snd.val) :=
  continuous_induced_rng

namespace Tautological

/-- The topology of a fibre of the tautological bundle over the oriented Grassmannian: that of
the plane, a subspace of the ambient space. -/
instance topologicalSpaceFibre (p : Oriented d E) : TopologicalSpace (Tautological d E p) :=
  inferInstanceAs (TopologicalSpace p.plane.toSubmodule)

/-- A vector of the plane of `p`, as a vector of the tautological bundle over `p`. -/
def mk (p : Oriented d E) (x : E) (hx : x ∈ p.plane.toSubmodule) : Tautological d E p :=
  (⟨x, hx⟩ : p.plane.toSubmodule)

/-- The vector of the ambient space under a vector of the tautological bundle given by a vector
of the plane is that vector. -/
@[simp]
theorem val_mk (p : Oriented d E) (x : E) (hx : x ∈ p.plane.toSubmodule) : (mk p x hx).val = x :=
  rfl

/-- The projection onto the plane fixes the vectors of the tautological bundle over it. -/
theorem val_val {p : Oriented d E} (v : Tautological d E p) : p.plane.1 v.val = v.val := by
  rw [val_eq_starProjection]
  exact Submodule.starProjection_eq_self_iff.mpr v.val_mem

/-- The projection of the tautological bundle to the oriented Grassmannian is continuous. -/
theorem continuous_proj (F : Type) :
    Continuous (TotalSpace.proj : TotalSpace F (Tautological d E) → Oriented d E) :=
  continuous_fst.comp ((continuous_iff F (f := id)).1 continuous_id)

/-- The vector of the ambient space under a point of the total space of the tautological bundle
depends continuously on the point. -/
theorem continuous_val (F : Type) :
    Continuous fun p : TotalSpace F (Tautological d E) => p.snd.val :=
  continuous_snd.comp ((continuous_iff F (f := id)).1 continuous_id)

/-- The local trivialisation of the tautological bundle over the oriented Grassmannian at an
oriented plane with plane `P`, over the open set of the oriented planes with plane `Q` for which
the operator `P Q + (1 - P) (1 - Q)` is invertible: a vector of the plane `Q` goes to the
coordinates of its orthogonal projection to the plane `P`. -/
noncomputable def trivialization (p₀ : Oriented d E) :
    Trivialization (EuclideanSpace ℝ (Fin d))
      (TotalSpace.proj : TotalSpace (EuclideanSpace ℝ (Fin d)) (Tautological d E) → _) where
  toFun p := (p.proj, p₀.plane.coord p.snd.val)
  invFun q := ⟨q.1, mk q.1 (q.1.plane.1 (Ring.inverse (transfer p₀.plane q.1.plane)
    (p₀.plane.vec q.2))) (val_apply_mem _ _)⟩
  source := TotalSpace.proj ⁻¹' (plane ⁻¹' transferSet p₀.plane)
  target := (plane ⁻¹' transferSet p₀.plane) ×ˢ univ
  map_source' p hp := ⟨hp, trivial⟩
  map_target' q hq := hq.1
  left_inv' p hp := by
    refine Tautological.ext _ rfl ?_
    change p.proj.plane.1 (Ring.inverse (transfer p₀.plane p.proj.plane)
      (p₀.plane.vec (p₀.plane.coord p.snd.val))) = p.snd.val
    have h1 : p₀.plane.1 p.snd.val = transfer p₀.plane p.proj.plane p.snd.val := by
      have := congrArg (fun A : E →L[ℝ] E => A p.snd.val) (transfer_mul_val p₀.plane p.proj.plane)
      simp only [mul_apply_eq_comp, val_val] at this
      exact this.symm
    have h2 : Ring.inverse (transfer p₀.plane p.proj.plane)
        (transfer p₀.plane p.proj.plane p.snd.val) = p.snd.val := by
      have := congrArg (fun A : E →L[ℝ] E => A p.snd.val) (Ring.inverse_mul_cancel _ hp)
      simpa using this
    rw [vec_coord, h1, h2, val_val]
  right_inv' q hq := by
    obtain ⟨p, w⟩ := q
    have hQ : p.plane ∈ transferSet p₀.plane := hq.1
    refine Prod.ext rfl ?_
    change p₀.plane.coord (p.plane.1 (Ring.inverse (transfer p₀.plane p.plane)
      (p₀.plane.vec w))) = w
    set u := p₀.plane.vec w with hu
    set x := Ring.inverse (transfer p₀.plane p.plane) u with hx
    have h1 : p.plane.1 x = x := by
      have := congrArg (fun A : E →L[ℝ] E => A u) (inverse_mul_val hQ)
      simp only [mul_apply_eq_comp] at this
      rw [hu, val_vec] at this
      exact this.symm
    have h2 : transfer p₀.plane p.plane x = u := by
      have := congrArg (fun A : E →L[ℝ] E => A u) (Ring.mul_inverse_cancel _ hQ)
      simpa using this
    have h3 : p₀.plane.1 x = u := by
      have := congrArg (fun A : E →L[ℝ] E => A x) (transfer_mul_val p₀.plane p.plane)
      simp only [mul_apply_eq_comp, h1, h2] at this
      exact this.symm
    rw [h1, ← coord_val, h3, hu, coord_vec]
  open_source := ((isOpen_transferSet p₀.plane).preimage continuous_plane).preimage
    (continuous_proj _)
  open_target := ((isOpen_transferSet p₀.plane).preimage continuous_plane).prod isOpen_univ
  continuousOn_toFun :=
    ((continuous_proj _).prodMk (p₀.plane.coord.continuous.comp (continuous_val _))).continuousOn
  continuousOn_invFun := by
    rw [(IsInducing.mk rfl :
      IsInducing fun p : TotalSpace (EuclideanSpace ℝ (Fin d)) (Tautological d E) =>
        (p.proj, p.snd.val)).continuousOn_iff]
    refine continuousOn_fst.prodMk ?_
    have hinv : ContinuousOn
        (fun q : Oriented d E × EuclideanSpace ℝ (Fin d) =>
          Ring.inverse (transfer p₀.plane q.1.plane))
        ((plane ⁻¹' transferSet p₀.plane) ×ˢ univ) := by
      intro q hq
      obtain ⟨U, hU⟩ : IsUnit (transfer p₀.plane q.1.plane) := hq.1
      have h := NormedRing.inverse_continuousAt U
      rw [hU] at h
      have h2 : ContinuousAt
          (fun q : Oriented d E × EuclideanSpace ℝ (Fin d) => transfer p₀.plane q.1.plane) q :=
        (p₀.plane.continuous_transfer.comp (continuous_plane.comp continuous_fst)).continuousAt
      exact (ContinuousAt.comp
        (f := fun q : Oriented d E × EuclideanSpace ℝ (Fin d) => transfer p₀.plane q.1.plane)
        h h2).continuousWithinAt
    have hval : ContinuousOn
        (fun q : Oriented d E × EuclideanSpace ℝ (Fin d) => (q.1.plane.1 : E →L[ℝ] E))
        ((plane ⁻¹' transferSet p₀.plane) ×ˢ univ) :=
      (continuous_subtype_val.comp (continuous_plane.comp continuous_fst)).continuousOn
    exact hval.clm_apply
      (hinv.clm_apply (p₀.plane.vec.continuous.comp continuous_snd).continuousOn)
  baseSet := plane ⁻¹' transferSet p₀.plane
  open_baseSet := (isOpen_transferSet p₀.plane).preimage continuous_plane
  source_eq := rfl
  target_eq := rfl
  proj_toFun p _ := rfl

/-- The tautological bundle over the oriented Grassmannian of `d`-planes is a fibre bundle with
fibre `ℝ^d`: the topology of a fibre is induced from the total space, and the trivialisations at
the oriented planes cover the oriented Grassmannian. -/
noncomputable instance fiberBundle :
    FiberBundle (EuclideanSpace ℝ (Fin d)) (Tautological d E) where
  totalSpaceMk_isInducing' p := by
    have h : IsInducing fun q : TotalSpace (EuclideanSpace ℝ (Fin d)) (Tautological d E) =>
        (q.proj, q.snd.val) := IsInducing.mk rfl
    rw [← h.of_comp_iff]
    exact (isInducing_prodMkRight p).comp IsInducing.subtypeVal
  trivializationAtlas' := range trivialization
  trivializationAt' := trivialization
  mem_baseSet_trivializationAt' p := mem_transferSet_self p.plane
  trivialization_mem_atlas' := mem_range_self

/-- The trivialisation at an oriented plane is linear on the fibres. -/
instance trivialization_isLinear (p₀ : Oriented d E) : (trivialization p₀).IsLinear ℝ where
  linear _ _ := ⟨fun _ _ => map_add p₀.plane.coord _ _, fun _ _ => map_smul p₀.plane.coord _ _⟩

/-- The tautological bundle over the oriented Grassmannian of `d`-planes is a vector bundle of
rank `d`: the trivialisations are linear on the fibres, and the changes of trivialisation are
those of the tautological bundle over the Grassmannian at the underlying planes. -/
instance vectorBundle :
    VectorBundle ℝ (EuclideanSpace ℝ (Fin d)) (Tautological d E) where
  trivialization_linear' e he := by
    obtain ⟨p₀, rfl⟩ := he.out
    infer_instance
  continuousOn_coordChange' e e' he he' := by
    obtain ⟨p₀, rfl⟩ := he.out
    obtain ⟨p₁, rfl⟩ := he'.out
    have hcont : ContinuousOn
        (fun p : Oriented d E =>
          p₁.plane.coord ∘L (p.plane.1 ∘L (Ring.inverse (transfer p₀.plane p.plane) ∘L
            p₀.plane.vec)))
        ((trivialization p₀).baseSet ∩ (trivialization p₁).baseSet) := by
      have hinv : ContinuousOn
          (fun p : Oriented d E => Ring.inverse (transfer p₀.plane p.plane))
          ((trivialization p₀).baseSet ∩ (trivialization p₁).baseSet) := by
        intro p hp
        obtain ⟨U, hU⟩ : IsUnit (transfer p₀.plane p.plane) := hp.1
        have h := NormedRing.inverse_continuousAt U
        rw [hU] at h
        exact (ContinuousAt.comp (f := fun p : Oriented d E => transfer p₀.plane p.plane) h
          (p₀.plane.continuous_transfer.comp continuous_plane).continuousAt).continuousWithinAt
      exact continuousOn_const.clm_comp
        ((continuous_subtype_val.comp continuous_plane).continuousOn.clm_comp
          (hinv.clm_comp continuousOn_const))
    refine hcont.congr fun p hp => ContinuousLinearMap.ext fun w => ?_
    exact Trivialization.coordChangeL_apply' _ _ hp w

end Tautological

end Oriented

end RealGrassmannian
