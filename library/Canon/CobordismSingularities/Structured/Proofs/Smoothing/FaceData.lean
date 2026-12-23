import Canon.CobordismSingularities.Structured.Smoothing
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.Horn

/-!
# Smoothed frames on horns and boundaries

A map of a horn or a boundary into the smoothed frames is a family of smoothed frames on the faces
which agree on their common faces, along all maps of extended simplices and not only the monotone
ones, as these factor through the common face.  A smoothed family of frames on the whole simplex
with these restrictions extends the map.

## Main results

* `CobordismSingularities.StrataSmoothing.exists_faceData_of_horn`
* `CobordismSingularities.StrataSmoothing.exists_faceData_of_boundary`
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat

namespace CobordismSingularities.StrataSmoothing

/-- Values on two faces of a map out of a subcomplex of a simplex agree on common faces. -/
theorem map_yonedaEquiv_eq {l m : ℕ} {T : SSet.{0}} {S : (Δ[l + 1] : SSet.{0}).Subcomplex}
    (s : (S : SSet.{0}) ⟶ T) {ja jb : Δ[l] ⟶ (S : SSet.{0})} {a b : Fin (l + 2)}
    (hja : ja ≫ S.ι = SSet.stdSimplex.δ a) (hjb : jb ≫ S.ι = SSet.stdSimplex.δ b)
    {f g : ⦋m⦌ ⟶ ⦋l⦌} (e : f ≫ SimplexCategory.δ a = g ≫ SimplexCategory.δ b) :
    T.map f.op (SSet.yonedaEquiv (ja ≫ s)) = T.map g.op (SSet.yonedaEquiv (jb ≫ s)) := by
  rw [SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_naturality, ← Category.assoc, ← Category.assoc]
  congr 2
  rw [← cancel_mono S.ι, Category.assoc, Category.assoc, hja, hjb]
  exact ((SSet.stdSimplex.map_comp f (SimplexCategory.δ a)).symm.trans
    (congrArg SSet.stdSimplex.map e)).trans (SSet.stdSimplex.map_comp g _)

/-- The common face of two faces. -/
theorem succAbove_comp_succAbove {l : ℕ} {a b : Fin (l + 3)} {a' b' : Fin (l + 2)}
    (ha : b.succAbove a' = a) (hb : a.succAbove b' = b) :
    a.succAbove ∘ b'.succAbove = b.succAbove ∘ a'.succAbove := by
  refine (((Fin.strictMono_succAbove a).comp (Fin.strictMono_succAbove b')).range_inj
    ((Fin.strictMono_succAbove b).comp (Fin.strictMono_succAbove a'))).1 ?_
  have hne : a ≠ b := fun h ↦ Fin.succAbove_ne a b' (hb.trans h.symm)
  rw [Set.range_comp, Set.range_comp, Fin.range_succAbove, Fin.range_succAbove,
    Set.image_compl_eq_range_sdiff_image Fin.succAbove_right_injective,
    Set.image_compl_eq_range_sdiff_image Fin.succAbove_right_injective, Set.image_singleton,
    Set.image_singleton, Fin.range_succAbove, Fin.range_succAbove, ha, hb]
  exact Set.ext fun x ↦ and_comm

variable {n k l : ℕ} (X : StructuredSingularityDatum n (k + 1))

/-- The restriction of a smoothed family of frames along a map of extended simplices, as frames
and graphs. -/
noncomputable abbrev restrictFrame {m : ℕ} (f : Fin (m + 1) → Fin (l + 1)) (p : X.SmoothFrame l) :
    C(ExtSimplex m, X.TopFrame) × SmoothingGraph k m :=
  (p.1.1.comp ⟨ExtSimplex.map f, ExtSimplex.continuous_map f⟩, p.1.2.spatial f)

/-- The smoothed frames `p` on the faces in `F` agree on their common faces. -/
def AgreeOnFaces (F : Set (Fin (l + 2))) (p : Fin (l + 2) → X.SmoothFrame l) : Prop :=
  ∀ a ∈ F, ∀ b ∈ F, ∀ (m : ℕ) (f g : Fin (m + 1) → Fin (l + 1)),
    a.succAbove ∘ f = b.succAbove ∘ g → restrictFrame X f (p a) = restrictFrame X g (p b)

/-- Agreement along the monotone maps is agreement on common faces. -/
theorem agreeOnFaces_of_monotone {F : Set (Fin (l + 2))} {p : Fin (l + 2) → X.SmoothFrame l}
    (h : ∀ a ∈ F, ∀ b ∈ F, ∀ (m : ℕ) (f g : ⦋m⦌ ⟶ ⦋l⦌),
      f ≫ SimplexCategory.δ a = g ≫ SimplexCategory.δ b →
        X.smoothFrames.map f.op (p a) = X.smoothFrames.map g.op (p b)) :
    AgreeOnFaces X F p := by
  intro a ha b hb m f g e
  by_cases hab : a = b
  · subst hab
    rw [(Fin.succAbove_right_injective.comp_left e : f = g)]
  obtain _ | l := l
  · obtain ⟨x, hx⟩ : ∃ x, a.succAbove (f x) = b.succAbove (g x) := ⟨0, congrFun e 0⟩
    have h1 := Fin.succAbove_ne a (f x)
    have h2 := Fin.succAbove_ne b (g x)
    rw [← hx] at h2
    simp only [Ne, Fin.ext_iff] at h1 h2 hab
    omega
  obtain ⟨a', ha'⟩ := Fin.exists_succAbove_eq hab
  obtain ⟨b', hb'⟩ := Fin.exists_succAbove_eq (Ne.symm hab)
  have hcomm := succAbove_comp_succAbove ha' hb'
  have hne : ∀ x, f x ≠ b' := fun x hx ↦ by
    have := congrFun e x
    simp only [Function.comp_apply, hx, hb'] at this
    exact Fin.succAbove_ne b (g x) this.symm
  choose r hr using fun x ↦ Fin.exists_succAbove_eq (hne x)
  obtain rfl : b'.succAbove ∘ r = f := funext hr
  obtain rfl : a'.succAbove ∘ r = g :=
    (Fin.succAbove_right_injective (p := b)).comp_left
      (show b.succAbove ∘ a'.succAbove ∘ r = b.succAbove ∘ g by
        rw [← e, ← Function.comp_assoc, ← Function.comp_assoc, hcomm])
  let f₀ : ⦋l⦌ ⟶ ⦋l + 1⦌ := SimplexCategory.δ b'
  let g₀ : ⦋l⦌ ⟶ ⦋l + 1⦌ := SimplexCategory.δ a'
  have h0 := h a ha b hb l f₀ g₀ (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ hcomm))
  have h0' : restrictFrame X b'.succAbove (p a) = restrictFrame X a'.succAbove (p b) :=
    congrArg Subtype.val h0
  have hsplit : ∀ (c : Fin (l + 2)) (q : X.SmoothFrame (l + 1)),
      restrictFrame X (c.succAbove ∘ r) q =
        ((restrictFrame X c.succAbove q).1.comp ⟨ExtSimplex.map r, ExtSimplex.continuous_map r⟩,
          (restrictFrame X c.succAbove q).2.spatial r) := fun c q ↦
    Prod.ext (ContinuousMap.ext fun s ↦ congrArg q.1.1 (ExtSimplex.map_comp _ _ s))
      (q.1.2.spatial_comp _ _)
  rw [hsplit, hsplit, h0']

/-- The face of a simplex of smoothed frames is the restriction. -/
theorem δ_eq_of_restrictFrame {P : X.SmoothFrame (l + 1)} {a : Fin (l + 2)} {q : X.SmoothFrame l}
    (h : restrictFrame X a.succAbove P = q.1) : X.smoothFrames.δ a P = q :=
  Subtype.ext h

/-- A map of a horn into the smoothed frames gives smoothed frames on its faces which agree on
common faces, a smoothed family on the simplex with these restrictions extends it, and over a
family of frames on the simplex their frames are its restrictions. -/
theorem exists_faceData_of_horn (i : Fin (l + 2))
    (s : (Λ[l + 1, i] : SSet.{0}) ⟶ X.smoothFrames) :
    ∃ p : Fin (l + 2) → X.SmoothFrame l, AgreeOnFaces X {i}ᶜ p ∧
      (∀ P : X.SmoothFrame (l + 1), (∀ a ≠ i, restrictFrame X a.succAbove P = (p a).1) →
        Λ[l + 1, i].ι ≫ SSet.yonedaEquiv.symm P = s) ∧
      ∀ β : Δ[l + 1] ⟶ ContinuousMap.yonedaPresheaf extSimplexTop
          (Bundle.orthonormalFrameBundle (n - (k + 1)) X.topBundle.Fiber).TotalSpace,
        s ≫ X.forgetSmoothing = Λ[l + 1, i].ι ≫ β → ∀ a ≠ i, (p a).1.1 =
          (SSet.yonedaEquiv β).comp ⟨ExtSimplex.map a.succAbove, ExtSimplex.continuous_map _⟩ := by
  classical
  obtain ⟨a₀, ha₀⟩ := exists_ne i
  let t : ∀ a, a ≠ i → X.SmoothFrame l := fun a ha ↦ SSet.yonedaEquiv (SSet.horn.ι i a ha ≫ s)
  let p : Fin (l + 2) → X.SmoothFrame l := fun a ↦ if ha : a = i then t a₀ ha₀ else t a ha
  have hp : ∀ a (ha : a ≠ i), p a = t a ha := fun a ha ↦ dif_neg ha
  refine ⟨p, agreeOnFaces_of_monotone X fun a ha b hb m f g e ↦ ?_, fun P hP ↦ ?_,
    fun β hβ a ha ↦ ?_⟩
  · rw [hp a ha, hp b hb]
    exact map_yonedaEquiv_eq s (SSet.horn.ι_ι i a ha) (SSet.horn.ι_ι i b hb) e
  · refine SSet.horn.hom_ext _ _ fun a ha ↦ ?_
    rw [← SSet.horn.yonedaEquiv_ι i a ha, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp,
      SSet.horn.ι_ι_assoc]
    exact (SSet.stdSimplex.yonedaEquiv_δ_comp (X := X.smoothFrames)
      (SSet.yonedaEquiv.symm P) a).trans
      (((congrArg (X.smoothFrames.δ a) (Equiv.apply_symm_apply SSet.yonedaEquiv P)).trans
        (δ_eq_of_restrictFrame X (hP a ha))).trans (hp a ha))
  · rw [hp a ha]
    have h := congrArg (fun t ↦ SSet.yonedaEquiv (SSet.horn.ι i a ha ≫ t)) hβ
    rw [← Category.assoc, SSet.yonedaEquiv_comp, SSet.horn.ι_ι_assoc,
      SSet.stdSimplex.yonedaEquiv_δ_comp] at h
    exact h

/-- A map of a boundary into the smoothed frames gives smoothed frames on the faces which agree
on common faces, a smoothed family on the simplex with these restrictions extends it, and over a
family of frames on the simplex their frames are its restrictions. -/
theorem exists_faceData_of_boundary (s : (∂Δ[l + 1] : SSet.{0}) ⟶ X.smoothFrames) :
    ∃ p : Fin (l + 2) → X.SmoothFrame l, AgreeOnFaces X Set.univ p ∧
      (∀ P : X.SmoothFrame (l + 1), (∀ a, restrictFrame X a.succAbove P = (p a).1) →
        ∂Δ[l + 1].ι ≫ SSet.yonedaEquiv.symm P = s) ∧
      ∀ β : Δ[l + 1] ⟶ ContinuousMap.yonedaPresheaf extSimplexTop
          (Bundle.orthonormalFrameBundle (n - (k + 1)) X.topBundle.Fiber).TotalSpace,
        s ≫ X.forgetSmoothing = ∂Δ[l + 1].ι ≫ β → ∀ a, (p a).1.1 =
          (SSet.yonedaEquiv β).comp ⟨ExtSimplex.map a.succAbove, ExtSimplex.continuous_map _⟩ := by
  refine ⟨fun a ↦ SSet.yonedaEquiv (SSet.boundary.ι a ≫ s),
    agreeOnFaces_of_monotone X fun a _ b _ m f g e ↦
      map_yonedaEquiv_eq s (SSet.boundary.ι_ι a) (SSet.boundary.ι_ι b) e,
    fun P hP ↦ SSet.boundary.hom_ext fun a ↦ ?_, fun β hβ a ↦ ?_⟩
  · apply SSet.yonedaEquiv.injective
    rw [SSet.boundary.ι_ι_assoc]
    exact (SSet.stdSimplex.yonedaEquiv_δ_comp (X := X.smoothFrames)
      (SSet.yonedaEquiv.symm P) a).trans
      ((congrArg (X.smoothFrames.δ a) (Equiv.apply_symm_apply SSet.yonedaEquiv P)).trans
        (δ_eq_of_restrictFrame X (hP a)))
  · have h := congrArg (fun t ↦ SSet.yonedaEquiv (SSet.boundary.ι a ≫ t)) hβ
    rw [← Category.assoc, SSet.yonedaEquiv_comp, SSet.boundary.ι_ι_assoc,
      SSet.stdSimplex.yonedaEquiv_δ_comp] at h
    exact h

end CobordismSingularities.StrataSmoothing
